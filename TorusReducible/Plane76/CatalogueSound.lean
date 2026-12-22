-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.Catalogue

@[expose] public section

namespace TorusReducible.Plane

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private def bad (x y z : Pt3) :=
  x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ isMid3 3 x y z = true

private theorem swap₁ {x y z : Pt3} (h : bad x y z) : bad y x z := by
  refine ⟨Ne.symm h.1,h.2.2.1,h.2.1,?_⟩
  simpa only [isMid3, Nat.add_comm] using h.2.2.2

private theorem swap₂ {x y z : Pt3} (h : bad x y z) : bad x z y := by
  refine ⟨h.2.2.1,Ne.symm h.2.1,h.1,?_⟩
  have hm := h.2.2.2
  simp only [isMid3, Bool.and_eq_true, decide_eq_true_eq] at hm ⊢
  omega

private def clean (s : List Pt3) :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, bad x y z → False

private def legal (x : Pt3) (s : List Pt3) :=
  ∀ y ∈ s, ∀ z ∈ s, bad x y z → False

private theorem clean_cons {s : List Pt3} {p : Pt3} (h : clean s) (h' : legal p s) :
    clean (p::s) := by
  intro x hx y hy z hz H
  rcases List.mem_cons.mp hx with rfl | hx₀
  · exact h' y ((List.mem_cons.mp hy).resolve_left (Ne.symm H.1))
      z ((List.mem_cons.mp hz).resolve_left (Ne.symm H.2.2.1)) H
  rcases List.mem_cons.mp hy with rfl | hy₀
  · exact h' x hx₀ z ((List.mem_cons.mp hz).resolve_left (Ne.symm H.2.1)) (swap₁ H)
  rcases List.mem_cons.mp hz with rfl | hz₀
  · exact h' x hx₀ y hy₀ (swap₁ (swap₂ H))
  exact h x hx₀ y hy₀ z hz₀ H

private theorem legal_cons {s : List Pt3} {x q : Pt3} (h : legal q s)
    (h' : safeAdd x s q = true) : legal q (x::s) := by
  have aux (z : Pt3) (hz : z ∈ s) (hb : bad x q z) : False := by
    have l := List.all_eq_true.mp h' z hz
    simp [hb.2.2.2] at l
  intro y hy z hz H
  rcases List.mem_cons.mp hy with rfl | hy₀
  · exact aux z ((List.mem_cons.mp hz).resolve_left (Ne.symm H.2.1)) (swap₁ H)
  rcases List.mem_cons.mp hz with rfl | hz₀
  · exact aux y hy₀ (swap₁ (swap₂ H))
  exact h y hy₀ z hz₀ H

private theorem clean_to_cap {s : List Pt3} (h : clean s) : IsCapF3 (support s) := by
  intro a ha b hb c hc ta tb tc hne hm
  have cap := h a (of_decide_eq_true ta) c (of_decide_eq_true tc) b (of_decide_eq_true tb)
  refine cap ⟨hne,?_,?_,hm⟩
  all_goals
    obtain ⟨a₁,a₂,a₃⟩ := mem_ptsF3.mp ha
    obtain ⟨b₁,b₂,b₃⟩ := mem_ptsF3.mp hb
    obtain ⟨c₁,c₂,c₃⟩ := mem_ptsF3.mp hc
    simp only [isMid3,Bool.and_eq_true,decide_eq_true_eq] at hm
    intro e
    subst b
    apply hne
    apply Prod.ext
    · omega
    · apply Prod.ext <;> omega

private theorem grow_sound {fuel k : Nat} {xs s ys : List Pt3}
    (hn : (xs ++ s).Nodup) (hv : ∀ q ∈ xs ++ s, q ∈ ptsF3)
    (hc : clean s) (hl : ∀ q ∈ xs, legal q s)
    (hm : ys ∈ grow fuel k xs s) :
    ys.Nodup ∧ (∀ q ∈ ys, q ∈ ptsF3) ∧ clean ys ∧ ys.length = s.length + k := by
  have done {s xs ys : List Pt3} (hn : (xs ++ s).Nodup)
      (hv : ∀ q ∈ xs ++ s, q ∈ ptsF3) (hc : clean s) (hm : ys ∈ [s]) :
      ys.Nodup ∧ (∀ q ∈ ys, q ∈ ptsF3) ∧ clean ys ∧ ys.length = s.length + 0 := by
    rw [List.mem_singleton.mp hm]
    exact ⟨(List.nodup_append.mp hn).2.1,fun q h => hv q (List.mem_append.mpr (.inr h)),hc,rfl⟩
  induction fuel generalizing k xs s with
  | zero =>
    cases k with
    | zero => exact done hn hv hc hm
    | succ k => simp [grow] at hm
  | succ fuel ih =>
    cases k with
    | zero => exact done hn hv hc hm
    | succ k =>
      cases xs with
      | nil => simp [grow] at hm
      | cons x xs =>
        rw [grow] at hm
        split at hm
        · simp at hm
        rcases List.mem_append.mp hm with skipX | takeX
        · exact ih (List.nodup_cons.mp hn).2 (fun q hq => hv q (List.mem_cons_of_mem _ hq))
            hc (fun q hq => hl q (List.mem_cons_of_mem _ hq)) skipX
        · have nd : (xs ++ x::s).Nodup := hn.perm List.perm_middle.symm
          have sub : (xs.filter (safeAdd x s) ++ x::s).Sublist (xs ++ x::s) :=
            List.filter_sublist.append_right _
          have val (q : Pt3) (hq : q ∈ xs.filter (safeAdd x s) ++ x::s) : q ∈ ptsF3 :=
            hv q (List.perm_middle.mem_iff.mp (sub.subset hq))
          have hl' (q : Pt3) (hq : q ∈ xs.filter (safeAdd x s)) : legal q (x::s) :=
            legal_cons (hl q (List.mem_cons_of_mem _ (List.mem_filter.mp hq).1))
              (List.mem_filter.mp hq).2
          obtain ⟨d,v,c,m⟩ := ih (nd.sublist sub) val (clean_cons hc (hl x (by simp))) hl' takeX
          exact ⟨d,v,c,by rw [List.length_cons] at m; omega⟩

private theorem lengthSupport (xs : List Pt3) (hv : ∀ q ∈ xs, q ∈ ptsF3)
    (hn : xs.Nodup) : countList ptsF3 (support xs) = xs.length := by
  have aux (l : List Pt3) : countList l (support xs) = (l.filter (support xs)).length := by
    induction l with
    | nil => rfl
    | cons x ys ih =>
      unfold countList at *
      cases h : support xs x <;> simp [h,listSum_cons,ih,Nat.add_comm]
  rw [aux]
  have hpt : ptsF3.Nodup := by decide +kernel
  apply Nat.le_antisymm
  · apply (hpt.sublist List.filter_sublist).length_le_of_subset
    intro q hq
    exact of_decide_eq_true (List.mem_filter.mp hq).2
  · apply hn.length_le_of_subset
    intro q hq
    exact List.mem_filter.mpr ⟨hv q hq, decide_eq_true hq⟩

theorem raw_sound {k : Nat} {s : List Pt3} (h : s ∈ rawCaps k) :
    IsCapF3 (support s) ∧ countList ptsF3 (support s) = k := by
  unfold rawCaps at h
  have hn : (ptsF3 ++ []).Nodup := by decide +kernel
  obtain ⟨nd,v,c,m⟩ := grow_sound hn (by simp) (by simp [clean]) (by simp [legal]) h
  exact ⟨clean_to_cap c, (lengthSupport s v nd).trans (by simpa using m)⟩

theorem catalogue_iff {k n : Nat} : n ∈ catalogue k ↔
    ∃ T : Pt3 → Bool, IsCapF3 T ∧ countList ptsF3 T = k ∧ canonCode T = n := by
  constructor
  · intro h
    obtain ⟨s, hs, hcode⟩ := List.mem_map.mp (List.mem_eraseDups.mp h)
    obtain ⟨hc, hk⟩ := raw_sound hs
    exact ⟨support s, hc, hk, hcode⟩
  · rintro ⟨T,hcap,hk,rfl⟩
    exact catalogue_complete hcap hk

end TorusReducible.Plane
