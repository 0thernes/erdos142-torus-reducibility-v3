-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.NoLine27

@[expose] public section

/-! A size-parametric exhaustive cap catalogue for F₃³. -/
namespace TorusReducible.Plane

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def capCode (T : Pt3 → Bool) : Nat :=
  listSum ptsF3 (fun p => if T p then 2^(9*p.1 + 3*p.2.1 + p.2.2) else 0)

def plusPoint (p t : Pt3) : Pt3 :=
  ((p.1+t.1)%3,(p.2.1+t.2.1)%3,(p.2.2+t.2.2)%3)

def shifts (T : Pt3 → Bool) : List Nat :=
  ptsF3.map (fun t => capCode (fun p => T (plusPoint p t)))

theorem shifts_ne_nil (T : Pt3 → Bool) : shifts T ≠ [] := by
  simp only [shifts, ne_eq, List.map_eq_nil_iff]
  decide

def canonCode (T : Pt3 → Bool) : Nat :=
  (shifts T).min (shifts_ne_nil T)

theorem canon_witness (T : Pt3 → Bool) :
    ∃ t ∈ ptsF3, capCode (fun p => T ((p.1+t.1)%3,(p.2.1+t.2.1)%3,(p.2.2+t.2.2)%3)) = canonCode T := by
  exact List.mem_map.mp (List.min_mem (shifts_ne_nil T))

theorem canon_min (T : Pt3 → Bool) (t : Pt3) (ht : t ∈ ptsF3) :
    canonCode T ≤ capCode (fun p => T (plusPoint p t)) := by
  have hm : capCode (fun p => T (plusPoint p t)) ∈ shifts T :=
    List.mem_map.mpr ⟨t,ht,rfl⟩
  exact List.min_le_of_mem hm

theorem canon_congr {T U : Pt3 → Bool} (eq : ∀ p ∈ ptsF3, T p = U p) :
    canonCode T = canonCode U := by
  have h : shifts T = shifts U := by
    unfold shifts
    congr 1
    funext t
    have e : (fun p => T (plusPoint p t)) = fun p => U (plusPoint p t) := by
      funext p
      apply eq
      exact mem_ptsF3.mpr ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
        Nat.mod_lt _ (by decide)⟩
    rw [e]
  unfold canonCode
  simp only [h]

/-- Third points that remain legal when x is selected. -/
def safeAdd (x : Pt3) (sel : List Pt3) (q : Pt3) : Bool :=
  sel.all fun z => !(isMid3 3 x q z)

/-- Fuel limits recursion to the initial length. The two branches omit or
take the first remaining point. Taking x prunes completions of a line. -/
def grow : Nat → Nat → List Pt3 → List Pt3 → List (List Pt3)
  | _, 0, _, sel => [sel]
  | 0, _+1, _, _ => []
  | _+1, _+1, [], _ => []
  | fuel+1, k+1, x::xs, sel =>
      if k > xs.length then [] else
      grow fuel (k+1) xs sel ++ grow fuel k (xs.filter (safeAdd x sel)) (x::sel)

private theorem grow_complete {T : Pt3 → Bool} (hcap : IsCapF3 T)
    (fuel k : Nat) (xs sel : List Pt3)
    (hf : xs.length ≤ fuel)
    (hn : xs.Nodup)
    (hv : ∀ q ∈ xs, q ∈ ptsF3)
    (hs : ∀ z ∈ sel, z ∈ ptsF3 ∧ T z = true)
    (hk : (xs.filter T).length = k) :
    (xs.filter T).reverse ++ sel ∈ grow fuel k xs sel := by
  induction fuel generalizing k xs sel with
  | zero =>
    have h : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hf)
    subst xs
    simp at hk
    subst k
    simp [grow]
  | succ fuel ih =>
    cases k with
    | zero =>
      have h := List.length_eq_zero_iff.mp hk
      simp [grow, h]
    | succ k =>
      cases xs with
      | nil => simp at hk
      | cons x xs =>
        have hi := List.length_filter_le T (x::xs)
        simp only [List.length_cons] at hi hf
        have hl : ¬ k > xs.length := by omega
        obtain ⟨hx,hd⟩ := List.nodup_cons.mp hn
        have h0 := hv x (by simp)
        have h1 (q : Pt3) (hq : q ∈ xs) := hv q (by simp [hq])
        rw [grow, ite_eq_right hl, List.mem_append]
        cases he : T x with
        | false =>
          left
          simp only [List.filter_cons, he, Bool.false_eq_true, ite_false] at hk ⊢
          exact ih _ xs sel (by omega) hd h1 hs hk
        | true =>
          right
          have keep : (xs.filter (safeAdd x sel)).filter T = xs.filter T := by
            rw [List.filter_filter]
            apply List.filter_congr
            intro q hq
            cases hqT : T q with
            | false => simp
            | true =>
              simp only [Bool.true_and, List.all_eq_true, safeAdd, Bool.not_eq_true']
              intro z hz
              have z1 := hs z hz
              cases hm : isMid3 3 x q z with
              | false => rfl
              | true => exact False.elim (hcap x h0 z z1.1 q (h1 q hq) he z1.2 hqT
                  (fun ex => hx (ex ▸ hq)) hm)
          have hlen := List.length_filter_le (safeAdd x sel) xs
          have nd : (xs.filter (safeAdd x sel)).Nodup :=
            hd.sublist (List.filter_sublist)
          have hs' : ∀ z ∈ x::sel, z ∈ ptsF3 ∧ T z = true := by
            intro z hz
            rcases List.mem_cons.mp hz with e | h
            · exact e.symm ▸ And.intro h0 he
            · exact hs z h
          simp only [List.filter_cons, he, ite_true, List.length_cons, Nat.succ.injEq] at hk
          have hi' := ih k (xs.filter (safeAdd x sel)) (x::sel) (by omega) nd
            (fun q hq => h1 q (List.mem_filter.mp hq).1) hs' (by rwa [keep])
          rw [keep] at hi'
          simpa [List.filter_cons, he, List.reverse_cons, List.append_assoc] using hi'

def rawCaps (k : Nat) : List (List Pt3) := grow ptsF3.length k ptsF3 []

private theorem filter_card (T : Pt3 → Bool) (l : List Pt3) :
    (l.filter T).length = countList l T := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold countList at *
    cases h : T x <;> simp [h,listSum_cons,ih,Nat.add_comm]

theorem raw_complete {T : Pt3 → Bool} {k : Nat} (hcap : IsCapF3 T)
    (hk : countList ptsF3 T = k) : (ptsF3.filter T).reverse ∈ rawCaps k := by
  have r := grow_complete hcap ptsF3.length k ptsF3 [] (by omega) (by decide +kernel)
    (fun _ h => h) (by simp) (by rw [filter_card,hk])
  simpa only [List.append_nil,rawCaps] using r

def support (xs : List Pt3) (p : Pt3) : Bool := decide (p ∈ xs)

def catalogue (k : Nat) : List Nat :=
  ((rawCaps k).map fun xs => canonCode (support xs)).eraseDups

theorem catalogue_complete {T : Pt3 → Bool} {k : Nat} (hcap : IsCapF3 T)
    (hk : countList ptsF3 T = k) : canonCode T ∈ catalogue k := by
  apply List.mem_eraseDups.mpr
  refine List.mem_map.mpr ⟨_,raw_complete hcap hk, ?_⟩
  apply canon_congr
  intro p hp
  simp [support, List.mem_filter,hp]

end TorusReducible.Plane
