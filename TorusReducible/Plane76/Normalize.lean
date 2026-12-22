-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.Base

@[expose] public section

namespace TorusReducible.Plane
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The affine scalar taking values u,v,w at residues 00,01,22. -/
def af (u v w i j : Nat) := u + i*(2*u+2*v+2*w) + j*(2*u+v)

def high (U V W : Pt3) (i j : Nat) : Pt3 :=
  (af U.1 V.1 W.1 i j, af U.2.1 V.2.1 W.2.1 i j, af U.2.2 V.2.2 W.2.2 i j)

def stepF (p t : Pt3) : Pt3 :=
  ((p.1+t.1)%3,(p.2.1+3*t.2.1)%9,(p.2.2+3*t.2.2)%9)

def shear (U V W p : Pt3) : Pt3 :=
  stepF p (high U V W (p.2.1%3) (p.2.2%3))

theorem shear_mem (U V W p : Pt3) : shear U V W p ∈ grid399Pts := by
  apply mem_grid399Pts.mpr
  exact ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩

theorem shear_low (U V W p : Pt3) : (shear U V W p).2.1%3 = p.2.1%3 ∧
    (shear U V W p).2.2%3 = p.2.2%3 := by
  simp only [shear,stepF]
  omega

theorem shear_inj (U V W : Pt3) {p q : Pt3}
    (hp : p ∈ grid399Pts) (hq : q ∈ grid399Pts) (he : shear U V W p = shear U V W q) :
    p = q := by
  have h := shear_low U V W p
  rw [he] at h
  have hq' := shear_low U V W q
  have h1 : p.2.1%3 = q.2.1%3 := h.1.symm.trans hq'.1
  have h2 : p.2.2%3 = q.2.2%3 := h.2.symm.trans hq'.2
  simp only [shear,h1,h2,stepF,Prod.mk.injEq] at he
  have hp' := mem_grid399Pts.mp hp
  have hq'' := mem_grid399Pts.mp hq
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

private theorem mulMid (p q r t : Nat) (h : (p+q)%3 = (2*r)%3) :
    (p*t + q*t)%3 = (2*(r*t))%3 := by
  rw [← Nat.add_mul, ← Nat.mul_assoc]
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

private theorem afMid (p q r s t u a b c : Nat)
    (h1 : (p+q)%3 = (2*r)%3) (h2 : (s+t)%3 = (2*u)%3) :
    (af a b c p s + af a b c q t)%3 = (2*af a b c r u)%3 := by
  have hx := mulMid p q r (2*a+2*b+2*c) h1
  have hy := mulMid s t u (2*a+b) h2
  unfold af
  omega

theorem shear_mid (U V W x z y : Pt3) (h : isMid399 x z y = true) :
    isMid399 (shear U V W x) (shear U V W z) (shear U V W y) = true := by
  simp only [isMid399,Bool.and_eq_true,decide_eq_true_eq] at h
  have h1 : (x.2.1%3+z.2.1%3)%3 = (2*(y.2.1%3))%3 := by omega
  have h2 : (x.2.2%3+z.2.2%3)%3 = (2*(y.2.2%3))%3 := by omega
  have mx := afMid _ _ _ _ _ _ U.1 V.1 W.1 h1 h2
  have my := afMid _ _ _ _ _ _ U.2.1 V.2.1 W.2.1 h1 h2
  have mz := afMid _ _ _ _ _ _ U.2.2 V.2.2 W.2.2 h1 h2
  unfold isMid399
  rw [Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨decide_eq_true ?_,decide_eq_true ?_⟩,decide_eq_true ?_⟩ <;>
    simp only [shear, stepF, high] <;> omega

theorem shear_red (U V W : Pt3) {S : Pt3 → Bool}
    (h : IsMidpointReducible c3c9c9Space S) :
    IsMidpointReducible c3c9c9Space (fun p => S (shear U V W p)) :=
  isMidpointReducible_pullback (M₁ := c3c9c9Space) (M₂ := c3c9c9Space) (shear U V W)
    (fun p _ => shear_mem U V W p) (fun _ hp _ hq => shear_inj U V W hp hq)
    (fun x _ z _ y _ => shear_mid U V W x z y) S h

def move3 (p t : Pt3) : Pt3 :=
  ((p.1+t.1)%3,(p.2.1+t.2.1)%3,(p.2.2+t.2.2)%3)

theorem shear_embed (U V W : Pt3) (a b : Nat) (ha : a < 3) (hb : b < 3) (p : Pt3) :
    shear U V W (embed a b p) = embed a b (move3 p (high U V W a b)) := by
  have h1 : (embed a b p).2.1%3 = a := by simp only [embed]; omega
  have h2 : (embed a b p).2.2%3 = b := by simp only [embed]; omega
  unfold shear
  rw [h1,h2]
  simp only [embed,move3,stepF,Prod.mk.injEq,true_and]
  omega

def movedBoard (U V W : Pt3) (B : Board) : Board :=
  writeBoard (fun p => readBoard B (shear U V W p))

theorem moved_read (U V W : Pt3) (B : Board) (p : Pt3) :
    readBoard (movedBoard U V W B) p = readBoard B (shear U V W p) := by
  have eh : shear U V W (p.1%3,p.2.1%9,p.2.2%9) = shear U V W p := by
    have ea : p.2.1%9%3 = p.2.1%3 := by omega
    have eb : p.2.2%9%3 = p.2.2%3 := by omega
    simp only [shear,ea,eb,stepF,Prod.mk.injEq]
    omega
  change readBoard B (shear U V W (p.1%3,p.2.1%9,p.2.2%9)) = _
  rw [eh]

def sliceAt (B : Board) (a b : Nat) (p : Pt3) := readBoard B (embed a b p)

theorem moved_slice (U V W : Pt3) (B : Board) (a b : Nat) (ha : a < 3) (hb : b < 3) :
    sliceAt (movedBoard U V W B) a b =
      fun p => sliceAt B a b (move3 p (high U V W a b)) := by
  funext p
  unfold sliceAt
  rw [moved_read,shear_embed U V W a b ha hb]

theorem moved_size (U V W : Pt3) (B : Board) (a b : Nat) (ha : a < 3) (hb : b < 3) :
    planeFibreCount (readBoard (movedBoard U V W B)) a b = planeFibreCount (readBoard B) a b := by
  change countList ptsF3 (sliceAt _ _ _) = countList ptsF3 (sliceAt B a b)
  rw [moved_slice U V W B a b ha hb]
  let t := high U V W a b
  let nt : Pt3 := (2*t.1, 2*t.2.1, 2*t.2.2)
  refine countList_bijection ptsF3 ptsF3 (nodup_grid3Pts 3) (nodup_grid3Pts 3)
    (fun p => move3 p t) (fun p => move3 p nt) ?_ ?_ ?_ ?_ _ _ (fun p _ => rfl)
  · intro p _
    exact mem_ptsF3.mpr ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩
  · intro p _
    exact mem_ptsF3.mpr ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩
  · intro p hp
    have h := mem_ptsF3.mp hp
    simp only [move3,nt]
    exact Prod.ext (by simp only; omega) (Prod.ext (by simp only; omega) (by simp only; omega))
  · intro p hp
    have h := mem_ptsF3.mp hp
    simp only [move3,nt]
    exact Prod.ext (by simp only; omega) (Prod.ext (by simp only; omega) (by simp only; omega))

theorem moved_pass (U V W : Pt3) (B : Board) (h : passes B = true) :
    passes (movedBoard U V W B) = true := by
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
  constructor
  · have aux := moved_size U V W B
    unfold sizes
    rw [aux 0 0 (by decide) (by decide), aux 0 1 (by decide) (by decide),
        aux 0 2 (by decide) (by decide), aux 1 0 (by decide) (by decide),
        aux 1 1 (by decide) (by decide), aux 1 2 (by decide) (by decide),
        aux 2 0 (by decide) (by decide), aux 2 1 (by decide) (by decide),
        aux 2 2 (by decide) (by decide)]
    exact h.1
  · intro ids hi
    apply (test_sound _ _).mpr
    have hp := shear_red U V W ((test_sound _ _).mp (h.2 ids hi))
    refine isMidpointReducible_subset ?_ hp
    intro p _ h'
    have hl := shear_low U V W p
    simp only [restrictTo, moved_read, hl.1, hl.2] at h' ⊢
    exact h'

/-- A predicate R of k and T chooses at least one translate in every cap class. -/
def Representatives (R : Nat → (Pt3 → Bool) → Prop) : Prop :=
  ∀ k : Nat, k = 8 ∨ k = 9 → ∀ T : Pt3 → Bool, IsCapF3 T →
    countList ptsF3 T = k → ∃ t : Pt3, R k (fun p => T (move3 p t))

/-- The 00 and 01 corners and the 22 centre are independently normalized. -/
def NormalizedExclusion (R : Nat → (Pt3 → Bool) → Prop) : Prop :=
  ∀ B : Board, passes B = true →
    R 9 (sliceAt B 0 0) → R 9 (sliceAt B 0 1) → R 8 (sliceAt B 2 2) → False

theorem normalize_three {R : Nat → (Pt3 → Bool) → Prop} (rep : Representatives R)
    {B : Board} (h : passes B = true) :
    ∃ B' : Board, passes B' = true ∧
      R 9 (sliceAt B' 0 0) ∧ R 9 (sliceAt B' 0 1) ∧ R 8 (sliceAt B' 2 2) := by
  have hv := h
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq, sizes,List.cons.injEq] at hv
  have h0 : countList ptsF3 (sliceAt B 0 0) = 9 := hv.1.1
  have h1 : countList ptsF3 (sliceAt B 0 1) = 9 := hv.1.2.1
  have h8 : countList ptsF3 (sliceAt B 2 2) = 8 := hv.1.2.2.2.2.2.2.2.2.1
  obtain ⟨U,hu⟩ := rep 9 (by decide) _ (passing_cap h 0 0 (by decide) (by decide)) h0
  obtain ⟨V,hv'⟩ := rep 9 (by decide) _ (passing_cap h 0 1 (by decide) (by decide)) h1
  obtain ⟨W,hw⟩ := rep 8 (by decide) _ (passing_cap h 2 2 (by decide) (by decide)) h8
  refine ⟨movedBoard U V W B, moved_pass U V W B h, ?_, ?_, ?_⟩
  · rw [moved_slice U V W B 0 0 (by decide) (by decide)]
    have ht : ∀ p, move3 p (high U V W 0 0) = move3 p U := by
      intro p; simp only [move3,high,af,Nat.zero_mul,Nat.add_zero]
    simp only [ht]
    exact hu
  · rw [moved_slice U V W B 0 1 (by decide) (by decide)]
    have ht : ∀ p, move3 p (high U V W 0 1) = move3 p V := by
      intro p; simp only [move3,high,af,Prod.mk.injEq]; omega
    simp only [ht]
    exact hv'
  · rw [moved_slice U V W B 2 2 (by decide) (by decide)]
    have ht : ∀ p, move3 p (high U V W 2 2) = move3 p W := by
      intro p; simp only [move3,high,af,Prod.mk.injEq]; omega
    simp only [ht]
    exact hw

theorem local_of_normalized {R : Nat → (Pt3 → Bool) → Prop}
    (rep : Representatives R) (hc : NormalizedExclusion R) : LocalExclusion := by
  intro B
  cases h : passes B with
  | false => rfl
  | true =>
    obtain ⟨B',hp,h0,h1,h8⟩ := normalize_three rep h
    exact False.elim (hc B' hp h0 h1 h8)

theorem noPlane76_of_normalized {R : Nat → (Pt3 → Bool) → Prop}
    (rep : Representatives R) (hc : NormalizedExclusion R) : NoPlane76 :=
  noPlane76_of_local (local_of_normalized rep hc)

end TorusReducible.Plane
