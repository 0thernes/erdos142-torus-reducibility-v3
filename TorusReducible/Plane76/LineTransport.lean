-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.Cap8Bridge

@[expose] public section

/-!
Pure-kernel affine translation (`shiftMask`), 432-element stabilizer group (`grpMask`),
linear line transport (`transMask` / `transInvMask`), and `locPeels` ↔ `¬ LineCore1` bridge
for all six lines of `Blocks.six`.
-/

namespace TorusReducible.Plane.Closure

set_option maxRecDepth 32768
set_option maxHeartbeats 40000000

/-! ### 1. Translations `shiftMask`, `canonMask`, `alignMask`, and cap rigidity -/

def shiftMask (m t : Nat) : Nat :=
  orRange (fun i => if m.testBit i then 1 <<< addIdx i t else 0) 27

theorem shiftMask_lt (m t : Nat) : shiftMask m t < 134217728 := by
  unfold shiftMask orRange
  have aux : ∀ l : List Nat,
      orList (fun i => if m.testBit i then 1 <<< addIdx i t else 0) l < 134217728 := by
    intro l
    induction l with
    | nil => unfold orList; decide
    | cons x xs ih =>
      unfold orList
      refine Nat.or_lt_two_pow (n := 27) ?_ ih
      split
      · exact one_shl_lt_27 (addIdx_lt _ _)
      · decide
  exact aux (List.range 27)

theorem shiftMask_testBit {m t j : Nat} (hj : j < 27) :
    (shiftMask m t).testBit j = m.testBit (addIdx j (negIdx t)) := by
  unfold shiftMask orRange
  cases h : m.testBit (addIdx j (negIdx t)) with
  | true =>
    apply (orList_testBit _ (List.range 27) j).mpr
    refine ⟨addIdx j (negIdx t), List.mem_range.mpr (addIdx_lt _ _), ?_⟩
    rw [ite_eq_left h, testBit_one_shl]
    have hcan : addIdx (addIdx j (negIdx t)) t = j := by
      rw [addIdx_assoc, addIdx_comm (negIdx t) t, addIdx_neg_self, addIdx_zero_right hj]
    rw [hcan, decide_eq_true rfl]
  | false =>
    cases hb : (orList (fun i => if m.testBit i then 1 <<< addIdx i t else 0) (List.range 27)).testBit j with
    | false => rfl
    | true =>
      obtain ⟨i, hi, hib⟩ := (orList_testBit _ (List.range 27) j).mp hb
      have hi' := List.mem_range.mp hi
      split at hib
      · rename_i hbit
        rw [testBit_one_shl, decide_eq_true_eq] at hib
        have heq : i = addIdx j (negIdx t) := by rw [← hib, addIdx_cancel hi' t]
        rw [heq, h] at hbit; cases hbit
      · simp at hib

theorem eq_of_bits27 {a b : Nat} (ha : a < 134217728) (hb : b < 134217728)
    (h : ∀ i < 27, a.testBit i = b.testBit i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 27
  · exact h i hi
  · have hpow : 2 ^ 27 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hpow)]

theorem negIdx_add (a b : Nat) : negIdx (addIdx a b) = addIdx (negIdx a) (negIdx b) := by
  unfold negIdx
  rw [addIdx_assoc, ← addIdx_assoc b a b, addIdx_comm b a, addIdx_assoc a b b, ← addIdx_assoc]

theorem negIdx_negIdx {a : Nat} (ha : a < 27) : negIdx (negIdx a) = a := by
  have h : (List.range 27).all (fun x => decide (negIdx (negIdx x) = x)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h a (List.mem_range.mpr ha))

theorem shiftMask_comp {m t u : Nat} :
    shiftMask (shiftMask m t) u = shiftMask m (addIdx t u) := by
  apply eq_of_bits27 (shiftMask_lt _ _) (shiftMask_lt _ _)
  intro j hj
  rw [shiftMask_testBit hj, shiftMask_testBit (addIdx_lt _ _), shiftMask_testBit hj,
      addIdx_assoc, negIdx_add, addIdx_comm (negIdx t) (negIdx u)]

theorem shiftMask_zero {m : Nat} (hm : m < 134217728) : shiftMask m 0 = m := by
  apply eq_of_bits27 (shiftMask_lt _ _) hm
  intro j hj
  rw [shiftMask_testBit hj]
  have hz : negIdx 0 = 0 := rfl
  rw [hz, addIdx_zero_right hj]

def canonMask (m : Nat) : Nat :=
  (List.range 27).foldl (fun acc t => Nat.min acc (shiftMask m t)) m

def alignMask (fromM toM : Nat) : Nat :=
  ((List.range 27).find? (fun t => shiftMask fromM t == toM)).getD 0

private theorem foldl_min_le (f : Nat → Nat) (xs : List Nat) (acc : Nat) :
    xs.foldl (fun a x => Nat.min a (f x)) acc ≤ acc ∧
    ∀ x ∈ xs, xs.foldl (fun a y => Nat.min a (f y)) acc ≤ f x := by
  induction xs generalizing acc with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons y ys ih =>
    have h1 := ih (Nat.min acc (f y))
    refine ⟨Nat.le_trans h1.1 (Nat.min_le_left _ _), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.le_trans h1.1 (Nat.min_le_right _ _)
    · exact h1.2 x hx'

private theorem foldl_min_mem (f : Nat → Nat) (xs : List Nat) (acc : Nat) :
    xs.foldl (fun a x => Nat.min a (f x)) acc = acc ∨
    ∃ x ∈ xs, xs.foldl (fun a y => Nat.min a (f y)) acc = f x := by
  induction xs generalizing acc with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases ih (Nat.min acc (f y)) with h | ⟨x, hx, heq⟩
    · by_cases hle : acc ≤ f y
      · left; rw [h]; unfold Nat.min; exact Nat.min_eq_left hle
      · right; exact ⟨y, List.mem_cons_self .., by rw [h]; unfold Nat.min; exact Nat.min_eq_right (Nat.le_of_not_le hle)⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem y hx, heq⟩

theorem canonMask_le {m t : Nat} (ht : t < 27) : canonMask m ≤ shiftMask m t :=
  (foldl_min_le (shiftMask m) (List.range 27) m).2 t (List.mem_range.mpr ht)

theorem shift_exists_canon {m : Nat} (hm : m < 134217728) :
    ∃ t < 27, shiftMask m t = canonMask m := by
  rcases foldl_min_mem (shiftMask m) (List.range 27) m with h | ⟨t, ht, heq⟩
  · exact ⟨0, by decide, (shiftMask_zero hm).trans h.symm⟩
  · exact ⟨t, List.mem_range.mp ht, heq.symm⟩

theorem canonMask_shift {m t : Nat} (hm : m < 134217728) :
    canonMask (shiftMask m t) = canonMask m := by
  apply Nat.le_antisymm
  · obtain ⟨u, hu, heq⟩ := shift_exists_canon hm
    have hle := canonMask_le (m := shiftMask m t) (t := addIdx (negIdx t) u) (addIdx_lt _ _)
    rw [shiftMask_comp] at hle
    have hc : addIdx t (addIdx (negIdx t) u) = u := by
      rw [← addIdx_assoc, addIdx_neg_self, addIdx_comm 0 u, addIdx_zero_right hu]
    rw [hc, heq] at hle
    exact hle
  · obtain ⟨u, _, heq⟩ := shift_exists_canon (shiftMask_lt m t)
    rw [shiftMask_comp] at heq
    rw [← heq]
    exact canonMask_le (addIdx_lt t u)

theorem capCode_lt_27 (T : Pt3 → Bool) : capCode T < 134217728 := by
  have hi : capCode (fun _ => true) < 134217728 := by decide +kernel
  refine Nat.lt_of_le_of_lt (listSum_le ?_) hi
  intro p _
  cases T p <;> simp

theorem capCode_shift {T : Pt3 → Bool} {t : Nat} (ht : t < 27) :
    capCode (fun p => T (plusPoint p (FormBridge.pt t))) = shiftMask (capCode T) (negIdx t) := by
  apply eq_of_bits27 (capCode_lt_27 _) (shiftMask_lt _ _)
  intro j hj
  have hpt := FormBridge.memPt hj
  have h1 := capCode_bit (fun p => T (plusPoint p (FormBridge.pt t))) hpt
  rw [FormBridge.ptIndex hj] at h1
  rw [h1, shiftMask_testBit hj, negIdx_negIdx ht]
  have hadd : plusPoint (FormBridge.pt j) (FormBridge.pt t) = FormBridge.pt (addIdx j t) := by
    unfold plusPoint FormBridge.pt addIdx
    simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩
  rw [hadd]
  have h2 := capCode_bit T (FormBridge.memPt (addIdx_lt j t))
  rw [FormBridge.ptIndex (addIdx_lt j t)] at h2
  exact h2.symm

private theorem pt_capIndex {p : Pt3} (hp : p ∈ ptsF3) : FormBridge.pt (capIndex p) = p := by
  rcases p with ⟨x, y, z⟩
  obtain ⟨h1, h2, h3⟩ := mem_ptsF3.mp hp
  dsimp only at h1 h2 h3
  unfold FormBridge.pt capIndex
  simp only [Prod.mk.injEq]
  exact ⟨by omega, by omega, by omega⟩

theorem canonMask_eq_canonCode (T : Pt3 → Bool) : canonMask (capCode T) = canonCode T := by
  apply Nat.le_antisymm
  · obtain ⟨t, ht, heq⟩ := canon_witness T
    have htLt : capIndex t < 27 := by obtain ⟨h1, h2, h3⟩ := mem_ptsF3.mp ht; unfold capIndex; omega
    have hpt : FormBridge.pt (capIndex t) = t := pt_capIndex ht
    have hs := capCode_shift (T := T) htLt
    rw [hpt] at hs
    change capCode (fun p => T (plusPoint p t)) = canonCode T at heq
    rw [← heq, hs]
    exact canonMask_le (negIdx_lt _)
  · obtain ⟨t, ht, heq⟩ := shift_exists_canon (capCode_lt_27 T)
    rw [← heq]
    have hle := canon_min T (FormBridge.pt (negIdx t)) (FormBridge.memPt (negIdx_lt t))
    rw [capCode_shift (negIdx_lt t), negIdx_negIdx ht] at hle
    exact hle

private theorem negSum_step_eq :
    (List.range 27).all (fun i => (List.range 27).all (fun d =>
      decide (negSumIdx i (addIdx i (negIdx d)) = addIdx (addIdx i (negIdx d)) (negIdx d)))) = true := by
  decide +kernel

theorem cap_shift_unique {m t1 t2 : Nat} (hcap : IsCapMask m)
    (hne : ∃ i < 27, m.testBit i = true)
    (ht1 : t1 < 27) (ht2 : t2 < 27) (heq : shiftMask m t1 = shiftMask m t2) : t1 = t2 := by
  by_cases h12 : t1 = t2
  · exact h12
  · let d := addIdx t1 (negIdx t2)
    have hdLt : d < 27 := addIdx_lt _ _
    have hdNe : d ≠ 0 := by
      intro hd0
      have : t1 = t2 := by
        have h := addIdx_cancel ht1 (negIdx t2)
        change addIdx d (negIdx (negIdx t2)) = t1 at h
        rw [hd0, negIdx_negIdx ht2, addIdx_comm 0 t2, addIdx_zero_right ht2] at h
        exact h.symm
      exact h12 this
    have hinv : shiftMask m d = m := by
      have h := congrArg (fun x => shiftMask x (negIdx t2)) heq
      rw [shiftMask_comp, shiftMask_comp, addIdx_neg_self, shiftMask_zero hcap.1] at h
      exact h
    obtain ⟨i, hi, hmi⟩ := hne
    have hm1 : m.testBit (addIdx i (negIdx d)) = true := by
      have hb := congrArg (fun x => x.testBit i) hinv
      rw [shiftMask_testBit hi] at hb
      exact hb.trans hmi
    have hm2 : m.testBit (addIdx (addIdx i (negIdx d)) (negIdx d)) = true := by
      have hb := congrArg (fun x => x.testBit (addIdx i (negIdx d))) hinv
      rw [shiftMask_testBit (addIdx_lt _ _)] at hb
      exact hb.trans hm1
    have hne_ij : i ≠ addIdx i (negIdx d) := by
      intro e
      have h0 : negIdx d = 0 := by
        have h := congrArg (fun x => addIdx x (negIdx i)) e
        rw [addIdx_neg_self, addIdx_comm i (negIdx d), addIdx_assoc, addIdx_neg_self,
            addIdx_zero_right (negIdx_lt d)] at h
        exact h.symm
      have hd0 : d = 0 := by
        have := congrArg negIdx h0
        rw [negIdx_negIdx hdLt] at this
        exact this
      exact hdNe hd0
    have hthird : negSumIdx i (addIdx i (negIdx d)) = addIdx (addIdx i (negIdx d)) (negIdx d) :=
      of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp negSum_step_eq i (List.mem_range.mpr hi))
        d (List.mem_range.mpr hdLt))
    have hbad := hcap.2 i hi (addIdx i (negIdx d)) (addIdx_lt _ _) hmi hm1 hne_ij
    rw [hthird, hm2] at hbad
    cases hbad

theorem alignMask_eq {m toM t : Nat} (hcap : IsCapMask m)
    (hne : ∃ i < 27, m.testBit i = true)
    (ht : t < 27) (heq : shiftMask m t = toM) : alignMask m toM = t := by
  unfold alignMask
  cases hf : (List.range 27).find? (fun s => shiftMask m s == toM) with
  | none =>
    have hnone := List.find?_eq_none.mp hf t (List.mem_range.mpr ht)
    rw [heq, beq_self_eq_true] at hnone
    exact False.elim (hnone rfl)
  | some s =>
    have hsMem : s ∈ List.range 27 := List.mem_of_find?_eq_some hf
    have hfs : (shiftMask m s == toM) = true := List.find?_some (p := fun s => shiftMask m s == toM) hf
    have hsEq : shiftMask m s = toM := beq_iff_eq.mp hfs
    exact cap_shift_unique hcap hne (List.mem_range.mp hsMem) ht (hsEq.trans heq.symm)

private theorem addIdx_shift_triple (a b c t0 t1 t2 : Nat) :
    addIdx (addIdx (addIdx a t0) (addIdx b t1)) (addIdx c t2) =
      addIdx (addIdx (addIdx a b) c) (addIdx (addIdx t0 t1) t2) := by
  have h1 : addIdx (addIdx a t0) (addIdx b t1) = addIdx (addIdx a b) (addIdx t0 t1) := by
    rw [addIdx_assoc, ← addIdx_assoc t0 b t1, addIdx_comm t0 b, addIdx_assoc b t0 t1, ← addIdx_assoc]
  rw [h1, addIdx_assoc, ← addIdx_assoc (addIdx t0 t1) c t2, addIdx_comm (addIdx t0 t1) c,
      addIdx_assoc c (addIdx t0 t1) t2, ← addIdx_assoc]

theorem lineCore1_shift_mp {a b c t0 t1 t2 : Nat} (ht : addIdx (addIdx t0 t1) t2 = 0)
    (h : LineCore1 a b c) : LineCore1 (shiftMask a t0) (shiftMask b t1) (shiftMask c t2) := by
  obtain ⟨x, y, z, hx, hy, hz, ⟨i0, hi0, hxi0⟩, ⟨j0, hj0, hyj0⟩, ⟨k0, hk0, hzk0⟩, hcx, hcy, hcz⟩ := h
  refine ⟨shiftMask x t0, shiftMask y t1, shiftMask z t2, ?_, ?_, ?_,
    ⟨addIdx i0 t0, addIdx_lt _ _, by rw [shiftMask_testBit (addIdx_lt _ _), addIdx_cancel hi0 t0]; exact hxi0⟩,
    ⟨addIdx j0 t1, addIdx_lt _ _, by rw [shiftMask_testBit (addIdx_lt _ _), addIdx_cancel hj0 t1]; exact hyj0⟩,
    ⟨addIdx k0 t2, addIdx_lt _ _, by rw [shiftMask_testBit (addIdx_lt _ _), addIdx_cancel hk0 t2]; exact hzk0⟩,
    ?_, ?_, ?_⟩
  · intro i hi h1; rw [shiftMask_testBit hi] at h1 ⊢; exact hx _ (addIdx_lt _ _) h1
  · intro j hj h1; rw [shiftMask_testBit hj] at h1 ⊢; exact hy _ (addIdx_lt _ _) h1
  · intro k hk h1; rw [shiftMask_testBit hk] at h1 ⊢; exact hz _ (addIdx_lt _ _) h1
  · intro i hi hxi
    rw [shiftMask_testBit hi] at hxi
    obtain ⟨j, hj, k, hk, hyj, hzk, hsum⟩ := hcx _ (addIdx_lt _ _) hxi
    refine ⟨addIdx j t1, addIdx_lt _ _, addIdx k t2, addIdx_lt _ _,
      by rw [shiftMask_testBit (addIdx_lt _ _), addIdx_cancel hj t1]; exact hyj,
      by rw [shiftMask_testBit (addIdx_lt _ _), addIdx_cancel hk t2]; exact hzk, ?_⟩
    have hi_eq : i = addIdx (addIdx i (negIdx t0)) t0 := by
      rw [addIdx_assoc, addIdx_comm (negIdx t0) t0, addIdx_neg_self, addIdx_zero_right hi]
    conv => lhs; rw [hi_eq]
    rw [addIdx_shift_triple, hsum, ht]; rfl
  · intro j hj hyj
    rw [shiftMask_testBit hj] at hyj
    obtain ⟨i, hi, k, hk, hxi, hzk, hsum⟩ := hcy _ (addIdx_lt _ _) hyj
    refine ⟨addIdx i t0, addIdx_lt _ _, addIdx k t2, addIdx_lt _ _,
      by rw [shiftMask_testBit (addIdx_lt _ _), addIdx_cancel hi t0]; exact hxi,
      by rw [shiftMask_testBit (addIdx_lt _ _), addIdx_cancel hk t2]; exact hzk, ?_⟩
    have hj_eq : j = addIdx (addIdx j (negIdx t1)) t1 := by
      rw [addIdx_assoc, addIdx_comm (negIdx t1) t1, addIdx_neg_self, addIdx_zero_right hj]
    conv => lhs; rw [hj_eq]
    rw [addIdx_shift_triple, hsum, ht]; rfl
  · intro k hk hzk
    rw [shiftMask_testBit hk] at hzk
    obtain ⟨i, hi, j, hj, hxi, hyj, hsum⟩ := hcz _ (addIdx_lt _ _) hzk
    refine ⟨addIdx i t0, addIdx_lt _ _, addIdx j t1, addIdx_lt _ _,
      by rw [shiftMask_testBit (addIdx_lt _ _), addIdx_cancel hi t0]; exact hxi,
      by rw [shiftMask_testBit (addIdx_lt _ _), addIdx_cancel hj t1]; exact hyj, ?_⟩
    have hk_eq : k = addIdx (addIdx k (negIdx t2)) t2 := by
      rw [addIdx_assoc, addIdx_comm (negIdx t2) t2, addIdx_neg_self, addIdx_zero_right hk]
    conv => lhs; rw [hk_eq]
    rw [addIdx_shift_triple, hsum, ht]; rfl

/-! ### 2. 432-element stabilizer group `G = { L ∈ GL₃(𝔽₃) : L(0,0,1) = (0,0,1) }` -/

def grpPt (g1 g2 v : Nat) : Nat :=
  let x := v / 9
  let y := (v / 3) % 3
  let z := v % 3
  (((x * (g1 / 9) + y * (g2 / 9)) % 3) * 9) +
  (((x * ((g1 / 3) % 3) + y * ((g2 / 3) % 3)) % 3) * 3) +
  ((x * (g1 % 3) + y * (g2 % 3) + z) % 3)

def grpMask (g1 g2 m : Nat) : Nat :=
  orRange (fun v => if m.testBit v then 1 <<< grpPt g1 g2 v else 0) 27

def grpPairInv (g1 g2 ig1 ig2 : Nat) : Bool :=
  (List.range 27).all fun v =>
    (grpPt g1 g2 (grpPt ig1 ig2 v) == v) && (grpPt ig1 ig2 (grpPt g1 g2 v) == v)

theorem grpPt_lt (g1 g2 v : Nat) : grpPt g1 g2 v < 27 := by
  unfold grpPt; dsimp only; omega

theorem grpPt_one (g1 g2 : Nat) : grpPt g1 g2 1 = 1 := by
  unfold grpPt; simp

theorem grpPt_zero (g1 g2 : Nat) : grpPt g1 g2 0 = 0 := by
  unfold grpPt; simp

theorem grpPt_two (g1 g2 : Nat) : grpPt g1 g2 2 = 2 := by
  unfold grpPt; simp

theorem grpPt_add (g1 g2 u v : Nat) :
    grpPt g1 g2 (addIdx u v) = addIdx (grpPt g1 g2 u) (grpPt g1 g2 v) := by
  unfold grpPt addIdx
  have hx : ((u / 9 + v / 9) % 3 * (g1 / 9) + (u / 3 % 3 + v / 3 % 3) % 3 * (g2 / 9)) % 3 =
      ((u / 9 * (g1 / 9) + u / 3 % 3 * (g2 / 9)) % 3 +
       (v / 9 * (g1 / 9) + v / 3 % 3 * (g2 / 9)) % 3) % 3 := by
    rw [Nat.add_mod, Nat.mul_mod ((u / 9 + v / 9) % 3), Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_mod ((u / 3 % 3 + v / 3 % 3) % 3), Nat.mod_mod, ← Nat.mul_mod,
        ← Nat.add_mod, Nat.add_mul, Nat.add_mul]
    rw [Nat.add_mod (_ % 3), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    have : u / 9 * (g1 / 9) + v / 9 * (g1 / 9) + (u / 3 % 3 * (g2 / 9) + v / 3 % 3 * (g2 / 9)) =
        u / 9 * (g1 / 9) + u / 3 % 3 * (g2 / 9) + (v / 9 * (g1 / 9) + v / 3 % 3 * (g2 / 9)) := by omega
    rw [this]
  have hy : ((u / 9 + v / 9) % 3 * (g1 / 3 % 3) + (u / 3 % 3 + v / 3 % 3) % 3 * (g2 / 3 % 3)) % 3 =
      ((u / 9 * (g1 / 3 % 3) + u / 3 % 3 * (g2 / 3 % 3)) % 3 +
       (v / 9 * (g1 / 3 % 3) + v / 3 % 3 * (g2 / 3 % 3)) % 3) % 3 := by
    rw [Nat.add_mod, Nat.mul_mod ((u / 9 + v / 9) % 3), Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_mod ((u / 3 % 3 + v / 3 % 3) % 3), Nat.mod_mod, ← Nat.mul_mod,
        ← Nat.add_mod, Nat.add_mul, Nat.add_mul]
    rw [Nat.add_mod (_ % 3), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    have : u / 9 * (g1 / 3 % 3) + v / 9 * (g1 / 3 % 3) + (u / 3 % 3 * (g2 / 3 % 3) + v / 3 % 3 * (g2 / 3 % 3)) =
        u / 9 * (g1 / 3 % 3) + u / 3 % 3 * (g2 / 3 % 3) + (v / 9 * (g1 / 3 % 3) + v / 3 % 3 * (g2 / 3 % 3)) := by omega
    rw [this]
  have hz : ((u / 9 + v / 9) % 3 * (g1 % 3) + (u / 3 % 3 + v / 3 % 3) % 3 * (g2 % 3) + (u % 3 + v % 3) % 3) % 3 =
      ((u / 9 * (g1 % 3) + u / 3 % 3 * (g2 % 3) + u % 3) % 3 +
       (v / 9 * (g1 % 3) + v / 3 % 3 * (g2 % 3) + v % 3) % 3) % 3 := by
    have h1 : (u / 9 + v / 9) % 3 * (g1 % 3) % 3 = (u / 9 * (g1 % 3) + v / 9 * (g1 % 3)) % 3 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul]
    have h2 : (u / 3 % 3 + v / 3 % 3) % 3 * (g2 % 3) % 3 = (u / 3 % 3 * (g2 % 3) + v / 3 % 3 * (g2 % 3)) % 3 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul]
    rw [Nat.add_mod (_ + _), Nat.add_mod (_ * (g1 % 3)), h1, h2, ← Nat.add_mod (u / 9 * (g1 % 3) + _), ← Nat.add_mod,
        Nat.add_mod _ ((u % 3 + v % 3) % 3), Nat.mod_mod, ← Nat.add_mod,
        ← Nat.add_mod (u / 9 * (g1 % 3) + _ + _)]
    have : u / 9 * (g1 % 3) + v / 9 * (g1 % 3) + (u / 3 % 3 * (g2 % 3) + v / 3 % 3 * (g2 % 3)) + (u % 3 + v % 3) =
        u / 9 * (g1 % 3) + u / 3 % 3 * (g2 % 3) + u % 3 + (v / 9 * (g1 % 3) + v / 3 % 3 * (g2 % 3) + v % 3) := by omega
    rw [this]
  have hd9 (a b c : Nat) (ha : a < 3) (hb : b < 3) (hc : c < 3) : (a * 9 + b * 3 + c) / 9 = a := by omega
  have hd3 (a b c : Nat) (ha : a < 3) (hb : b < 3) (hc : c < 3) : (a * 9 + b * 3 + c) / 3 % 3 = b := by omega
  have hm3 (a b c : Nat) (ha : a < 3) (hb : b < 3) (hc : c < 3) : (a * 9 + b * 3 + c) % 3 = c := by omega
  simp only [hd9 _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
    hd3 _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
    hm3 _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  rw [hx, hy, hz]

theorem grpMask_lt (g1 g2 m : Nat) : grpMask g1 g2 m < 134217728 := by
  unfold grpMask orRange
  have aux : ∀ l : List Nat,
      orList (fun v => if m.testBit v then 1 <<< grpPt g1 g2 v else 0) l < 134217728 := by
    intro l
    induction l with
    | nil => unfold orList; decide
    | cons x xs ih =>
      unfold orList
      refine Nat.or_lt_two_pow (n := 27) ?_ ih
      split
      · exact one_shl_lt_27 (grpPt_lt _ _ _)
      · decide
  exact aux (List.range 27)

theorem grpMask_testBit {g1 g2 ig1 ig2 m u : Nat}
    (hinv : grpPairInv g1 g2 ig1 ig2 = true) (hu : u < 27) :
    (grpMask g1 g2 m).testBit u = m.testBit (grpPt ig1 ig2 u) := by
  have hrl := fun v hv => Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hinv v (List.mem_range.mpr hv))
  unfold grpMask orRange
  cases h : m.testBit (grpPt ig1 ig2 u) with
  | true =>
    apply (orList_testBit _ (List.range 27) u).mpr
    refine ⟨grpPt ig1 ig2 u, List.mem_range.mpr (grpPt_lt _ _ _), ?_⟩
    rw [ite_eq_left h, testBit_one_shl, beq_iff_eq.mp (hrl u hu).1, decide_eq_true rfl]
  | false =>
    cases hb : (orList (fun v => if m.testBit v then 1 <<< grpPt g1 g2 v else 0) (List.range 27)).testBit u with
    | false => rfl
    | true =>
      obtain ⟨v, hv, hvb⟩ := (orList_testBit _ (List.range 27) u).mp hb
      have hv' := List.mem_range.mp hv
      split at hvb
      · rename_i hbit
        rw [testBit_one_shl, decide_eq_true_eq] at hvb
        have heq : v = grpPt ig1 ig2 u := by rw [← hvb, beq_iff_eq.mp (hrl v hv').2]
        rw [heq, h] at hbit; cases hbit
      · simp at hvb

theorem grpMask_inv {g1 g2 ig1 ig2 m : Nat}
    (hinv : grpPairInv g1 g2 ig1 ig2 = true) (hm : m < 134217728) :
    grpMask g1 g2 (grpMask ig1 ig2 m) = m := by
  have hinv' : grpPairInv ig1 ig2 g1 g2 = true := by
    unfold grpPairInv at hinv ⊢
    apply List.all_eq_true.mpr; intro v hv
    have h := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hinv v hv)
    exact Bool.and_eq_true _ _ |>.mpr ⟨h.2, h.1⟩
  have hrl := fun v hv => Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hinv v (List.mem_range.mpr hv))
  apply eq_of_bits27 (grpMask_lt _ _ _) hm
  intro u hu
  rw [grpMask_testBit hinv hu, grpMask_testBit hinv' (grpPt_lt _ _ _), beq_iff_eq.mp (hrl u hu).1]

theorem lineCore1_grp_mp {g1 g2 ig1 ig2 a b c : Nat}
    (hinv : grpPairInv g1 g2 ig1 ig2 = true) (h : LineCore1 a b c) :
    LineCore1 (grpMask g1 g2 a) (grpMask g1 g2 b) (grpMask g1 g2 c) := by
  have hrl := fun v hv => Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hinv v (List.mem_range.mpr hv))
  obtain ⟨x, y, z, hx, hy, hz, ⟨i0, hi0, hxi0⟩, ⟨j0, hj0, hyj0⟩, ⟨k0, hk0, hzk0⟩, hcx, hcy, hcz⟩ := h
  refine ⟨grpMask g1 g2 x, grpMask g1 g2 y, grpMask g1 g2 z, ?_, ?_, ?_,
    ⟨grpPt g1 g2 i0, grpPt_lt _ _ _, by rw [grpMask_testBit hinv (grpPt_lt _ _ _), beq_iff_eq.mp (hrl i0 hi0).2]; exact hxi0⟩,
    ⟨grpPt g1 g2 j0, grpPt_lt _ _ _, by rw [grpMask_testBit hinv (grpPt_lt _ _ _), beq_iff_eq.mp (hrl j0 hj0).2]; exact hyj0⟩,
    ⟨grpPt g1 g2 k0, grpPt_lt _ _ _, by rw [grpMask_testBit hinv (grpPt_lt _ _ _), beq_iff_eq.mp (hrl k0 hk0).2]; exact hzk0⟩,
    ?_, ?_, ?_⟩
  · intro i hi h1; rw [grpMask_testBit hinv hi] at h1 ⊢; exact hx _ (grpPt_lt _ _ _) h1
  · intro j hj h1; rw [grpMask_testBit hinv hj] at h1 ⊢; exact hy _ (grpPt_lt _ _ _) h1
  · intro k hk h1; rw [grpMask_testBit hinv hk] at h1 ⊢; exact hz _ (grpPt_lt _ _ _) h1
  · intro i hi hxi
    rw [grpMask_testBit hinv hi] at hxi
    obtain ⟨j, hj, k, hk, hyj, hzk, hsum⟩ := hcx _ (grpPt_lt _ _ _) hxi
    refine ⟨grpPt g1 g2 j, grpPt_lt _ _ _, grpPt g1 g2 k, grpPt_lt _ _ _,
      by rw [grpMask_testBit hinv (grpPt_lt _ _ _), beq_iff_eq.mp (hrl j hj).2]; exact hyj,
      by rw [grpMask_testBit hinv (grpPt_lt _ _ _), beq_iff_eq.mp (hrl k hk).2]; exact hzk, ?_⟩
    have hi_eq : i = grpPt g1 g2 (grpPt ig1 ig2 i) := (beq_iff_eq.mp (hrl i hi).1).symm
    conv => lhs; rw [hi_eq]
    rw [← grpPt_add, ← grpPt_add, hsum, grpPt_one]
  · intro j hj hyj
    rw [grpMask_testBit hinv hj] at hyj
    obtain ⟨i, hi, k, hk, hxi, hzk, hsum⟩ := hcy _ (grpPt_lt _ _ _) hyj
    refine ⟨grpPt g1 g2 i, grpPt_lt _ _ _, grpPt g1 g2 k, grpPt_lt _ _ _,
      by rw [grpMask_testBit hinv (grpPt_lt _ _ _), beq_iff_eq.mp (hrl i hi).2]; exact hxi,
      by rw [grpMask_testBit hinv (grpPt_lt _ _ _), beq_iff_eq.mp (hrl k hk).2]; exact hzk, ?_⟩
    have hj_eq : j = grpPt g1 g2 (grpPt ig1 ig2 j) := (beq_iff_eq.mp (hrl j hj).1).symm
    conv => lhs; rw [hj_eq]
    rw [← grpPt_add, ← grpPt_add, hsum, grpPt_two]
  · intro k hk hzk
    rw [grpMask_testBit hinv hk] at hzk
    obtain ⟨i, hi, j, hj, hxi, hyj, hsum⟩ := hcz _ (grpPt_lt _ _ _) hzk
    refine ⟨grpPt g1 g2 i, grpPt_lt _ _ _, grpPt g1 g2 j, grpPt_lt _ _ _,
      by rw [grpMask_testBit hinv (grpPt_lt _ _ _), beq_iff_eq.mp (hrl i hi).2]; exact hxi,
      by rw [grpMask_testBit hinv (grpPt_lt _ _ _), beq_iff_eq.mp (hrl j hj).2]; exact hyj, ?_⟩
    have hk_eq : k = grpPt g1 g2 (grpPt ig1 ig2 k) := (beq_iff_eq.mp (hrl k hk).1).symm
    conv => lhs; rw [hk_eq]
    rw [← grpPt_add, ← grpPt_add, hsum, grpPt_zero]

/-! ### 3. Linear line transport `transPt` / `transMask` (`d ∈ {1, 3, 4, 5}`) -/

def transPt (t d : Nat) : Nat :=
  let u := if d == 3 then (t / 9) * 9 + (t / 3) % 3 else (t / 9) * 9 + ((t / 3) % 3) * 3
  match t % 3 with
  | 0 => u
  | 1 => addIdx u d
  | _ => addIdx (addIdx u d) d

def transInvPt (u d : Nat) : Nat :=
  ((List.range 27).find? (fun t => transPt t d == u)).getD 0

def transMask (m d : Nat) : Nat :=
  orRange (fun t => if m.testBit t then 1 <<< transPt t d else 0) 27

def transInvMask (m d : Nat) : Nat :=
  orRange (fun u => if m.testBit u then 1 <<< transInvPt u d else 0) 27

private theorem trans_laws :
    ([1, 3, 4, 5].all fun d =>
      (List.range 27).all fun u =>
        decide (transPt u d < 27 ∧ transInvPt u d < 27 ∧
          transPt (transInvPt u d) d = u ∧ transInvPt (transPt u d) d = u) &&
        ((List.range 27).all fun v =>
          decide (transPt (addIdx u v) d = addIdx (transPt u d) (transPt v d) ∧
                  transInvPt (addIdx u v) d = addIdx (transInvPt u d) (transInvPt v d)))) = true := by
  decide +kernel

theorem transPt_lt {u d : Nat} (hd : d ∈ [1, 3, 4, 5]) (hu : u < 27) : transPt u d < 27 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp trans_laws d hd) u (List.mem_range.mpr hu)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem transInvPt_lt {u d : Nat} (hd : d ∈ [1, 3, 4, 5]) (hu : u < 27) : transInvPt u d < 27 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp trans_laws d hd) u (List.mem_range.mpr hu)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2.1

theorem transPt_inv {u d : Nat} (hd : d ∈ [1, 3, 4, 5]) (hu : u < 27) :
    transPt (transInvPt u d) d = u := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp trans_laws d hd) u (List.mem_range.mpr hu)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2.2.1

theorem transInvPt_inv {u d : Nat} (hd : d ∈ [1, 3, 4, 5]) (hu : u < 27) :
    transInvPt (transPt u d) d = u := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp trans_laws d hd) u (List.mem_range.mpr hu)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2.2.2

theorem transPt_add {u v d : Nat} (hd : d ∈ [1, 3, 4, 5]) (hu : u < 27) (hv : v < 27) :
    transPt (addIdx u v) d = addIdx (transPt u d) (transPt v d) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp trans_laws d hd) u (List.mem_range.mpr hu)
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact (h.2 v (List.mem_range.mpr hv)).1

theorem transInvPt_add {u v d : Nat} (hd : d ∈ [1, 3, 4, 5]) (hu : u < 27) (hv : v < 27) :
    transInvPt (addIdx u v) d = addIdx (transInvPt u d) (transInvPt v d) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp trans_laws d hd) u (List.mem_range.mpr hu)
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact (h.2 v (List.mem_range.mpr hv)).2

theorem transMask_lt {m d : Nat} (hd : d ∈ [1, 3, 4, 5]) : transMask m d < 134217728 := by
  unfold transMask orRange
  have aux : ∀ l : List Nat, (∀ x ∈ l, x < 27) →
      orList (fun t => if m.testBit t then 1 <<< transPt t d else 0) l < 134217728 := by
    intro l hl
    induction l with
    | nil => unfold orList; decide
    | cons x xs ih =>
      unfold orList
      refine Nat.or_lt_two_pow (n := 27) ?_ (ih (fun y hy => hl y (List.mem_cons_of_mem x hy)))
      split
      · exact one_shl_lt_27 (transPt_lt hd (hl x (List.mem_cons_self ..)))
      · decide
  exact aux (List.range 27) (fun _ hx => List.mem_range.mp hx)

theorem transInvMask_lt {m d : Nat} (hd : d ∈ [1, 3, 4, 5]) : transInvMask m d < 134217728 := by
  unfold transInvMask orRange
  have aux : ∀ l : List Nat, (∀ x ∈ l, x < 27) →
      orList (fun u => if m.testBit u then 1 <<< transInvPt u d else 0) l < 134217728 := by
    intro l hl
    induction l with
    | nil => unfold orList; decide
    | cons x xs ih =>
      unfold orList
      refine Nat.or_lt_two_pow (n := 27) ?_ (ih (fun y hy => hl y (List.mem_cons_of_mem x hy)))
      split
      · exact one_shl_lt_27 (transInvPt_lt hd (hl x (List.mem_cons_self ..)))
      · decide
  exact aux (List.range 27) (fun _ hx => List.mem_range.mp hx)

theorem transMask_testBit {m d u : Nat} (hd : d ∈ [1, 3, 4, 5]) (hu : u < 27) :
    (transMask m d).testBit u = m.testBit (transInvPt u d) := by
  unfold transMask orRange
  cases h : m.testBit (transInvPt u d) with
  | true =>
    apply (orList_testBit _ (List.range 27) u).mpr
    refine ⟨transInvPt u d, List.mem_range.mpr (transInvPt_lt hd hu), ?_⟩
    rw [ite_eq_left h, testBit_one_shl, transPt_inv hd hu, decide_eq_true rfl]
  | false =>
    cases hb : (orList (fun t => if m.testBit t then 1 <<< transPt t d else 0) (List.range 27)).testBit u with
    | false => rfl
    | true =>
      obtain ⟨t, ht, htb⟩ := (orList_testBit _ (List.range 27) u).mp hb
      have ht' := List.mem_range.mp ht
      split at htb
      · rename_i hbit
        rw [testBit_one_shl, decide_eq_true_eq] at htb
        have heq : t = transInvPt u d := by rw [← htb, transInvPt_inv hd ht']
        rw [heq, h] at hbit; cases hbit
      · simp at htb

theorem transInvMask_testBit {m d t : Nat} (hd : d ∈ [1, 3, 4, 5]) (ht : t < 27) :
    (transInvMask m d).testBit t = m.testBit (transPt t d) := by
  unfold transInvMask orRange
  cases h : m.testBit (transPt t d) with
  | true =>
    apply (orList_testBit _ (List.range 27) t).mpr
    refine ⟨transPt t d, List.mem_range.mpr (transPt_lt hd ht), ?_⟩
    rw [ite_eq_left h, testBit_one_shl, transInvPt_inv hd ht, decide_eq_true rfl]
  | false =>
    cases hb : (orList (fun u => if m.testBit u then 1 <<< transInvPt u d else 0) (List.range 27)).testBit t with
    | false => rfl
    | true =>
      obtain ⟨u, hu, hub⟩ := (orList_testBit _ (List.range 27) t).mp hb
      have hu' := List.mem_range.mp hu
      split at hub
      · rename_i hbit
        rw [testBit_one_shl, decide_eq_true_eq] at hub
        have heq : u = transPt t d := by rw [← hub, transPt_inv hd hu']
        rw [heq, h] at hbit; cases hbit
      · simp at hub

theorem transMask_transInvMask {m d : Nat} (hd : d ∈ [1, 3, 4, 5]) (hm : m < 134217728) :
    transMask (transInvMask m d) d = m := by
  apply eq_of_bits27 (transMask_lt hd) hm
  intro u hu
  rw [transMask_testBit hd hu, transInvMask_testBit hd (transInvPt_lt hd hu), transPt_inv hd hu]

theorem transMask_shift {m t d : Nat} (hd : d ∈ [1, 3, 4, 5]) (ht : t < 27) :
    transMask (shiftMask m t) d = shiftMask (transMask m d) (transPt t d) := by
  apply eq_of_bits27 (transMask_lt hd) (shiftMask_lt _ _)
  intro u hu
  rw [transMask_testBit hd hu, shiftMask_testBit (transInvPt_lt hd hu),
      shiftMask_testBit hu, transMask_testBit hd (addIdx_lt _ _)]
  have hneg : transInvPt (negIdx (transPt t d)) d = negIdx t := by
    unfold negIdx
    rw [transInvPt_add hd (transPt_lt hd ht) (transPt_lt hd ht), transInvPt_inv hd ht]
  rw [transInvPt_add hd hu (negIdx_lt _), hneg]

/-! ### 4. Cap preservation & `eight_caps_complete_mask` -/

theorem isCapMask_of_capF3 {T : Pt3 → Bool} (hcap : IsCapF3 T) : IsCapMask (capCode T) := by
  refine ⟨capCode_lt_27 T, ?_⟩
  intro i hi j hj hti htj hne
  have hpi := FormBridge.memPt hi
  have hpj := FormBridge.memPt hj
  have hpk := FormBridge.memPt (negSumIdx_lt i j)
  rw [← FormBridge.ptIndex hi, capCode_bit T hpi] at hti
  rw [← FormBridge.ptIndex hj, capCode_bit T hpj] at htj
  rw [← FormBridge.ptIndex (negSumIdx_lt i j), capCode_bit T hpk]
  cases hk : T (FormBridge.pt (negSumIdx i j)) with
  | false => rfl
  | true =>
    have hnePt : FormBridge.pt i ≠ FormBridge.pt j := fun e => hne (by
      have := congrArg capIndex e; rw [FormBridge.ptIndex hi, FormBridge.ptIndex hj] at this; exact this)
    have hmid : isMid3 3 (FormBridge.pt i) (FormBridge.pt j) (FormBridge.pt (negSumIdx i j)) = true := by
      have hall : (List.range 27).all (fun a => (List.range 27).all (fun b =>
          isMid3 3 (FormBridge.pt a) (FormBridge.pt b) (FormBridge.pt (negSumIdx a b)))) = true := by
        decide +kernel
      exact List.all_eq_true.mp (List.all_eq_true.mp hall i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
    exact False.elim (hcap _ hpi _ hpk _ hpj hti hk htj hnePt hmid)

theorem popcount27_eq_countList {m : Nat} :
    popcount27 m = countList ptsF3 (FormBridge.bits m) := by
  have h1 : ∀ l : List Pt3, countList l (FormBridge.bits m) = countBits m (l.map capIndex) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      unfold countList at ih ⊢
      rw [listSum_cons, List.map_cons, countBits, ← ih]
      rfl
  rw [h1 ptsF3]
  have heq : ptsF3.map capIndex = List.range 27 := by decide +kernel
  rw [heq]; rfl

theorem isCapF3_of_isCapMask {c : Nat} (hc : IsCapMask c) : IsCapF3 (FormBridge.bits c) := by
  intro a ha b hb d hd hta htb htd hne hmid
  have hai : capIndex a < 27 := by obtain ⟨h1, h2, h3⟩ := mem_ptsF3.mp ha; unfold capIndex; omega
  have hbi : capIndex b < 27 := by obtain ⟨h1, h2, h3⟩ := mem_ptsF3.mp hb; unfold capIndex; omega
  have hdi : capIndex d < 27 := by obtain ⟨h1, h2, h3⟩ := mem_ptsF3.mp hd; unfold capIndex; omega
  have hne_i : capIndex a ≠ capIndex d := fun e => hne (by rw [← pt_capIndex ha, ← pt_capIndex hd, e])
  have hneg : capIndex b = negSumIdx (capIndex a) (capIndex d) := by
    have hall : (ptsF3.all fun x => ptsF3.all fun y => ptsF3.all fun z =>
        !isMid3 3 x z y || decide (capIndex y = negSumIdx (capIndex x) (capIndex z))) = true := by
      decide +kernel
    have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall a ha) b hb) d hd
    rw [hmid] at h
    exact of_decide_eq_true h
  have hbad := hc.2 (capIndex a) hai (capIndex d) hdi hta htd hne_i
  rw [← hneg] at hbad
  change c.testBit (capIndex b) = true at htb
  rw [htb] at hbad
  cases hbad

theorem eight_caps_complete_mask {c : Nat} (hc : IsCap8Mask c) :
    ∃ idx < 63180, c = cap8Mask idx := by
  have hcap := isCapF3_of_isCapMask hc.1
  have h8 : countList ptsF3 (FormBridge.bits c) = 8 := by rw [← popcount27_eq_countList, hc.2]
  obtain ⟨idx, hidx, heq⟩ := eight_caps_complete hcap h8
  rw [FormBridge.code_decode hc.1.1] at heq
  exact ⟨idx, hidx, heq⟩

theorem isCapMask_shift {m t : Nat} (hm : IsCapMask m) : IsCapMask (shiftMask m t) := by
  refine ⟨shiftMask_lt m t, ?_⟩
  intro i hi j hj hti htj hne
  rw [shiftMask_testBit hi] at hti
  rw [shiftMask_testBit hj] at htj
  rw [shiftMask_testBit (negSumIdx_lt i j)]
  have hne' : addIdx i (negIdx t) ≠ addIdx j (negIdx t) := fun e => hne (by
    have := congrArg (fun x => addIdx x t) e
    rw [addIdx_assoc, addIdx_comm (negIdx t) t, addIdx_neg_self, addIdx_zero_right hi,
        addIdx_assoc, addIdx_comm (negIdx t) t, addIdx_neg_self, addIdx_zero_right hj] at this
    exact this)
  have hns : addIdx (negSumIdx i j) (negIdx t) = negSumIdx (addIdx i (negIdx t)) (addIdx j (negIdx t)) := by
    unfold negSumIdx
    have h1 : addIdx (addIdx i (negIdx t)) (addIdx j (negIdx t)) = addIdx (addIdx i j) (addIdx (negIdx t) (negIdx t)) := by
      rw [addIdx_assoc, ← addIdx_assoc (negIdx t) j (negIdx t), addIdx_comm (negIdx t) j,
          addIdx_assoc j (negIdx t) (negIdx t), ← addIdx_assoc]
    rw [h1, negIdx_add (addIdx i j)]
    have hnn : negIdx (addIdx (negIdx t) (negIdx t)) = negIdx t := by
      change negIdx (negIdx (negIdx t)) = negIdx t
      rw [negIdx_negIdx (negIdx_lt t)]
    rw [hnn]
  rw [hns]
  exact hm.2 _ (addIdx_lt _ _) _ (addIdx_lt _ _) hti htj hne'

theorem isCapMask_grp {g1 g2 ig1 ig2 m : Nat} (hinv : grpPairInv g1 g2 ig1 ig2 = true)
    (hm : IsCapMask m) : IsCapMask (grpMask g1 g2 m) := by
  have hrl := fun v hv => Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hinv v (List.mem_range.mpr hv))
  refine ⟨grpMask_lt g1 g2 m, ?_⟩
  intro i hi j hj hti htj hne
  rw [grpMask_testBit hinv hi] at hti
  rw [grpMask_testBit hinv hj] at htj
  rw [grpMask_testBit hinv (negSumIdx_lt i j)]
  have hne' : grpPt ig1 ig2 i ≠ grpPt ig1 ig2 j := fun e => hne (by
    have := congrArg (grpPt g1 g2) e
    rw [beq_iff_eq.mp (hrl i hi).1, beq_iff_eq.mp (hrl j hj).1] at this; exact this)
  have hns : grpPt ig1 ig2 (negSumIdx i j) = negSumIdx (grpPt ig1 ig2 i) (grpPt ig1 ig2 j) := by
    unfold negSumIdx negIdx
    rw [grpPt_add, grpPt_add]
  rw [hns]
  exact hm.2 _ (grpPt_lt _ _ _) _ (grpPt_lt _ _ _) hti htj hne'

theorem isCapMask_transInv {m d : Nat} (hd : d ∈ [1, 3, 4, 5]) (hm : IsCapMask m) :
    IsCapMask (transInvMask m d) := by
  refine ⟨transInvMask_lt hd, ?_⟩
  intro i hi j hj hti htj hne
  rw [transInvMask_testBit hd hi] at hti
  rw [transInvMask_testBit hd hj] at htj
  rw [transInvMask_testBit hd (negSumIdx_lt i j)]
  have hne' : transPt i d ≠ transPt j d := fun e => hne (by
    have := congrArg (fun x => transInvPt x d) e
    rw [transInvPt_inv hd hi, transInvPt_inv hd hj] at this; exact this)
  have hns : transPt (negSumIdx i j) d = negSumIdx (transPt i d) (transPt j d) := by
    unfold negSumIdx negIdx
    rw [transPt_add hd (addIdx_lt _ _) (addIdx_lt _ _), transPt_add hd hi hj]
  rw [hns]
  exact hm.2 _ (transPt_lt hd hi) _ (transPt_lt hd hj) hti htj hne'

theorem isCapMask_trans {m d : Nat} (hd : d ∈ [1, 3, 4, 5]) (hm : IsCapMask m) :
    IsCapMask (transMask m d) := by
  refine ⟨transMask_lt hd, ?_⟩
  intro i hi j hj hti htj hne
  rw [transMask_testBit hd hi] at hti
  rw [transMask_testBit hd hj] at htj
  rw [transMask_testBit hd (negSumIdx_lt i j)]
  have hne' : transInvPt i d ≠ transInvPt j d := fun e => hne (by
    have := congrArg (fun x => transPt x d) e
    rw [transPt_inv hd hi, transPt_inv hd hj] at this; exact this)
  have hns : transInvPt (negSumIdx i j) d = negSumIdx (transInvPt i d) (transInvPt j d) := by
    unfold negSumIdx negIdx
    rw [transInvPt_add hd (addIdx_lt _ _) (addIdx_lt _ _), transInvPt_add hd hi hj]
  rw [hns]
  exact hm.2 _ (transInvPt_lt hd hi) _ (transInvPt_lt hd hj) hti htj hne'

private theorem popcount27_bijection (f g : Nat → Nat) (m1 m2 : Nat)
    (hf : ∀ i < 27, f i < 27) (hg : ∀ i < 27, g i < 27)
    (hfg : ∀ i < 27, f (g i) = i) (hgf : ∀ i < 27, g (f i) = i)
    (hbit : ∀ i < 27, m1.testBit i = m2.testBit (g i)) :
    popcount27 m1 = popcount27 m2 := by
  rw [popcount27_eq_countList, popcount27_eq_countList]
  refine countList_bijection ptsF3 ptsF3 (nodup_grid3Pts 3) (nodup_grid3Pts 3)
    (fun p => FormBridge.pt (g (capIndex p))) (fun p => FormBridge.pt (f (capIndex p)))
    (fun p hp => FormBridge.memPt (hg _ (by obtain ⟨h1,h2,h3⟩ := mem_ptsF3.mp hp; unfold capIndex; omega)))
    (fun p hp => FormBridge.memPt (hf _ (by obtain ⟨h1,h2,h3⟩ := mem_ptsF3.mp hp; unfold capIndex; omega)))
    ?_ ?_ _ _ ?_
  · intro p hp
    have hi : capIndex p < 27 := by obtain ⟨h1,h2,h3⟩ := mem_ptsF3.mp hp; unfold capIndex; omega
    rw [FormBridge.ptIndex (hg _ hi), hfg _ hi]
    exact pt_capIndex hp
  · intro p hp
    have hi : capIndex p < 27 := by obtain ⟨h1,h2,h3⟩ := mem_ptsF3.mp hp; unfold capIndex; omega
    rw [FormBridge.ptIndex (hf _ hi), hgf _ hi]
    exact pt_capIndex hp
  · intro p hp
    have hi : capIndex p < 27 := by obtain ⟨h1,h2,h3⟩ := mem_ptsF3.mp hp; unfold capIndex; omega
    unfold FormBridge.bits
    rw [FormBridge.ptIndex (hg _ hi), hbit _ hi]

theorem isCap8Mask_shift {m t : Nat} (hm : IsCap8Mask m) : IsCap8Mask (shiftMask m t) := by
  refine ⟨isCapMask_shift hm.1, ?_⟩
  rw [← hm.2]
  exact popcount27_bijection (fun i => addIdx i t) (fun i => addIdx i (negIdx t)) _ _
    (fun i _ => addIdx_lt _ _) (fun i _ => addIdx_lt _ _)
    (fun i hi => by rw [addIdx_assoc, addIdx_comm (negIdx t) t, addIdx_neg_self, addIdx_zero_right hi])
    (fun i hi => addIdx_cancel hi t)
    (fun i hi => shiftMask_testBit hi)

theorem isCap8Mask_grp {g1 g2 ig1 ig2 m : Nat} (hinv : grpPairInv g1 g2 ig1 ig2 = true)
    (hm : IsCap8Mask m) : IsCap8Mask (grpMask g1 g2 m) := by
  have hrl := fun v hv => Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hinv v (List.mem_range.mpr hv))
  refine ⟨isCapMask_grp hinv hm.1, ?_⟩
  rw [← hm.2]
  exact popcount27_bijection (grpPt g1 g2) (grpPt ig1 ig2) _ _
    (fun _ _ => grpPt_lt _ _ _) (fun _ _ => grpPt_lt _ _ _)
    (fun i hi => beq_iff_eq.mp (hrl i hi).1) (fun i hi => beq_iff_eq.mp (hrl i hi).2)
    (fun i hi => grpMask_testBit hinv hi)

theorem isCap8Mask_transInv {m d : Nat} (hd : d ∈ [1, 3, 4, 5]) (hm : IsCap8Mask m) :
    IsCap8Mask (transInvMask m d) := by
  refine ⟨isCapMask_transInv hd hm.1, ?_⟩
  rw [← hm.2]
  exact popcount27_bijection (fun i => transInvPt i d) (fun i => transPt i d) _ _
    (fun _ hi => transInvPt_lt hd hi) (fun _ hi => transPt_lt hd hi)
    (fun _ hi => transInvPt_inv hd hi) (fun _ hi => transPt_inv hd hi)
    (fun _ hi => transInvMask_testBit hd hi)

theorem isCap8Mask_of_capF3 {T : Pt3 → Bool} (hcap : IsCapF3 T) (h8 : countList ptsF3 T = 8) :
    IsCap8Mask (capCode T) := by
  refine ⟨isCapMask_of_capF3 hcap, ?_⟩
  rw [popcount27_eq_countList]
  have heq : ∀ p ∈ ptsF3, FormBridge.bits (capCode T) p = T p := fun p hp => capCode_bit T hp
  unfold countList
  rw [listSum_congr (fun p hp => by rw [heq p hp])]
  exact h8

/-! ### 5. Unified bridge: `LineCore1` contradicts `locPeels` on ALL 6 lines of `Blocks.six` -/

def lineSpecs : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 1, 2, 1, 1), (3, 4, 5, 1, 1), (0, 3, 6, 3, 3), (1, 4, 7, 3, 3), (0, 4, 8, 4, 4), (1, 3, 8, 5, 4)]

private def embedF (f i : Nat) : Pt3 :=
  embed (f / 3) (f % 3) (FormBridge.pt i)

private theorem lineSpecs_mid_ok :
    (lineSpecs.all fun (f0, f1, f2, d, sC) =>
      decide (f0 < 9 ∧ f1 < 9 ∧ f2 < 9 ∧ f0 ≠ f1 ∧ f0 ≠ f2 ∧ f1 ≠ f2 ∧ d ∈ [1, 3, 4, 5]) &&
      ((List.range 27).all fun i => (List.range 27).all fun j =>
        let p0 := embedF f0 (transPt i d)
        let p1 := embedF f1 (transPt j d)
        let p2x := embedF f2 (addIdx (transPt (addIdx 1 (negSumIdx i j)) d) sC)
        let p2y := embedF f2 (addIdx (transPt (addIdx 2 (negSumIdx i j)) d) sC)
        let p2z := embedF f2 (addIdx (transPt (negSumIdx i j) d) sC)
        isMid399 p1 p2x p0 && isMid399 p0 p2y p1 && isMid399 p0 p1 p2z)) = true := by
  decide +kernel

theorem lineCore1_contradicts_locPeels (B : Board) {f0 f1 f2 d sC : Nat}
    (hspec : (f0, f1, f2, d, sC) ∈ lineSpecs)
    (hpeel : locPeels (readBoard B) [f0, f1, f2] = true) :
    ¬ LineCore1
      (transInvMask (capCode (sliceAt B (f0 / 3) (f0 % 3))) d)
      (transInvMask (capCode (sliceAt B (f1 / 3) (f1 % 3))) d)
      (transInvMask (shiftMask (capCode (sliceAt B (f2 / 3) (f2 % 3))) (negIdx sC)) d) := by
  have hok := List.all_eq_true.mp lineSpecs_mid_ok (f0, f1, f2, d, sC) hspec
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨hf0, hf1, hf2, hne01, hne02, hne12, hd⟩, hmidAll⟩ := hok
  intro hcore
  obtain ⟨x, y, z, hx, hy, hz, ⟨i0, hi0, hxi0⟩, _, _, hcx, hcy, hcz⟩ := hcore
  let x' := transMask x d
  let y' := transMask y d
  let z' := shiftMask (transMask z d) sC
  let K : Pt3 → Bool := fun p =>
    let f := 3 * (p.2.1 % 3) + p.2.2 % 3
    let q := (p.1, p.2.1 / 3, p.2.2 / 3)
    if f == f0 then x'.testBit (capIndex q)
    else if f == f1 then y'.testBit (capIndex q)
    else if f == f2 then z'.testBit (capIndex q)
    else false
  have hembed_mem (f i : Nat) (hf : f < 9) (hi : i < 27) : embedF f i ∈ grid399Pts := by
    apply mem_grid399Pts.mpr
    unfold embedF embed FormBridge.pt; simp only; omega
  have hembed_f (f i : Nat) (hf : f < 9) :
      3 * ((embedF f i).2.1 % 3) + (embedF f i).2.2 % 3 = f := by
    unfold embedF embed FormBridge.pt; simp only; omega
  have hembed_q (f i : Nat) (hf : f < 9) (hi : i < 27) :
      ((embedF f i).1, (embedF f i).2.1 / 3, (embedF f i).2.2 / 3) = FormBridge.pt i := by
    unfold embedF embed FormBridge.pt; simp only [Prod.mk.injEq]; exact ⟨trivial, by omega, by omega⟩
  have hK_embed0 (i : Nat) (hi : i < 27) : K (embedF f0 (transPt i d)) = x.testBit i := by
    dsimp only [K]
    rw [hembed_f f0 _ hf0]
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [hembed_q f0 _ hf0 (transPt_lt hd hi), FormBridge.ptIndex (transPt_lt hd hi),
        transMask_testBit hd (transPt_lt hd hi), transInvPt_inv hd hi]
  have hK_embed1 (j : Nat) (hj : j < 27) : K (embedF f1 (transPt j d)) = y.testBit j := by
    dsimp only [K]
    rw [hembed_f f1 _ hf1]
    simp only [beq_false_of_ne (Ne.symm hne01), Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rw [hembed_q f1 _ hf1 (transPt_lt hd hj), FormBridge.ptIndex (transPt_lt hd hj),
        transMask_testBit hd (transPt_lt hd hj), transInvPt_inv hd hj]
  have hK_embed2 (k : Nat) (hk : k < 27) : K (embedF f2 (addIdx (transPt k d) sC)) = z.testBit k := by
    dsimp only [K]
    rw [hembed_f f2 _ hf2]
    simp only [beq_false_of_ne (Ne.symm hne02), beq_false_of_ne (Ne.symm hne12), Bool.false_eq_true,
        ↓reduceIte, beq_self_eq_true]
    rw [hembed_q f2 _ hf2 (addIdx_lt _ _), FormBridge.ptIndex (addIdx_lt _ _),
        shiftMask_testBit (addIdx_lt _ _), addIdx_cancel (transPt_lt hd hk) sC,
        transMask_testBit hd (transPt_lt hd hk), transInvPt_inv hd hk]
  have hred := (test_sound (readBoard B) [f0, f1, f2]).mp hpeel
  refine hred K ?_ ⟨⟨embedF f0 (transPt i0 d), hembed_mem f0 _ hf0 (transPt_lt hd hi0),
      by rw [hK_embed0 i0 hi0]; exact hxi0⟩, ?_⟩
  · -- `K ⊆ restrictTo [f0, f1, f2] (readBoard B)`
    intro p hp hKp
    rcases p with ⟨px, py, pz⟩
    obtain ⟨hp1, hp2, hp3⟩ := mem_grid399Pts.mp hp
    dsimp only at hp1 hp2 hp3
    let f := 3 * (py % 3) + pz % 3
    let q : Pt3 := (px, py / 3, pz / 3)
    have hqMem : q ∈ ptsF3 := mem_ptsF3.mpr (by dsimp only [q]; exact ⟨hp1, by omega, by omega⟩)
    have hqIdx : capIndex q < 27 := by unfold capIndex; dsimp only [q]; omega
    have hpEmb : embed (f / 3) (f % 3) q = (px, py, pz) := by
      unfold embed; dsimp only [f, q]; simp only [Prod.mk.injEq]; exact ⟨trivial, by omega, by omega⟩
    simp only [restrictTo, Bool.and_eq_true, decide_eq_true_eq]
    dsimp only [K] at hKp
    change (if f == f0 then x'.testBit (capIndex q)
            else if f == f1 then y'.testBit (capIndex q)
            else if f == f2 then z'.testBit (capIndex q) else false) = true at hKp
    by_cases h0 : f = f0
    · simp only [beq_iff_eq.mpr h0, ↓reduceIte] at hKp
      rw [transMask_testBit hd hqIdx] at hKp
      have hsub := hx _ (transInvPt_lt hd hqIdx) hKp
      rw [transInvMask_testBit hd (transInvPt_lt hd hqIdx), transPt_inv hd hqIdx, capCode_bit _ hqMem] at hsub
      unfold sliceAt at hsub
      rw [← h0, hpEmb] at hsub
      exact ⟨hsub, by simp [f, h0]⟩
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hKp
      by_cases h1 : f = f1
      · simp only [beq_iff_eq.mpr h1, ↓reduceIte] at hKp
        rw [transMask_testBit hd hqIdx] at hKp
        have hsub := hy _ (transInvPt_lt hd hqIdx) hKp
        rw [transInvMask_testBit hd (transInvPt_lt hd hqIdx), transPt_inv hd hqIdx, capCode_bit _ hqMem] at hsub
        unfold sliceAt at hsub
        rw [← h1, hpEmb] at hsub
        exact ⟨hsub, by simp [f, h1]⟩
      · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hKp
        by_cases h2 : f = f2
        · simp only [beq_iff_eq.mpr h2, ↓reduceIte] at hKp
          rw [shiftMask_testBit hqIdx, transMask_testBit hd (addIdx_lt _ _)] at hKp
          have hsub := hz _ (transInvPt_lt hd (addIdx_lt _ _)) hKp
          rw [transInvMask_testBit hd (transInvPt_lt hd (addIdx_lt _ _)), transPt_inv hd (addIdx_lt _ _),
              shiftMask_testBit (addIdx_lt _ _), addIdx_cancel hqIdx (negIdx sC), capCode_bit _ hqMem] at hsub
          unfold sliceAt at hsub
          rw [← h2, hpEmb] at hsub
          exact ⟨hsub, by simp [f, h2]⟩
        · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at hKp
  · -- Every point in `K` is a distinct-endpoint midpoint in `K`!
    intro p hp hKp
    rcases p with ⟨px, py, pz⟩
    obtain ⟨hp1, hp2, hp3⟩ := mem_grid399Pts.mp hp
    dsimp only at hp1 hp2 hp3
    let f := 3 * (py % 3) + pz % 3
    let q : Pt3 := (px, py / 3, pz / 3)
    have hqIdx : capIndex q < 27 := by unfold capIndex; dsimp only [q]; omega
    have hp_eq (f' : Nat) (hf' : f = f') : embedF f' (capIndex q) = (px, py, pz) := by
      subst hf'; unfold embedF embed FormBridge.pt capIndex; dsimp only [f, q]; simp only [Prod.mk.injEq]
      exact ⟨by omega, by omega, by omega⟩
    dsimp only [K] at hKp
    change (if f == f0 then x'.testBit (capIndex q)
            else if f == f1 then y'.testBit (capIndex q)
            else if f == f2 then z'.testBit (capIndex q) else false) = true at hKp
    by_cases h0 : f = f0
    · simp only [beq_iff_eq.mpr h0, ↓reduceIte] at hKp
      rw [transMask_testBit hd hqIdx] at hKp
      let i := transInvPt (capIndex q) d
      have hi : i < 27 := transInvPt_lt hd hqIdx
      obtain ⟨j, hj, k, hk, hyj, hzk, hsum⟩ := hcx i hi hKp
      have hk_eq : k = addIdx 1 (negSumIdx i j) := by
        have h := congrArg (fun t => addIdx t (negSumIdx i j)) hsum
        rw [addIdx_comm (addIdx i j) k, addIdx_assoc, addIdx_negSum, addIdx_zero_right hk] at h
        exact h
      have hmid := (hmidAll i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)).1.1
      rw [← hk_eq] at hmid
      have hp0 : embedF f0 (transPt i d) = (px, py, pz) := by
        dsimp only [i]; rw [transPt_inv hd hqIdx]; exact hp_eq f0 h0
      rw [hp0] at hmid
      refine ⟨embedF f1 (transPt j d), hembed_mem f1 _ hf1 (transPt_lt hd hj),
        embedF f2 (addIdx (transPt k d) sC), hembed_mem f2 _ hf2 (addIdx_lt _ _),
        by rw [hK_embed1 j hj]; exact hyj, by rw [hK_embed2 k hk]; exact hzk, ?_, hmid⟩
      intro heq
      have := congrArg (fun r : Pt3 => 3 * (r.2.1 % 3) + r.2.2 % 3) heq
      rw [hembed_f f1 _ hf1, hembed_f f2 _ hf2] at this
      exact hne12 this
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hKp
      by_cases h1 : f = f1
      · simp only [beq_iff_eq.mpr h1, ↓reduceIte] at hKp
        rw [transMask_testBit hd hqIdx] at hKp
        let j := transInvPt (capIndex q) d
        have hj : j < 27 := transInvPt_lt hd hqIdx
        obtain ⟨i, hi, k, hk, hxi, hzk, hsum⟩ := hcy j hj hKp
        have hk_eq : k = addIdx 2 (negSumIdx i j) := by
          have h := congrArg (fun t => addIdx t (negSumIdx i j)) hsum
          rw [addIdx_comm (addIdx i j) k, addIdx_assoc, addIdx_negSum, addIdx_zero_right hk] at h
          exact h
        have hmid := (hmidAll i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)).1.2
        rw [← hk_eq] at hmid
        have hp1e : embedF f1 (transPt j d) = (px, py, pz) := by
          dsimp only [j]; rw [transPt_inv hd hqIdx]; exact hp_eq f1 h1
        rw [hp1e] at hmid
        refine ⟨embedF f0 (transPt i d), hembed_mem f0 _ hf0 (transPt_lt hd hi),
          embedF f2 (addIdx (transPt k d) sC), hembed_mem f2 _ hf2 (addIdx_lt _ _),
          by rw [hK_embed0 i hi]; exact hxi, by rw [hK_embed2 k hk]; exact hzk, ?_, hmid⟩
        intro heq
        have := congrArg (fun r : Pt3 => 3 * (r.2.1 % 3) + r.2.2 % 3) heq
        rw [hembed_f f0 _ hf0, hembed_f f2 _ hf2] at this
        exact hne02 this
      · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hKp
        by_cases h2 : f = f2
        · simp only [beq_iff_eq.mpr h2, ↓reduceIte] at hKp
          rw [shiftMask_testBit hqIdx, transMask_testBit hd (addIdx_lt _ _)] at hKp
          let k := transInvPt (addIdx (capIndex q) (negIdx sC)) d
          have hk : k < 27 := transInvPt_lt hd (addIdx_lt _ _)
          obtain ⟨i, hi, j, hj, hxi, hyj, hsum⟩ := hcz k hk hKp
          have hk_eq : k = negSumIdx i j := by
            have h := congrArg (fun t => addIdx t (negSumIdx i j)) hsum
            rw [addIdx_comm (addIdx i j) k, addIdx_assoc, addIdx_negSum, addIdx_zero_right hk] at h
            exact h.trans (addIdx_comm 0 _ |>.trans (addIdx_zero_right (negSumIdx_lt i j)))
          have hmid := (hmidAll i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)).2
          rw [← hk_eq] at hmid
          have hp2e : embedF f2 (addIdx (transPt k d) sC) = (px, py, pz) := by
            dsimp only [k]
            rw [transPt_inv hd (addIdx_lt _ _), addIdx_assoc, addIdx_comm (negIdx sC) sC,
                addIdx_neg_self, addIdx_zero_right hqIdx]
            exact hp_eq f2 h2
          rw [hp2e] at hmid
          refine ⟨embedF f0 (transPt i d), hembed_mem f0 _ hf0 (transPt_lt hd hi),
            embedF f1 (transPt j d), hembed_mem f1 _ hf1 (transPt_lt hd hj),
            by rw [hK_embed0 i hi]; exact hxi, by rw [hK_embed1 j hj]; exact hyj, ?_, hmid⟩
          intro heq
          have := congrArg (fun r : Pt3 => 3 * (r.2.1 % 3) + r.2.2 % 3) heq
          rw [hembed_f f0 _ hf0, hembed_f f1 _ hf1] at this
          exact hne01 this
        · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at hKp

end TorusReducible.Plane.Closure
