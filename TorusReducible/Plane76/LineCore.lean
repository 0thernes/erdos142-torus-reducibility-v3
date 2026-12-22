-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.SixLines
public import TorusReducible.Plane76.FormBridge

@[expose] public section

/-!
Pure-kernel 27-bit `𝔽₃³` line-core arithmetic, GMP bit-sliced SIMD core verifier (`coresOK`),
and tail-recursive stack-machine bitstream verifier (`checkStream`) proving shard completeness
for all 24 `G`-orbit representatives of canonical 9-cap pairs.
-/

namespace TorusReducible.Plane.Closure

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

/-! ### 1. 27-point `𝔽₃³` index arithmetic (`i = 9*x + 3*y + z`) -/

def addIdx (i j : Nat) : Nat :=
  ((i / 9 + j / 9) % 3) * 9 + (((i / 3) % 3 + (j / 3) % 3) % 3) * 3 + (i % 3 + j % 3) % 3

def negIdx (i : Nat) : Nat := addIdx i i

def negSumIdx (i j : Nat) : Nat := negIdx (addIdx i j)

theorem addIdx_lt (i j : Nat) : addIdx i j < 27 := by
  unfold addIdx; omega

theorem negIdx_lt (i : Nat) : negIdx i < 27 := addIdx_lt i i

theorem negSumIdx_lt (i j : Nat) : negSumIdx i j < 27 := negIdx_lt _

private theorem mod3_add_mod3 (a b : Nat) : (a % 3 + b % 3) % 3 = (a + b) % 3 := by
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem addIdx_div9 (i j : Nat) : addIdx i j / 9 = (i / 9 + j / 9) % 3 := by
  unfold addIdx; omega

private theorem addIdx_div3 (i j : Nat) : (addIdx i j / 3) % 3 = (i / 3 % 3 + j / 3 % 3) % 3 := by
  unfold addIdx; omega

private theorem addIdx_mod3 (i j : Nat) : addIdx i j % 3 = (i % 3 + j % 3) % 3 := by
  unfold addIdx; omega

theorem addIdx_comm (i j : Nat) : addIdx i j = addIdx j i := by
  unfold addIdx
  rw [Nat.add_comm (i / 9), Nat.add_comm (i / 3 % 3), Nat.add_comm (i % 3)]

theorem addIdx_assoc (i j k : Nat) : addIdx (addIdx i j) k = addIdx i (addIdx j k) := by
  change ((addIdx i j / 9 + k / 9) % 3) * 9 +
      (((addIdx i j / 3) % 3 + (k / 3) % 3) % 3) * 3 + (addIdx i j % 3 + k % 3) % 3 =
    ((i / 9 + addIdx j k / 9) % 3) * 9 +
      (((i / 3) % 3 + (addIdx j k / 3) % 3) % 3) * 3 + (i % 3 + addIdx j k % 3) % 3
  rw [addIdx_div9, addIdx_div3, addIdx_mod3, addIdx_div9, addIdx_div3, addIdx_mod3]
  have h1 : ((i / 9 + j / 9) % 3 + k / 9) % 3 = (i / 9 + (j / 9 + k / 9) % 3) % 3 := by omega
  have h2 : ((i / 3 % 3 + j / 3 % 3) % 3 + k / 3 % 3) % 3 =
      (i / 3 % 3 + (j / 3 % 3 + k / 3 % 3) % 3) % 3 := by omega
  have h3 : ((i % 3 + j % 3) % 3 + k % 3) % 3 = (i % 3 + (j % 3 + k % 3) % 3) % 3 := by omega
  rw [h1, h2, h3]

theorem addIdx_zero_right {i : Nat} (hi : i < 27) : addIdx i 0 = i := by
  unfold addIdx; omega

theorem addIdx_neg_self (i : Nat) : addIdx i (negIdx i) = 0 := by
  unfold negIdx
  change ((i / 9 + addIdx i i / 9) % 3) * 9 +
      (((i / 3) % 3 + (addIdx i i / 3) % 3) % 3) * 3 + (i % 3 + addIdx i i % 3) % 3 = 0
  rw [addIdx_div9, addIdx_div3, addIdx_mod3]
  have h1 : (i / 9 + (i / 9 + i / 9) % 3) % 3 = 0 := by omega
  have h2 : (i / 3 % 3 + (i / 3 % 3 + i / 3 % 3) % 3) % 3 = 0 := by omega
  have h3 : (i % 3 + (i % 3 + i % 3) % 3) % 3 = 0 := by omega
  rw [h1, h2, h3]

theorem addIdx_cancel {i : Nat} (hi : i < 27) (j : Nat) :
    addIdx (addIdx i j) (negIdx j) = i := by
  rw [addIdx_assoc, addIdx_neg_self, addIdx_zero_right hi]

theorem addIdx_negSum (i j : Nat) : addIdx (addIdx i j) (negSumIdx i j) = 0 := by
  unfold negSumIdx; exact addIdx_neg_self _

theorem addIdx_target_x (i j : Nat) :
    addIdx (addIdx i j) (addIdx 1 (negSumIdx i j)) = 1 := by
  rw [addIdx_comm 1, ← addIdx_assoc, addIdx_negSum]
  unfold addIdx; rfl

theorem addIdx_target_y (i j : Nat) :
    addIdx (addIdx j i) (addIdx 2 (negSumIdx i j)) = 2 := by
  rw [addIdx_comm j i, addIdx_comm 2, ← addIdx_assoc, addIdx_negSum]
  unfold addIdx; rfl

theorem addIdx_target_z (i j : Nat) :
    addIdx (addIdx j (negSumIdx i j)) i = 0 := by
  rw [addIdx_comm _ i, ← addIdx_assoc, addIdx_comm i j, addIdx_comm j i]
  exact addIdx_negSum i j

/-! ### 2. Bitmask primitives (`MaskSub`, `orList`, `countBits`, `popcount27`, `forbidMask`) -/

def MaskSub (x a : Nat) : Prop :=
  ∀ i < 27, x.testBit i = true → a.testBit i = true

theorem maskSub_refl (a : Nat) : MaskSub a a := fun _ _ h => h

theorem maskSub_trans {x y z : Nat} (h1 : MaskSub x y) (h2 : MaskSub y z) : MaskSub x z :=
  fun i hi hx => h2 i hi (h1 i hi hx)

theorem maskSub_of_and_eq {x a : Nat} (h : (x &&& a) = x) : MaskSub x a := by
  intro i _ hx
  have hb := congrArg (fun n : Nat => n.testBit i) h
  rw [Nat.testBit_and, hx, Bool.true_and] at hb
  exact hb

theorem testBit_one_shl (k q : Nat) : (1 <<< k).testBit q = decide (k = q) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem one_shl_lt_27 {p : Nat} (hp : p < 27) : (1 <<< p) < 134217728 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) hp

theorem testBit_mask27_xor (x i : Nat) (hi : i < 27) :
    (134217727 ^^^ x).testBit i = !x.testBit i := by
  change ((2 ^ 27 - 1) ^^^ x).testBit i = !x.testBit i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  cases x.testBit i <;> rfl

def orList (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i :: xs => f i ||| orList f xs

theorem orList_testBit (f : Nat → Nat) (xs : List Nat) (k : Nat) :
    (orList f xs).testBit k = true ↔ ∃ i ∈ xs, (f i).testBit k = true := by
  induction xs with
  | nil => simp [orList]
  | cons x xs ih =>
    simp only [orList, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (hx | ⟨i, hi, hf⟩)
      · exact ⟨x, Or.inl rfl, hx⟩
      · exact ⟨i, Or.inr hi, hf⟩
    · rintro ⟨i, rfl | hi, hf⟩
      · exact Or.inl hf
      · exact Or.inr ⟨i, hi, hf⟩

def orRange (f : Nat → Nat) (n : Nat) : Nat := orList f (List.range n)

def countBits (m : Nat) : List Nat → Nat
  | [] => 0
  | i :: xs => (if m.testBit i then 1 else 0) + countBits m xs

def popcount27 (m : Nat) : Nat := countBits m (List.range 27)

theorem countBits_le_of_sub {m c : Nat} {xs : List Nat}
    (h : ∀ i ∈ xs, m.testBit i = true → c.testBit i = true) :
    countBits m xs ≤ countBits c xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    unfold countBits
    have ih' := ih (fun i hi => h i (List.mem_cons_of_mem x hi))
    cases hm : m.testBit x with
    | false => simp only [Bool.false_eq_true, ite_false]; omega
    | true =>
      have hc := h x (List.mem_cons_self ..) hm
      simp only [ite_true, hc]; omega

theorem countBits_eq_imp_bits_eq {m c : Nat} {xs : List Nat}
    (hsub : ∀ i ∈ xs, m.testBit i = true → c.testBit i = true)
    (heq : countBits m xs = countBits c xs) :
    ∀ i ∈ xs, m.testBit i = c.testBit i := by
  induction xs with
  | nil => intro i hi; cases hi
  | cons x xs ih =>
    have hsub' : ∀ i ∈ xs, m.testBit i = true → c.testBit i = true :=
      fun i hi => hsub i (List.mem_cons_of_mem x hi)
    have hle := countBits_le_of_sub hsub'
    unfold countBits at heq
    have hx : m.testBit x = c.testBit x := by
      cases hm : m.testBit x with
      | true => exact (hsub x (List.mem_cons_self ..) hm).symm
      | false =>
        cases hc : c.testBit x with
        | false => rfl
        | true =>
          simp only [hm, hc, Bool.false_eq_true, ite_false, ite_true] at heq
          omega
    have htail : countBits m xs = countBits c xs := by rw [hx] at heq; omega
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hmem
    · exact hx
    · exact ih hsub' htail i hmem

theorem countBits_le_add {c m a : Nat} {xs : List Nat}
    (h : ∀ i ∈ xs, c.testBit i = true → m.testBit i = true ∨ a.testBit i = true) :
    countBits c xs ≤ countBits m xs + countBits a xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have ih' := ih (fun i hi => h i (List.mem_cons_of_mem x hi))
    unfold countBits
    cases hc : c.testBit x with
    | false => simp only [Bool.false_eq_true, ite_false]; omega
    | true =>
      rcases h x (List.mem_cons_self ..) hc with hm | ha
      · simp only [hm, ite_true]; omega
      · simp only [ha, ite_true]; omega

theorem countBits_or_single {m p : Nat} {xs : List Nat}
    (hnd : xs.Nodup) (hmem : p ∈ xs) (hm : m.testBit p = false) :
    countBits (m ||| (1 <<< p)) xs = countBits m xs + 1 := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    unfold countBits
    by_cases hxp : x = p
    · subst x
      have htail : ∀ l : List Nat, p ∉ l → countBits (m ||| (1 <<< p)) l = countBits m l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons y ys ihy =>
          have hne : p ≠ y := fun e => hl (e ▸ List.mem_cons_self ..)
          have hrest : p ∉ ys := fun hy => hl (List.mem_cons_of_mem y hy)
          unfold countBits
          rw [Nat.testBit_or, testBit_one_shl, decide_eq_false hne, Bool.or_false, ihy hrest]
      rw [Nat.testBit_or, testBit_one_shl, decide_eq_true rfl, Bool.or_true, hm, htail xs hx]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      omega
    · have hp' : p ∈ xs := (List.mem_cons.mp hmem).resolve_left (Ne.symm hxp)
      have hne : p ≠ x := Ne.symm hxp
      rw [Nat.testBit_or, testBit_one_shl, decide_eq_false hne, Bool.or_false, ih hnd' hp']
      omega

theorem eq_of_sub_popcount {m c : Nat} (hm : m < 134217728) (hc : c < 134217728)
    (hsub : MaskSub m c) (heq : popcount27 m = popcount27 c) : m = c := by
  have hbits := countBits_eq_imp_bits_eq
    (fun i hi => hsub i (List.mem_range.mp hi)) heq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 27
  · exact hbits i (List.mem_range.mpr hi)
  · have hpow : 2 ^ 27 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc hpow)]

def forbidMask (p : Nat) : List Nat → Nat
  | [] => 0
  | j :: xs => (1 <<< negSumIdx p j) ||| forbidMask p xs

theorem forbidMask_testBit (p : Nat) (sel : List Nat) (q : Nat) :
    (forbidMask p sel).testBit q = true ↔ ∃ j ∈ sel, negSumIdx p j = q := by
  induction sel with
  | nil => simp [forbidMask]
  | cons j xs ih =>
    simp only [forbidMask, Nat.testBit_or, testBit_one_shl, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (heq | ⟨y, hy, heq⟩)
      · exact ⟨j, Or.inl rfl, heq⟩
      · exact ⟨y, Or.inr hy, heq⟩
    · rintro ⟨y, rfl | hy, heq⟩
      · exact Or.inl heq
      · exact Or.inr ⟨y, hy, heq⟩

/-! ### 3. `LineCore1`, `IsCapMask`, `IsCap8Mask` -/

def LineCore1 (a b c : Nat) : Prop :=
  ∃ x y z : Nat,
    MaskSub x a ∧ MaskSub y b ∧ MaskSub z c ∧
    (∃ i < 27, x.testBit i = true) ∧
    (∃ j < 27, y.testBit j = true) ∧
    (∃ k < 27, z.testBit k = true) ∧
    (∀ i < 27, x.testBit i = true →
      ∃ j < 27, ∃ k < 27, y.testBit j = true ∧ z.testBit k = true ∧ addIdx (addIdx i j) k = 1) ∧
    (∀ j < 27, y.testBit j = true →
      ∃ i < 27, ∃ k < 27, x.testBit i = true ∧ z.testBit k = true ∧ addIdx (addIdx i j) k = 2) ∧
    (∀ k < 27, z.testBit k = true →
      ∃ i < 27, ∃ j < 27, x.testBit i = true ∧ y.testBit j = true ∧ addIdx (addIdx i j) k = 0)

theorem lineCore1_mono {a b c₁ c₂ : Nat} (hsub : MaskSub c₁ c₂)
    (h : LineCore1 a b c₁) : LineCore1 a b c₂ := by
  obtain ⟨x, y, z, hx, hy, hz, hnx, hny, hnz, hcx, hcy, hcz⟩ := h
  exact ⟨x, y, z, hx, hy, maskSub_trans hz hsub, hnx, hny, hnz, hcx, hcy, hcz⟩

def IsCapMask (c : Nat) : Prop :=
  c < 134217728 ∧
  ∀ i < 27, ∀ j < 27, c.testBit i = true → c.testBit j = true → i ≠ j →
    c.testBit (negSumIdx i j) = false

def IsCap8Mask (c : Nat) : Prop :=
  IsCapMask c ∧ popcount27 c = 8

/-! ### 4. GMP bit-sliced SIMD core verifier `coresOK` -/

def getCoreZ (coreZChunks : Array Nat) (idx : Nat) : Nat :=
  ((coreZChunks[idx >>> 6]?.getD 0) >>> (27 * (idx &&& 63))) &&& 134217727

def colZMatches (nCores : Nat) (colZ coreZChunks : Array Nat) : Bool :=
  (List.range nCores).all fun idx =>
    let z := getCoreZ coreZChunks idx
    (List.range 27).all fun p => (colZ[p]?.getD 0).testBit idx == z.testBit p

def coresOK (a b nCores : Nat) (colX colY colZ coreZChunks : Array Nat) : Bool :=
  ((List.range 27).all fun p =>
    (a.testBit p || (colX[p]?.getD 0) == 0) &&
    (b.testBit p || (colY[p]?.getD 0) == 0)) &&
  let full := (1 <<< nCores) - 1
  decide (orRange (fun p => colX[p]?.getD 0) 27 = full ∧
          orRange (fun p => colY[p]?.getD 0) 27 = full ∧
          orRange (fun p => colZ[p]?.getD 0) 27 = full) &&
  ((List.range 27).all fun i =>
    let covX := orRange (fun j => (colY[j]?.getD 0) &&& (colZ[addIdx 1 (negSumIdx i j)]?.getD 0)) 27
    let covY := orRange (fun j => (colX[j]?.getD 0) &&& (colZ[addIdx 2 (negSumIdx i j)]?.getD 0)) 27
    let covZ := orRange (fun j => (colX[j]?.getD 0) &&& (colY[negSumIdx i j]?.getD 0)) 27
    (((colX[i]?.getD 0) &&& covX) == (colX[i]?.getD 0)) &&
    (((colY[i]?.getD 0) &&& covY) == (colY[i]?.getD 0)) &&
    (((colZ[i]?.getD 0) &&& covZ) == (colZ[i]?.getD 0))) &&
  colZMatches nCores colZ coreZChunks

private def maskFromCols (col : Array Nat) (idx : Nat) : Nat :=
  orRange (fun p => if (col[p]?.getD 0).testBit idx then 1 <<< p else 0) 27

private theorem maskFromCols_testBit (col : Array Nat) (idx p : Nat) (hp : p < 27) :
    (maskFromCols col idx).testBit p = (col[p]?.getD 0).testBit idx := by
  unfold maskFromCols orRange
  cases h : (col[p]?.getD 0).testBit idx with
  | true =>
    apply (orList_testBit _ (List.range 27) p).mpr
    refine ⟨p, List.mem_range.mpr hp, ?_⟩
    rw [ite_eq_left h, testBit_one_shl, decide_eq_true rfl]
  | false =>
    cases hb : (orList (fun q => if (col[q]?.getD 0).testBit idx then 1 <<< q else 0) (List.range 27)).testBit p with
    | false => rfl
    | true =>
      obtain ⟨q, _, hq⟩ := (orList_testBit _ (List.range 27) p).mp hb
      split at hq
      · rename_i hqt
        rw [testBit_one_shl, decide_eq_true_eq] at hq
        subst hq
        rw [h] at hqt
        cases hqt
      · simp at hq

theorem coresOK_sound {a b nCores : Nat} {colX colY colZ coreZChunks : Array Nat}
    (hok : coresOK a b nCores colX colY colZ coreZChunks = true)
    {idx : Nat} (hidx : idx < nCores) {c : Nat}
    (hsub : MaskSub (getCoreZ coreZChunks idx) c) :
    LineCore1 a b c := by
  simp only [coresOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq, Bool.or_eq_true, colZMatches] at hok
  obtain ⟨hAB, ⟨⟨⟨hfullX, hfullY, hfullZ⟩, hcov⟩, hcz⟩⟩ := hok
  let x := maskFromCols colX idx
  let y := maskFromCols colY idx
  let z := getCoreZ coreZChunks idx
  have hz_eq : ∀ p < 27, z.testBit p = (colZ[p]?.getD 0).testBit idx := fun p hp =>
    (hcz idx (List.mem_range.mpr hidx) p (List.mem_range.mpr hp)).symm
  have fullBit : ((1 <<< nCores) - 1).testBit idx = true := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hidx
  refine ⟨x, y, z, ?_, ?_, hsub, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp hxp
    rw [maskFromCols_testBit _ _ _ hp] at hxp
    rcases (hAB p (List.mem_range.mpr hp)).1 with ha | hz0
    · exact ha
    · rw [hz0] at hxp; simp at hxp
  · intro p hp hyp
    rw [maskFromCols_testBit _ _ _ hp] at hyp
    rcases (hAB p (List.mem_range.mpr hp)).2 with hb | hz0
    · exact hb
    · rw [hz0] at hyp; simp at hyp
  · rw [← hfullX] at fullBit
    obtain ⟨i, hi, hbit⟩ := (orList_testBit _ (List.range 27) idx).mp fullBit
    have hi' := List.mem_range.mp hi
    exact ⟨i, hi', by rw [maskFromCols_testBit _ _ _ hi']; exact hbit⟩
  · rw [← hfullY] at fullBit
    obtain ⟨j, hj, hbit⟩ := (orList_testBit _ (List.range 27) idx).mp fullBit
    have hj' := List.mem_range.mp hj
    exact ⟨j, hj', by rw [maskFromCols_testBit _ _ _ hj']; exact hbit⟩
  · rw [← hfullZ] at fullBit
    obtain ⟨k, hk, hbit⟩ := (orList_testBit _ (List.range 27) idx).mp fullBit
    have hk' := List.mem_range.mp hk
    exact ⟨k, hk', by rw [hz_eq k hk']; exact hbit⟩
  · intro i hi hxi
    rw [maskFromCols_testBit _ _ _ hi] at hxi
    have hci := (hcov i (List.mem_range.mpr hi)).1.1
    have hb := congrArg (fun n : Nat => n.testBit idx) hci
    rw [Nat.testBit_and, hxi, Bool.true_and] at hb
    obtain ⟨j, hj, hjk⟩ := (orList_testBit _ (List.range 27) idx).mp hb
    have hj' := List.mem_range.mp hj
    rw [Nat.testBit_and, Bool.and_eq_true] at hjk
    let k := addIdx 1 (negSumIdx i j)
    have hk' : k < 27 := addIdx_lt _ _
    refine ⟨j, hj', k, hk', ?_, ?_, addIdx_target_x i j⟩
    · rw [maskFromCols_testBit _ _ _ hj']; exact hjk.1
    · rw [hz_eq k hk']; exact hjk.2
  · intro j hj hyj
    rw [maskFromCols_testBit _ _ _ hj] at hyj
    have hcj := (hcov j (List.mem_range.mpr hj)).1.2
    have hb := congrArg (fun n : Nat => n.testBit idx) hcj
    rw [Nat.testBit_and, hyj, Bool.true_and] at hb
    obtain ⟨i, hi, hik⟩ := (orList_testBit _ (List.range 27) idx).mp hb
    have hi' := List.mem_range.mp hi
    rw [Nat.testBit_and, Bool.and_eq_true] at hik
    let k := addIdx 2 (negSumIdx j i)
    have hk' : k < 27 := addIdx_lt _ _
    refine ⟨i, hi', k, hk', ?_, ?_, addIdx_target_y j i⟩
    · rw [maskFromCols_testBit _ _ _ hi']; exact hik.1
    · rw [hz_eq k hk']; exact hik.2
  · intro k hk hzk
    rw [hz_eq k hk] at hzk
    have hck := (hcov k (List.mem_range.mpr hk)).2
    have hb := congrArg (fun n : Nat => n.testBit idx) hck
    rw [Nat.testBit_and, hzk, Bool.true_and] at hb
    obtain ⟨i, hi, hij⟩ := (orList_testBit _ (List.range 27) idx).mp hb
    have hi' := List.mem_range.mp hi
    rw [Nat.testBit_and, Bool.and_eq_true] at hij
    let j := negSumIdx k i
    have hj' : j < 27 := negSumIdx_lt _ _
    refine ⟨i, hi', j, hj', ?_, ?_, addIdx_target_z k i⟩
    · rw [maskFromCols_testBit _ _ _ hi']; exact hij.1
    · rw [maskFromCols_testBit _ _ _ hj']; exact hij.2

/-! ### 5. Tail-recursive stack-machine bitstream verifier `checkStream` -/

def readBits (chunks : Array Nat) (wIdx curW bLeft k : Nat) : Nat × Nat × Nat × Nat :=
  if k ≤ bLeft then
    let mask := (1 <<< k) - 1
    (curW &&& mask, wIdx, curW >>> k, bLeft - k)
  else
    let nextW := chunks[wIdx]?.getD 0
    let need := k - bLeft
    let hi := nextW &&& ((1 <<< need) - 1)
    let val := curW ||| (hi <<< bLeft)
    (val, wIdx + 1, nextW >>> need, 4096 - need)

abbrev StackFrame := Nat × List Nat × Nat × Nat

def runStream (nCores cbits vbits : Nat) (coreZChunks valid8 chunks : Array Nat) :
    Nat → Nat → Nat → Nat → List StackFrame → Bool
  | _, _, _, _, [] => true
  | 0, _, _, _, _ :: _ => false
  | fuel + 1, wIdx, curW, bLeft, (m, sel, allowed, size) :: rest =>
    let (tag, w1, c1, b1) := readBits chunks wIdx curW bLeft 2
    match tag with
    | 0 =>
      if size + popcount27 allowed < 8 then
        runStream nCores cbits vbits coreZChunks valid8 chunks fuel w1 c1 b1 rest
      else false
    | 1 =>
      let (idx, w2, c2, b2) := readBits chunks w1 c1 b1 cbits
      let z := getCoreZ coreZChunks idx
      if idx < nCores && ((z &&& m) == z) then
        runStream nCores cbits vbits coreZChunks valid8 chunks fuel w2 c2 b2 rest
      else false
    | 2 =>
      let (vidx, w2, c2, b2) := readBits chunks w1 c1 b1 vbits
      if size == 8 && vidx < valid8.size && (valid8[vidx]?.getD 0 == m) then
        runStream nCores cbits vbits coreZChunks valid8 chunks fuel w2 c2 b2 rest
      else false
    | _ =>
      let (p, w2, c2, b2) := readBits chunks w1 c1 b1 5
      if p < 27 && allowed.testBit p then
        let rem := allowed &&& (134217727 ^^^ (1 <<< p))
        let hiAllowed := rem &&& (134217727 ^^^ forbidMask p sel)
        let hiFrame : StackFrame := (m ||| (1 <<< p), p :: sel, hiAllowed, size + 1)
        let loFrame : StackFrame := (m, sel, rem, size)
        runStream nCores cbits vbits coreZChunks valid8 chunks fuel w2 c2 b2 (hiFrame :: loFrame :: rest)
      else false

def checkStream (nCores cbits vbits : Nat) (coreZChunks valid8 chunks : Array Nat) (nOps : Nat) : Bool :=
  runStream nCores cbits vbits coreZChunks valid8 chunks nOps 0 0 0 [(0, [], 134217727, 0)]

def Covers (st : StackFrame) (c : Nat) : Prop :=
  let (m, sel, allowed, size) := st
  m < 134217728 ∧
  MaskSub m c ∧
  (∀ q < 27, c.testBit q = true → m.testBit q = true ∨ allowed.testBit q = true) ∧
  (∀ q < 27, m.testBit q = true → allowed.testBit q = false) ∧
  (∀ j ∈ sel, j < 27 ∧ m.testBit j = true) ∧
  popcount27 m = size

private theorem runStream_sound
    {a b nCores cbits vbits : Nat} {colX colY colZ coreZChunks valid8 chunks : Array Nat}
    (hcores : coresOK a b nCores colX colY colZ coreZChunks = true)
    {c : Nat} (hcap : IsCap8Mask c) (hfree : ¬ LineCore1 a b c)
    (fuel wIdx curW bLeft : Nat) (stack : List StackFrame)
    (hrun : runStream nCores cbits vbits coreZChunks valid8 chunks fuel wIdx curW bLeft stack = true)
    (hcov : ∃ st ∈ stack, Covers st c) :
    ∃ vidx < valid8.size, valid8[vidx]?.getD 0 = c := by
  induction fuel generalizing wIdx curW bLeft stack with
  | zero =>
    cases stack with
    | nil => obtain ⟨_, hm, _⟩ := hcov; cases hm
    | cons _ _ => simp [runStream] at hrun
  | succ fuel ih =>
    cases stack with
    | nil => obtain ⟨_, hm, _⟩ := hcov; cases hm
    | cons frame rest =>
      rcases frame with ⟨m, sel, allowed, size⟩
      obtain ⟨st, hst, hcst⟩ := hcov
      simp only [runStream] at hrun
      rcases hrd : readBits chunks wIdx curW bLeft 2 with ⟨tag, w1, c1, b1⟩
      rw [hrd] at hrun
      rcases List.mem_cons.mp hst with rfl | hrest
      · -- Head frame covers `c`
        obtain ⟨hmLt, hmSub, hCover, hDisj, hSel, hPop⟩ := hcst
        match tag with
        | 0 =>
          simp only at hrun
          split at hrun
          · rename_i hsmall
            have hle := countBits_le_add (xs := List.range 27) (c := c) (m := m) (a := allowed)
              (fun q hq => hCover q (List.mem_range.mp hq))
            change popcount27 c ≤ popcount27 m + popcount27 allowed at hle
            rw [hcap.2, hPop] at hle
            omega
          · cases hrun
        | 1 =>
          simp only at hrun
          rcases hrd2 : readBits chunks w1 c1 b1 cbits with ⟨idx, w2, c2, b2⟩
          rw [hrd2] at hrun
          split at hrun
          · rename_i hok
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
            have hzc : MaskSub (getCoreZ coreZChunks idx) c :=
              maskSub_trans (maskSub_of_and_eq hok.2) hmSub
            exact False.elim (hfree (coresOK_sound hcores hok.1 hzc))
          · cases hrun
        | 2 =>
          simp only at hrun
          rcases hrd2 : readBits chunks w1 c1 b1 vbits with ⟨vidx, w2, c2, b2⟩
          rw [hrd2] at hrun
          split at hrun
          · rename_i hok
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
            have hmc : m = c := eq_of_sub_popcount hmLt hcap.1.1 hmSub (by rw [hPop, hok.1.1, hcap.2])
            exact ⟨vidx, hok.1.2, hok.2.trans hmc⟩
          · cases hrun
        | _ + 3 =>
          simp only at hrun
          rcases hrd2 : readBits chunks w1 c1 b1 5 with ⟨p, w2, c2, b2⟩
          rw [hrd2] at hrun
          split at hrun
          · rename_i hok
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
            obtain ⟨hp, halP⟩ := hok
            have hmP : m.testBit p = false := by
              cases hmp : m.testBit p with
              | false => rfl
              | true => have hd := hDisj p hp hmp; rw [halP] at hd; cases hd
            let rem := allowed &&& (134217727 ^^^ (1 <<< p))
            have hremBit : ∀ q < 27, rem.testBit q = (allowed.testBit q && decide (p ≠ q)) := by
              intro q hq
              simp only [rem, Nat.testBit_and, testBit_mask27_xor _ q hq, testBit_one_shl]
              by_cases hpq : p = q <;> simp [hpq]
            cases hcp : c.testBit p with
            | true =>
              refine ih w2 c2 b2 _ hrun ⟨(m ||| (1 <<< p), p :: sel,
                rem &&& (134217727 ^^^ forbidMask p sel), size + 1),
                List.mem_cons_self .., ?_⟩
              refine ⟨Nat.or_lt_two_pow (n := 27) hmLt (one_shl_lt_27 hp), ?_, ?_, ?_, ?_, ?_⟩
              · intro q hq hmq
                rw [Nat.testBit_or, testBit_one_shl, Bool.or_eq_true, decide_eq_true_eq] at hmq
                rcases hmq with h1 | rfl
                · exact hmSub q hq h1
                · exact hcp
              · intro q hq hcq
                by_cases hpq : p = q
                · subst q
                  left; rw [Nat.testBit_or, testBit_one_shl, decide_eq_true rfl, Bool.or_true]
                · rcases hCover q hq hcq with hmq | haq
                  · left; rw [Nat.testBit_or, hmq, Bool.true_or]
                  · right
                    rw [Nat.testBit_and, hremBit q hq, haq, decide_eq_true hpq,
                        testBit_mask27_xor _ q hq, Bool.true_and, Bool.true_and]
                    cases hf : (forbidMask p sel).testBit q with
                    | false => rfl
                    | true =>
                      obtain ⟨j, hjSel, hjEq⟩ := (forbidMask_testBit p sel q).mp hf
                      obtain ⟨hjLt, hmj⟩ := hSel j hjSel
                      have hcj := hmSub j hjLt hmj
                      have hpj : p ≠ j := by
                        intro e; subst e; rw [hmP] at hmj; cases hmj
                      have hbad := hcap.1.2 p hp j hjLt hcp hcj hpj
                      rw [hjEq, hcq] at hbad
                      cases hbad
              · intro q hq hmq
                rw [Nat.testBit_and, hremBit q hq]
                rw [Nat.testBit_or, testBit_one_shl, Bool.or_eq_true, decide_eq_true_eq] at hmq
                rcases hmq with h1 | rfl
                · rw [hDisj q hq h1]; rfl
                · simp
              · intro j hj
                rcases List.mem_cons.mp hj with rfl | hj'
                · exact ⟨hp, by rw [Nat.testBit_or, testBit_one_shl, decide_eq_true rfl, Bool.or_true]⟩
                · obtain ⟨hjLt, hmj⟩ := hSel j hj'
                  exact ⟨hjLt, by rw [Nat.testBit_or, hmj, Bool.true_or]⟩
              · have hnd27 : (List.range 27).Nodup := by decide +kernel
                change countBits (m ||| (1 <<< p)) (List.range 27) = size + 1
                rw [countBits_or_single hnd27 (List.mem_range.mpr hp) hmP]
                exact congrArg (· + 1) hPop
            | false =>
              refine ih w2 c2 b2 _ hrun ⟨(m, sel, rem, size),
                List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
              refine ⟨hmLt, hmSub, ?_, ?_, hSel, hPop⟩
              · intro q hq hcq
                have hpq : p ≠ q := by intro e; subst e; rw [hcp] at hcq; cases hcq
                rcases hCover q hq hcq with hmq | haq
                · exact Or.inl hmq
                · right; rw [hremBit q hq, haq, decide_eq_true hpq]; rfl
              · intro q hq hmq
                rw [hremBit q hq, hDisj q hq hmq]; rfl
          · cases hrun
      · -- `st ∈ rest`: `rest` survives in every non-failing branch
        match tag with
        | 0 =>
          simp only at hrun
          split at hrun
          · exact ih w1 c1 b1 rest hrun ⟨st, hrest, hcst⟩
          · cases hrun
        | 1 =>
          simp only at hrun
          rcases hrd2 : readBits chunks w1 c1 b1 cbits with ⟨idx, w2, c2, b2⟩
          rw [hrd2] at hrun
          split at hrun
          · exact ih w2 c2 b2 rest hrun ⟨st, hrest, hcst⟩
          · cases hrun
        | 2 =>
          simp only at hrun
          rcases hrd2 : readBits chunks w1 c1 b1 vbits with ⟨vidx, w2, c2, b2⟩
          rw [hrd2] at hrun
          split at hrun
          · exact ih w2 c2 b2 rest hrun ⟨st, hrest, hcst⟩
          · cases hrun
        | _ + 3 =>
          simp only at hrun
          rcases hrd2 : readBits chunks w1 c1 b1 5 with ⟨p, w2, c2, b2⟩
          rw [hrd2] at hrun
          split at hrun
          · exact ih w2 c2 b2 _ hrun
              ⟨st, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest), hcst⟩
          · cases hrun

theorem shard_complete
    {a b nCores cbits vbits nOps : Nat} {colX colY colZ coreZChunks valid8 chunks : Array Nat}
    (hcores : coresOK a b nCores colX colY colZ coreZChunks = true)
    (hstream : checkStream nCores cbits vbits coreZChunks valid8 chunks nOps = true)
    {c : Nat} (hcap : IsCap8Mask c) (hfree : ¬ LineCore1 a b c) :
    ∃ vidx < valid8.size, valid8[vidx]?.getD 0 = c := by
  refine runStream_sound hcores hcap hfree nOps 0 0 0 [(0, [], 134217727, 0)] hstream
    ⟨(0, [], 134217727, 0), List.mem_cons_self .., ?_⟩
  refine ⟨by decide, fun _ _ h => by simp at h, ?_, fun _ _ h => by simp at h,
    (fun _ h => by cases h), rfl⟩
  intro q hq _
  right
  change (2 ^ 27 - 1).testBit q = true
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hq

end TorusReducible.Plane.Closure
