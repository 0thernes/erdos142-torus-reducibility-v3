-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.Cap8Data

@[expose] public section

/-!
Pure-kernel 63,180-bit GMP bit-sliced SIMD verifier for all 24 `G`-orbit shards.
Proves `simdShardOK_sound`: for every `idx < 63180`, if `¬ LineCore1 repA repB (cap8Mask idx)`,
then `cap8Mask idx ∈ validMasks`.
-/

namespace TorusReducible.Plane.Closure

set_option maxRecDepth 32768
set_option maxHeartbeats 40000000

/-! ### 1. `cap8Full` ↔ `cap8Mask` bit-level bridge -/

private theorem canon8Col_lt_at {p : Nat} (hp : p < 27) : canon8Col p < 1 <<< 2340 :=
  of_decide_eq_true (List.all_eq_true.mp canon8Col_lt p (List.mem_range.mpr hp))

private theorem canon8_bit_eq {c p : Nat} (hc : c < 2340) (hp : p < 27) :
    (canon8Col p).testBit c = (canon8Mask c).testBit p := by
  have hq : c / 64 < 37 := by omega
  have hcm := List.all_eq_true.mp canon8_matches (c / 64) (List.mem_range.mpr hq)
  unfold canon8ChunkMatches at hcm
  have hj_lt : c % 64 < (if (c / 64) * 64 + 64 ≤ 2340 then 64 else 2340 - (c / 64) * 64) := by
    split <;> omega
  have h1 := List.all_eq_true.mp hcm (c % 64) (List.mem_range.mpr hj_lt)
  have h2 := beq_iff_eq.mp (List.all_eq_true.mp h1 p (List.mem_range.mpr hp))
  have hc_eq : c / 64 * 64 + c % 64 = c := by omega
  have hshr : c >>> 6 = c / 64 := Nat.shiftRight_eq_div_pow c 6
  have hand : c &&& 63 = c % 64 := by
    have : (63 : Nat) = 2 ^ 6 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  unfold canon8Mask
  rw [hshr, hand]
  rw [hc_eq] at h2
  exact h2

private theorem testBit_lt_one_shl {x n k : Nat} (hx : x < 1 <<< n) (hk : n ≤ k) :
    x.testBit k = false := by
  rw [Nat.shiftLeft_eq, Nat.one_mul] at hx
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) hk))

theorem cap8Full_testBit {p idx : Nat} (hp : p < 27) (hidx : idx < 63180) :
    (cap8Full p).testBit idx = (cap8Mask idx).testBit p := by
  have hfeq : cap8Full p = cap8Col p :=
    beq_iff_eq.mp (List.all_eq_true.mp cap8Full_eq_cap8Col p (List.mem_range.mpr hp))
  rw [hfeq]
  let c := idx % 2340
  let t := idx / 2340
  have hc : c < 2340 := Nat.mod_lt _ (by decide)
  have ht : t < 27 := by omega
  have hidx_eq : 2340 * t + c = idx := by omega
  -- Evaluate LHS: `(cap8Col p).testBit idx = (canon8Col (addIdx p (negIdx t))).testBit c`
  have hlhs : (cap8Col p).testBit idx = (canon8Col (addIdx p (negIdx t))).testBit c := by
    unfold cap8Col orRange
    cases h : (canon8Col (addIdx p (negIdx t))).testBit c with
    | true =>
      apply (orList_testBit _ (List.range 27) idx).mpr
      refine ⟨t, List.mem_range.mpr ht, ?_⟩
      rw [Nat.testBit_shiftLeft, decide_eq_true (by omega : 2340 * t ≤ idx), Bool.true_and]
      have hsub : idx - 2340 * t = c := by omega
      rw [hsub]; exact h
    | false =>
      cases hb : (orList (fun s => canon8Col (addIdx p (negIdx s)) <<< (2340 * s)) (List.range 27)).testBit idx with
      | false => rfl
      | true =>
        obtain ⟨s, hs, hsb⟩ := (orList_testBit _ (List.range 27) idx).mp hb
        have hs' := List.mem_range.mp hs
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hsb
        have hlt := canon8Col_lt_at (addIdx_lt p (negIdx s))
        have hsmall : idx - 2340 * s < 2340 := by
          apply Nat.lt_of_not_ge
          intro hge
          have h0 := testBit_lt_one_shl hlt hge
          rw [h0] at hsb; cases hsb.2
        have hst : s = t := by omega
        rw [hst] at hsb
        have hsub : idx - 2340 * t = c := by omega
        rw [hsub, h] at hsb; cases hsb.2
  -- Evaluate RHS: `(cap8Mask idx).testBit p = (canon8Mask c).testBit (addIdx p (negIdx t))`
  have hrhs : (cap8Mask idx).testBit p = (canon8Mask c).testBit (addIdx p (negIdx t)) := by
    unfold cap8Mask orRange
    change (orList (fun i => if (canon8Mask c).testBit i then 1 <<< addIdx i t else 0) (List.range 27)).testBit p =
      (canon8Mask c).testBit (addIdx p (negIdx t))
    cases h : (canon8Mask c).testBit (addIdx p (negIdx t)) with
    | true =>
      apply (orList_testBit _ (List.range 27) p).mpr
      refine ⟨addIdx p (negIdx t), List.mem_range.mpr (addIdx_lt _ _), ?_⟩
      rw [ite_eq_left h, testBit_one_shl]
      have hcan : addIdx (addIdx p (negIdx t)) t = p := by
        rw [addIdx_assoc, addIdx_comm (negIdx t) t, addIdx_neg_self, addIdx_zero_right hp]
      rw [hcan, decide_eq_true rfl]
    | false =>
      cases hb : (orList (fun i => if (canon8Mask c).testBit i then 1 <<< addIdx i t else 0) (List.range 27)).testBit p with
      | false => rfl
      | true =>
        obtain ⟨i, hi, hib⟩ := (orList_testBit _ (List.range 27) p).mp hb
        have hi' := List.mem_range.mp hi
        split at hib
        · rename_i hbit
          rw [testBit_one_shl, decide_eq_true_eq] at hib
          have heq : i = addIdx p (negIdx t) := by
            rw [← hib, addIdx_cancel hi' t]
          rw [heq, h] at hbit; cases hbit
        · simp at hib
  rw [hlhs, hrhs, canon8_bit_eq hc (addIdx_lt p (negIdx t))]

/-! ### 2. Flat 27-lane bit-sliced SIMD state (`Vec27`) -/

structure Vec27 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  v7 : Nat
  v8 : Nat
  v9 : Nat
  v10 : Nat
  v11 : Nat
  v12 : Nat
  v13 : Nat
  v14 : Nat
  v15 : Nat
  v16 : Nat
  v17 : Nat
  v18 : Nat
  v19 : Nat
  v20 : Nat
  v21 : Nat
  v22 : Nat
  v23 : Nat
  v24 : Nat
  v25 : Nat
  v26 : Nat

def Vec27.eqb (u v : Vec27) : Bool :=
  (u.v0 == v.v0) && (u.v1 == v.v1) && (u.v2 == v.v2) && (u.v3 == v.v3) && (u.v4 == v.v4) &&
  (u.v5 == v.v5) && (u.v6 == v.v6) && (u.v7 == v.v7) && (u.v8 == v.v8) && (u.v9 == v.v9) &&
  (u.v10 == v.v10) && (u.v11 == v.v11) && (u.v12 == v.v12) && (u.v13 == v.v13) && (u.v14 == v.v14) &&
  (u.v15 == v.v15) && (u.v16 == v.v16) && (u.v17 == v.v17) && (u.v18 == v.v18) && (u.v19 == v.v19) &&
  (u.v20 == v.v20) && (u.v21 == v.v21) && (u.v22 == v.v22) && (u.v23 == v.v23) && (u.v24 == v.v24) &&
  (u.v25 == v.v25) && (u.v26 == v.v26)

def Vec27.get (v : Vec27) (i : Nat) : Nat :=
  if i < 13 then
    if i < 6 then
      if i < 3 then
        if i < 1 then v.v0 else if i < 2 then v.v1 else v.v2
      else
        if i < 4 then v.v3 else if i < 5 then v.v4 else v.v5
    else
      if i < 9 then
        if i < 7 then v.v6 else if i < 8 then v.v7 else v.v8
      else
        if i < 11 then if i < 10 then v.v9 else v.v10
        else if i < 12 then v.v11 else v.v12
  else
    if i < 20 then
      if i < 16 then
        if i < 14 then v.v13 else if i < 15 then v.v14 else v.v15
      else
        if i < 18 then if i < 17 then v.v16 else v.v17
        else if i < 19 then v.v18 else v.v19
    else
      if i < 23 then
        if i < 21 then v.v20 else if i < 22 then v.v21 else v.v22
      else
        if i < 25 then if i < 24 then v.v23 else v.v24
        else if i < 26 then v.v25 else v.v26

def Vec27.ofFn (f : Nat → Nat) : Vec27 :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8,
   f 9, f 10, f 11, f 12, f 13, f 14, f 15, f 16, f 17,
   f 18, f 19, f 20, f 21, f 22, f 23, f 24, f 25, f 26⟩

def Vec27.orAll (v : Vec27) : Nat :=
  v.v0 ||| (v.v1 ||| (v.v2 ||| (v.v3 ||| (v.v4 ||| (v.v5 ||| (v.v6 ||| (v.v7 ||| (v.v8 |||
  (v.v9 ||| (v.v10 ||| (v.v11 ||| (v.v12 ||| (v.v13 ||| (v.v14 ||| (v.v15 ||| (v.v16 ||| (v.v17 |||
  (v.v18 ||| (v.v19 ||| (v.v20 ||| (v.v21 ||| (v.v22 ||| (v.v23 ||| (v.v24 ||| (v.v25 ||| v.v26)))))))))))))))))))))))))

private theorem nat_cases27 {i : Nat} (hi : i < 27) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
    i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨
    i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 := by
  omega

theorem Vec27.get_ofFn (f : Nat → Nat) {i : Nat} (hi : i < 27) :
    (Vec27.ofFn f).get i = f i := by
  rcases nat_cases27 hi with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem Vec27.eq_of_eqb {u v : Vec27} (h : Vec27.eqb u v = true) : u = v := by
  cases u; cases v
  simp only [Vec27.eqb, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  rfl

theorem Vec27.orAll_testBit (v : Vec27) (k : Nat) (h : v.orAll.testBit k = true) :
    ∃ i < 27, (v.get i).testBit k = true := by
  unfold Vec27.orAll at h
  simp only [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with
    h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26
  · exact ⟨0, by decide, h0⟩
  · exact ⟨1, by decide, h1⟩
  · exact ⟨2, by decide, h2⟩
  · exact ⟨3, by decide, h3⟩
  · exact ⟨4, by decide, h4⟩
  · exact ⟨5, by decide, h5⟩
  · exact ⟨6, by decide, h6⟩
  · exact ⟨7, by decide, h7⟩
  · exact ⟨8, by decide, h8⟩
  · exact ⟨9, by decide, h9⟩
  · exact ⟨10, by decide, h10⟩
  · exact ⟨11, by decide, h11⟩
  · exact ⟨12, by decide, h12⟩
  · exact ⟨13, by decide, h13⟩
  · exact ⟨14, by decide, h14⟩
  · exact ⟨15, by decide, h15⟩
  · exact ⟨16, by decide, h16⟩
  · exact ⟨17, by decide, h17⟩
  · exact ⟨18, by decide, h18⟩
  · exact ⟨19, by decide, h19⟩
  · exact ⟨20, by decide, h20⟩
  · exact ⟨21, by decide, h21⟩
  · exact ⟨22, by decide, h22⟩
  · exact ⟨23, by decide, h23⟩
  · exact ⟨24, by decide, h24⟩
  · exact ⟨25, by decide, h25⟩
  · exact ⟨26, by decide, h26⟩

/-! ### 3. Bit-sliced SIMD peeling step & soundness -/

def simdStep (aPts bPts : List Nat) (st : Vec27 × Vec27 × Vec27) : Vec27 × Vec27 × Vec27 :=
  let (vx, vy, vz) := st
  let nx := Vec27.ofFn fun i =>
    let xi := vx.get i
    if xi == 0 then 0 else
      xi &&& orList (fun j => vy.get j &&& vz.get (addIdx 1 (negSumIdx i j))) bPts
  let ny := Vec27.ofFn fun j =>
    let yj := vy.get j
    if yj == 0 then 0 else
      yj &&& orList (fun i => vx.get i &&& vz.get (addIdx 2 (negSumIdx j i))) aPts
  let nz := Vec27.ofFn fun k =>
    let zk := vz.get k
    if zk == 0 then 0 else
      zk &&& orList (fun i => vx.get i &&& vy.get (negSumIdx k i)) aPts
  (nx, ny, nz)

def simdIter (aPts bPts : List Nat) : Nat → Vec27 × Vec27 × Vec27 → Vec27 × Vec27 × Vec27
  | 0, st => st
  | n + 1, st => simdIter aPts bPts n (simdStep aPts bPts st)

def simdInit (repA repB invMask : Nat) : Vec27 × Vec27 × Vec27 :=
  (Vec27.ofFn fun i => if repA.testBit i then invMask else 0,
   Vec27.ofFn fun j => if repB.testBit j then invMask else 0,
   Vec27.ofFn fun k => cap8Full k &&& invMask)

def checkValidPairs : List Nat → List Nat → Bool
  | [], [] => true
  | idx :: is, m :: ms => decide (idx < 63180) && (cap8Mask idx == m) && checkValidPairs is ms
  | _, _ => false

def simdShardOK (repA repB : Nat) (aPts bPts : List Nat) (nIters : Nat)
    (validIdx validMasks : List Nat) : Bool :=
  aPts.all (fun i => decide (i < 27)) &&
  bPts.all (fun j => decide (j < 27)) &&
  checkValidPairs validIdx validMasks &&
  let validBitMask := orList (fun i => 1 <<< i) validIdx
  let invMask := ((1 <<< 63180) - 1) ^^^ validBitMask
  let st := simdIter aPts bPts nIters (simdInit repA repB invMask)
  let st' := simdStep aPts bPts st
  (st.1.orAll == invMask) && (st.2.1.orAll == invMask) && (st.2.2.orAll == invMask) &&
  Vec27.eqb st'.1 st.1 && Vec27.eqb st'.2.1 st.2.1 && Vec27.eqb st'.2.2 st.2.2

private def StateSub (repA repB : Nat) (st : Vec27 × Vec27 × Vec27) : Prop :=
  (∀ i < 27, repA.testBit i = false → st.1.get i = 0) ∧
  (∀ j < 27, repB.testBit j = false → st.2.1.get j = 0) ∧
  (∀ k < 27, ∀ idx, (st.2.2.get k).testBit idx = true → (cap8Full k).testBit idx = true)

private theorem simdInit_sub (repA repB invMask : Nat) :
    StateSub repA repB (simdInit repA repB invMask) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi hfa
    unfold simdInit; rw [Vec27.get_ofFn _ hi, hfa]; rfl
  · intro j hj hfb
    unfold simdInit; rw [Vec27.get_ofFn _ hj, hfb]; rfl
  · intro k hk idx hbit
    unfold simdInit at hbit; rw [Vec27.get_ofFn _ hk, Nat.testBit_and, Bool.and_eq_true] at hbit
    exact hbit.1

private theorem simdStep_sub (aPts bPts : List Nat) {repA repB : Nat} {st : Vec27 × Vec27 × Vec27}
    (h : StateSub repA repB st) : StateSub repA repB (simdStep aPts bPts st) := by
  rcases st with ⟨vx, vy, vz⟩
  obtain ⟨hA, hB, hZ⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i hi hfa
    unfold simdStep; dsimp only; rw [Vec27.get_ofFn _ hi, hA i hi hfa]; rfl
  · intro j hj hfb
    unfold simdStep; dsimp only; rw [Vec27.get_ofFn _ hj, hB j hj hfb]; rfl
  · intro k hk idx hbit
    unfold simdStep at hbit; dsimp only at hbit; rw [Vec27.get_ofFn _ hk] at hbit
    split at hbit
    · simp at hbit
    · rw [Nat.testBit_and, Bool.and_eq_true] at hbit
      exact hZ k hk idx hbit.1

private theorem simdIter_sub (aPts bPts : List Nat) {repA repB : Nat} :
    ∀ n st, StateSub repA repB st → StateSub repA repB (simdIter aPts bPts n st)
  | 0, _, h => h
  | n + 1, st, h => simdIter_sub aPts bPts n (simdStep aPts bPts st) (simdStep_sub aPts bPts h)

private theorem checkValidPairs_mem :
    ∀ {is ms : List Nat}, checkValidPairs is ms = true →
      ∀ idx ∈ is, cap8Mask idx ∈ ms
  | [], [], _, _, h => by cases h
  | i :: is, m :: ms, hok, idx, hmem => by
    simp only [checkValidPairs, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [hok.1.2]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem m (checkValidPairs_mem hok.2 idx hrest)
  | _ :: _, [], h, _, _ => by simp [checkValidPairs] at h
  | [], _ :: _, h, _, _ => by simp [checkValidPairs] at h

private def maskFromVec (v : Vec27) (idx : Nat) : Nat :=
  orRange (fun p => if (v.get p).testBit idx then 1 <<< p else 0) 27

private theorem maskFromVec_testBit (v : Vec27) (idx p : Nat) (hp : p < 27) :
    (maskFromVec v idx).testBit p = (v.get p).testBit idx := by
  unfold maskFromVec orRange
  cases h : (v.get p).testBit idx with
  | true =>
    apply (orList_testBit _ (List.range 27) p).mpr
    refine ⟨p, List.mem_range.mpr hp, ?_⟩
    rw [ite_eq_left h, testBit_one_shl, decide_eq_true rfl]
  | false =>
    cases hb : (orList (fun q => if (v.get q).testBit idx then 1 <<< q else 0) (List.range 27)).testBit p with
    | false => rfl
    | true =>
      obtain ⟨q, _, hq⟩ := (orList_testBit _ (List.range 27) p).mp hb
      split at hq
      · rename_i hqt
        rw [testBit_one_shl, decide_eq_true_eq] at hq
        subst hq; rw [h] at hqt; cases hqt
      · simp at hq

private theorem testBit_one_shl_sub_one (n i : Nat) :
    ((1 <<< n) - 1).testBit i = decide (i < n) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

theorem simdShardOK_sound {repA repB : Nat} {aPts bPts : List Nat} {nIters : Nat}
    {validIdx validMasks : List Nat}
    (hok : simdShardOK repA repB aPts bPts nIters validIdx validMasks = true)
    {idx : Nat} (hidx : idx < 63180)
    (hfree : ¬ LineCore1 repA repB (cap8Mask idx)) :
    cap8Mask idx ∈ validMasks := by
  unfold simdShardOK at hok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨haLt, hbLt⟩, hvp⟩, hrest⟩ := hok
  let validBitMask := orList (fun i => 1 <<< i) validIdx
  let invMask := ((1 <<< 63180) - 1) ^^^ validBitMask
  let st := simdIter aPts bPts nIters (simdInit repA repB invMask)
  let st' := simdStep aPts bPts st
  change (((((st.1.orAll = invMask ∧ st.2.1.orAll = invMask) ∧ st.2.2.orAll = invMask) ∧
    Vec27.eqb st'.1 st.1 = true) ∧ Vec27.eqb st'.2.1 st.2.1 = true) ∧ Vec27.eqb st'.2.2 st.2.2 = true) at hrest
  obtain ⟨⟨⟨⟨⟨hox, hoy⟩, hoz⟩, hfx⟩, hfy⟩, hfz⟩ := hrest
  cases hvb : validBitMask.testBit idx with
  | true =>
    obtain ⟨j, hjMem, hjBit⟩ := (orList_testBit (fun i => 1 <<< i) validIdx idx).mp hvb
    rw [testBit_one_shl, decide_eq_true_eq] at hjBit
    subst hjBit
    exact checkValidPairs_mem hvp j hjMem
  | false =>
    -- `idx` is in `invMask`: extract `LineCore1 repA repB (cap8Mask idx)` from fixed point `st`!
    have hinv : invMask.testBit idx = true := by
      dsimp only [invMask]
      rw [Nat.testBit_xor, testBit_one_shl_sub_one, decide_eq_true hidx, hvb]; rfl
    have hsub := simdIter_sub aPts bPts nIters (simdInit repA repB invMask) (simdInit_sub repA repB invMask)
    have hfxEq : st'.1 = st.1 := Vec27.eq_of_eqb hfx
    have hfyEq : st'.2.1 = st.2.1 := Vec27.eq_of_eqb hfy
    have hfzEq : st'.2.2 = st.2.2 := Vec27.eq_of_eqb hfz
    have hcore : LineCore1 repA repB (cap8Mask idx) := by
      let x := maskFromVec st.1 idx
      let y := maskFromVec st.2.1 idx
      let z := maskFromVec st.2.2 idx
      refine ⟨x, y, z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi hxi
        rw [maskFromVec_testBit _ _ _ hi] at hxi
        cases ha : repA.testBit i with
        | true => rfl
        | false => rw [hsub.1 i hi ha] at hxi; simp at hxi
      · intro j hj hyj
        rw [maskFromVec_testBit _ _ _ hj] at hyj
        cases hb : repB.testBit j with
        | true => rfl
        | false => rw [hsub.2.1 j hj hb] at hyj; simp at hyj
      · intro k hk hzk
        rw [maskFromVec_testBit _ _ _ hk] at hzk
        rw [← cap8Full_testBit hk hidx]
        exact hsub.2.2 k hk idx hzk
      · obtain ⟨i, hi, hbi⟩ := Vec27.orAll_testBit st.1 idx (by rw [hox]; exact hinv)
        exact ⟨i, hi, by rw [maskFromVec_testBit _ _ _ hi]; exact hbi⟩
      · obtain ⟨j, hj, hbj⟩ := Vec27.orAll_testBit st.2.1 idx (by rw [hoy]; exact hinv)
        exact ⟨j, hj, by rw [maskFromVec_testBit _ _ _ hj]; exact hbj⟩
      · obtain ⟨k, hk, hbk⟩ := Vec27.orAll_testBit st.2.2 idx (by rw [hoz]; exact hinv)
        exact ⟨k, hk, by rw [maskFromVec_testBit _ _ _ hk]; exact hbk⟩
      · intro i hi hxi
        rw [maskFromVec_testBit _ _ _ hi] at hxi
        have heq : st'.1.get i = st.1.get i := congrArg (fun v => v.get i) hfxEq
        have hstep : (st'.1.get i).testBit idx = true := by rw [heq]; exact hxi
        change ((Vec27.ofFn fun i => let xi := st.1.get i; if xi == 0 then 0 else
          xi &&& orList (fun j => st.2.1.get j &&& st.2.2.get (addIdx 1 (negSumIdx i j))) bPts).get i).testBit idx = true at hstep
        rw [Vec27.get_ofFn _ hi] at hstep
        dsimp only at hstep
        split at hstep
        · simp at hstep
        · rw [Nat.testBit_and, Bool.and_eq_true] at hstep
          obtain ⟨j, hjMem, hjk⟩ := (orList_testBit _ bPts idx).mp hstep.2
          have hjLt : j < 27 := hbLt j hjMem
          rw [Nat.testBit_and, Bool.and_eq_true] at hjk
          let k := addIdx 1 (negSumIdx i j)
          have hkLt : k < 27 := addIdx_lt _ _
          exact ⟨j, hjLt, k, hkLt, by rw [maskFromVec_testBit _ _ _ hjLt]; exact hjk.1,
            by rw [maskFromVec_testBit _ _ _ hkLt]; exact hjk.2, addIdx_target_x i j⟩
      · intro j hj hyj
        rw [maskFromVec_testBit _ _ _ hj] at hyj
        have heq : st'.2.1.get j = st.2.1.get j := congrArg (fun v => v.get j) hfyEq
        have hstep : (st'.2.1.get j).testBit idx = true := by rw [heq]; exact hyj
        change ((Vec27.ofFn fun j => let yj := st.2.1.get j; if yj == 0 then 0 else
          yj &&& orList (fun i => st.1.get i &&& st.2.2.get (addIdx 2 (negSumIdx j i))) aPts).get j).testBit idx = true at hstep
        rw [Vec27.get_ofFn _ hj] at hstep
        dsimp only at hstep
        split at hstep
        · simp at hstep
        · rw [Nat.testBit_and, Bool.and_eq_true] at hstep
          obtain ⟨i, hiMem, hik⟩ := (orList_testBit _ aPts idx).mp hstep.2
          have hiLt : i < 27 := haLt i hiMem
          rw [Nat.testBit_and, Bool.and_eq_true] at hik
          let k := addIdx 2 (negSumIdx j i)
          have hkLt : k < 27 := addIdx_lt _ _
          exact ⟨i, hiLt, k, hkLt, by rw [maskFromVec_testBit _ _ _ hiLt]; exact hik.1,
            by rw [maskFromVec_testBit _ _ _ hkLt]; exact hik.2, addIdx_target_y j i⟩
      · intro k hk hzk
        rw [maskFromVec_testBit _ _ _ hk] at hzk
        have heq : st'.2.2.get k = st.2.2.get k := congrArg (fun v => v.get k) hfzEq
        have hstep : (st'.2.2.get k).testBit idx = true := by rw [heq]; exact hzk
        change ((Vec27.ofFn fun k => let zk := st.2.2.get k; if zk == 0 then 0 else
          zk &&& orList (fun i => st.1.get i &&& st.2.1.get (negSumIdx k i)) aPts).get k).testBit idx = true at hstep
        rw [Vec27.get_ofFn _ hk] at hstep
        dsimp only at hstep
        split at hstep
        · simp at hstep
        · rw [Nat.testBit_and, Bool.and_eq_true] at hstep
          obtain ⟨i, hiMem, hij⟩ := (orList_testBit _ aPts idx).mp hstep.2
          have hiLt : i < 27 := haLt i hiMem
          rw [Nat.testBit_and, Bool.and_eq_true] at hij
          let j := negSumIdx k i
          have hjLt : j < 27 := negSumIdx_lt _ _
          exact ⟨i, hiLt, j, hjLt, by rw [maskFromVec_testBit _ _ _ hiLt]; exact hij.1,
            by rw [maskFromVec_testBit _ _ _ hjLt]; exact hij.2, addIdx_target_z k i⟩
    exact False.elim (hfree hcore)

end TorusReducible.Plane.Closure
