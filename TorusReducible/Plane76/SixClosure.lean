-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.JoinClosure

@[expose] public section

/-!
Unconditional pure-kernel closure of `Blocks.SixCoverage`, `NoPlane76`,
`c9_cube_shatter_222_unconditional`, and `torus_v3_shatter_74_243_unconditional`
(`v_3 <= 74/243 < 25/81`).
-/

namespace TorusReducible.Plane.Closure

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem transInvPt_one : (List.range 27).all (fun u => decide (transInvPt u 1 = u)) = true := by
  decide +kernel

private theorem transInvMask_one {m : Nat} (hm : m < 134217728) : transInvMask m 1 = m := by
  apply eq_of_bits27 (transInvMask_lt (by decide)) hm
  intro u hu
  rw [transInvMask_testBit (by decide) hu]
  have h1 : transInvPt u 1 = u := of_decide_eq_true (List.all_eq_true.mp transInvPt_one u (List.mem_range.mpr hu))
  have h2 : transPt u 1 = u := by have := transPt_inv (by decide : 1 ∈ [1, 3, 4, 5]) hu; rwa [h1] at this
  rw [h2]

private theorem transInvMask_shift {m t d : Nat} (hd : d ∈ [1, 3, 4, 5]) (ht : t < 27) :
    transInvMask (shiftMask m t) d = shiftMask (transInvMask m d) (transInvPt t d) := by
  apply eq_of_bits27 (transInvMask_lt hd) (shiftMask_lt _ _)
  intro u hu
  rw [transInvMask_testBit hd hu, shiftMask_testBit (transPt_lt hd hu),
      shiftMask_testBit hu, transInvMask_testBit hd (addIdx_lt _ _)]
  have hneg : transPt (negIdx (transInvPt t d)) d = negIdx t := by
    unfold negIdx
    rw [transPt_add hd (transInvPt_lt hd ht) (transInvPt_lt hd ht), transPt_inv hd ht]
  rw [transPt_add hd hu (negIdx_lt _), hneg]

private theorem canon8_strict_inc :
    (List.range 2339).all (fun c => decide (canon8Mask c < canon8Mask (c + 1))) = true := by
  decide +kernel

private theorem canon8_lt_of_lt {a b : Nat} (hab : a < b) (hb : b < 2340) :
    canon8Mask a < canon8Mask b := by
  induction b with
  | zero => omega
  | succ k ih =>
    have hstep : canon8Mask k < canon8Mask (k + 1) :=
      of_decide_eq_true (List.all_eq_true.mp canon8_strict_inc k (List.mem_range.mpr (by omega)))
    by_cases h : a = k
    · subst h; exact hstep
    · exact Nat.lt_trans (ih (by omega) (by omega)) hstep

private theorem canon8_inj {a b : Nat} (ha : a < 2340) (hb : b < 2340)
    (heq : canon8Mask a = canon8Mask b) : a = b := by
  by_cases h1 : a < b
  · exact False.elim (Nat.ne_of_lt (canon8_lt_of_lt h1 hb) heq)
  · by_cases h2 : b < a
    · exact False.elim (Nat.ne_of_lt (canon8_lt_of_lt h2 ha) heq.symm)
    · omega

private theorem formMask_inj {a b : Nat} (ha : a < 78) (hb : b < 78)
    (heq : formMask a = formMask b) : a = b := by
  have hall : (List.range 78).all (fun i => (List.range 78).all (fun j =>
      !(formMask i == formMask j) || decide (i = j))) = true := by decide +kernel
  have h := List.all_eq_true.mp (List.all_eq_true.mp hall a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb)
  rw [beq_iff_eq.mpr heq] at h
  exact of_decide_eq_true h

private theorem formMask_of_mem {m : Nat} (hm : m ∈ Join.forms) :
    ∃ i < 78, formMask i = m := by
  have hi : Join.forms.idxOf m < 78 := by
    rw [← FormBridge.forms_shape.1]
    exact List.idxOf_lt_length_iff.mpr hm
  refine ⟨Join.forms.idxOf m, hi, ?_⟩
  rw [(formMask_info hi).1]
  have hlt : Join.forms.idxOf m < Join.forms.length := by rw [FormBridge.forms_shape.1]; exact hi
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_idxOf]

private theorem capMask_nonempty_of_pop {m : Nat} (hpos : 0 < popcount27 m) :
    ∃ i < 27, m.testBit i = true := by
  have aux : ∀ l : List Nat, (∀ x ∈ l, x < 27) → 0 < countBits m l → ∃ i < 27, m.testBit i = true := by
    intro l hl hp
    induction l with
    | nil => simp [countBits] at hp
    | cons x xs ih =>
      unfold countBits at hp
      cases hb : m.testBit x with
      | true => exact ⟨x, hl x (List.mem_cons_self ..), hb⟩
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hp
        exact ih (fun y hy => hl y (List.mem_cons_of_mem x hy)) hp
  exact aux (List.range 27) (fun _ h => List.mem_range.mp h) hpos

private theorem isCap9_of_capF3 {T : Pt3 → Bool} (hc : IsCapF3 T) (h9 : countList ptsF3 T = 9) :
    IsCapMask (capCode T) ∧ popcount27 (capCode T) = 9 ∧
    ∃ i < 78, canonMask (capCode T) = formMask i := by
  have hm := isCapMask_of_capF3 hc
  have hp : popcount27 (capCode T) = 9 := by
    rw [popcount27_eq_countList]
    unfold countList
    rw [listSum_congr (fun p hp => by unfold FormBridge.bits; rw [capCode_bit T hp])]
    exact h9
  have hmem : canonMask (capCode T) ∈ Join.forms := by
    rw [canonMask_eq_canonCode]; exact FormBridge.nine_forms hc h9
  obtain ⟨i, hi, hfeq⟩ := formMask_of_mem hmem
  exact ⟨hm, hp, i, hi, hfeq.symm⟩

private theorem isCap9_transInv {m d : Nat} (hd : d ∈ [1, 3, 4, 5])
    (hm : IsCapMask m) (h9 : popcount27 m = 9) :
    IsCapMask (transInvMask m d) ∧ popcount27 (transInvMask m d) = 9 ∧
    ∃ i < 78, canonMask (transInvMask m d) = formMask i := by
  have hcm := isCapMask_transInv hd hm
  have hpop : popcount27 (transInvMask m d) = 9 := by
    rw [← h9]
    -- Use `popcount27_eq_countList` + `countList_bijection` via `FormBridge.bits`
    rw [popcount27_eq_countList, popcount27_eq_countList]
    refine countList_bijection ptsF3 ptsF3 (nodup_grid3Pts 3) (nodup_grid3Pts 3)
      (fun p => FormBridge.pt (transPt (capIndex p) d)) (fun p => FormBridge.pt (transInvPt (capIndex p) d))
      (fun p hp => FormBridge.memPt (transPt_lt hd (by obtain ⟨h1,h2,h3⟩ := mem_ptsF3.mp hp; unfold capIndex; omega)))
      (fun p hp => FormBridge.memPt (transInvPt_lt hd (by obtain ⟨h1,h2,h3⟩ := mem_ptsF3.mp hp; unfold capIndex; omega)))
      ?_ ?_ _ _ ?_
    · intro p hp
      have hi : capIndex p < 27 := by obtain ⟨h1,h2,h3⟩ := mem_ptsF3.mp hp; unfold capIndex; omega
      rw [FormBridge.ptIndex (transPt_lt hd hi), transInvPt_inv hd hi]
      rcases p with ⟨x, y, z⟩; obtain ⟨h1, h2, h3⟩ := mem_ptsF3.mp hp; dsimp only at h1 h2 h3
      unfold FormBridge.pt capIndex; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
    · intro p hp
      have hi : capIndex p < 27 := by obtain ⟨h1,h2,h3⟩ := mem_ptsF3.mp hp; unfold capIndex; omega
      rw [FormBridge.ptIndex (transInvPt_lt hd hi), transPt_inv hd hi]
      rcases p with ⟨x, y, z⟩; obtain ⟨h1, h2, h3⟩ := mem_ptsF3.mp hp; dsimp only at h1 h2 h3
      unfold FormBridge.pt capIndex; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
    · intro p hp
      have hi : capIndex p < 27 := by obtain ⟨h1,h2,h3⟩ := mem_ptsF3.mp hp; unfold capIndex; omega
      unfold FormBridge.bits; rw [FormBridge.ptIndex (transPt_lt hd hi), transInvMask_testBit hd hi]
  have hcf := isCapF3_of_isCapMask hcm
  have hc9 : countList ptsF3 (FormBridge.bits (transInvMask m d)) = 9 := by
    rw [← popcount27_eq_countList, hpop]
  have hmem : canonMask (transInvMask m d) ∈ Join.forms := by
    rw [← FormBridge.code_decode hcm.1, canonMask_eq_canonCode]
    exact FormBridge.nine_forms hcf hc9
  obtain ⟨i, hi, hfeq⟩ := formMask_of_mem hmem
  exact ⟨hcm, hpop, i, hi, hfeq.symm⟩

private theorem listedSix_cap {B : Board} (h : Blocks.ListedSix B)
    (a b : Nat) (ha : a < 3) (hb : b < 3) :
    IsCapF3 (sliceAt B a b) := by
  have H : ∀ i : Nat, i < 9 → ∃ ids ∈ Blocks.six, i ∈ ids := by
    intro i hi
    have : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨[0,1,2], by decide, by decide⟩
    · exact ⟨[0,1,2], by decide, by decide⟩
    · exact ⟨[0,1,2], by decide, by decide⟩
    · exact ⟨[0,3,6], by decide, by decide⟩
    · exact ⟨[0,4,8], by decide, by decide⟩
    · exact ⟨[3,4,5], by decide, by decide⟩
    · exact ⟨[0,3,6], by decide, by decide⟩
    · exact ⟨[1,4,7], by decide, by decide⟩
    · exact ⟨[0,4,8], by decide, by decide⟩
  obtain ⟨ids, hids, hmem⟩ := H (3 * a + b) (by omega)
  have hc := fibre_cap ((test_sound _ _).mp (h.2.2.2.2 ids hids)) a b ha hb
  have he : (fun p => restrictTo ids (readBoard B) (embed a b p)) = sliceAt B a b := by
    funext p
    have aux : 3 * ((embed a b p).2.1 % 3) + (embed a b p).2.2 % 3 = 3 * a + b := by
      simp only [embed]; omega
    simp only [restrictTo, sliceAt, aux, decide_eq_true hmem, Bool.and_true]
  rw [he] at hc
  exact hc

/-- Unified diagonal reduction lemma for BOTH `[0, 4, 8]` (`d = 4`) and `[1, 3, 8]` (`d = 5`)! -/
private theorem diag_branch_sound {mA mB mC iA iB d : Nat}
    (hd : d = 4 ∨ d = 5)
    (hiA : iA < 78) (hiB : iB < 78)
    (hmA_eq : mA = formMask iA) (hmA_cap : IsCapMask mA) (hmA_pop : popcount27 mA = 9)
    (hmB_cap : IsCapMask mB) (hmB_pop : popcount27 mB = 9) (hmB_can : canonMask mB = formMask iB)
    (hmC_cap8 : IsCap8Mask mC) (hmC_can : canonMask mC = mC)
    (hfree : ¬ LineCore1 (transInvMask mA d) (transInvMask mB d) (transInvMask (shiftMask mC (negIdx 4)) d)) :
    ∃ cid < 2340, mC = canon8Mask cid ∧
      (if sharedSlot cid < 1647 then
        ∃ slot < 64, ∃ tB < 27, mB = shiftMask (formMask iB) tB ∧
          (if d == 4 then
            valid0Mask.testBit (64 * sharedSlot cid + slot) = true ∧
            readPlane7 b0I0Plane (64 * sharedSlot cid + slot) = iA ∧
            readPlane7 b0I4Plane (64 * sharedSlot cid + slot) = iB ∧
            readPlane5 b0T4Plane (64 * sharedSlot cid + slot) = tB
          else
            valid1Mask.testBit (64 * sharedSlot cid + slot) = true ∧
            readPlane7 b1I1Plane (64 * sharedSlot cid + slot) = iA ∧
            readPlane7 b1I3Plane (64 * sharedSlot cid + slot) = iB ∧
            readPlane5 b1T3Plane (64 * sharedSlot cid + slot) = tB)
       else (if d == 4 then d0OnlyMask.testBit cid = true else d1OnlyMask.testBit cid = true)) := by
  have hdMem : d ∈ [1, 3, 4, 5] := by rcases hd with rfl | rfl <;> decide
  let a := transInvMask mA d
  let b := transInvMask mB d
  let c := transInvMask (shiftMask mC (negIdx 4)) d
  obtain ⟨ha_cap, ha_pop, ia, hia, ha_can⟩ := isCap9_transInv hdMem hmA_cap hmA_pop
  obtain ⟨hb_cap, hb_pop, ib, hib, hb_can⟩ := isCap9_transInv hdMem hmB_cap hmB_pop
  have hc_cap8 : IsCap8Mask c := isCap8Mask_transInv hdMem (isCap8Mask_shift hmC_cap8)
  obtain ⟨ta, hta, htaEq⟩ := shift_exists_canon ha_cap.1
  rw [ha_can] at htaEq
  obtain ⟨tb, htb, htbEq⟩ := shift_exists_canon hb_cap.1
  rw [hb_can] at htbEq
  let tcL := negIdx (addIdx ta tb)
  have htcL : tcL < 27 := negIdx_lt _
  have hcL_cap8 : IsCap8Mask (shiftMask c tcL) := isCap8Mask_shift hc_cap8
  have hfree_can : ¬ LineCore1 (formMask ia) (formMask ib) (shiftMask c tcL) := by
    intro hcore
    have hsum : addIdx (addIdx (negIdx ta) (negIdx tb)) (negIdx tcL) = 0 := by
      have hnt : negIdx tcL = addIdx ta tb := negIdx_negIdx (addIdx_lt _ _)
      rw [hnt, ← negIdx_add, addIdx_comm (negIdx (addIdx ta tb)) (addIdx ta tb), addIdx_neg_self]
    have h1 := lineCore1_shift_mp hsum hcore
    rw [← htaEq, ← htbEq, shiftMask_comp, shiftMask_comp, shiftMask_comp,
        addIdx_neg_self, addIdx_neg_self, addIdx_neg_self,
        shiftMask_zero ha_cap.1, shiftMask_zero hb_cap.1, shiftMask_zero hc_cap8.1.1] at h1
    exact hfree h1
  obtain ⟨c_rep, hrepMem, hc_eq⟩ := orbit_entry_of_peel hia hib hcL_cap8 hfree_can
  obtain ⟨pts, pk, hptsLt, hptsEq, hchk⟩ := diag_entry_certified hia hib hd hrepMem
  unfold checkDiagEntry at hchk
  dsimp only at hchk
  let cid := pk &&& 4095
  let tc := (pk >>> 12) &&& 31
  let slot := (pk >>> 17) &&& 127
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨hcid, htc⟩, hmapEq⟩, hbranch⟩ := hchk
  have hinv := (orbit_info hia hib).2.2.2.2.1
  rw [fastDiagMap_eq hinv (negIdx_lt _) hdMem htc hptsLt hptsEq, ← hc_eq] at hmapEq
  -- Simplify `shiftMask (shiftMask (transMask (shiftMask c tcL) d) 4) tc = canon8Mask cid`!
  have hct_simp : shiftMask (shiftMask (transMask (shiftMask c tcL) d) 4) tc =
      shiftMask mC (addIdx (transPt tcL d) tc) := by
    rw [transMask_shift hdMem htcL]
    dsimp only [c]
    rw [transMask_transInvMask hdMem (shiftMask_lt _ _), shiftMask_comp, shiftMask_comp, shiftMask_comp]
    have h4 : addIdx (negIdx 4) (addIdx (transPt tcL d) (addIdx 4 tc)) = addIdx (transPt tcL d) tc := by
      rw [← addIdx_assoc, addIdx_comm (negIdx 4) (transPt tcL d), addIdx_assoc,
          ← addIdx_assoc (negIdx 4) 4 tc, addIdx_comm (negIdx 4) 4, addIdx_neg_self,
          addIdx_comm 0 tc, addIdx_zero_right htc]
    rw [h4]
  rw [hct_simp] at hmapEq
  have hmC_eq : mC = canon8Mask cid := by
    have := congrArg canonMask hmapEq
    rw [canonMask_shift hmC_cap8.1.1, hmC_can, canon8_is_canon_of_simd hcid] at this
    exact this
  have htc_val : addIdx (transPt tcL d) tc = 0 := by
    rw [← hmC_eq] at hmapEq
    have h0 := hmapEq.trans (shiftMask_zero hmC_cap8.1.1).symm
    have hpop8 := hmC_cap8.2
    exact cap_shift_unique hmC_cap8.1 (capMask_nonempty_of_pop (by omega)) (addIdx_lt _ _) (by decide) h0
  -- Now extract `(dIdx ia, dT ia)` and `(dIdx ib, dT ib)`!
  have htrA := transport_info hia
  have htrB := transport_info hib
  have htransA : transMask (formMask ia) d = shiftMask mA (transPt ta d) := by
    rw [← htaEq, transMask_shift hdMem hta, transMask_transInvMask hdMem hmA_cap.1]
  have htransB : transMask (formMask ib) d = shiftMask mB (transPt tb d) := by
    rw [← htbEq, transMask_shift hdMem htb, transMask_transInvMask hdMem hmB_cap.1]
  have hmap_idx_t : ∀ (idxA tA idxB tB : Nat),
      idxA < 78 → tA < 27 → idxB < 78 → tB < 27 →
      shiftMask (transMask (formMask ia) d) tA = formMask idxA →
      shiftMask (transMask (formMask ib) d) tB = formMask idxB →
      idxA = iA ∧ idxB = iB ∧
      mB = shiftMask (formMask iB) (addIdx (negIdx tB) (negIdx (addIdx tc tA))) := by
    intro idxA tA idxB tB hIdxA htA hIdxB htB hEqA hEqB
    rw [htransA, shiftMask_comp] at hEqA
    rw [htransB, shiftMask_comp] at hEqB
    have hA_eq : iA = idxA := by
      have := congrArg canonMask hEqA
      rw [canonMask_shift hmA_cap.1, hmA_eq, (formMask_info hiA).2.1, (formMask_info hIdxA).2.1] at this
      exact formMask_inj hiA hIdxA this
    subst hA_eq
    have htA_zero : addIdx (transPt ta d) tA = 0 := by
      rw [← hmA_eq] at hEqA
      exact cap_shift_unique hmA_cap (capMask_nonempty_of_pop (by omega)) (addIdx_lt _ _) (by decide)
        (hEqA.trans (shiftMask_zero hmA_cap.1).symm)
    have hB_eq : iB = idxB := by
      have := congrArg canonMask hEqB
      rw [canonMask_shift hmB_cap.1, hmB_can, (formMask_info hIdxB).2.1] at this
      exact formMask_inj hiB hIdxB this
    subst hB_eq
    refine ⟨rfl, rfl, ?_⟩
    rw [← hEqB, shiftMask_comp]
    -- Show `addIdx (addIdx (transPt tb d) tB) (addIdx (negIdx tB) (negIdx (addIdx tc tA))) = 0`!
    have htA_eq : tA = negIdx (transPt ta d) := by
      have := congrArg (fun x => addIdx (negIdx (transPt ta d)) x) htA_zero
      rw [← addIdx_assoc, addIdx_comm (negIdx _) (transPt ta d), addIdx_neg_self,
          addIdx_comm 0 tA, addIdx_zero_right htA, addIdx_zero_right (negIdx_lt _)] at this
      exact this
    have htc_eq : tc = negIdx (transPt tcL d) := by
      have := congrArg (fun x => addIdx (negIdx (transPt tcL d)) x) htc_val
      rw [← addIdx_assoc, addIdx_comm (negIdx _) (transPt tcL d), addIdx_neg_self,
          addIdx_comm 0 tc, addIdx_zero_right htc, addIdx_zero_right (negIdx_lt _)] at this
      exact this
    have hsum_tb : addIdx (transPt tb d) (negIdx (addIdx tc tA)) = 0 := by
      rw [htc_eq, htA_eq, ← negIdx_add, negIdx_negIdx (addIdx_lt _ _), ← transPt_add hdMem htcL hta,
          ← transPt_add hdMem htb (addIdx_lt _ _)]
      have h0 : addIdx tb (addIdx tcL ta) = 0 := by
        dsimp only [tcL]
        rw [addIdx_comm tcL ta, ← addIdx_assoc, addIdx_comm tb ta, addIdx_neg_self]
      rw [h0]
      have hz : transPt 0 d = 0 := by rcases hd with rfl | rfl <;> rfl
      exact hz
    have htot : addIdx (addIdx (transPt tb d) tB) (addIdx (negIdx tB) (negIdx (addIdx tc tA))) = 0 := by
      rw [addIdx_assoc (transPt tb d) tB _, ← addIdx_assoc tB (negIdx tB) _,
          addIdx_neg_self, addIdx_comm 0 _, addIdx_zero_right (negIdx_lt _), hsum_tb]
    rw [htot, shiftMask_zero hmB_cap.1]
  refine ⟨cid, hcid, hmC_eq, ?_⟩
  by_cases hsh : sharedSlot cid < 1647
  · rw [ite_eq_left hsh]
    rw [ite_eq_left hsh] at hbranch
    rcases hd with rfl | rfl
    · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbranch
      simp only [beq_self_eq_true, ↓reduceIte]
      obtain ⟨hA, hB, hmB_sh⟩ := hmap_idx_t (d4Idx ia) (d4T ia) (d4Idx ib) (d4T ib)
        htrA.2.2.1 htrA.2.2.2.1 htrB.2.2.1 htrB.2.2.2.1
        htrA.2.2.2.2.2.2.2.1 htrB.2.2.2.2.2.2.2.1
      refine ⟨slot, hbranch.1.1.1.1, addIdx (negIdx (d4T ib)) (negIdx (addIdx tc (d4T ia))), addIdx_lt _ _, hmB_sh,
        hbranch.1.1.1.2, by rw [hbranch.1.1.2, hA], by rw [hbranch.1.2, hB], hbranch.2⟩
    · simp only [show ¬(5 = 4) by decide, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbranch
      simp only [show (5 == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hA, hB, hmB_sh⟩ := hmap_idx_t (d5Idx ia) (d5T ia) (d5Idx ib) (d5T ib)
        htrA.2.2.2.2.1 htrA.2.2.2.2.2.1 htrB.2.2.2.2.1 htrB.2.2.2.2.2.1
        htrA.2.2.2.2.2.2.2.2 htrB.2.2.2.2.2.2.2.2
      refine ⟨slot, hbranch.1.1.1.1, addIdx (negIdx (d5T ib)) (negIdx (addIdx tc (d5T ia))), addIdx_lt _ _, hmB_sh,
        hbranch.1.1.1.2, by rw [hbranch.1.1.2, hA], by rw [hbranch.1.2, hB], hbranch.2⟩
  · rw [ite_eq_right hsh]
    rw [ite_eq_right hsh] at hbranch
    rcases hd with rfl | rfl <;> simpa using hbranch

/-- **UNCONDITIONAL PROOF OF `Blocks.SixCoverage`:**
Every 243-point board `B` satisfying `ListedSix B` (only the 6 individual lines,
3 normalized caps, and slice sizes `[9,9,8,9,9,8,8,8,8]`) is covered by one of
the 6,732 blocked cross configurations in `Blocks.board`. -/
theorem sixCoverage_proved : Blocks.SixCoverage := by
  intro B h
  obtain ⟨hL0, hL1, hL8, hsizes, hpeels⟩ := h
  have hcap (f : Nat) (hf : f < 9) : IsCapF3 (sliceAt B (f / 3) (f % 3)) :=
    listedSix_cap ⟨hL0, hL1, hL8, hsizes, hpeels⟩ (f / 3) (f % 3) (by omega) (by omega)
  -- Unpack slice sizes from `hsizes`
  simp only [sizes, List.cons.injEq, and_true] at hsizes
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := hsizes
  let m (f : Nat) : Nat := capCode (sliceAt B (f / 3) (f % 3))
  have hm0_info := isCap9_of_capF3 (hcap 0 (by decide)) hs0
  have hm1_info := isCap9_of_capF3 (hcap 1 (by decide)) hs1
  have hm3_info := isCap9_of_capF3 (hcap 3 (by decide)) hs3
  have hm4_info := isCap9_of_capF3 (hcap 4 (by decide)) hs4
  obtain ⟨hm0_cap, hm0_pop, i0, hi0, hm0_can⟩ := hm0_info
  obtain ⟨hm1_cap, hm1_pop, i1, hi1, hm1_can⟩ := hm1_info
  obtain ⟨hm3_cap, hm3_pop, i3, hi3, hm3_can⟩ := hm3_info
  obtain ⟨hm4_cap, hm4_pop, i4, hi4, hm4_can⟩ := hm4_info
  have hm0_eq : m 0 = formMask i0 := by
    have hmem : m 0 ∈ Join.forms := FormBridge.nine_catalogue_subset hL0
    obtain ⟨j, hj, hjeq⟩ := formMask_of_mem hmem
    have hcan : canonMask (m 0) = m 0 := by rw [← hjeq]; exact (formMask_info hj).2.1
    exact hcan.symm.trans hm0_can
  have hm1_eq : m 1 = formMask i1 := by
    have hmem : m 1 ∈ Join.forms := FormBridge.nine_catalogue_subset hL1
    obtain ⟨j, hj, hjeq⟩ := formMask_of_mem hmem
    have hcan : canonMask (m 1) = m 1 := by rw [← hjeq]; exact (formMask_info hj).2.1
    exact hcan.symm.trans hm1_can
  have hm2_8 : IsCap8Mask (m 2) := isCap8Mask_of_capF3 (hcap 2 (by decide)) hs2
  have hm5_8 : IsCap8Mask (m 5) := isCap8Mask_of_capF3 (hcap 5 (by decide)) hs5
  have hm6_8 : IsCap8Mask (m 6) := isCap8Mask_of_capF3 (hcap 6 (by decide)) hs6
  have hm7_8 : IsCap8Mask (m 7) := isCap8Mask_of_capF3 (hcap 7 (by decide)) hs7
  have hm8_8 : IsCap8Mask (m 8) := isCap8Mask_of_capF3 (hcap 8 (by decide)) hs8
  have hm8_can : canonMask (m 8) = m 8 := by
    obtain ⟨T', _, _, hT'⟩ := catalogue_iff.mp hL8
    obtain ⟨t, ht, htEq⟩ := canon_witness T'
    have htLt : capIndex t < 27 := by obtain ⟨h1, h2, h3⟩ := mem_ptsF3.mp ht; unfold capIndex; omega
    have hpt : FormBridge.pt (capIndex t) = t := by
      rcases t with ⟨x, y, z⟩; obtain ⟨h1, h2, h3⟩ := mem_ptsF3.mp ht; dsimp only at h1 h2 h3
      unfold FormBridge.pt capIndex; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
    have hs := capCode_shift (T := T') htLt
    rw [hpt] at hs
    change capCode (fun p => T' (plusPoint p t)) = canonCode T' at htEq
    have hmeq : m 8 = shiftMask (capCode T') (negIdx (capIndex t)) := by
      change capCode (sliceAt B 2 2) = _; rw [← hT', ← htEq, hs]
    rw [hmeq, canonMask_shift (capCode_lt_27 T'), canonMask_eq_canonCode, ← htEq, hs]
  -- 1. Four side lines → `hH01`, `hH34`, `hV03`, `hV14`!
  have hH01 : Join.horizontal.testBit (78 * i0 + i1) = true := by
    have hnf := lineCore1_contradicts_locPeels B (by decide : (0, 1, 2, 1, 1) ∈ lineSpecs)
      (hpeels [0, 1, 2] (by decide))
    rw [transInvMask_one hm0_cap.1, transInvMask_one hm1_cap.1, transInvMask_one (shiftMask_lt _ _)] at hnf
    change ¬ LineCore1 (m 0) (m 1) (shiftMask (m 2) (negIdx 1)) at hnf
    rw [hm0_eq, hm1_eq] at hnf
    exact side_horizontal_of_peel hi0 hi1 (isCap8Mask_shift hm2_8) hnf
  obtain ⟨t3s, ht3s, ht3sEq⟩ := shift_exists_canon hm3_cap.1
  rw [hm3_can] at ht3sEq
  obtain ⟨t4s, ht4s, ht4sEq⟩ := shift_exists_canon hm4_cap.1
  rw [hm4_can] at ht4sEq
  have hH34 : Join.horizontal.testBit (78 * i3 + i4) = true := by
    have hnf := lineCore1_contradicts_locPeels B (by decide : (3, 4, 5, 1, 1) ∈ lineSpecs)
      (hpeels [3, 4, 5] (by decide))
    rw [transInvMask_one hm3_cap.1, transInvMask_one hm4_cap.1, transInvMask_one (shiftMask_lt _ _)] at hnf
    change ¬ LineCore1 (m 3) (m 4) (shiftMask (m 5) (negIdx 1)) at hnf
    let tc := negIdx (addIdx t3s t4s)
    have hnf' : ¬ LineCore1 (formMask i3) (formMask i4) (shiftMask (shiftMask (m 5) (negIdx 1)) tc) := by
      intro hcore
      have hsum : addIdx (addIdx (negIdx t3s) (negIdx t4s)) (negIdx tc) = 0 := by
        have hnt : negIdx tc = addIdx t3s t4s := negIdx_negIdx (addIdx_lt _ _)
        rw [hnt, ← negIdx_add, addIdx_comm (negIdx (addIdx t3s t4s)) (addIdx t3s t4s), addIdx_neg_self]
      have h1 := lineCore1_shift_mp hsum hcore
      rw [← ht3sEq, ← ht4sEq, shiftMask_comp, shiftMask_comp, shiftMask_comp,
          addIdx_neg_self, addIdx_neg_self, addIdx_neg_self,
          shiftMask_zero hm3_cap.1, shiftMask_zero hm4_cap.1, shiftMask_zero (shiftMask_lt _ _)] at h1
      exact hnf h1
    exact side_horizontal_of_peel hi3 hi4 (isCap8Mask_shift (isCap8Mask_shift hm5_8)) hnf'
  have hV03 : Join.vertical.testBit (78 * i0 + i3) = true := by
    have hnf := lineCore1_contradicts_locPeels B (by decide : (0, 3, 6, 3, 3) ∈ lineSpecs)
      (hpeels [0, 3, 6] (by decide))
    change ¬ LineCore1 (transInvMask (m 0) 3) (transInvMask (m 3) 3)
      (transInvMask (shiftMask (m 6) (negIdx 3)) 3) at hnf
    rw [hm0_eq] at hnf
    let s3 := transInvPt t3s 3
    have hnf' : ¬ LineCore1 (transInvMask (formMask i0) 3) (transInvMask (formMask i3) 3)
        (shiftMask (transInvMask (shiftMask (m 6) (negIdx 3)) 3) (negIdx s3)) := by
      intro hcore
      have hsum : addIdx (addIdx 0 (negIdx s3)) s3 = 0 := by
        rw [addIdx_comm 0 _, addIdx_zero_right (negIdx_lt _), addIdx_comm (negIdx s3) s3, addIdx_neg_self]
      have h1 := lineCore1_shift_mp hsum hcore
      rw [← ht3sEq, transInvMask_shift (by decide) ht3s, shiftMask_comp, shiftMask_comp,
          shiftMask_zero (transInvMask_lt (by decide)), addIdx_neg_self,
          addIdx_comm (negIdx s3) s3, addIdx_neg_self,
          shiftMask_zero (transInvMask_lt (by decide)), shiftMask_zero (transInvMask_lt (by decide))] at h1
      exact hnf h1
    exact side_vertical_of_peel hi0 hi3 (isCap8Mask_shift (isCap8Mask_transInv (by decide) (isCap8Mask_shift hm6_8))) hnf'
  have hV14 : Join.vertical.testBit (78 * i1 + i4) = true := by
    have hnf := lineCore1_contradicts_locPeels B (by decide : (1, 4, 7, 3, 3) ∈ lineSpecs)
      (hpeels [1, 4, 7] (by decide))
    change ¬ LineCore1 (transInvMask (m 1) 3) (transInvMask (m 4) 3)
      (transInvMask (shiftMask (m 7) (negIdx 3)) 3) at hnf
    rw [hm1_eq] at hnf
    let s4 := transInvPt t4s 3
    have hnf' : ¬ LineCore1 (transInvMask (formMask i1) 3) (transInvMask (formMask i4) 3)
        (shiftMask (transInvMask (shiftMask (m 7) (negIdx 3)) 3) (negIdx s4)) := by
      intro hcore
      have hsum : addIdx (addIdx 0 (negIdx s4)) s4 = 0 := by
        rw [addIdx_comm 0 _, addIdx_zero_right (negIdx_lt _), addIdx_comm (negIdx s4) s4, addIdx_neg_self]
      have h1 := lineCore1_shift_mp hsum hcore
      rw [← ht4sEq, transInvMask_shift (by decide) ht4s, shiftMask_comp, shiftMask_comp,
          shiftMask_zero (transInvMask_lt (by decide)), addIdx_neg_self,
          addIdx_comm (negIdx s4) s4, addIdx_neg_self,
          shiftMask_zero (transInvMask_lt (by decide)), shiftMask_zero (transInvMask_lt (by decide))] at h1
      exact hnf h1
    exact side_vertical_of_peel hi1 hi4 (isCap8Mask_shift (isCap8Mask_transInv (by decide) (isCap8Mask_shift hm7_8))) hnf'
  -- 2. Diagonals `[0, 4, 8]` (`d = 4`) and `[1, 3, 8]` (`d = 5`)!
  have hD0 := diag_branch_sound (Or.inl rfl) hi0 hi4 hm0_eq hm0_cap hm0_pop hm4_cap hm4_pop hm4_can hm8_8 hm8_can
    (lineCore1_contradicts_locPeels B (by decide : (0, 4, 8, 4, 4) ∈ lineSpecs) (hpeels [0, 4, 8] (by decide)))
  have hD1 := diag_branch_sound (Or.inr rfl) hi1 hi3 hm1_eq hm1_cap hm1_pop hm3_cap hm3_pop hm3_can hm8_8 hm8_can
    (lineCore1_contradicts_locPeels B (by decide : (1, 3, 8, 5, 4) ∈ lineSpecs) (hpeels [1, 3, 8] (by decide)))
  obtain ⟨cid0, hcid0, hm8_0, hb0⟩ := hD0
  obtain ⟨cid1, hcid1, hm8_1, hb1⟩ := hD1
  have hcid_eq : cid0 = cid1 := canon8_inj hcid0 hcid1 (hm8_0.symm.trans hm8_1)
  subst hcid_eq
  have hsh := sharedTables_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hsh
  by_cases hslot : sharedSlot cid0 < 1647
  · rw [ite_eq_left hslot] at hb0 hb1
    simp only [beq_self_eq_true, ↓reduceIte] at hb0
    simp only [show (5 == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hb1
    obtain ⟨r, hr, t4, ht4, hm4_sh, hv0, hb0_0, hb0_4, hb0_t4⟩ := hb0
    obtain ⟨q, hq, t3, ht3, hm3_sh, hv1, hb1_1, hb1_3, hb1_t3⟩ := hb1
    have hcid_back : sharedCid (sharedSlot cid0) = cid0 := by
      have h1 := hsh.1.2 cid0 (List.mem_range.mpr hcid0)
      rw [ite_eq_left hslot] at h1
      exact beq_iff_eq.mp h1
    obtain ⟨col, hcolLt, hcolCov⟩ := swar_to_board hslot hr hq hi0 hi1 hi3 hi4 ht3 ht4
      hv0 hv1 hb0_0 hb0_4 hb0_t4 hb1_1 hb1_3 hb1_t3 hH01 hH34 hV03 hV14
    refine ⟨col, hcolLt, ?_⟩
    intro p hp hmem
    have hc := hcolCov p hp hmem
    rcases p with ⟨px, py, pz⟩
    obtain ⟨hpx, hpy, hpz⟩ := mem_grid399Pts.mp hp
    dsimp only at hpx hpy hpz hc
    let f := 3 * (py % 3) + pz % 3
    let qPt : Pt3 := (px, py / 3, pz / 3)
    have hqMem : qPt ∈ ptsF3 := mem_ptsF3.mpr (by dsimp only [qPt]; exact ⟨hpx, by omega, by omega⟩)
    have hpEmb : embed (f / 3) (f % 3) qPt = (px, py, pz) := by
      unfold embed; dsimp only [f, qPt]; simp only [Prod.mk.injEq, true_and]; exact ⟨by omega, by omega⟩
    simp only [restrictTo, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, hc.1⟩
    have hfbit : (m f).testBit (capIndex qPt) = true := by
      have hmemf : f ∈ [0, 1, 3, 4, 8] := hc.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemf
      change m 3 = shiftMask (formMask i3) t3 at hm3_sh
      change m 4 = shiftMask (formMask i4) t4 at hm4_sh
      rcases hmemf with hf | hf | hf | hf | hf
      · rw [hf, hm0_eq]; exact hc.2.1 hf
      · rw [hf, hm1_eq]; exact hc.2.2.1 hf
      · rw [hf, hm3_sh]; exact hc.2.2.2.1 hf
      · rw [hf, hm4_sh]; exact hc.2.2.2.2.1 hf
      · rw [hf, hm8_0, ← hcid_back]; exact hc.2.2.2.2.2 hf
    rw [capCode_bit (sliceAt B (f / 3) (f % 3)) hqMem] at hfbit
    unfold sliceAt at hfbit
    rw [hpEmb] at hfbit
    exact hfbit
  · rw [ite_eq_right hslot] at hb0 hb1
    simp only [beq_self_eq_true, ↓reduceIte] at hb0
    simp only [show (5 == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hb1
    have h0 := congrArg (fun x => x.testBit cid0) hsh.1.1
    rw [Nat.testBit_and, hb0, hb1] at h0
    simp at h0

/-- **UNCONDITIONAL `NoPlane76`:** No midpoint-reducible subset of `C₃ × C₉ × C₉`
with four 9-cap corner fibres has cardinality `≥ 76`. -/
theorem noPlane76_unconditional : NoPlane76 :=
  Blocks.noPlane76_of_six sixCoverage_proved

/-- **UNCONDITIONAL `M((ℤ/9ℤ)³) ≤ 222`:** Every midpoint-reducible subset of `(ℤ/9ℤ)³`
has cardinality at most `222`. -/
theorem c9_cube_shatter_222_unconditional (S : Pt3 → Bool)
    (h : IsMidpointReducible (torus3Space 9) S) :
    count3 9 S ≤ 222 :=
  c9_cube_shatter_222_only76 noPlane76_unconditional S h

/-- **UNCONDITIONAL `v₃ ≤ 74/243 < 25/81`:** Every midpoint-reducible subset of
`(ℤ/(9m)ℤ)³` (`m ≥ 1`) has density at most `74/243`. -/
theorem torus_v3_shatter_74_243_unconditional (m : Nat) (hm : 1 ≤ m)
    (S : Pt3 → Bool) (h : IsMidpointReducible (torus3Space (9 * m)) S) :
    243 * count3 (9 * m) S ≤ 74 * (9 * m) ^ 3 :=
  torus_v3_shatter_74_243_only76 noPlane76_unconditional m hm S h

end TorusReducible.Plane.Closure
