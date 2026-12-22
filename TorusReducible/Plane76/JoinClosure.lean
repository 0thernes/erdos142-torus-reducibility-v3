-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.JoinData
public import TorusReducible.Plane76.SixLines
public import TorusReducible.Plane76.DiagShards.D00
public import TorusReducible.Plane76.DiagShards.D01
public import TorusReducible.Plane76.DiagShards.D02
public import TorusReducible.Plane76.DiagShards.D03
public import TorusReducible.Plane76.DiagShards.D04
public import TorusReducible.Plane76.DiagShards.D05
public import TorusReducible.Plane76.DiagShards.D06
public import TorusReducible.Plane76.DiagShards.D07
public import TorusReducible.Plane76.DiagShards.D08
public import TorusReducible.Plane76.DiagShards.D09
public import TorusReducible.Plane76.DiagShards.D10

@[expose] public section

/-!
Pure-kernel SWAR 64-bit block-broadcast multiplication join and 243-point
bit-sliced `Blocks.board` equivalence closing all 420,138 candidate diagonal
pairs onto the exact 6,732 blocked cross configurations.
-/

namespace TorusReducible.Plane.Closure

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-! ### 1. Orbit, transport, and diagonal shard soundness lemmas -/

private theorem orList_shl_lt {f : Nat → Nat} {pts : List Nat}
    (hf : ∀ p ∈ pts, f p < 27) : orList (fun p => 1 <<< f p) pts < 134217728 := by
  induction pts with
  | nil => unfold orList; decide
  | cons x xs ih =>
    unfold orList
    exact Nat.or_lt_two_pow (n := 27) (one_shl_lt_27 (hf x (List.mem_cons_self ..)))
      (ih (fun y hy => hf y (List.mem_cons_of_mem x hy)))

theorem fastGrpShift_eq {g1 g2 ig1 ig2 su m : Nat} {pts : List Nat}
    (hinv : grpPairInv g1 g2 ig1 ig2 = true) (hsu : su < 27)
    (hpts : ∀ p ∈ pts, p < 27) (hm : orList (fun p => 1 <<< p) pts = m) :
    fastGrpShift ig1 ig2 (negIdx su) pts = grpMask ig1 ig2 (shiftMask m (negIdx su)) := by
  have hrl := fun v hv => Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hinv v (List.mem_range.mpr hv))
  have hinv' : grpPairInv ig1 ig2 g1 g2 = true := by
    unfold grpPairInv at hinv ⊢
    apply List.all_eq_true.mpr; intro v hv
    have h := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hinv v hv)
    exact Bool.and_eq_true _ _ |>.mpr ⟨h.2, h.1⟩
  unfold fastGrpShift
  apply eq_of_bits27 (orList_shl_lt fun _ _ => grpPt_lt _ _ _) (grpMask_lt _ _ _)
  intro u hu
  rw [grpMask_testBit hinv' hu, shiftMask_testBit (grpPt_lt _ _ _), negIdx_negIdx hsu, ← hm]
  cases hb : (orList (fun p => 1 <<< p) pts).testBit (addIdx (grpPt g1 g2 u) su) with
  | true =>
    obtain ⟨p, hpMem, hpBit⟩ := (orList_testBit _ pts _).mp hb
    rw [testBit_one_shl, decide_eq_true_eq] at hpBit
    apply (orList_testBit _ pts u).mpr
    refine ⟨p, hpMem, ?_⟩
    rw [testBit_one_shl, hpBit, addIdx_cancel (grpPt_lt _ _ _) su, beq_iff_eq.mp (hrl u hu).2, decide_eq_true rfl]
  | false =>
    cases h2 : (orList (fun p => 1 <<< grpPt ig1 ig2 (addIdx p (negIdx su))) pts).testBit u with
    | false => rfl
    | true =>
      obtain ⟨p, hpMem, hpBit⟩ := (orList_testBit _ pts u).mp h2
      rw [testBit_one_shl, decide_eq_true_eq] at hpBit
      have hpeq : p = addIdx (grpPt g1 g2 u) su := by
        have h1 := congrArg (grpPt g1 g2) hpBit
        rw [beq_iff_eq.mp (hrl _ (addIdx_lt _ _)).1] at h1
        have h2 := congrArg (fun x => addIdx x su) h1
        rw [addIdx_assoc, addIdx_comm (negIdx su) su, addIdx_neg_self, addIdx_zero_right (hpts p hpMem)] at h2
        exact h2
      have ht : (orList (fun p => 1 <<< p) pts).testBit (addIdx (grpPt g1 g2 u) su) = true :=
        (orList_testBit _ pts _).mpr ⟨p, hpMem, by rw [testBit_one_shl, hpeq, decide_eq_true rfl]⟩
      rw [ht] at hb; cases hb

theorem fastDiagMap_eq {g1 g2 ig1 ig2 negSw d tc c_rep : Nat} {pts : List Nat}
    (hinv : grpPairInv g1 g2 ig1 ig2 = true) (_hns : negSw < 27)
    (hd : d ∈ [1, 3, 4, 5]) (_htc : tc < 27)
    (hpts : ∀ p ∈ pts, p < 27) (hm : orList (fun p => 1 <<< p) pts = c_rep) :
    fastDiagMap g1 g2 negSw d tc pts =
      shiftMask (shiftMask (transMask (shiftMask (grpMask g1 g2 c_rep) negSw) d) 4) tc := by
  have hrl := fun v hv => Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hinv v (List.mem_range.mpr hv))
  unfold fastDiagMap
  apply eq_of_bits27 (orList_shl_lt fun _ _ => addIdx_lt _ _) (shiftMask_lt _ _)
  intro u hu
  rw [shiftMask_testBit hu, shiftMask_testBit (addIdx_lt _ _), transMask_testBit hd (addIdx_lt _ _),
      shiftMask_testBit (transInvPt_lt hd (addIdx_lt _ _)), grpMask_testBit hinv (addIdx_lt _ _), ← hm]
  let finv := grpPt ig1 ig2 (addIdx (transInvPt (addIdx (addIdx u (negIdx tc)) (negIdx 4)) d) (negIdx negSw))
  change (orList (fun p => 1 <<< addIdx (addIdx (transPt (addIdx (grpPt g1 g2 p) negSw) d) 4) tc) pts).testBit u =
    (orList (fun p => 1 <<< p) pts).testBit finv
  have hfg : addIdx (addIdx (transPt (addIdx (grpPt g1 g2 finv) negSw) d) 4) tc = u := by
    dsimp only [finv]
    rw [beq_iff_eq.mp (hrl _ (addIdx_lt _ _)).1, addIdx_assoc _ (negIdx negSw) negSw,
        addIdx_comm (negIdx negSw) negSw, addIdx_neg_self,
        addIdx_zero_right (transInvPt_lt hd (addIdx_lt _ _)),
        transPt_inv hd (addIdx_lt _ _), addIdx_assoc _ (negIdx 4) 4,
        addIdx_comm (negIdx 4) 4, addIdx_neg_self, addIdx_zero_right (addIdx_lt _ _),
        addIdx_assoc _ (negIdx tc) tc, addIdx_comm (negIdx tc) tc, addIdx_neg_self,
        addIdx_zero_right hu]
  have hgf (p : Nat) (hp : p < 27) :
      grpPt ig1 ig2 (addIdx (transInvPt (addIdx (addIdx (addIdx (addIdx (transPt (addIdx (grpPt g1 g2 p) negSw) d) 4) tc) (negIdx tc)) (negIdx 4)) d) (negIdx negSw)) = p := by
    rw [addIdx_cancel (addIdx_lt _ _) tc, addIdx_cancel (transPt_lt hd (addIdx_lt _ _)) 4,
        transInvPt_inv hd (addIdx_lt _ _), addIdx_cancel (grpPt_lt _ _ _) negSw, beq_iff_eq.mp (hrl p hp).2]
  cases hb : (orList (fun p => 1 <<< p) pts).testBit finv with
  | true =>
    obtain ⟨p, hpMem, hpBit⟩ := (orList_testBit _ pts finv).mp hb
    rw [testBit_one_shl, decide_eq_true_eq] at hpBit
    apply (orList_testBit _ pts u).mpr
    refine ⟨p, hpMem, ?_⟩
    rw [testBit_one_shl, hpBit, hfg, decide_eq_true rfl]
  | false =>
    cases h2 : (orList (fun p => 1 <<< addIdx (addIdx (transPt (addIdx (grpPt g1 g2 p) negSw) d) 4) tc) pts).testBit u with
    | false => rfl
    | true =>
      obtain ⟨p, hpMem, hpBit⟩ := (orList_testBit _ pts u).mp h2
      rw [testBit_one_shl, decide_eq_true_eq] at hpBit
      have hpeq : p = finv := by
        have := congrArg (fun x => grpPt ig1 ig2 (addIdx (transInvPt (addIdx (addIdx x (negIdx tc)) (negIdx 4)) d) (negIdx negSw))) hpBit
        rw [hgf p (hpts p hpMem)] at this
        exact this
      have ht : (orList (fun p => 1 <<< p) pts).testBit finv = true :=
        (orList_testBit _ pts finv).mpr ⟨p, hpMem, by rw [testBit_one_shl, hpeq, decide_eq_true rfl]⟩
      rw [ht] at hb; cases hb

theorem formMask_info {i : Nat} (hi : i < 78) :
    formMask i = Join.forms[i]! ∧ canonMask (formMask i) = formMask i ∧
    orList (fun p => 1 <<< p) (formPts i) = formMask i ∧
    (∀ p ∈ formPts i, p < 27) ∧ formMask i < 134217728 ∧ formMask i > 0 := by
  have h := List.all_eq_true.mp formMask_ok i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2.1, h.2.2⟩

theorem transport_info {i : Nat} (hi : i < 78) :
    vertIdx i < 78 ∧ vertT i < 27 ∧ d4Idx i < 78 ∧ d4T i < 27 ∧ d5Idx i < 78 ∧ d5T i < 27 ∧
    shiftMask (transInvMask (formMask i) 3) (vertT i) = formMask (vertIdx i) ∧
    shiftMask (transMask (formMask i) 4) (d4T i) = formMask (d4Idx i) ∧
    shiftMask (transMask (formMask i) 5) (d5T i) = formMask (d5Idx i) := by
  have h := List.all_eq_true.mp transportMaps_ok i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2.1, h.1.1.1.2.2.1, h.1.1.1.2.2.2.1, h.1.1.1.2.2.2.2.1, h.1.1.1.2.2.2.2.2,
    h.1.1.2, h.1.2, h.2⟩

theorem orbit_info {ia ib : Nat} (hia : ia < 78) (hib : ib < 78) :
    orbitR ia ib < 24 ∧ orbitGid ia ib < 432 ∧ orbitSu ia ib < 27 ∧ orbitSv ia ib < 27 ∧
    grpPairInv (orbitG1 ia ib) (orbitG2 ia ib) (orbitIG1 ia ib) (orbitIG2 ia ib) = true ∧
    grpMask (orbitIG1 ia ib) (orbitIG2 ia ib) (shiftMask (formMask ia) (negIdx (orbitSu ia ib))) = repAOf (orbitR ia ib) ∧
    grpMask (orbitIG1 ia ib) (orbitIG2 ia ib) (shiftMask (formMask ib) (negIdx (orbitSv ia ib))) = repBOf (orbitR ia ib) ∧
    ((validMasksOf (orbitR ia ib)).isEmpty = false → Join.horizontal.testBit (78 * ia + ib) = true) ∧
    ((validMasksOf (orbitR (vertIdx ia) (vertIdx ib))).isEmpty = false → Join.vertical.testBit (78 * ia + ib) = true) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp orbitTable_ok ia (List.mem_range.mpr hia)) ib (List.mem_range.mpr hib)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hr, hgid, hsu, hsv⟩, haEq⟩, hbEq⟩, hHor⟩, hVer⟩ := h
  have hinv : grpPairInv (orbitG1 ia ib) (orbitG2 ia ib) (orbitIG1 ia ib) (orbitIG2 ia ib) = true :=
    List.all_eq_true.mp grpTable_ok (orbitGid ia ib) (List.mem_range.mpr hgid)
  have hfa := formMask_info hia
  have hfb := formMask_info hib
  change fastGrpShift (orbitIG1 ia ib) (orbitIG2 ia ib) (negIdx (orbitSu ia ib)) (formPts ia) = repAOf (orbitR ia ib) at haEq
  change fastGrpShift (orbitIG1 ia ib) (orbitIG2 ia ib) (negIdx (orbitSv ia ib)) (formPts ib) = repBOf (orbitR ia ib) at hbEq
  rw [fastGrpShift_eq hinv hsu hfa.2.2.2.1 hfa.2.2.1] at haEq
  rw [fastGrpShift_eq hinv hsv hfb.2.2.2.1 hfb.2.2.1] at hbEq
  refine ⟨hr, hgid, hsu, hsv, hinv, haEq, hbEq, ?_, ?_⟩
  · intro hne; rcases hHor with h1 | h2
    · rw [h1] at hne; cases hne
    · exact h2
  · intro hne; rcases hVer with h1 | h2
    · rw [h1] at hne; cases hne
    · exact h2

theorem orbit_entry_of_peel {ia ib c : Nat} (hia : ia < 78) (hib : ib < 78) (hc : IsCap8Mask c)
    (hfree : ¬ LineCore1 (formMask ia) (formMask ib) c) :
    ∃ c_rep ∈ validMasksOf (orbitR ia ib),
      c = shiftMask (grpMask (orbitG1 ia ib) (orbitG2 ia ib) c_rep) (negIdx (addIdx (orbitSu ia ib) (orbitSv ia ib))) := by
  obtain ⟨hr, _, hsu, hsv, hinv, haEq, hbEq, _, _⟩ := orbit_info hia hib
  have hinv' : grpPairInv (orbitIG1 ia ib) (orbitIG2 ia ib) (orbitG1 ia ib) (orbitG2 ia ib) = true := by
    unfold grpPairInv at hinv ⊢
    apply List.all_eq_true.mpr; intro v hv
    have h := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hinv v hv)
    exact Bool.and_eq_true _ _ |>.mpr ⟨h.2, h.1⟩
  let sw := addIdx (orbitSu ia ib) (orbitSv ia ib)
  let c_rep := grpMask (orbitIG1 ia ib) (orbitIG2 ia ib) (shiftMask c sw)
  have hc_rep8 : IsCap8Mask c_rep := isCap8Mask_grp hinv' (isCap8Mask_shift hc)
  have hfree_rep : ¬ LineCore1 (repAOf (orbitR ia ib)) (repBOf (orbitR ia ib)) c_rep := by
    intro hcore
    have h1 := lineCore1_grp_mp hinv hcore
    rw [← haEq, ← hbEq, grpMask_inv hinv (shiftMask_lt _ _), grpMask_inv hinv (shiftMask_lt _ _),
        grpMask_inv hinv (shiftMask_lt _ _)] at h1
    have hsum : addIdx (addIdx (orbitSu ia ib) (orbitSv ia ib)) (negIdx sw) = 0 := addIdx_neg_self sw
    have h2 := lineCore1_shift_mp hsum h1
    rw [shiftMask_comp, shiftMask_comp, shiftMask_comp,
        addIdx_comm (negIdx (orbitSu ia ib)) (orbitSu ia ib), addIdx_neg_self,
        addIdx_comm (negIdx (orbitSv ia ib)) (orbitSv ia ib), addIdx_neg_self,
        addIdx_neg_self,
        shiftMask_zero (formMask_info hia).2.2.2.2.1,
        shiftMask_zero (formMask_info hib).2.2.2.2.1,
        shiftMask_zero hc.1.1] at h2
    exact hfree h2
  obtain ⟨idx, hidx, hceq⟩ := eight_caps_complete_mask hc_rep8
  rw [hceq] at hfree_rep
  have hmem : c_rep ∈ validMasksOf (orbitR ia ib) := by rw [hceq]; exact orbit_shard_complete hr hidx hfree_rep
  refine ⟨c_rep, hmem, ?_⟩
  dsimp only [c_rep]
  rw [grpMask_inv hinv (shiftMask_lt _ _), shiftMask_comp, addIdx_neg_self, shiftMask_zero hc.1.1]

theorem side_horizontal_of_peel {ia ib c : Nat} (hia : ia < 78) (hib : ib < 78) (hc : IsCap8Mask c)
    (hfree : ¬ LineCore1 (formMask ia) (formMask ib) c) :
    Join.horizontal.testBit (78 * ia + ib) = true := by
  obtain ⟨c_rep, hmem, _⟩ := orbit_entry_of_peel hia hib hc hfree
  have hne : (validMasksOf (orbitR ia ib)).isEmpty = false := by
    cases h : validMasksOf (orbitR ia ib) with
    | nil => rw [h] at hmem; cases hmem
    | cons _ _ => rfl
  exact (orbit_info hia hib).2.2.2.2.2.2.2.1 hne

theorem side_vertical_of_peel {ia ib c : Nat} (hia : ia < 78) (hib : ib < 78) (hc : IsCap8Mask c)
    (hfree : ¬ LineCore1 (transInvMask (formMask ia) 3) (transInvMask (formMask ib) 3) c) :
    Join.vertical.testBit (78 * ia + ib) = true := by
  have ha := transport_info hia
  have hb := transport_info hib
  let t0 := vertT ia; let t1 := vertT ib; let t2 := negIdx (addIdx t0 t1)
  have hc' : IsCap8Mask (shiftMask c t2) := isCap8Mask_shift hc
  have hfree' : ¬ LineCore1 (formMask (vertIdx ia)) (formMask (vertIdx ib)) (shiftMask c t2) := by
    intro hcore
    have hsum : addIdx (addIdx (negIdx t0) (negIdx t1)) (negIdx t2) = 0 := by
      have hnt2 : negIdx t2 = addIdx t0 t1 := negIdx_negIdx (addIdx_lt _ _)
      rw [hnt2, ← negIdx_add, addIdx_comm (negIdx (addIdx t0 t1)) (addIdx t0 t1), addIdx_neg_self]
    have h1 := lineCore1_shift_mp hsum hcore
    rw [← ha.2.2.2.2.2.2.1, ← hb.2.2.2.2.2.2.1, shiftMask_comp, shiftMask_comp, shiftMask_comp,
        addIdx_neg_self, addIdx_neg_self, addIdx_neg_self,
        shiftMask_zero (transInvMask_lt (by decide)),
        shiftMask_zero (transInvMask_lt (by decide)),
        shiftMask_zero hc.1.1] at h1
    exact hfree h1
  obtain ⟨c_rep, hmem, _⟩ := orbit_entry_of_peel ha.1 hb.1 hc' hfree'
  have hne : (validMasksOf (orbitR (vertIdx ia) (vertIdx ib))).isEmpty = false := by
    cases h : validMasksOf (orbitR (vertIdx ia) (vertIdx ib)) with
    | nil => rw [h] at hmem; cases hmem
    | cons _ _ => rfl
  exact (orbit_info hia hib).2.2.2.2.2.2.2.2 hne

/-! ### 2. Unified diagonal shard dispatch (`D00..D10`) -/

private theorem zip_mem_exists {α β : Type} {xs : List α} {ys : List β} {x : α}
    (hlen : xs.length = ys.length) (hx : x ∈ xs) : ∃ y, (x, y) ∈ List.zip xs ys := by
  induction xs generalizing ys with
  | nil => cases hx
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact ⟨b, List.mem_cons_self ..⟩
      · obtain ⟨y, hy⟩ := ih (by simpa using hlen) hrest
        exact ⟨y, List.mem_cons_of_mem (a, b) hy⟩

private theorem mem_range'_of_bounds {lo len x : Nat} (h1 : lo ≤ x) (h2 : x < lo + len) :
    x ∈ List.range' lo len := by
  induction len generalizing lo with
  | zero => omega
  | succ k ih =>
    simp only [List.range', List.mem_cons]
    by_cases he : x = lo
    · exact Or.inl he
    · exact Or.inr (ih (by omega) (by omega))

theorem diag_entry_certified {ia ib d c_rep : Nat} (hia : ia < 78) (hib : ib < 78)
    (hd : d = 4 ∨ d = 5) (hmem : c_rep ∈ validMasksOf (orbitR ia ib)) :
    ∃ pts pk, (∀ p ∈ pts, p < 27) ∧ orList (fun p => 1 <<< p) pts = c_rep ∧
      checkDiagEntry ia ib d pts pk = true := by
  have hr : orbitR ia ib < 24 := (orbit_info hia hib).1
  have hvp := List.all_eq_true.mp validPtsOf_ok (orbitR ia ib) (List.mem_range.mpr hr)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hvp
  have hne : (validMasksOf (orbitR ia ib)).isEmpty = false := by
    cases h : validMasksOf (orbitR ia ib) with
    | nil => rw [h] at hmem; cases hmem
    | cons _ _ => rfl
  -- Extract `pts ∈ validPtsOf (orbitR ia ib)` matching `c_rep`
  have hex_pts : ∃ pts ∈ validPtsOf (orbitR ia ib),
      orList (fun p => 1 <<< p) pts = c_rep ∧ ∀ p ∈ pts, p < 27 := by
    have aux : ∀ {ps : List (List Nat)} {ms : List Nat},
        ps.length = ms.length →
        (∀ p ∈ List.zip ps ms, orList (fun q => 1 <<< q) p.1 = p.2 ∧ ∀ q ∈ p.1, q < 27) →
        c_rep ∈ ms → ∃ pts ∈ ps, orList (fun q => 1 <<< q) pts = c_rep ∧ ∀ q ∈ pts, q < 27 := by
      intro ps ms hl hall hm
      induction ps generalizing ms with
      | nil => cases ms with | nil => cases hm | cons _ _ => simp at hl
      | cons p ps ih =>
        cases ms with
        | nil => simp at hl
        | cons m ms =>
          have hhd := hall (p, m) (List.mem_cons_self ..)
          rcases List.mem_cons.mp hm with rfl | hrest
          · exact ⟨p, List.mem_cons_self .., hhd.1, hhd.2⟩
          · obtain ⟨pts, h1, h2, h3⟩ := ih (by simpa using hl) (fun q hq => hall q (List.mem_cons_of_mem _ hq)) hrest
            exact ⟨pts, List.mem_cons_of_mem _ h1, h2, h3⟩
    exact aux hvp.1 (fun x hx => hvp.2 x hx) hmem
  obtain ⟨pts, hptsMem, hptsEq, hptsLt⟩ := hex_pts
  -- Dispatch to the matching shard `DiagShard0..10`!
  have hpair : ∃ hints, checkDiagPair ia ib d hints = true := by
    have extract {lo len : Nat} (h1 : lo ≤ ia) (h2 : ia < lo + len)
        (hintFn : Nat → Nat → Nat)
        (hok : (List.range' lo len).all (fun a => (List.range 78).all fun b =>
          if (validMasksOf (orbitR a b)).isEmpty then true
          else checkDiagPair a b d ((List.range (validPtsOf (orbitR a b)).length).map
            fun i => ((hintFn a b) >>> (24 * i)) &&& 16777215)) = true) :
        ∃ hints, checkDiagPair ia ib d hints = true := by
      have ha := List.all_eq_true.mp hok ia (mem_range'_of_bounds h1 h2)
      have hb := List.all_eq_true.mp ha ib (List.mem_range.mpr hib)
      rw [hne] at hb
      exact ⟨_, hb⟩
    rcases hd with rfl | rfl
    · by_cases c0 : ia < 14
      · exact extract (by omega) c0 DiagShard0.hint0 DiagShard0.ok0
      · by_cases c1 : ia < 28
        · exact extract (by omega) c1 DiagShard1.hint0 DiagShard1.ok0
        · by_cases c2 : ia < 42
          · exact extract (by omega) c2 DiagShard2.hint0 DiagShard2.ok0
          · by_cases c3 : ia < 56
            · exact extract (by omega) c3 DiagShard3.hint0 DiagShard3.ok0
            · by_cases c4 : ia < 70
              · exact extract (by omega) c4 DiagShard4.hint0 DiagShard4.ok0
              · by_cases c5 : ia < 73
                · exact extract (by omega) c5 DiagShard5.hint0 DiagShard5.ok0
                · by_cases c6 : ia < 74
                  · exact extract (by omega) c6 DiagShard6.hint0 DiagShard6.ok0
                  · by_cases c7 : ia < 75
                    · exact extract (by omega) c7 DiagShard7.hint0 DiagShard7.ok0
                    · by_cases c8 : ia < 76
                      · exact extract (by omega) c8 DiagShard8.hint0 DiagShard8.ok0
                      · by_cases c9 : ia < 77
                        · exact extract (by omega) c9 DiagShard9.hint0 DiagShard9.ok0
                        · exact extract (by omega) (by omega) DiagShard10.hint0 DiagShard10.ok0
    · by_cases c0 : ia < 14
      · exact extract (by omega) c0 DiagShard0.hint1 DiagShard0.ok1
      · by_cases c1 : ia < 28
        · exact extract (by omega) c1 DiagShard1.hint1 DiagShard1.ok1
        · by_cases c2 : ia < 42
          · exact extract (by omega) c2 DiagShard2.hint1 DiagShard2.ok1
          · by_cases c3 : ia < 56
            · exact extract (by omega) c3 DiagShard3.hint1 DiagShard3.ok1
            · by_cases c4 : ia < 70
              · exact extract (by omega) c4 DiagShard4.hint1 DiagShard4.ok1
              · by_cases c5 : ia < 73
                · exact extract (by omega) c5 DiagShard5.hint1 DiagShard5.ok1
                · by_cases c6 : ia < 74
                  · exact extract (by omega) c6 DiagShard6.hint1 DiagShard6.ok1
                  · by_cases c7 : ia < 75
                    · exact extract (by omega) c7 DiagShard7.hint1 DiagShard7.ok1
                    · by_cases c8 : ia < 76
                      · exact extract (by omega) c8 DiagShard8.hint1 DiagShard8.ok1
                      · by_cases c9 : ia < 77
                        · exact extract (by omega) c9 DiagShard9.hint1 DiagShard9.ok1
                        · exact extract (by omega) (by omega) DiagShard10.hint1 DiagShard10.ok1
  obtain ⟨hints, hdp⟩ := hpair
  unfold checkDiagPair at hdp
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hdp
  obtain ⟨pk, hzip⟩ := zip_mem_exists hdp.1 hptsMem
  exact ⟨pts, pk, hptsLt, hptsEq, hdp.2 (pts, pk) hzip⟩

/-! ### 3. SWAR 64-bit block-broadcast multiplication & bit-plane soundness -/

def all105 : Nat := (1 <<< 105408) - 1
def all6732 : Nat := (1 <<< 6732) - 1

def bcast64 (X r : Nat) : Nat :=
  ((X >>> r) &&& maskLSB64) * 0xffffffffffffffff

def maskPlane (allM : Nat) (P : Nat → Nat) (nBits val : Nat) : Nat :=
  (List.range nBits).foldl (fun acc b => acc &&& (if val.testBit b then P b else allM ^^^ P b)) allM

def zipOr (xs ys : List Nat) (f : Nat → Nat → Nat) : Nat :=
  match xs, ys with
  | x :: xs', y :: ys' => f x y ||| zipOr xs' ys' f
  | _, _ => 0

def m0_i0 (i : Nat) : Nat := valid0Mask &&& maskPlane all105 b0I0Plane 7 i
def m0_i4 (i : Nat) : Nat := valid0Mask &&& maskPlane all105 b0I4Plane 7 i
def m1_i1 (i : Nat) : Nat := valid1Mask &&& maskPlane all105 b1I1Plane 7 i
def m1_i3 (i : Nat) : Nat := valid1Mask &&& maskPlane all105 b1I3Plane 7 i

def expectedSurv (r : Nat) : Nat :=
  orList (fun col => 1 <<< (64 * colS col + colQ col)) (colsAtR r)

def checkSwarAll : Bool :=
  let m0_0 := (List.range 78).map m0_i0
  let m0_4 := (List.range 78).map m0_i4
  let m1_1 := (List.range 78).map m1_i1
  let m1_3 := (List.range 78).map m1_i3
  let side0 := (List.range 78).map fun i0 =>
    let h01 := zipOr (List.range 78) m1_1 (fun i1 m => if Join.horizontal.testBit (78 * i0 + i1) then m else 0)
    let v03 := zipOr (List.range 78) m1_3 (fun i3 m => if Join.vertical.testBit (78 * i0 + i3) then m else 0)
    h01 &&& v03
  let side4 := (List.range 78).map fun i4 =>
    let h34 := zipOr (List.range 78) m1_3 (fun i3 m => if Join.horizontal.testBit (78 * i3 + i4) then m else 0)
    let v14 := zipOr (List.range 78) m1_1 (fun i1 m => if Join.vertical.testBit (78 * i1 + i4) then m else 0)
    h34 &&& v14
  (List.range 64).all fun r =>
    let c0 := zipOr m0_0 side0 (fun m s => bcast64 m r &&& s)
    let c4 := zipOr m0_4 side4 (fun m s => bcast64 m r &&& s)
    (c0 &&& c4) == expectedSurv r

def checkColsMeta : Bool :=
  ((List.range 64).all fun r => (colsAtR r).all fun col => decide (col < 6732) && (colR col == r)) &&
  ((List.range 6732).all fun col =>
    let s := colS col; let r := colR col; let q := colQ col
    let p0 := 64 * s + r; let p1 := 64 * s + q
    decide (s < 1647 ∧ r < 64 ∧ q < 64) &&
    (readPlane7 colI0Plane col == readPlane7 b0I0Plane p0) &&
    (readPlane7 colI4Plane col == readPlane7 b0I4Plane p0) &&
    (readPlane5 colT4Plane col == readPlane5 b0T4Plane p0) &&
    (readPlane7 colI1Plane col == readPlane7 b1I1Plane p1) &&
    (readPlane7 colI3Plane col == readPlane7 b1I3Plane p1) &&
    (readPlane5 colT3Plane col == readPlane5 b1T3Plane p1))

def checkBoardMatch : Bool :=
  let ci0 := (List.range 78).map (maskPlane all6732 colI0Plane 7)
  let ci1 := (List.range 78).map (maskPlane all6732 colI1Plane 7)
  let ci3 := (List.range 78).map (maskPlane all6732 colI3Plane 7)
  let ct3 := (List.range 27).map (maskPlane all6732 colT3Plane 5)
  let ci4 := (List.range 78).map (maskPlane all6732 colI4Plane 7)
  let ct4 := (List.range 27).map (maskPlane all6732 colT4Plane 5)
  let cs := (List.range 1647).map (fun s => orList (fun col => 1 <<< col) (colsOfS s))
  let nonCrossOK := [2, 5, 6, 7].all fun f =>
    (List.range 27).all fun p => Blocks.board (Blocks.idx (embed (f / 3) (f % 3) (FormBridge.pt p))) == 0
  let f0OK := (List.range 27).all fun p =>
    Blocks.board (Blocks.idx (embed 0 0 (FormBridge.pt p))) ==
      zipOr (List.range 78) ci0 (fun i m => if (formMask i).testBit p then m else 0)
  let f1OK := (List.range 27).all fun p =>
    Blocks.board (Blocks.idx (embed 0 1 (FormBridge.pt p))) ==
      zipOr (List.range 78) ci1 (fun i m => if (formMask i).testBit p then m else 0)
  let f3OK := (List.range 27).all fun p =>
    Blocks.board (Blocks.idx (embed 1 0 (FormBridge.pt p))) ==
      zipOr (List.range 27) ct3 (fun t mt => mt &&&
        zipOr (List.range 78) ci3 (fun i mi => if (formMask i).testBit (addIdx p (negIdx t)) then mi else 0))
  let f4OK := (List.range 27).all fun p =>
    Blocks.board (Blocks.idx (embed 1 1 (FormBridge.pt p))) ==
      zipOr (List.range 27) ct4 (fun t mt => mt &&&
        zipOr (List.range 78) ci4 (fun i mi => if (formMask i).testBit (addIdx p (negIdx t)) then mi else 0))
  let f8OK := (List.range 27).all fun p =>
    Blocks.board (Blocks.idx (embed 2 2 (FormBridge.pt p))) ==
      zipOr (List.range 1647) cs (fun s ms => if (canon8Col p).testBit (sharedCid s) then ms else 0)
  nonCrossOK && f0OK && f1OK && f3OK && f4OK && f8OK

theorem maskLSB64_eq : maskLSB64 = orList (fun s => 1 <<< (64 * s)) (List.range 1647) := by decide +kernel
theorem swarAll_ok : checkSwarAll = true := by decide +kernel
theorem colsMeta_ok : checkColsMeta = true := by decide +kernel
theorem boardMatch_ok : checkBoardMatch = true := by decide +kernel

/-! ### 4. Proof of `bcast64_testBit`, `maskPlane_testBit`, `zipOr_testBit`, and `swar_to_board` -/

private theorem testBit_one_shl_sub_one_aux (n i : Nat) :
    ((1 <<< n) - 1).testBit i = decide (i < n) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

private theorem maskLSB64_testBit (k : Nat) :
    maskLSB64.testBit k = true ↔ ∃ s < 1647, 64 * s = k := by
  rw [maskLSB64_eq]
  constructor
  · intro h
    obtain ⟨s, hs, hsb⟩ := (orList_testBit _ (List.range 1647) k).mp h
    rw [testBit_one_shl, decide_eq_true_eq] at hsb
    exact ⟨s, List.mem_range.mp hs, hsb⟩
  · rintro ⟨s, hs, rfl⟩
    exact (orList_testBit _ (List.range 1647) (64 * s)).mpr
      ⟨s, List.mem_range.mpr hs, by rw [testBit_one_shl, decide_eq_true rfl]⟩

private theorem div_mod_64_le_one {A : Nat} (hsparse : ∀ k, A.testBit k = true → k % 64 = 0) (s : Nat) :
    (A / 2 ^ (64 * s)) % 2 ^ 64 = if A.testBit (64 * s) then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases hj : j < 64
  · rw [decide_eq_true hj, Bool.true_and, Nat.testBit_div_two_pow]
    cases j with
    | zero =>
      rw [Nat.zero_add]
      cases h : A.testBit (64 * s) <;> simp
    | succ j' =>
      have hne : (64 * s + (j' + 1)) % 64 ≠ 0 := by omega
      have hf : A.testBit (64 * s + (j' + 1)) = false := by
        cases h : A.testBit (64 * s + (j' + 1)) with
        | false => rfl
        | true => exact False.elim (hne (hsparse _ h))
      rw [Nat.add_comm (j' + 1) (64 * s), hf]
      cases A.testBit (64 * s) <;> simp [Nat.testBit_succ]
  · rw [decide_eq_false hj, Bool.false_and]
    cases A.testBit (64 * s) with
    | false => simp
    | true =>
      have : j ≠ 0 := by omega
      cases j with
      | zero => exact False.elim (this rfl)
      | succ j' => simp [Nat.testBit_succ]

private theorem block64_bound {A : Nat} (hsparse : ∀ k, A.testBit k = true → k % 64 = 0) :
    ∀ s, (A % 2 ^ (64 * s)) * (2 ^ 64 - 1) < 2 ^ (64 * s) := by
  intro s
  induction s with
  | zero => simp [Nat.mod_one]
  | succ s ih =>
    have hpow : 2 ^ (64 * (s + 1)) = 2 ^ (64 * s) * 2 ^ 64 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    have hmod : A % (2 ^ (64 * s) * 2 ^ 64) = A % 2 ^ (64 * s) + 2 ^ (64 * s) * ((A / 2 ^ (64 * s)) % 2 ^ 64) := by
      have h1 := Nat.div_add_mod A (2 ^ (64 * s))
      have h2 := Nat.div_add_mod A (2 ^ (64 * s) * 2 ^ 64)
      have hd : A / (2 ^ (64 * s) * 2 ^ 64) = (A / 2 ^ (64 * s)) / 2 ^ 64 := Nat.div_div_eq_div_mul _ _ _ |>.symm
      rw [hd] at h2
      have h3 : 2 ^ (64 * s) * 2 ^ 64 * (A / 2 ^ (64 * s) / 2 ^ 64) +
          (A % 2 ^ (64 * s) + 2 ^ (64 * s) * (A / 2 ^ (64 * s) % 2 ^ 64)) = A := by
        calc 2 ^ (64 * s) * 2 ^ 64 * (A / 2 ^ (64 * s) / 2 ^ 64) +
              (A % 2 ^ (64 * s) + 2 ^ (64 * s) * (A / 2 ^ (64 * s) % 2 ^ 64))
            = 2 ^ (64 * s) * (2 ^ 64 * (A / 2 ^ (64 * s) / 2 ^ 64) + (A / 2 ^ (64 * s) % 2 ^ 64)) + A % 2 ^ (64 * s) := by
              rw [Nat.mul_add, Nat.mul_assoc]; omega
          _ = 2 ^ (64 * s) * (A / 2 ^ (64 * s)) + A % 2 ^ (64 * s) := by rw [Nat.div_add_mod]
          _ = A := h1
      omega
    rw [hpow, hmod, Nat.add_mul]
    have hbit := div_mod_64_le_one hsparse s
    have hble : (A / 2 ^ (64 * s)) % 2 ^ 64 ≤ 1 := by rw [hbit]; split <;> omega
    have hmul : 2 ^ (64 * s) * ((A / 2 ^ (64 * s)) % 2 ^ 64) * (2 ^ 64 - 1) ≤ 2 ^ (64 * s) * (2 ^ 64 - 1) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_right (2 ^ 64 - 1) hble; simpa using this)
    have hsum : 2 ^ (64 * s) + 2 ^ (64 * s) * (2 ^ 64 - 1) = 2 ^ (64 * s) * 2 ^ 64 := by
      have h64 : 2 ^ 64 = 1 + (2 ^ 64 - 1) := by omega
      conv => rhs; rw [h64, Nat.mul_add, Nat.mul_one]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le ih hmul) (Nat.le_of_eq hsum)

theorem bcast64_testBit (X : Nat) {s r q : Nat} (hs : s < 1647) (hq : q < 64) :
    (bcast64 X r).testBit (64 * s + q) = X.testBit (64 * s + r) := by
  unfold bcast64
  let A := (X >>> r) &&& maskLSB64
  have hsparse : ∀ k, A.testBit k = true → k % 64 = 0 := by
    intro k hk
    rw [Nat.testBit_and, Bool.and_eq_true] at hk
    obtain ⟨t, _, ht⟩ := (maskLSB64_testBit k).mp hk.2
    omega
  have hval : (0xffffffffffffffff : Nat) = 2 ^ 64 - 1 := rfl
  rw [hval]
  have hA : A = A % 2 ^ (64 * s) + 2 ^ (64 * s) * ((A / 2 ^ (64 * s)) % 2 ^ 64) +
      2 ^ (64 * s) * (2 ^ 64 * (A / 2 ^ (64 * s) / 2 ^ 64)) := by
    have h1 := Nat.div_add_mod A (2 ^ (64 * s))
    have h2 := Nat.div_add_mod (A / 2 ^ (64 * s)) (2 ^ 64)
    have h3 : 2 ^ (64 * s) * (A / 2 ^ (64 * s)) =
        2 ^ (64 * s) * (2 ^ 64 * (A / 2 ^ (64 * s) / 2 ^ 64)) + 2 ^ (64 * s) * ((A / 2 ^ (64 * s)) % 2 ^ 64) := by
      rw [← Nat.mul_add, h2]
    omega
  let lo := (A % 2 ^ (64 * s)) * (2 ^ 64 - 1)
  let b := (A / 2 ^ (64 * s)) % 2 ^ 64
  let hi := (A / 2 ^ (64 * s) / 2 ^ 64) * (2 ^ 64 - 1)
  have hprod : A * (2 ^ 64 - 1) = lo + 2 ^ (64 * s) * (b * (2 ^ 64 - 1) + 2 ^ 64 * hi) := by
    conv => lhs; rw [hA]
    dsimp only [lo, b, hi]
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
    omega
  have hlo : lo < 2 ^ (64 * s) := block64_bound hsparse s
  have hdiv : (A * (2 ^ 64 - 1)) / 2 ^ (64 * s) = b * (2 ^ 64 - 1) + 2 ^ 64 * hi := by
    rw [hprod, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo, Nat.zero_add]
  have htb : (A * (2 ^ 64 - 1)).testBit (64 * s + q) = ((A * (2 ^ 64 - 1)) / 2 ^ (64 * s)).testBit q := by
    rw [Nat.add_comm, ← Nat.testBit_div_two_pow]
  rw [htb, hdiv]
  have hmod : (b * (2 ^ 64 - 1) + 2 ^ 64 * hi) % 2 ^ 64 = b * (2 ^ 64 - 1) := by
    rw [Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    have hb : b = if A.testBit (64 * s) then 1 else 0 := div_mod_64_le_one hsparse s
    rw [hb]; split <;> decide
  have htb2 : (b * (2 ^ 64 - 1) + 2 ^ 64 * hi).testBit q = ((b * (2 ^ 64 - 1) + 2 ^ 64 * hi) % 2 ^ 64).testBit q := by
    rw [Nat.testBit_mod_two_pow, decide_eq_true hq, Bool.true_and]
  rw [htb2, hmod]
  have hb : b = if A.testBit (64 * s) then 1 else 0 := div_mod_64_le_one hsparse s
  rw [hb]
  have hAbit : A.testBit (64 * s) = X.testBit (64 * s + r) := by
    dsimp only [A]
    rw [Nat.testBit_and, Nat.testBit_shiftRight, (maskLSB64_testBit (64 * s)).mpr ⟨s, hs, rfl⟩,
        Bool.and_true, Nat.add_comm]
  rw [hAbit]
  cases X.testBit (64 * s + r) with
  | false => simp
  | true => simp only [↓reduceIte, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hq]

private theorem zipOr_testBit_iff {α : Type} (xs : List α) (f g : α → Nat) (h : Nat → Nat → Nat) (k : Nat) :
    (zipOr (xs.map f) (xs.map g) h).testBit k = true ↔ ∃ x ∈ xs, (h (f x) (g x)).testBit k = true := by
  induction xs with
  | nil => simp [zipOr]
  | cons a as ih =>
    simp only [List.map_cons, zipOr, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h1 | ⟨x, hx, h2⟩)
      · exact ⟨a, Or.inl rfl, h1⟩
      · exact ⟨x, Or.inr hx, h2⟩
    · rintro ⟨x, rfl | hx, h2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨x, hx, h2⟩

private theorem maskPlane_foldl_testBit (allM : Nat) (P : Nat → Nat) (val pos : Nat)
    (hpos : allM.testBit pos = true) :
    ∀ (bs : List Nat) (acc : Nat), ((bs.foldl (fun a b => a &&& (if val.testBit b then P b else allM ^^^ P b)) acc).testBit pos = true) ↔
      (acc.testBit pos = true ∧ ∀ b ∈ bs, (P b).testBit pos = val.testBit b) := by
  intro bs
  induction bs with
  | nil => intro acc; simp
  | cons b0 bs ih =>
    intro acc
    simp only [List.foldl_cons, ih, Nat.testBit_and, Bool.and_eq_true, List.mem_cons]
    constructor
    · rintro ⟨⟨ha, hb0⟩, hrest⟩
      refine ⟨ha, fun b hb => ?_⟩
      rcases hb with rfl | hmem
      · cases hv : val.testBit b with
        | true => simp only [hv, ↓reduceIte] at hb0; exact hb0
        | false =>
          simp only [hv, Bool.false_eq_true, ↓reduceIte, Nat.testBit_xor, hpos] at hb0
          cases hp : (P b).testBit pos with
          | false => rfl
          | true => rw [hp] at hb0; cases hb0
      · exact hrest b hmem
    · rintro ⟨ha, hall⟩
      refine ⟨⟨ha, ?_⟩, fun b hb => hall b (Or.inr hb)⟩
      have hb0 := hall b0 (Or.inl rfl)
      cases hv : val.testBit b0 with
      | true => simp only [↓reduceIte]; exact hb0.trans hv
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_xor, hpos, hb0, hv]; rfl

private theorem readPlane7_testBit (P : Nat → Nat) (pos : Nat) :
    readPlane7 P pos < 128 ∧ ∀ b < 7, (readPlane7 P pos).testBit b = (P b).testBit pos := by
  unfold readPlane7
  constructor
  · split <;> split <;> split <;> split <;> split <;> split <;> split <;> omega
  · intro b hb
    have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases (P 0).testBit pos <;> cases (P 1).testBit pos <;> cases (P 2).testBit pos <;>
      cases (P 3).testBit pos <;> cases (P 4).testBit pos <;> cases (P 5).testBit pos <;>
      cases (P 6).testBit pos <;> rfl

private theorem readPlane5_testBit (P : Nat → Nat) (pos : Nat) :
    readPlane5 P pos < 32 ∧ ∀ b < 5, (readPlane5 P pos).testBit b = (P b).testBit pos := by
  unfold readPlane5
  constructor
  · split <;> split <;> split <;> split <;> split <;> omega
  · intro b hb
    have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
      cases (P 0).testBit pos <;> cases (P 1).testBit pos <;> cases (P 2).testBit pos <;>
      cases (P 3).testBit pos <;> cases (P 4).testBit pos <;> rfl

theorem maskPlane7_testBit {totalBits pos val : Nat} {P : Nat → Nat}
    (hpos : pos < totalBits) (hval : val < 128) :
    (maskPlane ((1 <<< totalBits) - 1) P 7 val).testBit pos = true ↔ readPlane7 P pos = val := by
  have hall : ((1 <<< totalBits) - 1).testBit pos = true := by
    rw [testBit_one_shl_sub_one_aux, decide_eq_true hpos]
  unfold maskPlane
  rw [maskPlane_foldl_testBit _ P val pos hall]
  constructor
  · rintro ⟨_, hbits⟩
    apply Nat.eq_of_testBit_eq; intro b
    by_cases hb : b < 7
    · rw [(readPlane7_testBit P pos).2 b hb]; exact hbits b (List.mem_range.mpr hb)
    · have hpow : 2 ^ 7 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (readPlane7_testBit P pos).1 hpow),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hval hpow)]
  · intro heq
    refine ⟨hall, fun b hb => ?_⟩
    rw [← heq, (readPlane7_testBit P pos).2 b (List.mem_range.mp hb)]

theorem maskPlane5_testBit {totalBits pos val : Nat} {P : Nat → Nat}
    (hpos : pos < totalBits) (hval : val < 32) :
    (maskPlane ((1 <<< totalBits) - 1) P 5 val).testBit pos = true ↔ readPlane5 P pos = val := by
  have hall : ((1 <<< totalBits) - 1).testBit pos = true := by
    rw [testBit_one_shl_sub_one_aux, decide_eq_true hpos]
  unfold maskPlane
  rw [maskPlane_foldl_testBit _ P val pos hall]
  constructor
  · rintro ⟨_, hbits⟩
    apply Nat.eq_of_testBit_eq; intro b
    by_cases hb : b < 5
    · rw [(readPlane5_testBit P pos).2 b hb]; exact hbits b (List.mem_range.mpr hb)
    · have hpow : 2 ^ 5 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (readPlane5_testBit P pos).1 hpow),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hval hpow)]
  · intro heq
    refine ⟨hall, fun b hb => ?_⟩
    rw [← heq, (readPlane5_testBit P pos).2 b (List.mem_range.mp hb)]

private theorem canon8Col_testBit_eq {c p : Nat} (hc : c < 2340) (hp : p < 27) :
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

private theorem lt_of_msb_diff {A B k : Nat}
    (hAgree : ∀ p, k < p → A.testBit p = B.testBit p)
    (hA : A.testBit k = false) (hB : B.testBit k = true) : A < B := by
  have hdiv : A / 2 ^ (k + 1) = B / 2 ^ (k + 1) := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    exact hAgree (j + (k + 1)) (by omega)
  have h1 := Nat.div_add_mod A (2 ^ (k + 1))
  have h2 := Nat.div_add_mod B (2 ^ (k + 1))
  have hA_lt : A % 2 ^ (k + 1) < 2 ^ k := by
    have hq : (A % 2 ^ (k + 1)) / 2 ^ k = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases hj : j = 0
      · subst hj; rw [Nat.zero_add, decide_eq_true (by omega : k < k + 1), Bool.true_and, hA]
      · rw [decide_eq_false (by omega : ¬ j + k < k + 1), Bool.false_and]
    have hlt := Nat.mod_lt (A % 2 ^ (k + 1)) (Nat.two_pow_pos k)
    have hd := Nat.div_add_mod (A % 2 ^ (k + 1)) (2 ^ k)
    rw [hq, Nat.mul_zero, Nat.zero_add] at hd
    omega
  have hB_ge : 2 ^ k ≤ B % 2 ^ (k + 1) := by
    have htb : (B % 2 ^ (k + 1)).testBit k = true := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega : k < k + 1), Bool.true_and, hB]
    by_cases hlt : B % 2 ^ (k + 1) < 2 ^ k
    · rw [Nat.testBit_lt_two_pow hlt] at htb; cases htb
    · omega
  rw [hdiv] at h1
  omega

private theorem canon8Mask_lt_27 (c : Nat) : canon8Mask c < 134217728 := by
  unfold canon8Mask
  have : (134217727 : Nat) = 2 ^ 27 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

theorem canon8_is_canon_of_simd {c : Nat} (hc : c < 2340) : canonMask (canon8Mask c) = canon8Mask c := by
  have hall2340 : all2340.testBit c = true := by
    unfold all2340; rw [testBit_one_shl_sub_one_aux, decide_eq_true hc]
  have hle_shift (t : Nat) (ht : t < 27) : canon8Mask c ≤ shiftMask (canon8Mask c) t := by
    have hsimd := List.all_eq_true.mp canon8_simd_le t (List.mem_range.mpr ht)
    have hltA : canon8Mask c < 134217728 := canon8Mask_lt_27 c
    have hltB : shiftMask (canon8Mask c) t < 134217728 := shiftMask_lt _ _
    have aux : ∀ k decided, k < 27 → simdLeShiftLoop t k decided = true →
        (decided.testBit c = false → ∀ p, k < p →
          (canon8Mask c).testBit p = (shiftMask (canon8Mask c) t).testBit p) →
        decided.testBit c = true ∨ canon8Mask c ≤ shiftMask (canon8Mask c) t := by
      intro k
      induction k with
      | zero =>
        intro decided _ hloop hAg
        cases hd : decided.testBit c with
        | true => exact Or.inl rfl
        | false =>
          right
          unfold simdLeShiftLoop at hloop
          have h0 := beq_iff_eq.mp hloop
          have hbit0 := congrArg (fun x => x.testBit c) h0
          rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
              hall2340, hd, canon8Col_testBit_eq hc (by decide), canon8Col_testBit_eq hc (addIdx_lt _ _),
              ← shiftMask_testBit (by decide : 0 < 27)] at hbit0
          cases ha : (canon8Mask c).testBit 0 with
          | false =>
            cases hb : (shiftMask (canon8Mask c) t).testBit 0 with
            | false =>
              have heq : canon8Mask c = shiftMask (canon8Mask c) t := by
                apply Nat.eq_of_testBit_eq; intro p
                cases p with
                | zero => rw [ha, hb]
                | succ p' => exact hAg hd (p' + 1) (by omega)
              exact Nat.le_of_eq heq
            | true => exact Nat.le_of_lt (lt_of_msb_diff (hAg hd) ha hb)
          | true =>
            cases hb : (shiftMask (canon8Mask c) t).testBit 0 with
            | false => rw [ha, hb] at hbit0; simp at hbit0
            | true =>
              have heq : canon8Mask c = shiftMask (canon8Mask c) t := by
                apply Nat.eq_of_testBit_eq; intro p
                cases p with
                | zero => rw [ha, hb]
                | succ p' => exact hAg hd (p' + 1) (by omega)
              exact Nat.le_of_eq heq
      | succ k ih =>
        intro decided hk hloop hAg
        cases hd : decided.testBit c with
        | true => exact Or.inl rfl
        | false =>
          unfold simdLeShiftLoop at hloop
          dsimp only at hloop
          let a := canon8Col (k + 1)
          let b := canon8Col (addIdx (k + 1) (negIdx t))
          let diff := (a ^^^ b) &&& (all2340 ^^^ decided)
          by_cases hgt : (diff &&& a) != 0
          · rw [ite_eq_left hgt] at hloop; cases hloop
          · rw [ite_eq_right hgt] at hloop
            have h0 : diff &&& a = 0 := by
              cases h : (diff &&& a == 0) with
              | true => exact beq_iff_eq.mp h
              | false =>
                have : ((diff &&& a) != 0) = true := by unfold bne; rw [h]; rfl
                exact False.elim (hgt this)
            have hbit := congrArg (fun x => x.testBit c) h0
            dsimp only [diff, a, b] at hbit
            rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
                hall2340, hd, canon8Col_testBit_eq hc hk, canon8Col_testBit_eq hc (addIdx_lt _ _),
                ← shiftMask_testBit hk] at hbit
            cases ha : (canon8Mask c).testBit (k + 1) with
            | false =>
              cases hb : (shiftMask (canon8Mask c) t).testBit (k + 1) with
              | false =>
                have hdec : (decided ||| diff).testBit c = false := by
                  dsimp only [diff, a, b]
                  rw [Nat.testBit_or, hd, Nat.testBit_and, Nat.testBit_xor,
                      canon8Col_testBit_eq hc hk, canon8Col_testBit_eq hc (addIdx_lt _ _),
                      ← shiftMask_testBit hk, ha, hb]; rfl
                have hrec := ih (decided ||| diff) (by omega) hloop fun _ p hp => by
                  by_cases hpk : p = k + 1
                  · rw [hpk, ha, hb]
                  · exact hAg hd p (by omega)
                rcases hrec with h1 | h2
                · rw [hdec] at h1; cases h1
                · exact Or.inr h2
              | true => exact Or.inr (Nat.le_of_lt (lt_of_msb_diff (hAg hd) ha hb))
            | true =>
              cases hb : (shiftMask (canon8Mask c) t).testBit (k + 1) with
              | false => rw [ha, hb] at hbit; simp at hbit
              | true =>
                have hdec : (decided ||| diff).testBit c = false := by
                  dsimp only [diff, a, b]
                  rw [Nat.testBit_or, hd, Nat.testBit_and, Nat.testBit_xor,
                      canon8Col_testBit_eq hc hk, canon8Col_testBit_eq hc (addIdx_lt _ _),
                      ← shiftMask_testBit hk, ha, hb]; rfl
                have hrec := ih (decided ||| diff) (by omega) hloop fun _ p hp => by
                  by_cases hpk : p = k + 1
                  · rw [hpk, ha, hb]
                  · exact hAg hd p (by omega)
                rcases hrec with h1 | h2
                · rw [hdec] at h1; cases h1
                · exact Or.inr h2
    have hres := aux 26 0 (by decide) hsimd fun _ p hp => by
      have hpow : 2 ^ 27 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hltA hpow),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hltB hpow)]
    rcases hres with h0 | hle
    · simp at h0
    · exact hle
  apply Nat.le_antisymm
  · have h0 := canonMask_le (m := canon8Mask c) (t := 0) (by decide)
    rw [shiftMask_zero (canon8Mask_lt_27 c)] at h0
    exact h0
  · obtain ⟨t, ht, hteq⟩ := shift_exists_canon (canon8Mask_lt_27 c)
    rw [← hteq]
    exact hle_shift t ht

/-- **MAIN SWAR-TO-BOARD THEOREM:**
Given any shared 8-cap center `s < 1647`, `diag0` slot `r < 64`, `diag1` slot `q < 64`
satisfying all four side-line compatibility conditions (`Join.horizontal` / `Join.vertical`),
there exists a column `col < 6732` of `Blocks.board` whose 5 cross-fibre masks match
`(formMask i0, formMask i1, shiftMask (formMask i3) t3, shiftMask (formMask i4) t4, canon8Mask (sharedCid s))`
on every point of `grid399Pts`. -/
theorem swar_to_board {s r q i0 i1 i3 t3 i4 t4 : Nat}
    (hs : s < 1647) (hr : r < 64) (hq : q < 64)
    (hi0 : i0 < 78) (hi1 : i1 < 78) (hi3 : i3 < 78) (hi4 : i4 < 78)
    (_ht3 : t3 < 27) (_ht4 : t4 < 27)
    (hv0 : valid0Mask.testBit (64 * s + r) = true)
    (hv1 : valid1Mask.testBit (64 * s + q) = true)
    (hb0_0 : readPlane7 b0I0Plane (64 * s + r) = i0)
    (hb0_4 : readPlane7 b0I4Plane (64 * s + r) = i4)
    (hb0_t4 : readPlane5 b0T4Plane (64 * s + r) = t4)
    (hb1_1 : readPlane7 b1I1Plane (64 * s + q) = i1)
    (hb1_3 : readPlane7 b1I3Plane (64 * s + q) = i3)
    (hb1_t3 : readPlane5 b1T3Plane (64 * s + q) = t3)
    (hH01 : Join.horizontal.testBit (78 * i0 + i1) = true)
    (hH34 : Join.horizontal.testBit (78 * i3 + i4) = true)
    (hV03 : Join.vertical.testBit (78 * i0 + i3) = true)
    (hV14 : Join.vertical.testBit (78 * i1 + i4) = true) :
    ∃ col < 6732, ∀ p ∈ grid399Pts, Blocks.member col p = true →
      let f := 3 * (p.2.1 % 3) + p.2.2 % 3
      let qi := capIndex (p.1, p.2.1 / 3, p.2.2 / 3)
      f ∈ [0, 1, 3, 4, 8] ∧
      (f = 0 → (formMask i0).testBit qi = true) ∧
      (f = 1 → (formMask i1).testBit qi = true) ∧
      (f = 3 → (shiftMask (formMask i3) t3).testBit qi = true) ∧
      (f = 4 → (shiftMask (formMask i4) t4).testBit qi = true) ∧
      (f = 8 → (canon8Mask (sharedCid s)).testBit qi = true) := by
  have hpos0 : 64 * s + r < 105408 := by omega
  have hpos1 : 64 * s + q < 105408 := by omega
  -- Step 1: Show bit `64 * s + q` is set in `expectedSurv r` via `swarAll_ok`!
  have hswar := swarAll_ok
  unfold checkSwarAll at hswar
  dsimp only at hswar
  have hswarR := beq_iff_eq.mp (List.all_eq_true.mp hswar r (List.mem_range.mpr hr))
  have hm00 : (m0_i0 i0).testBit (64 * s + r) = true := by
    unfold m0_i0 all105; rw [Nat.testBit_and, hv0, Bool.true_and]
    exact (maskPlane7_testBit hpos0 (by omega)).mpr hb0_0
  have hm04 : (m0_i4 i4).testBit (64 * s + r) = true := by
    unfold m0_i4 all105; rw [Nat.testBit_and, hv0, Bool.true_and]
    exact (maskPlane7_testBit hpos0 (by omega)).mpr hb0_4
  have hm11 : (m1_i1 i1).testBit (64 * s + q) = true := by
    unfold m1_i1 all105; rw [Nat.testBit_and, hv1, Bool.true_and]
    exact (maskPlane7_testBit hpos1 (by omega)).mpr hb1_1
  have hm13 : (m1_i3 i3).testBit (64 * s + q) = true := by
    unfold m1_i3 all105; rw [Nat.testBit_and, hv1, Bool.true_and]
    exact (maskPlane7_testBit hpos1 (by omega)).mpr hb1_3
  have hexpBit : (expectedSurv r).testBit (64 * s + q) = true := by
    rw [← hswarR, Nat.testBit_and, Bool.and_eq_true]
    constructor
    · apply (zipOr_testBit_iff (List.range 78) m0_i0 _ _ (64 * s + q)).mpr
      refine ⟨i0, List.mem_range.mpr hi0, ?_⟩
      rw [Nat.testBit_and, bcast64_testBit _ hs hq, hm00, Bool.true_and, Nat.testBit_and, Bool.and_eq_true]
      constructor
      · have := (zipOr_testBit_iff (List.range 78) id m1_i1
          (fun a m => if Join.horizontal.testBit (78 * i0 + a) then m else 0) (64 * s + q)).mpr
          ⟨i1, List.mem_range.mpr hi1, by dsimp only [id]; simp only [hH01, ↓reduceIte]; exact hm11⟩
        simpa [List.map_id] using this
      · have := (zipOr_testBit_iff (List.range 78) id m1_i3
          (fun a m => if Join.vertical.testBit (78 * i0 + a) then m else 0) (64 * s + q)).mpr
          ⟨i3, List.mem_range.mpr hi3, by dsimp only [id]; simp only [hV03, ↓reduceIte]; exact hm13⟩
        simpa [List.map_id] using this
    · apply (zipOr_testBit_iff (List.range 78) m0_i4 _ _ (64 * s + q)).mpr
      refine ⟨i4, List.mem_range.mpr hi4, ?_⟩
      rw [Nat.testBit_and, bcast64_testBit _ hs hq, hm04, Bool.true_and, Nat.testBit_and, Bool.and_eq_true]
      constructor
      · have := (zipOr_testBit_iff (List.range 78) id m1_i3
          (fun a m => if Join.horizontal.testBit (78 * a + i4) then m else 0) (64 * s + q)).mpr
          ⟨i3, List.mem_range.mpr hi3, by dsimp only [id]; simp only [hH34, ↓reduceIte]; exact hm13⟩
        simpa [List.map_id] using this
      · have := (zipOr_testBit_iff (List.range 78) id m1_i1
          (fun a m => if Join.vertical.testBit (78 * a + i4) then m else 0) (64 * s + q)).mpr
          ⟨i1, List.mem_range.mpr hi1, by dsimp only [id]; simp only [hV14, ↓reduceIte]; exact hm11⟩
        simpa [List.map_id] using this
  -- Step 2: Extract `col ∈ colsAtR r` with `col < 6732`, `colS col = s`, `colR col = r`, `colQ col = q`!
  obtain ⟨col, hcolMem, hcolBit⟩ := (orList_testBit _ (colsAtR r) (64 * s + q)).mp hexpBit
  rw [testBit_one_shl, decide_eq_true_eq] at hcolBit
  have hcm := colsMeta_ok
  unfold checkColsMeta at hcm
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hcm
  have hcolR_info := hcm.1 r (List.mem_range.mpr hr) col hcolMem
  have hcolLt : col < 6732 := hcolR_info.1
  have hcolR : colR col = r := hcolR_info.2
  have hmeta := hcm.2 col (List.mem_range.mpr hcolLt)
  obtain ⟨⟨⟨⟨⟨⟨⟨hcsLt, hcrLt, hcqLt⟩, hci0⟩, hci4⟩, hct4⟩, hci1⟩, hci3⟩, hct3⟩ := hmeta
  have hcolS : colS col = s := by omega
  have hcolQ : colQ col = q := by omega
  rw [hcolS, hcolR] at hci0 hci4 hct4
  rw [hcolS, hcolQ] at hci1 hci3 hct3
  rw [hb0_0] at hci0; rw [hb0_4] at hci4; rw [hb0_t4] at hct4
  rw [hb1_1] at hci1; rw [hb1_3] at hci3; rw [hb1_t3] at hct3
  -- Step 3: Verify `Blocks.member col p = true` on every `p ∈ grid399Pts` via `boardMatch_ok`!
  have hbm := boardMatch_ok
  unfold checkBoardMatch at hbm
  dsimp only at hbm
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hbm
  obtain ⟨⟨⟨⟨⟨hNonCross, hF0⟩, hF1⟩, hF3⟩, hF4⟩, hF8⟩ := hbm
  have hsh := sharedTables_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hsh
  refine ⟨col, hcolLt, ?_⟩
  intro p hp hmem
  rcases p with ⟨px, py, pz⟩
  obtain ⟨hpx, hpy, hpz⟩ := mem_grid399Pts.mp hp
  dsimp only at hpx hpy hpz
  let f := 3 * (py % 3) + pz % 3
  let qi := capIndex (px, py / 3, pz / 3)
  have hfLt : f < 9 := by dsimp only [f]; omega
  have hqiLt : qi < 27 := by dsimp only [qi]; unfold capIndex; dsimp only; omega
  have hpEmb : embed (f / 3) (f % 3) (FormBridge.pt qi) = (px, py, pz) := by
    dsimp only [f, qi]; unfold embed FormBridge.pt capIndex; dsimp only; simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩
  unfold Blocks.member at hmem
  rw [← hpEmb] at hmem
  change f ∈ [0, 1, 3, 4, 8] ∧
    (f = 0 → (formMask i0).testBit qi = true) ∧
    (f = 1 → (formMask i1).testBit qi = true) ∧
    (f = 3 → (shiftMask (formMask i3) t3).testBit qi = true) ∧
    (f = 4 → (shiftMask (formMask i4) t4).testBit qi = true) ∧
    (f = 8 → (canon8Mask (sharedCid s)).testBit qi = true)
  have hfCases : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 6 ∨ f = 7 ∨ f = 8 := by omega
  rcases hfCases with hf | hf | hf | hf | hf | hf | hf | hf | hf
  · -- f = 0
    have hEq := hF0 qi (List.mem_range.mpr hqiLt)
    rw [hf] at hmem; rw [hEq] at hmem
    have hzip := (zipOr_testBit_iff (List.range 78) id (maskPlane all6732 colI0Plane 7)
      (fun a m => if (formMask a).testBit qi then m else 0) col).mp (by simpa [List.map_id] using hmem)
    obtain ⟨j, hjMem, hjBit⟩ := hzip
    have hjLt := List.mem_range.mp hjMem
    dsimp only [id] at hjBit
    cases hb : (formMask j).testBit qi with
    | false => simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit] at hjBit
    | true =>
      simp only [hb, ↓reduceIte] at hjBit
      have hjeq : j = i0 := by
        have := (maskPlane7_testBit hcolLt (by omega)).mp hjBit
        omega
      subst hjeq
      exact ⟨by rw [hf]; decide, fun _ => hb, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
  · -- f = 1
    have hEq := hF1 qi (List.mem_range.mpr hqiLt)
    rw [hf] at hmem; rw [hEq] at hmem
    have hzip := (zipOr_testBit_iff (List.range 78) id (maskPlane all6732 colI1Plane 7)
      (fun a m => if (formMask a).testBit qi then m else 0) col).mp (by simpa [List.map_id] using hmem)
    obtain ⟨j, hjMem, hjBit⟩ := hzip
    have hjLt := List.mem_range.mp hjMem
    dsimp only [id] at hjBit
    cases hb : (formMask j).testBit qi with
    | false => simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit] at hjBit
    | true =>
      simp only [hb, ↓reduceIte] at hjBit
      have hjeq : j = i1 := by
        have := (maskPlane7_testBit hcolLt (by omega)).mp hjBit
        omega
      subst hjeq
      exact ⟨by rw [hf]; decide, fun h => by omega, fun _ => hb, fun h => by omega, fun h => by omega, fun h => by omega⟩
  · -- f = 2 (impossible!)
    have h0 := hNonCross 2 (by decide) qi (List.mem_range.mpr hqiLt)
    rw [hf] at hmem; rw [h0] at hmem; simp at hmem
  · -- f = 3
    have hEq := hF3 qi (List.mem_range.mpr hqiLt)
    rw [hf] at hmem; rw [hEq] at hmem
    have hzip1 := (zipOr_testBit_iff (List.range 27) id (maskPlane all6732 colT3Plane 5) _ col).mp
      (by simpa [List.map_id] using hmem)
    obtain ⟨t, htMem, htBit⟩ := hzip1
    have htLt := List.mem_range.mp htMem
    dsimp only [id] at htBit
    rw [Nat.testBit_and, Bool.and_eq_true] at htBit
    have hteq : t = t3 := by
      have := (maskPlane5_testBit hcolLt (by omega)).mp htBit.1
      omega
    subst t
    have hzip2 := (zipOr_testBit_iff (List.range 78) id (maskPlane all6732 colI3Plane 7)
      (fun a m => if (formMask a).testBit (addIdx qi (negIdx t3)) then m else 0) col).mp
      (by simpa [List.map_id] using htBit.2)
    obtain ⟨j, hjMem, hjBit⟩ := hzip2
    have hjLt := List.mem_range.mp hjMem
    dsimp only [id] at hjBit
    cases hb : (formMask j).testBit (addIdx qi (negIdx t3)) with
    | false => simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit] at hjBit
    | true =>
      simp only [hb, ↓reduceIte] at hjBit
      have hjeq : j = i3 := by
        have := (maskPlane7_testBit hcolLt (by omega)).mp hjBit
        omega
      subst hjeq
      exact ⟨by rw [hf]; decide, fun h => by omega, fun h => by omega,
        fun _ => by rw [shiftMask_testBit hqiLt]; exact hb, fun h => by omega, fun h => by omega⟩
  · -- f = 4
    have hEq := hF4 qi (List.mem_range.mpr hqiLt)
    rw [hf] at hmem; rw [hEq] at hmem
    have hzip1 := (zipOr_testBit_iff (List.range 27) id (maskPlane all6732 colT4Plane 5) _ col).mp
      (by simpa [List.map_id] using hmem)
    obtain ⟨t, htMem, htBit⟩ := hzip1
    have htLt := List.mem_range.mp htMem
    dsimp only [id] at htBit
    rw [Nat.testBit_and, Bool.and_eq_true] at htBit
    have hteq : t = t4 := by
      have := (maskPlane5_testBit hcolLt (by omega)).mp htBit.1
      omega
    subst t
    have hzip2 := (zipOr_testBit_iff (List.range 78) id (maskPlane all6732 colI4Plane 7)
      (fun a m => if (formMask a).testBit (addIdx qi (negIdx t4)) then m else 0) col).mp
      (by simpa [List.map_id] using htBit.2)
    obtain ⟨j, hjMem, hjBit⟩ := hzip2
    have hjLt := List.mem_range.mp hjMem
    dsimp only [id] at hjBit
    cases hb : (formMask j).testBit (addIdx qi (negIdx t4)) with
    | false => simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit] at hjBit
    | true =>
      simp only [hb, ↓reduceIte] at hjBit
      have hjeq : j = i4 := by
        have := (maskPlane7_testBit hcolLt (by omega)).mp hjBit
        omega
      subst hjeq
      exact ⟨by rw [hf]; decide, fun h => by omega, fun h => by omega, fun h => by omega,
        fun _ => by rw [shiftMask_testBit hqiLt]; exact hb, fun h => by omega⟩
  · -- f = 5 (impossible!)
    have h0 := hNonCross 5 (by decide) qi (List.mem_range.mpr hqiLt)
    rw [hf] at hmem; rw [h0] at hmem; simp at hmem
  · -- f = 6 (impossible!)
    have h0 := hNonCross 6 (by decide) qi (List.mem_range.mpr hqiLt)
    rw [hf] at hmem; rw [h0] at hmem; simp at hmem
  · -- f = 7 (impossible!)
    have h0 := hNonCross 7 (by decide) qi (List.mem_range.mpr hqiLt)
    rw [hf] at hmem; rw [h0] at hmem; simp at hmem
  · -- f = 8
    have hEq := hF8 qi (List.mem_range.mpr hqiLt)
    rw [hf] at hmem; rw [hEq] at hmem
    have hzip := (zipOr_testBit_iff (List.range 1647) id (fun s' => orList (fun c => 1 <<< c) (colsOfS s'))
      (fun s' ms => if (canon8Col qi).testBit (sharedCid s') then ms else 0) col).mp
      (by simpa [List.map_id] using hmem)
    obtain ⟨s', hs'Mem, hs'Bit⟩ := hzip
    have hs'Lt := List.mem_range.mp hs'Mem
    dsimp only [id] at hs'Bit
    cases hb : (canon8Col qi).testBit (sharedCid s') with
    | false => simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit] at hs'Bit
    | true =>
      simp only [hb, ↓reduceIte] at hs'Bit
      obtain ⟨c', hc'Mem, hc'Bit⟩ := (orList_testBit _ (colsOfS s') col).mp hs'Bit
      rw [testBit_one_shl, decide_eq_true_eq] at hc'Bit
      subst c'
      have hs'Info := hsh.2 s' (List.mem_range.mpr hs'Lt)
      have hs'Eq : s' = s := by
        have := (hs'Info.2 col hc'Mem).2
        omega
      have hcidLt : sharedCid s' < 2340 := hs'Info.1.1
      rw [canon8Col_testBit_eq hcidLt hqiLt, hs'Eq] at hb
      exact ⟨by rw [hf]; decide, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => hb⟩

end TorusReducible.Plane.Closure
