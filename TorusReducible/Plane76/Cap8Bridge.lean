-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.Cap8BasisData
public import TorusReducible.Plane76.Cap8Orbit0
public import TorusReducible.Plane76.Cap8Orbit1
public import TorusReducible.Plane76.Cap8Orbit2

@[expose] public section

/-!
Pure-kernel completeness theorem for all `63,180` 8-caps in `𝔽₃³`:
Every `T : Pt3 → Bool` with `IsCapF3 T` and `countList ptsF3 T = 8` satisfies
`∃ idx < 63180, capCode T = cap8Mask idx`.
-/

namespace TorusReducible.Plane.Closure

set_option maxRecDepth 32768
set_option maxHeartbeats 40000000

/-! ### 1. Every 8-cap in `𝔽₃³` has a 4-point affine plane -/

private theorem countPlanes4_pos_of_8 {T : Pt3 → Bool} (hcap : IsCapF3 T)
    (h8 : count3 3 T = 8) :
    0 < countList allPlanes (fun P => decide (planeCount T P.1 P.2 = 4)) := by
  apply Nat.lt_of_not_ge
  intro hle0
  have hzero : countList allPlanes (fun P => decide (planeCount T P.1 P.2 = 4)) = 0 := by omega
  have hno4 : ∀ P ∈ allPlanes, planeCount T P.1 P.2 ≤ 3 := by
    intro P hP
    have h4le : planeCount T P.1 P.2 ≤ 4 := cap_plane_le_4 hcap P.1 P.2 hP
    have hne4 : planeCount T P.1 P.2 ≠ 4 := by
      intro heq
      have hpos : 0 < countList allPlanes (fun P => decide (planeCount T P.1 P.2 = 4)) :=
        (countList_pos_iff allPlanes _).mpr ⟨P, hP, decide_eq_true heq⟩
      omega
    omega
  have hsum1 : listSum allPlanes (fun P => planeCount T P.1 P.2) = 13 * count3 3 T := by
    rw [listSum_allPlanes_eq_triples]
    have htr : listSum normalDirs (fun n => planeCount T n 0 + planeCount T n 1 + planeCount T n 2) =
        listSum normalDirs (fun _ => count3 3 T) :=
      listSum_congr (fun n _ => parallel_triple_sum T n)
    rw [htr, listSum_const, normalDirs_len]
  have hsum2 := sum_plane_ordered_pairs T
  have hbound : listSum allPlanes (fun P => planeCount T P.1 P.2 * (planeCount T P.1 P.2 - 1)) ≤
      listSum allPlanes (fun P => 2 * planeCount T P.1 P.2) := by
    apply listSum_le
    intro P hP
    have hs := hno4 P hP
    have hcases : planeCount T P.1 P.2 = 0 ∨ planeCount T P.1 P.2 = 1 ∨
        planeCount T P.1 P.2 = 2 ∨ planeCount T P.1 P.2 = 3 := by omega
    rcases hcases with h | h | h | h <;> rw [h] <;> decide
  have h2sum : listSum allPlanes (fun P => 2 * planeCount T P.1 P.2) =
      2 * listSum allPlanes (fun P => planeCount T P.1 P.2) := by
    clear hbound hno4 hzero hle0 hsum1 hsum2
    induction allPlanes with
    | nil => rfl
    | cons x xs ih => simp only [listSum_cons, ih]; omega
  rw [h2sum, hsum1, h8] at hbound
  rw [h8] at hsum2
  omega

/-! ### 2. Normalize any 8-cap to `z = 0` slice `base4Code` + `(0, 0, 1) ∈ T` -/

private def wit8 (k : Nat) : Nat :=
  match k with
  | 0 => wit8_0
  | 1 => wit8_1
  | _ => wit8_2

private def inSlice27 (c1 c2 : Nat) (p : Pt3) : Bool :=
  match p.2.2 with
  | 0 => decide (p.1 < 2) && decide (p.2.1 < 2)
  | 1 => bit9 c1 (3 * p.1 + p.2.1)
  | _ => bit9 c2 (3 * p.1 + p.2.1)

private def entryOK (e : Nat × Nat × Nat × Mat3 × Mat3 × Pt3) : Bool :=
  let (c1, c2, k, M, inv, b) := e
  decide (k < 3) &&
  ptsF3.all (fun p =>
    decide (matMulPt inv (matMulPt M p) = p) &&
    decide (matMulPt M (matMulPt inv p) = p) &&
    (inSlice27 c1 c2 p == (wit8 k).testBit (capIndex (affApply M b p))))

private theorem base5Table_valid : base5Table.all entryOK = true := by decide +kernel

private def caps2_v0_le4 : List Nat :=
  (List.range 512).filter (fun c => bit9 c 0 && isCap2Code c && decide (pop9 c ≤ 4))

private def caps2_le3 : List Nat :=
  (List.range 512).filter (fun c => isCap2Code c && decide (pop9 c ≤ 3))

private theorem base5Table_complete :
    (caps2_v0_le4.all fun c1 =>
      caps2_le3.all fun c2 =>
        if pop9 c1 + pop9 c2 == 4 && noCrossLine2 base4Code c1 c2 then
          base5Table.any (fun e => e.1 == c1 && e.2.1 == c2)
        else true) = true := by
  decide +kernel

private theorem bit9_sliceCode_aux (T : Pt3 → Bool) (z : Nat) :
    sliceCode T z < 512 ∧
    (∀ i, i < 9 → bit9 (sliceCode T z) i = T (i / 3, i % 3, z)) := by
  have hexp : sliceCode T z =
      (if T (0, 0, z) then 1 else 0) + (if T (0, 1, z) then 2 else 0) +
      (if T (0, 2, z) then 4 else 0) + (if T (1, 0, z) then 8 else 0) +
      (if T (1, 1, z) then 16 else 0) + (if T (1, 2, z) then 32 else 0) +
      (if T (2, 0, z) then 64 else 0) + (if T (2, 1, z) then 128 else 0) +
      (if T (2, 2, z) then 256 else 0) := by
    have hr9 : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
    unfold sliceCode listSum; rw [hr9]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, pow2_9]
  refine ⟨by rw [hexp]; split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> decide, ?_⟩
  intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold bit9 pow2_9; rw [hexp];
     cases T (0,0,z) <;> cases T (0,1,z) <;> cases T (0,2,z) <;>
     cases T (1,0,z) <;> cases T (1,1,z) <;> cases T (1,2,z) <;>
     cases T (2,0,z) <;> cases T (2,1,z) <;> cases T (2,2,z) <;> rfl)

private theorem eq_of_bit9_eq_aux {a b : Nat} (ha : a < 512) (hb : b < 512)
    (h : ∀ i < 9, bit9 a i = bit9 b i) : a = b := by
  have hbit : ∀ i < 9, (a / pow2_9 i) % 2 = (b / pow2_9 i) % 2 := by
    intro i hi
    have hi' := h i hi; unfold bit9 at hi'
    cases ha' : ((a / pow2_9 i) % 2 == 1) <;> cases hb' : ((b / pow2_9 i) % 2 == 1) <;>
      simp_all <;> omega
  have h0 := hbit 0 (by decide); have h1 := hbit 1 (by decide); have h2 := hbit 2 (by decide)
  have h3 := hbit 3 (by decide); have h4 := hbit 4 (by decide); have h5 := hbit 5 (by decide)
  have h6 := hbit 6 (by decide); have h7 := hbit 7 (by decide); have h8 := hbit 8 (by decide)
  change a / 1 % 2 = b / 1 % 2 at h0; change a / 2 % 2 = b / 2 % 2 at h1; change a / 4 % 2 = b / 4 % 2 at h2
  change a / 8 % 2 = b / 8 % 2 at h3; change a / 16 % 2 = b / 16 % 2 at h4; change a / 32 % 2 = b / 32 % 2 at h5
  change a / 64 % 2 = b / 64 % 2 at h6; change a / 128 % 2 = b / 128 % 2 at h7; change a / 256 % 2 = b / 256 % 2 at h8
  omega

private theorem planeToZ0Mat_valid_aux :
    normalDirs.all (fun n =>
      let M := planeToZ0Mat n
      let Mi := matInvRaw M
      ptsF3.all (fun p =>
        decide (matMulPt Mi (matMulPt M p) = p) &&
        decide (matMulPt M (matMulPt Mi p) = p) &&
        decide ((matMulPt M p).2.2 = (n.1 * p.1 + n.2.1 * p.2.1 + n.2.2 * p.2.2) % 3))) = true := by
  decide +kernel

private theorem caps2_4_complete_aux :
    (List.range 512).all (fun c =>
      !(decide (pop9 c = 4) && isCap2Code c) || caps2_4.contains c) = true := by
  decide +kernel

private theorem agl2ToCanon4_valid_aux :
    caps2_4.all (fun c =>
      let Mb := agl2ToCanon4 c
      let M := Mb.1; let b := Mb.2; let Mi := matInvRaw M
      ptsF3.all (fun p =>
        decide (matMulPt Mi (matMulPt M p) = p) &&
        decide (matMulPt M (matMulPt Mi p) = p)) &&
      (List.range 9).all (fun i =>
        let q := affApply M b (i / 3, i % 3, 0)
        decide (q.2.2 = 0) &&
        decide (bit9 c i = (decide (q.1 < 2) && decide (q.2.1 < 2))))) = true := by
  decide +kernel

private theorem shearTo001_valid_aux :
    ptsF3.all (fun q =>
      if q.2.2 == 0 then true
      else
        let M := shearTo001 q; let Mi := matInvRaw M
        ptsF3.all (fun p =>
          decide (matMulPt Mi (matMulPt M p) = p) &&
          decide (matMulPt M (matMulPt Mi p) = p)) &&
        decide (matMulPt M q = (0, 0, 1)) &&
        (List.range 9).all (fun i =>
          decide (matMulPt M (i / 3, i % 3, 0) = (i / 3, i % 3, 0)))) = true := by
  decide +kernel

private theorem mem_ptsF3_mk_aux {x y z : Nat} (hx : x < 3) (hy : y < 3) (hz : z < 3) :
    (x, y, z) ∈ ptsF3 := mem_ptsF3.mpr ⟨hx, hy, hz⟩

private theorem cap8_agl_to_three_witnesses {T : Pt3 → Bool} (hcap : IsCapF3 T)
    (h8 : count3 3 T = 8) :
    ∃ (k : Nat), k < 3 ∧ ∃ (A : GL3) (b : Pt3),
      ∀ p ∈ ptsF3, affImg A b T p = (wit8 k).testBit (capIndex p) := by
  -- Step 1: Pick a 4-point affine plane `P = (n, d) ∈ allPlanes`
  have hpos := countPlanes4_pos_of_8 hcap h8
  obtain ⟨P, hP, hP4⟩ := (countList_pos_iff allPlanes _).mp hpos
  have hP4eq : planeCount T P.1 P.2 = 4 := of_decide_eq_true hP4
  have hPmem : P.1 ∈ normalDirs ∧ P.2 < 3 := by
    unfold allPlanes at hP
    obtain ⟨n, hn, hm⟩ := List.mem_flatMap.mp hP
    obtain ⟨d, hd, heq⟩ := List.mem_map.mp hm
    subst heq; refine ⟨hn, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> omega
  -- Map plane `(P.1, P.2)` to `z = 0`
  have hv1 := List.all_eq_true.mp planeToZ0Mat_valid_aux P.1 hPmem.1
  let A1 : GL3 :=
    ⟨planeToZ0Mat P.1, matInvRaw (planeToZ0Mat P.1),
     fun p hp => of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv1 p hp)).1).1,
     fun p hp => of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv1 p hp)).1).2⟩
  let b1 : Pt3 := (0, 0, (3 - P.2) % 3)
  let T1 := affImg A1 b1 T
  have hT1_cap : IsCapF3 T1 := affImg_isCapF3 A1 b1 hcap
  have hT1_8 : count3 3 T1 = 8 := by rw [affImg_count]; exact h8
  have hT1_z0 : planeCount T1 (0, 0, 1) 0 = 4 := by
    rw [← hP4eq]
    unfold planeCount
    apply countList_bijection ptsF3 ptsF3 (nodup_grid3Pts 3) (nodup_grid3Pts 3)
      (affInvPt A1 b1) (affApply A1.M b1)
      (fun _ _ => matMulPt_mem _ _) (fun _ _ => affApply_mem _ _ _)
      (fun q hq => affApply_affInvPt A1 b1 q hq) (fun p hp => affInvPt_affApply A1 b1 p hp)
    intro q hq
    have hqeq := affApply_affInvPt A1 b1 q hq
    have hz := of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv1 (affInvPt A1 b1 q) (matMulPt_mem _ _))).2
    have hqz : q.2.2 = ((P.1.1 * (affInvPt A1 b1 q).1 + P.1.2.1 * (affInvPt A1 b1 q).2.1 + P.1.2.2 * (affInvPt A1 b1 q).2.2) % 3 + (3 - P.2) % 3) % 3 := by
      have := congrArg (fun t => t.2.2) hqeq
      dsimp only [affApply, add3, b1] at this
      rw [hz] at this; exact this.symm
    have hon : onPlane (0, 0, 1) 0 q = onPlane P.1 P.2 (affInvPt A1 b1 q) := by
      unfold onPlane
      have hq3 : q.2.2 < 3 := (mem_ptsF3.mp hq).2.2
      have hP2 : P.2 < 3 := hPmem.2
      have hiff : (0 * q.1 + 0 * q.2.1 + 1 * q.2.2) % 3 = 0 ↔
          (P.1.1 * (affInvPt A1 b1 q).1 + P.1.2.1 * (affInvPt A1 b1 q).2.1 + P.1.2.2 * (affInvPt A1 b1 q).2.2) % 3 = P.2 := by
        omega
      by_cases h : (0 * q.1 + 0 * q.2.1 + 1 * q.2.2) % 3 = 0
      · simp only [h, hiff.mp h, decide_true]
      · simp only [h, mt hiff.mpr h, decide_false]
    dsimp only [T1, affImg]; rw [hon]
  -- Step 2: Normalize the 4-cap on `z = 0` to `base4Code` via `agl2ToCanon4`
  let c0 := sliceCode T1 0
  have hc0_mem : c0 ∈ caps2_4 := by
    have h := List.all_eq_true.mp caps2_4_complete_aux c0 (List.mem_range.mpr (bit9_sliceCode_aux T1 0).1)
    have hp4 : pop9 c0 = 4 := by rw [← planeCount_z_eq_pop9 T1 0 (by decide)]; exact hT1_z0
    have hcap0 : isCap2Code c0 = true := isCap2Code_of_isCapF3 hT1_cap 0 (by decide)
    simp only [hp4, hcap0, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at h
    exact List.contains_iff_mem.mp h
  have hv2 := List.all_eq_true.mp agl2ToCanon4_valid_aux c0 hc0_mem
  simp only [Bool.and_eq_true] at hv2
  let M2 := (agl2ToCanon4 c0).1; let b2 := (agl2ToCanon4 c0).2
  let A2 : GL3 :=
    ⟨M2, matInvRaw M2,
     fun p hp => of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv2.1 p hp)).1,
     fun p hp => of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv2.1 p hp)).2⟩
  let T2 := affImg A2 b2 T1
  have hT2_cap : IsCapF3 T2 := affImg_isCapF3 A2 b2 hT1_cap
  have hT2_8 : count3 3 T2 = 8 := by rw [affImg_count]; exact hT1_8
  have hT2_z0 : ∀ p ∈ ptsF3, p.2.2 = 0 → T2 p = (decide (p.1 < 2) && decide (p.2.1 < 2)) := by
    intro p hp hpz
    let q := affInvPt A2 b2 p
    have hq : q ∈ ptsF3 := matMulPt_mem _ _
    have hpeq : affApply M2 b2 q = p := affApply_affInvPt A2 b2 p hp
    have hqz0 : q.2.2 = 0 := by
      have hrow : M2.m20 = 0 ∧ M2.m21 = 0 ∧ M2.m22 = 1 ∧ b2.2.2 = 0 := by
        dsimp only [M2, b2, agl2ToCanon4]
        split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      have := congrArg (fun t => t.2.2) hpeq
      unfold affApply add3 matMulPt at this
      rw [hrow.1, hrow.2.1, hrow.2.2.1, hrow.2.2.2] at this
      have hq3 : q.2.2 < 3 := (mem_ptsF3.mp hq).2.2
      dsimp only at this; omega
    let i := 3 * q.1 + q.2.1
    have hi9 : i < 9 := by obtain ⟨h1, h2, _⟩ := mem_ptsF3.mp hq; dsimp [i]; omega
    have hqi : (i / 3, i % 3, 0) = q := by
      rcases q with ⟨qx, qy, qz⟩; obtain ⟨h1, h2, _⟩ := mem_ptsF3.mp hq
      dsimp only [i] at *; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, hqz0.symm⟩
    have hbi := List.all_eq_true.mp hv2.2 i (List.mem_range.mpr hi9)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbi
    rw [hqi, hpeq] at hbi
    have hT1q : T1 q = bit9 c0 i := by
      have := (bit9_sliceCode_aux T1 0).2 i hi9
      rw [hqi] at this; exact this.symm
    dsimp only [T2, affImg]; rw [hT1q]; exact hbi.2
  have hT2_z0_cnt : planeCount T2 (0, 0, 1) 0 = 4 := by
    have heq : sliceCode T2 0 = base4Code := by
      have hbits : ∀ i < 9, bit9 (sliceCode T2 0) i = bit9 base4Code i := by
        intro i hi
        rw [(bit9_sliceCode_aux T2 0).2 i hi, hT2_z0 (i / 3, i % 3, 0) (mem_ptsF3_mk_aux (by omega) (by omega) (by decide)) rfl]
        have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact eq_of_bit9_eq_aux (bit9_sliceCode_aux T2 0).1 (by decide) hbits
    rw [planeCount_z_eq_pop9 T2 0 (by decide), heq]; decide
  -- Step 3: Pick a 5th point `q0 ∈ T2` with `q0.z ≠ 0` and shear it to `(0, 0, 1)`
  have hpos_out : 0 < countList ptsF3 (fun p => T2 p && decide (p.2.2 ≠ 0)) := by
    have hsum := parallel_triple_sum T2 (0, 0, 1)
    have h12 : planeCount T2 (0, 0, 1) 1 + planeCount T2 (0, 0, 1) 2 = 4 := by omega
    have hmatch : countList ptsF3 (fun p => T2 p && decide (p.2.2 ≠ 0)) =
        planeCount T2 (0, 0, 1) 1 + planeCount T2 (0, 0, 1) 2 := by
      unfold planeCount countList onPlane
      rw [← listSum_add]
      apply listSum_congr; intro u hu
      have hu3 : u.2.2 < 3 := (mem_ptsF3.mp hu).2.2
      cases htu : T2 u with
      | false => simp [htu]
      | true =>
        have hc : u.2.2 = 0 ∨ u.2.2 = 1 ∨ u.2.2 = 2 := by omega
        rcases hc with h | h | h <;> simp [htu, h]
    omega
  obtain ⟨q0, hq0, hq0_ok⟩ := (countList_pos_iff ptsF3 _).mp hpos_out
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq0_ok
  have hv3 := List.all_eq_true.mp shearTo001_valid_aux q0 hq0
  have hq0_ne : (q0.2.2 == 0) = false := beq_false_of_ne hq0_ok.2
  simp only [hq0_ne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hv3
  let M3 := shearTo001 q0
  let A3 : GL3 :=
    ⟨M3, matInvRaw M3,
     fun p hp => of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv3.1.1 p hp)).1,
     fun p hp => of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv3.1.1 p hp)).2⟩
  let T3 := affImg A3 (0, 0, 0) T2
  have hT3_cap : IsCapF3 T3 := affImg_isCapF3 A3 (0, 0, 0) hT2_cap
  have hT3_8 : count3 3 T3 = 8 := by rw [affImg_count]; exact hT2_8
  have hT3_001 : T3 (0, 0, 1) = true := by
    have h1 := affImg_apply A3 (0, 0, 0) T2 q0 hq0
    unfold affApply at h1; rw [add3_zero_right (matMulPt_mem _ _), hv3.1.2] at h1
    exact h1.trans hq0_ok.1
  have hT3_z0 : ∀ p ∈ ptsF3, p.2.2 = 0 → T3 p = (decide (p.1 < 2) && decide (p.2.1 < 2)) := by
    intro p hp hpz
    have hfix : affApply A3.M (0, 0, 0) p = p := by
      unfold affApply; rw [add3_zero_right (matMulPt_mem _ _)]
      let i := 3 * p.1 + p.2.1
      have hi : i < 9 := by obtain ⟨h1, h2, _⟩ := mem_ptsF3.mp hp; dsimp [i]; omega
      have hpi : (i / 3, i % 3, 0) = p := by
        rcases p with ⟨px, py, pz⟩; obtain ⟨h1, h2, _⟩ := mem_ptsF3.mp hp
        dsimp only [i] at *; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, hpz.symm⟩
      have hf := of_decide_eq_true (List.all_eq_true.mp hv3.2 i (List.mem_range.mpr hi))
      rw [hpi] at hf
      exact hf
    have h1 := affImg_apply A3 (0, 0, 0) T2 p hp
    rw [hfix] at h1
    change affImg A3 (0, 0, 0) T2 p = _
    rw [h1]
    exact hT2_z0 p hp hpz
  -- Step 4: Match `(sliceCode T3 1, sliceCode T3 2)` in `base5Table`
  let c1 := sliceCode T3 1
  let c2 := sliceCode T3 2
  have hc0_eq : sliceCode T3 0 = base4Code := by
    have hbits : ∀ i < 9, bit9 (sliceCode T3 0) i = bit9 base4Code i := by
      intro i hi
      rw [(bit9_sliceCode_aux T3 0).2 i hi, hT3_z0 (i / 3, i % 3, 0) (mem_ptsF3_mk_aux (by omega) (by omega) (by decide)) rfl]
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact eq_of_bit9_eq_aux (bit9_sliceCode_aux T3 0).1 (by decide) hbits
  have hsumT3 := parallel_triple_sum T3 (0, 0, 1)
  have hpop0 : planeCount T3 (0, 0, 1) 0 = 4 := by
    rw [planeCount_z_eq_pop9 T3 0 (by decide), hc0_eq]; decide
  have hpop1 : planeCount T3 (0, 0, 1) 1 = pop9 c1 := planeCount_z_eq_pop9 T3 1 (by decide)
  have hpop2 : planeCount T3 (0, 0, 1) 2 = pop9 c2 := planeCount_z_eq_pop9 T3 2 (by decide)
  have hpop12 : pop9 c1 + pop9 c2 = 4 := by omega
  have hc1_v0 : bit9 c1 0 = true := by
    have := (bit9_sliceCode_aux T3 1).2 0 (by decide)
    exact this.trans hT3_001
  have hc1_pos : 1 ≤ pop9 c1 := by
    rw [← hpop1]
    unfold planeCount
    have hpos1 : 0 < countList ptsF3 (fun u => T3 u && onPlane (0, 0, 1) 1 u) :=
      (countList_pos_iff ptsF3 _).mpr ⟨(0, 0, 1), by decide, by rw [hT3_001]; decide⟩
    exact hpos1
  have hc1_cap : isCap2Code c1 = true := isCap2Code_of_isCapF3 hT3_cap 1 (by decide)
  have hc2_cap : isCap2Code c2 = true := isCap2Code_of_isCapF3 hT3_cap 2 (by decide)
  have hc1_mem : c1 ∈ caps2_v0_le4 := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (bit9_sliceCode_aux T3 1).1, ?_⟩
    simp only [hc1_v0, hc1_cap, Bool.true_and, decide_eq_true_eq]
    omega
  have hc2_mem : c2 ∈ caps2_le3 := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (bit9_sliceCode_aux T3 2).1, ?_⟩
    simp only [hc2_cap, Bool.true_and, decide_eq_true_eq]
    omega
  have hnc : noCrossLine2 base4Code c1 c2 = true := by
    rw [← hc0_eq]
    unfold noCrossLine2
    apply List.all_eq_true.mpr; intro i hi
    have hi9 := List.mem_range.mp hi
    cases hb0 : bit9 (sliceCode T3 0) i with
    | false => rfl
    | true =>
      change ((List.range 9).all fun j =>
        if !bit9 c1 j then true else
          let k := 3 * ((6 - i / 3 - j / 3) % 3) + (6 - i % 3 - j % 3) % 3
          !bit9 c2 k) = true
      apply List.all_eq_true.mpr; intro j hj
      have hj9 := List.mem_range.mp hj
      cases hb1 : bit9 c1 j with
      | false => rfl
      | true =>
        change (!bit9 c2 (3 * ((6 - i / 3 - j / 3) % 3) + (6 - i % 3 - j % 3) % 3)) = true
        rw [Bool.not_eq_true']
        let a : Pt3 := (i / 3, i % 3, 0)
        let b : Pt3 := (j / 3, j % 3, 1)
        let x2 := (6 - i / 3 - j / 3) % 3
        let y2 := (6 - i % 3 - j % 3) % 3
        let c : Pt3 := (x2, y2, 2)
        have haT : T3 a = true := ((bit9_sliceCode_aux T3 0).2 i hi9).symm.trans hb0
        have hbT : T3 b = true := ((bit9_sliceCode_aux T3 1).2 j hj9).symm.trans hb1
        have hmem_c : c ∈ ptsF3 := mem_ptsF3.mpr (by dsimp only [c, x2, y2]; exact ⟨by omega, by omega, by omega⟩)
        have hmid : isMid3 3 a c b = true := by
          unfold isMid3 a b c x2 y2
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨by omega, by omega⟩, by decide⟩
        have hne : a ≠ c := by
          intro heq
          have := congrArg (fun p : Pt3 => p.2.2) heq
          dsimp [a, c] at this; omega
        cases hcbit : bit9 c2 (3 * x2 + y2) with
        | false => rfl
        | true =>
          have hcT : T3 c = true := by
            have := (bit9_sliceCode_aux T3 2).2 (3 * x2 + y2) (by omega)
            have hce : ((3 * x2 + y2) / 3, (3 * x2 + y2) % 3, 2) = c := by
              simp only [c, Prod.mk.injEq]; exact ⟨by omega, by omega, trivial⟩
            rw [hce] at this
            exact this.symm.trans hcbit
          exact False.elim (hT3_cap a (mem_ptsF3_mk_aux (by omega) (by omega) (by decide))
            b (mem_ptsF3_mk_aux (by omega) (by omega) (by decide)) c hmem_c haT hbT hcT hne hmid)
  have hfound := List.all_eq_true.mp (List.all_eq_true.mp base5Table_complete c1 hc1_mem) c2 hc2_mem
  simp only [hpop12, hnc, beq_self_eq_true, Bool.and_true, ite_true, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at hfound
  obtain ⟨e, heMem, heC1, heC2⟩ := hfound
  rcases e with ⟨ec1, ec2, k, M4, inv4, b4⟩
  dsimp only at heC1 heC2
  subst heC1; subst heC2
  have heOK := List.all_eq_true.mp base5Table_valid (c1, c2, k, M4, inv4, b4) heMem
  simp only [entryOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at heOK
  obtain ⟨hk3, hpts⟩ := heOK
  let A4 : GL3 :=
    ⟨M4, inv4,
     fun p hp => (hpts p hp).1.1,
     fun p hp => (hpts p hp).1.2⟩
  -- Compose `(A4, b4) ∘ (A3, 0) ∘ (A2, b2) ∘ (A1, b1)`!
  let A12 := GL3.comp A2 A1
  let b12 := add3 (matMulPt A2.M b1) b2
  let A123 := GL3.comp A3 A12
  let b123 := add3 (matMulPt A3.M b12) (0, 0, 0)
  let Aall := GL3.comp A4 A123
  let ball := add3 (matMulPt A4.M b123) b4
  refine ⟨k, hk3, Aall, ball, ?_⟩
  intro p hp
  have hcomp : affImg Aall ball T p = affImg A4 b4 T3 p := by
    have h3 : affImg A4 b4 T3 p = affImg A4 b4 (affImg A3 (0, 0, 0) (affImg A2 b2 (affImg A1 b1 T))) p := rfl
    rw [h3]
    have e1 : ∀ q ∈ ptsF3, affImg A2 b2 (affImg A1 b1 T) q = affImg A12 b12 T q :=
      fun q hq => affImg_comp A2 A1 b2 b1 T q hq
    have e2 : ∀ q ∈ ptsF3, affImg A3 (0, 0, 0) (affImg A2 b2 (affImg A1 b1 T)) q = affImg A123 b123 T q := by
      intro q hq
      have hq1 : affInvPt A3 (0, 0, 0) q ∈ ptsF3 := matMulPt_mem _ _
      calc affImg A3 (0, 0, 0) (affImg A2 b2 (affImg A1 b1 T)) q
          = affImg A2 b2 (affImg A1 b1 T) (affInvPt A3 (0, 0, 0) q) := rfl
        _ = affImg A12 b12 T (affInvPt A3 (0, 0, 0) q) := e1 _ hq1
        _ = affImg A3 (0, 0, 0) (affImg A12 b12 T) q := rfl
        _ = affImg A123 b123 T q := affImg_comp A3 A12 (0, 0, 0) b12 T q hq
    have hq2 : affInvPt A4 b4 p ∈ ptsF3 := matMulPt_mem _ _
    calc affImg Aall ball T p
        = affImg A4 b4 (affImg A123 b123 T) p := (affImg_comp A4 A123 b4 b123 T p hp).symm
      _ = affImg A123 b123 T (affInvPt A4 b4 p) := rfl
      _ = affImg A3 (0, 0, 0) (affImg A2 b2 (affImg A1 b1 T)) (affInvPt A4 b4 p) := (e2 _ hq2).symm
      _ = affImg A4 b4 (affImg A3 (0, 0, 0) (affImg A2 b2 (affImg A1 b1 T))) p := rfl
  rw [hcomp]
  let q := affInvPt A4 b4 p
  have hq : q ∈ ptsF3 := matMulPt_mem _ _
  have hT3_eq : T3 q = inSlice27 c1 c2 q := by
    obtain ⟨hq1, hq2, hq3⟩ := mem_ptsF3.mp hq
    have hcases : q.2.2 = 0 ∨ q.2.2 = 1 ∨ q.2.2 = 2 := by omega
    rcases hcases with hz | hz | hz
    · rw [hT3_z0 q hq hz]; unfold inSlice27; rw [hz]; rfl
    · unfold inSlice27; rw [hz]
      have hb := (bit9_sliceCode_aux T3 1).2 (3 * q.1 + q.2.1) (by omega)
      have hqe : ((3 * q.1 + q.2.1) / 3, (3 * q.1 + q.2.1) % 3, 1) = q := by
        rcases q with ⟨x, y, z⟩; simp only [Prod.mk.injEq] at *; exact ⟨by omega, by omega, hz.symm⟩
      rw [hqe] at hb; exact hb.symm
    · unfold inSlice27; rw [hz]
      have hb := (bit9_sliceCode_aux T3 2).2 (3 * q.1 + q.2.1) (by omega)
      have hqe : ((3 * q.1 + q.2.1) / 3, (3 * q.1 + q.2.1) % 3, 2) = q := by
        rcases q with ⟨x, y, z⟩; simp only [Prod.mk.injEq] at *; exact ⟨by omega, by omega, hz.symm⟩
      rw [hqe] at hb; exact hb.symm
  have hmatch := (hpts q hq).2
  rw [affApply_affInvPt A4 b4 p hp] at hmatch
  change T3 q = (wit8 k).testBit (capIndex p)
  rw [hT3_eq, hmatch]

/-! ### 3. Orbit `k ∈ {0, 1, 2}` `GL₃` images land in `cap8Mask idx` (`idx < 63180`) -/

private def imgShiftOf (k : Nat) (a b c : Pt3) (da db dc : Nat) : Nat :=
  match k with
  | 0 => Cap8Orbit0.imgShift a b c da db dc
  | 1 => Cap8Orbit1.imgShift a b c da db dc
  | _ => Cap8Orbit2.imgShift a b c da db dc

private theorem dot_add3_eq (r p u : Pt3) :
    FormBridge.dot r (add3 p u) = (FormBridge.dot r p + FormBridge.dot r u) % 3 := by
  unfold FormBridge.dot add3
  have h1 : r.1 * ((p.1 + u.1) % 3) % 3 = (r.1 * p.1 + r.1 * u.1) % 3 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
  have h2 : r.2.1 * ((p.2.1 + u.2.1) % 3) % 3 = (r.2.1 * p.2.1 + r.2.1 * u.2.1) % 3 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
  have h3 : r.2.2 * ((p.2.2 + u.2.2) % 3) % 3 = (r.2.2 * p.2.2 + r.2.2 * u.2.2) % 3 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
  have hlhs : ((r.1 * ((p.1 + u.1) % 3) + r.2.1 * ((p.2.1 + u.2.1) % 3) + r.2.2 * ((p.2.2 + u.2.2) % 3)) % 3) =
      (r.1 * p.1 + r.1 * u.1 + (r.2.1 * p.2.1 + r.2.1 * u.2.1) + (r.2.2 * p.2.2 + r.2.2 * u.2.2)) % 3 := by
    rw [Nat.add_mod (_ + _), Nat.add_mod (r.1 * _), h1, h2, h3, ← Nat.add_mod (r.1 * p.1 + _), ← Nat.add_mod]
  have hrhs : ((r.1 * p.1 + r.2.1 * p.2.1 + r.2.2 * p.2.2) % 3 + (r.1 * u.1 + r.2.1 * u.2.1 + r.2.2 * u.2.2) % 3) % 3 =
      (r.1 * p.1 + r.2.1 * p.2.1 + r.2.2 * p.2.2 + (r.1 * u.1 + r.2.1 * u.2.1 + r.2.2 * u.2.2)) % 3 := by
    rw [← Nat.add_mod]
  rw [hlhs, hrhs]
  have heq : r.1 * p.1 + r.1 * u.1 + (r.2.1 * p.2.1 + r.2.1 * u.2.1) + (r.2.2 * p.2.2 + r.2.2 * u.2.2) =
      r.1 * p.1 + r.2.1 * p.2.1 + r.2.2 * p.2.2 + (r.1 * u.1 + r.2.1 * u.2.1 + r.2.2 * u.2.2) := by omega
  rw [heq]

private theorem wit8_eval_eq (k : Nat) (hk : k < 3) {a b c u p : Pt3}
    (ha : a ∈ ptsF3) (hb : b ∈ ptsF3) (hc : c ∈ ptsF3) (hp : p ∈ ptsF3) :
    (wit8 k).testBit (capIndex (FormBridge.applyRows a b c (add3 p u))) =
      (imgShiftOf k a b c (FormBridge.dot a u) (FormBridge.dot b u) (FormBridge.dot c u)).testBit (capIndex p) := by
  have hplane_shift (r : Pt3) (hr : r ∈ ptsF3) (w : Nat) (hw : w < 3) :
      (FormBridge.plane r ((3 + w - FormBridge.dot r u) % 3)).testBit (capIndex p) =
        decide (FormBridge.dot r (add3 p u) = w) := by
    rw [FormBridge.plane_bit hr hp (Nat.mod_lt _ (by decide)), dot_add3_eq r p u]
    have hdu : FormBridge.dot r u < 3 := Nat.mod_lt _ (by decide)
    have hdp : FormBridge.dot r p < 3 := Nat.mod_lt _ (by decide)
    have hiff : FormBridge.dot r p = (3 + w - FormBridge.dot r u) % 3 ↔
        (FormBridge.dot r p + FormBridge.dot r u) % 3 = w := by omega
    by_cases h : FormBridge.dot r p = (3 + w - FormBridge.dot r u) % 3
    · rw [decide_eq_true h, decide_eq_true (hiff.mp h)]
    · rw [decide_eq_false h, decide_eq_false (mt hiff.mpr h)]
  have hxa : FormBridge.dot a (add3 p u) < 3 := Nat.mod_lt _ (by decide)
  have hxb : FormBridge.dot b (add3 p u) < 3 := Nat.mod_lt _ (by decide)
  have hxc : FormBridge.dot c (add3 p u) < 3 := Nat.mod_lt _ (by decide)
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · simp only [wit8, imgShiftOf, Cap8Orbit0.imgShift, Nat.testBit_or, Nat.testBit_and,
      hplane_shift a ha 0 (by decide), hplane_shift a ha 1 (by decide),
      hplane_shift b hb 0 (by decide), hplane_shift b hb 1 (by decide),
      hplane_shift c hc 0 (by decide), hplane_shift c hc 1 (by decide)]
    unfold FormBridge.applyRows capIndex
    have h0 : (ptsF3.all fun q => wit8_0.testBit (9 * q.1 + 3 * q.2.1 + q.2.2) ==
        ((decide (q.1 = 0) && decide (q.2.1 = 0) && decide (q.2.2 = 0)) ||
         (decide (q.1 = 0) && decide (q.2.1 = 0) && decide (q.2.2 = 1)) ||
         (decide (q.1 = 0) && decide (q.2.1 = 1) && decide (q.2.2 = 0)) ||
         (decide (q.1 = 0) && decide (q.2.1 = 1) && decide (q.2.2 = 1)) ||
         (decide (q.1 = 1) && decide (q.2.1 = 0) && decide (q.2.2 = 0)) ||
         (decide (q.1 = 1) && decide (q.2.1 = 0) && decide (q.2.2 = 1)) ||
         (decide (q.1 = 1) && decide (q.2.1 = 1) && decide (q.2.2 = 0)) ||
         (decide (q.1 = 1) && decide (q.2.1 = 1) && decide (q.2.2 = 1)))) = true := by decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp h0 (FormBridge.dot a (add3 p u),
      FormBridge.dot b (add3 p u), FormBridge.dot c (add3 p u)) (mem_ptsF3.mpr ⟨hxa, hxb, hxc⟩))
  · simp only [wit8, imgShiftOf, Cap8Orbit1.imgShift, Nat.testBit_or, Nat.testBit_and,
      hplane_shift a ha 0 (by decide), hplane_shift a ha 1 (by decide),
      hplane_shift b hb 0 (by decide), hplane_shift b hb 1 (by decide),
      hplane_shift c hc 0 (by decide), hplane_shift c hc 1 (by decide), hplane_shift c hc 2 (by decide)]
    unfold FormBridge.applyRows capIndex
    have h1 : (ptsF3.all fun q => wit8_1.testBit (9 * q.1 + 3 * q.2.1 + q.2.2) ==
        ((decide (q.1 = 0) && decide (q.2.1 = 0) && decide (q.2.2 = 0)) ||
         (decide (q.1 = 0) && decide (q.2.1 = 0) && decide (q.2.2 = 2)) ||
         (decide (q.1 = 0) && decide (q.2.1 = 1) && decide (q.2.2 = 0)) ||
         (decide (q.1 = 0) && decide (q.2.1 = 1) && decide (q.2.2 = 1)) ||
         (decide (q.1 = 1) && decide (q.2.1 = 0) && decide (q.2.2 = 0)) ||
         (decide (q.1 = 1) && decide (q.2.1 = 0) && decide (q.2.2 = 1)) ||
         (decide (q.1 = 1) && decide (q.2.1 = 1) && decide (q.2.2 = 0)) ||
         (decide (q.1 = 1) && decide (q.2.1 = 1) && decide (q.2.2 = 1)))) = true := by decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp h1 (FormBridge.dot a (add3 p u),
      FormBridge.dot b (add3 p u), FormBridge.dot c (add3 p u)) (mem_ptsF3.mpr ⟨hxa, hxb, hxc⟩))
  · simp only [wit8, imgShiftOf, Cap8Orbit2.imgShift, Nat.testBit_or, Nat.testBit_and,
      hplane_shift a ha 0 (by decide), hplane_shift a ha 1 (by decide),
      hplane_shift b hb 0 (by decide), hplane_shift b hb 1 (by decide), hplane_shift b hb 2 (by decide),
      hplane_shift c hc 0 (by decide), hplane_shift c hc 1 (by decide), hplane_shift c hc 2 (by decide)]
    unfold FormBridge.applyRows capIndex
    have h2 : (ptsF3.all fun q => wit8_2.testBit (9 * q.1 + 3 * q.2.1 + q.2.2) ==
        ((decide (q.1 = 0) && decide (q.2.1 = 0) && decide (q.2.2 = 1)) ||
         (decide (q.1 = 0) && decide (q.2.1 = 0) && decide (q.2.2 = 2)) ||
         (decide (q.1 = 0) && decide (q.2.1 = 1) && decide (q.2.2 = 0)) ||
         (decide (q.1 = 0) && decide (q.2.1 = 2) && decide (q.2.2 = 0)) ||
         (decide (q.1 = 1) && decide (q.2.1 = 0) && decide (q.2.2 = 0)) ||
         (decide (q.1 = 1) && decide (q.2.1 = 0) && decide (q.2.2 = 1)) ||
         (decide (q.1 = 1) && decide (q.2.1 = 1) && decide (q.2.2 = 0)) ||
         (decide (q.1 = 1) && decide (q.2.1 = 1) && decide (q.2.2 = 1)))) = true := by decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp h2 (FormBridge.dot a (add3 p u),
      FormBridge.dot b (add3 p u), FormBridge.dot c (add3 p u)) (mem_ptsF3.mpr ⟨hxa, hxb, hxc⟩))

private theorem rows_cert_wit8 (k : Nat) (hk : k < 3) (A : GL3) :
    ∃ cid < 2340, ∃ u ∈ ptsF3, ∀ p ∈ ptsF3,
      (wit8 k).testBit (capIndex (matMulPt A.M (add3 p u))) = (canon8Mask cid).testBit (capIndex p) := by
  obtain ⟨a, ha, b, hb, c, hc, hrows⟩ := FormBridge.rows_exist A.M
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · have ok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp Cap8Orbit0.validRows a ha) b hb) c hc
    unfold Cap8Orbit0.checkRows at ok
    let j := Cap8Orbit0.hint (capIndex a) (capIndex b) (capIndex c)
    by_cases hj : j < 63180
    · change (if j < 63180 then _ else _) = true at ok
      rw [ite_eq_left hj, beq_iff_eq] at ok
      refine ⟨j % 2340, Nat.mod_lt _ (by decide), FormBridge.pt (j / 2340),
        FormBridge.memPt (by omega), ?_⟩
      intro p hp
      rw [← hrows, wit8_eval_eq 0 (by decide) ha hb hc hp]; simp only [imgShiftOf]; rw [ok]
    · change (if j < 63180 then _ else _) = true at ok
      rw [ite_eq_right hj, decide_eq_true_eq] at ok
      have hlt : j - 63180 < 27 := by omega
      have hz := A.hleft _ (FormBridge.memPt hlt)
      rw [← hrows, ok.2.2, matMulPt_zero] at hz
      have hcon := congrArg capIndex hz
      rw [FormBridge.ptIndex hlt] at hcon
      change 0 = j - 63180 at hcon
      omega
  · have ok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp Cap8Orbit1.validRows a ha) b hb) c hc
    unfold Cap8Orbit1.checkRows at ok
    let j := Cap8Orbit1.hint (capIndex a) (capIndex b) (capIndex c)
    by_cases hj : j < 63180
    · change (if j < 63180 then _ else _) = true at ok
      rw [ite_eq_left hj, beq_iff_eq] at ok
      refine ⟨j % 2340, Nat.mod_lt _ (by decide), FormBridge.pt (j / 2340),
        FormBridge.memPt (by omega), ?_⟩
      intro p hp
      rw [← hrows, wit8_eval_eq 1 (by decide) ha hb hc hp]; simp only [imgShiftOf]; rw [ok]
    · change (if j < 63180 then _ else _) = true at ok
      rw [ite_eq_right hj, decide_eq_true_eq] at ok
      have hlt : j - 63180 < 27 := by omega
      have hz := A.hleft _ (FormBridge.memPt hlt)
      rw [← hrows, ok.2.2, matMulPt_zero] at hz
      have hcon := congrArg capIndex hz
      rw [FormBridge.ptIndex hlt] at hcon
      change 0 = j - 63180 at hcon
      omega
  · have ok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp Cap8Orbit2.validRows a ha) b hb) c hc
    unfold Cap8Orbit2.checkRows at ok
    let j := Cap8Orbit2.hint (capIndex a) (capIndex b) (capIndex c)
    by_cases hj : j < 63180
    · change (if j < 63180 then _ else _) = true at ok
      rw [ite_eq_left hj, beq_iff_eq] at ok
      refine ⟨j % 2340, Nat.mod_lt _ (by decide), FormBridge.pt (j / 2340),
        FormBridge.memPt (by omega), ?_⟩
      intro p hp
      rw [← hrows, wit8_eval_eq 2 (by decide) ha hb hc hp]; simp only [imgShiftOf]; rw [ok]
    · change (if j < 63180 then _ else _) = true at ok
      rw [ite_eq_right hj, decide_eq_true_eq] at ok
      have hlt : j - 63180 < 27 := by omega
      have hz := A.hleft _ (FormBridge.memPt hlt)
      rw [← hrows, ok.2.2, matMulPt_zero] at hz
      have hcon := congrArg capIndex hz
      rw [FormBridge.ptIndex hlt] at hcon
      change 0 = j - 63180 at hcon
      omega

private theorem cap8Mask_lt (idx : Nat) : cap8Mask idx < 134217728 := by
  unfold cap8Mask orRange
  have aux : ∀ l : List Nat,
      orList (fun i => if (canon8Mask (idx % 2340)).testBit i then 1 <<< addIdx i (idx / 2340) else 0) l < 134217728 := by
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

private theorem cap8Mask_bit {cid t p : Nat} (hc : cid < 2340) (_ht : t < 27) (hp : p < 27) :
    (cap8Mask (2340 * t + cid)).testBit p = (canon8Mask cid).testBit (addIdx p (negIdx t)) := by
  unfold cap8Mask orRange
  have hmod : (2340 * t + cid) % 2340 = cid := by omega
  have hdiv : (2340 * t + cid) / 2340 = t := by omega
  rw [hmod, hdiv]
  cases h : (canon8Mask cid).testBit (addIdx p (negIdx t)) with
  | true =>
    apply (orList_testBit _ (List.range 27) p).mpr
    refine ⟨addIdx p (negIdx t), List.mem_range.mpr (addIdx_lt _ _), ?_⟩
    rw [ite_eq_left h, testBit_one_shl]
    have hcan : addIdx (addIdx p (negIdx t)) t = p := by
      rw [addIdx_assoc, addIdx_comm (negIdx t) t, addIdx_neg_self, addIdx_zero_right hp]
    rw [hcan, decide_eq_true rfl]
  | false =>
    cases hb : (orList (fun i => if (canon8Mask cid).testBit i then 1 <<< addIdx i t else 0) (List.range 27)).testBit p with
    | false => rfl
    | true =>
      obtain ⟨i, hi, hib⟩ := (orList_testBit _ (List.range 27) p).mp hb
      have hi' := List.mem_range.mp hi
      split at hib
      · rename_i hbit
        rw [testBit_one_shl, decide_eq_true_eq] at hib
        have heq : i = addIdx p (negIdx t) := by rw [← hib, addIdx_cancel hi' t]
        rw [heq, h] at hbit; cases hbit
      · simp at hib

private theorem capIndex_add3 {p q : Pt3} (hp : p ∈ ptsF3) (hq : q ∈ ptsF3) :
    capIndex (add3 p q) = addIdx (capIndex p) (capIndex q) := by
  have hall : (ptsF3.all fun a => ptsF3.all fun b =>
      decide (capIndex (add3 a b) = addIdx (capIndex a) (capIndex b))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall p hp) q hq)

/-- **COMPLETE 8-CAP CLASSIFICATION:** Every 8-cap in `𝔽₃³` appears in our `63,180`-entry catalogue `cap8Mask`. -/
theorem eight_caps_complete {T : Pt3 → Bool} (hcap : IsCapF3 T) (h8 : countList ptsF3 T = 8) :
    ∃ idx < 63180, capCode T = cap8Mask idx := by
  obtain ⟨k, hk, A, b, haff⟩ := cap8_agl_to_three_witnesses hcap h8
  obtain ⟨cid, hcid, u, hu, hrow⟩ := rows_cert_wit8 k hk A
  let b' := add3 (0, 0, 0) b
  have hb' : b' ∈ ptsF3 := add3_mem _ _
  let s := matMulPt A.inv b'
  have hs : s ∈ ptsF3 := matMulPt_mem _ _
  have offset : matMulPt A.M s = b' := A.hright _ hb'
  let d := sub3 s u
  have hd : d ∈ ptsF3 := sub3_mem _ _
  let t := negIdx (capIndex d)
  have ht : t < 27 := negIdx_lt _
  refine ⟨2340 * t + cid, by omega, ?_⟩
  rw [← FormBridge.code_decode (cap8Mask_lt (2340 * t + cid))]
  apply capCode_eq.mpr
  intro p hp
  have hpIdx : capIndex p < 27 := by obtain ⟨h1, h2, h3⟩ := mem_ptsF3.mp hp; unfold capIndex; omega
  have h1 : T p = (wit8 k).testBit (capIndex (matMulPt A.M (add3 p s))) := by
    have ha : affApply A.M b p = matMulPt A.M (add3 p s) := by
      rw [matMulPt_add, offset]
      unfold affApply b'
      rw [← add3_assoc, add3_zero_right (matMulPt_mem _ _)]
    rw [← affImg_apply A b T p hp, haff _ (affApply_mem _ _ _), ha]
  have hps : add3 p s = add3 (add3 p d) u := by
    rw [add3_assoc]
    have hdu : add3 d u = s := add3_sub3_cancel hs
    rw [hdu]
  rw [h1, hps, hrow _ (add3_mem _ _)]
  change (canon8Mask cid).testBit (capIndex (add3 p d)) = (cap8Mask (2340 * t + cid)).testBit (capIndex p)
  rw [cap8Mask_bit hcid ht hpIdx, capIndex_add3 hp hd]
  have hnt : negIdx t = capIndex d := by
    have hdLt : capIndex d < 27 := by obtain ⟨h1, h2, h3⟩ := mem_ptsF3.mp hd; unfold capIndex; omega
    have hnn : (List.range 27).all (fun x => decide (negIdx (negIdx x) = x)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hnn (capIndex d) (List.mem_range.mpr hdLt))
  rw [hnt]

end TorusReducible.Plane.Closure
