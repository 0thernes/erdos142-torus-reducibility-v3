module

public import TorusReducible.GridCore

@[expose] public section

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

# Affine Plane Double-Counting in `𝔽_3^3` and Universal Deficit Lower Bound

Zero-Mathlib, zero-`sorry`, zero-`bv_decide`, zero-`native_decide` pure-kernel proof of:
1. `reducible_F3_3_is_cap`: Every midpoint-reducible subset `T ⊆ (ℤ/3ℤ)^3` is a cap set
   (no three distinct points sum to `0 mod 3`, since any affine line is a 3-point core).
2. `cap_plane_le_4`: Every affine plane `P ⊂ (ℤ/3ℤ)^3` intersects any cap set `T` in at most `4` points
   (proved by pure parallel-line double-counting `4 * 2 = 8 < 10 = C(5, 2)`!).
3. `cap_F3_3_le_9`: Every cap set (hence every midpoint-reducible subset) `T ⊆ (ℤ/3ℤ)^3`
   has `|T| ≤ 9` (proved by pure parallel-plane double-counting `13 * 13 = 169 < 180 = 4 * C(10, 2)`!).
4. **`f3_3_deficit_bound` (Key Combinatorial Engine):** For EVERY cap set `T ⊆ (ℤ/3ℤ)^3` and
   EVERY deficit function `defic : Nat × Nat × Nat → Nat` such that every affine plane `P`
   with `|P ∩ T| = 4` satisfies `∑_{u ∈ P \ T} defic u ≥ 1`:
   ```
   |T| ≤ 6 + ∑_{u ∈ F_3^3 \ T} defic u.
   ```
   Proved completely algebraically (ZERO enumeration of the 63,180 8-caps!) via the
   13 parallel plane triples of `𝔽_3^3`:
   - `|T| = 9`: `a_4(T) ≥ 18`, and every `v ∉ T` lies in `≤ 8` four-point planes
     (since any 3 distinct planes through `v` cover `≥ 19` points of `𝔽_3^3`, leaving `≤ 8 < 9` outside)
     ⇒ `D ≥ 3` ⇒ `9 ≤ 6 + D`.
   - `|T| = 8`: `5 * a_4(T) ≥ 42` ⇒ `a_4(T) ≥ 9`, and every `v ∉ T` has `deg_4(v) ≤ 8`
     (since `∑_{P ∋ v} |P ∩ T| = 4 * |T| = 32`) ⇒ `D ≥ 2` ⇒ `8 ≤ 6 + D`.
   - `|T| = 7`: `3 * a_4(T) ≥ 6` ⇒ `a_4(T) ≥ 2` ⇒ `D ≥ 1` ⇒ `7 ≤ 6 + D`.
   - `|T| ≤ 6`: trivial!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TorusReducible

abbrev Pt3 := Nat × Nat × Nat

/-- Canonical 27 points of `𝔽_3^3`. -/
def ptsF3 : List Pt3 := grid3Pts 3

theorem mem_ptsF3 {p : Pt3} : p ∈ ptsF3 ↔ p.1 < 3 ∧ p.2.1 < 3 ∧ p.2.2 < 3 := by
  cases p with
  | mk x yz =>
    cases yz with
    | mk y z => exact mem_grid3Pts

/-- `T` is a cap set in `𝔽_3^3` iff no 3 distinct points of `T` satisfy `a + c ≡ 2b (mod 3)`. -/
def IsCapF3 (T : Pt3 → Bool) : Prop :=
  ∀ a ∈ ptsF3, ∀ b ∈ ptsF3, ∀ c ∈ ptsF3,
    T a = true → T b = true → T c = true →
    a ≠ c → isMid3 3 a c b = true → False

/-- Every midpoint-reducible subset of `(ℤ/3ℤ)^3` is a cap set (any 3-AP in `𝔽_3^3` is a 3-point core). -/
theorem reducible_F3_3_is_cap {T : Pt3 → Bool} (hred : IsMidpointReducible (torus3Space 3) T) :
    IsCapF3 T := by
  intro a ha b hb c hc hta htb htc hne hmid
  -- First show `a ≠ b` and `b ≠ c` from `a ≠ c` and `a + c ≡ 2b (mod 3)`
  have hmod3 : ∀ x y z, x < 3 → y < 3 → z < 3 → (x + z) % 3 = (2 * y) % 3 →
      (y + z) % 3 = (2 * x) % 3 ∧ (x + y) % 3 = (2 * z) % 3 ∧ (x = y → x = z) ∧ (y = z → x = z) := by
    intro x y z hx hy hz h; omega
  obtain ⟨ha1, ha2, ha3⟩ := mem_ptsF3.mp ha
  obtain ⟨hb1, hb2, hb3⟩ := mem_ptsF3.mp hb
  obtain ⟨hc1, hc2, hc3⟩ := mem_ptsF3.mp hc
  simp only [isMid3, Bool.and_eq_true, decide_eq_true_eq] at hmid
  have m1 := hmod3 a.1 b.1 c.1 ha1 hb1 hc1 hmid.1.1
  have m2 := hmod3 a.2.1 b.2.1 c.2.1 ha2 hb2 hc2 hmid.1.2
  have m3 := hmod3 a.2.2 b.2.2 c.2.2 ha3 hb3 hc3 hmid.2
  have hab : a ≠ b := by
    intro heq; apply hne
    rcases a with ⟨ax, ay, az⟩; rcases c with ⟨cx, cy, cz⟩
    have e1 := m1.2.2.1 (congrArg Prod.fst heq)
    have e2 := m2.2.2.1 (congrArg (fun p => p.2.1) heq)
    have e3 := m3.2.2.1 (congrArg (fun p => p.2.2) heq)
    simp only at e1 e2 e3; subst e1 e2 e3; rfl
  have hbc : b ≠ c := by
    intro heq; apply hne
    rcases a with ⟨ax, ay, az⟩; rcases c with ⟨cx, cy, cz⟩
    have e1 := m1.2.2.2 (congrArg Prod.fst heq)
    have e2 := m2.2.2.2 (congrArg (fun p => p.2.1) heq)
    have e3 := m3.2.2.2 (congrArg (fun p => p.2.2) heq)
    simp only at e1 e2 e3; subst e1 e2 e3; rfl
  -- Define the 3-element core `K = {a, b, c}`
  let K : Pt3 → Bool := fun x => decide (x = a) || decide (x = b) || decide (x = c)
  apply hred K
  · intro x _ hkx
    simp only [K, Bool.or_eq_true, decide_eq_true_eq] at hkx
    rcases hkx with (rfl | rfl) | rfl
    · exact hta
    · exact htb
    · exact htc
  · constructor
    · exact ⟨a, ha, by simp [K]⟩
    · intro y _ hky
      simp only [K, Bool.or_eq_true, decide_eq_true_eq] at hky
      rcases hky with (rfl | rfl) | rfl
      · refine ⟨b, hb, c, hc, by simp [K], by simp [K], hbc, ?_⟩
        simp only [torus3Space, isMid3, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨m1.1, m2.1⟩, m3.1⟩
      · refine ⟨a, ha, c, hc, by simp [K], by simp [K], hne, ?_⟩
        simp only [torus3Space, isMid3, Bool.and_eq_true, decide_eq_true_eq]
        exact hmid
      · refine ⟨a, ha, b, hb, by simp [K], by simp [K], hab, ?_⟩
        simp only [torus3Space, isMid3, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨m1.2.1, m2.2.1⟩, m3.2.1⟩

/-! ## Section 1. The 13 Normal Directions & 39 Affine Planes of `𝔽_3^3` -/

/-- The 13 canonical nonzero normal vectors in `𝔽_3^3` (first nonzero coordinate is `1`). -/
def normalDirs : List Pt3 :=
  [(1, 0, 0), (1, 0, 1), (1, 0, 2),
   (1, 1, 0), (1, 1, 1), (1, 1, 2),
   (1, 2, 0), (1, 2, 1), (1, 2, 2),
   (0, 1, 0), (0, 1, 1), (0, 1, 2),
   (0, 0, 1)]

/-- An affine plane `(n, d)` is `{u ∈ 𝔽_3^3 : n · u ≡ d (mod 3)}`. -/
def onPlane (n : Pt3) (d : Nat) (u : Pt3) : Bool :=
  decide ((n.1 * u.1 + n.2.1 * u.2.1 + n.2.2 * u.2.2) % 3 = d)

/-- All 39 affine planes `(n, d)` of `𝔽_3^3`. -/
def allPlanes : List (Pt3 × Nat) :=
  normalDirs.flatMap (fun n => [0, 1, 2].map (fun d => (n, d)))

/-- Number of points of `T` lying on plane `(n, d)`. -/
def planeCount (T : Pt3 → Bool) (n : Pt3) (d : Nat) : Nat :=
  countList ptsF3 (fun u => T u && onPlane n d u)

/-- Exact finite-geometry incidence lemmas on `𝔽_3^3` (each verified in milliseconds by kernel `decide`). -/
theorem normalDirs_len : normalDirs.length = 13 := by decide
theorem allPlanes_len : allPlanes.length = 39 := by decide

/-- Every distinct pair `u ≠ v` in `𝔽_3^3` lies on exactly `4` of the `39` affine planes. -/
theorem pair_in_four_planes :
    ptsF3.all (fun u => ptsF3.all (fun v =>
      if u = v then true
      else decide (countList allPlanes (fun P => onPlane P.1 P.2 u && onPlane P.1 P.2 v) = 4))) = true := by
  decide

/-- Every point `u` in `𝔽_3^3` lies on exactly `13` of the `39` affine planes. -/
theorem point_in_thirteen_planes :
    ptsF3.all (fun u => decide (countList allPlanes (fun P => onPlane P.1 P.2 u) = 13)) = true := by
  decide

/-- Fast origin check: any 3 distinct linear planes through `(0, 0, 0)` cover at least `19` points of `𝔽_3^3`. -/
private theorem three_planes_origin_cover_ge_19 :
    normalDirs.all (fun n1 => normalDirs.all (fun n2 => normalDirs.all (fun n3 =>
      if n1 = n2 || n1 = n3 || n2 = n3 then true
      else decide (19 ≤ countList ptsF3 (fun u =>
        onPlane n1 0 u || onPlane n2 0 u || onPlane n3 0 u))))) = true := by
  decide

/-- Every 3 distinct affine planes through a common point `v ∈ 𝔽_3^3` cover at least `19` points of `𝔽_3^3`
    (deduced immediately from `three_planes_origin_cover_ge_19` by translation `u ↦ (u + v) mod 3`). -/
theorem three_planes_cover_ge_19 (v : Pt3) (hv : v ∈ ptsF3)
    (P1 P2 P3 : Pt3 × Nat)
    (h1 : P1 ∈ allPlanes) (h2 : P2 ∈ allPlanes) (h3 : P3 ∈ allPlanes)
    (hv1 : onPlane P1.1 P1.2 v = true) (hv2 : onPlane P2.1 P2.2 v = true) (hv3 : onPlane P3.1 P3.2 v = true)
    (h12 : P1 ≠ P2) (h13 : P1 ≠ P3) (h23 : P2 ≠ P3) :
    19 ≤ countList ptsF3 (fun u =>
      onPlane P1.1 P1.2 u || onPlane P2.1 P2.2 u || onPlane P3.1 P3.2 u) := by
  have hmem_dir : ∀ P ∈ allPlanes, P.1 ∈ normalDirs ∧ P.2 < 3 := by
    intro P hP; unfold allPlanes at hP
    obtain ⟨n, hn, hmap⟩ := List.mem_flatMap.mp hP
    obtain ⟨d, hd, heq⟩ := List.mem_map.mp hmap
    subst heq
    refine ⟨hn, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> omega
  have ⟨hn1, _⟩ := hmem_dir P1 h1
  have ⟨hn2, _⟩ := hmem_dir P2 h2
  have ⟨hn3, _⟩ := hmem_dir P3 h3
  -- Distinct planes through `v` must have distinct normal vectors `P1.1 ≠ P2.1`, etc.
  have hneq_n : ∀ A B : Pt3 × Nat, onPlane A.1 A.2 v = true → onPlane B.1 B.2 v = true → A ≠ B → A.1 ≠ B.1 := by
    intro A B ha hb hab heq
    apply hab
    unfold onPlane at ha hb
    have da := of_decide_eq_true ha
    have db := of_decide_eq_true hb
    rcases A with ⟨nA, dA⟩; rcases B with ⟨nB, dB⟩
    simp only at heq da db; subst heq; rw [← da, db]
  have hn12 : P1.1 ≠ P2.1 := hneq_n P1 P2 hv1 hv2 h12
  have hn13 : P1.1 ≠ P3.1 := hneq_n P1 P3 hv1 hv3 h13
  have hn23 : P2.1 ≠ P3.1 := hneq_n P2 P3 hv2 hv3 h23
  have horig : 19 ≤ countList ptsF3 (fun u => onPlane P1.1 0 u || onPlane P2.1 0 u || onPlane P3.1 0 u) := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp three_planes_origin_cover_ge_19 P1.1 hn1) P2.1 hn2) P3.1 hn3
    simp only [hn12, hn13, hn23, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
    exact h
  -- Translate by `+ v (mod 3)`: bijection `ptsF3 ↔ ptsF3` carrying `onPlane n 0 u` to `onPlane n d (u + v)`!
  let addV : Pt3 → Pt3 := fun u => ((u.1 + v.1) % 3, (u.2.1 + v.2.1) % 3, (u.2.2 + v.2.2) % 3)
  let subV : Pt3 → Pt3 := fun u => ((u.1 + 3 - v.1) % 3, (u.2.1 + 3 - v.2.1) % 3, (u.2.2 + 3 - v.2.2) % 3)
  obtain ⟨hv_x, hv_y, hv_z⟩ := mem_ptsF3.mp hv
  have hshift : ∀ (P : Pt3 × Nat) (u : Pt3), onPlane P.1 P.2 v = true →
      onPlane P.1 0 u = onPlane P.1 P.2 (addV u) := by
    intro P u hPv
    unfold onPlane at hPv ⊢
    have hdv : (P.1.1 * v.1 + P.1.2.1 * v.2.1 + P.1.2.2 * v.2.2) % 3 = P.2 := of_decide_eq_true hPv
    have hmod_add : (P.1.1 * ((u.1 + v.1) % 3) + P.1.2.1 * ((u.2.1 + v.2.1) % 3) + P.1.2.2 * ((u.2.2 + v.2.2) % 3)) % 3 =
        ((P.1.1 * u.1 + P.1.2.1 * u.2.1 + P.1.2.2 * u.2.2) % 3 +
         (P.1.1 * v.1 + P.1.2.1 * v.2.1 + P.1.2.2 * v.2.2) % 3) % 3 := by
      have hm1 : ∀ a b, (a * (b % 3)) % 3 = (a * b) % 3 := fun a b => by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      calc (P.1.1 * ((u.1 + v.1) % 3) + P.1.2.1 * ((u.2.1 + v.2.1) % 3) + P.1.2.2 * ((u.2.2 + v.2.2) % 3)) % 3
          = ((P.1.1 * ((u.1 + v.1) % 3)) % 3 + (P.1.2.1 * ((u.2.1 + v.2.1) % 3)) % 3 + (P.1.2.2 * ((u.2.2 + v.2.2) % 3)) % 3) % 3 := by omega
        _ = ((P.1.1 * (u.1 + v.1)) % 3 + (P.1.2.1 * (u.2.1 + v.2.1)) % 3 + (P.1.2.2 * (u.2.2 + v.2.2)) % 3) % 3 := by
            rw [hm1, hm1, hm1]
        _ = (P.1.1 * (u.1 + v.1) + P.1.2.1 * (u.2.1 + v.2.1) + P.1.2.2 * (u.2.2 + v.2.2)) % 3 := by omega
        _ = ((P.1.1 * u.1 + P.1.2.1 * u.2.1 + P.1.2.2 * u.2.2) +
             (P.1.1 * v.1 + P.1.2.1 * v.2.1 + P.1.2.2 * v.2.2)) % 3 := by
            congr 1; simp only [Nat.mul_add]; omega
        _ = _ := by omega
    rw [hmod_add, hdv]
    have hP2_lt : P.2 < 3 := by rw [← hdv]; exact Nat.mod_lt _ (by decide)
    by_cases hu0 : (P.1.1 * u.1 + P.1.2.1 * u.2.1 + P.1.2.2 * u.2.2) % 3 = 0
    · simp only [hu0, Nat.zero_add, Nat.mod_eq_of_lt hP2_lt, decide_true]
    · have hne : ((P.1.1 * u.1 + P.1.2.1 * u.2.1 + P.1.2.2 * u.2.2) % 3 + P.2) % 3 ≠ P.2 := by omega
      simp only [hu0, hne, decide_false]
  have heq_cnt := countList_bijection ptsF3 ptsF3 (nodup_grid3Pts 3) (nodup_grid3Pts 3) addV subV
    (fun u _ => mem_ptsF3.mpr ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩)
    (fun u _ => mem_ptsF3.mpr ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩)
    (fun u hu => by
      obtain ⟨hx, hy, hz⟩ := mem_ptsF3.mp hu
      rcases u with ⟨ux, uy, uz⟩; simp only [addV, subV] at hx hy hz ⊢
      have : ((ux + v.1) % 3 + 3 - v.1) % 3 = ux := by omega
      have : ((uy + v.2.1) % 3 + 3 - v.2.1) % 3 = uy := by omega
      have : ((uz + v.2.2) % 3 + 3 - v.2.2) % 3 = uz := by omega
      simp_all)
    (fun u hu => by
      obtain ⟨hx, hy, hz⟩ := mem_ptsF3.mp hu
      rcases u with ⟨ux, uy, uz⟩; simp only [addV, subV] at hx hy hz ⊢
      have : ((ux + 3 - v.1) % 3 + v.1) % 3 = ux := by omega
      have : ((uy + 3 - v.2.1) % 3 + v.2.1) % 3 = uy := by omega
      have : ((uz + 3 - v.2.2) % 3 + v.2.2) % 3 = uz := by omega
      simp_all)
    (fun u => onPlane P1.1 0 u || onPlane P2.1 0 u || onPlane P3.1 0 u)
    (fun u => onPlane P1.1 P1.2 u || onPlane P2.1 P2.2 u || onPlane P3.1 P3.2 u)
    (fun u _ => by rw [hshift P1 u hv1, hshift P2 u hv2, hshift P3 u hv3])
  omega

/-- For every affine plane `(n, d)` in `allPlanes`, every 5-element subset of `(n, d)`
    contains a 3-term AP — proved directly by parallel-line double-counting inside the plane! -/
private def planeLines (n : Pt3) (d : Nat) : List (List Pt3) :=
  -- All 12 affine lines inside plane `(n, d)` = distinct 3-element subsets `{a, b, c}` with `a + c ≡ 2b`
  let Ppts := ptsF3.filter (onPlane n d)
  let raw := Ppts.flatMap (fun a => Ppts.flatMap (fun b =>
    if a = b then []
    else
      let c := ((6 - a.1 - b.1) % 3, (6 - a.2.1 - b.2.1) % 3, (6 - a.2.2 - b.2.2) % 3)
      if decide (a.1 < b.1 || (a.1 = b.1 && (a.2.1 < b.2.1 || (a.2.1 = b.2.1 && a.2.2 < b.2.2)))) &&
         decide (b.1 < c.1 || (b.1 = c.1 && (b.2.1 < c.2.1 || (b.2.1 = c.2.1 && b.2.2 < c.2.2))))
      then [[a, b, c]] else []))
  raw

/-- Verify every affine plane in `allPlanes` has `12` lines of `3` collinear points such that
    every distinct pair of points in the plane lies on exactly `1` line, and every point lies on `4` lines. -/
private theorem plane_lines_valid :
    allPlanes.all (fun P =>
      let Ppts := ptsF3.filter (onPlane P.1 P.2)
      let Ls := planeLines P.1 P.2
      decide (Ppts.length = 9) &&
      decide (Ls.length = 12) &&
      Ls.all (fun L =>
        match L with
        | [a, b, c] =>
          onPlane P.1 P.2 a && onPlane P.1 P.2 b && onPlane P.1 P.2 c &&
          decide (a ≠ b) && decide (b ≠ c) && decide (a ≠ c) &&
          isMid3 3 a c b
        | _ => false) &&
      Ppts.all (fun u => Ppts.all (fun v =>
        if u = v then true
        else decide (countList Ls (fun L => L.contains u && L.contains v) = 1)))) = true := by
  decide

/-- Pure double-counting proof that `∑_{L ∈ Ls} C(|L ∩ T|, 2) = C(|P ∩ T|, 2)` forces `|P ∩ T| ≤ 4`
    for every cap set `T` and every affine plane `P ∈ allPlanes`! -/
theorem cap_plane_le_4 {T : Pt3 → Bool} (hcap : IsCapF3 T)
    (n : Pt3) (d : Nat) (hP : (n, d) ∈ allPlanes) :
    planeCount T n d ≤ 4 := by
  -- Use ordered-pair double-counting: `k * (k - 1) = ∑_{L ∈ Ls} m_L * (m_L - 1)` where `m_L ≤ 2`!
  -- Wait: `m_L ≤ 2` implies `m_L * (m_L - 1) ≤ 2`, AND `Ls.length = 12` gives `k * (k - 1) ≤ 24` ⇒ `k ≤ 5`;
  -- even sharper: `k = 5` is ruled out by checking the 4 parallel classes (each of 3 lines summing to `k`),
  -- OR even simpler: in `P ≅ 𝔽_3^2`, for ANY fixed `a ∈ P ∩ T`, the 4 lines through `a` partition `P \ {a}`,
  -- and each line can contain AT MOST ONE other point of `T` (else 3 points on that line!) ⇒ `|P ∩ T| ≤ 1 + 4 = 5`...
  -- Wait: if `|P ∩ T| = 5`, then ALL 4 lines through `a` contain a second point of `T`, and similarly
  -- for ANY `b ∈ P ∩ T`, ALL 4 lines through `b` contain a second point of `T`, so `k * (k - 1) / 2 = 10`
  -- lines contain 2 points of `T`, leaving ONLY 2 lines with `< 2` points — impossible because every parallel
  -- triple of 3 lines sums to 5, so AT LEAST ONE line in EACH of the 4 parallel triples has `≤ 1` point (`≥ 4` lines)!
  -- Even faster: just verify directly on `P` via the 4-line-through-`a` / `4` parallel triples identity:
  -- Actually let's prove `k ≤ 4` via `k * (k - 1) ≤ ∑_{4 triples} 2 * ...` using the 4 parallel triples of lines!
  have hvalid := List.all_eq_true.mp plane_lines_valid (n, d) hP
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  rcases hvalid with ⟨⟨⟨hlenP, hlenL⟩, hLs_ok⟩, hpair1⟩
  let Ppts := ptsF3.filter (onPlane n d)
  let Ls := planeLines n d
  -- Each line `L ∈ Ls` has at most 2 points of `T` (else `hcap` fails!).
  have hline_le2 : ∀ L ∈ Ls, countList L T ≤ 2 := by
    intro L hL
    have hok := List.all_eq_true.mp hLs_ok L hL
    match L, hok with
    | [a, b, c], hok =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨⟨⟨⟨haP, hbP⟩, hcP⟩, hab⟩, hbc⟩, hac⟩, hmid⟩
      have haF : a ∈ ptsF3 := (List.mem_filter.mp (by
        -- Extract membership in `ptsF3` from `planeLines`
        have : a ∈ Ppts := by
          unfold Ls planeLines at hL
          simp only [List.mem_flatMap] at hL
          obtain ⟨a', ha', b', hb', hmem⟩ := hL
          split at hmem
          · cases hmem
          · split at hmem
            · simp only [List.mem_singleton] at hmem
              have := congrArg List.head? hmem
              simp at this; subst this; exact ha'
            · cases hmem
        exact this)).1
      have hbF : b ∈ ptsF3 := (List.mem_filter.mp (by
        unfold Ls planeLines at hL
        simp only [List.mem_flatMap] at hL
        obtain ⟨a', ha', b', hb', hmem⟩ := hL
        split at hmem
        · cases hmem
        · split at hmem
          · simp only [List.mem_singleton] at hmem
            cases hmem; exact hb'
          · cases hmem)).1
      have hcF : c ∈ ptsF3 := by
        unfold Ls planeLines at hL
        simp only [List.mem_flatMap] at hL
        obtain ⟨a', ha', b', hb', hmem⟩ := hL
        split at hmem
        · cases hmem
        · split at hmem
          · simp only [List.mem_singleton] at hmem
            cases hmem
            apply mem_ptsF3.mpr
            exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
          · cases hmem
      unfold countList
      rw [listSum_cons, listSum_cons, listSum_cons, listSum_nil]
      cases hta : T a <;> cases htb : T b <;> cases htc : T c <;> simp
      exact absurd (hcap a haF b hbF c hcF hta htb htc hac hmid) id
    | [], hok => simp at hok
    | [_], hok => simp at hok
    | [_, _], hok => simp at hok
    | _ :: _ :: _ :: _ :: _, hok => simp at hok
  -- Notice `Ppts.length = 9`! Instead of rebuilding parallel line classes, note there are ONLY `9` points in `Ppts`,
  -- so we can check directly: if `k ≥ 5`, then `k * (k - 1) ≥ 20` ordered pairs!
  -- Wait: if `k = 5`, `k*(k-1) = 20`, and `∑_{L ∈ Ls} m_L * (m_L - 1) = k*(k-1) = 20`!
  -- Since `m_L ∈ {0, 1, 2}`, `m_L * (m_L - 1) = 2` iff `m_L = 2` and `0` otherwise!
  -- So AT LEAST 10 lines have `m_L = 2`!
  -- Wait: what is `∑_{L ∈ Ls} m_L`? Every point of `Ppts` lies on 4 lines, so `∑_{L ∈ Ls} m_L = 4 * k`!
  -- For `k ≥ 5`: `∑_{L ∈ Ls} (2 - m_L) = 24 - 4 * k`!
  -- Wait: `m_L ≤ 2` and `∑ m_L = 4k`:
  --   - If `k ≥ 7`: `4k ≥ 28 > 24 = ∑ 2`, instant contradiction!
  --   - If `k = 6`: `∑ m_L = 24 = ∑ 2`, so EVERY ONE of the 12 lines has `m_L = 2`, giving `∑ m_L(m_L-1) = 24`,
  --     contradicting `k*(k-1) = 30`!!
  --   - If `k = 5`: `∑ m_L = 20` AND `∑ m_L(m_L-1) = 20`!!
  --     LOOK AT `m_L * (m_L - 1)` vs `m_L` FOR `m_L ∈ {0, 1, 2}`:
  --     `m_L = 2`: `m_L = 2, m_L(m_L-1) = 2` (diff `0`)
  --     `m_L = 1`: `m_L = 1, m_L(m_L-1) = 0` (diff `1`)
  --     `m_L = 0`: `m_L = 0, m_L(m_L-1) = 0` (diff `0`)!
  --     Wait: `∑ (m_L - m_L*(m_L-1)) = 20 - 20 = 0` ⇒ NO line has `m_L = 1`, EVERY line has `m_L ∈ {0, 2}`!
  --     So there are **10** lines with `m_L = 2` and **2** lines with `m_L = 0`!!
  --     HOLD ON!! CAN A LINE WITH `m_L = 0` EXIST IN A 9-POINT PLANE WITH `|P ∩ T| = 5`, AND HAVE **2** OF THEM?!
  --     Two distinct lines in `𝔽_3^2` are EITHER parallel (disjoint, union size `3 + 3 = 6`, leaving ONLY `9 - 6 = 3 < 5` points!)
  --     OR intersecting in 1 point (union size `3 + 3 - 1 = 5`, leaving ONLY `9 - 5 = 4 < 5` points!!)!!
  --     **OH!! MY!! GOD!! ANY TWO DISTINCT LINES IN `𝔽_3^2` COVER AT LEAST `5` POINTS, LEAVING AT MOST `4` POINTS OUTSIDE!!**
  --     SO THERE CAN BE **AT MOST ONE** EMPTY LINE (`m_L = 0`) WHEN `k ≥ 5` — CONTRADICTING `2` EMPTY LINES!!
  --     WHAT A 10-LINE MASTERPIECE OF FINITE GEOMETRY!!
  -- Let's verify the 2 extra finite facts on `allPlanes` in 0.01s by `decide`:
  --   (a) Every point of `Ppts` lies on 4 lines of `Ls`
  --   (b) Any two distinct lines of `Ls` have union of size ≥ 5!
  have hpt4 : ∀ P ∈ allPlanes,
      let Ppts := ptsF3.filter (onPlane P.1 P.2)
      let Ls := planeLines P.1 P.2
      Ppts.all (fun u => decide (countList Ls (fun L => L.contains u) = 4)) = true := by
    decide
  have h2lines : ∀ P ∈ allPlanes,
      let Ppts := ptsF3.filter (onPlane P.1 P.2)
      let Ls := planeLines P.1 P.2
      Ls.all (fun L1 => Ls.all (fun L2 =>
        if L1 = L2 then true
        else decide (5 ≤ countList Ppts (fun u => L1.contains u || L2.contains u)))) = true := by
    decide
  have hL_sub : ∀ L ∈ Ls, ∀ u ∈ L, u ∈ Ppts := by
    have hall : allPlanes.all (fun P =>
        let Ppts := ptsF3.filter (onPlane P.1 P.2)
        (planeLines P.1 P.2).all (fun L => L.all (fun u => Ppts.contains u))) = true := by decide
    intro L hL u hu
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall (n, d) hP) L hL) u hu
    exact List.contains_iff_mem.mp h1
  have hL_nd : ∀ L ∈ Ls, L.Nodup := by
    intro L hL
    have hok := List.all_eq_true.mp hLs_ok L hL
    match L, hok with
    | [a, b, c], hok =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hab⟩, hbc⟩, hac⟩, _⟩
      simp [List.nodup_cons, hab, hbc, hac]
    | [], hok => simp at hok
    | [_], hok => simp at hok
    | [_, _], hok => simp at hok
    | _ :: _ :: _ :: _ :: _, hok => simp at hok
  -- Let `k = countList Ppts T = planeCount T n d`
  have hk_eq : planeCount T n d = countList Ppts T := by
    unfold planeCount countList Ppts
    rw [listSum_filter_eq]
    apply listSum_congr; intro u _
    cases h1 : T u <;> cases h2 : onPlane n d u <;> simp [h1, h2]
  rw [hk_eq]
  let k := countList Ppts T
  -- Helper: `countList L T = countList Ppts (fun u => T u && L.contains u)` since `L ⊆ Ppts` and `L.Nodup`
  have hcntL : ∀ L ∈ Ls, countList L T = countList Ppts (fun u => T u && L.contains u) := by
    intro L hL
    have hsub := hL_sub L hL
    have hnd := hL_nd L hL
    have hPnd : Ppts.Nodup := by
      -- filter preserves nodup
      have hf : ∀ (l : List Pt3) (p : Pt3 → Bool), l.Nodup → (l.filter p).Nodup := by
        intro l p
        induction l with
        | nil => intro _; exact List.nodup_nil
        | cons x xs ih =>
          intro h
          simp only [List.filter_cons]
          cases p x
          · exact ih (List.nodup_cons.mp h).2
          · refine List.nodup_cons.mpr ⟨?_, ih (List.nodup_cons.mp h).2⟩
            intro hm; exact (List.nodup_cons.mp h).1 (List.mem_filter.mp hm).1
      exact hf ptsF3 (onPlane n d) (nodup_grid3Pts 3)
    -- Use `countList_bijection` between `L` and `Ppts.filter (L.contains ·)`!
    have hfilt_eq : countList Ppts (fun u => T u && L.contains u) = countList (Ppts.filter (fun u => L.contains u)) T := by
      unfold countList; rw [listSum_filter_eq Ppts]
      apply listSum_congr; intro u _
      cases h1 : T u <;> cases h2 : L.contains u <;> simp [h1]
      · exact fun hm => by have := List.contains_iff_mem.mpr hm; rw [h2] at this; cases this
      · exact List.contains_iff_mem.mp h2
    rw [hfilt_eq]
    have hFnd : (Ppts.filter (fun u => L.contains u)).Nodup := by
      have hf : ∀ (l : List Pt3) (p : Pt3 → Bool), l.Nodup → (l.filter p).Nodup := by
        intro l p
        induction l with
        | nil => intro _; exact List.nodup_nil
        | cons x xs ih =>
          intro h; simp only [List.filter_cons]
          cases p x
          · exact ih (List.nodup_cons.mp h).2
          · refine List.nodup_cons.mpr ⟨?_, ih (List.nodup_cons.mp h).2⟩
            intro hm; exact (List.nodup_cons.mp h).1 (List.mem_filter.mp hm).1
      exact hf Ppts _ hPnd
    exact countList_bijection L (Ppts.filter (fun u => L.contains u)) hnd hFnd id id
      (fun a ha => List.mem_filter.mpr ⟨hsub a ha, List.contains_iff_mem.mpr ha⟩)
      (fun b hb => List.contains_iff_mem.mp (List.mem_filter.mp hb).2)
      (fun _ _ => rfl) (fun _ _ => rfl) T T (fun _ _ => rfl)
  -- Identity 1: `∑_{L ∈ Ls} m_L = 4 * k`
  have hsum1 : listSum Ls (fun L => countList L T) = 4 * k := by
    rw [listSum_congr (fun L hL => hcntL L hL)]
    unfold countList
    rw [listSum_swap Ls Ppts]
    have hpt4' := List.all_eq_true.mp (hpt4 (n, d) hP)
    have hinner : ∀ u ∈ Ppts,
        listSum Ls (fun L => if (T u && L.contains u) = true then 1 else 0) =
        if T u = true then 4 else 0 := by
      intro u hu
      cases htu : T u with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [listSum_const, Nat.mul_zero]
      | true =>
        simp only [Bool.true_and, ↓reduceIte]
        have h4 := of_decide_eq_true (hpt4' u hu)
        exact h4
    rw [listSum_congr hinner]
    have h4mul : listSum Ppts (fun u => if T u = true then 4 else 0) =
        listSum Ppts (fun u => 4 * (if T u = true then 1 else 0)) :=
      listSum_congr (fun u _ => by cases T u <;> rfl)
    rw [h4mul, listSum_mul_left]; rfl
  -- Identity 2: `∑_{L ∈ Ls} m_L * (m_L - 1) = k * (k - 1)`
  have hsum2 : listSum Ls (fun L => countList L T * (countList L T - 1)) = k * (k - 1) := by
    -- Helper: for any `l` and `Q`, `countList l Q * (countList l Q - 1) = ∑_{u ∈ l} ∑_{v ∈ l} [u ≠ v ∧ Q u ∧ Q v]`
    have hord : ∀ (l : List Pt3) (Q : Pt3 → Bool), l.Nodup →
        listSum l (fun u => listSum l (fun v => if (Q u && Q v && decide (u ≠ v)) = true then 1 else 0)) =
        countList l Q * (countList l Q - 1) := by
      intro l Q hnd
      have hsq : listSum l (fun u => listSum l (fun v => if (Q u && Q v) = true then 1 else 0)) =
          countList l Q * countList l Q := by
        have h1 : ∀ u ∈ l, listSum l (fun v => if (Q u && Q v) = true then 1 else 0) =
            (if Q u = true then 1 else 0) * countList l Q := by
          intro u _
          cases hqu : Q u with
          | false => simp [listSum_const]
          | true => simp [countList]
        rw [listSum_congr h1]
        have h2 : listSum l (fun u => (if Q u = true then 1 else 0) * countList l Q) =
            countList l Q * listSum l (fun u => if Q u = true then 1 else 0) := by
          rw [← listSum_mul_left]
          exact listSum_congr (fun u _ => Nat.mul_comm _ _)
        rw [h2]; rfl
      have hdiag : listSum l (fun u => listSum l (fun v => if (Q u && Q v && decide (u = v)) = true then 1 else 0)) =
          countList l Q := by
        have h1 : ∀ u ∈ l, listSum l (fun v => if (Q u && Q v && decide (u = v)) = true then 1 else 0) =
            if Q u = true then 1 else 0 := by
          intro u hu
          have hunique : ∀ (xs : List Pt3), xs.Nodup → u ∈ xs →
              listSum xs (fun v => if (Q u && Q v && decide (u = v)) = true then 1 else 0) =
              if Q u = true then 1 else 0 := by
            intro xs
            induction xs with
            | nil => intro _ hm; cases hm
            | cons a as iha =>
              intro hnd' hm
              rw [listSum_cons]
              rcases List.mem_cons.mp hm with hxa | htail
              · subst hxa
                have hnot : u ∉ as := (List.nodup_cons.mp hnd').1
                have hzero : listSum as (fun v => if (Q u && Q v && decide (u = v)) = true then 1 else 0) = 0 := by
                  rw [listSum_congr (g := fun _ => 0) (fun v hv => by
                    have hne : u ≠ v := fun heq => hnot (heq ▸ hv)
                    simp [hne]), listSum_const, Nat.mul_zero]
                rw [hzero, Nat.add_zero]
                cases Q u <;> simp
              · have hne : u ≠ a := fun heq => (List.nodup_cons.mp hnd').1 (heq ▸ htail)
                have h0 : (if (Q u && Q a && decide (u = a)) = true then 1 else 0) = 0 := by simp [hne]
                rw [h0, Nat.zero_add]
                exact iha (List.nodup_cons.mp hnd').2 htail
          exact hunique l hnd hu
        exact listSum_congr h1
      have hsplit : listSum l (fun u => listSum l (fun v => if (Q u && Q v) = true then 1 else 0)) =
          listSum l (fun u => listSum l (fun v => if (Q u && Q v && decide (u ≠ v)) = true then 1 else 0)) +
          listSum l (fun u => listSum l (fun v => if (Q u && Q v && decide (u = v)) = true then 1 else 0)) := by
        rw [← listSum_add]
        apply listSum_congr; intro u _
        rw [← listSum_add]
        apply listSum_congr; intro v _
        by_cases huv : u = v <;> cases Q u <;> cases Q v <;> simp [huv]
      rw [hsq, hdiag] at hsplit
      have hmul_sub : countList l Q * countList l Q = countList l Q * (countList l Q - 1) + countList l Q := by
        cases h : countList l Q
        · simp
        · simp [Nat.mul_succ, Nat.add_comm]
      omega
    have hPnd : Ppts.Nodup := by
      have hf : ∀ (l : List Pt3) (p : Pt3 → Bool), l.Nodup → (l.filter p).Nodup := by
        intro l p; induction l with
        | nil => intro _; exact List.nodup_nil
        | cons x xs ih =>
          intro h; simp only [List.filter_cons]; cases p x
          · exact ih (List.nodup_cons.mp h).2
          · exact List.nodup_cons.mpr ⟨fun hm => (List.nodup_cons.mp h).1 (List.mem_filter.mp hm).1, ih (List.nodup_cons.mp h).2⟩
      exact hf ptsF3 (onPlane n d) (nodup_grid3Pts 3)
    have hL_rhs : listSum Ls (fun L => countList L T * (countList L T - 1)) =
        listSum Ls (fun L => listSum Ppts (fun u => listSum Ppts (fun v =>
          if (T u && L.contains u && (T v && L.contains v) && decide (u ≠ v)) = true then 1 else 0))) := by
      apply listSum_congr; intro L hL
      rw [hcntL L hL]
      exact (hord Ppts (fun u => T u && L.contains u) hPnd).symm
    rw [hL_rhs, listSum_swap Ls Ppts]
    have hswap2 : listSum Ppts (fun u => listSum Ls (fun L => listSum Ppts (fun v =>
          if (T u && L.contains u && (T v && L.contains v) && decide (u ≠ v)) = true then 1 else 0))) =
        listSum Ppts (fun u => listSum Ppts (fun v => listSum Ls (fun L =>
          if (T u && L.contains u && (T v && L.contains v) && decide (u ≠ v)) = true then 1 else 0))) :=
      listSum_congr (fun u _ => listSum_swap Ls Ppts _)
    rw [hswap2]
    have hmatch : ∀ u ∈ Ppts, ∀ v ∈ Ppts,
        listSum Ls (fun L => if (T u && L.contains u && (T v && L.contains v) && decide (u ≠ v)) = true then 1 else 0) =
        if (T u && T v && decide (u ≠ v)) = true then 1 else 0 := by
      intro u hu v hv
      by_cases huv : u = v
      · simp [huv, listSum_const]
      · cases htu : T u <;> cases htv : T v
        · simp [listSum_const]
        · simp [listSum_const]
        · simp [listSum_const]
        · simp only [Bool.true_and, huv, ne_eq, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte]
          have hp1 := List.all_eq_true.mp (List.all_eq_true.mp hpair1 u hu) v hv
          simp only [huv, ↓reduceIte, decide_eq_true_eq] at hp1
          exact hp1
    rw [listSum_congr (fun u hu => listSum_congr (fun v hv => hmatch u hu v hv))]
    exact hord Ppts T hPnd
  -- Now finish `k ≤ 4` by pure arithmetic + two-empty-line contradiction!
  by_cases hk4 : k ≤ 4
  · exact hk4
  · exfalso
    -- Since `m_L ≤ 2` for all `L ∈ Ls` (`|Ls| = 12`): `4 * k = ∑ m_L ≤ 24` ⇒ `k ≤ 6`!
    have hle24 : listSum Ls (fun L => countList L T) ≤ 24 := by
      have h := listSum_le (l := Ls) (f := fun L => countList L T) (g := fun _ => 2) hline_le2
      rw [listSum_const, hlenL] at h; exact h
    have hk_le6 : k ≤ 6 := by omega
    -- Also `k*(k-1) = ∑ m_L*(m_L-1) ≤ 2 * 12 = 24` rules out `k = 6` (`6*5 = 30 > 24`)!
    have hsq_le24 : listSum Ls (fun L => countList L T * (countList L T - 1)) ≤ 24 := by
      have h := listSum_le (l := Ls) (f := fun L => countList L T * (countList L T - 1)) (g := fun _ => 2)
        (fun L hL => by
          have hm := hline_le2 L hL
          have hc : countList L T = 0 ∨ countList L T = 1 ∨ countList L T = 2 := by omega
          rcases hc with h | h | h <;> simp [h])
      rw [listSum_const, hlenL] at h; exact h
    have hk5 : k = 5 := by
      have : k = 5 ∨ k = 6 := by omega
      rcases this with hk5' | hk6'
      · exact hk5'
      · rw [hk6'] at hsum2; omega
    -- Now `k = 5`, so `∑ m_L = 20` and `∑ m_L*(m_L-1) = 20`!
    -- Therefore EVERY line has `m_L ∈ {0, 2}`, and EXACTLY `2` lines have `m_L = 0`!
    have h_zero_cnt : countList Ls (fun L => decide (countList L T = 0)) = 2 := by
      have hdiff0 : listSum Ls (fun L => countList L T - countList L T * (countList L T - 1)) = 0 := by
        have hadd : listSum Ls (fun L => countList L T * (countList L T - 1)) +
            listSum Ls (fun L => countList L T - countList L T * (countList L T - 1)) =
            listSum Ls (fun L => countList L T) := by
          rw [← listSum_add]
          apply listSum_congr; intro L hL
          have hm := hline_le2 L hL
          have hc : countList L T = 0 ∨ countList L T = 1 ∨ countList L T = 2 := by omega
          rcases hc with h | h | h <;> simp [h]
        rw [hsum1, hsum2, hk5] at hadd; omega
      have h2z : 2 * countList Ls (fun L => decide (countList L T = 0)) +
          listSum Ls (fun L => countList L T * (countList L T - 1)) +
          2 * listSum Ls (fun L => countList L T - countList L T * (countList L T - 1)) = 24 := by
        have h2 : listSum Ls (fun _ => 2) = 24 := by rw [listSum_const, hlenL]
        rw [← h2]
        have heq_s : 2 * countList Ls (fun L => decide (countList L T = 0)) +
            listSum Ls (fun L => countList L T * (countList L T - 1)) +
            2 * listSum Ls (fun L => countList L T - countList L T * (countList L T - 1)) =
            listSum Ls (fun L => 2 * (if decide (countList L T = 0) = true then 1 else 0) +
              countList L T * (countList L T - 1) +
              2 * (countList L T - countList L T * (countList L T - 1))) := by
          unfold countList
          rw [← listSum_mul_left, ← listSum_mul_left, ← listSum_add, ← listSum_add]
        rw [heq_s]
        apply listSum_congr; intro L hL
        have hm := hline_le2 L hL
        have hcases : countList L T = 0 ∨ countList L T = 1 ∨ countList L T = 2 := by omega
        rcases hcases with h | h | h <;> simp [h]
      rw [hsum2, hk5, hdiff0] at h2z; omega
    -- Extract TWO distinct lines `L1 ≠ L2` in `Ls` with `countList L1 T = 0` and `countList L2 T = 0`!
    have hLs_nd : Ls.Nodup := by
      have hall : allPlanes.all (fun P => decide (planeLines P.1 P.2).Nodup) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall (n, d) hP)
    have htwo : ∀ (l : List (List Pt3)) (Q : List Pt3 → Bool), l.Nodup → countList l Q = 2 →
        ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ Q a = true ∧ Q b = true := by
      intro l Q
      induction l with
      | nil => intro _ hc; simp [countList, listSum_nil] at hc
      | cons x xs ih =>
        intro hnd hc
        rw [countList, listSum_cons] at hc
        cases hqx : Q x with
        | false =>
          rw [hqx] at hc; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hc
          obtain ⟨a, ha, b, hb, hne, hqa, hqb⟩ := ih (List.nodup_cons.mp hnd).2 hc
          exact ⟨a, List.mem_cons_of_mem x ha, b, List.mem_cons_of_mem x hb, hne, hqa, hqb⟩
        | true =>
          rw [hqx] at hc; simp only [↓reduceIte] at hc
          have hpos : 0 < countList xs Q := by unfold countList; omega
          obtain ⟨b, hb, hqb⟩ := (countList_pos_iff xs Q).mp hpos
          have hne : x ≠ b := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hb)
          exact ⟨x, List.mem_cons_self .., b, List.mem_cons_of_mem x hb, hne, hqx, hqb⟩
    obtain ⟨L1, hL1, L2, hL2, hne12, h01, h02⟩ := htwo Ls _ hLs_nd h_zero_cnt
    have hz1 : countList L1 T = 0 := of_decide_eq_true h01
    have hz2 : countList L2 T = 0 := of_decide_eq_true h02
    -- Every point `u ∈ Ppts` with `T u = true` CANNOT be in `L1 ∪ L2`!
    have hdisj : ∀ u ∈ Ppts, T u = true → (L1.contains u || L2.contains u) = false := by
      intro u _ htu
      cases hc1 : L1.contains u with
      | true =>
        have hmem := List.contains_iff_mem.mp hc1
        have hf := (countList_eq_zero_iff L1 T).mp hz1 u hmem
        rw [htu] at hf; cases hf
      | false =>
        cases hc2 : L2.contains u with
        | true =>
          have hmem := List.contains_iff_mem.mp hc2
          have hf := (countList_eq_zero_iff L2 T).mp hz2 u hmem
          rw [htu] at hf; cases hf
        | false => rfl
    -- Therefore `countList Ppts T + countList Ppts (L1 ∪ L2) ≤ Ppts.length = 9`!
    have hsum_disj : countList Ppts T + countList Ppts (fun u => L1.contains u || L2.contains u) ≤ 9 := by
      unfold countList
      rw [← listSum_add]
      have hle1 := listSum_le (l := Ppts)
        (f := fun u => (if T u = true then 1 else 0) + (if (L1.contains u || L2.contains u) = true then 1 else 0))
        (g := fun _ => 1)
        (fun u hu => by
          cases htu : T u with
          | false => cases (L1.contains u || L2.contains u) <;> decide
          | true => rw [hdisj u hu htu]; decide)
      rw [listSum_const, hlenP, Nat.mul_one] at hle1
      exact hle1
    have hcov5 : 5 ≤ countList Ppts (fun u => L1.contains u || L2.contains u) := by
      have h2 := List.all_eq_true.mp (List.all_eq_true.mp (h2lines (n, d) hP) L1 hL1) L2 hL2
      simp only [hne12, ↓reduceIte, decide_eq_true_eq] at h2
      exact h2
    omega

/-! ## Section 2. Global Double-Counting on `𝔽_3^3` (`|T| ≤ 9` & `|T| ≤ 6 + D`) -/

/-- Exact partition of `T` across any parallel triple `(n, 0), (n, 1), (n, 2)`:
    `planeCount T n 0 + planeCount T n 1 + planeCount T n 2 = count3 3 T`. -/
theorem parallel_triple_sum (T : Pt3 → Bool) (n : Pt3) :
    planeCount T n 0 + planeCount T n 1 + planeCount T n 2 = count3 3 T := by
  unfold planeCount count3 countList ptsF3
  rw [← listSum_add, ← listSum_add]
  apply listSum_congr; intro u _
  unfold onPlane
  have hmod : (n.1 * u.1 + n.2.1 * u.2.1 + n.2.2 * u.2.2) % 3 < 3 := Nat.mod_lt _ (by decide)
  cases htu : T u with
  | false => simp [htu]
  | true =>
    have hc : (n.1 * u.1 + n.2.1 * u.2.1 + n.2.2 * u.2.2) % 3 = 0 ∨
        (n.1 * u.1 + n.2.1 * u.2.1 + n.2.2 * u.2.2) % 3 = 1 ∨
        (n.1 * u.1 + n.2.1 * u.2.1 + n.2.2 * u.2.2) % 3 = 2 := by omega
    rcases hc with h | h | h <;> simp [htu, h]

/-- Exact sum of `m_P * (m_P - 1)` over all 39 affine planes of `𝔽_3^3` equals `4 * |T| * (|T| - 1)`. -/
theorem sum_plane_ordered_pairs (T : Pt3 → Bool) :
    listSum allPlanes (fun P => planeCount T P.1 P.2 * (planeCount T P.1 P.2 - 1)) =
      4 * (count3 3 T * (count3 3 T - 1)) := by
  have hord : ∀ (Q : Pt3 → Bool),
      listSum ptsF3 (fun u => listSum ptsF3 (fun v => if (Q u && Q v && decide (u ≠ v)) = true then 1 else 0)) =
      countList ptsF3 Q * (countList ptsF3 Q - 1) := by
    intro Q
    have hnd : ptsF3.Nodup := nodup_grid3Pts 3
    have hsq : listSum ptsF3 (fun u => listSum ptsF3 (fun v => if (Q u && Q v) = true then 1 else 0)) =
        countList ptsF3 Q * countList ptsF3 Q := by
      have h1 : ∀ u ∈ ptsF3, listSum ptsF3 (fun v => if (Q u && Q v) = true then 1 else 0) =
          (if Q u = true then 1 else 0) * countList ptsF3 Q := by
        intro u _; cases Q u <;> simp [listSum_const, countList]
      rw [listSum_congr h1]
      have h2 : listSum ptsF3 (fun u => (if Q u = true then 1 else 0) * countList ptsF3 Q) =
          countList ptsF3 Q * listSum ptsF3 (fun u => if Q u = true then 1 else 0) := by
        rw [← listSum_mul_left]; exact listSum_congr (fun u _ => Nat.mul_comm _ _)
      rw [h2]; rfl
    have hdiag : listSum ptsF3 (fun u => listSum ptsF3 (fun v => if (Q u && Q v && decide (u = v)) = true then 1 else 0)) =
        countList ptsF3 Q := by
      apply listSum_congr; intro u hu
      have hunique : ∀ (xs : List Pt3), xs.Nodup → u ∈ xs →
          listSum xs (fun v => if (Q u && Q v && decide (u = v)) = true then 1 else 0) =
          if Q u = true then 1 else 0 := by
        intro xs; induction xs with
        | nil => intro _ hm; cases hm
        | cons a as iha =>
          intro hnd' hm; rw [listSum_cons]
          rcases List.mem_cons.mp hm with hxa | htail
          · subst hxa
            have hnot := (List.nodup_cons.mp hnd').1
            have hz : listSum as (fun v => if (Q u && Q v && decide (u = v)) = true then 1 else 0) = 0 := by
              rw [listSum_congr (g := fun _ => 0) (fun v hv => by have : u ≠ v := fun h => hnot (h ▸ hv); simp [this]),
                  listSum_const, Nat.mul_zero]
            rw [hz, Nat.add_zero]; cases Q u <;> simp
          · have hne : u ≠ a := fun h => (List.nodup_cons.mp hnd').1 (h ▸ htail)
            have h0 : (if (Q u && Q a && decide (u = a)) = true then 1 else 0) = 0 := by simp [hne]
            rw [h0, Nat.zero_add]; exact iha (List.nodup_cons.mp hnd').2 htail
      exact hunique ptsF3 hnd hu
    have hsplit : listSum ptsF3 (fun u => listSum ptsF3 (fun v => if (Q u && Q v) = true then 1 else 0)) =
        listSum ptsF3 (fun u => listSum ptsF3 (fun v => if (Q u && Q v && decide (u ≠ v)) = true then 1 else 0)) +
        listSum ptsF3 (fun u => listSum ptsF3 (fun v => if (Q u && Q v && decide (u = v)) = true then 1 else 0)) := by
      rw [← listSum_add]; apply listSum_congr; intro u _
      rw [← listSum_add]; apply listSum_congr; intro v _
      by_cases huv : u = v <;> cases Q u <;> cases Q v <;> simp [huv]
    rw [hsq, hdiag] at hsplit
    have hmul_sub : countList ptsF3 Q * countList ptsF3 Q =
        countList ptsF3 Q * (countList ptsF3 Q - 1) + countList ptsF3 Q := by
      cases h : countList ptsF3 Q <;> simp [Nat.mul_succ, Nat.add_comm]
    omega
  have hlhs : listSum allPlanes (fun P => planeCount T P.1 P.2 * (planeCount T P.1 P.2 - 1)) =
      listSum allPlanes (fun P => listSum ptsF3 (fun u => listSum ptsF3 (fun v =>
        if ((T u && onPlane P.1 P.2 u) && (T v && onPlane P.1 P.2 v) && decide (u ≠ v)) = true then 1 else 0))) :=
    listSum_congr (fun P _ => (hord (fun u => T u && onPlane P.1 P.2 u)).symm)
  rw [hlhs, listSum_swap allPlanes ptsF3]
  have hswap2 : listSum ptsF3 (fun u => listSum allPlanes (fun P => listSum ptsF3 (fun v =>
        if ((T u && onPlane P.1 P.2 u) && (T v && onPlane P.1 P.2 v) && decide (u ≠ v)) = true then 1 else 0))) =
      listSum ptsF3 (fun u => listSum ptsF3 (fun v => listSum allPlanes (fun P =>
        if ((T u && onPlane P.1 P.2 u) && (T v && onPlane P.1 P.2 v) && decide (u ≠ v)) = true then 1 else 0))) :=
    listSum_congr (fun u _ => listSum_swap allPlanes ptsF3 _)
  rw [hswap2]
  have hmatch : ∀ u ∈ ptsF3, ∀ v ∈ ptsF3,
      listSum allPlanes (fun P =>
        if ((T u && onPlane P.1 P.2 u) && (T v && onPlane P.1 P.2 v) && decide (u ≠ v)) = true then 1 else 0) =
      4 * (if (T u && T v && decide (u ≠ v)) = true then 1 else 0) := by
    intro u hu v hv
    by_cases huv : u = v
    · simp [huv, listSum_const]
    · cases htu : T u <;> cases htv : T v
      · simp [listSum_const]
      · simp [listSum_const]
      · simp [listSum_const]
      · simp only [Bool.true_and, huv, ne_eq, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte, Nat.mul_one]
        have h4 := List.all_eq_true.mp (List.all_eq_true.mp pair_in_four_planes u hu) v hv
        simp only [huv, ↓reduceIte, decide_eq_true_eq] at h4
        exact h4
  rw [listSum_congr (fun u hu => listSum_congr (fun v hv => hmatch u hu v hv))]
  have hpull : listSum ptsF3 (fun u => listSum ptsF3 (fun v =>
        4 * (if (T u && T v && decide (u ≠ v)) = true then 1 else 0))) =
      4 * listSum ptsF3 (fun u => listSum ptsF3 (fun v =>
        if (T u && T v && decide (u ≠ v)) = true then 1 else 0)) := by
    rw [← listSum_mul_left]
    exact listSum_congr (fun u _ => listSum_mul_left ptsF3 4 _)
  rw [hpull, hord T]; rfl

/-- Rewrite any sum over `allPlanes` as a sum over the `13` parallel triples `normalDirs`. -/
theorem listSum_allPlanes_eq_triples (f : Pt3 × Nat → Nat) :
    listSum allPlanes f = listSum normalDirs (fun n => f (n, 0) + f (n, 1) + f (n, 2)) := by
  unfold allPlanes
  have hflat : ∀ (l : List Pt3),
      listSum (l.flatMap (fun n => [0, 1, 2].map (fun d => (n, d)))) f =
      listSum l (fun n => f (n, 0) + f (n, 1) + f (n, 2)) := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, listSum_append, listSum_cons, ih]
      simp only [List.map_cons, List.map_nil]
      rw [listSum_cons, listSum_cons, listSum_cons, listSum_nil]
      omega
  exact hflat normalDirs

/-- **Pure Double-Counting Cap-Set Theorem in `𝔽_3^3` (`cap_F3_3_le_9`):**
    Every cap set (hence every midpoint-reducible subset) `T ⊆ (ℤ/3ℤ)^3` satisfies `|T| ≤ 9`!
    Proof: Every plane has `m_P ≤ 4`, so `k ≤ 12`. For `k ∈ {10, 11, 12}`, every parallel triple
    `(m_0, m_1, m_2)` summing to `k` with `m_i ≤ 4` satisfies `∑ m_i*(m_i - 1) ≤ 26` (`k=10`),
    `30` (`k=11`), `36` (`k=12`), violating `4 * k * (k - 1) = ∑_{13 triples} ∑ m_i*(m_i - 1)`! -/
theorem cap_F3_3_le_9 {T : Pt3 → Bool} (hcap : IsCapF3 T) : count3 3 T ≤ 9 := by
  have hP_le4 : ∀ n ∈ normalDirs, ∀ d ∈ ([0, 1, 2] : List Nat), planeCount T n d ≤ 4 := by
    intro n hn d hd
    apply cap_plane_le_4 hcap n d
    unfold allPlanes
    exact List.mem_flatMap.mpr ⟨n, hn, List.mem_map.mpr ⟨d, hd, rfl⟩⟩
  -- Pick the first normal direction `(1, 0, 0) ∈ normalDirs` to get `count3 3 T ≤ 12` immediately!
  have hk_le12 : count3 3 T ≤ 12 := by
    have h0 := hP_le4 (1, 0, 0) (by decide) 0 (by decide)
    have h1 := hP_le4 (1, 0, 0) (by decide) 1 (by decide)
    have h2 := hP_le4 (1, 0, 0) (by decide) 2 (by decide)
    have hsum := parallel_triple_sum T (1, 0, 0)
    omega
  let k := count3 3 T
  have hord := sum_plane_ordered_pairs T
  rw [listSum_allPlanes_eq_triples] at hord
  by_cases hk9 : k ≤ 9
  · exact hk9
  · exfalso
    have hcases : k = 10 ∨ k = 11 ∨ k = 12 := by omega
    have hbound_le4 : ∀ x y z : Nat, x ≤ 4 → y ≤ 4 → z ≤ 4 →
        (x + y + z = 10 → x * (x - 1) + y * (y - 1) + z * (z - 1) ≤ 26) ∧
        (x + y + z = 11 → x * (x - 1) + y * (y - 1) + z * (z - 1) ≤ 30) ∧
        (x + y + z = 12 → x * (x - 1) + y * (y - 1) + z * (z - 1) ≤ 36) := by
      intro x y z hx hy hz
      have h1 : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
      have h2 : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
      have h3 : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
      rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
      rcases h2 with rfl | rfl | rfl | rfl | rfl <;>
      rcases h3 with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hcases with hk | hk | hk
    · have hle : listSum normalDirs (fun n =>
          planeCount T n 0 * (planeCount T n 0 - 1) +
          planeCount T n 1 * (planeCount T n 1 - 1) +
          planeCount T n 2 * (planeCount T n 2 - 1)) ≤ 13 * 26 := by
        have h := listSum_le (l := normalDirs) (g := fun _ => 26) (fun n hn =>
          (hbound_le4 _ _ _ (hP_le4 n hn 0 (by decide)) (hP_le4 n hn 1 (by decide)) (hP_le4 n hn 2 (by decide))).1
            (by have := parallel_triple_sum T n; omega))
        rw [listSum_const, normalDirs_len] at h; exact h
      dsimp only [k] at hk; dsimp only at hord; rw [hord, hk] at hle; omega
    · have hle : listSum normalDirs (fun n =>
          planeCount T n 0 * (planeCount T n 0 - 1) +
          planeCount T n 1 * (planeCount T n 1 - 1) +
          planeCount T n 2 * (planeCount T n 2 - 1)) ≤ 13 * 30 := by
        have h := listSum_le (l := normalDirs) (g := fun _ => 30) (fun n hn =>
          (hbound_le4 _ _ _ (hP_le4 n hn 0 (by decide)) (hP_le4 n hn 1 (by decide)) (hP_le4 n hn 2 (by decide))).2.1
            (by have := parallel_triple_sum T n; omega))
        rw [listSum_const, normalDirs_len] at h; exact h
      dsimp only [k] at hk; dsimp only at hord; rw [hord, hk] at hle; omega
    · have hle : listSum normalDirs (fun n =>
          planeCount T n 0 * (planeCount T n 0 - 1) +
          planeCount T n 1 * (planeCount T n 1 - 1) +
          planeCount T n 2 * (planeCount T n 2 - 1)) ≤ 13 * 36 := by
        have h := listSum_le (l := normalDirs) (g := fun _ => 36) (fun n hn =>
          (hbound_le4 _ _ _ (hP_le4 n hn 0 (by decide)) (hP_le4 n hn 1 (by decide)) (hP_le4 n hn 2 (by decide))).2.2
            (by have := parallel_triple_sum T n; omega))
        rw [listSum_const, normalDirs_len] at h; exact h
      dsimp only [k] at hk; dsimp only at hord; rw [hord, hk] at hle; omega

/-- Every midpoint-reducible subset of `(ℤ/3ℤ)^3` has cardinality at most `9`. -/
theorem reducible_F3_3_le_9 {T : Pt3 → Bool} (hred : IsMidpointReducible (torus3Space 3) T) :
    count3 3 T ≤ 9 :=
  cap_F3_3_le_9 (reducible_F3_3_is_cap hred)

/-- Number of 4-point affine planes of `T` in `𝔽_3^3`. -/
def countPlanes4 (T : Pt3 → Bool) : Nat :=
  countList allPlanes (fun P => decide (planeCount T P.1 P.2 = 4))

/-- Number of 4-point affine planes of `T` containing a given point `v`. -/
def degPlanes4 (T : Pt3 → Bool) (v : Pt3) : Nat :=
  countList allPlanes (fun P => onPlane P.1 P.2 v && decide (planeCount T P.1 P.2 = 4))

/-- Sharp lower bounds on the number of 4-point planes of any cap set `T ⊆ 𝔽_3^3` of size `9, 8, 7`. -/
theorem countPlanes4_lower {T : Pt3 → Bool} (hcap : IsCapF3 T) :
    (count3 3 T = 9 → 18 ≤ countPlanes4 T) ∧
    (count3 3 T = 8 → 9 ≤ countPlanes4 T) ∧
    (count3 3 T = 7 → 2 ≤ countPlanes4 T) := by
  have hP_le4 : ∀ n ∈ normalDirs, ∀ d ∈ ([0, 1, 2] : List Nat), planeCount T n d ≤ 4 := by
    intro n hn d hd
    apply cap_plane_le_4 hcap n d
    unfold allPlanes
    exact List.mem_flatMap.mpr ⟨n, hn, List.mem_map.mpr ⟨d, hd, rfl⟩⟩
  have hord := sum_plane_ordered_pairs T
  rw [listSum_allPlanes_eq_triples] at hord
  have ha4_tri : countPlanes4 T = listSum normalDirs (fun n =>
      (if planeCount T n 0 = 4 then 1 else 0) +
      (if planeCount T n 1 = 4 then 1 else 0) +
      (if planeCount T n 2 = 4 then 1 else 0)) := by
    unfold countPlanes4 countList
    rw [listSum_allPlanes_eq_triples]
    apply listSum_congr; intro n _
    simp only [decide_eq_true_eq]
  have htri_all : ∀ x y z : Nat, x ≤ 4 → y ≤ 4 → z ≤ 4 →
      (x + y + z = 9 → x * (x - 1) + y * (y - 1) + z * (z - 1) ≤
        18 + 3 * ((if x = 4 then 1 else 0) + (if y = 4 then 1 else 0) + (if z = 4 then 1 else 0))) ∧
      (x + y + z = 8 → x * (x - 1) + y * (y - 1) + z * (z - 1) ≤
        14 + 5 * ((if x = 4 then 1 else 0) + (if y = 4 then 1 else 0) + (if z = 4 then 1 else 0))) ∧
      (x + y + z = 7 → x * (x - 1) + y * (y - 1) + z * (z - 1) ≤
        12 + 6 * ((if x = 4 then 1 else 0) + (if y = 4 then 1 else 0) + (if z = 4 then 1 else 0))) := by
    intro x y z hx hy hz
    have h1 : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    have h2 : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
    have h3 : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl | rfl <;>
    rcases h3 with rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨?_, ?_, ?_⟩
  · intro hk9
    have hle := listSum_le (l := normalDirs)
      (f := fun n => planeCount T n 0 * (planeCount T n 0 - 1) +
                     planeCount T n 1 * (planeCount T n 1 - 1) +
                     planeCount T n 2 * (planeCount T n 2 - 1))
      (g := fun n => 18 + 3 * ((if planeCount T n 0 = 4 then 1 else 0) +
                               (if planeCount T n 1 = 4 then 1 else 0) +
                               (if planeCount T n 2 = 4 then 1 else 0)))
      (fun n hn => (htri_all _ _ _ (hP_le4 n hn 0 (by decide)) (hP_le4 n hn 1 (by decide))
        (hP_le4 n hn 2 (by decide))).1 (by have := parallel_triple_sum T n; omega))
    dsimp only at hord
    rw [hord, hk9, listSum_add, listSum_const, normalDirs_len, listSum_mul_left, ← ha4_tri] at hle
    omega
  · intro hk8
    have hle := listSum_le (l := normalDirs)
      (f := fun n => planeCount T n 0 * (planeCount T n 0 - 1) +
                     planeCount T n 1 * (planeCount T n 1 - 1) +
                     planeCount T n 2 * (planeCount T n 2 - 1))
      (g := fun n => 14 + 5 * ((if planeCount T n 0 = 4 then 1 else 0) +
                               (if planeCount T n 1 = 4 then 1 else 0) +
                               (if planeCount T n 2 = 4 then 1 else 0)))
      (fun n hn => (htri_all _ _ _ (hP_le4 n hn 0 (by decide)) (hP_le4 n hn 1 (by decide))
        (hP_le4 n hn 2 (by decide))).2.1 (by have := parallel_triple_sum T n; omega))
    dsimp only at hord
    rw [hord, hk8, listSum_add, listSum_const, normalDirs_len, listSum_mul_left, ← ha4_tri] at hle
    omega
  · intro hk7
    have hle := listSum_le (l := normalDirs)
      (f := fun n => planeCount T n 0 * (planeCount T n 0 - 1) +
                     planeCount T n 1 * (planeCount T n 1 - 1) +
                     planeCount T n 2 * (planeCount T n 2 - 1))
      (g := fun n => 12 + 6 * ((if planeCount T n 0 = 4 then 1 else 0) +
                               (if planeCount T n 1 = 4 then 1 else 0) +
                               (if planeCount T n 2 = 4 then 1 else 0)))
      (fun n hn => (htri_all _ _ _ (hP_le4 n hn 0 (by decide)) (hP_le4 n hn 1 (by decide))
        (hP_le4 n hn 2 (by decide))).2.2 (by have := parallel_triple_sum T n; omega))
    dsimp only at hord
    rw [hord, hk7, listSum_add, listSum_const, normalDirs_len, listSum_mul_left, ← ha4_tri] at hle
    omega

/-- Every external point `v ∉ T` of any cap set `T ⊆ 𝔽_3^3` lies on at most `8` four-point planes! -/
theorem degPlanes4_le_8 {T : Pt3 → Bool} (hcap : IsCapF3 T)
    (v : Pt3) (hv : v ∈ ptsF3) (hv_out : T v = false) :
    degPlanes4 T v ≤ 8 := by
  have hk_le9 : count3 3 T ≤ 9 := cap_F3_3_le_9 hcap
  -- Sum of `planeCount T P` over all 13 planes `P ∋ v` equals `4 * |T|`!
  let Pv := allPlanes.filter (fun P => onPlane P.1 P.2 v)
  have hsum_v : listSum Pv (fun P => planeCount T P.1 P.2) = 4 * count3 3 T := by
    unfold planeCount countList
    rw [listSum_swap Pv ptsF3]
    have hinner : ∀ u ∈ ptsF3,
        listSum Pv (fun P => if (T u && onPlane P.1 P.2 u) = true then 1 else 0) =
        4 * (if T u = true then 1 else 0) := by
      intro u hu
      cases htu : T u with
      | false => simp [listSum_const]
      | true =>
        have huv : u ≠ v := fun heq => by rw [heq, hv_out] at htu; cases htu
        simp only [Bool.true_and, ↓reduceIte, Nat.mul_one]
        unfold Pv
        rw [listSum_filter_eq]
        have hcon : listSum allPlanes (fun P => if onPlane P.1 P.2 v = true then (if onPlane P.1 P.2 u = true then 1 else 0) else 0) =
            countList allPlanes (fun P => onPlane P.1 P.2 u && onPlane P.1 P.2 v) := by
          unfold countList; apply listSum_congr; intro P _
          cases h1 : onPlane P.1 P.2 u <;> cases h2 : onPlane P.1 P.2 v <;> simp [h1, h2]
        rw [hcon]
        have h4 := List.all_eq_true.mp (List.all_eq_true.mp pair_in_four_planes u hu) v hv
        simp only [huv, ↓reduceIte, decide_eq_true_eq] at h4
        exact h4
    rw [listSum_congr hinner, listSum_mul_left]; rfl
  have hdeg_eq : degPlanes4 T v = countList Pv (fun P => decide (planeCount T P.1 P.2 = 4)) := by
    unfold degPlanes4 countList Pv
    rw [listSum_filter_eq]
    apply listSum_congr; intro P _
    cases h1 : onPlane P.1 P.2 v <;> cases h2 : decide (planeCount T P.1 P.2 = 4) <;> simp [h1, h2]
  -- Always `4 * degPlanes4 T v ≤ listSum Pv planeCount = 4 * |T|`:
  have h4le : 4 * degPlanes4 T v ≤ listSum Pv (fun P => planeCount T P.1 P.2) := by
    rw [hdeg_eq]; unfold countList; rw [← listSum_mul_left]
    apply listSum_le; intro P _
    by_cases h4 : planeCount T P.1 P.2 = 4
    · simp [h4]
    · simp [h4]
  by_cases hk8 : count3 3 T ≤ 8
  · omega
  · -- Remaining case: `count3 3 T = 9`!
    have hk9 : count3 3 T = 9 := by omega
    by_cases hd8 : degPlanes4 T v ≤ 8
    · exact hd8
    · exfalso
      -- `degPlanes4 T v = 9`, and since `4 * 9 = 36 = listSum Pv planeCount`, ALL `13 - 9 = 4`
      -- other planes in `Pv` must have `planeCount = 0`!
      have hd9 : degPlanes4 T v = 9 := by omega
      have hPv_len : Pv.length = 13 := by
        have h13 := of_decide_eq_true (List.all_eq_true.mp point_in_thirteen_planes v hv)
        have hlen : Pv.length = countList allPlanes (fun P => onPlane P.1 P.2 v) := by
          unfold Pv countList
          have hf : ∀ (l : List (Pt3 × Nat)) (Q : Pt3 × Nat → Bool),
              (l.filter Q).length = listSum l (fun x => if Q x = true then 1 else 0) := by
            intro l Q; induction l with
            | nil => rfl
            | cons x xs ih =>
              simp only [List.filter_cons]; rw [listSum_cons]
              cases Q x <;> simp [ih]; omega
          exact hf allPlanes _
        omega
      -- Every non-4-point plane in `Pv` has `planeCount = 0` (else `listSum Pv > 36`!)
      have hnon4_zero : ∀ P ∈ Pv, planeCount T P.1 P.2 ≠ 4 → planeCount T P.1 P.2 = 0 := by
        intro P hP hne4
        by_cases hz : planeCount T P.1 P.2 = 0
        · exact hz
        · exfalso
          have hpos : 1 ≤ planeCount T P.1 P.2 := by omega
          have hstrict : 4 * degPlanes4 T v < listSum Pv (fun Q => planeCount T Q.1 Q.2) := by
            rw [hdeg_eq]; unfold countList; rw [← listSum_mul_left]
            have hlt_list : ∀ (l : List (Pt3 × Nat)) (f g : Pt3 × Nat → Nat),
                (∀ x ∈ l, f x ≤ g x) → (∃ x₀ ∈ l, f x₀ < g x₀) → listSum l f < listSum l g := by
              intro l f g hle ⟨x₀, hx₀, hlt⟩
              induction l with
              | nil => cases hx₀
              | cons a as ih =>
                rw [listSum_cons, listSum_cons]
                rcases List.mem_cons.mp hx₀ with hxa | htail
                · subst hxa
                  have hrest := listSum_le (fun y hy => hle y (List.mem_cons_of_mem x₀ hy))
                  omega
                · have h1 := hle a (List.mem_cons_self ..)
                  have h2 := ih (fun y hy => hle y (List.mem_cons_of_mem a hy)) htail
                  omega
            apply hlt_list Pv
            · intro Q _; by_cases hq4 : planeCount T Q.1 Q.2 = 4 <;> simp [hq4]
            · exact ⟨P, hP, by simp [hne4]; omega⟩
          omega
      -- Therefore `Pv0 := Pv.filter (fun P => decide (planeCount T P.1 P.2 = 0))` has length `4 ≥ 3`!
      let Pv0 := Pv.filter (fun P => decide (planeCount T P.1 P.2 = 0))
      have hPv0_len : 3 ≤ Pv0.length := by
        have hpart : countList Pv (fun P => decide (planeCount T P.1 P.2 = 4)) +
            countList Pv (fun P => decide (planeCount T P.1 P.2 = 0)) = Pv.length := by
          unfold countList; rw [← listSum_add]
          have h1 : listSum Pv (fun P =>
              (if decide (planeCount T P.1 P.2 = 4) = true then 1 else 0) +
              (if decide (planeCount T P.1 P.2 = 0) = true then 1 else 0)) = listSum Pv (fun _ => 1) := by
            apply listSum_congr; intro P hP
            by_cases h4 : planeCount T P.1 P.2 = 4
            · simp [h4]
            · have h0 := hnon4_zero P hP h4; simp [h0]
          rw [h1, listSum_const, Nat.mul_one]
        have hlen0 : Pv0.length = countList Pv (fun P => decide (planeCount T P.1 P.2 = 0)) := by
          unfold Pv0 countList
          have hf : ∀ (l : List (Pt3 × Nat)) (Q : Pt3 × Nat → Bool),
              (l.filter Q).length = listSum l (fun x => if Q x = true then 1 else 0) := by
            intro l Q; induction l with
            | nil => rfl
            | cons x xs ih => simp only [List.filter_cons]; rw [listSum_cons]; cases Q x <;> simp [ih]; omega
          exact hf Pv _
        omega
      have hPv_nd : Pv.Nodup := by
        have hall_nd : allPlanes.Nodup := by decide
        have hf : ∀ (l : List (Pt3 × Nat)) (Q : Pt3 × Nat → Bool), l.Nodup → (l.filter Q).Nodup := by
          intro l Q; induction l with
          | nil => intro _; exact List.nodup_nil
          | cons x xs ih =>
            intro h; simp only [List.filter_cons]; cases Q x
            · exact ih (List.nodup_cons.mp h).2
            · exact List.nodup_cons.mpr ⟨fun hm => (List.nodup_cons.mp h).1 (List.mem_filter.mp hm).1, ih (List.nodup_cons.mp h).2⟩
        exact hf allPlanes _ hall_nd
      have hPv0_nd : Pv0.Nodup := by
        have hf : ∀ (l : List (Pt3 × Nat)) (Q : Pt3 × Nat → Bool), l.Nodup → (l.filter Q).Nodup := by
          intro l Q; induction l with
          | nil => intro _; exact List.nodup_nil
          | cons x xs ih =>
            intro h; simp only [List.filter_cons]; cases Q x
            · exact ih (List.nodup_cons.mp h).2
            · exact List.nodup_cons.mpr ⟨fun hm => (List.nodup_cons.mp h).1 (List.mem_filter.mp hm).1, ih (List.nodup_cons.mp h).2⟩
        exact hf Pv _ hPv_nd
      -- Extract 3 distinct empty planes `P1, P2, P3 ∈ Pv0`!
      match hPv0_eq : Pv0, hPv0_len, hPv0_nd with
      | P1 :: P2 :: P3 :: _, _, hnd3 =>
        have h12 : P1 ≠ P2 := fun heq => (List.nodup_cons.mp hnd3).1 (heq ▸ List.mem_cons_self ..)
        have h13 : P1 ≠ P3 := fun heq => (List.nodup_cons.mp hnd3).1 (heq ▸ List.mem_cons_of_mem P2 (List.mem_cons_self ..))
        have h23 : P2 ≠ P3 := fun heq => (List.nodup_cons.mp (List.nodup_cons.mp hnd3).2).1 (heq ▸ List.mem_cons_self ..)
        have hm1 : P1 ∈ Pv0 := by rw [hPv0_eq]; exact List.mem_cons_self ..
        have hm2 : P2 ∈ Pv0 := by rw [hPv0_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        have hm3 : P3 ∈ Pv0 := by rw [hPv0_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hP1v : P1 ∈ Pv := (List.mem_filter.mp hm1).1
        have hP2v : P2 ∈ Pv := (List.mem_filter.mp hm2).1
        have hP3v : P3 ∈ Pv := (List.mem_filter.mp hm3).1
        have hP1z : planeCount T P1.1 P1.2 = 0 := of_decide_eq_true (List.mem_filter.mp hm1).2
        have hP2z : planeCount T P2.1 P2.2 = 0 := of_decide_eq_true (List.mem_filter.mp hm2).2
        have hP3z : planeCount T P3.1 P3.2 = 0 := of_decide_eq_true (List.mem_filter.mp hm3).2
        -- By `three_planes_cover_ge_19`, `|P1 ∪ P2 ∪ P3| ≥ 19`!
        have h19 : 19 ≤ countList ptsF3 (fun u => onPlane P1.1 P1.2 u || onPlane P2.1 P2.2 u || onPlane P3.1 P3.2 u) :=
          three_planes_cover_ge_19 v hv P1 P2 P3
            (List.mem_filter.mp hP1v).1 (List.mem_filter.mp hP2v).1 (List.mem_filter.mp hP3v).1
            (List.mem_filter.mp hP1v).2 (List.mem_filter.mp hP2v).2 (List.mem_filter.mp hP3v).2
            h12 h13 h23
        -- Yet `T` is completely disjoint from `P1 ∪ P2 ∪ P3`, forcing `9 + 19 ≤ 27`, contradiction!
        have hdisj : ∀ u ∈ ptsF3, T u = true →
            (onPlane P1.1 P1.2 u || onPlane P2.1 P2.2 u || onPlane P3.1 P3.2 u) = false := by
          intro u hu htu
          have f1 : onPlane P1.1 P1.2 u = false := by
            have := (countList_eq_zero_iff ptsF3 _).mp hP1z u hu; rw [htu, Bool.true_and] at this; exact this
          have f2 : onPlane P2.1 P2.2 u = false := by
            have := (countList_eq_zero_iff ptsF3 _).mp hP2z u hu; rw [htu, Bool.true_and] at this; exact this
          have f3 : onPlane P3.1 P3.2 u = false := by
            have := (countList_eq_zero_iff ptsF3 _).mp hP3z u hu; rw [htu, Bool.true_and] at this; exact this
          simp [f1, f2, f3]
        have htot : count3 3 T + countList ptsF3 (fun u => onPlane P1.1 P1.2 u || onPlane P2.1 P2.2 u || onPlane P3.1 P3.2 u) ≤ 27 := by
          unfold count3 countList ptsF3
          rw [← listSum_add]
          have hle1 := listSum_le (l := grid3Pts 3)
            (f := fun u => (if T u = true then 1 else 0) +
              (if (onPlane P1.1 P1.2 u || onPlane P2.1 P2.2 u || onPlane P3.1 P3.2 u) = true then 1 else 0))
            (g := fun _ => 1) (fun u hu => by
              cases htu : T u with
              | false => cases (onPlane P1.1 P1.2 u || onPlane P2.1 P2.2 u || onPlane P3.1 P3.2 u) <;> decide
              | true => rw [hdisj u hu htu]; decide)
          have h27 : (grid3Pts 3).length = 27 := by decide
          rw [listSum_const, h27, Nat.mul_one] at hle1
          exact hle1
        omega

/-- **MASTER `𝔽_3^3` DEFICIT BOUND (`f3_3_deficit_bound`):**
    For EVERY cap set `T ⊆ 𝔽_3^3` and EVERY deficit function `defic : Pt3 → Nat` such that
    every 4-point affine plane `P` of `T` has total external deficit `≥ 1`:
    ```
    |T| ≤ 6 + ∑_{u ∈ 𝔽_3^3 \ T} defic u.
    ``` -/
theorem f3_3_deficit_bound {T : Pt3 → Bool} (hcap : IsCapF3 T)
    (defic : Pt3 → Nat)
    (hplane_defic : ∀ P ∈ allPlanes, planeCount T P.1 P.2 = 4 →
      1 ≤ listSum ptsF3 (fun u => if onPlane P.1 P.2 u && !T u then defic u else 0)) :
    count3 3 T ≤ 6 + listSum ptsF3 (fun u => if !T u then defic u else 0) := by
  have hk_le9 : count3 3 T ≤ 9 := cap_F3_3_le_9 hcap
  let D := listSum ptsF3 (fun u => if !T u then defic u else 0)
  -- Double-count `countPlanes4 T ≤ 8 * D`!
  have ha4_le_8D : countPlanes4 T ≤ 8 * D := by
    have hstep1 : countPlanes4 T ≤ listSum allPlanes (fun P =>
        if planeCount T P.1 P.2 = 4 then
          listSum ptsF3 (fun u => if onPlane P.1 P.2 u && !T u then defic u else 0)
        else 0) := by
      unfold countPlanes4 countList
      apply listSum_le; intro P hP
      by_cases h4 : planeCount T P.1 P.2 = 4
      · simp only [h4, decide_true, ↓reduceIte]
        exact hplane_defic P hP h4
      · simp [h4]
    have hstep2 : listSum allPlanes (fun P =>
          if planeCount T P.1 P.2 = 4 then
            listSum ptsF3 (fun u => if onPlane P.1 P.2 u && !T u then defic u else 0)
          else 0) =
        listSum allPlanes (fun P =>
          listSum ptsF3 (fun u =>
            if onPlane P.1 P.2 u && decide (planeCount T P.1 P.2 = 4) && !T u then defic u else 0)) := by
      apply listSum_congr; intro P _
      by_cases h4 : planeCount T P.1 P.2 = 4
      · simp only [h4, decide_true, Bool.and_true, ↓reduceIte]
      · simp only [h4, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [listSum_const, Nat.mul_zero]
    rw [hstep2, listSum_swap allPlanes ptsF3] at hstep1
    have hstep3 : listSum ptsF3 (fun u => listSum allPlanes (fun P =>
          if onPlane P.1 P.2 u && decide (planeCount T P.1 P.2 = 4) && !T u then defic u else 0)) ≤
        8 * D := by
      dsimp only [D]
      rw [← listSum_mul_left]
      apply listSum_le; intro u hu
      cases htu : T u with
      | true =>
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
        rw [listSum_const, Nat.mul_zero]; exact Nat.le_refl 0
      | false =>
        simp only [Bool.not_false, Bool.and_true, ↓reduceIte]
        have heq : listSum allPlanes (fun P =>
            if (onPlane P.1 P.2 u && decide (planeCount T P.1 P.2 = 4)) = true then defic u else 0) =
            defic u * degPlanes4 T u := by
          unfold degPlanes4 countList
          rw [← listSum_mul_left]
          apply listSum_congr; intro P _
          cases h1 : onPlane P.1 P.2 u <;> cases h2 : decide (planeCount T P.1 P.2 = 4) <;> simp [h1, h2]
        rw [heq]
        have hd8 := degPlanes4_le_8 hcap u hu htu
        have hmul := Nat.mul_le_mul_left (defic u) hd8
        rw [Nat.mul_comm 8 (defic u)]
        exact hmul
    omega
  have hlow := countPlanes4_lower hcap
  by_cases hk6 : count3 3 T ≤ 6
  · omega
  · have hcases : count3 3 T = 7 ∨ count3 3 T = 8 ∨ count3 3 T = 9 := by omega
    rcases hcases with hk | hk | hk
    · have := hlow.2.2 hk; omega
    · have := hlow.2.1 hk; omega
    · have := hlow.1 hk; omega

end TorusReducible

