module

public import TorusReducible.C9Cube3D

@[expose] public section

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

# Pure-Kernel Lean 4 Proof of `NoLine27` (`M(C_3^2 × C_9) ≤ 26`)

Zero-Mathlib, zero-`sorry`, zero-`bv_decide`, zero-`native_decide`, zero-SAT, zero-C++ proof of:
```
theorem noLine27_proved : NoLine27
```
i.e. every midpoint-reducible subset `S ⊆ C_3^2 × C_9` has cardinality `|S| ≤ 26`.

## Mathematical Architecture
1. **Fibre Cap-Set Rigidity:** Partition `S ⊆ C_3^2 × C_9` into its three `z mod 3` fibres
   `F_0, F_1, F_2 ⊆ 𝔽_3^3`. Each `F_r` pulls back to a midpoint-reducible subset of `(ℤ/3ℤ)^3`,
   so `IsCapF3 F_r` and `|F_r| ≤ 9`. Thus `|S| ≥ 27` forces `|F_0| = |F_1| = |F_2| = 9`.
2. **`AGL(3, 3)` Uniqueness of 9-Caps (`cap9_agl_to_cap9Witness`):** Every 9-cap contains a
   4-point plane (`countPlanes4_lower`), which maps to `z = 0` with canonical 4-cap
   `{(0,0,0), (0,1,0), (1,0,0), (1,1,0)}` and 5th point `(0,0,1)`. Exhausting the `5`
   completions containing these 5 points and applying 5 explicit `GL(3,3)` matrices maps every
   9-cap to `cap9Witness`.
3. **Sumset Dichotomy (`cap9_sumset_all_or_negTrans`):** Every 9-cap disjoint from `cap9Witness`
   is one of `cap9Witness ± (1,1,0)`. Consequently, for any two 9-caps `A, B ⊆ 𝔽_3^3`, either
   `A + B = 𝔽_3^3` (all 27 points), or `B = -A + s` for some `s ∈ 𝔽_3^3`.
4. **Zero-Peel Core & Cyclic Fibre Normalization:**
   - If no pair among `{F_0, F_1, F_2}` are negative translates, then
     `F_0 + F_2 = F_1 + F_2 = F_0 + F_1 = 𝔽_3^3`, so `S` itself is already a 27-point core!
   - Otherwise, a cyclic shift `z ↦ (z + c) % 9` on `C_3^2 × C_9` + fibre translation
     `(F_0, F_1, F_2) ↦ (F_0, F_1 + s, F_2 - s)` + `AGL(3,3)` normalization reduces to
     `F_0 = cap9Witness`, `F_2 = -cap9Witness`, and nonzero carry vector `w ∈ 𝔽_3^3 \ {0}`.
5. **Stabilizer Collapse & Verified Core Certificate:**
   - `Stab_{AGL(3,3)}(cap9Witness)` collapses all 26 nonzero carry vectors `w` to only TWO
     representatives `w ∈ {(0,0,1), (1,1,0)}` via a 26-entry lookup table.
   - If `F_1` is not a translate of `±cap9Witness` and contains neither `v_0 = (1,1,0)` nor
     `-v_0 = (2,2,0)`, then `(cap9Witness, F_1, -cap9Witness)` is already a 27-point core!
   - Otherwise, swap-negation `(u_0, u_1, u_2) ↦ (-u_2, -u_1, -u_0)` reduces to `v_0 ∈ F_1`
     (`702` caps partitioned by `z`-slice profile `{(1,4,4), (4,1,4), (4,4,1), (3,3,3)}`) plus
     the `54` translates `±cap9Witness + s`. Every single case produces a verified nonempty
     cross-fibre core within ≤ 4 peeling rounds!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TorusReducible

/-! ## Section 1. Balanced Binary Tree Checker & `𝔽_3^3` / `GL(3, 3)` Primitives -/

private def allTreeAux {α : Type} (p : α → Bool) : Nat → List α → Bool
  | _, [] => true
  | _, [x] => p x
  | 0, l => l.all p
  | fuel + 1, l =>
    let half := l.length / 2
    allTreeAux p fuel (l.take half) && allTreeAux p fuel (l.drop half)

private def allTree {α : Type} (l : List α) (p : α → Bool) : Bool :=
  allTreeAux p 14 l

private theorem allTreeAux_eq_true {α : Type} {p : α → Bool} :
    ∀ {fuel : Nat} {l : List α}, allTreeAux p fuel l = true → ∀ x ∈ l, p x = true
  | _, [], _, _, hx => nomatch hx
  | _, [a], h, x, hx => by
    simp only [List.mem_singleton] at hx; subst hx
    cases ‹Nat› <;> exact h
  | 0, a :: b :: xs, h, x, hx => List.all_eq_true.mp h x hx
  | fuel + 1, a :: b :: xs, h, x, hx => by
    simp only [allTreeAux, Bool.and_eq_true] at h
    have hsplit : a :: b :: xs = (a :: b :: xs).take ((a :: b :: xs).length / 2) ++
        (a :: b :: xs).drop ((a :: b :: xs).length / 2) := (List.take_append_drop _ _).symm
    rw [hsplit] at hx
    rcases List.mem_append.mp hx with hL | hR
    · exact allTreeAux_eq_true h.1 x hL
    · exact allTreeAux_eq_true h.2 x hR

private theorem allTree_eq_true {α : Type} {l : List α} {p : α → Bool}
    (h : allTree l p = true) : ∀ x ∈ l, p x = true :=
  allTreeAux_eq_true h

/-- Depth-`k` balanced binary filter over `[off, off + 2^k)` (recursion depth `9` for `512`!). -/
private def filterPow2 (p : Nat → Bool) : Nat → Nat → List Nat
  | 0, off => if p off then [off] else []
  | k + 1, off => filterPow2 p k off ++ filterPow2 p k (off + 2 ^ k)

private theorem mem_filterPow2 {p : Nat → Bool} :
    ∀ (k off x : Nat), x ∈ filterPow2 p k off ↔ off ≤ x ∧ x < off + 2 ^ k ∧ p x = true
  | 0, off, x => by
    unfold filterPow2
    cases h : p off with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨h1, h2, h3⟩; have : x = off := by omega
      subst this; rw [h] at h3; cases h3
    | true =>
      simp only [↓reduceIte, List.mem_singleton]
      constructor
      · intro hx; subst hx; exact ⟨Nat.le_refl _, by omega, h⟩
      · rintro ⟨h1, h2, _⟩; omega
  | k + 1, off, x => by
    unfold filterPow2
    rw [List.mem_append, mem_filterPow2 k off x, mem_filterPow2 k (off + 2 ^ k) x]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by omega, by omega, h3⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases hlt : x < off + 2 ^ k
      · exact Or.inl ⟨h1, hlt, h3⟩
      · exact Or.inr ⟨by omega, by omega, h3⟩

private theorem mem_filter512 {p : Nat → Bool} {x : Nat} (hx : x < 512) (hpx : p x = true) :
    x ∈ filterPow2 p 9 0 :=
  (mem_filterPow2 9 0 x).mpr ⟨Nat.zero_le _, hx, hpx⟩

private theorem mem_ptsF3_mk {x y z : Nat} (hx : x < 3) (hy : y < 3) (hz : z < 3) :
    (x, y, z) ∈ ptsF3 := mem_ptsF3.mpr ⟨hx, hy, hz⟩

private theorem mem_grid339Pts_mk {x y z : Nat} (hx : x < 3) (hy : y < 3) (hz : z < 9) :
    (x, y, z) ∈ grid339Pts := mem_grid339Pts.mpr ⟨hx, hy, hz⟩

/-- Point index in `0..26`: `ptIdx (x, y, z) = 9 * z + 3 * x + y` (`z`-slices are `0..8`, `9..17`, `18..26`). -/
def ptIdx (p : Pt3) : Nat := 9 * p.2.2 + 3 * p.1 + p.2.1

/-- Inverse of `ptIdx` on `0..26`. -/
def idxPt (i : Nat) : Pt3 := ((i / 3) % 3, i % 3, i / 9)

theorem ptIdx_lt {p : Pt3} (hp : p ∈ ptsF3) : ptIdx p < 27 := by
  obtain ⟨hx, hy, hz⟩ := mem_ptsF3.mp hp
  unfold ptIdx; omega

theorem idxPt_mem {i : Nat} (hi : i < 27) : idxPt i ∈ ptsF3 := by
  apply mem_ptsF3.mpr; unfold idxPt; dsimp only; exact ⟨by omega, by omega, by omega⟩

theorem idxPt_ptIdx {p : Pt3} (hp : p ∈ ptsF3) : idxPt (ptIdx p) = p := by
  rcases p with ⟨x, y, z⟩
  obtain ⟨hx, hy, hz⟩ := mem_ptsF3.mp hp
  dsimp only at hx hy hz
  unfold idxPt ptIdx; simp only [Prod.mk.injEq]; omega

theorem ptIdx_idxPt {i : Nat} (_hi : i < 27) : ptIdx (idxPt i) = i := by
  unfold ptIdx idxPt; dsimp only; omega

/-- Addition, negation, subtraction in `𝔽_3^3`. -/
def add3 (a b : Pt3) : Pt3 :=
  ((a.1 + b.1) % 3, (a.2.1 + b.2.1) % 3, (a.2.2 + b.2.2) % 3)

def neg3 (a : Pt3) : Pt3 :=
  ((3 - a.1 % 3) % 3, (3 - a.2.1 % 3) % 3, (3 - a.2.2 % 3) % 3)

def sub3 (a b : Pt3) : Pt3 := add3 a (neg3 b)

theorem add3_mem (a b : Pt3) : add3 a b ∈ ptsF3 :=
  mem_ptsF3.mpr ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

theorem neg3_mem (a : Pt3) : neg3 a ∈ ptsF3 :=
  mem_ptsF3.mpr ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

theorem sub3_mem (a b : Pt3) : sub3 a b ∈ ptsF3 := add3_mem a (neg3 b)

theorem add3_comm (a b : Pt3) : add3 a b = add3 b a := by
  unfold add3; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩

theorem add3_assoc (a b c : Pt3) : add3 (add3 a b) c = add3 a (add3 b c) := by
  unfold add3; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩

theorem add3_zero_right {a : Pt3} (ha : a ∈ ptsF3) : add3 a (0, 0, 0) = a := by
  rcases a with ⟨x, y, z⟩; obtain ⟨hx, hy, hz⟩ := mem_ptsF3.mp ha; dsimp only at hx hy hz
  unfold add3; simp only [Prod.mk.injEq]; omega

theorem add3_neg3_self (a : Pt3) : add3 a (neg3 a) = (0, 0, 0) := by
  unfold add3 neg3; simp only [Prod.mk.injEq]; omega

theorem neg3_neg3 {a : Pt3} (ha : a ∈ ptsF3) : neg3 (neg3 a) = a := by
  rcases a with ⟨x, y, z⟩; obtain ⟨hx, hy, hz⟩ := mem_ptsF3.mp ha; dsimp only at hx hy hz
  unfold neg3; simp only [Prod.mk.injEq]; omega

theorem neg3_add3 (a b : Pt3) : neg3 (add3 a b) = add3 (neg3 a) (neg3 b) := by
  unfold neg3 add3; simp only [Prod.mk.injEq]; omega

theorem sub3_add3_cancel {a b : Pt3} (ha : a ∈ ptsF3) : sub3 (add3 a b) b = a := by
  rcases a with ⟨x, y, z⟩; obtain ⟨hx, hy, hz⟩ := mem_ptsF3.mp ha; dsimp only at hx hy hz
  unfold sub3 add3 neg3; simp only [Prod.mk.injEq]; omega

theorem add3_sub3_cancel {a b : Pt3} (ha : a ∈ ptsF3) : add3 (sub3 a b) b = a := by
  rcases a with ⟨x, y, z⟩; obtain ⟨hx, hy, hz⟩ := mem_ptsF3.mp ha; dsimp only at hx hy hz
  unfold sub3 add3 neg3; simp only [Prod.mk.injEq]; omega

private theorem add3_aff_sum (a b0 c b1 d b2 : Pt3) :
    add3 (add3 (add3 a b0) (add3 c b1)) (add3 d b2) =
    add3 (add3 (add3 a c) d) (add3 (add3 b0 b1) b2) := by
  unfold add3; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩

theorem isMid3_3_iff {a c b : Pt3} (ha : a ∈ ptsF3) (hb : b ∈ ptsF3) (hc : c ∈ ptsF3) :
    isMid3 3 a c b = true ↔ add3 (add3 a b) c = (0, 0, 0) := by
  obtain ⟨ha1, ha2, ha3⟩ := mem_ptsF3.mp ha
  obtain ⟨hb1, hb2, hb3⟩ := mem_ptsF3.mp hb
  obtain ⟨hc1, hc2, hc3⟩ := mem_ptsF3.mp hc
  simp only [isMid3, add3, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  omega

/-- Flat 3×3 matrix over `𝔽_3` stored row-major. -/
structure Mat3 where
  m00 : Nat
  m01 : Nat
  m02 : Nat
  m10 : Nat
  m11 : Nat
  m12 : Nat
  m20 : Nat
  m21 : Nat
  m22 : Nat
  deriving DecidableEq, Repr

def matMulPt (M : Mat3) (p : Pt3) : Pt3 :=
  ((M.m00 * p.1 + M.m01 * p.2.1 + M.m02 * p.2.2) % 3,
   (M.m10 * p.1 + M.m11 * p.2.1 + M.m12 * p.2.2) % 3,
   (M.m20 * p.1 + M.m21 * p.2.1 + M.m22 * p.2.2) % 3)

def affApply (M : Mat3) (b p : Pt3) : Pt3 := add3 (matMulPt M p) b

def matMul (A B : Mat3) : Mat3 :=
  ⟨(A.m00 * B.m00 + A.m01 * B.m10 + A.m02 * B.m20) % 3,
   (A.m00 * B.m01 + A.m01 * B.m11 + A.m02 * B.m21) % 3,
   (A.m00 * B.m02 + A.m01 * B.m12 + A.m02 * B.m22) % 3,
   (A.m10 * B.m00 + A.m11 * B.m10 + A.m12 * B.m20) % 3,
   (A.m10 * B.m01 + A.m11 * B.m11 + A.m12 * B.m21) % 3,
   (A.m10 * B.m02 + A.m11 * B.m12 + A.m12 * B.m22) % 3,
   (A.m20 * B.m00 + A.m21 * B.m10 + A.m22 * B.m20) % 3,
   (A.m20 * B.m01 + A.m21 * B.m11 + A.m22 * B.m21) % 3,
   (A.m20 * B.m02 + A.m21 * B.m12 + A.m22 * B.m22) % 3⟩

theorem matMulPt_mem (M : Mat3) (p : Pt3) : matMulPt M p ∈ ptsF3 :=
  mem_ptsF3.mpr ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

theorem affApply_mem (M : Mat3) (b p : Pt3) : affApply M b p ∈ ptsF3 := add3_mem _ _

private theorem mod3_mul_mod (a b : Nat) : (a * (b % 3)) % 3 = (a * b) % 3 := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mod3_mod_mul (a b : Nat) : ((a % 3) * b) % 3 = (a * b) % 3 := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem matMulPt_add (M : Mat3) (a b : Pt3) :
    matMulPt M (add3 a b) = add3 (matMulPt M a) (matMulPt M b) := by
  have hrow : ∀ r0 r1 r2 : Nat,
      (r0 * ((a.1 + b.1) % 3) + r1 * ((a.2.1 + b.2.1) % 3) + r2 * ((a.2.2 + b.2.2) % 3)) % 3 =
      ((r0 * a.1 + r1 * a.2.1 + r2 * a.2.2) % 3 + (r0 * b.1 + r1 * b.2.1 + r2 * b.2.2) % 3) % 3 := by
    intro r0 r1 r2
    have h1 : (r0 * ((a.1 + b.1) % 3) + r1 * ((a.2.1 + b.2.1) % 3) + r2 * ((a.2.2 + b.2.2) % 3)) % 3 =
        ((r0 * ((a.1 + b.1) % 3)) % 3 + (r1 * ((a.2.1 + b.2.1) % 3)) % 3 + (r2 * ((a.2.2 + b.2.2) % 3)) % 3) % 3 := by omega
    rw [h1, mod3_mul_mod, mod3_mul_mod, mod3_mul_mod]
    have h2 : ((r0 * (a.1 + b.1)) % 3 + (r1 * (a.2.1 + b.2.1)) % 3 + (r2 * (a.2.2 + b.2.2)) % 3) % 3 =
        (r0 * (a.1 + b.1) + r1 * (a.2.1 + b.2.1) + r2 * (a.2.2 + b.2.2)) % 3 := by omega
    rw [h2]
    have h3 : r0 * (a.1 + b.1) + r1 * (a.2.1 + b.2.1) + r2 * (a.2.2 + b.2.2) =
        (r0 * a.1 + r1 * a.2.1 + r2 * a.2.2) + (r0 * b.1 + r1 * b.2.1 + r2 * b.2.2) := by
      simp only [Nat.mul_add]; omega
    rw [h3]; omega
  unfold matMulPt add3; simp only [Prod.mk.injEq]
  exact ⟨hrow _ _ _, hrow _ _ _, hrow _ _ _⟩

theorem matMulPt_zero (M : Mat3) : matMulPt M (0, 0, 0) = (0, 0, 0) := by
  unfold matMulPt; simp

theorem matMulPt_neg (M : Mat3) (p : Pt3) : matMulPt M (neg3 p) = neg3 (matMulPt M p) := by
  have h1 := matMulPt_add M p (neg3 p)
  rw [add3_neg3_self, matMulPt_zero] at h1
  have hm := matMulPt_mem M (neg3 p)
  have h2 := matMulPt_mem M p
  cases hA : matMulPt M p with | mk ax ayz => cases ayz with | mk ay az =>
  cases hB : matMulPt M (neg3 p) with | mk bx byz => cases byz with | mk by_ bz =>
  rw [hA] at h2 h1; rw [hB] at hm h1
  obtain ⟨a1, a2, a3⟩ := mem_ptsF3.mp h2; dsimp only at a1 a2 a3
  obtain ⟨b1, b2, b3⟩ := mem_ptsF3.mp hm; dsimp only at b1 b2 b3
  unfold add3 at h1; unfold neg3; simp only [Prod.mk.injEq] at h1 ⊢; omega

theorem matMulPt_comp (A B : Mat3) (p : Pt3) :
    matMulPt (matMul A B) p = matMulPt A (matMulPt B p) := by
  have hrow : ∀ r0 r1 r2 : Nat,
      (((r0 * B.m00 + r1 * B.m10 + r2 * B.m20) % 3) * p.1 +
       ((r0 * B.m01 + r1 * B.m11 + r2 * B.m21) % 3) * p.2.1 +
       ((r0 * B.m02 + r1 * B.m12 + r2 * B.m22) % 3) * p.2.2) % 3 =
      (r0 * ((B.m00 * p.1 + B.m01 * p.2.1 + B.m02 * p.2.2) % 3) +
       r1 * ((B.m10 * p.1 + B.m11 * p.2.1 + B.m12 * p.2.2) % 3) +
       r2 * ((B.m20 * p.1 + B.m21 * p.2.1 + B.m22 * p.2.2) % 3)) % 3 := by
    intro r0 r1 r2
    have hL : (((r0 * B.m00 + r1 * B.m10 + r2 * B.m20) % 3) * p.1 +
        ((r0 * B.m01 + r1 * B.m11 + r2 * B.m21) % 3) * p.2.1 +
        ((r0 * B.m02 + r1 * B.m12 + r2 * B.m22) % 3) * p.2.2) % 3 =
        ((r0 * B.m00 + r1 * B.m10 + r2 * B.m20) * p.1 +
         (r0 * B.m01 + r1 * B.m11 + r2 * B.m21) * p.2.1 +
         (r0 * B.m02 + r1 * B.m12 + r2 * B.m22) * p.2.2) % 3 := by
      have s1 : (((r0 * B.m00 + r1 * B.m10 + r2 * B.m20) % 3) * p.1 +
          ((r0 * B.m01 + r1 * B.m11 + r2 * B.m21) % 3) * p.2.1 +
          ((r0 * B.m02 + r1 * B.m12 + r2 * B.m22) % 3) * p.2.2) % 3 =
          ((((r0 * B.m00 + r1 * B.m10 + r2 * B.m20) % 3) * p.1) % 3 +
           (((r0 * B.m01 + r1 * B.m11 + r2 * B.m21) % 3) * p.2.1) % 3 +
           (((r0 * B.m02 + r1 * B.m12 + r2 * B.m22) % 3) * p.2.2) % 3) % 3 := by omega
      rw [s1, mod3_mod_mul, mod3_mod_mul, mod3_mod_mul]; omega
    have hR : (r0 * ((B.m00 * p.1 + B.m01 * p.2.1 + B.m02 * p.2.2) % 3) +
        r1 * ((B.m10 * p.1 + B.m11 * p.2.1 + B.m12 * p.2.2) % 3) +
        r2 * ((B.m20 * p.1 + B.m21 * p.2.1 + B.m22 * p.2.2) % 3)) % 3 =
        (r0 * (B.m00 * p.1 + B.m01 * p.2.1 + B.m02 * p.2.2) +
         r1 * (B.m10 * p.1 + B.m11 * p.2.1 + B.m12 * p.2.2) +
         r2 * (B.m20 * p.1 + B.m21 * p.2.1 + B.m22 * p.2.2)) % 3 := by
      have s1 : (r0 * ((B.m00 * p.1 + B.m01 * p.2.1 + B.m02 * p.2.2) % 3) +
          r1 * ((B.m10 * p.1 + B.m11 * p.2.1 + B.m12 * p.2.2) % 3) +
          r2 * ((B.m20 * p.1 + B.m21 * p.2.1 + B.m22 * p.2.2) % 3)) % 3 =
          ((r0 * ((B.m00 * p.1 + B.m01 * p.2.1 + B.m02 * p.2.2) % 3)) % 3 +
           (r1 * ((B.m10 * p.1 + B.m11 * p.2.1 + B.m12 * p.2.2) % 3)) % 3 +
           (r2 * ((B.m20 * p.1 + B.m21 * p.2.1 + B.m22 * p.2.2) % 3)) % 3) % 3 := by omega
      rw [s1, mod3_mul_mod, mod3_mul_mod, mod3_mul_mod]; omega
    rw [hL, hR]; congr 1
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
  unfold matMulPt matMul; simp only [Prod.mk.injEq]
  exact ⟨hrow _ _ _, hrow _ _ _, hrow _ _ _⟩

/-- Certified invertible `GL(3, 3)` linear transformation carrying its exact inverse. -/
structure GL3 where
  M : Mat3
  inv : Mat3
  hleft : ∀ p ∈ ptsF3, matMulPt inv (matMulPt M p) = p
  hright : ∀ p ∈ ptsF3, matMulPt M (matMulPt inv p) = p

def GL3.ofCheck (M inv : Mat3)
    (hl : ptsF3.all (fun p => decide (matMulPt inv (matMulPt M p) = p)) = true)
    (hr : ptsF3.all (fun p => decide (matMulPt M (matMulPt inv p) = p)) = true) : GL3 :=
  ⟨M, inv,
   fun p hp => of_decide_eq_true (List.all_eq_true.mp hl p hp),
   fun p hp => of_decide_eq_true (List.all_eq_true.mp hr p hp)⟩

def GL3.comp (A B : GL3) : GL3 where
  M := matMul A.M B.M
  inv := matMul B.inv A.inv
  hleft := fun p hp => by
    rw [matMulPt_comp, matMulPt_comp, A.hleft _ (matMulPt_mem _ _), B.hleft _ hp]
  hright := fun p hp => by
    rw [matMulPt_comp, matMulPt_comp, B.hright _ (matMulPt_mem _ _), A.hright _ hp]

def GL3.symm (A : GL3) : GL3 := ⟨A.inv, A.M, A.hright, A.hleft⟩

def GL3.id : GL3 :=
  GL3.ofCheck ⟨1,0,0, 0,1,0, 0,0,1⟩ ⟨1,0,0, 0,1,0, 0,0,1⟩ (by decide) (by decide)

def affInvPt (A : GL3) (b p : Pt3) : Pt3 := matMulPt A.inv (sub3 p b)

theorem affInvPt_affApply (A : GL3) (b p : Pt3) (hp : p ∈ ptsF3) :
    affInvPt A b (affApply A.M b p) = p := by
  unfold affInvPt affApply
  rw [sub3_add3_cancel (matMulPt_mem _ _), A.hleft p hp]

theorem affApply_affInvPt (A : GL3) (b p : Pt3) (hp : p ∈ ptsF3) :
    affApply A.M b (affInvPt A b p) = p := by
  unfold affInvPt affApply
  rw [A.hright _ (sub3_mem _ _), add3_sub3_cancel hp]

/-- Pushforward of a subset `T : Pt3 → Bool` under `p ↦ A.M * p + b`. -/
def affImg (A : GL3) (b : Pt3) (T : Pt3 → Bool) : Pt3 → Bool :=
  fun q => T (affInvPt A b q)

theorem affImg_apply (A : GL3) (b : Pt3) (T : Pt3 → Bool) (p : Pt3) (hp : p ∈ ptsF3) :
    affImg A b T (affApply A.M b p) = T p := by
  unfold affImg; rw [affInvPt_affApply A b p hp]

theorem affImg_count (A : GL3) (b : Pt3) (T : Pt3 → Bool) :
    count3 3 (affImg A b T) = count3 3 T := by
  unfold count3
  exact countList_bijection ptsF3 ptsF3 (nodup_grid3Pts 3) (nodup_grid3Pts 3)
    (affInvPt A b) (affApply A.M b)
    (fun q _ => matMulPt_mem _ _)
    (fun p _ => affApply_mem _ _ _)
    (fun q hq => affApply_affInvPt A b q hq)
    (fun p hp => affInvPt_affApply A b p hp)
    (affImg A b T) T (fun _ _ => rfl)

theorem affImg_isCapF3 (A : GL3) (b : Pt3) {T : Pt3 → Bool} (hcap : IsCapF3 T) :
    IsCapF3 (affImg A b T) := by
  intro p hp q hq r hr htp htq htr hne hmid
  have hp' : affInvPt A b p ∈ ptsF3 := matMulPt_mem _ _
  have hq' : affInvPt A b q ∈ ptsF3 := matMulPt_mem _ _
  have hr' : affInvPt A b r ∈ ptsF3 := matMulPt_mem _ _
  have hne' : affInvPt A b p ≠ affInvPt A b r := fun heq =>
    hne (by rw [← affApply_affInvPt A b p hp, ← affApply_affInvPt A b r hr, heq])
  have hsum : add3 (add3 p q) r = (0, 0, 0) := (isMid3_3_iff hp hq hr).mp hmid
  have hsum' : add3 (add3 (affInvPt A b p) (affInvPt A b q)) (affInvPt A b r) = (0, 0, 0) := by
    unfold affInvPt
    rw [← matMulPt_add, ← matMulPt_add]
    have h3b : add3 (add3 (sub3 p b) (sub3 q b)) (sub3 r b) = add3 (add3 p q) r := by
      unfold sub3 add3 neg3; simp only [Prod.mk.injEq]; omega
    rw [h3b, hsum, matMulPt_zero]
  exact hcap _ hp' _ hq' _ hr' htp htq htr hne' ((isMid3_3_iff hp' hq' hr').mpr hsum')

theorem affImg_comp (A B : GL3) (bA bB : Pt3) (T : Pt3 → Bool) (p : Pt3) (_hp : p ∈ ptsF3) :
    affImg A bA (affImg B bB T) p = affImg (A.comp B) (add3 (matMulPt A.M bB) bA) T p := by
  unfold affImg affInvPt GL3.comp
  congr 1
  rw [matMulPt_comp]
  have hbb : sub3 (matMulPt A.inv (sub3 p bA)) bB =
      sub3 (matMulPt A.inv (sub3 p bA)) (add3 bB (0, 0, 0)) := by
    unfold sub3 add3 neg3; simp only [Prod.mk.injEq]; omega
  have hmB : matMulPt A.M (add3 bB (0, 0, 0)) = matMulPt A.M bB := by
    unfold matMulPt add3; simp only [Prod.mk.injEq]
    exact ⟨by rw [Nat.add_zero, Nat.add_zero, Nat.add_zero];
              have := mod3_mul_mod A.M.m00 bB.1; have := mod3_mul_mod A.M.m01 bB.2.1;
              have := mod3_mul_mod A.M.m02 bB.2.2; omega,
           by rw [Nat.add_zero, Nat.add_zero, Nat.add_zero];
              have := mod3_mul_mod A.M.m10 bB.1; have := mod3_mul_mod A.M.m11 bB.2.1;
              have := mod3_mul_mod A.M.m12 bB.2.2; omega,
           by rw [Nat.add_zero, Nat.add_zero, Nat.add_zero];
              have := mod3_mul_mod A.M.m20 bB.1; have := mod3_mul_mod A.M.m21 bB.2.1;
              have := mod3_mul_mod A.M.m22 bB.2.2; omega⟩
  rw [hbb, ← hmB]
  have hsub2 : sub3 (sub3 p bA) (matMulPt A.M (add3 bB (0, 0, 0))) =
      sub3 p (add3 (matMulPt A.M (add3 bB (0, 0, 0))) bA) := by
    unfold sub3 add3 neg3; simp only [Prod.mk.injEq]; omega
  rw [← hsub2]; congr 1
  unfold sub3
  have hL : matMulPt A.inv (add3 (sub3 p bA) (neg3 (matMulPt A.M (add3 bB (0, 0, 0))))) =
      add3 (matMulPt A.inv (sub3 p bA)) (neg3 (add3 bB (0, 0, 0))) := by
    rw [matMulPt_add, matMulPt_neg, A.hleft _ (add3_mem bB (0, 0, 0))]
  exact hL.symm

/-! ## Section 2. Cross-Fibre Midpoint Core & Symmetry Transport -/

/-- A nonempty cross-fibre midpoint core inside `(F0, F1, F2)` with carry vector `w ∈ 𝔽_3^3`. -/
def CrossCore (F0 F1 F2 : Pt3 → Bool) (w : Pt3) : Prop :=
  ∃ K0 K1 K2 : Pt3 → Bool,
    (∀ u ∈ ptsF3, K0 u = true → F0 u = true) ∧
    (∀ u ∈ ptsF3, K1 u = true → F1 u = true) ∧
    (∀ u ∈ ptsF3, K2 u = true → F2 u = true) ∧
    (∃ u ∈ ptsF3, K0 u = true ∨ K1 u = true ∨ K2 u = true) ∧
    (∀ u ∈ ptsF3, K0 u = true → ∃ y ∈ ptsF3, ∃ z ∈ ptsF3,
      K1 y = true ∧ K2 z = true ∧ add3 (add3 u y) z = neg3 w) ∧
    (∀ y ∈ ptsF3, K1 y = true → ∃ u ∈ ptsF3, ∃ z ∈ ptsF3,
      K0 u = true ∧ K2 z = true ∧ add3 (add3 u y) z = (0, 0, 0)) ∧
    (∀ z ∈ ptsF3, K2 z = true → ∃ u ∈ ptsF3, ∃ y ∈ ptsF3,
      K0 u = true ∧ K1 y = true ∧ add3 (add3 u y) z = w)

/-- If the three `z mod 3` fibres of `S ⊆ C_3^2 × C_9` have a cross-fibre core at `w = (0, 0, 1)`,
    then `S` is NOT midpoint-reducible on `C_3^2 × C_9`! -/
theorem crossCore_implies_not_reducible (S : Pt3 → Bool)
    (hcore : CrossCore
      (fun p => S (p.1, p.2.1, 3 * p.2.2))
      (fun p => S (p.1, p.2.1, 3 * p.2.2 + 1))
      (fun p => S (p.1, p.2.1, 3 * p.2.2 + 2)) (0, 0, 1)) :
    ¬ IsMidpointReducible c3c3c9Space S := by
  intro hred
  obtain ⟨K0, K1, K2, hs0, hs1, hs2, ⟨u0, hu0, hne⟩, hc0, hc1, hc2⟩ := hcore
  let K : Pt3 → Bool := fun p =>
    match p.2.2 % 3 with
    | 0 => K0 (p.1, p.2.1, p.2.2 / 3)
    | 1 => K1 (p.1, p.2.1, p.2.2 / 3)
    | _ => K2 (p.1, p.2.1, p.2.2 / 3)
  apply hred K
  · intro p hp hkp
    rcases p with ⟨x, y, z⟩
    obtain ⟨hx, hy, hz⟩ := mem_grid339Pts.mp hp; dsimp only at hx hy hz
    have hq : (x, y, z / 3) ∈ ptsF3 := mem_ptsF3_mk hx hy (by omega)
    have hmod : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
    rcases hmod with hm | hm | hm
    · simp only [K, hm] at hkp
      have hS := hs0 _ hq hkp; dsimp only at hS
      have hz' : 3 * (z / 3) = z := by omega
      rwa [hz'] at hS
    · simp only [K, hm] at hkp
      have hS := hs1 _ hq hkp; dsimp only at hS
      have hz' : 3 * (z / 3) + 1 = z := by omega
      rwa [hz'] at hS
    · simp only [K, hm] at hkp
      have hS := hs2 _ hq hkp; dsimp only at hS
      have hz' : 3 * (z / 3) + 2 = z := by omega
      rwa [hz'] at hS
  · constructor
    · obtain ⟨hx, hy, hz⟩ := mem_ptsF3.mp hu0
      rcases hne with h0 | h1 | h2
      · refine ⟨(u0.1, u0.2.1, 3 * u0.2.2), mem_grid339Pts_mk hx hy (by omega), ?_⟩
        have m1 : (3 * u0.2.2) % 3 = 0 := by omega
        have d1 : (3 * u0.2.2) / 3 = u0.2.2 := by omega
        simp only [K, m1, d1]; exact h0
      · refine ⟨(u0.1, u0.2.1, 3 * u0.2.2 + 1), mem_grid339Pts_mk hx hy (by omega), ?_⟩
        have m1 : (3 * u0.2.2 + 1) % 3 = 1 := by omega
        have d1 : (3 * u0.2.2 + 1) / 3 = u0.2.2 := by omega
        simp only [K, m1, d1]; exact h1
      · refine ⟨(u0.1, u0.2.1, 3 * u0.2.2 + 2), mem_grid339Pts_mk hx hy (by omega), ?_⟩
        have m1 : (3 * u0.2.2 + 2) % 3 = 2 := by omega
        have d1 : (3 * u0.2.2 + 2) / 3 = u0.2.2 := by omega
        simp only [K, m1, d1]; exact h2
    · intro p hp hkp
      rcases p with ⟨x, y, z⟩
      obtain ⟨hx, hy, hz⟩ := mem_grid339Pts.mp hp; dsimp only at hx hy hz
      have hq : (x, y, z / 3) ∈ ptsF3 := mem_ptsF3_mk hx hy (by omega)
      have hmod : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
      rcases hmod with hm | hm | hm
      · simp only [K, hm] at hkp
        obtain ⟨a, ha, b, hb, hka, hkb, heq⟩ := hc0 _ hq hkp
        obtain ⟨ha1, ha2, ha3⟩ := mem_ptsF3.mp ha
        obtain ⟨hb1, hb2, hb3⟩ := mem_ptsF3.mp hb
        refine ⟨(a.1, a.2.1, 3 * a.2.2 + 1), mem_grid339Pts_mk ha1 ha2 (by omega),
                (b.1, b.2.1, 3 * b.2.2 + 2), mem_grid339Pts_mk hb1 hb2 (by omega), ?_, ?_, ?_, ?_⟩
        · have m1 : (3 * a.2.2 + 1) % 3 = 1 := by omega
          have d1 : (3 * a.2.2 + 1) / 3 = a.2.2 := by omega
          simp only [K, m1, d1]; exact hka
        · have m2 : (3 * b.2.2 + 2) % 3 = 2 := by omega
          have d2 : (3 * b.2.2 + 2) / 3 = b.2.2 := by omega
          simp only [K, m2, d2]; exact hkb
        · intro heq'; have := congrArg (fun t => t.2.2) heq'; simp only at this; omega
        · simp only [c3c3c9Space, isMid339, Bool.and_eq_true, decide_eq_true_eq]
          unfold add3 neg3 at heq; simp only [Prod.mk.injEq] at heq
          exact ⟨⟨by omega, by omega⟩, by omega⟩
      · simp only [K, hm] at hkp
        obtain ⟨a, ha, b, hb, hka, hkb, heq⟩ := hc1 _ hq hkp
        obtain ⟨ha1, ha2, ha3⟩ := mem_ptsF3.mp ha
        obtain ⟨hb1, hb2, hb3⟩ := mem_ptsF3.mp hb
        refine ⟨(a.1, a.2.1, 3 * a.2.2), mem_grid339Pts_mk ha1 ha2 (by omega),
                (b.1, b.2.1, 3 * b.2.2 + 2), mem_grid339Pts_mk hb1 hb2 (by omega), ?_, ?_, ?_, ?_⟩
        · have m1 : (3 * a.2.2) % 3 = 0 := by omega
          have d1 : (3 * a.2.2) / 3 = a.2.2 := by omega
          simp only [K, m1, d1]; exact hka
        · have m2 : (3 * b.2.2 + 2) % 3 = 2 := by omega
          have d2 : (3 * b.2.2 + 2) / 3 = b.2.2 := by omega
          simp only [K, m2, d2]; exact hkb
        · intro heq'; have := congrArg (fun t => t.2.2) heq'; simp only at this; omega
        · simp only [c3c3c9Space, isMid339, Bool.and_eq_true, decide_eq_true_eq]
          unfold add3 at heq; simp only [Prod.mk.injEq] at heq
          exact ⟨⟨by omega, by omega⟩, by omega⟩
      · simp only [K, hm] at hkp
        obtain ⟨a, ha, b, hb, hka, hkb, heq⟩ := hc2 _ hq hkp
        obtain ⟨ha1, ha2, ha3⟩ := mem_ptsF3.mp ha
        obtain ⟨hb1, hb2, hb3⟩ := mem_ptsF3.mp hb
        refine ⟨(a.1, a.2.1, 3 * a.2.2), mem_grid339Pts_mk ha1 ha2 (by omega),
                (b.1, b.2.1, 3 * b.2.2 + 1), mem_grid339Pts_mk hb1 hb2 (by omega), ?_, ?_, ?_, ?_⟩
        · have m1 : (3 * a.2.2) % 3 = 0 := by omega
          have d1 : (3 * a.2.2) / 3 = a.2.2 := by omega
          simp only [K, m1, d1]; exact hka
        · have m2 : (3 * b.2.2 + 1) % 3 = 1 := by omega
          have d2 : (3 * b.2.2 + 1) / 3 = b.2.2 := by omega
          simp only [K, m2, d2]; exact hkb
        · intro heq'; have := congrArg (fun t => t.2.2) heq'; simp only at this; omega
        · simp only [c3c3c9Space, isMid339, Bool.and_eq_true, decide_eq_true_eq]
          unfold add3 at heq; simp only [Prod.mk.injEq] at heq
          exact ⟨⟨by omega, by omega⟩, by omega⟩

/-- Affine transport of `CrossCore` under `(M, b0, b1, b2)` with `b0 + b1 + b2 = 0 (mod 3)`. -/
theorem crossCore_aff_pullback (A : GL3) (b0 b1 b2 : Pt3)
    (hb : add3 (add3 b0 b1) b2 = (0, 0, 0))
    (F0 F1 F2 : Pt3 → Bool) (w : Pt3) (hw : w ∈ ptsF3)
    (hcore : CrossCore (affImg A b0 F0) (affImg A b1 F1) (affImg A b2 F2) (matMulPt A.M w)) :
    CrossCore F0 F1 F2 w := by
  obtain ⟨K0, K1, K2, hs0, hs1, hs2, ⟨u0, hu0, hne⟩, hc0, hc1, hc2⟩ := hcore
  refine ⟨fun p => K0 (affApply A.M b0 p),
          fun p => K1 (affApply A.M b1 p),
          fun p => K2 (affApply A.M b2 p), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu hku; have := hs0 _ (affApply_mem _ _ _) hku; rwa [affImg_apply A b0 F0 u hu] at this
  · intro u hu hku; have := hs1 _ (affApply_mem _ _ _) hku; rwa [affImg_apply A b1 F1 u hu] at this
  · intro u hu hku; have := hs2 _ (affApply_mem _ _ _) hku; rwa [affImg_apply A b2 F2 u hu] at this
  · rcases hne with h0 | h1 | h2
    · exact ⟨affInvPt A b0 u0, matMulPt_mem _ _, Or.inl (by dsimp only; rw [affApply_affInvPt A b0 u0 hu0]; exact h0)⟩
    · exact ⟨affInvPt A b1 u0, matMulPt_mem _ _, Or.inr (Or.inl (by dsimp only; rw [affApply_affInvPt A b1 u0 hu0]; exact h1))⟩
    · exact ⟨affInvPt A b2 u0, matMulPt_mem _ _, Or.inr (Or.inr (by dsimp only; rw [affApply_affInvPt A b2 u0 hu0]; exact h2))⟩
  · intro u hu hku
    obtain ⟨y', hy', z', hz', hky', hkz', heq⟩ := hc0 _ (affApply_mem _ _ _) hku
    refine ⟨affInvPt A b1 y', matMulPt_mem _ _, affInvPt A b2 z', matMulPt_mem _ _,
            by dsimp only; rw [affApply_affInvPt A b1 y' hy']; exact hky',
            by dsimp only; rw [affApply_affInvPt A b2 z' hz']; exact hkz', ?_⟩
    have heq' : matMulPt A.M (add3 (add3 u (affInvPt A b1 y')) (affInvPt A b2 z')) = matMulPt A.M (neg3 w) := by
      rw [matMulPt_add, matMulPt_add, matMulPt_neg]
      have h1 : add3 (add3 (affApply A.M b0 u) y') z' =
          add3 (add3 (add3 (matMulPt A.M u) (matMulPt A.M (affInvPt A b1 y'))) (matMulPt A.M (affInvPt A b2 z')))
               (add3 (add3 b0 b1) b2) := by
        have ey := affApply_affInvPt A b1 y' hy'
        have ez := affApply_affInvPt A b2 z' hz'
        have hsum := add3_aff_sum (matMulPt A.M u) b0 (matMulPt A.M (affInvPt A b1 y')) b1 (matMulPt A.M (affInvPt A b2 z')) b2
        change add3 (add3 (affApply A.M b0 u) (affApply A.M b1 (affInvPt A b1 y'))) (affApply A.M b2 (affInvPt A b2 z')) = _ at hsum
        rw [ey, ez] at hsum; exact hsum
      rw [hb, add3_zero_right (add3_mem _ _)] at h1
      rw [← h1]; exact heq
    have := congrArg (matMulPt A.inv) heq'
    rwa [A.hleft _ (add3_mem _ _), A.hleft _ (neg3_mem _)] at this
  · intro y hy hky
    obtain ⟨u', hu', z', hz', hku', hkz', heq⟩ := hc1 _ (affApply_mem _ _ _) hky
    refine ⟨affInvPt A b0 u', matMulPt_mem _ _, affInvPt A b2 z', matMulPt_mem _ _,
            by dsimp only; rw [affApply_affInvPt A b0 u' hu']; exact hku',
            by dsimp only; rw [affApply_affInvPt A b2 z' hz']; exact hkz', ?_⟩
    have heq' : matMulPt A.M (add3 (add3 (affInvPt A b0 u') y) (affInvPt A b2 z')) = matMulPt A.M (0, 0, 0) := by
      rw [matMulPt_add, matMulPt_add, matMulPt_zero]
      have h1 : add3 (add3 u' (affApply A.M b1 y)) z' =
          add3 (add3 (add3 (matMulPt A.M (affInvPt A b0 u')) (matMulPt A.M y)) (matMulPt A.M (affInvPt A b2 z')))
               (add3 (add3 b0 b1) b2) := by
        have eu := affApply_affInvPt A b0 u' hu'
        have ez := affApply_affInvPt A b2 z' hz'
        have hsum := add3_aff_sum (matMulPt A.M (affInvPt A b0 u')) b0 (matMulPt A.M y) b1 (matMulPt A.M (affInvPt A b2 z')) b2
        change add3 (add3 (affApply A.M b0 (affInvPt A b0 u')) (affApply A.M b1 y)) (affApply A.M b2 (affInvPt A b2 z')) = _ at hsum
        rw [eu, ez] at hsum; exact hsum
      rw [hb, add3_zero_right (add3_mem _ _)] at h1
      rw [← h1]; exact heq
    have := congrArg (matMulPt A.inv) heq'
    rwa [A.hleft _ (add3_mem _ _), matMulPt_zero] at this
  · intro z hz hkz
    obtain ⟨u', hu', y', hy', hku', hky', heq⟩ := hc2 _ (affApply_mem _ _ _) hkz
    refine ⟨affInvPt A b0 u', matMulPt_mem _ _, affInvPt A b1 y', matMulPt_mem _ _,
            by dsimp only; rw [affApply_affInvPt A b0 u' hu']; exact hku',
            by dsimp only; rw [affApply_affInvPt A b1 y' hy']; exact hky', ?_⟩
    have heq' : matMulPt A.M (add3 (add3 (affInvPt A b0 u') (affInvPt A b1 y')) z) = matMulPt A.M w := by
      rw [matMulPt_add, matMulPt_add]
      have h1 : add3 (add3 u' y') (affApply A.M b2 z) =
          add3 (add3 (add3 (matMulPt A.M (affInvPt A b0 u')) (matMulPt A.M (affInvPt A b1 y'))) (matMulPt A.M z))
               (add3 (add3 b0 b1) b2) := by
        have eu := affApply_affInvPt A b0 u' hu'
        have ey := affApply_affInvPt A b1 y' hy'
        have hsum := add3_aff_sum (matMulPt A.M (affInvPt A b0 u')) b0 (matMulPt A.M (affInvPt A b1 y')) b1 (matMulPt A.M z) b2
        change add3 (add3 (affApply A.M b0 (affInvPt A b0 u')) (affApply A.M b1 (affInvPt A b1 y'))) (affApply A.M b2 z) = _ at hsum
        rw [eu, ey] at hsum; exact hsum
      rw [hb, add3_zero_right (add3_mem _ _)] at h1
      rw [← h1]; exact heq
    have := congrArg (matMulPt A.inv) heq'
    rwa [A.hleft _ (add3_mem _ _), A.hleft _ hw] at this

theorem crossCore_congr {F0 F1 F2 G0 G1 G2 : Pt3 → Bool} {w : Pt3}
    (h0 : ∀ u ∈ ptsF3, F0 u = G0 u) (h1 : ∀ u ∈ ptsF3, F1 u = G1 u) (h2 : ∀ u ∈ ptsF3, F2 u = G2 u)
    (hc : CrossCore G0 G1 G2 w) : CrossCore F0 F1 F2 w := by
  obtain ⟨K0, K1, K2, hs0, hs1, hs2, hne, hc0, hc1, hc2⟩ := hc
  exact ⟨K0, K1, K2,
    fun u hu h => by rw [h0 u hu]; exact hs0 u hu h,
    fun u hu h => by rw [h1 u hu]; exact hs1 u hu h,
    fun u hu h => by rw [h2 u hu]; exact hs2 u hu h,
    hne, hc0, hc1, hc2⟩

/-- Swap-negation symmetry `(u0, u1, u2) ↦ (-u2, -u1, -u0)` preserves `w` and negates `F1` while swapping `F0 ↔ -F2`! -/
theorem crossCore_swap_neg (F0 F1 F2 : Pt3 → Bool) (w : Pt3) (hw : w ∈ ptsF3)
    (hc : CrossCore (fun p => F2 (neg3 p)) (fun p => F1 (neg3 p)) (fun p => F0 (neg3 p)) w) :
    CrossCore F0 F1 F2 w := by
  obtain ⟨K0, K1, K2, hs0, hs1, hs2, ⟨u0, hu0, hne⟩, hc0, hc1, hc2⟩ := hc
  refine ⟨fun p => K2 (neg3 p), fun p => K1 (neg3 p), fun p => K0 (neg3 p), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu h; have h1 := hs2 _ (neg3_mem u) h; dsimp only at h1; rwa [neg3_neg3 hu] at h1
  · intro u hu h; have h1 := hs1 _ (neg3_mem u) h; dsimp only at h1; rwa [neg3_neg3 hu] at h1
  · intro u hu h; have h1 := hs0 _ (neg3_mem u) h; dsimp only at h1; rwa [neg3_neg3 hu] at h1
  · rcases hne with h0 | h1 | h2
    · exact ⟨neg3 u0, neg3_mem u0, Or.inr (Or.inr (by dsimp only; rw [neg3_neg3 hu0]; exact h0))⟩
    · exact ⟨neg3 u0, neg3_mem u0, Or.inr (Or.inl (by dsimp only; rw [neg3_neg3 hu0]; exact h1))⟩
    · exact ⟨neg3 u0, neg3_mem u0, Or.inl (by dsimp only; rw [neg3_neg3 hu0]; exact h2)⟩
  · intro u hu hku
    obtain ⟨z', hz', y', hy', hkz', hky', heq⟩ := hc2 _ (neg3_mem u) hku
    refine ⟨neg3 y', neg3_mem y', neg3 z', neg3_mem z',
            by dsimp only; rw [neg3_neg3 hy']; exact hky',
            by dsimp only; rw [neg3_neg3 hz']; exact hkz', ?_⟩
    have := congrArg neg3 heq
    rw [neg3_add3, neg3_add3, neg3_neg3 hu] at this
    rw [← this]; unfold add3 neg3; simp only [Prod.mk.injEq]; omega
  · intro y hy hky
    obtain ⟨z', hz', u', hu', hkz', hku', heq⟩ := hc1 _ (neg3_mem y) hky
    refine ⟨neg3 u', neg3_mem u', neg3 z', neg3_mem z',
            by dsimp only; rw [neg3_neg3 hu']; exact hku',
            by dsimp only; rw [neg3_neg3 hz']; exact hkz', ?_⟩
    have := congrArg neg3 heq
    rw [neg3_add3, neg3_add3, neg3_neg3 hy] at this
    have h0 : neg3 (0, 0, 0) = (0, 0, 0) := rfl
    rw [h0] at this; rw [← this]; unfold add3 neg3; simp only [Prod.mk.injEq]; omega
  · intro z hz hkz
    obtain ⟨y', hy', u', hu', hky', hku', heq⟩ := hc0 _ (neg3_mem z) hkz
    refine ⟨neg3 u', neg3_mem u', neg3 y', neg3_mem y',
            by dsimp only; rw [neg3_neg3 hu']; exact hku',
            by dsimp only; rw [neg3_neg3 hy']; exact hky', ?_⟩
    have := congrArg neg3 heq
    rw [neg3_add3, neg3_add3, neg3_neg3 hz, neg3_neg3 hw] at this
    rw [← this]; unfold add3 neg3; simp only [Prod.mk.injEq]; omega

/-! ## Section 3. 2D Slice Encoding (`0..511`) & `AGL(3, 3)` Uniqueness of 9-Caps -/

def pow2_9 : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
  | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | _ => 0

def bit9 (c i : Nat) : Bool := (c / pow2_9 i) % 2 == 1

def pop9 (c : Nat) : Nat :=
  listSum (List.range 9) (fun i => if bit9 c i then 1 else 0)

def sliceCode (T : Pt3 → Bool) (z : Nat) : Nat :=
  listSum (List.range 9) (fun i => if T (i / 3, i % 3, z) then pow2_9 i else 0)

private theorem bit9_sliceCode (T : Pt3 → Bool) (z : Nat) :
    sliceCode T z < 512 ∧
    (∀ i, i < 9 → bit9 (sliceCode T z) i = T (i / 3, i % 3, z)) ∧
    pop9 (sliceCode T z) = countList (List.range 9) (fun i => T (i / 3, i % 3, z)) := by
  have hexp : sliceCode T z =
      (if T (0, 0, z) then 1 else 0) + (if T (0, 1, z) then 2 else 0) +
      (if T (0, 2, z) then 4 else 0) + (if T (1, 0, z) then 8 else 0) +
      (if T (1, 1, z) then 16 else 0) + (if T (1, 2, z) then 32 else 0) +
      (if T (2, 0, z) then 64 else 0) + (if T (2, 1, z) then 128 else 0) +
      (if T (2, 2, z) then 256 else 0) := by
    have hr9 : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
    unfold sliceCode listSum; rw [hr9]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, pow2_9]
  let b0 := if T (0, 0, z) then 1 else 0
  let b1 := if T (0, 1, z) then 1 else 0
  let b2 := if T (0, 2, z) then 1 else 0
  let b3 := if T (1, 0, z) then 1 else 0
  let b4 := if T (1, 1, z) then 1 else 0
  let b5 := if T (1, 2, z) then 1 else 0
  let b6 := if T (2, 0, z) then 1 else 0
  let b7 := if T (2, 1, z) then 1 else 0
  let b8 := if T (2, 2, z) then 1 else 0
  have hcode : sliceCode T z = b0 + 2*b1 + 4*b2 + 8*b3 + 16*b4 + 32*b5 + 64*b6 + 128*b7 + 256*b8 := by
    rw [hexp]; dsimp only [b0, b1, b2, b3, b4, b5, b6, b7, b8]
    cases T (0,0,z) <;> cases T (0,1,z) <;> cases T (0,2,z) <;>
    cases T (1,0,z) <;> cases T (1,1,z) <;> cases T (1,2,z) <;>
    cases T (2,0,z) <;> cases T (2,1,z) <;> cases T (2,2,z) <;> rfl
  have hb0 : b0 ≤ 1 := by dsimp [b0]; cases T (0,0,z) <;> decide
  have hb1 : b1 ≤ 1 := by dsimp [b1]; cases T (0,1,z) <;> decide
  have hb2 : b2 ≤ 1 := by dsimp [b2]; cases T (0,2,z) <;> decide
  have hb3 : b3 ≤ 1 := by dsimp [b3]; cases T (1,0,z) <;> decide
  have hb4 : b4 ≤ 1 := by dsimp [b4]; cases T (1,1,z) <;> decide
  have hb5 : b5 ≤ 1 := by dsimp [b5]; cases T (1,2,z) <;> decide
  have hb6 : b6 ≤ 1 := by dsimp [b6]; cases T (2,0,z) <;> decide
  have hb7 : b7 ≤ 1 := by dsimp [b7]; cases T (2,1,z) <;> decide
  have hb8 : b8 ≤ 1 := by dsimp [b8]; cases T (2,2,z) <;> decide
  have hbit : ∀ i, i < 9 → bit9 (sliceCode T z) i = T (i / 3, i % 3, z) := by
    intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · unfold bit9 pow2_9; rw [hcode]
      first | (cases h : T (0,0,z) <;> simp [b0, h] <;> omega)
            | (cases h : T (0,1,z) <;> simp [b1, h] <;> omega)
            | (cases h : T (0,2,z) <;> simp [b2, h] <;> omega)
            | (cases h : T (1,0,z) <;> simp [b3, h] <;> omega)
            | (cases h : T (1,1,z) <;> simp [b4, h] <;> omega)
            | (cases h : T (1,2,z) <;> simp [b5, h] <;> omega)
            | (cases h : T (2,0,z) <;> simp [b6, h] <;> omega)
            | (cases h : T (2,1,z) <;> simp [b7, h] <;> omega)
            | (cases h : T (2,2,z) <;> simp [b8, h] <;> omega)
  refine ⟨by omega, hbit, ?_⟩
  unfold pop9 countList
  exact listSum_congr (fun i hi => by rw [hbit i (List.mem_range.mp hi)])

theorem planeCount_z_eq_pop9 (T : Pt3 → Bool) (z : Nat) (hz : z < 3) :
    planeCount T (0, 0, 1) z = pop9 (sliceCode T z) := by
  rw [(bit9_sliceCode T z).2.2]
  unfold planeCount countList onPlane
  have heq : listSum ptsF3 (fun u => if (T u && decide ((0 * u.1 + 0 * u.2.1 + 1 * u.2.2) % 3 = z)) = true then 1 else 0) =
      listSum (List.range 9) (fun i => if T (i / 3, i % 3, z) = true then 1 else 0) := by
    have hr9 : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
    have hpts : ptsF3 =
        [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,1,2),(0,2,0),(0,2,1),(0,2,2),
         (1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,1,2),(1,2,0),(1,2,1),(1,2,2),
         (2,0,0),(2,0,1),(2,0,2),(2,1,0),(2,1,1),(2,1,2),(2,2,0),(2,2,1),(2,2,2)] := by decide
    have hcases : z = 0 ∨ z = 1 ∨ z = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;>
    · rw [hpts, hr9]; unfold listSum
      simp [List.foldl_cons, List.foldl_nil]
  exact heq

def add3M : Nat → Nat → Nat
  | 0, b => b | 1, 0 => 1 | 1, 1 => 2 | 1, _ => 0
  | _, 0 => 2 | _, 1 => 0 | _, _ => 1

def neg3M : Nat → Nat | 0 => 0 | 1 => 2 | _ => 1

def third3M : Nat → Nat → Nat
  | 0, 0 => 0 | 0, 1 => 2 | 0, _ => 1
  | 1, 0 => 2 | 1, 1 => 1 | 1, _ => 0
  | _, 0 => 1 | _, 1 => 0 | _, _ => 2

def addP3 (a b : Pt3) : Pt3 := (add3M a.1 b.1, add3M a.2.1 b.2.1, add3M a.2.2 b.2.2)
def negP3 (a : Pt3) : Pt3 := (neg3M a.1, neg3M a.2.1, neg3M a.2.2)

def allP2 : List (Nat × Nat) := [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]

def allowedPts (l0 l1 : List (Nat × Nat)) : List (Nat × Nat) :=
  allP2.filter (fun p => l0.all (fun a => l1.all (fun b => !(third3M a.1 b.1 == p.1 && third3M a.2 b.2 == p.2))))

def lines2D : List (Nat × Nat × Nat) :=
  [(0,1,2),(3,4,5),(6,7,8),(0,3,6),(1,4,7),(2,5,8),(0,4,8),(1,5,6),(2,3,7),(0,5,7),(1,3,8),(2,4,6)]

def isCap2Code (c : Nat) : Bool :=
  lines2D.all (fun t => !(bit9 c t.1 && bit9 c t.2.1 && bit9 c t.2.2))

theorem isCap2Code_of_isCapF3 {T : Pt3 → Bool} (hcap : IsCapF3 T) (z : Nat) (hz : z < 3) :
    isCap2Code (sliceCode T z) = true := by
  have hlines : lines2D.all (fun t =>
      decide (t.1 < 9) && decide (t.2.1 < 9) && decide (t.2.2 < 9) &&
      decide (t.1 ≠ t.2.2) &&
      decide ((t.1 / 3 + t.2.2 / 3) % 3 = (2 * (t.2.1 / 3)) % 3) &&
      decide ((t.1 % 3 + t.2.2 % 3) % 3 = (2 * (t.2.1 % 3)) % 3)) = true := by
    decide
  unfold isCap2Code; rw [List.all_eq_true]; intro t ht
  have hv := List.all_eq_true.mp hlines t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨ht1, ht2⟩, ht3⟩, hne13⟩, hmx⟩, hmy⟩
  cases h1 : bit9 (sliceCode T z) t.1 with
  | false => rfl
  | true =>
    cases h2 : bit9 (sliceCode T z) t.2.1 with
    | false => rfl
    | true =>
      cases h3 : bit9 (sliceCode T z) t.2.2 with
      | false => rfl
      | true =>
        exfalso
        have hne : (t.1 / 3, t.1 % 3, z) ≠ (t.2.2 / 3, t.2.2 % 3, z) := by
          intro h; apply hne13
          have e1 := congrArg Prod.fst h; have e2 := congrArg (fun p => p.2.1) h
          dsimp only at e1 e2; omega
        exact hcap _ (mem_ptsF3_mk (by omega) (by omega) hz)
                   _ (mem_ptsF3_mk (by omega) (by omega) hz)
                   _ (mem_ptsF3_mk (by omega) (by omega) hz)
                   ((bit9_sliceCode T z).2.1 t.1 ht1 ▸ h1)
                   ((bit9_sliceCode T z).2.1 t.2.1 ht2 ▸ h2)
                   ((bit9_sliceCode T z).2.1 t.2.2 ht3 ▸ h3)
                   hne
                   (by simp only [isMid3, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hmx, hmy⟩, by omega⟩)

/-- Step 2a: Plane-to-`z = 0` table for all 13 `normalDirs`. -/
def planeToZ0Mat (n : Pt3) : Mat3 :=
  match n with
  | (1, 0, 0) => ⟨0, 1, 0, 0, 0, 1, 1, 0, 0⟩
  | (1, 0, 1) => ⟨1, 0, 0, 0, 1, 0, 1, 0, 1⟩
  | (1, 0, 2) => ⟨1, 0, 0, 0, 1, 0, 1, 0, 2⟩
  | (1, 1, 0) => ⟨1, 0, 0, 0, 0, 1, 1, 1, 0⟩
  | (1, 1, 1) => ⟨1, 0, 0, 0, 1, 0, 1, 1, 1⟩
  | (1, 1, 2) => ⟨1, 0, 0, 0, 1, 0, 1, 1, 2⟩
  | (1, 2, 0) => ⟨1, 0, 0, 0, 0, 1, 1, 2, 0⟩
  | (1, 2, 1) => ⟨1, 0, 0, 0, 1, 0, 1, 2, 1⟩
  | (1, 2, 2) => ⟨1, 0, 0, 0, 1, 0, 1, 2, 2⟩
  | (0, 1, 0) => ⟨1, 0, 0, 0, 0, 1, 0, 1, 0⟩
  | (0, 1, 1) => ⟨1, 0, 0, 0, 1, 0, 0, 1, 1⟩
  | (0, 1, 2) => ⟨1, 0, 0, 0, 1, 0, 0, 1, 2⟩
  | _         => ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

def matInvRaw (M : Mat3) : Mat3 :=
  let det := (M.m00 * (M.m11 * M.m22 + 2 * M.m12 * M.m21) +
              2 * M.m01 * (M.m10 * M.m22 + 2 * M.m12 * M.m20) +
              M.m02 * (M.m10 * M.m21 + 2 * M.m11 * M.m20)) % 3
  let c (a b x y : Nat) : Nat := (det * (a * y + 2 * b * x)) % 3
  ⟨c M.m11 M.m12 M.m21 M.m22, c M.m02 M.m01 M.m22 M.m21, c M.m01 M.m02 M.m11 M.m12,
   c M.m12 M.m10 M.m22 M.m20, c M.m00 M.m02 M.m20 M.m22, c M.m02 M.m00 M.m12 M.m10,
   c M.m10 M.m11 M.m20 M.m21, c M.m01 M.m00 M.m21 M.m20, c M.m00 M.m01 M.m10 M.m11⟩

private theorem planeToZ0Mat_valid :
    normalDirs.all (fun n =>
      let M := planeToZ0Mat n
      let Mi := matInvRaw M
      ptsF3.all (fun p =>
        decide (matMulPt Mi (matMulPt M p) = p) &&
        decide (matMulPt M (matMulPt Mi p) = p) &&
        decide ((matMulPt M p).2.2 = (n.1 * p.1 + n.2.1 * p.2.1 + n.2.2 * p.2.2) % 3))) = true := by
  decide

private theorem eq_of_bit9_eq {a b : Nat} (ha : a < 512) (hb : b < 512)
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

/-- Step 2b: Explicit `AGL(2, 3)` 4-cap normalizer mapping any 4-cap in `z = 0` to `base4 = {0,1,3,4}`. -/
def codePts2 (c : Nat) : List (Nat × Nat) :=
  (List.range 9).filterMap (fun i => if bit9 c i then some (i / 3, i % 3) else none)

def agl2ToCanon4 (c : Nat) : Mat3 × Pt3 :=
  match codePts2 c with
  | [p0, p1, p2, p3] =>
    let u1 := (p1.1 + 3 - p0.1) % 3
    let v1 := (p1.2 + 3 - p0.2) % 3
    let u2 := (p2.1 + 3 - p0.1) % 3
    let v2 := (p2.2 + 3 - p0.2) % 3
    let d := (u1 * v2 + 2 * u2 * v1) % 3
    let a := (d * v2) % 3
    let b := (d * (3 - u2)) % 3
    let e := (d * (3 - v1)) % 3
    let f := (d * u1) % 3
    let qx := (a * (p3.1 + 3 - p0.1) + b * (p3.2 + 3 - p0.2)) % 3
    let qy := (e * (p3.1 + 3 - p0.1) + f * (p3.2 + 3 - p0.2)) % 3
    let (ra, rb, rc, re) :=
      if qx == 1 && qy == 1 then (1, 0, 0, 1)
      else if qx == 1 && qy == 2 then (1, 0, 1, 1)
      else (0, 1, 1, 1)
    let m00 := (ra * a + rb * e) % 3
    let m01 := (ra * b + rb * f) % 3
    let m10 := (rc * a + re * e) % 3
    let m11 := (rc * b + re * f) % 3
    let bx := (3 - (m00 * p0.1 + m01 * p0.2) % 3) % 3
    let by_ := (3 - (m10 * p0.1 + m11 * p0.2) % 3) % 3
    (⟨m00, m01, 0, m10, m11, 0, 0, 0, 1⟩, (bx, by_, 0))
  | _ => (⟨1,0,0, 0,1,0, 0,0,1⟩, (0, 0, 0))

def caps2_1_lit : List (Nat × List (Nat × Nat)) := [(1,[(0,0)]),(2,[(0,1)]),(4,[(0,2)]),(8,[(1,0)]),(16,[(1,1)]),(32,[(1,2)]),(64,[(2,0)]),(128,[(2,1)]),(256,[(2,2)])]
def caps2_3_lit : List (Nat × List (Nat × Nat)) := [(11,[(0,0),(0,1),(1,0)]),(13,[(0,0),(0,2),(1,0)]),(14,[(0,1),(0,2),(1,0)]),(19,[(0,0),(0,1),(1,1)]),(21,[(0,0),(0,2),(1,1)]),(22,[(0,1),(0,2),(1,1)]),(25,[(0,0),(1,0),(1,1)]),(26,[(0,1),(1,0),(1,1)]),(28,[(0,2),(1,0),(1,1)]),(35,[(0,0),(0,1),(1,2)]),(37,[(0,0),(0,2),(1,2)]),(38,[(0,1),(0,2),(1,2)]),(41,[(0,0),(1,0),(1,2)]),(42,[(0,1),(1,0),(1,2)]),(44,[(0,2),(1,0),(1,2)]),(49,[(0,0),(1,1),(1,2)]),(50,[(0,1),(1,1),(1,2)]),(52,[(0,2),(1,1),(1,2)]),(67,[(0,0),(0,1),(2,0)]),(69,[(0,0),(0,2),(2,0)]),(70,[(0,1),(0,2),(2,0)]),(74,[(0,1),(1,0),(2,0)]),(76,[(0,2),(1,0),(2,0)]),(81,[(0,0),(1,1),(2,0)]),(82,[(0,1),(1,1),(2,0)]),(88,[(1,0),(1,1),(2,0)]),(97,[(0,0),(1,2),(2,0)]),(100,[(0,2),(1,2),(2,0)]),(104,[(1,0),(1,2),(2,0)]),(112,[(1,1),(1,2),(2,0)]),(131,[(0,0),(0,1),(2,1)]),(133,[(0,0),(0,2),(2,1)]),(134,[(0,1),(0,2),(2,1)]),(137,[(0,0),(1,0),(2,1)]),(138,[(0,1),(1,0),(2,1)]),(145,[(0,0),(1,1),(2,1)]),(148,[(0,2),(1,1),(2,1)]),(152,[(1,0),(1,1),(2,1)]),(162,[(0,1),(1,2),(2,1)]),(164,[(0,2),(1,2),(2,1)]),(168,[(1,0),(1,2),(2,1)]),(176,[(1,1),(1,2),(2,1)]),(193,[(0,0),(2,0),(2,1)]),(194,[(0,1),(2,0),(2,1)]),(196,[(0,2),(2,0),(2,1)]),(200,[(1,0),(2,0),(2,1)]),(208,[(1,1),(2,0),(2,1)]),(224,[(1,2),(2,0),(2,1)]),(259,[(0,0),(0,1),(2,2)]),(261,[(0,0),(0,2),(2,2)]),(262,[(0,1),(0,2),(2,2)]),(265,[(0,0),(1,0),(2,2)]),(268,[(0,2),(1,0),(2,2)]),(274,[(0,1),(1,1),(2,2)]),(276,[(0,2),(1,1),(2,2)]),(280,[(1,0),(1,1),(2,2)]),(289,[(0,0),(1,2),(2,2)]),(290,[(0,1),(1,2),(2,2)]),(296,[(1,0),(1,2),(2,2)]),(304,[(1,1),(1,2),(2,2)]),(321,[(0,0),(2,0),(2,2)]),(322,[(0,1),(2,0),(2,2)]),(324,[(0,2),(2,0),(2,2)]),(328,[(1,0),(2,0),(2,2)]),(336,[(1,1),(2,0),(2,2)]),(352,[(1,2),(2,0),(2,2)]),(385,[(0,0),(2,1),(2,2)]),(386,[(0,1),(2,1),(2,2)]),(388,[(0,2),(2,1),(2,2)]),(392,[(1,0),(2,1),(2,2)]),(400,[(1,1),(2,1),(2,2)]),(416,[(1,2),(2,1),(2,2)])]
def caps2_4_lit : List (Nat × List (Nat × Nat)) := [(27,[(0,0),(0,1),(1,0),(1,1)]),(29,[(0,0),(0,2),(1,0),(1,1)]),(30,[(0,1),(0,2),(1,0),(1,1)]),(43,[(0,0),(0,1),(1,0),(1,2)]),(45,[(0,0),(0,2),(1,0),(1,2)]),(46,[(0,1),(0,2),(1,0),(1,2)]),(51,[(0,0),(0,1),(1,1),(1,2)]),(53,[(0,0),(0,2),(1,1),(1,2)]),(54,[(0,1),(0,2),(1,1),(1,2)]),(78,[(0,1),(0,2),(1,0),(2,0)]),(83,[(0,0),(0,1),(1,1),(2,0)]),(90,[(0,1),(1,0),(1,1),(2,0)]),(101,[(0,0),(0,2),(1,2),(2,0)]),(108,[(0,2),(1,0),(1,2),(2,0)]),(113,[(0,0),(1,1),(1,2),(2,0)]),(139,[(0,0),(0,1),(1,0),(2,1)]),(149,[(0,0),(0,2),(1,1),(2,1)]),(153,[(0,0),(1,0),(1,1),(2,1)]),(166,[(0,1),(0,2),(1,2),(2,1)]),(170,[(0,1),(1,0),(1,2),(2,1)]),(180,[(0,2),(1,1),(1,2),(2,1)]),(195,[(0,0),(0,1),(2,0),(2,1)]),(197,[(0,0),(0,2),(2,0),(2,1)]),(198,[(0,1),(0,2),(2,0),(2,1)]),(202,[(0,1),(1,0),(2,0),(2,1)]),(209,[(0,0),(1,1),(2,0),(2,1)]),(216,[(1,0),(1,1),(2,0),(2,1)]),(228,[(0,2),(1,2),(2,0),(2,1)]),(232,[(1,0),(1,2),(2,0),(2,1)]),(240,[(1,1),(1,2),(2,0),(2,1)]),(269,[(0,0),(0,2),(1,0),(2,2)]),(278,[(0,1),(0,2),(1,1),(2,2)]),(284,[(0,2),(1,0),(1,1),(2,2)]),(291,[(0,0),(0,1),(1,2),(2,2)]),(297,[(0,0),(1,0),(1,2),(2,2)]),(306,[(0,1),(1,1),(1,2),(2,2)]),(323,[(0,0),(0,1),(2,0),(2,2)]),(325,[(0,0),(0,2),(2,0),(2,2)]),(326,[(0,1),(0,2),(2,0),(2,2)]),(332,[(0,2),(1,0),(2,0),(2,2)]),(338,[(0,1),(1,1),(2,0),(2,2)]),(344,[(1,0),(1,1),(2,0),(2,2)]),(353,[(0,0),(1,2),(2,0),(2,2)]),(360,[(1,0),(1,2),(2,0),(2,2)]),(368,[(1,1),(1,2),(2,0),(2,2)]),(387,[(0,0),(0,1),(2,1),(2,2)]),(389,[(0,0),(0,2),(2,1),(2,2)]),(390,[(0,1),(0,2),(2,1),(2,2)]),(393,[(0,0),(1,0),(2,1),(2,2)]),(404,[(0,2),(1,1),(2,1),(2,2)]),(408,[(1,0),(1,1),(2,1),(2,2)]),(418,[(0,1),(1,2),(2,1),(2,2)]),(424,[(1,0),(1,2),(2,1),(2,2)]),(432,[(1,1),(1,2),(2,1),(2,2)])]
def caps2_v0_3_lit : List (Nat × List (Nat × Nat)) := [(19,[(0,0),(0,1),(1,1)]),(21,[(0,0),(0,2),(1,1)]),(22,[(0,1),(0,2),(1,1)]),(25,[(0,0),(1,0),(1,1)]),(26,[(0,1),(1,0),(1,1)]),(28,[(0,2),(1,0),(1,1)]),(49,[(0,0),(1,1),(1,2)]),(50,[(0,1),(1,1),(1,2)]),(52,[(0,2),(1,1),(1,2)]),(81,[(0,0),(1,1),(2,0)]),(82,[(0,1),(1,1),(2,0)]),(88,[(1,0),(1,1),(2,0)]),(112,[(1,1),(1,2),(2,0)]),(145,[(0,0),(1,1),(2,1)]),(148,[(0,2),(1,1),(2,1)]),(152,[(1,0),(1,1),(2,1)]),(176,[(1,1),(1,2),(2,1)]),(208,[(1,1),(2,0),(2,1)]),(274,[(0,1),(1,1),(2,2)]),(276,[(0,2),(1,1),(2,2)]),(280,[(1,0),(1,1),(2,2)]),(304,[(1,1),(1,2),(2,2)]),(336,[(1,1),(2,0),(2,2)]),(400,[(1,1),(2,1),(2,2)])]
def caps2_v0_4_lit : List (Nat × List (Nat × Nat)) := [(27,[(0,0),(0,1),(1,0),(1,1)]),(29,[(0,0),(0,2),(1,0),(1,1)]),(30,[(0,1),(0,2),(1,0),(1,1)]),(51,[(0,0),(0,1),(1,1),(1,2)]),(53,[(0,0),(0,2),(1,1),(1,2)]),(54,[(0,1),(0,2),(1,1),(1,2)]),(83,[(0,0),(0,1),(1,1),(2,0)]),(90,[(0,1),(1,0),(1,1),(2,0)]),(113,[(0,0),(1,1),(1,2),(2,0)]),(149,[(0,0),(0,2),(1,1),(2,1)]),(153,[(0,0),(1,0),(1,1),(2,1)]),(180,[(0,2),(1,1),(1,2),(2,1)]),(209,[(0,0),(1,1),(2,0),(2,1)]),(216,[(1,0),(1,1),(2,0),(2,1)]),(240,[(1,1),(1,2),(2,0),(2,1)]),(278,[(0,1),(0,2),(1,1),(2,2)]),(284,[(0,2),(1,0),(1,1),(2,2)]),(306,[(0,1),(1,1),(1,2),(2,2)]),(338,[(0,1),(1,1),(2,0),(2,2)]),(344,[(1,0),(1,1),(2,0),(2,2)]),(368,[(1,1),(1,2),(2,0),(2,2)]),(404,[(0,2),(1,1),(2,1),(2,2)]),(408,[(1,0),(1,1),(2,1),(2,2)]),(432,[(1,1),(1,2),(2,1),(2,2)])]
def caps2_4 : List Nat := [27, 29, 30, 43, 45, 46, 51, 53, 54, 78, 83, 90, 101, 108, 113, 139, 149, 153, 166, 170, 180, 195, 197, 198, 202, 209, 216, 228, 232, 240, 269, 278, 284, 291, 297, 306, 323, 325, 326, 332, 338, 344, 353, 360, 368, 387, 389, 390, 393, 404, 408, 418, 424, 432]

private def allRange512 (p : Nat → Bool) : Nat → Nat → Bool
  | 0, off => p off
  | k + 1, off => allRange512 p k off && allRange512 p k (off + 2 ^ k)

private theorem allRange512_eq_true {p : Nat → Bool} :
    ∀ {k off : Nat}, allRange512 p k off = true → ∀ x, off ≤ x → x < off + 2 ^ k → p x = true
  | 0, off, h, x, h1, h2 => by
    have hxe : x = off := by omega
    subst hxe; exact h
  | k + 1, off, h, x, h1, h2 => by
    simp only [allRange512, Bool.and_eq_true] at h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    by_cases hlt : x < off + 2 ^ k
    · exact allRange512_eq_true h.1 x h1 hlt
    · exact allRange512_eq_true h.2 x (by omega) (by omega)

private theorem all_512_check {p : Nat → Bool} (h : allRange512 p 9 0 = true) {x : Nat} (hx : x < 512) :
    p x = true :=
  allRange512_eq_true h x (Nat.zero_le _) hx

private theorem caps2_lit_complete :
    allRange512 (fun c =>
      (!decide (pop9 c = 1) || caps2_1_lit.any (fun e => e.1 == c)) &&
      (!(decide (pop9 c = 3) && isCap2Code c) || caps2_3_lit.any (fun e => e.1 == c)) &&
      (!(decide (pop9 c = 4) && isCap2Code c) || (caps2_4.contains c && caps2_4_lit.any (fun e => e.1 == c))) &&
      (!(decide (pop9 c = 3) && isCap2Code c && bit9 c 4) || caps2_v0_3_lit.any (fun e => e.1 == c)) &&
      (!(decide (pop9 c = 4) && isCap2Code c && bit9 c 4) || caps2_v0_4_lit.any (fun e => e.1 == c))) 9 0 = true := by
  decide

private theorem caps2_lit_pts_valid :
    allTree caps2_1_lit (fun e => allP2.all (fun p => decide (e.2.contains p = bit9 e.1 (3 * p.1 + p.2)))) &&
    allTree caps2_3_lit (fun e => allP2.all (fun p => decide (e.2.contains p = bit9 e.1 (3 * p.1 + p.2)))) &&
    allTree caps2_4_lit (fun e => allP2.all (fun p => decide (e.2.contains p = bit9 e.1 (3 * p.1 + p.2)))) &&
    allTree caps2_v0_3_lit (fun e => allP2.all (fun p => decide (e.2.contains p = bit9 e.1 (3 * p.1 + p.2)))) &&
    allTree caps2_v0_4_lit (fun e => allP2.all (fun p => decide (e.2.contains p = bit9 e.1 (3 * p.1 + p.2)))) = true := by
  decide

private theorem agl2ToCanon4_valid :
    allTree caps2_4 (fun c =>
      let Mb := agl2ToCanon4 c
      let M := Mb.1; let b := Mb.2; let Mi := matInvRaw M
      ptsF3.all (fun p =>
        decide (matMulPt Mi (matMulPt M p) = p) &&
        decide (matMulPt M (matMulPt Mi p) = p)) &&
      (List.range 9).all (fun i =>
        let q := affApply M b (i / 3, i % 3, 0)
        decide (q.2.2 = 0) &&
        decide (bit9 c i = (decide (q.1 < 2) && decide (q.2.1 < 2))))) = true := by
  decide

/-- Step 2c: Shear / `z`-flip table sending any `(x, y, z)` with `z ∈ {1, 2}` to `(0, 0, 1)` while fixing `z = 0` pointwise! -/
def shearTo001 (q : Pt3) : Mat3 :=
  if q.2.2 == 1 then
    ⟨1, 0, (3 - q.1) % 3, 0, 1, (3 - q.2.1) % 3, 0, 0, 1⟩
  else
    ⟨1, 0, q.1 % 3, 0, 1, q.2.1 % 3, 0, 0, 2⟩

private theorem shearTo001_valid :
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
  decide

/-- Step 2d: The 5 exact `base5` 9-cap completions (given as `(c1, c2)` `z`-slice codes) and their `GL(3,3)` maps to `cap9Witness`! -/
def base4Code : Nat := 1 + 2 + 8 + 16 -- {(0,0),(0,1),(1,0),(1,1)} = 27

def base5MapTable (c1 c2 : Nat) : Mat3 :=
  if c1 == 1 && c2 == 170 then ⟨0, 0, 2, 0, 1, 1, 1, 0, 2⟩
  else if c1 == 113 && c2 == 2 then ⟨0, 0, 1, 0, 1, 0, 1, 0, 1⟩
  else if c1 == 149 && c2 == 8 then ⟨0, 0, 1, 0, 1, 2, 1, 0, 2⟩
  else if c1 == 291 && c2 == 32 then ⟨0, 0, 1, 0, 1, 1, 1, 0, 2⟩
  else ⟨0, 0, 1, 0, 1, 0, 1, 0, 0⟩

def noCrossLine2 (c0 c1 c2 : Nat) : Bool :=
  (List.range 9).all (fun i =>
    if !bit9 c0 i then true
    else (List.range 9).all (fun j =>
      if !bit9 c1 j then true
      else
        let k := 3 * ((6 - i / 3 - j / 3) % 3) + (6 - i % 3 - j % 3) % 3
        !bit9 c2 k))

private def caps2_z1_with0 : List Nat := [1, 3, 5, 9, 11, 13, 17, 19, 21, 25, 27, 29, 33, 35, 37, 41, 43, 45, 49, 51, 53, 65, 67, 69, 81, 83, 97, 101, 113, 129, 131, 133, 137, 139, 145, 149, 153, 193, 195, 197, 209, 257, 259, 261, 265, 269, 289, 291, 297, 321, 323, 325, 353, 385, 387, 389, 393]
private def caps2_z2_b5 : List Nat := [2, 8, 10, 16, 18, 24, 26, 32, 34, 40, 42, 48, 50, 128, 130, 136, 138, 144, 152, 160, 162, 168, 170, 176]

private theorem caps2_b5_complete :
    allRange512 (fun c =>
      (!(bit9 c 0 && decide (1 ≤ pop9 c) && decide (pop9 c ≤ 4) && isCap2Code c) || caps2_z1_with0.contains c) &&
      (!(!bit9 c 0 && !bit9 c 2 && !bit9 c 6 && !bit9 c 8 && decide (1 ≤ pop9 c) && decide (pop9 c ≤ 4) && isCap2Code c) || caps2_z2_b5.contains c)) 9 0 = true := by
  decide

private theorem base5_all_map_to_cap9Witness :
    allTree caps2_z2_b5 (fun c2 =>
      allTree caps2_z1_with0 (fun c1 =>
        if !(pop9 c1 + pop9 c2 == 5 && noCrossLine2 base4Code c1 c2) then true
        else
          let M := base5MapTable c1 c2
          let Mi := matInvRaw M
          ptsF3.all (fun p =>
            decide (matMulPt Mi (matMulPt M p) = p) &&
            decide (matMulPt M (matMulPt Mi p) = p)) &&
          ptsF3.all (fun p =>
            let inS :=
              if p.2.2 == 0 then bit9 base4Code (3 * p.1 + p.2.1)
              else if p.2.2 == 1 then bit9 c1 (3 * p.1 + p.2.1)
              else bit9 c2 (3 * p.1 + p.2.1)
            decide (inS = cap9Witness (matMulPt M p))))) = true := by
  decide

/-- **UNIQUENESS OF 9-CAPS IN `𝔽_3^3` (`cap9_agl_to_cap9Witness`):**
    Every 9-cap `T ⊆ 𝔽_3^3` maps via an explicit certified `AGL(3, 3)` transform `(A, b)` onto `cap9Witness`! -/
theorem cap9_agl_to_cap9Witness {T : Pt3 → Bool} (hcap : IsCapF3 T) (h9 : count3 3 T = 9) :
    ∃ (A : GL3) (b : Pt3), ∀ p ∈ ptsF3, affImg A b T p = cap9Witness p := by
  -- Step 1: Pick a 4-point affine plane `P = (n, d) ∈ allPlanes` (exists since `countPlanes4 T ≥ 18 > 0`).
  have h18 := (countPlanes4_lower hcap).1 h9
  have hpos : 0 < countList allPlanes (fun P => decide (planeCount T P.1 P.2 = 4)) := by
    unfold countPlanes4 at h18; omega
  obtain ⟨P, hP, hP4⟩ := (countList_pos_iff allPlanes _).mp hpos
  have hP4eq : planeCount T P.1 P.2 = 4 := of_decide_eq_true hP4
  have hPmem : P.1 ∈ normalDirs ∧ P.2 < 3 := by
    unfold allPlanes at hP
    obtain ⟨n, hn, hm⟩ := List.mem_flatMap.mp hP
    obtain ⟨d, hd, heq⟩ := List.mem_map.mp hm
    subst heq; refine ⟨hn, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> omega
  -- Map plane `(P.1, P.2)` to `z = 0` via `A1 = planeToZ0Mat P.1`, `b1 = (0, 0, (3 - P.2) % 3)`.
  have hv1 := List.all_eq_true.mp planeToZ0Mat_valid P.1 hPmem.1
  let A1 : GL3 :=
    ⟨planeToZ0Mat P.1, matInvRaw (planeToZ0Mat P.1),
     fun p hp => of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv1 p hp)).1).1,
     fun p hp => of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv1 p hp)).1).2⟩
  let b1 : Pt3 := (0, 0, (3 - P.2) % 3)
  let T1 := affImg A1 b1 T
  have hT1_cap : IsCapF3 T1 := affImg_isCapF3 A1 b1 hcap
  have hT1_9 : count3 3 T1 = 9 := by rw [affImg_count]; exact h9
  have hT1_z0 : planeCount T1 (0, 0, 1) 0 = 4 := by
    rw [← hP4eq]
    unfold planeCount
    apply countList_bijection ptsF3 ptsF3 (nodup_grid3Pts 3) (nodup_grid3Pts 3)
      (affInvPt A1 b1) (affApply A1.M b1)
      (fun _ _ => matMulPt_mem _ _) (fun _ _ => affApply_mem _ _ _)
      (fun q hq => affApply_affInvPt A1 b1 q hq) (fun p hp => affInvPt_affApply A1 b1 p hp)
    intro q hq
    have hp := affInvPt_affApply A1 b1 (affInvPt A1 b1 q) (matMulPt_mem _ _)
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
  -- Step 2: Normalize the 4-cap on `z = 0` to `base4Code` via `agl2ToCanon4`!
  let c0 := sliceCode T1 0
  have hc0_mem : c0 ∈ caps2_4 := by
    have h := all_512_check caps2_lit_complete (bit9_sliceCode T1 0).1
    have hp4 : pop9 c0 = 4 := by rw [← planeCount_z_eq_pop9 T1 0 (by decide)]; exact hT1_z0
    have hcap0 := isCap2Code_of_isCapF3 hT1_cap 0 (by decide)
    dsimp only [c0] at hp4 ⊢
    simp only [hp4, hcap0, decide_true, Bool.and_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    exact List.contains_iff_mem.mp h.1.1.2.1
  have hv2 := allTree_eq_true agl2ToCanon4_valid c0 hc0_mem
  simp only [Bool.and_eq_true] at hv2
  let M2 := (agl2ToCanon4 c0).1; let b2 := (agl2ToCanon4 c0).2
  let A2 : GL3 :=
    ⟨M2, matInvRaw M2,
     fun p hp => of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv2.1 p hp)).1,
     fun p hp => of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv2.1 p hp)).2⟩
  let T2 := affImg A2 b2 T1
  have hT2_cap : IsCapF3 T2 := affImg_isCapF3 A2 b2 hT1_cap
  have hT2_9 : count3 3 T2 = 9 := by rw [affImg_count]; exact hT1_9
  have hT2_z0 : ∀ p ∈ ptsF3, p.2.2 = 0 → T2 p = (decide (p.1 < 2) && decide (p.2.1 < 2)) := by
    intro p hp hpz
    let q := affInvPt A2 b2 p
    have hq : q ∈ ptsF3 := matMulPt_mem _ _
    have hpeq : affApply M2 b2 q = p := affApply_affInvPt A2 b2 p hp
    -- Note `M2` preserves `z`: `(affApply M2 b2 q).2.2 = q.2.2`!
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
      have := (bit9_sliceCode T1 0).2.1 i hi9
      rw [hqi] at this; exact this.symm
    dsimp only [T2, affImg]; rw [hT1q]; exact hbi.2
  -- Step 3: Pick a 5th point `q0 ∈ T2` with `q0.z ≠ 0` and shear it to `(0, 0, 1)`!
  have hT2_z0_cnt : planeCount T2 (0, 0, 1) 0 = 4 := by
    have heq : sliceCode T2 0 = base4Code := by
      have hbits : ∀ i < 9, bit9 (sliceCode T2 0) i = bit9 base4Code i := by
        intro i hi
        rw [(bit9_sliceCode T2 0).2.1 i hi, hT2_z0 (i / 3, i % 3, 0) (mem_ptsF3_mk (by omega) (by omega) (by decide)) rfl]
        have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact eq_of_bit9_eq (bit9_sliceCode T2 0).1 (by decide) hbits
    rw [planeCount_z_eq_pop9 T2 0 (by decide), heq]; decide
  have hpos_out : 0 < countList ptsF3 (fun p => T2 p && decide (p.2.2 ≠ 0)) := by
    have hsum := parallel_triple_sum T2 (0, 0, 1)
    have h12 : planeCount T2 (0, 0, 1) 1 + planeCount T2 (0, 0, 1) 2 = 5 := by omega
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
  have hv3 := List.all_eq_true.mp shearTo001_valid q0 hq0
  have hq0_ne : (q0.2.2 == 0) = false := beq_false_of_ne hq0_ok.2
  simp only [hq0_ne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hv3
  let M3 := shearTo001 q0
  let A3 : GL3 :=
    ⟨M3, matInvRaw M3,
     fun p hp => of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv3.1.1 p hp)).1,
     fun p hp => of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv3.1.1 p hp)).2⟩
  let T3 := affImg A3 (0, 0, 0) T2
  have hT3_cap : IsCapF3 T3 := affImg_isCapF3 A3 (0, 0, 0) hT2_cap
  have hT3_9 : count3 3 T3 = 9 := by rw [affImg_count]; exact hT2_9
  have hT3_001 : T3 (0, 0, 1) = true := by
    have h1 := affImg_apply A3 (0, 0, 0) T2 q0 hq0
    unfold affApply at h1; rw [add3_zero_right (matMulPt_mem _ _), hv3.1.2] at h1
    exact h1.trans hq0_ok.1
  have hT3_z0 : ∀ p ∈ ptsF3, p.2.2 = 0 → T3 p = (decide (p.1 < 2) && decide (p.2.1 < 2)) := by
    intro p hp hpz
    obtain ⟨hx, hy, _⟩ := mem_ptsF3.mp hp
    let i := 3 * p.1 + p.2.1
    have hi9 : i < 9 := by dsimp [i]; omega
    have hpi : (i / 3, i % 3, 0) = p := by
      rcases p with ⟨px, py, pz⟩; dsimp only [i] at *; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, hpz.symm⟩
    have hfix := of_decide_eq_true (List.all_eq_true.mp hv3.2 i (List.mem_range.mpr hi9))
    rw [hpi] at hfix
    have h1 := affImg_apply A3 (0, 0, 0) T2 p hp
    unfold affApply at h1; rw [add3_zero_right (matMulPt_mem _ _), hfix] at h1
    exact h1.trans (hT2_z0 p hp hpz)
  -- Step 4: Match `(sliceCode T3 1, sliceCode T3 2)` against our 5-completion verifier `base5_all_map_to_cap9Witness`!
  let c3_0 := sliceCode T3 0
  let c3_1 := sliceCode T3 1
  let c3_2 := sliceCode T3 2
  have hc3_0 : c3_0 = base4Code := by
    have hbits : ∀ i < 9, bit9 c3_0 i = bit9 base4Code i := by
      intro i hi
      rw [(bit9_sliceCode T3 0).2.1 i hi, hT3_z0 (i / 3, i % 3, 0) (mem_ptsF3_mk (by omega) (by omega) (by decide)) rfl]
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact eq_of_bit9_eq (bit9_sliceCode T3 0).1 (by decide) hbits
  have hp_sum : pop9 c3_1 + pop9 c3_2 = 5 := by
    have hsum := parallel_triple_sum T3 (0, 0, 1)
    rw [planeCount_z_eq_pop9 T3 0 (by decide), planeCount_z_eq_pop9 T3 1 (by decide),
        planeCount_z_eq_pop9 T3 2 (by decide), hT3_9] at hsum
    have h4 : pop9 c3_0 = 4 := by rw [hc3_0]; decide
    dsimp only [c3_0, c3_1, c3_2] at h4 ⊢; omega
  have hp1_le4 : pop9 c3_1 ≤ 4 := by
    rw [← planeCount_z_eq_pop9 T3 1 (by decide)]
    exact cap_plane_le_4 hT3_cap (0, 0, 1) 1 (by decide)
  have hp2_le4 : pop9 c3_2 ≤ 4 := by
    rw [← planeCount_z_eq_pop9 T3 2 (by decide)]
    exact cap_plane_le_4 hT3_cap (0, 0, 1) 2 (by decide)
  have hnc : noCrossLine2 base4Code c3_1 c3_2 = true := by
    rw [← hc3_0]; unfold noCrossLine2
    rw [List.all_eq_true]; intro i hi
    have hi9 := List.mem_range.mp hi
    cases hbi : bit9 c3_0 i with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
      intro j hj
      have hj9 := List.mem_range.mp hj
      cases hbj : bit9 c3_1 j with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        let k := 3 * ((6 - i / 3 - j / 3) % 3) + (6 - i % 3 - j % 3) % 3
        have hk9 : k < 9 := by dsimp [k]; omega
        cases hbk : bit9 c3_2 k with
        | false => rfl
        | true =>
          exfalso
          have hti : T3 (i / 3, i % 3, 0) = true := (bit9_sliceCode T3 0).2.1 i hi9 ▸ hbi
          have htj : T3 (j / 3, j % 3, 1) = true := (bit9_sliceCode T3 1).2.1 j hj9 ▸ hbj
          have htk : T3 (k / 3, k % 3, 2) = true := (bit9_sliceCode T3 2).2.1 k hk9 ▸ hbk
          exact hT3_cap _ (mem_ptsF3_mk (by omega) (by omega) (by decide))
                        _ (mem_ptsF3_mk (by omega) (by omega) (by decide))
                        _ (mem_ptsF3_mk (by omega) (by omega) (by decide))
                        hti htj htk (by intro h; have := congrArg (fun p => p.2.2) h; simp at this)
                        (by simp only [isMid3, Bool.and_eq_true, decide_eq_true_eq]; dsimp [k]; exact ⟨⟨by omega, by omega⟩, by decide⟩)
  have hc3_1_mem : c3_1 ∈ caps2_z1_with0 := by
    have h := all_512_check caps2_b5_complete (bit9_sliceCode T3 1).1
    have hb0 : bit9 c3_1 0 = true := by rw [(bit9_sliceCode T3 1).2.1 0 (by decide)]; exact hT3_001
    have hcap1 := isCap2Code_of_isCapF3 hT3_cap 1 (by decide)
    have hge1 : 1 ≤ pop9 c3_1 := by omega
    dsimp only [c3_1] at hb0 hge1 hp1_le4 ⊢
    simp only [hb0, hge1, hp1_le4, hcap1, decide_true, Bool.and_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    exact List.contains_iff_mem.mp h.1
  have hc3_2_mem : c3_2 ∈ caps2_z2_b5 := by
    have h := all_512_check caps2_b5_complete (bit9_sliceCode T3 2).1
    have hnc_pt : ∀ i < 9, bit9 base4Code i = true → bit9 c3_2 (3 * ((6 - i / 3) % 3) + (6 - i % 3) % 3) = false := by
      intro i hi hbi
      have h1 := List.all_eq_true.mp hnc i (List.mem_range.mpr hi)
      simp only [hbi, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
      have h2 := List.all_eq_true.mp h1 0 (List.mem_range.mpr (by decide))
      have hb0 : bit9 c3_1 0 = true := by rw [(bit9_sliceCode T3 1).2.1 0 (by decide)]; exact hT3_001
      simp only [hb0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h2
      simpa using h2
    have hf0 : bit9 c3_2 0 = false := hnc_pt 0 (by decide) (by decide)
    have hf2 : bit9 c3_2 2 = false := hnc_pt 1 (by decide) (by decide)
    have hf6 : bit9 c3_2 6 = false := hnc_pt 3 (by decide) (by decide)
    have hf8 : bit9 c3_2 8 = false := hnc_pt 4 (by decide) (by decide)
    have hge1 : 1 ≤ pop9 c3_2 := by omega
    have hcap2 := isCap2Code_of_isCapF3 hT3_cap 2 (by decide)
    dsimp only [c3_2] at hf0 hf2 hf6 hf8 hge1 hp2_le4 ⊢
    simp only [hf0, hf2, hf6, hf8, hge1, hp2_le4, hcap2, Bool.not_false, decide_true, Bool.and_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    exact List.contains_iff_mem.mp h.2
  have hv4 := allTree_eq_true (allTree_eq_true base5_all_map_to_cap9Witness c3_2 hc3_2_mem) c3_1 hc3_1_mem
  have hcond : (pop9 c3_1 + pop9 c3_2 == 5 && noCrossLine2 base4Code c3_1 c3_2) = true := by
    simp [hp_sum, hnc]
  simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hv4
  let M4 := base5MapTable c3_1 c3_2
  let A4 : GL3 :=
    ⟨M4, matInvRaw M4,
     fun p hp => of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv4.1 p hp)).1,
     fun p hp => of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv4.1 p hp)).2⟩
  -- Compose `A4 ∘ A3 ∘ A2 ∘ A1`!
  let A12 := A2.comp A1
  let b12 := add3 (matMulPt A2.M b1) b2
  let A123 := A3.comp A12
  let b123 := add3 (matMulPt A3.M b12) (0, 0, 0)
  let Aall := A4.comp A123
  let ball := add3 (matMulPt A4.M b123) (0, 0, 0)
  refine ⟨Aall, ball, ?_⟩
  intro p hp
  have hcomp_eq : affImg Aall ball T p = affImg A4 (0, 0, 0) T3 p := by
    dsimp only [Aall, ball, A123, b123, A12, b12, T3, T2, T1]
    rw [← affImg_comp A4 A123 (0, 0, 0) b123 T p hp]
    unfold affImg
    have hq1 : affInvPt A4 (0, 0, 0) p ∈ ptsF3 := matMulPt_mem _ _
    have hq2 : affInvPt A3 (0, 0, 0) (affInvPt A4 (0, 0, 0) p) ∈ ptsF3 := matMulPt_mem _ _
    have hstep1 := affImg_comp A3 A12 (0, 0, 0) b12 T (affInvPt A4 (0, 0, 0) p) hq1
    have hstep2 := affImg_comp A2 A1 b2 b1 T (affInvPt A3 (0, 0, 0) (affInvPt A4 (0, 0, 0) p)) hq2
    dsimp only [affImg] at hstep1 hstep2
    rw [← hstep1, hstep2]
  rw [hcomp_eq]
  -- Evaluate `affImg A4 (0,0,0) T3 p = cap9Witness p` using `hv4.2`!
  let q := affInvPt A4 (0, 0, 0) p
  have hq : q ∈ ptsF3 := matMulPt_mem _ _
  have hM4q : matMulPt M4 q = p := by
    have := affApply_affInvPt A4 (0, 0, 0) p hp
    unfold affApply at this; rwa [add3_zero_right (matMulPt_mem _ _)] at this
  have hcheck := of_decide_eq_true (List.all_eq_true.mp hv4.2 q hq)
  rw [hM4q] at hcheck
  have hT3q : T3 q = (if q.2.2 == 0 then bit9 base4Code (3 * q.1 + q.2.1)
      else if q.2.2 == 1 then bit9 c3_1 (3 * q.1 + q.2.1)
      else bit9 c3_2 (3 * q.1 + q.2.1)) := by
    obtain ⟨qx, qy, qz⟩ := mem_ptsF3.mp hq
    have hi9 : 3 * q.1 + q.2.1 < 9 := by omega
    have hqpt : ((3 * q.1 + q.2.1) / 3, (3 * q.1 + q.2.1) % 3, q.2.2) = q := by
      have aux : ∀ u : Pt3, u.1 < 3 → u.2.1 < 3 → ((3 * u.1 + u.2.1) / 3, (3 * u.1 + u.2.1) % 3, u.2.2) = u := by
        rintro ⟨x, y, z⟩ hx hy; dsimp only at hx hy ⊢; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, trivial⟩
      exact aux q qx qy
    have hc : q.2.2 = 0 ∨ q.2.2 = 1 ∨ q.2.2 = 2 := by omega
    rcases hc with hz | hz | hz
    · simp only [hz, beq_self_eq_true, ↓reduceIte]
      rw [← hc3_0, (bit9_sliceCode T3 0).2.1 _ hi9, ← hz, hqpt]
    · simp only [hz, beq_iff_eq, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      rw [(bit9_sliceCode T3 1).2.1 _ hi9, ← hz, hqpt]
    · simp only [hz, beq_iff_eq, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
      rw [(bit9_sliceCode T3 2).2.1 _ hi9, ← hz, hqpt]
  dsimp only [affImg]; rw [hT3q]; exact hcheck

/-! ## Section 4. `z`-Slice Profile, Disjoint 9-Caps, and the Sumset Dichotomy -/

/-- Check all 13 parallel plane triples of `cap9Witness` have profile `(4,4,1)` or `(3,3,3)` (NEVER `(4,3,2)`!). -/
private theorem cap9Witness_no_432 :
    normalDirs.all (fun n =>
      let a := planeCount cap9Witness n 0
      let b := planeCount cap9Witness n 1
      let c := planeCount cap9Witness n 2
      decide ((a = 1 ∧ b = 4 ∧ c = 4) ∨ (a = 4 ∧ b = 1 ∧ c = 4) ∨
              (a = 4 ∧ b = 4 ∧ c = 1) ∨ (a = 3 ∧ b = 3 ∧ c = 3))) = true := by
  decide

/-- Every 9-cap in `𝔽_3^3` has `z`-slice sizes in `{(1,4,4), (4,1,4), (4,4,1), (3,3,3)}`! -/
theorem cap9_zslice_profile {T : Pt3 → Bool} (hcap : IsCapF3 T) (h9 : count3 3 T = 9) :
    let s0 := pop9 (sliceCode T 0)
    let s1 := pop9 (sliceCode T 1)
    let s2 := pop9 (sliceCode T 2)
    (s0 = 1 ∧ s1 = 4 ∧ s2 = 4) ∨ (s0 = 4 ∧ s1 = 1 ∧ s2 = 4) ∨
    (s0 = 4 ∧ s1 = 4 ∧ s2 = 1) ∨ (s0 = 3 ∧ s1 = 3 ∧ s2 = 3) := by
  -- Pull back the `z`-planes `(0,0,1) · p = d` along `(A, b)` mapping `T` to `cap9Witness`!
  obtain ⟨A, b, hAb⟩ := cap9_agl_to_cap9Witness hcap h9
  -- Row 2 of `A.inv` is nonzero (since `A.inv` is invertible!); scale it to a canonical `n ∈ normalDirs`!
  let r : Pt3 := (A.inv.m20 % 3, A.inv.m21 % 3, A.inv.m22 % 3)
  have hr_ne0 : r ≠ (0, 0, 0) := by
    intro hr0
    let w0 := matMulPt A.M (0, 0, 1)
    have h0 : (matMulPt A.inv w0).2.2 = 1 := congrArg (fun p => p.2.2) (A.hleft (0, 0, 1) (by decide))
    unfold matMulPt at h0
    have h1 : A.inv.m20 % 3 = 0 := congrArg Prod.fst hr0
    have h2 : A.inv.m21 % 3 = 0 := congrArg (fun p => p.2.1) hr0
    have h3 : A.inv.m22 % 3 = 0 := congrArg (fun p => p.2.2) hr0
    have hz : (A.inv.m20 * w0.1 + A.inv.m21 * w0.2.1 + A.inv.m22 * w0.2.2) % 3 = 0 := by
      have m1 := mod3_mod_mul A.inv.m20 w0.1
      have m2 := mod3_mod_mul A.inv.m21 w0.2.1
      have m3 := mod3_mod_mul A.inv.m22 w0.2.2
      rw [h1] at m1; rw [h2] at m2; rw [h3] at m3; omega
    dsimp only at h0; rw [hz] at h0; cases h0
  -- Find `k ∈ {1, 2}` and `n ∈ normalDirs` such that `k * n ≡ r (mod 3)`!
  have hex_n : ∃ n ∈ normalDirs, ∃ k : Nat, (k = 1 ∨ k = 2) ∧
      ∀ p ∈ ptsF3, (r.1 * p.1 + r.2.1 * p.2.1 + r.2.2 * p.2.2) % 3 =
        (k * (n.1 * p.1 + n.2.1 * p.2.1 + n.2.2 * p.2.2)) % 3 := by
    have hall : ptsF3.all (fun v =>
        if v == (0, 0, 0) then true
        else normalDirs.any (fun n => [1, 2].any (fun k =>
          decide (v.1 = (k * n.1) % 3) && decide (v.2.1 = (k * n.2.1) % 3) && decide (v.2.2 = (k * n.2.2) % 3)))) = true := by
      decide
    have hrmem : r ∈ ptsF3 := mem_ptsF3.mpr ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
    have hv := List.all_eq_true.mp hall r hrmem
    have hne : (r == (0, 0, 0)) = false := beq_false_of_ne hr_ne0
    simp only [hne, Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at hv
    obtain ⟨n, hn, k, hk, hkn⟩ := hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hkn
    have hk12 : k = 1 ∨ k = 2 := by simp at hk; exact hk
    refine ⟨n, hn, k, hk12, fun p _ => ?_⟩
    rw [hkn.1.1, hkn.1.2, hkn.2]
    have m1 := mod3_mod_mul (k * n.1) p.1
    have m2 := mod3_mod_mul (k * n.2.1) p.2.1
    have m3 := mod3_mod_mul (k * n.2.2) p.2.2
    have hadd : ((k * n.1) % 3 * p.1 + (k * n.2.1) % 3 * p.2.1 + (k * n.2.2) % 3 * p.2.2) % 3 =
        (k * n.1 * p.1 + k * n.2.1 * p.2.1 + k * n.2.2 * p.2.2) % 3 := by omega
    rw [hadd]; congr 1; simp only [Nat.mul_add, Nat.mul_assoc]
  obtain ⟨n, hn, k, hk12, hkn⟩ := hex_n
  -- For each `z ∈ {0, 1, 2}`, show `planeCount T (0,0,1) z = planeCount cap9Witness n d_z` for distinct `d_0, d_1, d_2 ∈ {0,1,2}`!
  let c_shift := (r.1 * (neg3 b).1 + r.2.1 * (neg3 b).2.1 + r.2.2 * (neg3 b).2.2) % 3
  have hshift_plane : ∀ z < 3,
      let d := (k * ((z + 3 - c_shift) % 3)) % 3
      planeCount T (0, 0, 1) z = planeCount cap9Witness n d := by
    intro z hz d
    unfold planeCount
    have hbij := countList_bijection ptsF3 ptsF3 (nodup_grid3Pts 3) (nodup_grid3Pts 3)
      (affApply A.M b) (affInvPt A b)
      (fun _ _ => affApply_mem _ _ _) (fun _ _ => matMulPt_mem _ _)
      (fun p hp => affInvPt_affApply A b p hp) (fun q hq => affApply_affInvPt A b q hq)
      (fun p => T p && onPlane (0, 0, 1) z p)
      (fun q => cap9Witness q && onPlane n d q)
    apply hbij
    intro p hp
    have hq := affApply_mem A.M b p
    have hT : cap9Witness (affApply A.M b p) = T p := by
      rw [← hAb _ hq, affImg_apply A b T p hp]
    rw [hT]
    -- Show `onPlane (0,0,1) z p = onPlane n d (affApply A.M b p)`!
    have hpz : p.2.2 = (k * (n.1 * (affApply A.M b p).1 + n.2.1 * (affApply A.M b p).2.1 +
        n.2.2 * (affApply A.M b p).2.2) + c_shift) % 3 := by
      have hinv := congrArg (fun t => t.2.2) (affInvPt_affApply A b p hp)
      unfold affInvPt matMulPt sub3 add3 at hinv
      have hdot : (A.inv.m20 * (((affApply A.M b p).1 + (neg3 b).1) % 3) +
          A.inv.m21 * (((affApply A.M b p).2.1 + (neg3 b).2.1) % 3) +
          A.inv.m22 * (((affApply A.M b p).2.2 + (neg3 b).2.2) % 3)) % 3 =
          ((r.1 * (affApply A.M b p).1 + r.2.1 * (affApply A.M b p).2.1 + r.2.2 * (affApply A.M b p).2.2) % 3 +
           c_shift) % 3 := by
        have m1 := mod3_mul_mod A.inv.m20 ((affApply A.M b p).1 + (neg3 b).1)
        have m2 := mod3_mul_mod A.inv.m21 ((affApply A.M b p).2.1 + (neg3 b).2.1)
        have m3 := mod3_mul_mod A.inv.m22 ((affApply A.M b p).2.2 + (neg3 b).2.2)
        have r1 := mod3_mod_mul A.inv.m20 ((affApply A.M b p).1 + (neg3 b).1)
        have r2 := mod3_mod_mul A.inv.m21 ((affApply A.M b p).2.1 + (neg3 b).2.1)
        have r3 := mod3_mod_mul A.inv.m22 ((affApply A.M b p).2.2 + (neg3 b).2.2)
        have hexp : r.1 * ((affApply A.M b p).1 + (neg3 b).1) +
            r.2.1 * ((affApply A.M b p).2.1 + (neg3 b).2.1) +
            r.2.2 * ((affApply A.M b p).2.2 + (neg3 b).2.2) =
            (r.1 * (affApply A.M b p).1 + r.2.1 * (affApply A.M b p).2.1 + r.2.2 * (affApply A.M b p).2.2) +
            (r.1 * (neg3 b).1 + r.2.1 * (neg3 b).2.1 + r.2.2 * (neg3 b).2.2) := by
          simp only [Nat.mul_add]; omega
        dsimp only [r, c_shift] at hexp r1 r2 r3 ⊢; omega
      rw [hdot, hkn _ hq] at hinv
      dsimp only at hinv; omega
    unfold onPlane
    have hp3 : p.2.2 < 3 := (mem_ptsF3.mp hp).2.2
    have hc3 : c_shift < 3 := Nat.mod_lt _ (by decide)
    have hiff : (0 * p.1 + 0 * p.2.1 + 1 * p.2.2) % 3 = z ↔
        (n.1 * (affApply A.M b p).1 + n.2.1 * (affApply A.M b p).2.1 + n.2.2 * (affApply A.M b p).2.2) % 3 = d := by
      dsimp only [d]; rcases hk12 with rfl | rfl <;> omega
    by_cases h : (0 * p.1 + 0 * p.2.1 + 1 * p.2.2) % 3 = z
    · simp only [h, hiff.mp h, decide_true]
    · simp only [h, mt hiff.mpr h, decide_false]
  have hprof := of_decide_eq_true (List.all_eq_true.mp cap9Witness_no_432 n hn)
  have h0 := hshift_plane 0 (by decide)
  have h1 := hshift_plane 1 (by decide)
  have h2 := hshift_plane 2 (by decide)
  rw [planeCount_z_eq_pop9 T 0 (by decide)] at h0
  rw [planeCount_z_eq_pop9 T 1 (by decide)] at h1
  rw [planeCount_z_eq_pop9 T 2 (by decide)] at h2
  have hc3 : c_shift < 3 := Nat.mod_lt _ (by decide)
  have hcs : c_shift = 0 ∨ c_shift = 1 ∨ c_shift = 2 := by omega
  have hperm_prof : ∀ a b c : Nat,
      ((a = 1 ∧ b = 4 ∧ c = 4) ∨ (a = 4 ∧ b = 1 ∧ c = 4) ∨
       (a = 4 ∧ b = 4 ∧ c = 1) ∨ (a = 3 ∧ b = 3 ∧ c = 3)) →
      ∀ (x y z : Nat),
      ((x = a ∧ y = b ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨ (x = c ∧ y = a ∧ z = b) ∨
       (x = a ∧ y = c ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a) ∨ (x = b ∧ y = a ∧ z = c)) →
      (x = 1 ∧ y = 4 ∧ z = 4) ∨ (x = 4 ∧ y = 1 ∧ z = 4) ∨
      (x = 4 ∧ y = 4 ∧ z = 1) ∨ (x = 3 ∧ y = 3 ∧ z = 3) := by
    intro a b c hp x y z hord
    rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hord with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                     ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  dsimp only
  apply hperm_prof (planeCount cap9Witness n 0) (planeCount cap9Witness n 1) (planeCount cap9Witness n 2) hprof
  have heval : ∀ (a b c : Nat), (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨
      (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 2) →
      (planeCount cap9Witness n a = planeCount cap9Witness n 0 ∧ planeCount cap9Witness n b = planeCount cap9Witness n 1 ∧ planeCount cap9Witness n c = planeCount cap9Witness n 2) ∨
      (planeCount cap9Witness n a = planeCount cap9Witness n 1 ∧ planeCount cap9Witness n b = planeCount cap9Witness n 2 ∧ planeCount cap9Witness n c = planeCount cap9Witness n 0) ∨
      (planeCount cap9Witness n a = planeCount cap9Witness n 2 ∧ planeCount cap9Witness n b = planeCount cap9Witness n 0 ∧ planeCount cap9Witness n c = planeCount cap9Witness n 1) ∨
      (planeCount cap9Witness n a = planeCount cap9Witness n 0 ∧ planeCount cap9Witness n b = planeCount cap9Witness n 2 ∧ planeCount cap9Witness n c = planeCount cap9Witness n 1) ∨
      (planeCount cap9Witness n a = planeCount cap9Witness n 2 ∧ planeCount cap9Witness n b = planeCount cap9Witness n 1 ∧ planeCount cap9Witness n c = planeCount cap9Witness n 0) ∨
      (planeCount cap9Witness n a = planeCount cap9Witness n 1 ∧ planeCount cap9Witness n b = planeCount cap9Witness n 0 ∧ planeCount cap9Witness n c = planeCount cap9Witness n 2) := by
    rintro a b c (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp
  rcases hk12 with rfl | rfl <;> rcases hcs with hcs | hcs | hcs <;>
  · rw [hcs] at h0 h1 h2; dsimp only at h0 h1 h2
    rw [h0, h1, h2]
    exact heval _ _ _ (by decide)

/-- Check ALL 9-caps disjoint from `cap9Witness` using its 6-point `z`-slice complements! -/
private def cap9Z0 : Nat := 1 + 2 + 8      -- {(0,0),(0,1),(1,0)} = 11
private def cap9Z1 : Nat := 1 + 2 + 8      -- {(0,0),(0,1),(1,0)} = 11
private def cap9Z2 : Nat := 16 + 32 + 128  -- {(1,1),(1,2),(2,1)} = 176

private def disj2 (a b : Nat) : Bool :=
  (List.range 9).all (fun i => !(bit9 a i && bit9 b i))

private def disj01Lit : Nat → List (Nat × List (Nat × Nat))
  | 1 => [(4,[(0,2)]),(16,[(1,1)]),(32,[(1,2)]),(64,[(2,0)]),(128,[(2,1)]),(256,[(2,2)])]
  | 3 => [(52,[(0,2),(1,1),(1,2)]),(100,[(0,2),(1,2),(2,0)]),(112,[(1,1),(1,2),(2,0)]),(148,[(0,2),(1,1),(2,1)]),(164,[(0,2),(1,2),(2,1)]),(176,[(1,1),(1,2),(2,1)]),(196,[(0,2),(2,0),(2,1)]),(208,[(1,1),(2,0),(2,1)]),(224,[(1,2),(2,0),(2,1)]),(276,[(0,2),(1,1),(2,2)]),(304,[(1,1),(1,2),(2,2)]),(324,[(0,2),(2,0),(2,2)]),(336,[(1,1),(2,0),(2,2)]),(352,[(1,2),(2,0),(2,2)]),(388,[(0,2),(2,1),(2,2)]),(400,[(1,1),(2,1),(2,2)]),(416,[(1,2),(2,1),(2,2)])]
  | _ => [(180,[(0,2),(1,1),(1,2),(2,1)]),(228,[(0,2),(1,2),(2,0),(2,1)]),(240,[(1,1),(1,2),(2,0),(2,1)]),(368,[(1,1),(1,2),(2,0),(2,2)]),(404,[(0,2),(1,1),(2,1),(2,2)]),(432,[(1,1),(1,2),(2,1),(2,2)])]

private def disj2Lit : Nat → List (Nat × List (Nat × Nat))
  | 1 => [(1,[(0,0)]),(2,[(0,1)]),(4,[(0,2)]),(8,[(1,0)]),(64,[(2,0)]),(256,[(2,2)])]
  | 3 => [(11,[(0,0),(0,1),(1,0)]),(13,[(0,0),(0,2),(1,0)]),(14,[(0,1),(0,2),(1,0)]),(67,[(0,0),(0,1),(2,0)]),(69,[(0,0),(0,2),(2,0)]),(70,[(0,1),(0,2),(2,0)]),(74,[(0,1),(1,0),(2,0)]),(76,[(0,2),(1,0),(2,0)]),(259,[(0,0),(0,1),(2,2)]),(261,[(0,0),(0,2),(2,2)]),(262,[(0,1),(0,2),(2,2)]),(265,[(0,0),(1,0),(2,2)]),(268,[(0,2),(1,0),(2,2)]),(321,[(0,0),(2,0),(2,2)]),(322,[(0,1),(2,0),(2,2)]),(324,[(0,2),(2,0),(2,2)]),(328,[(1,0),(2,0),(2,2)])]
  | _ => [(78,[(0,1),(0,2),(1,0),(2,0)]),(269,[(0,0),(0,2),(1,0),(2,2)]),(323,[(0,0),(0,1),(2,0),(2,2)]),(325,[(0,0),(0,2),(2,0),(2,2)]),(326,[(0,1),(0,2),(2,0),(2,2)]),(332,[(0,2),(1,0),(2,0),(2,2)])]

private theorem disjLit_complete :
    allRange512 (fun c =>
      (!(disj2 c cap9Z0 && isCap2Code c && decide (pop9 c = 1 || pop9 c = 3 || pop9 c = 4)) || (disj01Lit (pop9 c)).any (fun e => e.1 == c)) &&
      (!(disj2 c cap9Z2 && isCap2Code c && decide (pop9 c = 1 || pop9 c = 3 || pop9 c = 4)) || (disj2Lit (pop9 c)).any (fun e => e.1 == c))) 9 0 = true := by
  decide

private theorem disjLit_pts_valid :
    ([1, 3, 4] : List Nat).all (fun sz =>
      (disj01Lit sz ++ disj2Lit sz).all (fun e =>
        allP2.all (fun p => decide (e.2.contains p = bit9 e.1 (3 * p.1 + p.2))))) = true := by
  decide

private theorem cap9Witness_disjoint_check :
    ([(1, 4, 4), (4, 1, 4), (4, 4, 1), (3, 3, 3)] : List (Nat × Nat × Nat)).all (fun s =>
      allTree (disj01Lit s.1) (fun e0 =>
        allTree (disj01Lit s.2.1) (fun e1 =>
          let al := allowedPts e0.2 e1.2
          let rem := al.filter (fun p => !(p == (1, 1) || p == (1, 2) || p == (2, 1)))
          if rem.length < s.2.2 then true
          else (disj2Lit s.2.2).all (fun e2 =>
            if !(e2.2.all (fun p => rem.contains p)) then true
            else decide ((e0.1 = 176 && e1.1 = 176 && e2.1 = 324) || (e0.1 = 324 && e1.1 = 324 && e2.1 = 11)))))) = true := by
  decide

/-- The only 9-caps disjoint from `cap9Witness` are `cap9Witness + (1,1,0)` and `cap9Witness + (2,2,0)`! -/
theorem cap9_disjoint_cap9Witness {C : Pt3 → Bool} (hcap : IsCapF3 C) (h9 : count3 3 C = 9)
    (hdisj : ∀ p ∈ ptsF3, cap9Witness p = true → C p = false) :
    (∀ p ∈ ptsF3, C p = cap9Witness (sub3 p (1, 1, 0))) ∨
    (∀ p ∈ ptsF3, C p = cap9Witness (sub3 p (2, 2, 0))) := by
  let c0 := sliceCode C 0; let c1 := sliceCode C 1; let c2 := sliceCode C 2
  have hprof := cap9_zslice_profile hcap h9
  have hd0 : disj2 c0 cap9Z0 = true := by
    unfold disj2; rw [List.all_eq_true]; intro i hi
    have hi9 := List.mem_range.mp hi
    cases hbi : bit9 cap9Z0 i with
    | false => simp
    | true =>
      have hcw : cap9Witness (i / 3, i % 3, 0) = true := by
        have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [cap9Z0, bit9, pow2_9, cap9Witness]
      have hCf := hdisj _ (mem_ptsF3_mk (by omega) (by omega) (by decide)) hcw
      rw [(bit9_sliceCode C 0).2.1 i hi9, hCf]; rfl
  have hd1 : disj2 c1 cap9Z1 = true := by
    unfold disj2; rw [List.all_eq_true]; intro i hi
    have hi9 := List.mem_range.mp hi
    cases hbi : bit9 cap9Z1 i with
    | false => simp
    | true =>
      have hcw : cap9Witness (i / 3, i % 3, 1) = true := by
        have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [cap9Z1, bit9, pow2_9, cap9Witness]
      have hCf := hdisj _ (mem_ptsF3_mk (by omega) (by omega) (by decide)) hcw
      rw [(bit9_sliceCode C 1).2.1 i hi9, hCf]; rfl
  have hd2 : disj2 c2 cap9Z2 = true := by
    unfold disj2; rw [List.all_eq_true]; intro i hi
    have hi9 := List.mem_range.mp hi
    cases hbi : bit9 cap9Z2 i with
    | false => simp
    | true =>
      have hcw : cap9Witness (i / 3, i % 3, 2) = true := by
        have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [cap9Z2, bit9, pow2_9, cap9Witness]
      have hCf := hdisj _ (mem_ptsF3_mk (by omega) (by omega) (by decide)) hcw
      rw [(bit9_sliceCode C 2).2.1 i hi9, hCf]; rfl
  have hnc : noCrossLine2 c0 c1 c2 = true := by
    unfold noCrossLine2; rw [List.all_eq_true]; intro i hi
    have hi9 := List.mem_range.mp hi
    cases hbi : bit9 c0 i with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
      intro j hj; have hj9 := List.mem_range.mp hj
      cases hbj : bit9 c1 j with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        let k := 3 * ((6 - i / 3 - j / 3) % 3) + (6 - i % 3 - j % 3) % 3
        have hk9 : k < 9 := by dsimp [k]; omega
        cases hbk : bit9 c2 k with
        | false => rfl
        | true =>
          exfalso
          exact hcap _ (mem_ptsF3_mk (by omega) (by omega) (by decide))
                     _ (mem_ptsF3_mk (by omega) (by omega) (by decide))
                     _ (mem_ptsF3_mk (by omega) (by omega) (by decide))
                     ((bit9_sliceCode C 0).2.1 i hi9 ▸ hbi)
                     ((bit9_sliceCode C 1).2.1 j hj9 ▸ hbj)
                     ((bit9_sliceCode C 2).2.1 k hk9 ▸ hbk)
                     (by intro h; have := congrArg (fun p => p.2.2) h; simp at this)
                     (by simp only [isMid3, Bool.and_eq_true, decide_eq_true_eq]; dsimp [k]; exact ⟨⟨by omega, by omega⟩, by decide⟩)
  dsimp only [c0, c1, c2] at *
  have hmem_s : (pop9 (sliceCode C 0), pop9 (sliceCode C 1), pop9 (sliceCode C 2)) ∈ ([(1, 4, 4), (4, 1, 4), (4, 4, 1), (3, 3, 3)] : List (Nat × Nat × Nat)) := by
    rcases hprof with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp [h0, h1, h2]
  have hsz_in : (pop9 (sliceCode C 0) = 1 ∨ pop9 (sliceCode C 0) = 3 ∨ pop9 (sliceCode C 0) = 4) ∧
      (pop9 (sliceCode C 1) = 1 ∨ pop9 (sliceCode C 1) = 3 ∨ pop9 (sliceCode C 1) = 4) ∧
      (pop9 (sliceCode C 2) = 1 ∨ pop9 (sliceCode C 2) = 3 ∨ pop9 (sliceCode C 2) = 4) := by
    rcases hprof with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> simp [a,b,c]
  have hget0 : ∃ e0 ∈ disj01Lit (pop9 (sliceCode C 0)), e0.1 = sliceCode C 0 := by
    have h := all_512_check disjLit_complete (bit9_sliceCode C 0).1
    have h1 : (disj2 (sliceCode C 0) cap9Z0 && isCap2Code (sliceCode C 0) && decide (pop9 (sliceCode C 0) = 1 || pop9 (sliceCode C 0) = 3 || pop9 (sliceCode C 0) = 4)) = true := by
      rcases hsz_in.1 with hs | hs | hs <;> simp [hd0, isCap2Code_of_isCapF3 hcap 0 (by decide), hs]
    simp only [h1, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    obtain ⟨e, he, hEq⟩ := List.any_eq_true.mp h.1
    exact ⟨e, he, beq_iff_eq.mp hEq⟩
  have hget1 : ∃ e1 ∈ disj01Lit (pop9 (sliceCode C 1)), e1.1 = sliceCode C 1 := by
    have h := all_512_check disjLit_complete (bit9_sliceCode C 1).1
    have hd1' : disj2 (sliceCode C 1) cap9Z0 = true := hd1
    have h1 : (disj2 (sliceCode C 1) cap9Z0 && isCap2Code (sliceCode C 1) && decide (pop9 (sliceCode C 1) = 1 || pop9 (sliceCode C 1) = 3 || pop9 (sliceCode C 1) = 4)) = true := by
      rcases hsz_in.2.1 with hs | hs | hs <;> simp [hd1', isCap2Code_of_isCapF3 hcap 1 (by decide), hs]
    simp only [h1, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    obtain ⟨e, he, hEq⟩ := List.any_eq_true.mp h.1
    exact ⟨e, he, beq_iff_eq.mp hEq⟩
  have hget2 : ∃ e2 ∈ disj2Lit (pop9 (sliceCode C 2)), e2.1 = sliceCode C 2 := by
    have h := all_512_check disjLit_complete (bit9_sliceCode C 2).1
    have h1 : (disj2 (sliceCode C 2) cap9Z2 && isCap2Code (sliceCode C 2) && decide (pop9 (sliceCode C 2) = 1 || pop9 (sliceCode C 2) = 3 || pop9 (sliceCode C 2) = 4)) = true := by
      rcases hsz_in.2.2 with hs | hs | hs <;> simp [hd2, isCap2Code_of_isCapF3 hcap 2 (by decide), hs]
    simp only [h1, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    obtain ⟨e, he, hEq⟩ := List.any_eq_true.mp h.2
    exact ⟨e, he, beq_iff_eq.mp hEq⟩
  obtain ⟨e0, he0, he0_eq⟩ := hget0
  obtain ⟨e1, he1, he1_eq⟩ := hget1
  obtain ⟨e2, he2, he2_eq⟩ := hget2
  have hvalid_e : ∀ (sz : Nat) (e : Nat × List (Nat × Nat)), sz ∈ ([1, 3, 4] : List Nat) →
      e ∈ disj01Lit sz ++ disj2Lit sz → ∀ p ∈ allP2, e.2.contains p = bit9 e.1 (3 * p.1 + p.2) := by
    intro sz e hsz he p hp
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp disjLit_pts_valid sz hsz) e he) p hp)
  have hsz0 : pop9 (sliceCode C 0) ∈ ([1, 3, 4] : List Nat) := by rcases hsz_in.1 with h | h | h <;> simp [h]
  have hsz1 : pop9 (sliceCode C 1) ∈ ([1, 3, 4] : List Nat) := by rcases hsz_in.2.1 with h | h | h <;> simp [h]
  have hsz2 : pop9 (sliceCode C 2) ∈ ([1, 3, 4] : List Nat) := by rcases hsz_in.2.2 with h | h | h <;> simp [h]
  have he0_pt := hvalid_e _ e0 hsz0 (List.mem_append.mpr (Or.inl he0))
  have he1_pt := hvalid_e _ e1 hsz1 (List.mem_append.mpr (Or.inl he1))
  have he2_pt := hvalid_e _ e2 hsz2 (List.mem_append.mpr (Or.inr he2))
  let al := allowedPts e0.2 e1.2
  let rem := al.filter (fun p => !(p == (1, 1) || p == (1, 2) || p == (2, 1)))
  have he2_in_rem : e2.2.all (fun p => rem.contains p) = true := by
    have hallP2_3 : ∀ a ∈ allP2, ∀ b ∈ allP2,
        (third3M a.1 b.1, third3M a.2 b.2) = ((6 - a.1 - b.1) % 3, (6 - a.2 - b.2) % 3) := by decide
    have he2_sub : ∀ p ∈ e2.2, p ∈ allP2 := by
      have hall : ([1, 3, 4] : List Nat).all (fun sz => (disj2Lit sz).all (fun e => e.2.all (fun p => allP2.contains p))) = true := by decide
      intro p hp; exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall _ hsz2) e2 he2) p hp)
    have he0_sub : ∀ p ∈ e0.2, p ∈ allP2 := by
      have hall : ([1, 3, 4] : List Nat).all (fun sz => (disj01Lit sz).all (fun e => e.2.all (fun p => allP2.contains p))) = true := by decide
      intro p hp; exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall _ hsz0) e0 he0) p hp)
    have he1_sub : ∀ p ∈ e1.2, p ∈ allP2 := by
      have hall : ([1, 3, 4] : List Nat).all (fun sz => (disj01Lit sz).all (fun e => e.2.all (fun p => allP2.contains p))) = true := by decide
      intro p hp; exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall _ hsz1) e1 he1) p hp)
    rw [List.all_eq_true]; intro p hp
    have hp2 : p ∈ allP2 := he2_sub p hp
    have hb2 : bit9 (sliceCode C 2) (3 * p.1 + p.2) = true := by
      rw [← he2_eq, ← he2_pt p hp2]; exact List.contains_iff_mem.mpr hp
    apply List.contains_iff_mem.mpr; apply List.mem_filter.mpr
    constructor
    · apply List.mem_filter.mpr; refine ⟨hp2, ?_⟩
      rw [List.all_eq_true]; intro a ha; rw [List.all_eq_true]; intro b hb
      have ha2 := he0_sub a ha; have hb2' := he1_sub b hb
      have hba : bit9 (sliceCode C 0) (3 * a.1 + a.2) = true := by rw [← he0_eq, ← he0_pt a ha2]; exact List.contains_iff_mem.mpr ha
      have hbb : bit9 (sliceCode C 1) (3 * b.1 + b.2) = true := by rw [← he1_eq, ← he1_pt b hb2']; exact List.contains_iff_mem.mpr hb
      have ha_lt : 3 * a.1 + a.2 < 9 := by
        have h : allP2.all (fun q => decide (3 * q.1 + q.2 < 9)) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp h a ha2)
      have hb_lt : 3 * b.1 + b.2 < 9 := by
        have h : allP2.all (fun q => decide (3 * q.1 + q.2 < 9)) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp h b hb2')
      have h3 := hallP2_3 a ha2 b hb2'
      cases hmatch : (third3M a.1 b.1 == p.1 && third3M a.2 b.2 == p.2) with
      | false => rfl
      | true =>
        exfalso
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        have h1 := List.all_eq_true.mp hnc (3 * a.1 + a.2) (List.mem_range.mpr ha_lt)
        simp only [hba, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
        have h2 := List.all_eq_true.mp h1 (3 * b.1 + b.2) (List.mem_range.mpr hb_lt)
        simp only [hbb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h2
        have hidx_eq : 3 * ((6 - (3 * a.1 + a.2) / 3 - (3 * b.1 + b.2) / 3) % 3) +
            (6 - (3 * a.1 + a.2) % 3 - (3 * b.1 + b.2) % 3) % 3 = 3 * p.1 + p.2 := by
          have ha3 : a.1 < 3 ∧ a.2 < 3 := by
            have h : allP2.all (fun q => decide (q.1 < 3 ∧ q.2 < 3)) = true := by decide
            exact of_decide_eq_true (List.all_eq_true.mp h a ha2)
          have hb3 : b.1 < 3 ∧ b.2 < 3 := by
            have h : allP2.all (fun q => decide (q.1 < 3 ∧ q.2 < 3)) = true := by decide
            exact of_decide_eq_true (List.all_eq_true.mp h b hb2')
          have e1 := congrArg Prod.fst h3; have e2 := congrArg Prod.snd h3
          dsimp only at e1 e2; rw [hmatch.1] at e1; rw [hmatch.2] at e2; omega
        rw [hidx_eq, hb2] at h2; cases h2
    · have hp_not : !(p == (1, 1) || p == (1, 2) || p == (2, 1)) = true := by
        have h := List.all_eq_true.mp hd2 (3 * p.1 + p.2) (List.mem_range.mpr (by
          have h9 : allP2.all (fun q => decide (3 * q.1 + q.2 < 9)) = true := by decide
          exact of_decide_eq_true (List.all_eq_true.mp h9 p hp2)))
        simp only [hb2, Bool.true_and, Bool.not_eq_true'] at h
        have hcheck : allP2.all (fun q => decide (bit9 cap9Z2 (3 * q.1 + q.2) = (q == (1, 1) || q == (1, 2) || q == (2, 1)))) = true := by decide
        have heq := of_decide_eq_true (List.all_eq_true.mp hcheck p hp2)
        rw [← heq, h]; rfl
      exact hp_not
  have hrem_ge : pop9 (sliceCode C 2) ≤ rem.length := by
    have he2_nd_len : e2.2.Nodup ∧ e2.2.length = pop9 (sliceCode C 2) := by
      have hall : ([1, 3, 4] : List Nat).all (fun sz => (disj2Lit sz).all (fun e => decide (e.2.Nodup) && decide (e.2.length = sz))) = true := by decide
      have h := List.all_eq_true.mp (List.all_eq_true.mp hall _ hsz2) e2 he2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h
    rw [← he2_nd_len.2]
    have hsub_len : ∀ (l1 l2 : List (Nat × Nat)), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
      intro l1; induction l1 with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a as ih =>
        intro l2 hnd hsub
        have ha2 : a ∈ l2 := hsub a (List.mem_cons_self ..)
        obtain ⟨u, v, rfl⟩ := List.append_of_mem ha2
        have hrec := ih (u ++ v) (List.nodup_cons.mp hnd).2 (fun x hx => by
          have := hsub x (List.mem_cons_of_mem a hx)
          rcases List.mem_append.mp this with hu | hav
          · exact List.mem_append.mpr (Or.inl hu)
          · rcases List.mem_cons.mp hav with rfl | hv
            · exact absurd hx (List.nodup_cons.mp hnd).1
            · exact List.mem_append.mpr (Or.inr hv))
        simp only [List.length_cons, List.length_append] at hrec ⊢; omega
    exact hsub_len e2.2 rem he2_nd_len.1 (fun p hp => List.contains_iff_mem.mp (List.all_eq_true.mp he2_in_rem p hp))
  have hres0 := allTree_eq_true (allTree_eq_true
    (List.all_eq_true.mp cap9Witness_disjoint_check _ hmem_s) e0 he0) e1 he1
  have hnotlt : ¬ (rem.length < pop9 (sliceCode C 2)) := by omega
  dsimp only [rem, al] at hnotlt
  simp only [hnotlt, ↓reduceIte] at hres0
  have hres := List.all_eq_true.mp hres0 e2 he2
  dsimp only [rem, al] at he2_in_rem
  simp only [he2_in_rem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
             Bool.or_eq_true, Bool.and_eq_true, he0_eq, he1_eq, he2_eq] at hres
  have hmatch_pt : ∀ (s : Pt3) (a0 a1 a2 : Nat),
      (ptsF3.all (fun p =>
        let b := if p.2.2 == 0 then bit9 a0 (3 * p.1 + p.2.1)
                 else if p.2.2 == 1 then bit9 a1 (3 * p.1 + p.2.1)
                 else bit9 a2 (3 * p.1 + p.2.1)
        decide (b = cap9Witness (sub3 p s))) = true) →
      sliceCode C 0 = a0 → sliceCode C 1 = a1 → sliceCode C 2 = a2 →
      ∀ p ∈ ptsF3, C p = cap9Witness (sub3 p s) := by
    intro s a0 a1 a2 hall e0 e1 e2 p hp
    have h1 := of_decide_eq_true (List.all_eq_true.mp hall p hp)
    rw [← h1]
    obtain ⟨hx, hy, hz⟩ := mem_ptsF3.mp hp
    have hi9 : 3 * p.1 + p.2.1 < 9 := by omega
    have hpt : ((3 * p.1 + p.2.1) / 3, (3 * p.1 + p.2.1) % 3, p.2.2) = p := by
      rcases p with ⟨x, y, z⟩; dsimp only at hx hy hz ⊢; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, trivial⟩
    have hc : p.2.2 = 0 ∨ p.2.2 = 1 ∨ p.2.2 = 2 := by omega
    rcases hc with hz0 | hz1 | hz2
    · simp only [hz0, beq_self_eq_true, ↓reduceIte, ← e0]
      rw [(bit9_sliceCode C 0).2.1 _ hi9, ← hz0, hpt]
    · simp only [hz1, beq_iff_eq, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, ← e1]
      rw [(bit9_sliceCode C 1).2.1 _ hi9, ← hz1, hpt]
    · simp only [hz2, beq_iff_eq, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, ← e2]
      rw [(bit9_sliceCode C 2).2.1 _ hi9, ← hz2, hpt]
  rcases hres with ⟨⟨e0, e1⟩, e2⟩ | ⟨⟨e0, e1⟩, e2⟩
  · exact Or.inl (hmatch_pt (1, 1, 0) 176 176 324 (by decide) e0 e1 e2)
  · exact Or.inr (hmatch_pt (2, 2, 0) 324 324 11 (by decide) e0 e1 e2)

/-- **SUMSET DICHOTOMY FOR ANY TWO 9-CAPS (`cap9_sumset_all_or_negTrans`):**
    For ANY two 9-caps `A, B ⊆ 𝔽_3^3`, EITHER `B` is a translate of `-A`, OR `A + B = 𝔽_3^3` (all 27 points)! -/
theorem cap9_sumset_all_or_negTrans {A B : Pt3 → Bool}
    (hA : IsCapF3 A) (hA9 : count3 3 A = 9)
    (hB : IsCapF3 B) (hB9 : count3 3 B = 9) :
    (∃ s ∈ ptsF3, ∀ u ∈ ptsF3, B u = A (sub3 s u)) ∨
    (∀ t ∈ ptsF3, ∃ a ∈ ptsF3, ∃ b ∈ ptsF3, A a = true ∧ B b = true ∧ add3 a b = t) := by
  by_cases hall : ∀ t ∈ ptsF3, ∃ a ∈ ptsF3, ∃ b ∈ ptsF3, A a = true ∧ B b = true ∧ add3 a b = t
  · exact Or.inr hall
  · left
    -- Extract a missing sum `t0 ∈ ptsF3` (`∀ a b, A a → B b → a + b ≠ t0`).
    have hex_miss : ∃ t0 ∈ ptsF3, ∀ a ∈ ptsF3, ∀ b ∈ ptsF3, A a = true → B b = true → add3 a b ≠ t0 := by
      have hdec : ¬ (ptsF3.all (fun t => ptsF3.any (fun a => A a && B (sub3 t a))) = true) := by
        intro h; apply hall; intro t ht
        obtain ⟨a, ha, hab⟩ := List.any_eq_true.mp (List.all_eq_true.mp h t ht)
        simp only [Bool.and_eq_true] at hab
        refine ⟨a, ha, sub3 t a, sub3_mem t a, hab.1, hab.2, ?_⟩
        rw [add3_comm, add3_sub3_cancel ht]
      -- Find `t0 ∈ ptsF3` where `ptsF3.any ... = false`!
      have hex_f : ∃ t0 ∈ ptsF3, ptsF3.any (fun a => A a && B (sub3 t0 a)) = false := by
        have aux : ∀ (l : List Pt3) (P : Pt3 → Bool), l.all P ≠ true → ∃ x ∈ l, P x = false := by
          intro l P; induction l with
          | nil => intro h; exact absurd rfl h
          | cons x xs ih =>
            intro h; rw [List.all_cons] at h
            cases hpx : P x with
            | false => exact ⟨x, List.mem_cons_self .., hpx⟩
            | true =>
              rw [hpx, Bool.true_and] at h
              obtain ⟨y, hy, hpy⟩ := ih h
              exact ⟨y, List.mem_cons_of_mem x hy, hpy⟩
        exact aux ptsF3 _ hdec
      obtain ⟨t0, ht0, hnone⟩ := hex_f
      refine ⟨t0, ht0, fun a ha b hb hta htb heq => ?_⟩
      have hba : sub3 t0 a = b := by rw [← heq, add3_comm a b, sub3_add3_cancel hb]
      have hfalse := List.any_eq_false.mp hnone a ha
      rw [hta, hba, htb] at hfalse; exact hfalse rfl
    obtain ⟨t0, ht0, hmiss⟩ := hex_miss
    -- Map `A` to `cap9Witness` via `(M, b0)`, and let `C(p) = (affImg M b0 B)(sub3 t' p)`!
    obtain ⟨M, b0, hMb⟩ := cap9_agl_to_cap9Witness hA hA9
    let negId : GL3 := GL3.ofCheck ⟨2,0,0, 0,2,0, 0,0,2⟩ ⟨2,0,0, 0,2,0, 0,0,2⟩ (by decide) (by decide)
    let t' := add3 (matMulPt M.M t0) (add3 b0 b0)
    -- Define `C := affImg (negId.comp M) (sub3 t' b0)?` Even simpler: define `C := affImg negId t' (affImg M b0 B)`!
    let B' := affImg M b0 B
    let C := affImg negId t' B'
    have hC_cap : IsCapF3 C := affImg_isCapF3 negId t' (affImg_isCapF3 M b0 hB)
    have hC_9 : count3 3 C = 9 := by rw [affImg_count, affImg_count]; exact hB9
    have hneg_inv : ∀ q ∈ ptsF3, affInvPt negId t' q = sub3 t' q := by
      intro q hq; unfold affInvPt negId GL3.ofCheck matMulPt sub3 add3 neg3
      obtain ⟨hx, hy, hz⟩ := mem_ptsF3.mp hq; simp only [Prod.mk.injEq]; omega
    have hC_disj : ∀ p ∈ ptsF3, cap9Witness p = true → C p = false := by
      intro p hp hcw
      cases hcp : C p with
      | false => rfl
      | true =>
        exfalso
        have hAp : affImg M b0 A p = true := by rw [hMb p hp]; exact hcw
        have hBp : B' (sub3 t' p) = true := by
          dsimp only [C, affImg] at hcp; rwa [hneg_inv p hp] at hcp
        let a := affInvPt M b0 p
        let b := affInvPt M b0 (sub3 t' p)
        have ha : a ∈ ptsF3 := matMulPt_mem _ _
        have hb : b ∈ ptsF3 := matMulPt_mem _ _
        have hsum : add3 a b = t0 := by
          have hMsum : matMulPt M.M (add3 a b) = matMulPt M.M t0 := by
            rw [matMulPt_add]
            have e1 := affApply_affInvPt M b0 p hp
            have e2 := affApply_affInvPt M b0 (sub3 t' p) (sub3_mem _ _)
            unfold affApply at e1 e2
            have he : add3 (add3 (matMulPt M.M a) b0) (add3 (matMulPt M.M b) b0) = t' := by
              rw [e1, e2, add3_comm, add3_sub3_cancel (add3_mem _ _)]
            dsimp only [t'] at he
            have hm1 := matMulPt_mem M.M a; have hm2 := matMulPt_mem M.M b; have hmt := matMulPt_mem M.M t0
            obtain ⟨ha1, ha2, ha3⟩ := mem_ptsF3.mp hm1; obtain ⟨hb1, hb2, hb3⟩ := mem_ptsF3.mp hm2
            obtain ⟨ht1, ht2, ht3⟩ := mem_ptsF3.mp hmt
            have hcan : ∀ x y z w : Nat, x < 3 → y < 3 → z < 3 →
                ((x + w) % 3 + (y + w) % 3) % 3 = (z + (w + w) % 3) % 3 → (x + y) % 3 = z := by
              intro x y z w hx hy hz h
              rw [Nat.mod_add_mod, Nat.add_mod_mod] at h
              have h2 : (z + (w + w) % 3) % 3 = (z + w + w) % 3 := by rw [Nat.add_mod_mod, Nat.add_assoc]
              rw [h2] at h; omega
            unfold add3 at he ⊢; simp only [Prod.mk.injEq] at he
            apply Prod.ext
            · exact hcan _ _ _ _ ha1 hb1 ht1 he.1
            · apply Prod.ext
              · exact hcan _ _ _ _ ha2 hb2 ht2 he.2.1
              · exact hcan _ _ _ _ ha3 hb3 ht3 he.2.2
          have := congrArg (matMulPt M.inv) hMsum
          rwa [M.hleft _ (add3_mem _ _), M.hleft _ ht0] at this
        exact hmiss a ha b hb hAp hBp hsum
    have hdisj_res := cap9_disjoint_cap9Witness hC_cap hC_9 hC_disj
    -- Both branches give `C p = cap9Witness (sub3 p v)` for `v ∈ {(1,1,0), (2,2,0)}`, hence `B u = A (sub3 s u)`!
    have hfinish : ∀ v : Pt3, v ∈ ptsF3 → (∀ p ∈ ptsF3, C p = cap9Witness (sub3 p v)) →
        ∃ s ∈ ptsF3, ∀ u ∈ ptsF3, B u = A (sub3 s u) := by
      intro v hv_mem hv
      let s := sub3 t0 (matMulPt M.inv v)
      refine ⟨s, sub3_mem _ _, fun u hu => ?_⟩
      let q := affApply M.M b0 u
      have hq : q ∈ ptsF3 := affApply_mem _ _ _
      let p := sub3 t' q
      have hp : p ∈ ptsF3 := sub3_mem _ _
      have hCp : C p = B u := by
        dsimp only [C, affImg]; rw [hneg_inv p hp]
        have hsub : sub3 t' (sub3 t' q) = q := by
          obtain ⟨hx, hy, hz⟩ := mem_ptsF3.mp hq
          have hn : ∀ k, (3 - k % 3) % 3 = (2 * k) % 3 := fun k => by omega
          apply Prod.ext
          · unfold sub3 add3 neg3; simp only [hn, Nat.add_mod_mod]; omega
          · apply Prod.ext
            · unfold sub3 add3 neg3; simp only [hn, Nat.add_mod_mod]; omega
            · unfold sub3 add3 neg3; simp only [hn, Nat.add_mod_mod]; omega
        rw [hsub]; exact affImg_apply M b0 B u hu
      have hAs : cap9Witness (sub3 p v) = A (sub3 s u) := by
        rw [← hMb _ (sub3_mem _ _)]
        have hkey : affApply M.M b0 (sub3 s u) = sub3 p v := by
          dsimp only [s, p, q, t']
          unfold affApply sub3
          rw [matMulPt_add, matMulPt_add, matMulPt_neg, matMulPt_neg, M.hright v hv_mem]
          have h1 : ∀ a b c d : Pt3,
              add3 (add3 (add3 a (neg3 d)) (neg3 c)) b =
              add3 (add3 (add3 a (add3 b b)) (neg3 (add3 c b))) (neg3 d) := by
            intro a b c d
            unfold add3 neg3; simp only [Prod.mk.injEq]
            have hsc : ∀ x y z w : Nat,
                ((((x + (3 - w % 3) % 3) % 3 + (3 - z % 3) % 3) % 3 + y) % 3) =
                ((((x + (y + y) % 3) % 3 + (3 - (z + y) % 3 % 3) % 3) % 3 + (3 - w % 3) % 3) % 3) := by
              intro x y z w
              have hn : ∀ k, (3 - k % 3) % 3 = (2 * k) % 3 := fun k => by omega
              simp only [hn, Nat.add_mod_mod, Nat.mod_add_mod]; omega
            exact ⟨hsc _ _ _ _, hsc _ _ _ _, hsc _ _ _ _⟩
          exact h1 _ _ _ _
        rw [← hkey]; exact affImg_apply M b0 A (sub3 s u) (sub3_mem _ _)
      rw [← hCp, hv p hp, hAs]
    rcases hdisj_res with h1 | h2
    · exact hfinish (1, 1, 0) (by decide) h1
    · exact hfinish (2, 2, 0) (by decide) h2

/-! ## Section 5. Stabilizer Reduction & Complete Core Verification (`702 + 54` Cases) -/

/-- Negated canonical 9-cap `-cap9Witness`. -/
def negCap9Witness : Pt3 → Bool := fun p => cap9Witness (neg3 p)

/-- Non-translate sumset coverage for `(cap9Witness, negCap9Witness)`: covers all 25 points `t ∉ {(1,1,0), (2,2,0)}`! -/
private theorem cap9_negCap9_sumset_25 :
    ptsF3.all (fun t =>
      if t == (1, 1, 0) || t == (2, 2, 0) then true
      else ptsF3.any (fun a => cap9Witness a && negCap9Witness (sub3 t a))) = true := by
  decide

/-- 26-entry stabilizer lookup table mapping every nonzero `w ∈ 𝔽_3^3 \ {0}` to `{(0,0,1), (1,1,0)}`
    while stabilizing `cap9Witness` (`M*cap9 + b = cap9`) and `negCap9Witness` (`M*(-cap9) - b = -cap9`)! -/
def stabWTable (w : Pt3) : Mat3 × Pt3 :=
  match w with
  | (0, 0, 1) => (⟨0, 1, 0, 1, 0, 0, 0, 0, 1⟩, (0, 0, 0))
  | (0, 0, 2) => (⟨0, 1, 0, 1, 0, 0, 0, 0, 2⟩, (0, 0, 1))
  | (0, 1, 0) => (⟨1, 0, 0, 1, 0, 1, 2, 1, 0⟩, (0, 0, 0))
  | (0, 1, 1) => (⟨0, 2, 1, 1, 1, 2, 1, 2, 2⟩, (0, 0, 0))
  | (0, 1, 2) => (⟨0, 2, 2, 1, 1, 1, 1, 2, 1⟩, (1, 2, 2))
  | (0, 2, 0) => (⟨1, 0, 0, 1, 0, 1, 1, 2, 0⟩, (0, 0, 1))
  | (0, 2, 1) => (⟨0, 2, 2, 1, 1, 1, 2, 1, 2⟩, (1, 2, 2))
  | (0, 2, 2) => (⟨0, 2, 1, 1, 1, 2, 2, 1, 1⟩, (0, 0, 1))
  | (1, 0, 0) => (⟨0, 1, 0, 0, 1, 1, 1, 2, 0⟩, (0, 0, 0))
  | (1, 0, 1) => (⟨0, 2, 0, 1, 1, 2, 2, 1, 2⟩, (1, 0, 0))
  | (1, 0, 2) => (⟨0, 2, 0, 1, 1, 1, 2, 1, 1⟩, (1, 2, 2))
  | (1, 1, 0) => (⟨0, 1, 0, 0, 1, 1, 1, 2, 0⟩, (0, 0, 0))
  | (1, 1, 1) => (⟨0, 1, 2, 1, 0, 2, 0, 0, 1⟩, (1, 1, 2))
  | (1, 1, 2) => (⟨0, 1, 1, 1, 0, 1, 0, 0, 2⟩, (0, 0, 0))
  | (1, 2, 0) => (⟨2, 2, 0, 2, 2, 1, 2, 1, 0⟩, (1, 1, 2))
  | (1, 2, 1) => (⟨0, 2, 2, 1, 1, 0, 1, 2, 2⟩, (1, 0, 1))
  | (1, 2, 2) => (⟨0, 2, 1, 1, 1, 0, 1, 2, 1⟩, (0, 0, 0))
  | (2, 0, 0) => (⟨0, 1, 0, 0, 1, 1, 2, 1, 0⟩, (0, 0, 1))
  | (2, 0, 1) => (⟨0, 2, 0, 1, 1, 1, 1, 2, 2⟩, (1, 2, 2))
  | (2, 0, 2) => (⟨0, 2, 0, 1, 1, 2, 1, 2, 1⟩, (1, 0, 1))
  | (2, 1, 0) => (⟨2, 2, 0, 2, 2, 1, 1, 2, 0⟩, (1, 1, 2))
  | (2, 1, 1) => (⟨0, 2, 1, 1, 1, 0, 2, 1, 2⟩, (0, 0, 1))
  | (2, 1, 2) => (⟨0, 2, 2, 1, 1, 0, 2, 1, 1⟩, (1, 0, 0))
  | (2, 2, 0) => (⟨0, 2, 0, 1, 1, 1, 1, 2, 2⟩, (1, 2, 2))
  | (2, 2, 1) => (⟨0, 1, 1, 1, 0, 1, 0, 0, 1⟩, (0, 0, 1))
  | _         => (⟨0, 1, 2, 1, 0, 2, 0, 0, 2⟩, (1, 1, 2))

private theorem stabWTable_valid :
    ptsF3.all (fun w =>
      if w == (0, 0, 0) then true
      else
        let Mb := stabWTable w; let M := Mb.1; let b := Mb.2; let Mi := matInvRaw M
        let mw := matMulPt M w
        (decide (mw = (0, 0, 1)) || decide (mw = (1, 1, 0))) &&
        ptsF3.all (fun p =>
          decide (matMulPt Mi (matMulPt M p) = p) &&
          decide (matMulPt M (matMulPt Mi p) = p) &&
          decide (cap9Witness (matMulPt Mi (sub3 p b)) = cap9Witness p) &&
          decide (negCap9Witness (matMulPt Mi (sub3 p (neg3 b))) = negCap9Witness p))) = true := by
  decide

/-! ### Zero-Division `Pt3` Core Checker & Complete Certificates (`702 + 54` Cases) -/

def inCap9Fast : Pt3 → Bool
  | (0,0,0)|(0,0,1)|(0,1,0)|(0,1,1)|(1,0,0)|(1,0,1)|(1,1,2)|(1,2,2)|(2,1,2) => true
  | _ => false

def inNegCap9Fast : Pt3 → Bool
  | (0,0,0)|(0,0,2)|(0,2,0)|(0,2,2)|(2,0,0)|(2,0,2)|(2,2,1)|(2,1,1)|(1,2,1) => true
  | _ => false

def cap9List : List Pt3 := [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(1,0,0),(1,0,1),(1,1,2),(1,2,2),(2,1,2)]
def negCap9List : List Pt3 := [(0,0,0),(0,0,2),(0,2,0),(0,2,2),(2,0,0),(2,0,2),(2,2,1),(2,1,1),(1,2,1)]

def isCoreFastP3 (f1 : List Pt3) (w nw : Pt3) : Bool :=
  let k1 := f1.filter (fun p => !(p == (1,1,0) || p == (2,2,0)))
  cap9List.all (fun u => k1.any (fun y => inNegCap9Fast (negP3 (addP3 (addP3 u y) w)))) &&
  k1.all (fun y => cap9List.any (fun u => inNegCap9Fast (negP3 (addP3 u y)))) &&
  negCap9List.all (fun z => cap9List.any (fun u => k1.contains (negP3 (addP3 (addP3 u z) nw))))

def isCoreGenP3 (k0 k1 k2 : List Pt3) (w nw : Pt3) : Bool :=
  (!k0.isEmpty || !k1.isEmpty || !k2.isEmpty) &&
  k0.all (fun u => k1.any (fun y => k2.contains (negP3 (addP3 (addP3 u y) w)))) &&
  k1.all (fun y => k0.any (fun u => k2.contains (negP3 (addP3 u y)))) &&
  k2.all (fun z => k0.any (fun u => k1.contains (negP3 (addP3 (addP3 u z) nw))))

def peelGenP3 (k0 k1 k2 : List Pt3) (w nw : Pt3) : List Pt3 × List Pt3 × List Pt3 :=
  (k0.filter (fun u => k1.any (fun y => k2.contains (negP3 (addP3 (addP3 u y) w)))),
   k1.filter (fun y => k0.any (fun u => k2.contains (negP3 (addP3 u y)))),
   k2.filter (fun z => k0.any (fun u => k1.contains (negP3 (addP3 (addP3 u z) nw)))))

def checkCoreP3 (f1 : List Pt3) (w nw : Pt3) : Bool :=
  if isCoreFastP3 f1 w nw then true
  else
    let s1 := peelGenP3 cap9List f1 negCap9List w nw
    if isCoreGenP3 s1.1 s1.2.1 s1.2.2 w nw then true
    else
      let s2 := peelGenP3 s1.1 s1.2.1 s1.2.2 w nw
      if isCoreGenP3 s2.1 s2.2.1 s2.2.2 w nw then true
      else
        let s3 := peelGenP3 s2.1 s2.2.1 s2.2.2 w nw
        if isCoreGenP3 s3.1 s3.2.1 s3.2.2 w nw then true
        else
          let s4 := peelGenP3 s3.1 s3.2.1 s3.2.2 w nw
          isCoreGenP3 s4.1 s4.2.1 s4.2.2 w nw

private theorem addP3_eq_add3 :
    ptsF3.all (fun a => ptsF3.all (fun b => decide (addP3 a b = add3 a b))) = true := by decide

private theorem negP3_eq_neg3 :
    ptsF3.all (fun a => decide (negP3 a = neg3 a)) = true := by decide

private theorem cap9List_sound :
    ptsF3.all (fun p =>
      decide (cap9List.contains p = cap9Witness p) &&
      decide (inCap9Fast p = cap9Witness p) &&
      decide (negCap9List.contains p = negCap9Witness p) &&
      decide (inNegCap9Fast p = negCap9Witness p)) = true := by decide

private theorem isCoreGenP3_sound {f1 k0 k1 k2 : List Pt3} {w : Pt3}
    (hw : w ∈ ptsF3) (hf1_mem : ∀ p ∈ f1, p ∈ ptsF3)
    (hk0_sub : ∀ p ∈ k0, p ∈ cap9List)
    (hk1_sub : ∀ p ∈ k1, p ∈ f1)
    (hk2_sub : ∀ p ∈ k2, p ∈ negCap9List)
    (hcore : isCoreGenP3 k0 k1 k2 w (neg3 w) = true) :
    CrossCore cap9Witness (fun p => f1.contains p) negCap9Witness w := by
  unfold isCoreGenP3 at hcore; simp only [Bool.and_eq_true] at hcore
  rcases hcore with ⟨⟨⟨hne, hc0⟩, hc1⟩, hc2⟩
  have hcap9_m : ∀ p ∈ cap9List, p ∈ ptsF3 := by decide
  have hncap9_m : ∀ p ∈ negCap9List, p ∈ ptsF3 := by decide
  have hk0_m : ∀ p ∈ k0, p ∈ ptsF3 := fun p hp => hcap9_m p (hk0_sub p hp)
  have hk1_m : ∀ p ∈ k1, p ∈ ptsF3 := fun p hp => hf1_mem p (hk1_sub p hp)
  have hk2_m : ∀ p ∈ k2, p ∈ ptsF3 := fun p hp => hncap9_m p (hk2_sub p hp)
  have hadd : ∀ a ∈ ptsF3, ∀ b ∈ ptsF3, addP3 a b = add3 a b := fun a ha b hb =>
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp addP3_eq_add3 a ha) b hb)
  have hneg : ∀ a ∈ ptsF3, negP3 a = neg3 a := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp negP3_eq_neg3 a ha)
  refine ⟨fun p => k0.contains p, fun p => k1.contains p, fun p => k2.contains p,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu hku
    have hs := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp cap9List_sound u hu)).1).1).1
    rw [← hs]; exact List.contains_iff_mem.mpr (hk0_sub u (List.contains_iff_mem.mp hku))
  · intro u _ hku; exact List.contains_iff_mem.mpr (hk1_sub u (List.contains_iff_mem.mp hku))
  · intro u hu hku
    have hs := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp cap9List_sound u hu)).1).2
    rw [← hs]; exact List.contains_iff_mem.mpr (hk2_sub u (List.contains_iff_mem.mp hku))
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hne
    rcases hne with (h0 | h1) | h2
    · cases hk0 : k0 with
      | nil => simp [hk0] at h0
      | cons a as => exact ⟨a, hk0_m a (by rw [hk0]; exact List.mem_cons_self ..), Or.inl (List.contains_iff_mem.mpr (List.mem_cons_self ..))⟩
    · cases hk1 : k1 with
      | nil => simp [hk1] at h1
      | cons a as => exact ⟨a, hk1_m a (by rw [hk1]; exact List.mem_cons_self ..), Or.inr (Or.inl (List.contains_iff_mem.mpr (List.mem_cons_self ..)))⟩
    · cases hk2 : k2 with
      | nil => simp [hk2] at h2
      | cons a as => exact ⟨a, hk2_m a (by rw [hk2]; exact List.mem_cons_self ..), Or.inr (Or.inr (List.contains_iff_mem.mpr (List.mem_cons_self ..)))⟩
  · intro u hu hku
    obtain ⟨y, hy, hkz⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc0 u (List.contains_iff_mem.mp hku))
    have hym := hk1_m y hy
    rw [hadd u hu y hym, hadd _ (add3_mem _ _) w hw, hneg _ (add3_mem _ _)] at hkz
    refine ⟨y, hym, neg3 (add3 (add3 u y) w), neg3_mem _, List.contains_iff_mem.mpr hy, hkz, ?_⟩
    obtain ⟨_,_,_⟩ := mem_ptsF3.mp hu; obtain ⟨_,_,_⟩ := mem_ptsF3.mp hym; obtain ⟨_,_,_⟩ := mem_ptsF3.mp hw
    unfold add3 neg3; simp only [Prod.mk.injEq]; omega
  · intro y hy hky
    obtain ⟨u, hu, hkz⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc1 y (List.contains_iff_mem.mp hky))
    have hum := hk0_m u hu
    rw [hadd u hum y hy, hneg _ (add3_mem _ _)] at hkz
    refine ⟨u, hum, neg3 (add3 u y), neg3_mem _, List.contains_iff_mem.mpr hu, hkz, ?_⟩
    rw [add3_neg3_self]
  · intro z hz hkz
    obtain ⟨u, hu, hky⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc2 z (List.contains_iff_mem.mp hkz))
    have hum := hk0_m u hu
    rw [hadd u hum z hz, hadd _ (add3_mem _ _) (neg3 w) (neg3_mem w), hneg _ (add3_mem _ _)] at hky
    refine ⟨u, hum, neg3 (add3 (add3 u z) (neg3 w)), neg3_mem _, List.contains_iff_mem.mpr hu, hky, ?_⟩
    obtain ⟨_,_,_⟩ := mem_ptsF3.mp hum; obtain ⟨_,_,_⟩ := mem_ptsF3.mp hz; obtain ⟨_,_,_⟩ := mem_ptsF3.mp hw
    have hn : ∀ k, (3 - k % 3) % 3 = (2 * k) % 3 := fun k => by omega
    apply Prod.ext
    · unfold add3 neg3; simp only [hn, Nat.add_mod_mod, Nat.mod_add_mod]; omega
    · apply Prod.ext
      · unfold add3 neg3; simp only [hn, Nat.add_mod_mod, Nat.mod_add_mod]; omega
      · unfold add3 neg3; simp only [hn, Nat.add_mod_mod, Nat.mod_add_mod]; omega

theorem checkCoreP3_sound {f1 : List Pt3} {w : Pt3}
    (hw : w ∈ ptsF3) (hf1_mem : ∀ p ∈ f1, p ∈ ptsF3)
    (hok : checkCoreP3 f1 w (neg3 w) = true) :
    CrossCore cap9Witness (fun p => f1.contains p) negCap9Witness w := by
  have hpeel_sub : ∀ {a b c a0 b0 c0 : List Pt3},
      (∀ p ∈ a, p ∈ a0) → (∀ p ∈ b, p ∈ b0) → (∀ p ∈ c, p ∈ c0) →
      let r := peelGenP3 a b c w (neg3 w)
      (∀ p ∈ r.1, p ∈ a0) ∧ (∀ p ∈ r.2.1, p ∈ b0) ∧ (∀ p ∈ r.2.2, p ∈ c0) := by
    intro a b c a0 b0 c0 ha hb hc
    exact ⟨fun p hp => ha p (List.mem_filter.mp hp).1,
           fun p hp => hb p (List.mem_filter.mp hp).1,
           fun p hp => hc p (List.mem_filter.mp hp).1⟩
  unfold checkCoreP3 at hok
  split at hok
  · rename_i hfast
    have hgen : isCoreGenP3 cap9List (f1.filter (fun p => !(p == (1,1,0) || p == (2,2,0)))) negCap9List w (neg3 w) = true := by
      unfold isCoreFastP3 at hfast; unfold isCoreGenP3
      simp only [Bool.and_eq_true] at hfast ⊢
      have hne : (!cap9List.isEmpty || !(f1.filter (fun p => !(p == (1,1,0) || p == (2,2,0)))).isEmpty || !negCap9List.isEmpty) = true := by simp [cap9List]
      have hin2 : ∀ p ∈ ptsF3, inNegCap9Fast p = negCap9List.contains p := fun p hp => by
        have h := List.all_eq_true.mp cap9List_sound p hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [h.2, ← h.1.2]
      have hadd : ∀ a ∈ ptsF3, ∀ b ∈ ptsF3, addP3 a b = add3 a b := fun a ha b hb =>
        of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp addP3_eq_add3 a ha) b hb)
      have hneg : ∀ a ∈ ptsF3, negP3 a = neg3 a := fun a ha =>
        of_decide_eq_true (List.all_eq_true.mp negP3_eq_neg3 a ha)
      have hcap9_m : ∀ p ∈ cap9List, p ∈ ptsF3 := by decide
      refine ⟨⟨⟨hne, ?_⟩, ?_⟩, hfast.2⟩
      · rw [List.all_eq_true]; intro u hu
        obtain ⟨y, hy, hok0⟩ := List.any_eq_true.mp (List.all_eq_true.mp hfast.1.1 u hu)
        apply List.any_eq_true.mpr; refine ⟨y, hy, ?_⟩
        have hym := hf1_mem y (List.mem_filter.mp hy).1
        rw [hadd u (hcap9_m u hu) y hym, hadd _ (add3_mem _ _) w hw, hneg _ (add3_mem _ _)] at hok0 ⊢
        rwa [← hin2 _ (neg3_mem _)]
      · rw [List.all_eq_true]; intro y hy
        obtain ⟨u, hu, hok1⟩ := List.any_eq_true.mp (List.all_eq_true.mp hfast.1.2 y hy)
        apply List.any_eq_true.mpr; refine ⟨u, hu, ?_⟩
        have hym := hf1_mem y (List.mem_filter.mp hy).1
        rw [hadd u (hcap9_m u hu) y hym, hneg _ (add3_mem _ _)] at hok1 ⊢
        rwa [← hin2 _ (neg3_mem _)]
    exact isCoreGenP3_sound hw hf1_mem (fun _ h => h) (fun p hp => (List.mem_filter.mp hp).1) (fun _ h => h) hgen
  · let s1 := peelGenP3 cap9List f1 negCap9List w (neg3 w)
    have sub1 := hpeel_sub (a0 := cap9List) (b0 := f1) (c0 := negCap9List) (fun _ h => h) (fun _ h => h) (fun _ h => h)
    cases h1 : isCoreGenP3 s1.1 s1.2.1 s1.2.2 w (neg3 w) with
    | true => exact isCoreGenP3_sound hw hf1_mem sub1.1 sub1.2.1 sub1.2.2 h1
    | false =>
      change (if isCoreGenP3 s1.1 s1.2.1 s1.2.2 w (neg3 w) = true then true else _) = true at hok
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
      let s2 := peelGenP3 s1.1 s1.2.1 s1.2.2 w (neg3 w)
      have sub2 := hpeel_sub sub1.1 sub1.2.1 sub1.2.2
      cases h2 : isCoreGenP3 s2.1 s2.2.1 s2.2.2 w (neg3 w) with
      | true => exact isCoreGenP3_sound hw hf1_mem sub2.1 sub2.2.1 sub2.2.2 h2
      | false =>
        change (if isCoreGenP3 s2.1 s2.2.1 s2.2.2 w (neg3 w) = true then true else _) = true at hok
        simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
        let s3 := peelGenP3 s2.1 s2.2.1 s2.2.2 w (neg3 w)
        have sub3 := hpeel_sub sub2.1 sub2.2.1 sub2.2.2
        cases h3 : isCoreGenP3 s3.1 s3.2.1 s3.2.2 w (neg3 w) with
        | true => exact isCoreGenP3_sound hw hf1_mem sub3.1 sub3.2.1 sub3.2.2 h3
        | false =>
          change (if isCoreGenP3 s3.1 s3.2.1 s3.2.2 w (neg3 w) = true then true else _) = true at hok
          simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
          have sub4 := hpeel_sub sub3.1 sub3.2.1 sub3.2.2
          exact isCoreGenP3_sound hw hf1_mem sub4.1 sub4.2.1 sub4.2.2 hok

def lift3 (l0 l1 l2 : List (Nat × Nat)) : List Pt3 :=
  l0.map (fun p => (p.1, p.2, 0)) ++ l1.map (fun p => (p.1, p.2, 1)) ++ l2.map (fun p => (p.1, p.2, 2))

def dropAt (l : List (Nat × Nat)) (p : Nat × Nat) : List (Nat × Nat) :=
  l.filter (fun q => q != p)

def isCap2Pts (l : List (Nat × Nat)) : Bool :=
  l.all (fun a => l.all (fun b => if a == b then true else !l.contains (third3M a.1 b.1, third3M a.2 b.2)))

/-- Certificate 1a–1d: ALL `54` translates `±cap9Witness + s` have a verified cross-fibre core for both `w ∈ {(0,0,1), (1,1,0)}`! -/
private theorem cert_trans54_pos_w0 :
    allTree ptsF3 (fun s => checkCoreP3 (cap9List.map (fun p => addP3 p s)) (0,0,1) (0,0,2)) = true := by decide
private theorem cert_trans54_pos_w1 :
    allTree ptsF3 (fun s => checkCoreP3 (cap9List.map (fun p => addP3 p s)) (1,1,0) (2,2,0)) = true := by decide
private theorem cert_trans54_neg_w0 :
    allTree ptsF3 (fun s => checkCoreP3 (negCap9List.map (fun p => addP3 p s)) (0,0,1) (0,0,2)) = true := by decide
private theorem cert_trans54_neg_w1 :
    allTree ptsF3 (fun s => checkCoreP3 (negCap9List.map (fun p => addP3 p s)) (1,1,0) (2,2,0)) = true := by decide

/-- Certificate 2: ALL `54` caps of slice profile `(1, 4, 4)` with `v0 ∈ F1`! -/
private theorem cert_slice144 :
    allTree caps2_4_lit (fun e1 =>
      let al := allowedPts [(1, 1)] e1.2
      decide (al.length = 5) &&
      al.all (fun d =>
        let l2 := dropAt al d
        if !isCap2Pts l2 then true
        else
          let f1 := lift3 [(1, 1)] e1.2 l2
          checkCoreP3 f1 (0,0,1) (0,0,2) && checkCoreP3 f1 (1,1,0) (2,2,0))) = true := by
  decide

/-- Certificate 3: ALL `216` caps of slice profile `(4, 1, 4)` with `v0 ∈ F1`! -/
private theorem cert_slice414 :
    allTree caps2_v0_4_lit (fun e0 =>
      allTree caps2_1_lit (fun e1 =>
        let al := allowedPts e0.2 e1.2
        decide (al.length = 5) &&
        al.all (fun d =>
          let l2 := dropAt al d
          if !isCap2Pts l2 then true
          else
            let f1 := lift3 e0.2 e1.2 l2
            checkCoreP3 f1 (0,0,1) (0,0,2) && checkCoreP3 f1 (1,1,0) (2,2,0)))) = true := by
  decide

/-- Certificate 4: ALL `216` caps of slice profile `(4, 4, 1)` with `v0 ∈ F1`! -/
private theorem cert_slice441 :
    allTree caps2_v0_4_lit (fun e0 =>
      allTree caps2_1_lit (fun e2 =>
        let al := allowedPts e0.2 e2.2
        decide (al.length = 5) &&
        al.all (fun d =>
          let l1 := dropAt al d
          if !isCap2Pts l1 then true
          else
            let f1 := lift3 e0.2 l1 e2.2
            checkCoreP3 f1 (0,0,1) (0,0,2) && checkCoreP3 f1 (1,1,0) (2,2,0)))) = true := by
  decide

/-- Certificate 5: ALL `216` caps of slice profile `(3, 3, 3)` with `v0 ∈ F1`, BOTH `w` values in one pass! -/
private theorem cert_slice333 :
    allTree caps2_v0_3_lit (fun e0 =>
      allTree caps2_3_lit (fun e1 =>
        let al := allowedPts e0.2 e1.2
        if al.length < 3 then true
        else
          let f1 := lift3 e0.2 e1.2 al
          decide (al.length = 3) &&
          checkCoreP3 f1 (0,0,1) (0,0,2) && checkCoreP3 f1 (1,1,0) (2,2,0))) = true := by
  decide

/-- Combining Certificates 1–5: EVERY 9-cap `F1` has a cross-fibre core with `(cap9Witness, F1, negCap9Witness)` at `w ∈ {(0,0,1), (1,1,0)}`! -/
theorem canonical_pair_has_crossCore (F1 : Pt3 → Bool) (hF1 : IsCapF3 F1) (hF1_9 : count3 3 F1 = 9)
    (w : Pt3) (hw : w = (0, 0, 1) ∨ w = (1, 1, 0)) :
    CrossCore cap9Witness F1 negCap9Witness w := by
  have hwm : w ∈ ptsF3 := by rcases hw with rfl | rfl <;> decide
  have hallP2_3 : ∀ a ∈ allP2, ∀ b ∈ allP2,
      (third3M a.1 b.1, third3M a.2 b.2) = ((6 - a.1 - b.1) % 3, (6 - a.2 - b.2) % 3) := by decide
  have hallP2_lt : ∀ p ∈ allP2, p.1 < 3 ∧ p.2 < 3 := by decide
  have hallP2_nd : allP2.Nodup := by decide
  have hlit_valid : ∀ e ∈ caps2_1_lit ++ caps2_3_lit ++ caps2_4_lit ++ caps2_v0_3_lit ++ caps2_v0_4_lit,
      ∀ p ∈ allP2, e.2.contains p = bit9 e.1 (3 * p.1 + p.2) := by
    have hv := caps2_lit_pts_valid
    simp only [Bool.and_eq_true] at hv
    intro e he p hp
    simp only [List.mem_append] at he
    rcases he with (((h | h) | h) | h) | h
    · exact of_decide_eq_true (List.all_eq_true.mp (allTree_eq_true hv.1.1.1.1 e h) p hp)
    · exact of_decide_eq_true (List.all_eq_true.mp (allTree_eq_true hv.1.1.1.2 e h) p hp)
    · exact of_decide_eq_true (List.all_eq_true.mp (allTree_eq_true hv.1.1.2 e h) p hp)
    · exact of_decide_eq_true (List.all_eq_true.mp (allTree_eq_true hv.1.2 e h) p hp)
    · exact of_decide_eq_true (List.all_eq_true.mp (allTree_eq_true hv.2 e h) p hp)
  have hlit_sub : ∀ e ∈ caps2_1_lit ++ caps2_3_lit ++ caps2_4_lit ++ caps2_v0_3_lit ++ caps2_v0_4_lit,
      (∀ p ∈ e.2, p ∈ allP2) ∧ e.2.Nodup := by
    have hall :
        allTree caps2_1_lit (fun e => e.2.all (fun p => allP2.contains p) && decide e.2.Nodup) &&
        allTree caps2_3_lit (fun e => e.2.all (fun p => allP2.contains p) && decide e.2.Nodup) &&
        allTree caps2_4_lit (fun e => e.2.all (fun p => allP2.contains p) && decide e.2.Nodup) &&
        allTree caps2_v0_3_lit (fun e => e.2.all (fun p => allP2.contains p) && decide e.2.Nodup) &&
        allTree caps2_v0_4_lit (fun e => e.2.all (fun p => allP2.contains p) && decide e.2.Nodup) = true := by decide
    simp only [Bool.and_eq_true] at hall
    intro e he
    have h : (e.2.all (fun p => allP2.contains p) && decide e.2.Nodup) = true := by
      simp only [List.mem_append] at he
      rcases he with (((h | h) | h) | h) | h
      · exact allTree_eq_true hall.1.1.1.1 e h
      · exact allTree_eq_true hall.1.1.1.2 e h
      · exact allTree_eq_true hall.1.1.2 e h
      · exact allTree_eq_true hall.1.2 e h
      · exact allTree_eq_true hall.2 e h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨fun p hp => List.contains_iff_mem.mp (List.all_eq_true.mp h.1 p hp), h.2⟩
  have hsub_len : ∀ (l1 l2 : List (Nat × Nat)), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
    intro l1; induction l1 with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a as ih =>
      intro l2 hnd hsub
      have ha2 : a ∈ l2 := hsub a (List.mem_cons_self ..)
      obtain ⟨u, v, rfl⟩ := List.append_of_mem ha2
      have hrec := ih (u ++ v) (List.nodup_cons.mp hnd).2 (fun x hx => by
        have := hsub x (List.mem_cons_of_mem a hx)
        rcases List.mem_append.mp this with hu | hav
        · exact List.mem_append.mpr (Or.inl hu)
        · rcases List.mem_cons.mp hav with rfl | hv
          · exact absurd hx (List.nodup_cons.mp hnd).1
          · exact List.mem_append.mpr (Or.inr hv))
      simp only [List.length_cons, List.length_append] at hrec ⊢; omega
  have hnodup_filter : ∀ (l : List (Nat × Nat)) (P : Nat × Nat → Bool), l.Nodup → (l.filter P).Nodup := by
    intro l P; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons x xs ih =>
      intro h; simp only [List.filter_cons]; cases P x
      · exact ih (List.nodup_cons.mp h).2
      · exact List.nodup_cons.mpr ⟨fun hm => (List.nodup_cons.mp h).1 (List.mem_filter.mp hm).1, ih (List.nodup_cons.mp h).2⟩
  have hset_eq_of_sub_len : ∀ (l1 l2 : List (Nat × Nat)), l1.Nodup → l2.Nodup →
      (∀ x ∈ l1, x ∈ l2) → l1.length = l2.length → ∀ x, l1.contains x = l2.contains x := by
    intro l1 l2 hnd1 hnd2 hsub hlen x
    by_cases hx1 : x ∈ l1
    · rw [List.contains_iff_mem.mpr hx1, List.contains_iff_mem.mpr (hsub x hx1)]
    · have hx2 : x ∉ l2 := by
        intro hx2
        obtain ⟨u, v, rfl⟩ := List.append_of_mem hx2
        have hsub' : ∀ y ∈ l1, y ∈ u ++ v := fun y hy => by
          rcases List.mem_append.mp (hsub y hy) with hu | hxv
          · exact List.mem_append.mpr (Or.inl hu)
          · rcases List.mem_cons.mp hxv with rfl | hv
            · exact absurd hy hx1
            · exact List.mem_append.mpr (Or.inr hv)
        have hle := hsub_len l1 (u ++ v) hnd1 hsub'
        simp only [List.length_append, List.length_cons] at hlen hle; omega
      cases hc1 : l1.contains x with
      | true => exact absurd (List.contains_iff_mem.mp hc1) hx1
      | false =>
        cases hc2 : l2.contains x with
        | true => exact absurd (List.contains_iff_mem.mp hc2) hx2
        | false => rfl
  have hv0_case : ∀ G : Pt3 → Bool, IsCapF3 G → count3 3 G = 9 → G (1, 1, 0) = true →
      CrossCore cap9Witness G negCap9Witness w := by
    intro G hG hG9 hGv0
    let c0 := sliceCode G 0; let c1 := sliceCode G 1; let c2 := sliceCode G 2
    have hc0_lt := (bit9_sliceCode G 0).1
    have hc1_lt := (bit9_sliceCode G 1).1
    have hc2_lt := (bit9_sliceCode G 2).1
    have hb4 : bit9 c0 4 = true := by rw [(bit9_sliceCode G 0).2.1 4 (by decide)]; exact hGv0
    have hslice_pt : ∀ z < 3, ∀ p ∈ allP2, bit9 (sliceCode G z) (3 * p.1 + p.2) = G (p.1, p.2, z) := by
      intro z _ p hp
      obtain ⟨hx, hy⟩ := hallP2_lt p hp
      have hi9 : 3 * p.1 + p.2 < 9 := by omega
      have h := (bit9_sliceCode G z).2.1 (3 * p.1 + p.2) hi9
      have hdiv : (3 * p.1 + p.2) / 3 = p.1 := by omega
      have hmod : (3 * p.1 + p.2) % 3 = p.2 := by omega
      rw [hdiv, hmod] at h; exact h
    have hcongr_lift : ∀ (l0 l1 l2 : List (Nat × Nat)),
        (∀ p ∈ l0, p ∈ allP2) → (∀ p ∈ l1, p ∈ allP2) → (∀ p ∈ l2, p ∈ allP2) →
        (∀ p ∈ allP2, l0.contains p = G (p.1, p.2, 0)) →
        (∀ p ∈ allP2, l1.contains p = G (p.1, p.2, 1)) →
        (∀ p ∈ allP2, l2.contains p = G (p.1, p.2, 2)) →
        (checkCoreP3 (lift3 l0 l1 l2) (0,0,1) (0,0,2) && checkCoreP3 (lift3 l0 l1 l2) (1,1,0) (2,2,0)) = true →
        CrossCore cap9Witness G negCap9Witness w := by
      intro l0 l1 l2 hs0 hs1 hs2 he0 he1 he2 hboth
      simp only [Bool.and_eq_true] at hboth
      have hmem_lift : ∀ p ∈ lift3 l0 l1 l2, p ∈ ptsF3 := by
        intro p hp; unfold lift3 at hp
        rcases List.mem_append.mp hp with h01 | h2
        · rcases List.mem_append.mp h01 with h0 | h1
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h0; obtain ⟨a, b⟩ := hallP2_lt q (hs0 q hq); exact mem_ptsF3_mk a b (by decide)
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1; obtain ⟨a, b⟩ := hallP2_lt q (hs1 q hq); exact mem_ptsF3_mk a b (by decide)
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2; obtain ⟨a, b⟩ := hallP2_lt q (hs2 q hq); exact mem_ptsF3_mk a b (by decide)
      have hok : checkCoreP3 (lift3 l0 l1 l2) w (neg3 w) = true := by
        rcases hw with rfl | rfl
        · exact hboth.1
        · exact hboth.2
      have hcc := checkCoreP3_sound hwm hmem_lift hok
      apply crossCore_congr (fun _ _ => rfl) _ (fun _ _ => rfl) hcc
      intro p hp
      rcases p with ⟨x, y, z⟩; obtain ⟨hx, hy, hz⟩ := mem_ptsF3.mp hp; dsimp only at hx hy hz
      have hxy : (x, y) ∈ allP2 := by
        have hx3 : x = 0 ∨ x = 1 ∨ x = 2 := by omega
        have hy3 : y = 0 ∨ y = 1 ∨ y = 2 := by omega
        rcases hx3 with rfl | rfl | rfl <;> rcases hy3 with rfl | rfl | rfl <;> decide
      have hiff : (x, y, z) ∈ lift3 l0 l1 l2 ↔ G (x, y, z) = true := by
        unfold lift3; simp only [List.mem_append, List.mem_map]
        have hz3 : z = 0 ∨ z = 1 ∨ z = 2 := by omega
        rcases hz3 with rfl | rfl | rfl
        · constructor
          · rintro ((⟨q, hq, hqeq⟩ | ⟨q, _, hqeq⟩) | ⟨q, _, hqeq⟩)
            · rcases q with ⟨qx, qy⟩; cases hqeq; rw [← he0 (qx, qy) hxy]; exact List.contains_iff_mem.mpr hq
            · cases hqeq
            · cases hqeq
          · intro hGxy; left; left; exact ⟨(x, y), List.contains_iff_mem.mp (by rw [he0 (x, y) hxy]; exact hGxy), rfl⟩
        · constructor
          · rintro ((⟨q, _, hqeq⟩ | ⟨q, hq, hqeq⟩) | ⟨q, _, hqeq⟩)
            · cases hqeq
            · rcases q with ⟨qx, qy⟩; cases hqeq; rw [← he1 (qx, qy) hxy]; exact List.contains_iff_mem.mpr hq
            · cases hqeq
          · intro hGxy; left; right; exact ⟨(x, y), List.contains_iff_mem.mp (by rw [he1 (x, y) hxy]; exact hGxy), rfl⟩
        · constructor
          · rintro ((⟨q, _, hqeq⟩ | ⟨q, _, hqeq⟩) | ⟨q, hq, hqeq⟩)
            · cases hqeq
            · cases hqeq
            · rcases q with ⟨qx, qy⟩; cases hqeq; rw [← he2 (qx, qy) hxy]; exact List.contains_iff_mem.mpr hq
          · intro hGxy; right; exact ⟨(x, y), List.contains_iff_mem.mp (by rw [he2 (x, y) hxy]; exact hGxy), rfl⟩
      cases hGt : G (x, y, z) with
      | true => exact (List.contains_iff_mem.mpr (hiff.mpr hGt)).symm
      | false =>
        cases hc : (lift3 l0 l1 l2).contains (x, y, z) with
        | false => rfl
        | true => have := hiff.mp (List.contains_iff_mem.mp hc); rw [hGt] at this; cases this
    have hG_in_allowed : ∀ (za zb zc : Nat) (la lb : List (Nat × Nat)),
        za < 3 → zb < 3 → zc < 3 → za ≠ zb → za ≠ zc → zb ≠ zc →
        (∀ p ∈ la, p ∈ allP2) → (∀ p ∈ lb, p ∈ allP2) →
        (∀ p ∈ allP2, la.contains p = G (p.1, p.2, za)) →
        (∀ p ∈ allP2, lb.contains p = G (p.1, p.2, zb)) →
        ∀ p ∈ allP2, G (p.1, p.2, zc) = true → p ∈ allowedPts la lb := by
      intro za zb zc la lb hza hzb hzc hne1 hne2 hne3 hsa hsb hea heb p hp hGp
      apply List.mem_filter.mpr; refine ⟨hp, ?_⟩
      rw [List.all_eq_true]; intro a ha; rw [List.all_eq_true]; intro b hb
      have ha2 := hsa a ha; have hb2 := hsb b hb
      cases hm : (third3M a.1 b.1 == p.1 && third3M a.2 b.2 == p.2) with
      | false => rfl
      | true =>
        exfalso
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        have h3 := hallP2_3 a ha2 b hb2
        have e1 := congrArg Prod.fst h3; have e2 := congrArg Prod.snd h3
        dsimp only at e1 e2; rw [hm.1] at e1; rw [hm.2] at e2
        obtain ⟨ax, ay⟩ := hallP2_lt a ha2; obtain ⟨bx, by_⟩ := hallP2_lt b hb2
        obtain ⟨px, py⟩ := hallP2_lt p hp
        have hGa : G (a.1, a.2, za) = true := by rw [← hea a ha2]; exact List.contains_iff_mem.mpr ha
        have hGb : G (b.1, b.2, zb) = true := by rw [← heb b hb2]; exact List.contains_iff_mem.mpr hb
        exact hG _ (mem_ptsF3_mk ax ay hza) _ (mem_ptsF3_mk bx by_ hzb) _ (mem_ptsF3_mk px py hzc)
          hGa hGb hGp (fun h => hne2 (congrArg (fun t => t.2.2) h))
          (by simp only [isMid3, Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨⟨by omega, by omega⟩, ?_⟩
              have hz1 : za = 0 ∨ za = 1 ∨ za = 2 := by omega
              have hz2 : zb = 0 ∨ zb = 1 ∨ zb = 2 := by omega
              have hz3 : zc = 0 ∨ zc = 1 ∨ zc = 2 := by omega
              rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with rfl | rfl | rfl <;>
                rcases hz3 with rfl | rfl | rfl <;> omega)
    have hisCap_pts : ∀ (z : Nat) (lz : List (Nat × Nat)), z < 3 →
        (∀ p ∈ lz, p ∈ allP2) → (∀ p ∈ allP2, lz.contains p = G (p.1, p.2, z)) →
        isCap2Pts lz = true := by
      intro z lz hz hsz hez
      unfold isCap2Pts; rw [List.all_eq_true]; intro a ha; rw [List.all_eq_true]; intro b hb
      by_cases hab : a = b
      · simp [hab]
      · have hbf : (a == b) = false := beq_false_of_ne hab
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        let c := (third3M a.1 b.1, third3M a.2 b.2)
        cases hc : lz.contains c with
        | false => rfl
        | true =>
          exfalso
          have ha2 := hsz a ha; have hb2 := hsz b hb
          have hc2 : c ∈ allP2 := hsz c (List.contains_iff_mem.mp hc)
          have h3 := hallP2_3 a ha2 b hb2
          have e1 := congrArg Prod.fst h3; have e2 := congrArg Prod.snd h3; dsimp only at e1 e2
          obtain ⟨ax, ay⟩ := hallP2_lt a ha2; obtain ⟨bx, by_⟩ := hallP2_lt b hb2; obtain ⟨cx, cy⟩ := hallP2_lt c hc2
          have hGa : G (a.1, a.2, z) = true := by rw [← hez a ha2]; exact List.contains_iff_mem.mpr ha
          have hGb : G (b.1, b.2, z) = true := by rw [← hez b hb2]; exact List.contains_iff_mem.mpr hb
          have hGc : G (c.1, c.2, z) = true := by rw [← hez c hc2]; exact List.contains_iff_mem.mpr (List.contains_iff_mem.mp hc)
          have hne_ac : (a.1, a.2, z) ≠ (c.1, c.2, z) := by
            intro h; apply hab
            have h1 := congrArg Prod.fst h; have h2 := congrArg (fun t => t.2.1) h
            dsimp only [c] at h1 h2; rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
            dsimp only at ax ay bx by_ e1 e2 h1 h2; simp only [Prod.mk.injEq]; omega
          exact hG _ (mem_ptsF3_mk ax ay hz) _ (mem_ptsF3_mk bx by_ hz) _ (mem_ptsF3_mk cx cy hz)
            hGa hGb hGc hne_ac
            (by simp only [isMid3, Bool.and_eq_true, decide_eq_true_eq]; dsimp only [c] at e1 e2 ⊢; exact ⟨⟨by omega, by omega⟩, by omega⟩)
    have hdrop1_pts : ∀ (z : Nat) (al : List (Nat × Nat)), z < 3 → al.Nodup → al.length = 5 →
        (∀ p ∈ al, p ∈ allP2) →
        (∀ p ∈ allP2, G (p.1, p.2, z) = true → p ∈ al) →
        pop9 (sliceCode G z) = 4 →
        ∃ d ∈ al, ∀ p ∈ allP2, (dropAt al d).contains p = G (p.1, p.2, z) := by
      intro z al hz hal_nd hal_len hal_sub hG_sub hpop4
      have hal_cnt : countList al (fun p => G (p.1, p.2, z)) = 4 := by
        have hsum_all : countList allP2 (fun p => G (p.1, p.2, z)) = 4 := by
          have h9 : pop9 (sliceCode G z) = countList allP2 (fun p => G (p.1, p.2, z)) := by
            rw [(bit9_sliceCode G z).2.2]
            have hr9 : List.range 9 = [0,1,2,3,4,5,6,7,8] := by decide
            unfold countList allP2 listSum; rw [hr9]; rfl
          omega
        have heq : countList al (fun p => G (p.1, p.2, z)) = countList allP2 (fun p => G (p.1, p.2, z)) := by
          have hfilt : countList allP2 (fun p => G (p.1, p.2, z)) = countList (allP2.filter (fun p => al.contains p)) (fun p => G (p.1, p.2, z)) := by
            unfold countList; rw [listSum_filter_eq]
            apply listSum_congr; intro p hp
            cases hgp : G (p.1, p.2, z) with
            | false => simp [hgp]
            | true => rw [List.contains_iff_mem.mpr (hG_sub p hp hgp)]; simp
          rw [hfilt]
          exact countList_bijection al (allP2.filter (fun p => al.contains p)) hal_nd (hnodup_filter allP2 _ hallP2_nd)
            id id
            (fun p hp => List.mem_filter.mpr ⟨hal_sub p hp, List.contains_iff_mem.mpr hp⟩)
            (fun p hp => List.contains_iff_mem.mp (List.mem_filter.mp hp).2)
            (fun _ _ => rfl) (fun _ _ => rfl) _ _ (fun _ _ => rfl)
        omega
      have hfalse_cnt : countList al (fun p => !G (p.1, p.2, z)) = 1 := by
        have htot : countList al (fun p => G (p.1, p.2, z)) + countList al (fun p => !G (p.1, p.2, z)) = al.length := by
          unfold countList; rw [← listSum_add]
          have h1 : listSum al (fun p => (if G (p.1, p.2, z) = true then 1 else 0) + (if (!G (p.1, p.2, z)) = true then 1 else 0)) = listSum al (fun _ => 1) :=
            listSum_congr (fun p _ => by cases G (p.1, p.2, z) <;> rfl)
          rw [h1, listSum_const, Nat.mul_one]
        omega
      obtain ⟨d, hd, hd_f⟩ := (countList_pos_iff al _).mp (by omega : 0 < countList al (fun p => !G (p.1, p.2, z)))
      simp only [Bool.not_eq_true'] at hd_f
      refine ⟨d, hd, fun p hp => ?_⟩
      have hother : ∀ q ∈ al, q ≠ d → G (q.1, q.2, z) = true := by
        intro q hq hqd
        cases hgq : G (q.1, q.2, z) with
        | true => rfl
        | false =>
          exfalso
          have h2 : 2 ≤ countList al (fun x => !G (x.1, x.2, z)) := by
            obtain ⟨u, v, huv⟩ := List.append_of_mem hd
            rw [huv] at hq hal_nd ⊢
            have hcnt_app : countList (u ++ d :: v) (fun x => !G (x.1, x.2, z)) =
                countList (u ++ v) (fun x => !G (x.1, x.2, z)) + 1 := by
              unfold countList; rw [listSum_append, listSum_cons, listSum_append]; simp only [hd_f]; simp; omega
            have hq_uv : q ∈ u ++ v := by
              rcases List.mem_append.mp hq with hu | hdv
              · exact List.mem_append.mpr (Or.inl hu)
              · rcases List.mem_cons.mp hdv with rfl | hv
                · exact absurd rfl hqd
                · exact List.mem_append.mpr (Or.inr hv)
            have hpos_uv : 0 < countList (u ++ v) (fun x => !G (x.1, x.2, z)) :=
              (countList_pos_iff (u ++ v) _).mpr ⟨q, hq_uv, by simp [hgq]⟩
            omega
          omega
      have hiff : p ∈ dropAt al d ↔ G (p.1, p.2, z) = true := by
        unfold dropAt; rw [List.mem_filter]; simp only [bne_iff_ne]
        constructor
        · rintro ⟨hpa, hpd⟩; exact hother p hpa hpd
        · intro hgp
          refine ⟨hG_sub p hp hgp, ?_⟩
          intro hpd; subst hpd; rw [hd_f] at hgp; cases hgp
      cases hgp : G (p.1, p.2, z) with
      | true => exact List.contains_iff_mem.mpr (hiff.mpr hgp)
      | false =>
        cases hc : (dropAt al d).contains p with
        | false => rfl
        | true => have := hiff.mp (List.contains_iff_mem.mp hc); rw [hgp] at this; cases this
    have hprof := cap9_zslice_profile hG hG9
    dsimp only [c0, c1, c2] at *
    rcases hprof with ⟨s0, s1, s2⟩ | ⟨s0, s1, s2⟩ | ⟨s0, s1, s2⟩ | ⟨s0, s1, s2⟩
    · have hl0_eq : ∀ p ∈ allP2, ([(1, 1)] : List (Nat × Nat)).contains p = G (p.1, p.2, 0) := by
        have hc0_eq : sliceCode G 0 = 16 := by
          have h1 := all_512_check caps2_lit_complete hc0_lt
          have hk0 : decide (pop9 (sliceCode G 0) = 1) = true := by simp [s0]
          simp only [hk0, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
          obtain ⟨e0, he0, he0_eq⟩ := List.any_eq_true.mp h1.1.1.1.1
          have he0_eq' : e0.1 = sliceCode G 0 := beq_iff_eq.mp he0_eq
          have hbit16 : caps2_1_lit.all (fun e => !bit9 e.1 4 || decide (e.1 = 16)) = true := by decide
          have h2 := List.all_eq_true.mp hbit16 e0 he0
          rw [he0_eq'] at h2
          simp only [hb4, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h2
          exact h2
        intro p hp
        rw [← hslice_pt 0 (by decide) p hp, hc0_eq]
        have h : allP2.all (fun q => decide (([(1, 1)] : List (Nat × Nat)).contains q = bit9 16 (3 * q.1 + q.2))) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp h p hp)
      have h1 := all_512_check caps2_lit_complete hc1_lt
      have hk1 : (decide (pop9 (sliceCode G 1) = 4) && isCap2Code (sliceCode G 1)) = true := by
        simp [s1, isCap2Code_of_isCapF3 hG 1 (by decide)]
      simp only [hk1, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
      obtain ⟨e1, he1, he1_eq⟩ := List.any_eq_true.mp h1.1.1.2.2
      have he1_eq' : e1.1 = sliceCode G 1 := beq_iff_eq.mp he1_eq
      have he1_in : e1 ∈ caps2_1_lit ++ caps2_3_lit ++ caps2_4_lit ++ caps2_v0_3_lit ++ caps2_v0_4_lit := by simp [he1]
      have he1_pt : ∀ p ∈ allP2, e1.2.contains p = G (p.1, p.2, 1) := fun p hp => by
        rw [hlit_valid e1 he1_in p hp, he1_eq']; exact hslice_pt 1 (by decide) p hp
      have hcert := allTree_eq_true cert_slice144 e1 he1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
      let al := allowedPts [(1, 1)] e1.2
      have hal_nd : al.Nodup := hnodup_filter allP2 _ hallP2_nd
      have hal_sub : ∀ p ∈ al, p ∈ allP2 := fun p hp => (List.mem_filter.mp hp).1
      have hG2_sub : ∀ p ∈ allP2, G (p.1, p.2, 2) = true → p ∈ al :=
        hG_in_allowed 0 1 2 [(1, 1)] e1.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun p hp => by simp at hp; subst hp; decide) (hlit_sub e1 he1_in).1 hl0_eq he1_pt
      obtain ⟨d, hd, hd_eq⟩ := hdrop1_pts 2 al (by decide) hal_nd hcert.1 hal_sub hG2_sub s2
      have hcd := List.all_eq_true.mp hcert.2 d hd
      have hcap_d : isCap2Pts (dropAt al d) = true :=
        hisCap_pts 2 (dropAt al d) (by decide) (fun p hp => hal_sub p (List.mem_filter.mp hp).1) hd_eq
      dsimp only [al] at hcap_d hcd
      simp only [hcap_d, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcd
      exact hcongr_lift [(1, 1)] e1.2 (dropAt al d)
        (fun p hp => by simp at hp; subst hp; decide) (hlit_sub e1 he1_in).1
        (fun p hp => hal_sub p (List.mem_filter.mp hp).1) hl0_eq he1_pt hd_eq hcd
    · have h0 := all_512_check caps2_lit_complete hc0_lt
      have hk0 : (decide (pop9 (sliceCode G 0) = 4) && isCap2Code (sliceCode G 0) && bit9 (sliceCode G 0) 4) = true := by
        simp [s0, isCap2Code_of_isCapF3 hG 0 (by decide), hb4]
      simp only [hk0, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h0
      obtain ⟨e0, he0, he0_eq⟩ := List.any_eq_true.mp h0.2
      have he0_eq' : e0.1 = sliceCode G 0 := beq_iff_eq.mp he0_eq
      have h1 := all_512_check caps2_lit_complete hc1_lt
      have hk1 : decide (pop9 (sliceCode G 1) = 1) = true := by simp [s1]
      simp only [hk1, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
      obtain ⟨e1, he1, he1_eq⟩ := List.any_eq_true.mp h1.1.1.1.1
      have he1_eq' : e1.1 = sliceCode G 1 := beq_iff_eq.mp he1_eq
      have he0_in : e0 ∈ caps2_1_lit ++ caps2_3_lit ++ caps2_4_lit ++ caps2_v0_3_lit ++ caps2_v0_4_lit := by simp [he0]
      have he1_in : e1 ∈ caps2_1_lit ++ caps2_3_lit ++ caps2_4_lit ++ caps2_v0_3_lit ++ caps2_v0_4_lit := by simp [he1]
      have he0_pt : ∀ p ∈ allP2, e0.2.contains p = G (p.1, p.2, 0) := fun p hp => by
        rw [hlit_valid e0 he0_in p hp, he0_eq']; exact hslice_pt 0 (by decide) p hp
      have he1_pt : ∀ p ∈ allP2, e1.2.contains p = G (p.1, p.2, 1) := fun p hp => by
        rw [hlit_valid e1 he1_in p hp, he1_eq']; exact hslice_pt 1 (by decide) p hp
      have hcert := allTree_eq_true (allTree_eq_true cert_slice414 e0 he0) e1 he1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
      let al := allowedPts e0.2 e1.2
      have hal_nd : al.Nodup := hnodup_filter allP2 _ hallP2_nd
      have hal_sub : ∀ p ∈ al, p ∈ allP2 := fun p hp => (List.mem_filter.mp hp).1
      have hG2_sub : ∀ p ∈ allP2, G (p.1, p.2, 2) = true → p ∈ al :=
        hG_in_allowed 0 1 2 e0.2 e1.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (hlit_sub e0 he0_in).1 (hlit_sub e1 he1_in).1 he0_pt he1_pt
      obtain ⟨d, hd, hd_eq⟩ := hdrop1_pts 2 al (by decide) hal_nd hcert.1 hal_sub hG2_sub s2
      have hcd := List.all_eq_true.mp hcert.2 d hd
      have hcap_d : isCap2Pts (dropAt al d) = true :=
        hisCap_pts 2 (dropAt al d) (by decide) (fun p hp => hal_sub p (List.mem_filter.mp hp).1) hd_eq
      dsimp only [al] at hcap_d hcd
      simp only [hcap_d, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcd
      exact hcongr_lift e0.2 e1.2 (dropAt al d) (hlit_sub e0 he0_in).1 (hlit_sub e1 he1_in).1
        (fun p hp => hal_sub p (List.mem_filter.mp hp).1) he0_pt he1_pt hd_eq hcd
    · have h0 := all_512_check caps2_lit_complete hc0_lt
      have hk0 : (decide (pop9 (sliceCode G 0) = 4) && isCap2Code (sliceCode G 0) && bit9 (sliceCode G 0) 4) = true := by
        simp [s0, isCap2Code_of_isCapF3 hG 0 (by decide), hb4]
      simp only [hk0, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h0
      obtain ⟨e0, he0, he0_eq⟩ := List.any_eq_true.mp h0.2
      have he0_eq' : e0.1 = sliceCode G 0 := beq_iff_eq.mp he0_eq
      have h2 := all_512_check caps2_lit_complete hc2_lt
      have hk2 : decide (pop9 (sliceCode G 2) = 1) = true := by simp [s2]
      simp only [hk2, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
      obtain ⟨e2, he2, he2_eq⟩ := List.any_eq_true.mp h2.1.1.1.1
      have he2_eq' : e2.1 = sliceCode G 2 := beq_iff_eq.mp he2_eq
      have he0_in : e0 ∈ caps2_1_lit ++ caps2_3_lit ++ caps2_4_lit ++ caps2_v0_3_lit ++ caps2_v0_4_lit := by simp [he0]
      have he2_in : e2 ∈ caps2_1_lit ++ caps2_3_lit ++ caps2_4_lit ++ caps2_v0_3_lit ++ caps2_v0_4_lit := by simp [he2]
      have he0_pt : ∀ p ∈ allP2, e0.2.contains p = G (p.1, p.2, 0) := fun p hp => by
        rw [hlit_valid e0 he0_in p hp, he0_eq']; exact hslice_pt 0 (by decide) p hp
      have he2_pt : ∀ p ∈ allP2, e2.2.contains p = G (p.1, p.2, 2) := fun p hp => by
        rw [hlit_valid e2 he2_in p hp, he2_eq']; exact hslice_pt 2 (by decide) p hp
      have hcert := allTree_eq_true (allTree_eq_true cert_slice441 e0 he0) e2 he2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
      let al := allowedPts e0.2 e2.2
      have hal_nd : al.Nodup := hnodup_filter allP2 _ hallP2_nd
      have hal_sub : ∀ p ∈ al, p ∈ allP2 := fun p hp => (List.mem_filter.mp hp).1
      have hG1_sub : ∀ p ∈ allP2, G (p.1, p.2, 1) = true → p ∈ al :=
        hG_in_allowed 0 2 1 e0.2 e2.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (hlit_sub e0 he0_in).1 (hlit_sub e2 he2_in).1 he0_pt he2_pt
      obtain ⟨d, hd, hd_eq⟩ := hdrop1_pts 1 al (by decide) hal_nd hcert.1 hal_sub hG1_sub s1
      have hcd := List.all_eq_true.mp hcert.2 d hd
      have hcap_d : isCap2Pts (dropAt al d) = true :=
        hisCap_pts 1 (dropAt al d) (by decide) (fun p hp => hal_sub p (List.mem_filter.mp hp).1) hd_eq
      dsimp only [al] at hcap_d hcd
      simp only [hcap_d, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcd
      exact hcongr_lift e0.2 (dropAt al d) e2.2 (hlit_sub e0 he0_in).1
        (fun p hp => hal_sub p (List.mem_filter.mp hp).1) (hlit_sub e2 he2_in).1 he0_pt hd_eq he2_pt hcd
    · have h0 := all_512_check caps2_lit_complete hc0_lt
      have hk0 : (decide (pop9 (sliceCode G 0) = 3) && isCap2Code (sliceCode G 0) && bit9 (sliceCode G 0) 4) = true := by
        simp [s0, isCap2Code_of_isCapF3 hG 0 (by decide), hb4]
      simp only [hk0, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h0
      obtain ⟨e0, he0, he0_eq⟩ := List.any_eq_true.mp h0.1.2
      have he0_eq' : e0.1 = sliceCode G 0 := beq_iff_eq.mp he0_eq
      have h1 := all_512_check caps2_lit_complete hc1_lt
      have hk1 : (decide (pop9 (sliceCode G 1) = 3) && isCap2Code (sliceCode G 1)) = true := by
        simp [s1, isCap2Code_of_isCapF3 hG 1 (by decide)]
      simp only [hk1, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
      obtain ⟨e1, he1, he1_eq⟩ := List.any_eq_true.mp h1.1.1.1.2
      have he1_eq' : e1.1 = sliceCode G 1 := beq_iff_eq.mp he1_eq
      have h2 := all_512_check caps2_lit_complete hc2_lt
      have hk2 : (decide (pop9 (sliceCode G 2) = 3) && isCap2Code (sliceCode G 2)) = true := by
        simp [s2, isCap2Code_of_isCapF3 hG 2 (by decide)]
      simp only [hk2, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
      obtain ⟨e2, he2, he2_eq⟩ := List.any_eq_true.mp h2.1.1.1.2
      have he2_eq' : e2.1 = sliceCode G 2 := beq_iff_eq.mp he2_eq
      have he0_in : e0 ∈ caps2_1_lit ++ caps2_3_lit ++ caps2_4_lit ++ caps2_v0_3_lit ++ caps2_v0_4_lit := by simp [he0]
      have he1_in : e1 ∈ caps2_1_lit ++ caps2_3_lit ++ caps2_4_lit ++ caps2_v0_3_lit ++ caps2_v0_4_lit := by simp [he1]
      have he2_in : e2 ∈ caps2_1_lit ++ caps2_3_lit ++ caps2_4_lit ++ caps2_v0_3_lit ++ caps2_v0_4_lit := by simp [he2]
      have he0_pt : ∀ p ∈ allP2, e0.2.contains p = G (p.1, p.2, 0) := fun p hp => by
        rw [hlit_valid e0 he0_in p hp, he0_eq']; exact hslice_pt 0 (by decide) p hp
      have he1_pt : ∀ p ∈ allP2, e1.2.contains p = G (p.1, p.2, 1) := fun p hp => by
        rw [hlit_valid e1 he1_in p hp, he1_eq']; exact hslice_pt 1 (by decide) p hp
      have he2_pt : ∀ p ∈ allP2, e2.2.contains p = G (p.1, p.2, 2) := fun p hp => by
        rw [hlit_valid e2 he2_in p hp, he2_eq']; exact hslice_pt 2 (by decide) p hp
      let al := allowedPts e0.2 e1.2
      have hal_nd : al.Nodup := hnodup_filter allP2 _ hallP2_nd
      have hal_sub : ∀ p ∈ al, p ∈ allP2 := fun p hp => (List.mem_filter.mp hp).1
      have he2_sub_al : ∀ p ∈ e2.2, p ∈ al := fun p hp =>
        hG_in_allowed 0 1 2 e0.2 e1.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (hlit_sub e0 he0_in).1 (hlit_sub e1 he1_in).1 he0_pt he1_pt p ((hlit_sub e2 he2_in).1 p hp)
          (by rw [← he2_pt p ((hlit_sub e2 he2_in).1 p hp)]; exact List.contains_iff_mem.mpr hp)
      have he2_len3 : e2.2.length = 3 := by
        have hall : allTree caps2_3_lit (fun e => decide (e.2.length = 3)) = true := by decide
        exact of_decide_eq_true (allTree_eq_true hall e2 he2)
      have hal_ge3 : 3 ≤ al.length := by rw [← he2_len3]; exact hsub_len e2.2 al (hlit_sub e2 he2_in).2 he2_sub_al
      have hnotlt : ¬ (al.length < 3) := by omega
      have hcert := allTree_eq_true (allTree_eq_true cert_slice333 e0 he0) e1 he1
      dsimp only [al] at hnotlt hcert
      simp only [hnotlt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcert
      have hal_len3 : al.length = 3 := hcert.1.1
      have hal_eq_e2 : ∀ p ∈ allP2, al.contains p = G (p.1, p.2, 2) := fun p hp => by
        rw [← he2_pt p hp]
        exact (hset_eq_of_sub_len e2.2 al (hlit_sub e2 he2_in).2 hal_nd he2_sub_al (by omega) p).symm
      exact hcongr_lift e0.2 e1.2 al (hlit_sub e0 he0_in).1 (hlit_sub e1 he1_in).1 hal_sub
        he0_pt he1_pt hal_eq_e2 (Bool.and_eq_true _ _ |>.mpr ⟨hcert.1.2, hcert.2⟩)
  cases hv0 : F1 (1, 1, 0) with
  | true => exact hv0_case F1 hF1 hF1_9 hv0
  | false =>
    cases hnv0 : F1 (2, 2, 0) with
    | true =>
      apply crossCore_swap_neg cap9Witness F1 negCap9Witness w hwm
      let negId : GL3 := GL3.ofCheck ⟨2,0,0, 0,2,0, 0,0,2⟩ ⟨2,0,0, 0,2,0, 0,0,2⟩ (by decide) (by decide)
      have hneg_eq : ∀ T : Pt3 → Bool, ∀ p ∈ ptsF3, T (neg3 p) = affImg negId (0, 0, 0) T p := by
        intro T p hp; unfold affImg affInvPt negId GL3.ofCheck matMulPt sub3 add3 neg3
        obtain ⟨hx, hy, hz⟩ := mem_ptsF3.mp hp; congr 1; simp only [Prod.mk.injEq]; omega
      have hF1neg_cap : IsCapF3 (fun p => F1 (neg3 p)) := by
        have h := affImg_isCapF3 negId (0, 0, 0) hF1
        intro a ha b hb c hc hta htb htc hne hmid
        exact h a ha b hb c hc (hneg_eq F1 a ha ▸ hta) (hneg_eq F1 b hb ▸ htb) (hneg_eq F1 c hc ▸ htc) hne hmid
      have hF1neg_9 : count3 3 (fun p => F1 (neg3 p)) = 9 := by
        have h := affImg_count negId (0, 0, 0) F1
        rw [hF1_9] at h; rw [← h]; unfold count3 countList
        exact listSum_congr (fun p hp => by simp only [hneg_eq F1 p hp])
      have hcore' := hv0_case (fun p => F1 (neg3 p)) hF1neg_cap hF1neg_9 hnv0
      exact crossCore_congr (fun p hp => by unfold negCap9Witness; rw [neg3_neg3 hp]) (fun _ _ => rfl) (fun _ _ => rfl) hcore'
    | false =>
      have hcw_cap : IsCapF3 cap9Witness := reducible_F3_3_is_cap cap9Witness_exact.2
      have hcw_9 : count3 3 cap9Witness = 9 := cap9Witness_exact.1
      have hncw_cap : IsCapF3 negCap9Witness := by
        let negId : GL3 := GL3.ofCheck ⟨2,0,0, 0,2,0, 0,0,2⟩ ⟨2,0,0, 0,2,0, 0,0,2⟩ (by decide) (by decide)
        have h := affImg_isCapF3 negId (0, 0, 0) hcw_cap
        intro a ha b hb c hc hta htb htc hne hmid
        have heq : ∀ p ∈ ptsF3, negCap9Witness p = affImg negId (0, 0, 0) cap9Witness p := by
          intro p hp; unfold negCap9Witness affImg affInvPt negId GL3.ofCheck matMulPt sub3 add3 neg3
          obtain ⟨hx, hy, hz⟩ := mem_ptsF3.mp hp; congr 1; simp only [Prod.mk.injEq]; omega
        exact h a ha b hb c hc (heq a ha ▸ hta) (heq b hb ▸ htb) (heq c hc ▸ htc) hne hmid
      have hncw_9 : count3 3 negCap9Witness = 9 := by decide
      have htrans_ok : ∀ (base : List Pt3) (s : Pt3), s ∈ ptsF3 →
          (base = cap9List ∨ base = negCap9List) →
          (∀ u ∈ ptsF3, F1 u = (base.map (fun p => addP3 p s)).contains u) →
          CrossCore cap9Witness F1 negCap9Witness w := by
        intro base s hs hbase hF1eq
        have hmem_m : ∀ u ∈ base.map (fun p => addP3 p s), u ∈ ptsF3 := by
          intro u hu; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
          have hpF : p ∈ ptsF3 := by
            rcases hbase with rfl | rfl
            · exact (by decide : ∀ q ∈ cap9List, q ∈ ptsF3) p hp
            · exact (by decide : ∀ q ∈ negCap9List, q ∈ ptsF3) p hp
          rw [of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp addP3_eq_add3 p hpF) s hs)]
          exact add3_mem _ _
        have hok : checkCoreP3 (base.map (fun p => addP3 p s)) w (neg3 w) = true := by
          rcases hbase with rfl | rfl <;> rcases hw with rfl | rfl
          · exact allTree_eq_true cert_trans54_pos_w0 s hs
          · exact allTree_eq_true cert_trans54_pos_w1 s hs
          · exact allTree_eq_true cert_trans54_neg_w0 s hs
          · exact allTree_eq_true cert_trans54_neg_w1 s hs
        have hc := checkCoreP3_sound hwm hmem_m hok
        exact crossCore_congr (fun _ _ => rfl) (fun u hu => hF1eq u hu) (fun _ _ => rfl) hc
      rcases cap9_sumset_all_or_negTrans hcw_cap hcw_9 hF1 hF1_9 with ⟨s, hs, hF1s⟩ | hsum01
      · apply htrans_ok negCap9List s hs (Or.inr rfl)
        intro u hu; rw [hF1s u hu]
        have hall : ptsF3.all (fun s' => ptsF3.all (fun u' =>
            decide (cap9Witness (sub3 s' u') = (negCap9List.map (fun p => addP3 p s')).contains u'))) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall s hs) u hu)
      · rcases cap9_sumset_all_or_negTrans hncw_cap hncw_9 hF1 hF1_9 with ⟨s, hs, hF1s⟩ | hsum21
        · apply htrans_ok cap9List s hs (Or.inl rfl)
          intro u hu; rw [hF1s u hu]
          have hall : ptsF3.all (fun s' => ptsF3.all (fun u' =>
              decide (negCap9Witness (sub3 s' u') = (cap9List.map (fun p => addP3 p s')).contains u'))) = true := by decide
          exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall s hs) u hu)
        · refine ⟨cap9Witness, F1, negCap9Witness, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
                  ⟨(0, 0, 0), by decide, Or.inl (by decide)⟩, ?_, ?_, ?_⟩
          · intro u hu _
            obtain ⟨z, hz, y, hy, hkz, hky, hzy⟩ := hsum21 (neg3 (add3 u w)) (neg3_mem _)
            refine ⟨y, hy, z, hz, hky, hkz, ?_⟩
            rw [add3_assoc, add3_comm y z, hzy]
            obtain ⟨_, _, _⟩ := mem_ptsF3.mp hu; obtain ⟨_, _, _⟩ := mem_ptsF3.mp hwm
            unfold add3 neg3; simp only [Prod.mk.injEq]; omega
          · intro y hy hky
            have hny_ne1 : neg3 y ≠ (1, 1, 0) := by
              intro h; have hy2 := congrArg neg3 h; rw [neg3_neg3 hy] at hy2
              rw [hy2] at hky; change F1 (2, 2, 0) = true at hky; rw [hnv0] at hky; cases hky
            have hny_ne2 : neg3 y ≠ (2, 2, 0) := by
              intro h; have hy1 := congrArg neg3 h; rw [neg3_neg3 hy] at hy1
              rw [hy1] at hky; change F1 (1, 1, 0) = true at hky; rw [hv0] at hky; cases hky
            have h25 := List.all_eq_true.mp cap9_negCap9_sumset_25 (neg3 y) (neg3_mem y)
            have hf1 : (neg3 y == (1, 1, 0)) = false := beq_false_of_ne hny_ne1
            have hf2 : (neg3 y == (2, 2, 0)) = false := beq_false_of_ne hny_ne2
            simp only [hf1, hf2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at h25
            obtain ⟨u, hu, hok⟩ := h25
            simp only [Bool.and_eq_true] at hok
            refine ⟨u, hu, sub3 (neg3 y) u, sub3_mem _ _, hok.1, hok.2, ?_⟩
            obtain ⟨_, _, _⟩ := mem_ptsF3.mp hu; obtain ⟨_, _, _⟩ := mem_ptsF3.mp hy
            unfold sub3 add3 neg3; simp only [Prod.mk.injEq]; omega
          · intro z hz _
            obtain ⟨u, hu, y, hy, hku, hky, huy⟩ := hsum01 (sub3 w z) (sub3_mem _ _)
            refine ⟨u, hu, y, hy, hku, hky, ?_⟩
            rw [huy, add3_sub3_cancel hwm]

/-! ## Section 6. Final Assembly: `theorem noLine27_proved : NoLine27` -/

/-- Any triple of 9-caps `(F0, F1, F2)` with `F2 = -F0 + s` and nonzero carry `w` has a `CrossCore`! -/
private theorem triple_negPair_has_crossCore (F0 F1 F2 : Pt3 → Bool)
    (h0 : IsCapF3 F0) (h0_9 : count3 3 F0 = 9)
    (h1 : IsCapF3 F1) (h1_9 : count3 3 F1 = 9)
    (s : Pt3) (_hs : s ∈ ptsF3) (hF2s : ∀ u ∈ ptsF3, F2 u = F0 (sub3 s u))
    (w : Pt3) (hw : w ∈ ptsF3) (hw_ne : w ≠ (0, 0, 0)) :
    CrossCore F0 F1 F2 w := by
  -- Step 1: Normalize `F0 ↦ cap9Witness` via `(A, b0)` and shift `F2 = -F0 + s ↦ -cap9Witness`!
  obtain ⟨A, b0, hAb0⟩ := cap9_agl_to_cap9Witness h0 h0_9
  let b2 := add3 (neg3 b0) (neg3 (matMulPt A.M s))
  let b1 := neg3 (add3 b0 b2)
  have hb_sum : add3 (add3 b0 b1) b2 = (0, 0, 0) := by
    dsimp only [b1]; unfold add3 neg3; simp only [Prod.mk.injEq]; omega
  apply crossCore_aff_pullback A b0 b1 b2 hb_sum F0 F1 F2 w hw
  let F1' := affImg A b1 F1
  let w' := matMulPt A.M w
  have hw'_mem : w' ∈ ptsF3 := matMulPt_mem _ _
  have hw'_ne : w' ≠ (0, 0, 0) := by
    intro h; apply hw_ne
    have := congrArg (matMulPt A.inv) h
    rwa [A.hleft w hw, matMulPt_zero] at this
  have hF2'_eq : ∀ p ∈ ptsF3, affImg A b2 F2 p = negCap9Witness p := by
    intro p hp
    dsimp only [affImg]; rw [hF2s (affInvPt A b2 p) (matMulPt_mem _ _)]
    have hkey : sub3 s (affInvPt A b2 p) = affInvPt A b0 (neg3 p) := by
      have hM : matMulPt A.M (sub3 s (affInvPt A b2 p)) = matMulPt A.M (affInvPt A b0 (neg3 p)) := by
        unfold sub3; rw [matMulPt_add, matMulPt_neg]
        have e2 := affApply_affInvPt A b2 p hp
        have e0 := affApply_affInvPt A b0 (neg3 p) (neg3_mem p)
        unfold affApply at e2 e0
        have hm2 := matMulPt_mem A.M (affInvPt A b2 p)
        have hm0 := matMulPt_mem A.M (affInvPt A b0 (neg3 p))
        have hms := matMulPt_mem A.M s
        obtain ⟨u2x, u2y, u2z⟩ := mem_ptsF3.mp hm2; obtain ⟨u0x, u0y, u0z⟩ := mem_ptsF3.mp hm0
        obtain ⟨msx, msy, msz⟩ := mem_ptsF3.mp hms; obtain ⟨px, py, pz⟩ := mem_ptsF3.mp hp
        have hsc : ∀ u2 u0 ms b x : Nat, u2 < 3 → u0 < 3 → ms < 3 → x < 3 →
            (u2 + ((3 - b % 3) % 3 + (3 - ms % 3) % 3) % 3) % 3 = x →
            (u0 + b) % 3 = (3 - x % 3) % 3 →
            (ms + (3 - u2 % 3) % 3) % 3 = u0 := by
          intro u2 u0 ms b x _ _ _ _ h1 h2
          have hn : ∀ k, (3 - k % 3) % 3 = (2 * k) % 3 := fun k => by omega
          simp only [hn, Nat.add_mod_mod, Nat.mod_add_mod] at h1 h2 ⊢; omega
        have e2x := congrArg Prod.fst e2; have e2y := congrArg (fun t => t.2.1) e2; have e2z := congrArg (fun t => t.2.2) e2
        have e0x := congrArg Prod.fst e0; have e0y := congrArg (fun t => t.2.1) e0; have e0z := congrArg (fun t => t.2.2) e0
        apply Prod.ext
        · exact hsc _ _ _ _ _ u2x u0x msx px e2x e0x
        · apply Prod.ext
          · exact hsc _ _ _ _ _ u2y u0y msy py e2y e0y
          · exact hsc _ _ _ _ _ u2z u0z msz pz e2z e0z
      have := congrArg (matMulPt A.inv) hM
      rwa [A.hleft (sub3 s (affInvPt A b2 p)) (sub3_mem _ _), A.hleft (affInvPt A b0 (neg3 p)) (matMulPt_mem _ _)] at this
    rw [hkey]; exact hAb0 (neg3 p) (neg3_mem p)
  apply crossCore_congr hAb0 (fun _ _ => rfl) hF2'_eq
  -- Step 2: Collapse `w' ≠ (0,0,0)` to `{(0,0,1), (1,1,0)}` via `stabWTable w'`!
  have hv := List.all_eq_true.mp stabWTable_valid w' hw'_mem
  have hne : (w' == (0, 0, 0)) = false := beq_false_of_ne hw'_ne
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
  let Ms := (stabWTable w').1; let bs := (stabWTable w').2
  let As : GL3 :=
    ⟨Ms, matInvRaw Ms,
     fun p hp => of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv.2 p hp)).1).1).1,
     fun p hp => of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv.2 p hp)).1).1).2⟩
  have hbs_sum : add3 (add3 bs (0, 0, 0)) (neg3 bs) = (0, 0, 0) := by
    unfold add3 neg3; simp only [Prod.mk.injEq]; omega
  apply crossCore_aff_pullback As bs (0, 0, 0) (neg3 bs) hbs_sum cap9Witness F1' negCap9Witness w' hw'_mem
  have hcap_fix : ∀ p ∈ ptsF3, affImg As bs cap9Witness p = cap9Witness p := fun p hp =>
    of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv.2 p hp)).1).2
  have hncap_fix : ∀ p ∈ ptsF3, affImg As (neg3 bs) negCap9Witness p = negCap9Witness p := fun p hp =>
    of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv.2 p hp)).2
  apply crossCore_congr hcap_fix (fun _ _ => rfl) hncap_fix
  exact canonical_pair_has_crossCore (affImg As (0, 0, 0) F1')
    (affImg_isCapF3 As (0, 0, 0) (affImg_isCapF3 A b1 h1))
    (by rw [affImg_count, affImg_count]; exact h1_9)
    (matMulPt Ms w') hv.1

/-- Partition of `countList grid339Pts S` into the 3 `z mod 3` fibres! -/
private theorem count_grid339_eq_sum_fibres (S : Pt3 → Bool) :
    countList grid339Pts S =
      count3 3 (fun p => S (p.1, p.2.1, 3 * p.2.2)) +
      count3 3 (fun p => S (p.1, p.2.1, 3 * p.2.2 + 1)) +
      count3 3 (fun p => S (p.1, p.2.1, 3 * p.2.2 + 2)) := by
  have hflat : ∀ {α β : Type} (l : List α) (g : α → List β) (h : β → Nat),
      listSum (l.flatMap g) h = listSum l (fun a => listSum (g a) h) := by
    intro α β l g h; induction l with
    | nil => rfl
    | cons a as ih => rw [List.flatMap_cons, listSum_append, listSum_cons, ih]
  have hmap : ∀ {α β : Type} (l : List α) (g : α → β) (h : β → Nat),
      listSum (l.map g) h = listSum l (fun a => h (g a)) := by
    intro α β l g h; induction l with
    | nil => rfl
    | cons a as ih => rw [List.map_cons, listSum_cons, listSum_cons, ih]
  unfold count3 countList grid339Pts grid3Pts
  simp only [hflat, hmap]
  rw [← listSum_add, ← listSum_add]
  apply listSum_congr; intro x _
  rw [← listSum_add, ← listSum_add]
  apply listSum_congr; intro y _
  -- Inner sum over `List.range 9` equals sum of `3q`, `3q+1`, `3q+2` over `List.range 3`!
  unfold listSum; simp [List.range_succ, List.foldl_cons, List.foldl_nil]; omega

/-- Each `z mod 3` fibre of a midpoint-reducible subset `S ⊆ C_3^2 × C_9` is a cap set of size `≤ 9`. -/
private theorem fibre339_isCap_le9 {S : Pt3 → Bool} (hred : IsMidpointReducible c3c3c9Space S)
    (r : Nat) (hr : r < 3) :
    IsCapF3 (fun p => S (p.1, p.2.1, 3 * p.2.2 + r)) ∧
    count3 3 (fun p => S (p.1, p.2.1, 3 * p.2.2 + r)) ≤ 9 := by
  let φ : Pt3 → Pt3 := fun p => (p.1, p.2.1, 3 * p.2.2 + r)
  have hT_red : IsMidpointReducible (torus3Space 3) (fun p => S (φ p)) := by
    apply isMidpointReducible_pullback (M₁ := torus3Space 3) (M₂ := c3c3c9Space) φ
    · rintro ⟨px, py, pz⟩ hp; obtain ⟨hx, hy, hz⟩ := mem_grid3Pts.mp hp
      change (px, py, 3 * pz + r) ∈ grid339Pts
      exact mem_grid339Pts_mk hx hy (by omega)
    · intro p1 _ p2 _ heq
      rcases p1 with ⟨x1, y1, z1⟩; rcases p2 with ⟨x2, y2, z2⟩
      simp only [φ, Prod.mk.injEq] at heq
      have h3 : z1 = z2 := by omega
      subst h3; rw [heq.1, heq.2.1]
    · intro a _ c _ b _ hmid
      simp only [torus3Space, c3c3c9Space, isMid3, isMid339, φ, Bool.and_eq_true, decide_eq_true_eq] at hmid ⊢
      exact ⟨⟨hmid.1.1, hmid.1.2⟩, by omega⟩
    · exact hred
  exact ⟨reducible_F3_3_is_cap hT_red, reducible_F3_3_le_9 hT_red⟩

/-- Cyclic shift `(x, y, z) ↦ (x, y, (z + c) % 9)` preserves midpoint-reducibility and cardinality on `C_3^2 × C_9`! -/
private theorem c3c3c9_shift_reducible {S : Pt3 → Bool} (hred : IsMidpointReducible c3c3c9Space S) (c : Nat) :
    IsMidpointReducible c3c3c9Space (fun p => S (p.1, p.2.1, (p.2.2 + c) % 9)) ∧
    countList grid339Pts (fun p => S (p.1, p.2.1, (p.2.2 + c) % 9)) = countList grid339Pts S := by
  let φ : Pt3 → Pt3 := fun p => (p.1, p.2.1, (p.2.2 + c) % 9)
  let ψ : Pt3 → Pt3 := fun p => (p.1, p.2.1, (p.2.2 + (9 - c % 9)) % 9)
  have h1 : IsMidpointReducible c3c3c9Space (fun p => S (φ p)) := by
    apply isMidpointReducible_pullback (M₁ := c3c3c9Space) (M₂ := c3c3c9Space) φ
    · intro p hp; obtain ⟨hx, hy, _⟩ := mem_grid339Pts.mp hp
      exact mem_grid339Pts.mpr ⟨hx, hy, Nat.mod_lt _ (by decide)⟩
    · intro p1 hp1 p2 hp2 heq
      rcases p1 with ⟨x1, y1, z1⟩; rcases p2 with ⟨x2, y2, z2⟩
      obtain ⟨_, _, hz1⟩ := mem_grid339Pts.mp hp1; obtain ⟨_, _, hz2⟩ := mem_grid339Pts.mp hp2
      dsimp only at hz1 hz2
      simp only [φ, Prod.mk.injEq] at heq
      have h3 : z1 = z2 := by omega
      subst h3; rw [heq.1, heq.2.1]
    · intro a _ c' _ b _ hmid
      simp only [c3c3c9Space, isMid339, φ, Bool.and_eq_true, decide_eq_true_eq] at hmid ⊢
      exact ⟨⟨hmid.1.1, hmid.1.2⟩, by omega⟩
    · exact hred
  have h2 : countList grid339Pts (fun p => S (φ p)) = countList grid339Pts S :=
    countList_bijection grid339Pts grid339Pts nodup_grid339Pts nodup_grid339Pts φ ψ
      (fun p hp => mem_grid339Pts.mpr ⟨(mem_grid339Pts.mp hp).1, (mem_grid339Pts.mp hp).2.1, Nat.mod_lt _ (by decide)⟩)
      (fun p hp => mem_grid339Pts.mpr ⟨(mem_grid339Pts.mp hp).1, (mem_grid339Pts.mp hp).2.1, Nat.mod_lt _ (by decide)⟩)
      (fun p hp => by
        rcases p with ⟨x, y, z⟩; obtain ⟨_, _, hz⟩ := mem_grid339Pts.mp hp; dsimp only at hz
        simp only [φ, ψ, Prod.mk.injEq]
        refine ⟨trivial, trivial, ?_⟩
        rw [Nat.mod_add_mod]; omega)
      (fun p hp => by
        rcases p with ⟨x, y, z⟩; obtain ⟨_, _, hz⟩ := mem_grid339Pts.mp hp; dsimp only at hz
        simp only [φ, ψ, Prod.mk.injEq]
        refine ⟨trivial, trivial, ?_⟩
        rw [Nat.mod_add_mod]; omega)
      (fun p => S (φ p)) S (fun _ _ => rfl)
  exact ⟨h1, h2⟩

/-- **UNCONDITIONAL PURE-KERNEL THEOREM (`noLine27_proved`):**
    Every midpoint-reducible subset `S ⊆ C_3^2 × C_9` has cardinality `|S| ≤ 26` (`M(C_3^2 × C_9) ≤ 26`)! -/
theorem noLine27_proved : NoLine27 := by
  intro S hred
  by_cases h26 : countList grid339Pts S ≤ 26
  · exact h26
  · exfalso
    -- Partition `S` into its three `z mod 3` fibres `F0, F1, F2` — each is a 9-cap!
    let F0 : Pt3 → Bool := fun p => S (p.1, p.2.1, 3 * p.2.2)
    let F1 : Pt3 → Bool := fun p => S (p.1, p.2.1, 3 * p.2.2 + 1)
    let F2 : Pt3 → Bool := fun p => S (p.1, p.2.1, 3 * p.2.2 + 2)
    have ⟨hF0_cap, hF0_le⟩ := fibre339_isCap_le9 hred 0 (by decide)
    simp only [Nat.add_zero] at hF0_cap hF0_le
    have ⟨hF1_cap, hF1_le⟩ := fibre339_isCap_le9 hred 1 (by decide)
    have ⟨hF2_cap, hF2_le⟩ := fibre339_isCap_le9 hred 2 (by decide)
    have hsum := count_grid339_eq_sum_fibres S
    change count3 3 F0 ≤ 9 at hF0_le
    change count3 3 F1 ≤ 9 at hF1_le
    change count3 3 F2 ≤ 9 at hF2_le
    change countList grid339Pts S = count3 3 F0 + count3 3 F1 + count3 3 F2 at hsum
    have hF0_9 : count3 3 F0 = 9 := by omega
    have hF1_9 : count3 3 F1 = 9 := by omega
    have hF2_9 : count3 3 F2 = 9 := by omega
    -- Apply Sumset Dichotomy to ALL THREE PAIRS `{F0, F2}`, `{F0, F1}`, `{F1, F2}`!
    rcases cap9_sumset_all_or_negTrans hF0_cap hF0_9 hF2_cap hF2_9 with ⟨s, hs, hF2s⟩ | hsum02
    · -- Case 1: `F2 = -F0 + s` → direct `triple_negPair_has_crossCore` at `w = (0, 0, 1)`!
      exact crossCore_implies_not_reducible S
        (triple_negPair_has_crossCore F0 F1 F2 hF0_cap hF0_9 hF1_cap hF1_9 s hs hF2s (0, 0, 1) (by decide) (by decide)) hred
    · rcases cap9_sumset_all_or_negTrans hF0_cap hF0_9 hF1_cap hF1_9 with ⟨s, hs, hF1s⟩ | hsum01
      · -- Case 2: `F1 = -F0 + s` → cyclic shift `z ↦ (z + 1) % 9` makes `(F0', F1', F2') = (F1, F2, F0 - e3)` so `F2' = -F0' + (s - e3)`!
        let S' : Pt3 → Bool := fun p => S (p.1, p.2.1, (p.2.2 + 1) % 9)
        have ⟨hred', hcnt'⟩ := c3c3c9_shift_reducible hred 1
        let F0' : Pt3 → Bool := fun p => S' (p.1, p.2.1, 3 * p.2.2)
        let F1' : Pt3 → Bool := fun p => S' (p.1, p.2.1, 3 * p.2.2 + 1)
        let F2' : Pt3 → Bool := fun p => S' (p.1, p.2.1, 3 * p.2.2 + 2)
        have ⟨h0', h0le'⟩ := fibre339_isCap_le9 hred' 0 (by decide)
        simp only [Nat.add_zero] at h0' h0le'
        have ⟨h1', h1le'⟩ := fibre339_isCap_le9 hred' 1 (by decide)
        have ⟨_, h2le'⟩ := fibre339_isCap_le9 hred' 2 (by decide)
        have hsum' := count_grid339_eq_sum_fibres S'
        change count3 3 F0' ≤ 9 at h0le'
        change count3 3 F1' ≤ 9 at h1le'
        change count3 3 F2' ≤ 9 at h2le'
        change countList grid339Pts S' = count3 3 F0' + count3 3 F1' + count3 3 F2' at hsum'
        change countList grid339Pts S' = countList grid339Pts S at hcnt'
        have h0_9' : count3 3 F0' = 9 := by omega
        have h1_9' : count3 3 F1' = 9 := by omega
        have hF2'_eq : ∀ u ∈ ptsF3, F2' u = F0' (sub3 (sub3 s (0, 0, 1)) u) := by
          intro u hu
          obtain ⟨hx, hy, hz⟩ := mem_ptsF3.mp hu
          have h1 : F2' u = F0 (add3 u (0, 0, 1)) := by
            dsimp only [F2', S', F0, add3]
            have hm : (3 * u.2.2 + 2 + 1) % 9 = 3 * ((u.2.2 + 1) % 3) := by omega
            have hxx : (u.1 + 0) % 3 = u.1 := by omega
            have hyy : (u.2.1 + 0) % 3 = u.2.1 := by omega
            rw [hm, hxx, hyy]
          have h2 : F0' (sub3 (sub3 s (0, 0, 1)) u) = F1 (sub3 (sub3 s (0, 0, 1)) u) := by
            dsimp only [F0', S', F1]
            have hz' : (sub3 (sub3 s (0, 0, 1)) u).2.2 < 3 := (mem_ptsF3.mp (sub3_mem _ _)).2.2
            have hm : (3 * (sub3 (sub3 s (0, 0, 1)) u).2.2 + 1) % 9 = 3 * (sub3 (sub3 s (0, 0, 1)) u).2.2 + 1 := by omega
            rw [hm]
          rw [h1, h2]; dsimp only [F0, F1]; rw [hF1s _ (sub3_mem _ _)]
          congr 1; obtain ⟨_, _, _⟩ := mem_ptsF3.mp hs
          have hn : ∀ k, (3 - k % 3) % 3 = (2 * k) % 3 := fun k => by omega
          unfold sub3 add3 neg3; simp only [Prod.mk.injEq, hn, Nat.add_mod_mod, Nat.mod_add_mod]; exact ⟨by omega, by omega, by omega⟩
        exact crossCore_implies_not_reducible S'
          (triple_negPair_has_crossCore F0' F1' F2' h0' h0_9' h1' h1_9' (sub3 s (0, 0, 1)) (sub3_mem _ _) hF2'_eq (0, 0, 1) (by decide) (by decide)) hred'
      · rcases cap9_sumset_all_or_negTrans hF1_cap hF1_9 hF2_cap hF2_9 with ⟨s, hs, hF2s⟩ | hsum12
        · -- Case 3: `F2 = -F1 + s` → cyclic shift `z ↦ (z + 2) % 9` makes `(F0'', F1'', F2'') = (F2, F0 - e3, F1 - e3)` so `F2'' = -F0'' + (s - e3)`!
          let S'' : Pt3 → Bool := fun p => S (p.1, p.2.1, (p.2.2 + 2) % 9)
          have ⟨hred'', hcnt''⟩ := c3c3c9_shift_reducible hred 2
          let F0'' : Pt3 → Bool := fun p => S'' (p.1, p.2.1, 3 * p.2.2)
          let F1'' : Pt3 → Bool := fun p => S'' (p.1, p.2.1, 3 * p.2.2 + 1)
          let F2'' : Pt3 → Bool := fun p => S'' (p.1, p.2.1, 3 * p.2.2 + 2)
          have ⟨h0'', h0le''⟩ := fibre339_isCap_le9 hred'' 0 (by decide)
          simp only [Nat.add_zero] at h0'' h0le''
          have ⟨h1'', h1le''⟩ := fibre339_isCap_le9 hred'' 1 (by decide)
          have ⟨_, h2le''⟩ := fibre339_isCap_le9 hred'' 2 (by decide)
          have hsum'' := count_grid339_eq_sum_fibres S''
          change count3 3 F0'' ≤ 9 at h0le''
          change count3 3 F1'' ≤ 9 at h1le''
          change count3 3 F2'' ≤ 9 at h2le''
          change countList grid339Pts S'' = count3 3 F0'' + count3 3 F1'' + count3 3 F2'' at hsum''
          change countList grid339Pts S'' = countList grid339Pts S at hcnt''
          have h0_9'' : count3 3 F0'' = 9 := by omega
          have h1_9'' : count3 3 F1'' = 9 := by omega
          have hF2''_eq : ∀ u ∈ ptsF3, F2'' u = F0'' (sub3 (sub3 s (0, 0, 1)) u) := by
            intro u hu
            obtain ⟨hx, hy, hz⟩ := mem_ptsF3.mp hu
            have h1 : F2'' u = F1 (add3 u (0, 0, 1)) := by
              dsimp only [F2'', S'', F1, add3]
              have hm : (3 * u.2.2 + 2 + 2) % 9 = 3 * ((u.2.2 + 1) % 3) + 1 := by omega
              have hxx : (u.1 + 0) % 3 = u.1 := by omega
              have hyy : (u.2.1 + 0) % 3 = u.2.1 := by omega
              rw [hm, hxx, hyy]
            have h2 : F0'' (sub3 (sub3 s (0, 0, 1)) u) = F2 (sub3 (sub3 s (0, 0, 1)) u) := by
              dsimp only [F0'', S'', F2]
              have hz' : (sub3 (sub3 s (0, 0, 1)) u).2.2 < 3 := (mem_ptsF3.mp (sub3_mem _ _)).2.2
              have hm : (3 * (sub3 (sub3 s (0, 0, 1)) u).2.2 + 2) % 9 = 3 * (sub3 (sub3 s (0, 0, 1)) u).2.2 + 2 := by omega
              rw [hm]
            rw [h1, h2]; dsimp only [F1, F2]; rw [hF2s _ (sub3_mem _ _)]
            congr 1; obtain ⟨_, _, _⟩ := mem_ptsF3.mp hs
            have hn : ∀ k, (3 - k % 3) % 3 = (2 * k) % 3 := fun k => by omega
            unfold sub3 add3 neg3; simp only [Prod.mk.injEq, hn, Nat.add_mod_mod, Nat.mod_add_mod]; exact ⟨by omega, by omega, by omega⟩
          exact crossCore_implies_not_reducible S''
            (triple_negPair_has_crossCore F0'' F1'' F2'' h0'' h0_9'' h1'' h1_9'' (sub3 s (0, 0, 1)) (sub3_mem _ _) hF2''_eq (0, 0, 1) (by decide) (by decide)) hred''
        · -- Case 4: ALL THREE sumsets equal `𝔽_3^3` → `(F0, F1, F2)` ITSELF is a 27-point core!
          have hpos0 : 0 < countList ptsF3 F0 := by
            have heq : countList ptsF3 F0 = count3 3 F0 := rfl
            omega
          obtain ⟨u0, hu0, hF0u0⟩ := (countList_pos_iff ptsF3 F0).mp hpos0
          apply crossCore_implies_not_reducible S _ hred
          refine ⟨F0, F1, F2, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
                  ⟨u0, hu0, Or.inl hF0u0⟩, ?_, ?_, ?_⟩
          · intro u hu _
            obtain ⟨y, hy, z, hz, hky, hkz, hyz⟩ := hsum12 (neg3 (add3 u (0, 0, 1))) (neg3_mem _)
            refine ⟨y, hy, z, hz, hky, hkz, ?_⟩
            rw [add3_assoc, hyz]; obtain ⟨_, _, _⟩ := mem_ptsF3.mp hu
            unfold add3 neg3; simp only [Prod.mk.injEq]; omega
          · intro y hy _
            obtain ⟨u, hu, z, hz, hku, hkz, huz⟩ := hsum02 (neg3 y) (neg3_mem _)
            refine ⟨u, hu, z, hz, hku, hkz, ?_⟩
            rw [add3_assoc, add3_comm y z, ← add3_assoc, huz, add3_comm, add3_neg3_self]
          · intro z hz _
            obtain ⟨u, hu, y, hy, hku, hky, huy⟩ := hsum01 (sub3 (0, 0, 1) z) (sub3_mem _ _)
            refine ⟨u, hu, y, hy, hku, hky, ?_⟩
            rw [huy, add3_sub3_cancel (by decide)]

/-- **UPGRADED HEADLINE SHATTER (`c9_cube_shatter_222_only76`):**
    `M((ℤ/9ℤ)^3) ≤ 222` depending ONLY on `NoPlane76` (`NoLine27` is 100% Lean-kernel proved!). -/
theorem c9_cube_shatter_222_only76 (hNo76 : NoPlane76)
    (S : Pt3 → Bool) (hred : IsMidpointReducible (torus3Space 9) S) :
    count3 9 S ≤ 222 :=
  c9_cube_shatter_222 noLine27_proved hNo76 S hred

/-- **UPGRADED ALL-MULTIPLES TORUS LIFT (`torus_v3_shatter_74_243_only76`):**
    `243 * |S| ≤ 74 * (9 * m)^3` for all `m ≥ 1`, depending ONLY on `NoPlane76`! -/
theorem torus_v3_shatter_74_243_only76 (hNo76 : NoPlane76)
    (m : Nat) (hm : 1 ≤ m) (S : Pt3 → Bool)
    (hred : IsMidpointReducible (torus3Space (9 * m)) S) :
    243 * count3 (9 * m) S ≤ 74 * (9 * m) ^ 3 :=
  torus_v3_shatter_74_243 noLine27_proved hNo76 m hm S hred

end TorusReducible
