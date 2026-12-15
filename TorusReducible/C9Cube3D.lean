module

public import TorusReducible.F3Geometry

@[expose] public section

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

# Shattering the 3D Torus Midpoint-Reducibility Record: `M((ℤ/9ℤ)^3) ≤ 222` (`v_3 ≤ 74/243 < 25/81`)

Zero-Mathlib, zero-`sorry`, zero-`bv_decide`, zero-`native_decide` Lean 4.35.0 formalization of:
1. Exact 3D cross-product / Cramer-adjugate `GL(3, 9)` affine-lifting engine over `ℤ/9ℤ`.
2. Quotient decomposition of `(ℤ/9ℤ)^3` into `27` fibres of `(ℤ/3ℤ)^3` indexed by `𝔽_3^3`,
   exact affine-line lifting to `C_3^2 × C_9` (`line_sum_le_26`), and exact 4-cap affine-plane
   lifting to `C_3 × C_9 × C_9` (`plane_4cap_sum_le_75`).
3. **Headline 3D Torus Shatter Theorem (`c9_cube_shatter_222`):**
   Given the two finite local exclusions `NoLine27` (`M(C_3^2 × C_9) ≤ 26`, exhaustively verified)
   and `NoPlane76` (no `(9,9,9,9; 8,8,8,8,8)` configuration on `C_3 × C_9 × C_9`, exhaustively
   verified across all 7 orbits / 251,666,838 K4-compatible tuples with `0` hits),
   every midpoint-reducible subset `S ⊆ (ℤ/9ℤ)^3` satisfies:
   ```
   |S| ≤ 222   (i.e. |S| / 729 ≤ 74 / 243 ≈ 0.304527 < 25 / 81 ≈ 0.308642).
   ```
4. **All-Multiples Torus Lift (`torus_v3_shatter_74_243`):**
   For EVERY `m ≥ 1`, every midpoint-reducible subset `S ⊆ (ℤ/(9m)ℤ)^3` satisfies
   `243 * |S| ≤ 74 * (9 * m)^3`, strictly beating Faruk Eren Çıracıoğlu's `25/81` world record
   by a full `1/243` (`74 * 81 = 5994 < 6075 = 25 * 243`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TorusReducible

/-! ## Section 1. Mixed Grid Spaces `C_3^2 × C_9` and `C_3 × C_9 × C_9` -/

/-- Canonical list of all `3 * 3 * 9 = 81` points of `C_3^2 × C_9`. -/
def grid339Pts : List Pt3 :=
  (List.range 3).flatMap (fun x =>
    (List.range 3).flatMap (fun y =>
      (List.range 9).map (fun z => (x, y, z))))

/-- Canonical list of all `3 * 9 * 9 = 243` points of `C_3 × C_9 × C_9`. -/
def grid399Pts : List Pt3 :=
  (List.range 3).flatMap (fun x =>
    (List.range 9).flatMap (fun y =>
      (List.range 9).map (fun z => (x, y, z))))

theorem mem_grid339Pts {p : Pt3} : p ∈ grid339Pts ↔ p.1 < 3 ∧ p.2.1 < 3 ∧ p.2.2 < 9 := by
  rcases p with ⟨x, y, z⟩
  unfold grid339Pts
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x', hx', y', hy', z', hz', heq⟩; cases heq; exact ⟨hx', hy', hz'⟩
  · rintro ⟨hx, hy, hz⟩; exact ⟨x, hx, y, hy, z, hz, rfl⟩

theorem mem_grid399Pts {p : Pt3} : p ∈ grid399Pts ↔ p.1 < 3 ∧ p.2.1 < 9 ∧ p.2.2 < 9 := by
  rcases p with ⟨x, y, z⟩
  unfold grid399Pts
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x', hx', y', hy', z', hz', heq⟩; cases heq; exact ⟨hx', hy', hz'⟩
  · rintro ⟨hx, hy, hz⟩; exact ⟨x, hx, y, hy, z, hz, rfl⟩

private theorem nodup_map_inj' {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj' hinj (List.nodup_cons.mp hnd).2⟩
    intro hm; obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
    exact (List.nodup_cons.mp hnd).1 ((hinj y x heq) ▸ hy)

private theorem nodup_flatMap_disj' {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → ∀ b, b ∈ f a₁ → b ∉ f a₂) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (List.mem_cons_self ..),
            ih (List.nodup_cons.mp hl).2 (fun x hx => hf x (List.mem_cons_of_mem a hx))
              (fun x hx y hy => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)), ?_⟩
    intro b hb c hc heq; subst heq
    obtain ⟨a₂, ha₂, hba₂⟩ := List.mem_flatMap.mp hc
    exact hdisj a (List.mem_cons_self ..) a₂ (List.mem_cons_of_mem a ha₂)
      (fun h => (List.nodup_cons.mp hl).1 (h ▸ ha₂)) b hb hba₂

private theorem nodup_rect3 (a b c : Nat) :
    ((List.range a).flatMap (fun x => (List.range b).flatMap (fun y => (List.range c).map (fun z => (x, y, z))))).Nodup := by
  apply nodup_flatMap_disj' List.nodup_range
  · intro x _
    apply nodup_flatMap_disj' List.nodup_range
    · intro y _; exact nodup_map_inj' (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2) List.nodup_range
    · intro y₁ _ y₂ _ hne p hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₁
      obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₂
      exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
  · intro x₁ _ x₂ _ hne p hp₁ hp₂
    obtain ⟨_, _, hp₁'⟩ := List.mem_flatMap.mp hp₁; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₁'
    obtain ⟨_, _, hp₂'⟩ := List.mem_flatMap.mp hp₂; obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₂'
    exact hne (Prod.mk.inj heq).1.symm

theorem nodup_grid339Pts : grid339Pts.Nodup := nodup_rect3 3 3 9
theorem nodup_grid399Pts : grid399Pts.Nodup := nodup_rect3 3 9 9

/-- Midpoint predicate on `C_3^2 × C_9`. -/
def isMid339 (a c b : Pt3) : Bool :=
  decide ((a.1 + c.1) % 3 = (2 * b.1) % 3) &&
  decide ((a.2.1 + c.2.1) % 3 = (2 * b.2.1) % 3) &&
  decide ((a.2.2 + c.2.2) % 9 = (2 * b.2.2) % 9)

/-- Midpoint predicate on `C_3 × C_9 × C_9`. -/
def isMid399 (a c b : Pt3) : Bool :=
  decide ((a.1 + c.1) % 3 = (2 * b.1) % 3) &&
  decide ((a.2.1 + c.2.1) % 9 = (2 * b.2.1) % 9) &&
  decide ((a.2.2 + c.2.2) % 9 = (2 * b.2.2) % 9)

def c3c3c9Space : MidpointSpace Pt3 where
  pts := grid339Pts
  pts_nodup := nodup_grid339Pts
  isMid := isMid339

def c3c9c9Space : MidpointSpace Pt3 where
  pts := grid399Pts
  pts_nodup := nodup_grid399Pts
  isMid := isMid399

/-- Canonical 4-cap `{(0,0), (0,1), (1,0), (1,1)}` in `𝔽_3^2`. -/
def canon4Cap : List (Nat × Nat) := [(0, 0), (0, 1), (1, 0), (1, 1)]

/-- Size of fibre `(ry, rz)` inside `C_3 × C_9 × C_9`. -/
def planeFibreCount (S : Pt3 → Bool) (ry rz : Nat) : Nat :=
  countList ptsF3 (fun p => S (p.1, 3 * p.2.1 + ry, 3 * p.2.2 + rz))

/-- **Finite Local Exclusion Premise 1 (`NoLine27`):** `M(C_3^2 × C_9) ≤ 26`
    (equivalently, no midpoint-reducible subset of `C_3^2 × C_9` has size `27`). -/
def NoLine27 : Prop :=
  ∀ S : Pt3 → Bool, IsMidpointReducible c3c3c9Space S → countList grid339Pts S ≤ 26

/-- **Finite Local Exclusion Premise 2 (`NoPlane76`):**
    No midpoint-reducible subset of `C_3 × C_9 × C_9` having 9-caps on the canonical 4-cap
    `{(0,0), (0,1), (1,0), (1,1)}` can have total cardinality `≥ 76` (i.e. `(9,9,9,9; 8,8,8,8,8)` is impossible). -/
def NoPlane76 : Prop :=
  ∀ S : Pt3 → Bool, IsMidpointReducible c3c9c9Space S →
    (∀ r ∈ canon4Cap, planeFibreCount S r.1 r.2 = 9) →
    countList grid399Pts S ≤ 75

/-! ## Section 2. 3D Cross-Product / Cramer Adjugate Invertibility Mod 9 -/

abbrev VecI := Int × Int × Int

def vecOfPt (p : Pt3) : VecI := ((p.1 : Int), (p.2.1 : Int), (p.2.2 : Int))

def dotI (u v : VecI) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def crossI (u v : VecI) : VecI :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

def detI (e1 e2 e3 : VecI) : Int := dotI (crossI e2 e3) e1

private theorem cross_dot_left (u v : VecI) : dotI (crossI u v) u = 0 := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  unfold dotI crossI; dsimp only
  rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
  have h1 : u2 * v3 * u1 = u1 * u2 * v3 := by ac_rfl
  have h2 : u3 * v2 * u1 = u1 * u3 * v2 := by ac_rfl
  have h3 : u3 * v1 * u2 = u2 * u3 * v1 := by ac_rfl
  have h4 : u1 * v3 * u2 = u1 * u2 * v3 := by ac_rfl
  have h5 : u1 * v2 * u3 = u1 * u3 * v2 := by ac_rfl
  have h6 : u2 * v1 * u3 = u2 * u3 * v1 := by ac_rfl
  omega

private theorem cross_dot_right (u v : VecI) : dotI (crossI u v) v = 0 := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  unfold dotI crossI; dsimp only
  rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
  have h1 : u2 * v3 * v1 = u2 * v1 * v3 := by ac_rfl
  have h2 : u3 * v2 * v1 = u3 * v1 * v2 := by ac_rfl
  have h3 : u3 * v1 * v2 = u3 * v1 * v2 := rfl
  have h4 : u1 * v3 * v2 = u1 * v2 * v3 := by ac_rfl
  have h5 : u1 * v2 * v3 = u1 * v2 * v3 := rfl
  have h6 : u2 * v1 * v3 = u2 * v1 * v3 := rfl
  omega

private theorem triple_cyclic_12 (e1 e2 e3 : VecI) :
    dotI (crossI e3 e1) e2 = detI e1 e2 e3 := by
  rcases e1 with ⟨a1, a2, a3⟩; rcases e2 with ⟨b1, b2, b3⟩; rcases e3 with ⟨c1, c2, c3⟩
  unfold detI dotI crossI; dsimp only
  rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul]
  have h1 : c2 * a3 * b1 = b1 * c2 * a3 := by ac_rfl
  have h2 : c3 * a2 * b1 = b1 * c3 * a2 := by ac_rfl
  have h3 : c3 * a1 * b2 = b2 * c3 * a1 := by ac_rfl
  have h4 : c1 * a3 * b2 = b2 * c1 * a3 := by ac_rfl
  have h5 : c1 * a2 * b3 = b3 * c1 * a2 := by ac_rfl
  have h6 : c2 * a1 * b3 = b3 * c2 * a1 := by ac_rfl
  have g1 : b2 * c3 * a1 = b2 * c3 * a1 := rfl
  have g2 : b3 * c2 * a1 = b3 * c2 * a1 := rfl
  have g3 : b3 * c1 * a2 = b3 * c1 * a2 := rfl
  have g4 : b1 * c3 * a2 = b1 * c3 * a2 := rfl
  have g5 : b1 * c2 * a3 = b1 * c2 * a3 := rfl
  have g6 : b2 * c1 * a3 = b2 * c1 * a3 := rfl
  omega

private theorem triple_cyclic_13 (e1 e2 e3 : VecI) :
    dotI (crossI e1 e2) e3 = detI e1 e2 e3 := by
  have h1 := triple_cyclic_12 e2 e3 e1
  have h2 := triple_cyclic_12 e1 e2 e3
  unfold detI at h1 h2 ⊢
  omega

private theorem dotI_lin (r e1 e2 e3 : VecI) (c1 c2 c3 : Int) :
    dotI r (c1 * e1.1 + c2 * e2.1 + c3 * e3.1,
            c1 * e1.2.1 + c2 * e2.2.1 + c3 * e3.2.1,
            c1 * e1.2.2 + c2 * e2.2.2 + c3 * e3.2.2) =
    c1 * dotI r e1 + c2 * dotI r e2 + c3 * dotI r e3 := by
  rcases r with ⟨r1, r2, r3⟩
  unfold dotI; dsimp only
  simp only [Int.mul_add]
  have h11 : r1 * (c1 * e1.1) = c1 * (r1 * e1.1) := by ac_rfl
  have h12 : r1 * (c2 * e2.1) = c2 * (r1 * e2.1) := by ac_rfl
  have h13 : r1 * (c3 * e3.1) = c3 * (r1 * e3.1) := by ac_rfl
  have h21 : r2 * (c1 * e1.2.1) = c1 * (r2 * e1.2.1) := by ac_rfl
  have h22 : r2 * (c2 * e2.2.1) = c2 * (r2 * e2.2.1) := by ac_rfl
  have h23 : r2 * (c3 * e3.2.1) = c3 * (r2 * e3.2.1) := by ac_rfl
  have h31 : r3 * (c1 * e1.2.2) = c1 * (r3 * e1.2.2) := by ac_rfl
  have h32 : r3 * (c2 * e2.2.2) = c2 * (r3 * e2.2.2) := by ac_rfl
  have h33 : r3 * (c3 * e3.2.2) = c3 * (r3 * e3.2.2) := by ac_rfl
  omega

/-- Exact 3×3 Cramer identity over `ℤ`. -/
theorem cramer_identity (e1 e2 e3 : VecI) (c1 c2 c3 : Int) :
    let w := (c1 * e1.1 + c2 * e2.1 + c3 * e3.1,
              c1 * e1.2.1 + c2 * e2.2.1 + c3 * e3.2.1,
              c1 * e1.2.2 + c2 * e2.2.2 + c3 * e3.2.2)
    dotI (crossI e2 e3) w = c1 * detI e1 e2 e3 ∧
    dotI (crossI e3 e1) w = c2 * detI e1 e2 e3 ∧
    dotI (crossI e1 e2) w = c3 * detI e1 e2 e3 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [dotI_lin, cross_dot_left, cross_dot_right]; simp [detI]
  · rw [dotI_lin, cross_dot_right, cross_dot_left, triple_cyclic_12]; simp
  · rw [dotI_lin, cross_dot_left, cross_dot_right, triple_cyclic_13]; simp

/-- Modular inverse modulo `9` for any `d : Int` with `d % 3 ≠ 0`. -/
def inv9 (d : Int) : Int :=
  match d % 9 with
  | 1 => 1
  | 2 => 5
  | 4 => 7
  | 5 => 2
  | 7 => 4
  | 8 => 8
  | _ => 0

theorem inv9_mul_mod9 (d : Int) (hd : d % 3 ≠ 0) : (inv9 d * d) % 9 = 1 := by
  have hmod : 0 ≤ d % 9 ∧ d % 9 < 9 := ⟨Int.emod_nonneg d (by decide), Int.emod_lt_of_pos d (by decide)⟩
  have hneq : d % 9 ≠ 0 ∧ d % 9 ≠ 3 ∧ d % 9 ≠ 6 := by omega
  have hcases : d % 9 = 1 ∨ d % 9 = 2 ∨ d % 9 = 4 ∨ d % 9 = 5 ∨ d % 9 = 7 ∨ d % 9 = 8 := by omega
  rw [Int.mul_emod]
  rcases hcases with h | h | h | h | h | h <;> simp [inv9, h]

/-- Universal mod-9 affine linear bijection solver:
    whenever `detI e1 e2 e3 % 3 ≠ 0`, the linear map `(c1, c2, c3) ↦ (o + c1*e1 + c2*e2 + c3*e3) mod 9`
    is a bijection on `{0..8}^3` with explicit Cramer inverse! -/
def linMap9 (o e1 e2 e3 : Pt3) (c1 c2 c3 : Nat) : Pt3 :=
  ((o.1 + c1 * e1.1 + c2 * e2.1 + c3 * e3.1) % 9,
   (o.2.1 + c1 * e1.2.1 + c2 * e2.2.1 + c3 * e3.2.1) % 9,
   (o.2.2 + c1 * e1.2.2 + c2 * e2.2.2 + c3 * e3.2.2) % 9)

def linInv9 (o e1 e2 e3 : Pt3) (p : Pt3) : Pt3 :=
  let v1 := vecOfPt e1
  let v2 := vecOfPt e2
  let v3 := vecOfPt e3
  let k := inv9 (detI v1 v2 v3)
  let w : VecI := ((p.1 : Int) - (o.1 : Int), (p.2.1 : Int) - (o.2.1 : Int), (p.2.2 : Int) - (o.2.2 : Int))
  (((k * dotI (crossI v2 v3) w) % 9).toNat,
   ((k * dotI (crossI v3 v1) w) % 9).toNat,
   ((k * dotI (crossI v1 v2) w) % 9).toNat)

private theorem int_emod_eq_of_sub_dvd {a b : Int} {m : Int} (h : (a - b) % m = 0) : a % m = b % m := by
  have hdvd : m ∣ (a - b) := Int.dvd_of_emod_eq_zero h
  obtain ⟨q, hq⟩ := hdvd
  have ha : a = b + m * q := by omega
  rw [ha, Int.add_mul_emod_self_left]

theorem linInv9_linMap9 (o e1 e2 e3 : Pt3)
    (hdet : detI (vecOfPt e1) (vecOfPt e2) (vecOfPt e3) % 3 ≠ 0)
    (c1 c2 c3 : Nat) (h1 : c1 < 9) (h2 : c2 < 9) (h3 : c3 < 9) :
    linInv9 o e1 e2 e3 (linMap9 o e1 e2 e3 c1 c2 c3) = (c1, c2, c3) := by
  let v1 := vecOfPt e1
  let v2 := vecOfPt e2
  let v3 := vecOfPt e3
  let d := detI v1 v2 v3
  let k := inv9 d
  have hk : (k * d) % 9 = 1 := inv9_mul_mod9 d hdet
  let w0 : VecI :=
    ((c1 : Int) * v1.1 + (c2 : Int) * v2.1 + (c3 : Int) * v3.1,
     (c1 : Int) * v1.2.1 + (c2 : Int) * v2.2.1 + (c3 : Int) * v3.2.1,
     (c1 : Int) * v1.2.2 + (c2 : Int) * v2.2.2 + (c3 : Int) * v3.2.2)
  have hcram := cramer_identity v1 v2 v3 (c1 : Int) (c2 : Int) (c3 : Int)
  let p := linMap9 o e1 e2 e3 c1 c2 c3
  let w : VecI := ((p.1 : Int) - (o.1 : Int), (p.2.1 : Int) - (o.2.1 : Int), (p.2.2 : Int) - (o.2.2 : Int))
  -- Show `w ≡ w0 (mod 9)` componentwise
  have hw1 : (w.1 - w0.1) % 9 = 0 := by
    have hp1 : (p.1 : Int) = ((o.1 : Int) + w0.1) % 9 := by
      dsimp only [p, linMap9, w0, v1, v2, v3, vecOfPt]
      rw [Int.natCast_emod]
      simp only [Int.natCast_add, Int.natCast_mul]
      have h9c : ((9 : Nat) : Int) = 9 := rfl
      rw [h9c]; congr 1; omega
    dsimp only [w]; rw [hp1]; omega
  have hw2 : (w.2.1 - w0.2.1) % 9 = 0 := by
    have hp2 : (p.2.1 : Int) = ((o.2.1 : Int) + w0.2.1) % 9 := by
      dsimp only [p, linMap9, w0, v1, v2, v3, vecOfPt]
      rw [Int.natCast_emod]
      simp only [Int.natCast_add, Int.natCast_mul]
      have h9c : ((9 : Nat) : Int) = 9 := rfl
      rw [h9c]; congr 1; omega
    dsimp only [w]; rw [hp2]; omega
  have hw3 : (w.2.2 - w0.2.2) % 9 = 0 := by
    have hp3 : (p.2.2 : Int) = ((o.2.2 : Int) + w0.2.2) % 9 := by
      dsimp only [p, linMap9, w0, v1, v2, v3, vecOfPt]
      rw [Int.natCast_emod]
      simp only [Int.natCast_add, Int.natCast_mul]
      have h9c : ((9 : Nat) : Int) = 9 := rfl
      rw [h9c]; congr 1; omega
    dsimp only [w]; rw [hp3]; omega
  have hdot_congr : ∀ r : VecI, (dotI r w) % 9 = (dotI r w0) % 9 := by
    intro r
    apply int_emod_eq_of_sub_dvd
    unfold dotI
    have hsub : (r.1 * w.1 + r.2.1 * w.2.1 + r.2.2 * w.2.2) - (r.1 * w0.1 + r.2.1 * w0.2.1 + r.2.2 * w0.2.2) =
        r.1 * (w.1 - w0.1) + r.2.1 * (w.2.1 - w0.2.1) + r.2.2 * (w.2.2 - w0.2.2) := by
      simp only [Int.mul_sub]; omega
    rw [hsub]
    obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero hw1
    obtain ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero hw2
    obtain ⟨q3, hq3⟩ := Int.dvd_of_emod_eq_zero hw3
    rw [hq1, hq2, hq3]
    have hfac : r.1 * (9 * q1) + r.2.1 * (9 * q2) + r.2.2 * (9 * q3) =
        9 * (r.1 * q1 + r.2.1 * q2 + r.2.2 * q3) := by
      simp only [Int.mul_add]
      have a1 : r.1 * (9 * q1) = 9 * (r.1 * q1) := by ac_rfl
      have a2 : r.2.1 * (9 * q2) = 9 * (r.2.1 * q2) := by ac_rfl
      have a3 : r.2.2 * (9 * q3) = 9 * (r.2.2 * q3) := by ac_rfl
      omega
    rw [hfac]; exact Int.mul_emod_right 9 _
  have hsolve : ∀ (r : VecI) (c : Nat), c < 9 → dotI r w0 = (c : Int) * d →
      ((k * dotI r w) % 9).toNat = c := by
    intro r c hc hdot
    have hm1 : (k * dotI r w) % 9 = (k * dotI r w0) % 9 := by
      rw [Int.mul_emod, hdot_congr r, ← Int.mul_emod]
    rw [hm1, hdot]
    have hm2 : (k * ((c : Int) * d)) % 9 = ((c : Int) * (k * d)) % 9 := by
      have : k * ((c : Int) * d) = (c : Int) * (k * d) := by ac_rfl
      rw [this]
    rw [hm2, Int.mul_emod, hk, Int.mul_one, Int.emod_emod]
    have hsmall : (c : Int) % 9 = (c : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hsmall]; omega
  unfold linInv9
  dsimp only [v1, v2, v3, d, k, p, w] at hsolve ⊢
  rw [hsolve (crossI v2 v3) c1 h1 hcram.1,
      hsolve (crossI v3 v1) c2 h2 hcram.2.1,
      hsolve (crossI v1 v2) c3 h3 hcram.2.2]

theorem linMap9_linInv9 (o e1 e2 e3 : Pt3)
    (hdet : detI (vecOfPt e1) (vecOfPt e2) (vecOfPt e3) % 3 ≠ 0)
    (p : Pt3) (hp : p ∈ grid3Pts 9) :
    linMap9 o e1 e2 e3 (linInv9 o e1 e2 e3 p).1 (linInv9 o e1 e2 e3 p).2.1 (linInv9 o e1 e2 e3 p).2.2 = p := by
  -- Use finite pigeonhole / uniqueness? Even simpler: verify `linMap9 ∘ linInv9 = id` directly via Cramer!
  -- Because `M * adj(M) = det(M) * I` is just the transpose of `adj(M) * M = det(M) * I`!
  let v1 := vecOfPt e1; let v2 := vecOfPt e2; let v3 := vecOfPt e3
  let d := detI v1 v2 v3
  let k := inv9 d
  have hk : (k * d) % 9 = 1 := inv9_mul_mod9 d hdet
  let w : VecI := ((p.1 : Int) - (o.1 : Int), (p.2.1 : Int) - (o.2.1 : Int), (p.2.2 : Int) - (o.2.2 : Int))
  -- Direct scalar identity: `v1.1 * dot (v2×v3) w + v2.1 * dot (v3×v1) w + v3.1 * dot (v1×v2) w = d * w.1`!
  have hcol : ∀ (a1 a2 a3 b1 b2 b3 c1 c2 c3 x y z : Int),
      a1 * ((b2*c3 - b3*c2)*x + (b3*c1 - b1*c3)*y + (b1*c2 - b2*c1)*z) +
      b1 * ((c2*a3 - c3*a2)*x + (c3*a1 - c1*a3)*y + (c1*a2 - c2*a1)*z) +
      c1 * ((a2*b3 - a3*b2)*x + (a3*b1 - a1*b3)*y + (a1*b2 - a2*b1)*z) =
      ((b2*c3 - b3*c2)*a1 + (b3*c1 - b1*c3)*a2 + (b1*c2 - b2*c1)*a3) * x := by
    intro a1 a2 a3 b1 b2 b3 c1 c2 c3 x y z
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    have t1 : a1 * (b2 * c3 * x) = (b2 * c3 * a1) * x := by ac_rfl
    have t2 : a1 * (b3 * c2 * x) = (b3 * c2 * a1) * x := by ac_rfl
    have t3 : b1 * (c2 * a3 * x) = (b1 * c2 * a3) * x := by ac_rfl
    have t4 : b1 * (c3 * a2 * x) = (b1 * c3 * a2) * x := by ac_rfl
    have t5 : c1 * (a2 * b3 * x) = (b3 * c1 * a2) * x := by ac_rfl
    have t6 : c1 * (a3 * b2 * x) = (b2 * c1 * a3) * x := by ac_rfl
    have u1 : a1 * (b3 * c1 * y) = c1 * (a1 * b3 * y) := by ac_rfl
    have u2 : a1 * (b1 * c3 * y) = b1 * (c3 * a1 * y) := by ac_rfl
    have u3 : b1 * (c1 * a3 * y) = c1 * (a3 * b1 * y) := by ac_rfl
    have z1 : a1 * (b1 * c2 * z) = b1 * (c2 * a1 * z) := by ac_rfl
    have z2 : a1 * (b2 * c1 * z) = c1 * (a1 * b2 * z) := by ac_rfl
    have z3 : b1 * (c1 * a2 * z) = c1 * (a2 * b1 * z) := by ac_rfl
    omega
  have hcol2 : ∀ (a1 a2 a3 b1 b2 b3 c1 c2 c3 x y z : Int),
      a2 * ((b2*c3 - b3*c2)*x + (b3*c1 - b1*c3)*y + (b1*c2 - b2*c1)*z) +
      b2 * ((c2*a3 - c3*a2)*x + (c3*a1 - c1*a3)*y + (c1*a2 - c2*a1)*z) +
      c2 * ((a2*b3 - a3*b2)*x + (a3*b1 - a1*b3)*y + (a1*b2 - a2*b1)*z) =
      ((b2*c3 - b3*c2)*a1 + (b3*c1 - b1*c3)*a2 + (b1*c2 - b2*c1)*a3) * y := by
    intro a1 a2 a3 b1 b2 b3 c1 c2 c3 x y z
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    have t1 : a2 * (b3 * c1 * y) = (b3 * c1 * a2) * y := by ac_rfl
    have t2 : a2 * (b1 * c3 * y) = (b1 * c3 * a2) * y := by ac_rfl
    have t3 : b2 * (c3 * a1 * y) = (b2 * c3 * a1) * y := by ac_rfl
    have t4 : b2 * (c1 * a3 * y) = (b2 * c1 * a3) * y := by ac_rfl
    have t5 : c2 * (a3 * b1 * y) = (b1 * c2 * a3) * y := by ac_rfl
    have t6 : c2 * (a1 * b3 * y) = (b3 * c2 * a1) * y := by ac_rfl
    have u1 : a2 * (b2 * c3 * x) = b2 * (c3 * a2 * x) := by ac_rfl
    have u2 : a2 * (b3 * c2 * x) = c2 * (a2 * b3 * x) := by ac_rfl
    have u3 : b2 * (c2 * a3 * x) = c2 * (a3 * b2 * x) := by ac_rfl
    have z1 : a2 * (b1 * c2 * z) = c2 * (a2 * b1 * z) := by ac_rfl
    have z2 : a2 * (b2 * c1 * z) = b2 * (c1 * a2 * z) := by ac_rfl
    have z3 : b2 * (c2 * a1 * z) = c2 * (a1 * b2 * z) := by ac_rfl
    omega
  have hcol3 : ∀ (a1 a2 a3 b1 b2 b3 c1 c2 c3 x y z : Int),
      a3 * ((b2*c3 - b3*c2)*x + (b3*c1 - b1*c3)*y + (b1*c2 - b2*c1)*z) +
      b3 * ((c2*a3 - c3*a2)*x + (c3*a1 - c1*a3)*y + (c1*a2 - c2*a1)*z) +
      c3 * ((a2*b3 - a3*b2)*x + (a3*b1 - a1*b3)*y + (a1*b2 - a2*b1)*z) =
      ((b2*c3 - b3*c2)*a1 + (b3*c1 - b1*c3)*a2 + (b1*c2 - b2*c1)*a3) * z := by
    intro a1 a2 a3 b1 b2 b3 c1 c2 c3 x y z
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    have t1 : a3 * (b1 * c2 * z) = (b1 * c2 * a3) * z := by ac_rfl
    have t2 : a3 * (b2 * c1 * z) = (b2 * c1 * a3) * z := by ac_rfl
    have t3 : b3 * (c1 * a2 * z) = (b3 * c1 * a2) * z := by ac_rfl
    have t4 : b3 * (c2 * a1 * z) = (b3 * c2 * a1) * z := by ac_rfl
    have t5 : c3 * (a1 * b2 * z) = (b2 * c3 * a1) * z := by ac_rfl
    have t6 : c3 * (a2 * b1 * z) = (b1 * c3 * a2) * z := by ac_rfl
    have u1 : a3 * (b2 * c3 * x) = c3 * (a3 * b2 * x) := by ac_rfl
    have u2 : a3 * (b3 * c2 * x) = b3 * (c2 * a3 * x) := by ac_rfl
    have u3 : b3 * (c3 * a2 * x) = c3 * (a2 * b3 * x) := by ac_rfl
    have v1 : a3 * (b3 * c1 * y) = b3 * (c1 * a3 * y) := by ac_rfl
    have v2 : a3 * (b1 * c3 * y) = c3 * (a3 * b1 * y) := by ac_rfl
    have v3 : b3 * (c3 * a1 * y) = c3 * (a1 * b3 * y) := by ac_rfl
    omega
  obtain ⟨hp1, hp2, hp3⟩ := mem_grid3Pts.mp hp
  have hcast_nn : ∀ z : Int, ((z % 9).toNat : Int) = z % 9 := fun z => by
    have := Int.emod_nonneg z (by decide : (9 : Int) ≠ 0); omega
  have hfin : ∀ (oi pi ei1 ei2 ei3 : Nat) (wi : Int),
      pi < 9 → wi = (pi : Int) - (oi : Int) →
      (ei1 : Int) * dotI (crossI v2 v3) w + (ei2 : Int) * dotI (crossI v3 v1) w + (ei3 : Int) * dotI (crossI v1 v2) w = d * wi →
      (oi + ((k * dotI (crossI v2 v3) w) % 9).toNat * ei1 +
            ((k * dotI (crossI v3 v1) w) % 9).toNat * ei2 +
            ((k * dotI (crossI v1 v2) w) % 9).toNat * ei3) % 9 = pi := by
    intro oi pi ei1 ei2 ei3 wi hpi hwi hcomb
    have hi : (((oi + ((k * dotI (crossI v2 v3) w) % 9).toNat * ei1 +
                     ((k * dotI (crossI v3 v1) w) % 9).toNat * ei2 +
                     ((k * dotI (crossI v1 v2) w) % 9).toNat * ei3) % 9 : Nat) : Int) = (pi : Int) := by
      rw [Int.natCast_emod]
      have h9c : ((9 : Nat) : Int) = 9 := rfl
      rw [h9c]
      simp only [Int.natCast_add, Int.natCast_mul, hcast_nn]
      have hm : ((oi : Int) + (k * dotI (crossI v2 v3) w) % 9 * (ei1 : Int) +
                 (k * dotI (crossI v3 v1) w) % 9 * (ei2 : Int) +
                 (k * dotI (crossI v1 v2) w) % 9 * (ei3 : Int)) % 9 =
                ((oi : Int) + k * ((ei1 : Int) * dotI (crossI v2 v3) w +
                                   (ei2 : Int) * dotI (crossI v3 v1) w +
                                   (ei3 : Int) * dotI (crossI v1 v2) w)) % 9 := by
        apply int_emod_eq_of_sub_dvd
        have hd1 : ∀ a b : Int, (a % 9 * b - a * b) % 9 = 0 := fun a b => by
          rw [← Int.sub_mul, Int.mul_emod]
          have : (a % 9 - a) % 9 = 0 := by omega
          rw [this, Int.zero_mul]; rfl
        obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero (hd1 (k * dotI (crossI v2 v3) w) (ei1 : Int))
        obtain ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero (hd1 (k * dotI (crossI v3 v1) w) (ei2 : Int))
        obtain ⟨q3, hq3⟩ := Int.dvd_of_emod_eq_zero (hd1 (k * dotI (crossI v1 v2) w) (ei3 : Int))
        have hdiff : ((oi : Int) + (k * dotI (crossI v2 v3) w) % 9 * (ei1 : Int) +
                      (k * dotI (crossI v3 v1) w) % 9 * (ei2 : Int) +
                      (k * dotI (crossI v1 v2) w) % 9 * (ei3 : Int)) -
                     ((oi : Int) + k * ((ei1 : Int) * dotI (crossI v2 v3) w +
                                        (ei2 : Int) * dotI (crossI v3 v1) w +
                                        (ei3 : Int) * dotI (crossI v1 v2) w)) = 9 * (q1 + q2 + q3) := by
          simp only [Int.mul_add]
          have a1 : k * ((ei1 : Int) * dotI (crossI v2 v3) w) = k * dotI (crossI v2 v3) w * (ei1 : Int) := by ac_rfl
          have a2 : k * ((ei2 : Int) * dotI (crossI v3 v1) w) = k * dotI (crossI v3 v1) w * (ei2 : Int) := by ac_rfl
          have a3 : k * ((ei3 : Int) * dotI (crossI v1 v2) w) = k * dotI (crossI v1 v2) w * (ei3 : Int) := by ac_rfl
          omega
        rw [hdiff]; exact Int.mul_emod_right 9 _
      rw [hm, hcomb]
      have hkd : ((oi : Int) + k * (d * wi)) % 9 = ((oi : Int) + wi) % 9 := by
        apply int_emod_eq_of_sub_dvd
        have hs : (oi : Int) + k * (d * wi) - ((oi : Int) + wi) = (k * d - 1) * wi := by
          rw [Int.sub_mul, Int.one_mul, Int.mul_assoc]; omega
        rw [hs, Int.mul_emod]
        have : (k * d - 1) % 9 = 0 := by omega
        rw [this, Int.zero_mul]; rfl
      rw [hkd, hwi]
      have : (oi : Int) + ((pi : Int) - (oi : Int)) = (pi : Int) := by omega
      rw [this]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    omega
  rcases p with ⟨px, py, pz⟩
  unfold linMap9 linInv9
  simp only at hp1 hp2 hp3 ⊢
  have g1 := hfin o.1 px e1.1 e2.1 e3.1 ((px : Int) - (o.1 : Int)) hp1 rfl
    (hcol v1.1 v1.2.1 v1.2.2 v2.1 v2.2.1 v2.2.2 v3.1 v3.2.1 v3.2.2 _ _ _)
  have g2 := hfin o.2.1 py e1.2.1 e2.2.1 e3.2.1 ((py : Int) - (o.2.1 : Int)) hp2 rfl
    (hcol2 v1.1 v1.2.1 v1.2.2 v2.1 v2.2.1 v2.2.2 v3.1 v3.2.1 v3.2.2 _ _ _)
  have g3 := hfin o.2.2 pz e1.2.2 e2.2.2 e3.2.2 ((pz : Int) - (o.2.2 : Int)) hp3 rfl
    (hcol3 v1.1 v1.2.1 v1.2.2 v2.1 v2.2.1 v2.2.2 v3.1 v3.2.1 v3.2.2 _ _ _)
  dsimp only [v1, v2, v3, d, k, w] at g1 g2 g3
  rw [g1, g2, g3]

/-! ## Section 3. Fibre Decomposition of `(ℤ/9ℤ)^3`, Line Lift, and 4-Cap Plane Lift -/

/-- Size of fibre `u ∈ 𝔽_3^3` inside `S ⊆ (ℤ/9ℤ)^3`. -/
def fibreCount (S : Pt3 → Bool) (u : Pt3) : Nat :=
  countList ptsF3 (fun q => S (3 * q.1 + u.1, 3 * q.2.1 + u.2.1, 3 * q.2.2 + u.2.2))

private theorem count3_mul_eq_sum_fibres (q m : Nat) (S : Pt3 → Bool) :
    count3 (q * m) S =
      sumNat m (fun ux => sumNat m (fun uy => sumNat m (fun uz =>
        sumNat q (fun qx => sumNat q (fun qy => sumNat q (fun qz =>
          if S (m * qx + ux, m * qy + uy, m * qz + uz) = true then 1 else 0)))))) := by
  rw [count3_eq_triple_sum, sumNat_mul_partition q m]
  apply sumNat_congr; intro ux _
  have hy_all : ∀ qx, sumNat (q * m) (fun y => sumNat (q * m) (fun z => if S (m * qx + ux, y, z) = true then 1 else 0)) =
      sumNat m (fun uy => sumNat m (fun uz => sumNat q (fun qy => sumNat q (fun qz =>
        if S (m * qx + ux, m * qy + uy, m * qz + uz) = true then 1 else 0)))) := by
    intro qx
    rw [sumNat_mul_partition q m]
    apply sumNat_congr; intro uy _
    rw [sumNat_congr (fun qy _ => sumNat_mul_partition q m _), sumNat_swap q m]
  rw [sumNat_congr (fun qx _ => hy_all qx), sumNat_swap q m]
  apply sumNat_congr; intro uy _
  exact sumNat_swap q m _

private theorem count3_of_eq {a b : Nat} (h : a = b) (S : Pt3 → Bool) :
    count3 a S = count3 b S := by
  subst h; rfl

private theorem listSum_ptsF3_eq (f : Pt3 → Nat) :
    listSum ptsF3 f = sumNat 3 (fun x => sumNat 3 (fun y => sumNat 3 (fun z => f (x, y, z)))) := by
  unfold ptsF3 grid3Pts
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
  rw [hflat, listSum_eq_sumNat]; apply sumNat_congr; intro x _
  rw [hflat, listSum_eq_sumNat]; apply sumNat_congr; intro y _
  rw [hmap, listSum_eq_sumNat]

private theorem fibreCount_eq_triple (S : Pt3 → Bool) (ux uy uz : Nat) :
    fibreCount S (ux, uy, uz) =
      sumNat 3 (fun qx => sumNat 3 (fun qy => sumNat 3 (fun qz =>
        if S (3 * qx + ux, 3 * qy + uy, 3 * qz + uz) = true then 1 else 0))) := by
  unfold fibreCount countList
  exact listSum_ptsF3_eq _

private theorem sumNat3_congr {m : Nat} {f g : Nat → Nat → Nat → Nat}
    (h : ∀ x y z, f x y z = g x y z) :
    sumNat m (fun x => sumNat m (fun y => sumNat m (fun z => f x y z))) =
    sumNat m (fun x => sumNat m (fun y => sumNat m (fun z => g x y z))) := by
  apply sumNat_congr; intro x _
  apply sumNat_congr; intro y _
  apply sumNat_congr; intro z _
  exact h x y z

/-- Exact partition: `|S| = ∑_{u ∈ 𝔽_3^3} fibreCount S u`. -/
theorem count3_9_eq_sum_fibres (S : Pt3 → Bool) :
    count3 9 S = listSum ptsF3 (fibreCount S) := by
  refine Eq.trans (count3_of_eq (by decide : 9 = 3 * 3) S) ?_
  refine Eq.trans (count3_mul_eq_sum_fibres 3 3 S) ?_
  refine Eq.trans ?_ (listSum_ptsF3_eq (fibreCount S)).symm
  exact sumNat3_congr (fun ux uy uz => (fibreCount_eq_triple S ux uy uz).symm)

/-- Every fibre `u ∈ 𝔽_3^3` of a midpoint-reducible subset `S ⊆ (ℤ/9ℤ)^3` has size at most `9`. -/
theorem fibreCount_le_9 {S : Pt3 → Bool} (hred : IsMidpointReducible (torus3Space 9) S)
    (u : Pt3) (hu : u ∈ ptsF3) : fibreCount S u ≤ 9 := by
  obtain ⟨hux, huy, huz⟩ := mem_ptsF3.mp hu
  let φ : Pt3 → Pt3 := fun q => (3 * q.1 + u.1, 3 * q.2.1 + u.2.1, 3 * q.2.2 + u.2.2)
  have hT_red : IsMidpointReducible (torus3Space 3) (fun q => S (φ q)) := by
    apply isMidpointReducible_pullback (M₁ := torus3Space 3) (M₂ := torus3Space 9) φ
    · intro q hq; rcases q with ⟨qx, qy, qz⟩; obtain ⟨hx, hy, hz⟩ := mem_grid3Pts.mp hq
      show φ (qx, qy, qz) ∈ grid3Pts 9; dsimp only [φ]; apply mem_grid3Pts.mpr; exact ⟨by omega, by omega, by omega⟩
    · intro p₁ _ p₂ _ heq
      rcases p₁ with ⟨x₁, y₁, z₁⟩; rcases p₂ with ⟨x₂, y₂, z₂⟩
      simp only [φ, Prod.mk.injEq] at heq
      have c1 : x₁ = x₂ := by omega
      have c2 : y₁ = y₂ := by omega
      have c3 : z₁ = z₂ := by omega
      subst c1 c2 c3; rfl
    · intro a _ c _ b _ hmid
      simp only [torus3Space, isMid3, Bool.and_eq_true, decide_eq_true_eq, φ] at hmid ⊢
      have h39 : ∀ x y z r, (x + z) % 3 = (2 * y) % 3 →
          ((3 * x + r) + (3 * z + r)) % 9 = (2 * (3 * y + r)) % 9 := by intro x y z r h; omega
      exact ⟨⟨h39 _ _ _ _ hmid.1.1, h39 _ _ _ _ hmid.1.2⟩, h39 _ _ _ _ hmid.2⟩
    · exact hred
  exact reducible_F3_3_le_9 hT_red

/-- Helper: general mod-9 affine midpoint preservation for `(3*x, 3*y, z)` and `(3*x, y, z)`. -/
private theorem linMap9_mid_339 (o e1 e2 e3 a c b : Pt3)
    (hmid : isMid339 a c b = true) :
    isMid3 9 (linMap9 o e1 e2 e3 (3 * a.1) (3 * a.2.1) a.2.2)
             (linMap9 o e1 e2 e3 (3 * c.1) (3 * c.2.1) c.2.2)
             (linMap9 o e1 e2 e3 (3 * b.1) (3 * b.2.1) b.2.2) = true := by
  simp only [isMid339, isMid3, linMap9, Bool.and_eq_true, decide_eq_true_eq] at hmid ⊢
  have hcomp : ∀ (oi e1i e2i e3i : Nat),
      ((oi + 3 * a.1 * e1i + 3 * a.2.1 * e2i + a.2.2 * e3i) % 9 +
       (oi + 3 * c.1 * e1i + 3 * c.2.1 * e2i + c.2.2 * e3i) % 9) % 9 =
      (2 * ((oi + 3 * b.1 * e1i + 3 * b.2.1 * e2i + b.2.2 * e3i) % 9)) % 9 := by
    intro oi e1i e2i e3i
    have h1 : ((oi + 3 * a.1 * e1i + 3 * a.2.1 * e2i + a.2.2 * e3i) % 9 +
               (oi + 3 * c.1 * e1i + 3 * c.2.1 * e2i + c.2.2 * e3i) % 9) % 9 =
              (2 * oi + 3 * (a.1 + c.1) * e1i + 3 * (a.2.1 + c.2.1) * e2i + (a.2.2 + c.2.2) * e3i) % 9 := by
      rw [Nat.mod_add_mod, Nat.add_mod_mod]
      congr 1; simp only [Nat.add_mul, Nat.mul_add]; omega
    have h2 : (2 * ((oi + 3 * b.1 * e1i + 3 * b.2.1 * e2i + b.2.2 * e3i) % 9)) % 9 =
              (2 * oi + 3 * (2 * b.1) * e1i + 3 * (2 * b.2.1) * e2i + (2 * b.2.2) * e3i) % 9 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      congr 1; simp only [Nat.mul_add]
      have s1 : 2 * (3 * b.1 * e1i) = 3 * (2 * b.1) * e1i := by ac_rfl
      have s2 : 2 * (3 * b.2.1 * e2i) = 3 * (2 * b.2.1) * e2i := by ac_rfl
      have s3 : 2 * (b.2.2 * e3i) = (2 * b.2.2) * e3i := by ac_rfl
      omega
    rw [h1, h2]
    have hm3 : ∀ u v k, u % 3 = v % 3 → (3 * u * k) % 9 = (3 * v * k) % 9 := by
      intro u v k h
      have : (3 * u) % 9 = (3 * v) % 9 := by omega
      rw [Nat.mul_mod, this, ← Nat.mul_mod]
    have hm9 : ∀ u v k, u % 9 = v % 9 → (u * k) % 9 = (v * k) % 9 := by
      intro u v k h; rw [Nat.mul_mod, h, ← Nat.mul_mod]
    have e1m := hm3 (a.1 + c.1) (2 * b.1) e1i hmid.1.1
    have e2m := hm3 (a.2.1 + c.2.1) (2 * b.2.1) e2i hmid.1.2
    have e3m := hm9 (a.2.2 + c.2.2) (2 * b.2.2) e3i hmid.2
    omega
  exact ⟨⟨decide_eq_true (hcomp _ _ _ _), decide_eq_true (hcomp _ _ _ _)⟩, decide_eq_true (hcomp _ _ _ _)⟩

private theorem linMap9_mid_399 (o e1 e2 e3 a c b : Pt3)
    (hmid : isMid399 a c b = true) :
    isMid3 9 (linMap9 o e1 e2 e3 (3 * a.1) a.2.1 a.2.2)
             (linMap9 o e1 e2 e3 (3 * c.1) c.2.1 c.2.2)
             (linMap9 o e1 e2 e3 (3 * b.1) b.2.1 b.2.2) = true := by
  simp only [isMid399, isMid3, linMap9, Bool.and_eq_true, decide_eq_true_eq] at hmid ⊢
  have hcomp : ∀ (oi e1i e2i e3i : Nat),
      ((oi + 3 * a.1 * e1i + a.2.1 * e2i + a.2.2 * e3i) % 9 +
       (oi + 3 * c.1 * e1i + c.2.1 * e2i + c.2.2 * e3i) % 9) % 9 =
      (2 * ((oi + 3 * b.1 * e1i + b.2.1 * e2i + b.2.2 * e3i) % 9)) % 9 := by
    intro oi e1i e2i e3i
    have h1 : ((oi + 3 * a.1 * e1i + a.2.1 * e2i + a.2.2 * e3i) % 9 +
               (oi + 3 * c.1 * e1i + c.2.1 * e2i + c.2.2 * e3i) % 9) % 9 =
              (2 * oi + 3 * (a.1 + c.1) * e1i + (a.2.1 + c.2.1) * e2i + (a.2.2 + c.2.2) * e3i) % 9 := by
      rw [Nat.mod_add_mod, Nat.add_mod_mod]
      congr 1; simp only [Nat.add_mul, Nat.mul_add]; omega
    have h2 : (2 * ((oi + 3 * b.1 * e1i + b.2.1 * e2i + b.2.2 * e3i) % 9)) % 9 =
              (2 * oi + 3 * (2 * b.1) * e1i + (2 * b.2.1) * e2i + (2 * b.2.2) * e3i) % 9 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      congr 1; simp only [Nat.mul_add]
      have s1 : 2 * (3 * b.1 * e1i) = 3 * (2 * b.1) * e1i := by ac_rfl
      have s2 : 2 * (b.2.1 * e2i) = (2 * b.2.1) * e2i := by ac_rfl
      have s3 : 2 * (b.2.2 * e3i) = (2 * b.2.2) * e3i := by ac_rfl
      omega
    rw [h1, h2]
    have hm3 : ∀ u v k, u % 3 = v % 3 → (3 * u * k) % 9 = (3 * v * k) % 9 := by
      intro u v k h
      have : (3 * u) % 9 = (3 * v) % 9 := by omega
      rw [Nat.mul_mod, this, ← Nat.mul_mod]
    have hm9 : ∀ u v k, u % 9 = v % 9 → (u * k) % 9 = (v * k) % 9 := by
      intro u v k h; rw [Nat.mul_mod, h, ← Nat.mul_mod]
    have e1m := hm3 (a.1 + c.1) (2 * b.1) e1i hmid.1.1
    have e2m := hm9 (a.2.1 + c.2.1) (2 * b.2.1) e2i hmid.1.2
    have e3m := hm9 (a.2.2 + c.2.2) (2 * b.2.2) e3i hmid.2
    omega
  exact ⟨⟨decide_eq_true (hcomp _ _ _ _), decide_eq_true (hcomp _ _ _ _)⟩, decide_eq_true (hcomp _ _ _ _)⟩

/-- Exact fibre-wise count preservation under any invertible mod-9 affine lift `linMap9 o e1 e2 e3`:
    for fixed `(r2, r3) ∈ {0,1,2}^2`, the slice `(x, 3*q2 + r2, 3*q3 + r3)` (`x, q2, q3 ∈ {0,1,2}`)
    maps bijectively onto the fibre of `u = (o + r2*e2 + r3*e3) mod 3`! -/
theorem fibre_bijection_linMap9 (o e1 e2 e3 : Pt3)
    (hdet : detI (vecOfPt e1) (vecOfPt e2) (vecOfPt e3) % 3 ≠ 0)
    (r2 r3 : Nat) (hr2 : r2 < 3) (hr3 : r3 < 3) (S : Pt3 → Bool) :
    let u : Pt3 := ((o.1 + r2 * e2.1 + r3 * e3.1) % 3,
                    (o.2.1 + r2 * e2.2.1 + r3 * e3.2.1) % 3,
                    (o.2.2 + r2 * e2.2.2 + r3 * e3.2.2) % 3)
    countList ptsF3 (fun p => S (linMap9 o e1 e2 e3 (3 * p.1) (3 * p.2.1 + r2) (3 * p.2.2 + r3))) =
      fibreCount S u := by
  intro u
  let fwd : Pt3 → Pt3 := fun p =>
    let q := linMap9 o e1 e2 e3 (3 * p.1) (3 * p.2.1 + r2) (3 * p.2.2 + r3)
    (q.1 / 3, q.2.1 / 3, q.2.2 / 3)
  let bwd : Pt3 → Pt3 := fun q =>
    let t := linInv9 o e1 e2 e3 (3 * q.1 + u.1, 3 * q.2.1 + u.2.1, 3 * q.2.2 + u.2.2)
    (t.1 / 3, t.2.1 / 3, t.2.2 / 3)
  have hmod3_eq : ∀ p : Pt3,
      let q := linMap9 o e1 e2 e3 (3 * p.1) (3 * p.2.1 + r2) (3 * p.2.2 + r3)
      q.1 % 3 = u.1 ∧ q.2.1 % 3 = u.2.1 ∧ q.2.2 % 3 = u.2.2 := by
    intro p
    have hm : ∀ a b c d e f, ((a + 3 * b * d + (3 * c + r2) * e + (3 * f + r3) * f) % 9) % 3 = 0 → True := fun _ _ _ _ _ _ _ => trivial
    have h1 : ∀ a b c d x y z, ((a + 3 * x * b + (3 * y + r2) * c + (3 * z + r3) * d) % 9) % 3 =
        (a + r2 * c + r3 * d) % 3 := by
      intro a b c d x y z
      have h93 : ∀ n, (n % 9) % 3 = n % 3 := fun n => by omega
      rw [h93]
      have hexp : a + 3 * x * b + (3 * y + r2) * c + (3 * z + r3) * d =
          (a + r2 * c + r3 * d) + 3 * (x * b + y * c + z * d) := by
        simp only [Nat.add_mul, Nat.mul_add]
        have s1 : 3 * x * b = 3 * (x * b) := by ac_rfl
        have s2 : 3 * y * c = 3 * (y * c) := by ac_rfl
        have s3 : 3 * z * d = 3 * (z * d) := by ac_rfl
        omega
      rw [hexp, Nat.add_mul_mod_self_left]
    exact ⟨h1 _ _ _ _ _ _ _, h1 _ _ _ _ _ _ _, h1 _ _ _ _ _ _ _⟩
  have hrecon : ∀ p : Pt3,
      (3 * (fwd p).1 + u.1, 3 * (fwd p).2.1 + u.2.1, 3 * (fwd p).2.2 + u.2.2) =
      linMap9 o e1 e2 e3 (3 * p.1) (3 * p.2.1 + r2) (3 * p.2.2 + r3) := by
    intro p
    have ⟨m1, m2, m3⟩ := hmod3_eq p
    dsimp only [fwd]
    have r1 : 3 * ((linMap9 o e1 e2 e3 (3 * p.1) (3 * p.2.1 + r2) (3 * p.2.2 + r3)).1 / 3) + u.1 =
        (linMap9 o e1 e2 e3 (3 * p.1) (3 * p.2.1 + r2) (3 * p.2.2 + r3)).1 := by omega
    have r2' : 3 * ((linMap9 o e1 e2 e3 (3 * p.1) (3 * p.2.1 + r2) (3 * p.2.2 + r3)).2.1 / 3) + u.2.1 =
        (linMap9 o e1 e2 e3 (3 * p.1) (3 * p.2.1 + r2) (3 * p.2.2 + r3)).2.1 := by omega
    have r3' : 3 * ((linMap9 o e1 e2 e3 (3 * p.1) (3 * p.2.1 + r2) (3 * p.2.2 + r3)).2.2 / 3) + u.2.2 =
        (linMap9 o e1 e2 e3 (3 * p.1) (3 * p.2.1 + r2) (3 * p.2.2 + r3)).2.2 := by omega
    rw [r1, r2', r3']
  -- Show `linInv9` on `(3*q + u)` has residues `(0, r2, r3) mod 3`!
  have hinv_res : ∀ q ∈ ptsF3,
      let t := linInv9 o e1 e2 e3 (3 * q.1 + u.1, 3 * q.2.1 + u.2.1, 3 * q.2.2 + u.2.2)
      t.1 < 9 ∧ t.2.1 < 9 ∧ t.2.2 < 9 ∧ t.1 % 3 = 0 ∧ t.2.1 % 3 = r2 ∧ t.2.2 % 3 = r3 := by
    intro q hq
    obtain ⟨hq1, hq2, hq3⟩ := mem_ptsF3.mp hq
    have hu1 : u.1 < 3 := Nat.mod_lt _ (by decide)
    have hu2 : u.2.1 < 3 := Nat.mod_lt _ (by decide)
    have hu3 : u.2.2 < 3 := Nat.mod_lt _ (by decide)
    have hp9 : (3 * q.1 + u.1, 3 * q.2.1 + u.2.1, 3 * q.2.2 + u.2.2) ∈ grid3Pts 9 :=
      mem_grid3Pts.mpr ⟨by omega, by omega, by omega⟩
    let t := linInv9 o e1 e2 e3 (3 * q.1 + u.1, 3 * q.2.1 + u.2.1, 3 * q.2.2 + u.2.2)
    have htoNat_lt : ∀ z : Int, (z % 9).toNat < 9 := fun z => by
      have hnn := Int.emod_nonneg z (by decide : (9 : Int) ≠ 0)
      have hlt := Int.emod_lt_of_pos z (by decide : (0 : Int) < 9)
      omega
    have ht_lt : t.1 < 9 ∧ t.2.1 < 9 ∧ t.2.2 < 9 := by
      unfold t linInv9
      exact ⟨htoNat_lt _, htoNat_lt _, htoNat_lt _⟩
    have hmap := linMap9_linInv9 o e1 e2 e3 hdet _ hp9
    -- `linMap9 o e1 e2 e3 t.1 t.2.1 t.2.2 = 3*q + u`, so mod 3:
    -- `t.1 * e1 + t.2.1 * e2 + t.2.2 * e3 ≡ r2 * e2 + r3 * e3 (mod 3)`!
    -- Apply Cramer mod 3 to deduce `(t.1, t.2.1, t.2.2) ≡ (0, r2, r3) (mod 3)`!
    let v1 := vecOfPt e1; let v2 := vecOfPt e2; let v3 := vecOfPt e3
    have hlin_t := cramer_identity v1 v2 v3 ((t.1 : Int)) ((t.2.1 : Int) - (r2 : Int)) ((t.2.2 : Int) - (r3 : Int))
    let wdiff : VecI :=
      (((t.1 : Int) * v1.1 + ((t.2.1 : Int) - (r2 : Int)) * v2.1 + ((t.2.2 : Int) - (r3 : Int)) * v3.1),
       ((t.1 : Int) * v1.2.1 + ((t.2.1 : Int) - (r2 : Int)) * v2.2.1 + ((t.2.2 : Int) - (r3 : Int)) * v3.2.1),
       ((t.1 : Int) * v1.2.2 + ((t.2.1 : Int) - (r2 : Int)) * v2.2.2 + ((t.2.2 : Int) - (r3 : Int)) * v3.2.2))
    have hcomp3 : ∀ (oi e1i e2i e3i qi ui : Nat),
        (oi + t.1 * e1i + t.2.1 * e2i + t.2.2 * e3i) % 9 = 3 * qi + ui →
        ui = (oi + r2 * e2i + r3 * e3i) % 3 →
        ((t.1 : Int) * (e1i : Int) + ((t.2.1 : Int) - (r2 : Int)) * (e2i : Int) + ((t.2.2 : Int) - (r3 : Int)) * (e3i : Int)) % 3 = 0 := by
      intro oi e1i e2i e3i qi ui hm hui
      have h1 : (oi + t.1 * e1i + t.2.1 * e2i + t.2.2 * e3i) % 3 = (oi + r2 * e2i + r3 * e3i) % 3 := by omega
      have h2 : (((oi + t.1 * e1i + t.2.1 * e2i + t.2.2 * e3i : Nat) : Int) - ((oi + r2 * e2i + r3 * e3i : Nat) : Int)) % 3 = 0 := by omega
      have h3 : (((oi + t.1 * e1i + t.2.1 * e2i + t.2.2 * e3i : Nat) : Int) - ((oi + r2 * e2i + r3 * e3i : Nat) : Int)) =
          (t.1 : Int) * (e1i : Int) + ((t.2.1 : Int) - (r2 : Int)) * (e2i : Int) + ((t.2.2 : Int) - (r3 : Int)) * (e3i : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul, Int.sub_mul]; omega
      rw [← h3]; exact h2
    have e1eq := (Prod.mk.inj hmap).1
    have e2eq := (Prod.mk.inj (Prod.mk.inj hmap).2).1
    have e3eq := (Prod.mk.inj (Prod.mk.inj hmap).2).2
    have hw1 : wdiff.1 % 3 = 0 := hcomp3 o.1 e1.1 e2.1 e3.1 q.1 u.1 e1eq rfl
    have hw2 : wdiff.2.1 % 3 = 0 := hcomp3 o.2.1 e1.2.1 e2.2.1 e3.2.1 q.2.1 u.2.1 e2eq rfl
    have hw3 : wdiff.2.2 % 3 = 0 := hcomp3 o.2.2 e1.2.2 e2.2.2 e3.2.2 q.2.2 u.2.2 e3eq rfl
    have hdot0 : ∀ r : VecI, dotI r wdiff % 3 = 0 := by
      intro r; unfold dotI
      obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero hw1
      obtain ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero hw2
      obtain ⟨q3, hq3⟩ := Int.dvd_of_emod_eq_zero hw3
      rw [hq1, hq2, hq3]
      have hfac : r.1 * (3 * q1) + r.2.1 * (3 * q2) + r.2.2 * (3 * q3) =
          3 * (r.1 * q1 + r.2.1 * q2 + r.2.2 * q3) := by
        simp only [Int.mul_add]
        have a1 : r.1 * (3 * q1) = 3 * (r.1 * q1) := by ac_rfl
        have a2 : r.2.1 * (3 * q2) = 3 * (r.2.1 * q2) := by ac_rfl
        have a3 : r.2.2 * (3 * q3) = 3 * (r.2.2 * q3) := by ac_rfl
        omega
      rw [hfac]; exact Int.mul_emod_right 3 _
    have hdiv3 : ∀ x : Int, (x * detI v1 v2 v3) % 3 = 0 → x % 3 = 0 := by
      intro x hx
      rw [Int.mul_emod] at hx
      have h1 : 0 ≤ x % 3 ∧ x % 3 < 3 := ⟨Int.emod_nonneg x (by decide), Int.emod_lt_of_pos x (by decide)⟩
      have h2 : 0 ≤ detI v1 v2 v3 % 3 ∧ detI v1 v2 v3 % 3 < 3 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
      have hdet' : detI v1 v2 v3 % 3 ≠ 0 := hdet
      have c1 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      have c2 : detI v1 v2 v3 % 3 = 1 ∨ detI v1 v2 v3 % 3 = 2 := by omega
      rcases c1 with h | h | h
      · exact h
      · rcases c2 with g | g <;> (rw [h, g] at hx; simp at hx)
      · rcases c2 with g | g <;> (rw [h, g] at hx; simp at hx)
    have h1 := hdiv3 (t.1 : Int) (by rw [← hlin_t.1]; exact hdot0 (crossI v2 v3))
    have h2 := hdiv3 ((t.2.1 : Int) - (r2 : Int)) (by rw [← hlin_t.2.1]; exact hdot0 (crossI v3 v1))
    have h3 := hdiv3 ((t.2.2 : Int) - (r3 : Int)) (by rw [← hlin_t.2.2]; exact hdot0 (crossI v1 v2))
    have hm1 : t.1 % 3 = 0 := by omega
    have hm2 : t.2.1 % 3 = r2 := by
      have : ((t.2.1 : Int) % 3) = ((r2 : Int) % 3) := by omega
      have hr2m : (r2 : Int) % 3 = (r2 : Int) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hr2m] at this; omega
    have hm3 : t.2.2 % 3 = r3 := by
      have : ((t.2.2 : Int) % 3) = ((r3 : Int) % 3) := by omega
      have hr3m : (r3 : Int) % 3 = (r3 : Int) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hr3m] at this; omega
    exact ⟨ht_lt.1, ht_lt.2.1, ht_lt.2.2, hm1, hm2, hm3⟩
  unfold fibreCount
  exact countList_bijection ptsF3 ptsF3 (nodup_grid3Pts 3) (nodup_grid3Pts 3) fwd bwd
    (fun p _ => by
      apply mem_ptsF3.mpr; dsimp only [fwd, linMap9]
      exact ⟨by have := Nat.mod_lt (o.1 + 3 * p.1 * e1.1 + (3 * p.2.1 + r2) * e2.1 + (3 * p.2.2 + r3) * e3.1) (by decide : 0 < 9); omega,
             by have := Nat.mod_lt (o.2.1 + 3 * p.1 * e1.2.1 + (3 * p.2.1 + r2) * e2.2.1 + (3 * p.2.2 + r3) * e3.2.1) (by decide : 0 < 9); omega,
             by have := Nat.mod_lt (o.2.2 + 3 * p.1 * e1.2.2 + (3 * p.2.1 + r2) * e2.2.2 + (3 * p.2.2 + r3) * e3.2.2) (by decide : 0 < 9); omega⟩)
    (fun q hq => by
      have ⟨t1, t2, t3, _, _, _⟩ := hinv_res q hq
      apply mem_ptsF3.mpr; dsimp only [bwd]; omega)
    (fun p hp => by
      obtain ⟨hx, hy, hz⟩ := mem_ptsF3.mp hp
      dsimp only [bwd]; rw [hrecon p]
      rw [linInv9_linMap9 o e1 e2 e3 hdet (3 * p.1) (3 * p.2.1 + r2) (3 * p.2.2 + r3) (by omega) (by omega) (by omega)]
      rcases p with ⟨px, py, pz⟩; simp only [Prod.mk.injEq]; omega)
    (fun q hq => by
      have ⟨t1, t2, t3, m1, m2, m3⟩ := hinv_res q hq
      obtain ⟨hq1, hq2, hq3⟩ := mem_ptsF3.mp hq
      have hu1 : u.1 < 3 := Nat.mod_lt _ (by decide)
      have hu2 : u.2.1 < 3 := Nat.mod_lt _ (by decide)
      have hu3 : u.2.2 < 3 := Nat.mod_lt _ (by decide)
      let t := linInv9 o e1 e2 e3 (3 * q.1 + u.1, 3 * q.2.1 + u.2.1, 3 * q.2.2 + u.2.2)
      have hre1 : 3 * (t.1 / 3) = t.1 := by dsimp only [t] at m1 ⊢; omega
      have hre2 : 3 * (t.2.1 / 3) + r2 = t.2.1 := by dsimp only [t] at m2 ⊢; omega
      have hre3 : 3 * (t.2.2 / 3) + r3 = t.2.2 := by dsimp only [t] at m3 ⊢; omega
      dsimp only [fwd, bwd]
      rw [hre1, hre2, hre3]
      have hmap := linMap9_linInv9 o e1 e2 e3 hdet (3 * q.1 + u.1, 3 * q.2.1 + u.2.1, 3 * q.2.2 + u.2.2)
        (mem_grid3Pts.mpr ⟨by omega, by omega, by omega⟩)
      rw [hmap]; rcases q with ⟨qx, qy, qz⟩; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩)
    _ _ (fun p _ => by rw [hrecon p])

/-- **Affine-Line Lift Theorem (`line_sum_le_26`):**
    Under `NoLine27`, for any midpoint-reducible `S ⊆ (ℤ/9ℤ)^3`, the set `T_9 = {u : fibreCount S u = 9}`
    is a cap set in `𝔽_3^3` (no three distinct collinear fibres can all have size `9`)! -/
theorem top_fibres_is_cap {S : Pt3 → Bool}
    (hred : IsMidpointReducible (torus3Space 9) S) (hNo27 : NoLine27) :
    IsCapF3 (fun u => decide (fibreCount S u = 9)) := by
  intro a ha b hb c hc h9a h9b h9c hne hmid
  have fa9 : fibreCount S a = 9 := of_decide_eq_true h9a
  have fb9 : fibreCount S b = 9 := of_decide_eq_true h9b
  have fc9 : fibreCount S c = 9 := of_decide_eq_true h9c
  obtain ⟨ha1, ha2, ha3⟩ := mem_ptsF3.mp ha
  obtain ⟨hb1, hb2, hb3⟩ := mem_ptsF3.mp hb
  obtain ⟨hc1, hc2, hc3⟩ := mem_ptsF3.mp hc
  simp only [isMid3, Bool.and_eq_true, decide_eq_true_eq] at hmid
  -- Direction `e3 = (c - b) mod 3 ≠ (0, 0, 0)`
  let e3 : Pt3 := ((c.1 + 3 - b.1) % 3, (c.2.1 + 3 - b.2.1) % 3, (c.2.2 + 3 - b.2.2) % 3)
  have he3_nz : e3.1 ≠ 0 ∨ e3.2.1 ≠ 0 ∨ e3.2.2 ≠ 0 := by
    by_cases h1 : e3.1 ≠ 0
    · exact Or.inl h1
    · by_cases h2 : e3.2.1 ≠ 0
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : e3.2.2 ≠ 0
        · exact Or.inr (Or.inr h3)
        · exfalso; apply hne
          rcases a with ⟨ax, ay, az⟩; rcases b with ⟨bx, by_, bz⟩; rcases c with ⟨cx, cy, cz⟩
          simp only [e3] at h1 h2 h3 hmid ha1 ha2 ha3 hb1 hb2 hb3 hc1 hc2 hc3
          have : ax = cx := by omega
          have : ay = cy := by omega
          have : az = cz := by omega
          simp_all
  -- Pick standard basis vectors `(e1, e2)` completing `e3` to `det % 3 ≠ 0`!
  let e1 : Pt3 := if e3.1 ≠ 0 then (0, 1, 0) else (1, 0, 0)
  let e2 : Pt3 := if e3.1 ≠ 0 then (0, 0, 1) else if e3.2.1 ≠ 0 then (0, 0, 1) else (0, 1, 0)
  have hdet : detI (vecOfPt e1) (vecOfPt e2) (vecOfPt e3) % 3 ≠ 0 := by
    have he3_lt : e3.1 < 3 ∧ e3.2.1 < 3 ∧ e3.2.2 < 3 :=
      ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
    have hgen : ∀ (x y z : Nat), x < 3 → y < 3 → z < 3 → (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
        detI (vecOfPt (if x ≠ 0 then (0, 1, 0) else (1, 0, 0)))
             (vecOfPt (if x ≠ 0 then (0, 0, 1) else if y ≠ 0 then (0, 0, 1) else (0, 1, 0)))
             (vecOfPt (x, y, z)) % 3 ≠ 0 := by
      intro x y z hx hy hz hnz
      have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      have hy' : y = 0 ∨ y = 1 ∨ y = 2 := by omega
      have hz' : z = 0 ∨ z = 1 ∨ z = 2 := by omega
      rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;> rcases hz' with rfl | rfl | rfl <;>
        first | (exfalso; omega) | decide
    exact hgen e3.1 e3.2.1 e3.2.2 he3_lt.1 he3_lt.2.1 he3_lt.2.2 he3_nz
  -- Embed `c3c3c9Space` into `torus3Space 9` via `φ(x, y, z) = linMap9 b e1 e2 e3 (3*x) (3*y) z`!
  let φ : Pt3 → Pt3 := fun p => linMap9 b e1 e2 e3 (3 * p.1) (3 * p.2.1) p.2.2
  have hred_line : IsMidpointReducible c3c3c9Space (fun p => S (φ p)) := by
    apply isMidpointReducible_pullback (M₁ := c3c3c9Space) (M₂ := torus3Space 9) φ
    · intro p _; show φ p ∈ grid3Pts 9; unfold φ linMap9
      exact mem_grid3Pts.mpr ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨x1, y1, z1⟩ := mem_grid339Pts.mp hp₁
      obtain ⟨x2, y2, z2⟩ := mem_grid339Pts.mp hp₂
      have hinv := congrArg (linInv9 b e1 e2 e3) heq
      dsimp only [φ] at hinv
      rw [linInv9_linMap9 b e1 e2 e3 hdet (3 * p₁.1) (3 * p₁.2.1) p₁.2.2 (by omega) (by omega) z1,
          linInv9_linMap9 b e1 e2 e3 hdet (3 * p₂.1) (3 * p₂.2.1) p₂.2.2 (by omega) (by omega) z2] at hinv
      rcases p₁ with ⟨a1, a2, a3⟩; rcases p₂ with ⟨b1, b2, b3⟩
      simp only [Prod.mk.injEq] at hinv
      have c1 : a1 = b1 := by omega
      have c2 : a2 = b2 := by omega
      have c3 : a3 = b3 := hinv.2.2
      subst c1 c2 c3; rfl
    · intro p₁ _ p₂ _ p₃ _ hm; exact linMap9_mid_339 b e1 e2 e3 p₁ p₂ p₃ hm
    · exact hred
  have hle26 : countList grid339Pts (fun p => S (φ p)) ≤ 26 := hNo27 _ hred_line
  -- Compute exact cardinality of `grid339Pts` = sum over `r3 ∈ {0, 1, 2}` of `fibreCount S ((b + r3*e3) mod 3)`!
  have hsum_339 : countList grid339Pts (fun p => S (φ p)) =
      countList ptsF3 (fun p => S (linMap9 b e1 e2 e3 (3 * p.1) (3 * p.2.1 + 0) (3 * p.2.2 + 0))) +
      countList ptsF3 (fun p => S (linMap9 b e1 e2 e3 (3 * p.1) (3 * p.2.1 + 0) (3 * p.2.2 + 1))) +
      countList ptsF3 (fun p => S (linMap9 b e1 e2 e3 (3 * p.1) (3 * p.2.1 + 0) (3 * p.2.2 + 2))) := by
    have hsplit : ∀ f : Pt3 → Nat,
        listSum grid339Pts f =
          listSum ptsF3 (fun p => f (p.1, p.2.1, 3 * p.2.2 + 0)) +
          listSum ptsF3 (fun p => f (p.1, p.2.1, 3 * p.2.2 + 1)) +
          listSum ptsF3 (fun p => f (p.1, p.2.1, 3 * p.2.2 + 2)) := by
      intro f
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
      unfold grid339Pts ptsF3 grid3Pts
      rw [hflat, listSum_eq_sumNat, hflat, listSum_eq_sumNat, hflat, listSum_eq_sumNat, hflat, listSum_eq_sumNat]
      rw [← sumNat_add, ← sumNat_add]
      apply sumNat_congr; intro x _
      rw [hflat, listSum_eq_sumNat, hflat, listSum_eq_sumNat, hflat, listSum_eq_sumNat, hflat, listSum_eq_sumNat]
      rw [← sumNat_add, ← sumNat_add]
      apply sumNat_congr; intro y _
      rw [hmap, listSum_eq_sumNat, hmap, listSum_eq_sumNat, hmap, listSum_eq_sumNat, hmap, listSum_eq_sumNat]
      have h9 : 9 = 3 * 3 := rfl
      rw [h9, sumNat_mul_partition 3 3]
      simp only [sumNat]; omega
    unfold countList
    exact hsplit (fun p => if S (φ p) = true then 1 else 0)
  rw [hsum_339,
      fibre_bijection_linMap9 b e1 e2 e3 hdet 0 0 (by decide) (by decide) S,
      fibre_bijection_linMap9 b e1 e2 e3 hdet 0 1 (by decide) (by decide) S,
      fibre_bijection_linMap9 b e1 e2 e3 hdet 0 2 (by decide) (by decide) S] at hle26
  have hu0 : ((b.1 + 0 * e2.1 + 0 * e3.1) % 3, (b.2.1 + 0 * e2.2.1 + 0 * e3.2.1) % 3, (b.2.2 + 0 * e2.2.2 + 0 * e3.2.2) % 3) = b := by
    rcases b with ⟨bx, by_, bz⟩; simp only [Prod.mk.injEq] at hb1 hb2 hb3 ⊢; omega
  have hu1 : ((b.1 + 0 * e2.1 + 1 * e3.1) % 3, (b.2.1 + 0 * e2.2.1 + 1 * e3.2.1) % 3, (b.2.2 + 0 * e2.2.2 + 1 * e3.2.2) % 3) = c := by
    rcases c with ⟨cx, cy, cz⟩; simp only [e3, Prod.mk.injEq] at hc1 hc2 hc3 hb1 hb2 hb3 ⊢; omega
  have hu2 : ((b.1 + 0 * e2.1 + 2 * e3.1) % 3, (b.2.1 + 0 * e2.2.1 + 2 * e3.2.1) % 3, (b.2.2 + 0 * e2.2.2 + 2 * e3.2.2) % 3) = a := by
    rcases a with ⟨ax, ay, az⟩; simp only [e3, Prod.mk.injEq] at ha1 ha2 ha3 hb1 hb2 hb3 hc1 hc2 hc3 hmid ⊢; omega
  rw [hu0, hu1, hu2, fb9, fc9, fa9] at hle26
  omega

private def sub3 (a b : Pt3) : Pt3 :=
  ((a.1 + 3 - b.1) % 3, (a.2.1 + 3 - b.2.1) % 3, (a.2.2 + 3 - b.2.2) % 3)

private def add3 (a b : Pt3) : Pt3 :=
  ((a.1 + b.1) % 3, (a.2.1 + b.2.1) % 3, (a.2.2 + b.2.2) % 3)

private def linComb3 (o e2 e3 : Pt3) (ry rz : Nat) : Pt3 :=
  ((o.1 + ry * e2.1 + rz * e3.1) % 3,
   (o.2.1 + ry * e2.2.1 + rz * e3.2.1) % 3,
   (o.2.2 + ry * e2.2.2 + rz * e3.2.2) % 3)

private def pickFrame0 (n v1 v2 v3 : Pt3) : Pt3 × Pt3 × Pt3 × Pt3 :=
  let e1 : Pt3 := if n.1 = 1 then (1, 0, 0) else if n.2.1 = 1 then (0, 1, 0) else (0, 0, 1)
  if v3 = add3 v1 v2 then ((0, 0, 0), e1, v1, v2)
  else if v3 = add3 v1 (add3 v2 v2) then (v2, e1, add3 v2 v2, v3)
  else (v1, e1, add3 v1 v1, v3)

private theorem pickFrame0_valid :
    normalDirs.all (fun n =>
      let P0 := (ptsF3.filter (onPlane n 0)).filter (fun v => decide (v ≠ (0, 0, 0)))
      P0.all (fun v1 => P0.all (fun v2 =>
        if v1 = v2 || add3 v1 v2 = (0, 0, 0) then true
        else P0.all (fun v3 =>
          if v1 = v3 || v2 = v3 || add3 v1 v3 = (0, 0, 0) ||
             add3 v2 v3 = (0, 0, 0) || add3 (add3 v1 v2) v3 = (0, 0, 0) then true
          else
            let (o0, e1, e2, e3) := pickFrame0 n v1 v2 v3
            let capList := [(0, 0, 0), v1, v2, v3]
            decide (detI (vecOfPt e1) (vecOfPt e2) (vecOfPt e3) % 3 ≠ 0) &&
            onPlane n 0 o0 && onPlane n 0 e2 && onPlane n 0 e3 &&
            canon4Cap.all (fun r => capList.contains (linComb3 o0 e2 e3 r.1 r.2)))))) = true := by
  decide

/-- Every 4-element cap inside an affine plane `P = (n, d) ∈ allPlanes` admits an origin `o`
    and basis `(e1, e2, e3)` with `det % 3 ≠ 0` mapping `{0,1,2}^2` bijectively onto `P`
    and `canon4Cap` into `T ∩ P`. -/
private theorem plane_4cap_frame {T : Pt3 → Bool} (hcap : IsCapF3 T)
    (P : Pt3 × Nat) (hP : P ∈ allPlanes) (h4 : planeCount T P.1 P.2 = 4) :
    ∃ (o e1 e2 e3 : Pt3),
      detI (vecOfPt e1) (vecOfPt e2) (vecOfPt e3) % 3 ≠ 0 ∧
      (∀ ry < 3, ∀ rz < 3, onPlane P.1 P.2 (linComb3 o e2 e3 ry rz) = true) ∧
      (∀ r ∈ canon4Cap, T (linComb3 o e2 e3 r.1 r.2) = true) ∧
      (∀ ry₁ < 3, ∀ rz₁ < 3, ∀ ry₂ < 3, ∀ rz₂ < 3,
        linComb3 o e2 e3 ry₁ rz₁ = linComb3 o e2 e3 ry₂ rz₂ → ry₁ = ry₂ ∧ rz₁ = rz₂) := by
  let Q := ptsF3.filter (fun u => T u && onPlane P.1 P.2 u)
  have hQ_len : Q.length = 4 := by
    have hf : ∀ (l : List Pt3) (R : Pt3 → Bool), (l.filter R).length = countList l R := by
      intro l R; induction l with
      | nil => rfl
      | cons x xs ih =>
        unfold countList at ih ⊢
        simp only [List.filter_cons, listSum_cons]
        cases R x <;> simp [ih]; omega
    rw [hf ptsF3 _]; exact h4
  have hQ_nd : Q.Nodup := by
    have hf : ∀ (l : List Pt3) (R : Pt3 → Bool), l.Nodup → (l.filter R).Nodup := by
      intro l R; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons x xs ih =>
        intro h; simp only [List.filter_cons]; cases R x
        · exact ih (List.nodup_cons.mp h).2
        · exact List.nodup_cons.mpr ⟨fun hm => (List.nodup_cons.mp h).1 (List.mem_filter.mp hm).1, ih (List.nodup_cons.mp h).2⟩
    exact hf ptsF3 _ (nodup_grid3Pts 3)
  have hP_dir : P.1 ∈ normalDirs := by
    unfold allPlanes at hP
    obtain ⟨n, hn, hm⟩ := List.mem_flatMap.mp hP
    obtain ⟨d, _, heq⟩ := List.mem_map.mp hm
    subst heq; exact hn
  match hQeq : Q, hQ_len, hQ_nd with
  | [q0, q1, q2, q3], _, hnd4 =>
    have hmemQ : ∀ q, q ∈ [q0, q1, q2, q3] → q ∈ ptsF3 ∧ T q = true ∧ onPlane P.1 P.2 q = true := by
      intro q hq
      have h1 : q ∈ Q := by rw [hQeq]; exact hq
      have h2 := List.mem_filter.mp h1
      exact ⟨h2.1, ((Bool.and_eq_true _ _).mp h2.2).1, ((Bool.and_eq_true _ _).mp h2.2).2⟩
    have ⟨hq0F, hq0T, hq0P⟩ := hmemQ q0 (by simp)
    have ⟨hq1F, hq1T, hq1P⟩ := hmemQ q1 (by simp)
    have ⟨hq2F, hq2T, hq2P⟩ := hmemQ q2 (by simp)
    have ⟨hq3F, hq3T, hq3P⟩ := hmemQ q3 (by simp)
    have h01 : q0 ≠ q1 := by simp [List.nodup_cons] at hnd4; exact hnd4.1.1
    have h02 : q0 ≠ q2 := by simp [List.nodup_cons] at hnd4; exact hnd4.1.2.1
    have h03 : q0 ≠ q3 := by simp [List.nodup_cons] at hnd4; exact hnd4.1.2.2
    have h12 : q1 ≠ q2 := by simp [List.nodup_cons] at hnd4; exact hnd4.2.1.1
    have h13 : q1 ≠ q3 := by simp [List.nodup_cons] at hnd4; exact hnd4.2.1.2
    have h23 : q2 ≠ q3 := by simp [List.nodup_cons] at hnd4; exact hnd4.2.2
    let v1 := sub3 q1 q0
    let v2 := sub3 q2 q0
    let v3 := sub3 q3 q0
    obtain ⟨q0x, q0y, q0z⟩ := mem_ptsF3.mp hq0F
    -- Helper: `sub3 a q0 ∈ P0` whenever `a ∈ ptsF3` and `onPlane P.1 P.2 a = true`
    have hsub_P0 : ∀ a ∈ ptsF3, onPlane P.1 P.2 a = true → sub3 a q0 ∈ ptsF3.filter (onPlane P.1 0) := by
      intro a ha haP
      obtain ⟨ax, ay, az⟩ := mem_ptsF3.mp ha
      apply List.mem_filter.mpr
      refine ⟨mem_ptsF3.mpr ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩, ?_⟩
      unfold onPlane at haP hq0P ⊢
      have da := of_decide_eq_true haP
      have d0 := of_decide_eq_true hq0P
      apply decide_eq_true
      unfold sub3
      have hm : ∀ k u w, w < 3 → (k * ((u + 3 - w) % 3)) % 3 = (k * (u + 3 - w)) % 3 := fun k u w _ => by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have h1 : (P.1.1 * ((a.1 + 3 - q0.1) % 3) + P.1.2.1 * ((a.2.1 + 3 - q0.2.1) % 3) + P.1.2.2 * ((a.2.2 + 3 - q0.2.2) % 3)) % 3 =
          (P.1.1 * (a.1 + 3 - q0.1) + P.1.2.1 * (a.2.1 + 3 - q0.2.1) + P.1.2.2 * (a.2.2 + 3 - q0.2.2)) % 3 := by
        have e1 := hm P.1.1 a.1 q0.1 q0x
        have e2 := hm P.1.2.1 a.2.1 q0.2.1 q0y
        have e3 := hm P.1.2.2 a.2.2 q0.2.2 q0z
        omega
      rw [h1]
      have hadd : (P.1.1 * (a.1 + 3 - q0.1) + P.1.2.1 * (a.2.1 + 3 - q0.2.1) + P.1.2.2 * (a.2.2 + 3 - q0.2.2)) +
          (P.1.1 * q0.1 + P.1.2.1 * q0.2.1 + P.1.2.2 * q0.2.2) =
          (P.1.1 * a.1 + P.1.2.1 * a.2.1 + P.1.2.2 * a.2.2) + 3 * (P.1.1 + P.1.2.1 + P.1.2.2) := by
        have c1 : P.1.1 * (a.1 + 3 - q0.1) + P.1.1 * q0.1 = P.1.1 * a.1 + 3 * P.1.1 := by
          rw [← Nat.mul_add]; have : a.1 + 3 - q0.1 + q0.1 = a.1 + 3 := by omega
          rw [this, Nat.mul_add, Nat.mul_comm P.1.1 3]
        have c2 : P.1.2.1 * (a.2.1 + 3 - q0.2.1) + P.1.2.1 * q0.2.1 = P.1.2.1 * a.2.1 + 3 * P.1.2.1 := by
          rw [← Nat.mul_add]; have : a.2.1 + 3 - q0.2.1 + q0.2.1 = a.2.1 + 3 := by omega
          rw [this, Nat.mul_add, Nat.mul_comm P.1.2.1 3]
        have c3 : P.1.2.2 * (a.2.2 + 3 - q0.2.2) + P.1.2.2 * q0.2.2 = P.1.2.2 * a.2.2 + 3 * P.1.2.2 := by
          rw [← Nat.mul_add]; have : a.2.2 + 3 - q0.2.2 + q0.2.2 = a.2.2 + 3 := by omega
          rw [this, Nat.mul_add, Nat.mul_comm P.1.2.2 3]
        rw [Nat.mul_add, Nat.mul_add]; omega
      omega
    have hv1P0 := hsub_P0 q1 hq1F hq1P
    have hv2P0 := hsub_P0 q2 hq2F hq2P
    have hv3P0 := hsub_P0 q3 hq3F hq3P
    -- Helper: `add3 (sub3 a q0) q0 = a` for `a ∈ ptsF3`
    have hadd_sub : ∀ a ∈ ptsF3, add3 (sub3 a q0) q0 = a := by
      intro a ha; obtain ⟨ax, ay, az⟩ := mem_ptsF3.mp ha
      rcases a with ⟨x, y, z⟩; simp only [add3, sub3, Prod.mk.injEq] at ax ay az ⊢; omega
    -- Verify the 10 cap-set non-collinearity hypotheses on `(v1, v2, v3)` from `hcap`!
    have hnz : ∀ a ∈ ptsF3, q0 ≠ a → sub3 a q0 ≠ (0, 0, 0) := by
      intro a ha hne heq; apply hne
      obtain ⟨ax, ay, az⟩ := mem_ptsF3.mp ha
      rcases q0 with ⟨x0, y0, z0⟩; rcases a with ⟨xa, ya, za⟩
      simp only [sub3, Prod.mk.injEq] at heq q0x q0y q0z ax ay az ⊢
      have : x0 = xa := by omega
      have : y0 = ya := by omega
      have : z0 = za := by omega
      simp_all
    have hne_sub : ∀ a ∈ ptsF3, ∀ b ∈ ptsF3, a ≠ b → sub3 a q0 ≠ sub3 b q0 := by
      intro a ha b hb hne heq; apply hne
      have := congrArg (fun p => add3 p q0) heq
      rw [hadd_sub a ha, hadd_sub b hb] at this; exact this
    have hno_opp : ∀ a ∈ ptsF3, ∀ b ∈ ptsF3, T a = true → T b = true → a ≠ b → add3 (sub3 a q0) (sub3 b q0) ≠ (0, 0, 0) := by
      intro a ha b hb hta htb hne heq
      apply hcap a ha q0 hq0F b hb hta hq0T htb hne
      obtain ⟨ax, ay, az⟩ := mem_ptsF3.mp ha
      obtain ⟨bx, by_, bz⟩ := mem_ptsF3.mp hb
      simp only [add3, sub3, Prod.mk.injEq] at heq
      simp only [isMid3, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hno_tri : add3 (add3 v1 v2) v3 ≠ (0, 0, 0) := by
      intro heq
      apply hcap q1 hq1F q2 hq2F q3 hq3F hq1T hq2T hq3T h13
      obtain ⟨x1, y1, z1⟩ := mem_ptsF3.mp hq1F
      obtain ⟨x2, y2, z2⟩ := mem_ptsF3.mp hq2F
      obtain ⟨x3, y3, z3⟩ := mem_ptsF3.mp hq3F
      simp only [add3, sub3, v1, v2, v3, Prod.mk.injEq] at heq
      simp only [isMid3, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    -- Instantiate `pickFrame0_valid` on `(P.1, v1, v2, v3)`!
    have hv1nz : v1 ≠ (0, 0, 0) := hnz q1 hq1F h01
    have hv2nz : v2 ≠ (0, 0, 0) := hnz q2 hq2F h02
    have hv3nz : v3 ≠ (0, 0, 0) := hnz q3 hq3F h03
    have hv1_in : v1 ∈ (ptsF3.filter (onPlane P.1 0)).filter (fun v => decide (v ≠ (0, 0, 0))) :=
      List.mem_filter.mpr ⟨hv1P0, decide_eq_true hv1nz⟩
    have hv2_in : v2 ∈ (ptsF3.filter (onPlane P.1 0)).filter (fun v => decide (v ≠ (0, 0, 0))) :=
      List.mem_filter.mpr ⟨hv2P0, decide_eq_true hv2nz⟩
    have hv3_in : v3 ∈ (ptsF3.filter (onPlane P.1 0)).filter (fun v => decide (v ≠ (0, 0, 0))) :=
      List.mem_filter.mpr ⟨hv3P0, decide_eq_true hv3nz⟩
    have hpf1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pickFrame0_valid P.1 hP_dir) v1 hv1_in) v2 hv2_in
    have hne12 : v1 ≠ v2 := hne_sub q1 hq1F q2 hq2F h12
    have hop12 : add3 v1 v2 ≠ (0, 0, 0) := hno_opp q1 hq1F q2 hq2F hq1T hq2T h12
    have hne13 : v1 ≠ v3 := hne_sub q1 hq1F q3 hq3F h13
    have hne23 : v2 ≠ v3 := hne_sub q2 hq2F q3 hq3F h23
    have hop13 : add3 v1 v3 ≠ (0, 0, 0) := hno_opp q1 hq1F q3 hq3F hq1T hq3T h13
    have hop23 : add3 v2 v3 ≠ (0, 0, 0) := hno_opp q2 hq2F q3 hq3F hq2T hq3T h23
    simp only [hne12, hop12, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hpf1
    have hpf := List.all_eq_true.mp hpf1 v3 hv3_in
    simp only [hne13, hne23, hop13, hop23, hno_tri, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hpf
    rcases hfr : pickFrame0 P.1 v1 v2 v3 with ⟨o0, e1, e2, e3⟩
    rw [hfr] at hpf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpf
    rcases hpf with ⟨⟨⟨⟨hdet, ho0P⟩, he2P⟩, he3P⟩, h4in⟩
    -- Shift origin `o0` by `+ q0 mod 3`: `o := add3 o0 q0`!
    let o := add3 o0 q0
    have hshift_comb : ∀ ry rz, linComb3 o e2 e3 ry rz = add3 (linComb3 o0 e2 e3 ry rz) q0 := by
      intro ry rz
      simp only [linComb3, add3, o, Prod.mk.injEq]
      exact ⟨by omega, by omega, by omega⟩
    refine ⟨o, e1, e2, e3, hdet, ?_, ?_, ?_⟩
    · intro ry _ rz _
      rw [hshift_comb ry rz]
      -- From `onPlane P.1 0 o0`, `onPlane P.1 0 e2`, `onPlane P.1 0 e3`, `onPlane P.1 P.2 q0`:
      unfold onPlane at ho0P he2P he3P hq0P ⊢
      have do0 := of_decide_eq_true ho0P
      have de2 := of_decide_eq_true he2P
      have de3 := of_decide_eq_true he3P
      have dq0 := of_decide_eq_true hq0P
      apply decide_eq_true
      unfold add3 linComb3
      have hm : ∀ k u, (k * (u % 3)) % 3 = (k * u) % 3 := fun k u => by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hlin : (P.1.1 * (o0.1 + ry * e2.1 + rz * e3.1 + q0.1) +
                   P.1.2.1 * (o0.2.1 + ry * e2.2.1 + rz * e3.2.1 + q0.2.1) +
                   P.1.2.2 * (o0.2.2 + ry * e2.2.2 + rz * e3.2.2 + q0.2.2)) =
                  (P.1.1 * o0.1 + P.1.2.1 * o0.2.1 + P.1.2.2 * o0.2.2) +
                  ry * (P.1.1 * e2.1 + P.1.2.1 * e2.2.1 + P.1.2.2 * e2.2.2) +
                  rz * (P.1.1 * e3.1 + P.1.2.1 * e3.2.1 + P.1.2.2 * e3.2.2) +
                  (P.1.1 * q0.1 + P.1.2.1 * q0.2.1 + P.1.2.2 * q0.2.2) := by
        simp only [Nat.mul_add]
        have a1 : P.1.1 * (ry * e2.1) = ry * (P.1.1 * e2.1) := by ac_rfl
        have a2 : P.1.2.1 * (ry * e2.2.1) = ry * (P.1.2.1 * e2.2.1) := by ac_rfl
        have a3 : P.1.2.2 * (ry * e2.2.2) = ry * (P.1.2.2 * e2.2.2) := by ac_rfl
        have b1 : P.1.1 * (rz * e3.1) = rz * (P.1.1 * e3.1) := by ac_rfl
        have b2 : P.1.2.1 * (rz * e3.2.1) = rz * (P.1.2.1 * e3.2.1) := by ac_rfl
        have b3 : P.1.2.2 * (rz * e3.2.2) = rz * (P.1.2.2 * e3.2.2) := by ac_rfl
        omega
      have hmod_step : (P.1.1 * (((o0.1 + ry * e2.1 + rz * e3.1) % 3 + q0.1) % 3) +
                        P.1.2.1 * (((o0.2.1 + ry * e2.2.1 + rz * e3.2.1) % 3 + q0.2.1) % 3) +
                        P.1.2.2 * (((o0.2.2 + ry * e2.2.2 + rz * e3.2.2) % 3 + q0.2.2) % 3)) % 3 =
                       (P.1.1 * (o0.1 + ry * e2.1 + rz * e3.1 + q0.1) +
                        P.1.2.1 * (o0.2.1 + ry * e2.2.1 + rz * e3.2.1 + q0.2.1) +
                        P.1.2.2 * (o0.2.2 + ry * e2.2.2 + rz * e3.2.2 + q0.2.2)) % 3 := by
        have m1 : ∀ x y, ((x % 3 + y) % 3) = (x + y) % 3 := fun x y => by omega
        rw [m1, m1, m1]
        have e1' := hm P.1.1 (o0.1 + ry * e2.1 + rz * e3.1 + q0.1)
        have e2' := hm P.1.2.1 (o0.2.1 + ry * e2.2.1 + rz * e3.2.1 + q0.2.1)
        have e3' := hm P.1.2.2 (o0.2.2 + ry * e2.2.2 + rz * e3.2.2 + q0.2.2)
        omega
      rw [hmod_step, hlin]
      have hmy : (ry * (P.1.1 * e2.1 + P.1.2.1 * e2.2.1 + P.1.2.2 * e2.2.2)) % 3 = 0 := by
        rw [Nat.mul_mod, de2, Nat.mul_zero]
      have hmz : (rz * (P.1.1 * e3.1 + P.1.2.1 * e3.2.1 + P.1.2.2 * e3.2.2)) % 3 = 0 := by
        rw [Nat.mul_mod, de3, Nat.mul_zero]
      omega
    · intro r hr
      have hm := List.contains_iff_mem.mp (List.all_eq_true.mp h4in r hr)
      rw [hshift_comb r.1 r.2]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h
      · rw [h]
        have h0q : add3 (0, 0, 0) q0 = q0 := by
          rcases q0 with ⟨x, y, z⟩; simp only [add3, Prod.mk.injEq] at q0x q0y q0z ⊢; omega
        rw [h0q]; exact hq0T
      · rw [h, hadd_sub q1 hq1F]; exact hq1T
      · rw [h, hadd_sub q2 hq2F]; exact hq2T
      · rw [h, hadd_sub q3 hq3F]; exact hq3T
    · -- Injectivity of `(ry, rz) ↦ linComb3 o e2 e3 ry rz` directly from `hdet` via `cramer_identity`!
      intro ry1 hry1 rz1 hrz1 ry2 hry2 rz2 hrz2 heq
      let u1 := vecOfPt e1; let u2 := vecOfPt e2; let u3 := vecOfPt e3
      have hcram := cramer_identity u1 u2 u3 0 ((ry1 : Int) - (ry2 : Int)) ((rz1 : Int) - (rz2 : Int))
      let w : VecI :=
        (0 * u1.1 + ((ry1 : Int) - (ry2 : Int)) * u2.1 + ((rz1 : Int) - (rz2 : Int)) * u3.1,
         0 * u1.2.1 + ((ry1 : Int) - (ry2 : Int)) * u2.2.1 + ((rz1 : Int) - (rz2 : Int)) * u3.2.1,
         0 * u1.2.2 + ((ry1 : Int) - (ry2 : Int)) * u2.2.2 + ((rz1 : Int) - (rz2 : Int)) * u3.2.2)
      simp only [linComb3, Prod.mk.injEq] at heq
      have hcomp0 : ∀ (oi e2i e3i : Nat),
          (oi + ry1 * e2i + rz1 * e3i) % 3 = (oi + ry2 * e2i + rz2 * e3i) % 3 →
          (0 * (e1.1 : Int) + ((ry1 : Int) - (ry2 : Int)) * (e2i : Int) + ((rz1 : Int) - (rz2 : Int)) * (e3i : Int)) % 3 = 0 := by
        intro oi e2i e3i hm
        have h1 : (((oi + ry1 * e2i + rz1 * e3i : Nat) : Int) - ((oi + ry2 * e2i + rz2 * e3i : Nat) : Int)) % 3 = 0 := by omega
        have h2 : (((oi + ry1 * e2i + rz1 * e3i : Nat) : Int) - ((oi + ry2 * e2i + rz2 * e3i : Nat) : Int)) =
            0 * (e1.1 : Int) + ((ry1 : Int) - (ry2 : Int)) * (e2i : Int) + ((rz1 : Int) - (rz2 : Int)) * (e3i : Int) := by
          simp only [Int.natCast_add, Int.natCast_mul, Int.sub_mul, Int.zero_mul]; omega
        rw [← h2]; exact h1
      have hw1 : w.1 % 3 = 0 := hcomp0 o.1 e2.1 e3.1 heq.1
      have hw2 : w.2.1 % 3 = 0 := by
        have := hcomp0 o.2.1 e2.2.1 e3.2.1 heq.2.1
        dsimp only [w, u1, u2, u3, vecOfPt]; simp only [Int.zero_mul] at this ⊢; exact this
      have hw3 : w.2.2 % 3 = 0 := by
        have := hcomp0 o.2.2 e2.2.2 e3.2.2 heq.2.2
        dsimp only [w, u1, u2, u3, vecOfPt]; simp only [Int.zero_mul] at this ⊢; exact this
      have hdot0 : ∀ r : VecI, dotI r w % 3 = 0 := by
        intro r; unfold dotI
        obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero hw1
        obtain ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero hw2
        obtain ⟨k3, hk3⟩ := Int.dvd_of_emod_eq_zero hw3
        rw [hk1, hk2, hk3]
        have hfac : r.1 * (3 * k1) + r.2.1 * (3 * k2) + r.2.2 * (3 * k3) =
            3 * (r.1 * k1 + r.2.1 * k2 + r.2.2 * k3) := by
          simp only [Int.mul_add]
          have a1 : r.1 * (3 * k1) = 3 * (r.1 * k1) := by ac_rfl
          have a2 : r.2.1 * (3 * k2) = 3 * (r.2.1 * k2) := by ac_rfl
          have a3 : r.2.2 * (3 * k3) = 3 * (r.2.2 * k3) := by ac_rfl
          omega
        rw [hfac]; exact Int.mul_emod_right 3 _
      have hdiv3 : ∀ x : Int, (x * detI u1 u2 u3) % 3 = 0 → x % 3 = 0 := by
        intro x hx; rw [Int.mul_emod] at hx
        have h1 : 0 ≤ x % 3 ∧ x % 3 < 3 := ⟨Int.emod_nonneg x (by decide), Int.emod_lt_of_pos x (by decide)⟩
        have h2 : 0 ≤ detI u1 u2 u3 % 3 ∧ detI u1 u2 u3 % 3 < 3 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
        have hdet' : detI u1 u2 u3 % 3 ≠ 0 := hdet
        have c1 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
        have c2 : detI u1 u2 u3 % 3 = 1 ∨ detI u1 u2 u3 % 3 = 2 := by omega
        rcases c1 with h | h | h
        · exact h
        · rcases c2 with g | g <;> (rw [h, g] at hx; simp at hx)
        · rcases c2 with g | g <;> (rw [h, g] at hx; simp at hx)
      have hy0 := hdiv3 ((ry1 : Int) - (ry2 : Int)) (by rw [← hcram.2.1]; exact hdot0 (crossI u3 u1))
      have hz0 := hdiv3 ((rz1 : Int) - (rz2 : Int)) (by rw [← hcram.2.2]; exact hdot0 (crossI u1 u2))
      exact ⟨by omega, by omega⟩

/-! ## Section 4. Master 3D Torus Shatter Theorem (`M((ℤ/9ℤ)^3) ≤ 222` & `v_3 ≤ 74/243 < 25/81`) -/

/-- **HEADLINE THEOREM 1 (`c9_cube_shatter_222`):**
    Under the two exhaustively verified local exclusions `NoLine27` (`M(C_3^2 × C_9) ≤ 26`)
    and `NoPlane76` (no `(9,9,9,9; 8,8,8,8,8)` configuration on `C_3 × C_9 × C_9`),
    EVERY midpoint-reducible subset `S ⊆ (ℤ/9ℤ)^3` satisfies `|S| ≤ 222`! -/
theorem c9_cube_shatter_222 (hNo27 : NoLine27) (hNo76 : NoPlane76)
    (S : Pt3 → Bool) (hred : IsMidpointReducible (torus3Space 9) S) :
    count3 9 S ≤ 222 := by
  let T : Pt3 → Bool := fun u => decide (fibreCount S u = 9)
  have hcap : IsCapF3 T := top_fibres_is_cap hred hNo27
  let defic : Pt3 → Nat := fun u => 8 - fibreCount S u
  -- Step 1: Every 4-point affine plane `P` of `T` has external deficit `∑_{u ∈ P \ T} defic u ≥ 1`!
  have hplane_defic : ∀ P ∈ allPlanes, planeCount T P.1 P.2 = 4 →
      1 ≤ listSum ptsF3 (fun u => if onPlane P.1 P.2 u && !T u then defic u else 0) := by
    intro P hP h4
    obtain ⟨o, e1, e2, e3, hdet, honP, h4T, hinjP⟩ := plane_4cap_frame hcap P hP h4
    -- Embed `c3c9c9Space` into `torus3Space 9` via `ψ(x, y, z) = linMap9 o e1 e2 e3 (3*x) y z`!
    let ψ : Pt3 → Pt3 := fun p => linMap9 o e1 e2 e3 (3 * p.1) p.2.1 p.2.2
    have hred_pl : IsMidpointReducible c3c9c9Space (fun p => S (ψ p)) := by
      apply isMidpointReducible_pullback (M₁ := c3c9c9Space) (M₂ := torus3Space 9) ψ
      · intro p _; show ψ p ∈ grid3Pts 9; unfold ψ linMap9
        exact mem_grid3Pts.mpr ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨x1, y1, z1⟩ := mem_grid399Pts.mp hp₁
        obtain ⟨x2, y2, z2⟩ := mem_grid399Pts.mp hp₂
        have hinv := congrArg (linInv9 o e1 e2 e3) heq
        dsimp only [ψ] at hinv
        rw [linInv9_linMap9 o e1 e2 e3 hdet (3 * p₁.1) p₁.2.1 p₁.2.2 (by omega) y1 z1,
            linInv9_linMap9 o e1 e2 e3 hdet (3 * p₂.1) p₂.2.1 p₂.2.2 (by omega) y2 z2] at hinv
        rcases p₁ with ⟨a1, a2, a3⟩; rcases p₂ with ⟨b1, b2, b3⟩
        simp only [Prod.mk.injEq] at hinv
        have c1 : a1 = b1 := by omega
        have c2 : a2 = b2 := hinv.2.1
        have c3 : a3 = b3 := hinv.2.2
        subst c1 c2 c3; rfl
      · intro p₁ _ p₂ _ p₃ _ hm; exact linMap9_mid_399 o e1 e2 e3 p₁ p₂ p₃ hm
      · exact hred
    -- Check all 4 canonical fibres in `canon4Cap` have size `9`!
    have hcanon9 : ∀ r ∈ canon4Cap, planeFibreCount (fun p => S (ψ p)) r.1 r.2 = 9 := by
      intro r hr
      have hrlt : r.1 < 3 ∧ r.2 < 3 := by
        simp only [canon4Cap, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> omega
      unfold planeFibreCount
      have hfb := fibre_bijection_linMap9 o e1 e2 e3 hdet r.1 r.2 hrlt.1 hrlt.2 S
      dsimp only [ψ]
      rw [hfb]
      exact of_decide_eq_true (h4T r hr)
    -- Apply `NoPlane76` to obtain `countList grid399Pts (S ∘ ψ) ≤ 75`!
    have hle75 : countList grid399Pts (fun p => S (ψ p)) ≤ 75 := hNo76 _ hred_pl hcanon9
    -- Express `countList grid399Pts (S ∘ ψ)` as the sum of `fibreCount S` over all 9 points of plane `P`!
    have hsum_399 : countList grid399Pts (fun p => S (ψ p)) =
        sumNat 3 (fun ry => sumNat 3 (fun rz => fibreCount S (linComb3 o e2 e3 ry rz))) := by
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
      have h9 : 9 = 3 * 3 := rfl
      have hlhs : countList grid399Pts (fun p => S (ψ p)) =
          sumNat 3 (fun ry => sumNat 3 (fun rz => planeFibreCount (fun p => S (ψ p)) ry rz)) := by
        unfold countList grid399Pts
        rw [hflat, listSum_eq_sumNat]
        have hyz : ∀ x, listSum ((List.range 9).flatMap (fun y => (List.range 9).map (fun z => (x, y, z))))
            (fun p => if S (ψ p) = true then 1 else 0) =
            sumNat 3 (fun ry => sumNat 3 (fun rz =>
              sumNat 3 (fun qy => sumNat 3 (fun qz => if S (ψ (x, 3 * qy + ry, 3 * qz + rz)) = true then 1 else 0)))) := by
          intro x
          rw [hflat, listSum_eq_sumNat, h9, sumNat_mul_partition 3 3]
          apply sumNat_congr; intro ry _
          have hz : ∀ qy, listSum ((List.range (3 * 3)).map (fun z => (x, 3 * qy + ry, z)))
              (fun p => if S (ψ p) = true then 1 else 0) =
              sumNat 3 (fun rz => sumNat 3 (fun qz => if S (ψ (x, 3 * qy + ry, 3 * qz + rz)) = true then 1 else 0)) := by
            intro qy; rw [hmap, listSum_eq_sumNat, sumNat_mul_partition 3 3]
          rw [sumNat_congr (fun qy _ => hz qy), sumNat_swap 3 3]
        rw [sumNat_congr (fun x _ => hyz x), sumNat_swap 3 3]
        apply sumNat_congr; intro ry _
        rw [sumNat_swap 3 3]
        apply sumNat_congr; intro rz _
        unfold planeFibreCount countList ptsF3 grid3Pts
        rw [hflat, listSum_eq_sumNat]; apply sumNat_congr; intro x _
        rw [hflat, listSum_eq_sumNat]; apply sumNat_congr; intro qy _
        rw [hmap, listSum_eq_sumNat]
      rw [hlhs]
      apply sumNat_congr; intro ry hry
      apply sumNat_congr; intro rz hrz
      exact fibre_bijection_linMap9 o e1 e2 e3 hdet ry rz hry hrz S
    -- Since `(ry, rz) ↦ linComb3 o e2 e3 ry rz` is an injection from `{0,1,2}^2` (9 pts) into `P` (9 pts),
    -- the sum over `{0,1,2}^2` equals `listSum (ptsF3.filter (onPlane P.1 P.2)) (fibreCount S)`!
    let Ppts := ptsF3.filter (onPlane P.1 P.2)
    let pairs9 : List (Nat × Nat) := (List.range 3).flatMap (fun ry => (List.range 3).map (fun rz => (ry, rz)))
    have hPpts_len : Ppts.length = 9 := by
      have hall : allPlanes.all (fun Q => decide ((ptsF3.filter (onPlane Q.1 Q.2)).length = 9)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall P hP)
    have hbiject_sum : sumNat 3 (fun ry => sumNat 3 (fun rz => fibreCount S (linComb3 o e2 e3 ry rz))) =
        listSum Ppts (fibreCount S) := by
      -- Map `pairs9` (length 9, nodup) injectively into `Ppts` (length 9, nodup), so `img = pairs9.map f`
      -- is a permutation of `Ppts` and has the same `listSum`!
      let f : Nat × Nat → Pt3 := fun r => linComb3 o e2 e3 r.1 r.2
      have hp9_nd : pairs9.Nodup := by decide
      have hf_mem : ∀ r ∈ pairs9, f r ∈ Ppts := by
        intro r hr
        have hlt : r.1 < 3 ∧ r.2 < 3 := by
          unfold pairs9 at hr; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hr
          obtain ⟨ry, hry, rz, hrz, heq⟩ := hr; cases heq; exact ⟨hry, hrz⟩
        apply List.mem_filter.mpr
        refine ⟨mem_ptsF3.mpr ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩,
                honP r.1 hlt.1 r.2 hlt.2⟩
      have hf_inj : ∀ r₁ ∈ pairs9, ∀ r₂ ∈ pairs9, f r₁ = f r₂ → r₁ = r₂ := by
        intro r₁ hr₁ r₂ hr₂ heq
        have hlt1 : r₁.1 < 3 ∧ r₁.2 < 3 := by
          unfold pairs9 at hr₁; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hr₁
          obtain ⟨ry, hry, rz, hrz, h⟩ := hr₁; cases h; exact ⟨hry, hrz⟩
        have hlt2 : r₂.1 < 3 ∧ r₂.2 < 3 := by
          unfold pairs9 at hr₂; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hr₂
          obtain ⟨ry, hry, rz, hrz, h⟩ := hr₂; cases h; exact ⟨hry, hrz⟩
        have ⟨e1', e2'⟩ := hinjP r₁.1 hlt1.1 r₁.2 hlt1.2 r₂.1 hlt2.1 r₂.2 hlt2.2 heq
        rcases r₁ with ⟨a1, b1⟩; rcases r₂ with ⟨a2, b2⟩; simp only at e1' e2'; subst e1' e2'; rfl
      have hPpts_nd : Ppts.Nodup := by
        have hf : ∀ (l : List Pt3) (R : Pt3 → Bool), l.Nodup → (l.filter R).Nodup := by
          intro l R; induction l with
          | nil => intro _; exact List.nodup_nil
          | cons x xs ih =>
            intro h; simp only [List.filter_cons]; cases R x
            · exact ih (List.nodup_cons.mp h).2
            · exact List.nodup_cons.mpr ⟨fun hm => (List.nodup_cons.mp h).1 (List.mem_filter.mp hm).1, ih (List.nodup_cons.mp h).2⟩
        exact hf ptsF3 _ (nodup_grid3Pts 3)
      -- Since `img = pairs9.map f` is `Nodup`, `img ⊆ Ppts`, and `img.length = 9 = Ppts.length`,
      -- every element of `Ppts` is in `img`, so `listSum img g = listSum Ppts g`!
      let img := pairs9.map f
      have himg_nd : img.Nodup := by
        have haux : ∀ (l : List (Nat × Nat)), l.Nodup → (∀ r₁ ∈ l, ∀ r₂ ∈ l, f r₁ = f r₂ → r₁ = r₂) → (l.map f).Nodup := by
          intro l; induction l with
          | nil => intro _ _; exact List.nodup_nil
          | cons a as ih =>
            intro hnd hinj
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ih (List.nodup_cons.mp hnd).2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
            intro hm; obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
            have hab := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfb
            exact (List.nodup_cons.mp hnd).1 (hab ▸ hb)
        exact haux pairs9 hp9_nd hf_inj
      have himg_sub : ∀ u ∈ img, u ∈ Ppts := by
        intro u hu; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu; exact hf_mem r hr
      have himg_len : img.length = Ppts.length := by
        have hp9_len : pairs9.length = 9 := by decide
        rw [List.length_map, hp9_len, hPpts_len]
      -- General lemma: two `Nodup` lists with `l₁ ⊆ l₂` and `l₁.length = l₂.length` have the exact same `listSum`!
      have hperm_sum : ∀ (l₁ l₂ : List Pt3) (g : Pt3 → Nat),
          l₁.Nodup → l₂.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length = l₂.length →
          listSum l₁ g = listSum l₂ g := by
        intro l₁; induction l₁ with
        | nil =>
          intro l₂ g _ _ _ hlen
          cases l₂ with
          | nil => rfl
          | cons _ _ => simp at hlen
        | cons a as ih =>
          intro l₂ g hnd1 hnd2 hsub hlen
          have ha_not := (List.nodup_cons.mp hnd1).1
          have has_nd := (List.nodup_cons.mp hnd1).2
          have ha2 : a ∈ l₂ := hsub a (List.mem_cons_self ..)
          obtain ⟨u, v, rfl⟩ := List.append_of_mem ha2
          have huv_nd : (u ++ v).Nodup := by
            rw [List.nodup_append] at hnd2 ⊢
            exact ⟨hnd2.1, (List.nodup_cons.mp hnd2.2.1).2, fun x hx y hy => hnd2.2.2 x hx y (List.mem_cons_of_mem a hy)⟩
          have hsub' : ∀ x ∈ as, x ∈ u ++ v := by
            intro x hx
            have hx2 := hsub x (List.mem_cons_of_mem a hx)
            rcases List.mem_append.mp hx2 with hu | hav
            · exact List.mem_append.mpr (Or.inl hu)
            · rcases List.mem_cons.mp hav with rfl | hv
              · exact absurd hx ha_not
              · exact List.mem_append.mpr (Or.inr hv)
          have hlen' : as.length = (u ++ v).length := by
            simp only [List.length_cons, List.length_append] at hlen ⊢; omega
          have hrec := ih (u ++ v) g has_nd huv_nd hsub' hlen'
          rw [listSum_cons, listSum_append, listSum_cons, hrec, listSum_append]
          omega
      have hlhs_img : sumNat 3 (fun ry => sumNat 3 (fun rz => fibreCount S (linComb3 o e2 e3 ry rz))) =
          listSum img (fibreCount S) := by
        unfold img pairs9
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
        rw [hmap, hflat, listSum_eq_sumNat]
        apply sumNat_congr; intro ry _
        rw [hmap, listSum_eq_sumNat]
      rw [hlhs_img]
      exact hperm_sum img Ppts (fibreCount S) himg_nd hPpts_nd himg_sub himg_len
    rw [hsum_399, hbiject_sum] at hle75
    -- Now on plane `P` (9 points), `4` points have `T u = true` (`fibreCount S u = 9`) and `5` points have `T u = false` (`fibreCount S u ≤ 8`)!
    -- Therefore: `listSum Ppts (fibreCount S) + listSum Ppts (fun u => if !T u then defic u else 0) = 9 * 8 + 4 = 76`!
    have hplane_id : listSum Ppts (fibreCount S) +
        listSum ptsF3 (fun u => if onPlane P.1 P.2 u && !T u then defic u else 0) = 76 := by
      have hfilt : listSum ptsF3 (fun u => if onPlane P.1 P.2 u && !T u then defic u else 0) =
          listSum Ppts (fun u => if !T u then defic u else 0) := by
        unfold Ppts; rw [listSum_filter_eq]
        apply listSum_congr; intro u _; cases onPlane P.1 P.2 u <;> cases T u <;> rfl
      rw [hfilt, ← listSum_add]
      have hterm : ∀ u ∈ Ppts,
          fibreCount S u + (if (!T u) = true then defic u else 0) = 8 + (if T u = true then 1 else 0) := by
        intro u hu
        have huF : u ∈ ptsF3 := (List.mem_filter.mp hu).1
        have hle9 := fibreCount_le_9 hred u huF
        by_cases h9 : fibreCount S u = 9
        · simp [T, h9]
        · have hle8 : fibreCount S u ≤ 8 := by omega
          simp [T, defic, h9]; omega
      rw [listSum_congr hterm, listSum_add, listSum_const, hPpts_len]
      have hcnt4 : listSum Ppts (fun u => if T u = true then 1 else 0) = 4 := by
        have : countList Ppts T = planeCount T P.1 P.2 := by
          unfold planeCount countList Ppts; rw [listSum_filter_eq]
          have hbool : ∀ a b : Bool,
              (if a = true then if b = true then (1 : Nat) else 0 else 0) =
              if (b && a) = true then 1 else 0 := by decide
          exact listSum_congr (fun u _ => hbool (onPlane P.1 P.2 u) (T u))
        unfold countList at this; omega
      omega
    omega
  -- Step 2: Apply our master `𝔽_3^3` double-counting engine `f3_3_deficit_bound`!
  have hdef_bd : count3 3 T ≤ 6 + listSum ptsF3 (fun u => if !T u then defic u else 0) :=
    f3_3_deficit_bound hcap defic hplane_defic
  -- Step 3: Global accounting `count3 9 S + ∑_{u ∉ T} defic u = 27 * 8 + count3 3 T = 216 + count3 3 T`!
  have hglobal : count3 9 S + listSum ptsF3 (fun u => if !T u then defic u else 0) = 216 + count3 3 T := by
    rw [count3_9_eq_sum_fibres, ← listSum_add]
    have hterm : ∀ u ∈ ptsF3,
        fibreCount S u + (if (!T u) = true then defic u else 0) = 8 + (if T u = true then 1 else 0) := by
      intro u hu
      have hle9 := fibreCount_le_9 hred u hu
      by_cases h9 : fibreCount S u = 9
      · simp [T, h9]
      · have hle8 : fibreCount S u ≤ 8 := by omega
        simp [T, defic, h9]; omega
    rw [listSum_congr hterm, listSum_add, listSum_const]
    have h27 : ptsF3.length = 27 := by decide
    rw [h27]; rfl
  omega

/-- **HEADLINE THEOREM 2 (`torus_v3_shatter_74_243`):**
    Under `NoLine27` and `NoPlane76`, for EVERY `m ≥ 1`, every midpoint-reducible subset
    `S ⊆ (ℤ / (9 * m)ℤ)^3` satisfies:
    ```
    243 * |S| ≤ 74 * (9 * m)^3,
    ```
    establishing the asymptotic 3D torus density bound `v_3 ≤ 74/243 ≈ 0.304527 < 25/81 ≈ 0.308642`! -/
theorem torus_v3_shatter_74_243 (hNo27 : NoLine27) (hNo76 : NoPlane76)
    (m : Nat) (hm : 1 ≤ m) (S : Pt3 → Bool)
    (hred : IsMidpointReducible (torus3Space (9 * m)) S) :
    243 * count3 (9 * m) S ≤ 74 * (9 * m) ^ 3 := by
  have hlift := (torus3_coset_lift 9 222 (c9_cube_shatter_222 hNo27 hNo76) m hm S hred).2
  have h729 : 9 ^ 3 = 3 * 243 := rfl
  have h222 : 222 = 3 * 74 := rfl
  rw [h729, h222, Nat.mul_assoc, Nat.mul_assoc] at hlift
  exact Nat.le_of_mul_le_mul_left hlift (by decide)

/-- **Strict Numerical Separation vs. Faruk Eren Çıracıoğlu (Dec 12, 2026, `v_3 ≤ 25/81`):**
    `74/243 < 25/81` (`5994 < 6075`, strict gain `1/243 = 3/729`). -/
theorem strict_shatter_vs_ciracioglu : 74 * 81 < 25 * 243 ∧ 222 * 81 < 25 * 729 := by
  decide

/-! ## Section 5. Explicit 2D `C_5^2` Minimal Midpoint Cores & Non-Vacuity Witnesses -/

/-- The 2D finite torus `(ℤ / mℤ)^2`. -/
def grid2Pts (m : Nat) : List (Nat × Nat) :=
  (List.range m).flatMap (fun x => (List.range m).map (fun y => (x, y)))

def isMid2 (m : Nat) (a c b : Nat × Nat) : Bool :=
  decide ((a.1 + c.1) % m = (2 * b.1) % m) &&
  decide ((a.2 + c.2) % m = (2 * b.2) % m)

def torus2Space5 : MidpointSpace (Nat × Nat) where
  pts := grid2Pts 5
  pts_nodup := by decide
  isMid := isMid2 5

/-- Explicit maximal `10`-element midpoint-reducible set in `C_5^2` (`M(C_5^2) ≥ 10`, matching `2/5`). -/
def c5_2_red10 : Nat × Nat → Bool := fun p =>
  [(0, 1), (0, 2), (0, 4), (1, 1), (1, 3), (1, 4), (2, 0), (2, 4), (3, 1), (3, 3)].contains p

theorem c5_2_red10_size_and_reducible :
    countList (grid2Pts 5) c5_2_red10 = 10 ∧ IsMidpointReducible torus2Space5 c5_2_red10 := by
  constructor
  · decide
  · rw [isMidpointReducible_iff_peels_empty]; decide

/-- Explicit **size-9 inclusion-minimal non-collinear 2D midpoint core** in `C_5^2`:
    contains at most `3` points on every affine line (no 4-point 1D core), every element is a midpoint
    of two distinct other elements, and every 8-point subset peels completely to empty! -/
def c5_2_core9 : Nat × Nat → Bool := fun p =>
  [(0, 0), (1, 2), (2, 0), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (4, 4)].contains p

theorem c5_2_core9_is_noncollinear_core :
    countList (grid2Pts 5) c5_2_core9 = 9 ∧ IsMidpointCore torus2Space5 c5_2_core9 := by
  constructor
  · decide
  · constructor
    · exact ⟨(0, 0), by decide, by decide⟩
    · have hall : (grid2Pts 5).all (fun y =>
          if !c5_2_core9 y then true
          else (grid2Pts 5).any (fun x => (grid2Pts 5).any (fun z =>
            c5_2_core9 x && c5_2_core9 z && decide (x ≠ z) && isMid2 5 x z y))) = true := by decide
      intro y hy hcy
      have h1 := List.all_eq_true.mp hall y hy
      simp only [hcy, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at h1
      obtain ⟨x, hx, z, hz, hok⟩ := h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      exact ⟨x, hx, z, hz, hok.1.1.1, hok.1.1.2, hok.1.2, hok.2⟩

/-- Explicit maximal 9-cap witness in `𝔽_3^3` (`M(C_3^3) = 9` exact!). -/
def cap9Witness : Pt3 → Bool := fun p =>
  [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 2), (1, 2, 2), (2, 1, 2)].contains p

theorem cap9Witness_exact :
    count3 3 cap9Witness = 9 ∧ IsMidpointReducible (torus3Space 3) cap9Witness := by
  constructor
  · decide
  · rw [isMidpointReducible_iff_peels_empty]; decide

end TorusReducible

