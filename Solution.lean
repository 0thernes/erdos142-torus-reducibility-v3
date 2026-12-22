/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

PALOMAR SOLUTION FILE (`Solution.lean`) — Pillar 2 (v2.0.0).
Discharges all 11 headline targets (9 selected + 2 auxiliary) from `Challenge.lean` with byte-exact signatures,
zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, and standard axioms only.
-/
module

public import TorusReducible

@[expose] public section

namespace TorusReducible.Palomar

abbrev Pt3 := Nat × Nat × Nat

def listSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldl (fun acc x => acc + f x) 0

def countList {α : Type} (l : List α) (P : α → Bool) : Nat :=
  listSum l (fun x => if P x then 1 else 0)

def grid3Pts (m : Nat) : List Pt3 :=
  (List.range m).flatMap (fun x =>
    (List.range m).flatMap (fun y =>
      (List.range m).map (fun z => (x, y, z))))

def grid339Pts : List Pt3 :=
  (List.range 3).flatMap (fun x =>
    (List.range 3).flatMap (fun y =>
      (List.range 9).map (fun z => (x, y, z))))

def grid399Pts : List Pt3 :=
  (List.range 3).flatMap (fun x =>
    (List.range 9).flatMap (fun y =>
      (List.range 9).map (fun z => (x, y, z))))

def grid2Pts (m : Nat) : List (Nat × Nat) :=
  (List.range m).flatMap (fun x => (List.range m).map (fun y => (x, y)))

def isMid3 (m : Nat) (a c b : Pt3) : Bool :=
  decide ((a.1 + c.1) % m = (2 * b.1) % m) &&
  decide ((a.2.1 + c.2.1) % m = (2 * b.2.1) % m) &&
  decide ((a.2.2 + c.2.2) % m = (2 * b.2.2) % m)

def isMid339 (a c b : Pt3) : Bool :=
  decide ((a.1 + c.1) % 3 = (2 * b.1) % 3) &&
  decide ((a.2.1 + c.2.1) % 3 = (2 * b.2.1) % 3) &&
  decide ((a.2.2 + c.2.2) % 9 = (2 * b.2.2) % 9)

def isMid399 (a c b : Pt3) : Bool :=
  decide ((a.1 + c.1) % 3 = (2 * b.1) % 3) &&
  decide ((a.2.1 + c.2.1) % 9 = (2 * b.2.1) % 9) &&
  decide ((a.2.2 + c.2.2) % 9 = (2 * b.2.2) % 9)

def isMid2 (m : Nat) (a c b : Nat × Nat) : Bool :=
  decide ((a.1 + c.1) % m = (2 * b.1) % m) &&
  decide ((a.2 + c.2) % m = (2 * b.2) % m)

def IsCoreOn {α : Type} (pts : List α) (isMid : α → α → α → Bool) (K : α → Bool) : Prop :=
  (∃ y ∈ pts, K y = true) ∧
  ∀ y ∈ pts, K y = true →
    ∃ x ∈ pts, ∃ z ∈ pts, K x = true ∧ K z = true ∧ x ≠ z ∧ isMid x z y = true

def IsReducibleOn {α : Type} (pts : List α) (isMid : α → α → α → Bool) (S : α → Bool) : Prop :=
  ∀ K : α → Bool, (∀ x ∈ pts, K x = true → S x = true) → ¬ IsCoreOn pts isMid K

def peelStepOn {α : Type} [DecidableEq α] (pts : List α) (isMid : α → α → α → Bool)
    (S : α → Bool) (y : α) : Bool :=
  S y && pts.any (fun x => S x && pts.any (fun z => S z && decide (x ≠ z) && isMid x z y))

def peelIterOn {α : Type} [DecidableEq α] (pts : List α) (isMid : α → α → α → Bool) :
    Nat → (α → Bool) → (α → Bool)
  | 0, S => S
  | k + 1, S => peelIterOn pts isMid k (peelStepOn pts isMid S)

def count3 (m : Nat) (S : Pt3 → Bool) : Nat := countList (grid3Pts m) S

def canon4Cap : List (Nat × Nat) := [(0, 0), (0, 1), (1, 0), (1, 1)]

def planeFibreCount (S : Pt3 → Bool) (ry rz : Nat) : Nat :=
  countList (grid3Pts 3) (fun p => S (p.1, 3 * p.2.1 + ry, 3 * p.2.2 + rz))

def NoLine27 : Prop :=
  ∀ S : Pt3 → Bool, IsReducibleOn grid339Pts isMid339 S → countList grid339Pts S ≤ 26

def NoPlane76 : Prop :=
  ∀ S : Pt3 → Bool, IsReducibleOn grid399Pts isMid399 S →
    (∀ r ∈ canon4Cap, planeFibreCount S r.1 r.2 = 9) →
    countList grid399Pts S ≤ 75

def cap9Witness : Pt3 → Bool := fun p =>
  [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 2), (1, 2, 2), (2, 1, 2)].contains p

def c5_2_red10 : Nat × Nat → Bool := fun p =>
  [(0, 1), (0, 2), (0, 4), (1, 1), (1, 3), (1, 4), (2, 0), (2, 4), (3, 1), (3, 3)].contains p

def c5_2_core9 : Nat × Nat → Bool := fun p =>
  [(0, 0), (1, 2), (2, 0), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (4, 4)].contains p

/-! ### Definitional bridges to `TorusReducible` -/

private theorem peelIter_bridge {α : Type} [DecidableEq α] (M : TorusReducible.MidpointSpace α) :
    ∀ k S, peelIterOn M.pts M.isMid k S = TorusReducible.peelIter M k S
  | 0, _ => rfl
  | k + 1, S => peelIter_bridge M k (TorusReducible.peelStep M S)

/-! ### Headline Theorems (11 Targets — Byte-Exact Match to `Challenge.lean`) -/

/-- Target 1: Exact equivalence between core-free reducibility and iterative peeling on `(ℤ/mℤ)^3`. -/
theorem isMidpointReducible_iff_peels_empty_3 (m : Nat) (S : Pt3 → Bool) :
    IsReducibleOn (grid3Pts m) (isMid3 m) S ↔
      countList (grid3Pts m) (peelIterOn (grid3Pts m) (isMid3 m) (grid3Pts m).length S) = 0 := by
  have h := TorusReducible.isMidpointReducible_iff_peels_empty (TorusReducible.torus3Space m) S
  rw [← peelIter_bridge (TorusReducible.torus3Space m)] at h
  exact h

/-- Target 2: Pure double-counting upper bound `M((ℤ/3ℤ)^3) ≤ 9` (zero `bv_decide`). -/
theorem reducible_F3_3_le_9 (T : Pt3 → Bool)
    (hred : IsReducibleOn (grid3Pts 3) (isMid3 3) T) :
    count3 3 T ≤ 9 :=
  TorusReducible.reducible_F3_3_le_9 hred

/-- Target 3: Exactness witness `M((ℤ/3ℤ)^3) = 9`. -/
theorem cap9Witness_exact :
    count3 3 cap9Witness = 9 ∧ IsReducibleOn (grid3Pts 3) (isMid3 3) cap9Witness :=
  TorusReducible.cap9Witness_exact

/-- Target 4: **HEADLINE SHATTER** `M((ℤ/9ℤ)^3) ≤ 222` from `NoPlane76` alone (`NoLine27` is 100% Lean-kernel proved!). -/
theorem c9_cube_shatter_222 (hNo76 : NoPlane76)
    (S : Pt3 → Bool) (hred : IsReducibleOn (grid3Pts 9) (isMid3 9) S) :
    count3 9 S ≤ 222 :=
  TorusReducible.c9_cube_shatter_222_only76 hNo76 S hred

/-- Target 5: **ALL-MULTIPLES TORUS LIFT** `243 * |S| ≤ 74 * (9 * m)^3` (`v_3 ≤ 74/243`) for all `m ≥ 1` from `NoPlane76` alone. -/
theorem torus_v3_shatter_74_243 (hNo76 : NoPlane76)
    (m : Nat) (hm : 1 ≤ m) (S : Pt3 → Bool)
    (hred : IsReducibleOn (grid3Pts (9 * m)) (isMid3 (9 * m)) S) :
    243 * count3 (9 * m) S ≤ 74 * (9 * m) ^ 3 :=
  TorusReducible.torus_v3_shatter_74_243_only76 hNo76 m hm S hred

/-- Target 6: Strict rational separation beating Çıracıoğlu's `25/81` world record by `1/243`. -/
theorem strict_shatter_vs_ciracioglu : 74 * 81 < 25 * 243 ∧ 222 * 81 < 25 * 729 :=
  TorusReducible.strict_shatter_vs_ciracioglu

/-- Target 7: Explicit `C_5^2` size-10 maximal reducible set and size-9 non-collinear minimal 2D core. -/
theorem c5_2_witnesses_and_noncollinear_core :
    countList (grid2Pts 5) c5_2_red10 = 10 ∧
    IsReducibleOn (grid2Pts 5) (isMid2 5) c5_2_red10 ∧
    countList (grid2Pts 5) c5_2_core9 = 9 ∧
    IsCoreOn (grid2Pts 5) (isMid2 5) c5_2_core9 :=
  ⟨TorusReducible.c5_2_red10_size_and_reducible.1,
   TorusReducible.c5_2_red10_size_and_reducible.2,
   TorusReducible.c5_2_core9_is_noncollinear_core.1,
   TorusReducible.c5_2_core9_is_noncollinear_core.2⟩

/-- Target 8: **UNCONDITIONAL PURE-KERNEL OBSTRUCTION** `NoLine27` (`M(C_3^2 × C_9) ≤ 26`). -/
theorem noLine27_unconditional : NoLine27 :=
  TorusReducible.noLine27_proved

/-- Target 9: **UNCONDITIONAL PURE-KERNEL OBSTRUCTION** `NoPlane76` (`M(C_3 × C_9^2) ≤ 75` under four 9-cap corner fibres). -/
theorem noPlane76_unconditional : NoPlane76 :=
  TorusReducible.Plane.Closure.noPlane76_unconditional

/-- Target 10: **UNCONDITIONAL HEADLINE SHATTER** `M((ℤ/9ℤ)^3) ≤ 222` (zero external hypotheses). -/
theorem c9_cube_shatter_222_unconditional
    (S : Pt3 → Bool) (hred : IsReducibleOn (grid3Pts 9) (isMid3 9) S) :
    count3 9 S ≤ 222 :=
  TorusReducible.Plane.Closure.c9_cube_shatter_222_unconditional S hred

/-- Target 11: **UNCONDITIONAL ALL-MULTIPLES TORUS LIFT** `243 * |S| ≤ 74 * (9 * m)^3` (`v_3 ≤ 74/243`) for all `m ≥ 1` (zero external hypotheses). -/
theorem torus_v3_shatter_74_243_unconditional
    (m : Nat) (hm : 1 ≤ m) (S : Pt3 → Bool)
    (hred : IsReducibleOn (grid3Pts (9 * m)) (isMid3 (9 * m)) S) :
    243 * count3 (9 * m) S ≤ 74 * (9 * m) ^ 3 :=
  TorusReducible.Plane.Closure.torus_v3_shatter_74_243_unconditional m hm S hred

end TorusReducible.Palomar
