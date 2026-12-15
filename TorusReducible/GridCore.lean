module

@[expose] public section

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

# Midpoint Reducibility Core and Discrete Torus Quotient-Coset Bridge

Zero-Mathlib, zero-`sorry`, zero-`bv_decide`, zero-`native_decide` Lean 4.35.0
foundation for midpoint-reducible sets on finite cyclic grids `(ℤ / mℤ)^d`
(and mixed grids `C_3^2 × C_9`, `C_3 × C_9 × C_9`).

Provides:
1. Exact core-free definition `IsMidpointReducible` and proof of exact equivalence
   with iterative peeling to `∅` (`isMidpointReducible_iff_peels_empty`).
2. Hereditary monotonicity (`isMidpointReducible_subset`), automorphism invariance
   (`isMidpointReducible_of_equiv`), and exact cardinality accounting.
3. Unconditional Coset-Averaging Torus Density Lift (`torus3_coset_lift`):
   any upper bound `|S| ≤ B` on midpoint-reducible subsets of `(ℤ / qℤ)^3` lifts
   unconditionally to `(ℤ / (q * m)ℤ)^3` with `q^3 * |S| ≤ B * (q * m)^3` for all `m ≥ 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TorusReducible

/-! ## Section 1. Finite Grid Enumeration & Cardinality Helpers -/

/-- Sum of `f i` for `i = 0, ..., n - 1`. -/
def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

theorem sumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumNat_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [sumNat]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m))

theorem sumNat_const (n c : Nat) : sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat, ih, Nat.succ_mul]

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumNat, ih]; omega

theorem sumNat_mul_left (n c : Nat) (f : Nat → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih => simp only [sumNat, ih, Nat.mul_add]

theorem sumNat_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumNat m (fun i => sumNat n (fun j => f i j)) =
      sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumNat, sumNat_const]
  | succ m ih => simp only [sumNat, ih, sumNat_add]

/-- Flatten a `List`-based sum cleanly. -/
def listSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldl (fun acc x => acc + f x) 0

theorem listSum_nil {α : Type} (f : α → Nat) : listSum [] f = 0 := rfl

private theorem foldl_add_init {α : Type} (l : List α) (f : α → Nat) (a : Nat) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + f x), ih (f x)]
    omega

theorem listSum_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    listSum (x :: xs) f = f x + listSum xs f := by
  unfold listSum
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_init xs f (f x)

theorem listSum_append {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    listSum (l₁ ++ l₂) f = listSum l₁ f + listSum l₂ f := by
  induction l₁ with
  | nil => simp [listSum_nil]
  | cons x xs ih =>
    rw [List.cons_append, listSum_cons, listSum_cons, ih]
    omega

theorem listSum_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [listSum_cons, listSum_cons, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem listSum_le {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : listSum l f ≤ listSum l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [listSum_cons, listSum_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem listSum_add {α : Type} (l : List α) (f g : α → Nat) :
    listSum l (fun x => f x + g x) = listSum l f + listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [listSum_cons, listSum_cons, listSum_cons, ih]; omega

theorem listSum_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    listSum l (fun x => c * f x) = c * listSum l f := by
  induction l with
  | nil => simp [listSum_nil]
  | cons x xs ih => rw [listSum_cons, listSum_cons, ih, Nat.mul_add]

theorem listSum_const {α : Type} (l : List α) (c : Nat) :
    listSum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [listSum_nil]
  | cons x xs ih =>
    rw [listSum_cons, ih, List.length_cons]
    have : (xs.length + 1) * c = c + xs.length * c := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

theorem listSum_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    listSum la (fun a => listSum lb (fun b => f a b)) =
      listSum lb (fun b => listSum la (fun a => f a b)) := by
  induction la with
  | nil =>
    rw [listSum_nil]
    have h0 : listSum lb (fun b => listSum ([] : List α) (fun a => f a b)) = 0 := by
      rw [listSum_congr (fun _ _ => listSum_nil _), listSum_const, Nat.mul_zero]
    exact h0.symm
  | cons x xs ih =>
    rw [listSum_cons, ih]
    rw [← listSum_add]
    exact listSum_congr (fun b _ => (listSum_cons x xs (fun a => f a b)).symm)

theorem listSum_eq_sumNat {n : Nat} (f : Nat → Nat) :
    listSum (List.range n) f = sumNat n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, listSum_append, ih, listSum_cons, listSum_nil]
    simp [sumNat]

theorem listSum_filter_eq {α : Type} (l : List α) (P : α → Bool) (f : α → Nat) :
    listSum (l.filter P) f = listSum l (fun x => if P x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hpx : P x
    · simp only [hpx, Bool.false_eq_true, ↓reduceIte, listSum_cons, ih, Nat.zero_add]
    · simp only [hpx, ↓reduceIte, listSum_cons, ih]

/-- Count elements of a list satisfying predicate `P`. -/
def countList {α : Type} (l : List α) (P : α → Bool) : Nat :=
  listSum l (fun x => if P x then 1 else 0)

theorem countList_le_length {α : Type} (l : List α) (P : α → Bool) :
    countList l P ≤ l.length := by
  unfold countList
  have h := listSum_le (l := l) (f := fun x => if P x then 1 else 0) (g := fun _ => 1)
    (fun x _ => by cases P x <;> decide)
  rw [listSum_const, Nat.mul_one] at h
  exact h

theorem countList_mono {α : Type} (l : List α) {P Q : α → Bool}
    (h : ∀ x ∈ l, P x = true → Q x = true) : countList l P ≤ countList l Q := by
  apply listSum_le
  intro x hx
  cases hpx : P x
  · exact Nat.zero_le _
  · rw [h x hx hpx]; exact Nat.le_refl 1

theorem countList_eq_zero_iff {α : Type} (l : List α) (P : α → Bool) :
    countList l P = 0 ↔ ∀ x ∈ l, P x = false := by
  induction l with
  | nil => simp [countList, listSum_nil]
  | cons x xs ih =>
    rw [countList, listSum_cons]
    constructor
    · intro h y hy
      cases hpx : P x with
      | true => rw [hpx] at h; simp at h
      | false =>
        rw [hpx] at h; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hpx
        · exact (ih.mp h) y hy'
    · intro hall
      have hx : P x = false := hall x (List.mem_cons_self ..)
      rw [hx]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih.mpr (fun y hy => hall y (List.mem_cons_of_mem x hy))

theorem countList_pos_iff {α : Type} (l : List α) (P : α → Bool) :
    0 < countList l P ↔ ∃ x ∈ l, P x = true := by
  constructor
  · intro hpos
    by_cases h : ∀ x ∈ l, P x = false
    · have h0 := (countList_eq_zero_iff l P).mpr h
      omega
    · have hex : ∀ xs : List α, (¬∀ x ∈ xs, P x = false) → ∃ x ∈ xs, P x = true := by
        intro xs
        induction xs with
        | nil => intro h'; exfalso; exact h' (fun _ hx => by cases hx)
        | cons a as iha =>
          intro h'
          cases hpa : P a with
          | true => exact ⟨a, List.mem_cons_self .., hpa⟩
          | false =>
            have hsub : ¬(∀ x ∈ as, P x = false) := by
              intro hall; apply h'; intro y hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hpa
              · exact hall y hy'
            obtain ⟨b, hb, hpb⟩ := iha hsub
            exact ⟨b, List.mem_cons_of_mem a hb, hpb⟩
      exact hex l h
  · rintro ⟨x, hx, hpx⟩
    by_cases h0 : countList l P = 0
    · have hf := (countList_eq_zero_iff l P).mp h0 x hx
      rw [hpx] at hf; cases hf
    · omega

theorem countList_lt_of_strict_sub {α : Type} (l : List α) {P Q : α → Bool}
    (hle : ∀ x ∈ l, P x = true → Q x = true)
    (x₀ : α) (hx₀ : x₀ ∈ l) (hp₀ : P x₀ = false) (hq₀ : Q x₀ = true) :
    countList l P < countList l Q := by
  induction l with
  | nil => cases hx₀
  | cons a as ih =>
    unfold countList
    rw [listSum_cons, listSum_cons]
    rcases List.mem_cons.mp hx₀ with hxa | htail
    · subst hxa
      rw [hp₀, hq₀]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hrest := countList_mono as (fun y hy => hle y (List.mem_cons_of_mem x₀ hy))
      unfold countList at hrest
      omega
    · have hrest := ih (fun y hy => hle y (List.mem_cons_of_mem a hy)) htail
      have ha : (if P a = true then 1 else 0) ≤ (if Q a = true then 1 else 0) := by
        cases hpa : P a
        · exact Nat.zero_le _
        · rw [hle a (List.mem_cons_self ..) hpa]; exact Nat.le_refl 1
      unfold countList at hrest
      omega

theorem countList_bijection {α β : Type} (la : List α) (lb : List β)
    (hnda : la.Nodup) (hndb : lb.Nodup)
    (f : α → β) (g : β → α)
    (hf_mem : ∀ a ∈ la, f a ∈ lb)
    (hg_mem : ∀ b ∈ lb, g b ∈ la)
    (hfg : ∀ a ∈ la, g (f a) = a)
    (hgf : ∀ b ∈ lb, f (g b) = b)
    (P : α → Bool) (Q : β → Bool)
    (hPQ : ∀ a ∈ la, P a = Q (f a)) :
    countList la P = countList lb Q := by
  -- Bijection via erase induction on `la`
  have haux : ∀ (la' : List α) (lb' : List β),
      la'.Nodup → lb'.Nodup →
      (∀ a ∈ la', f a ∈ lb') →
      (∀ b ∈ lb', g b ∈ la') →
      (∀ a ∈ la', g (f a) = a) →
      (∀ b ∈ lb', f (g b) = b) →
      (∀ a ∈ la', P a = Q (f a)) →
      countList la' P = countList lb' Q := by
    intro la'
    induction la' with
    | nil =>
      intro lb' _ _ _ hg_m _ _ _
      cases lb' with
      | nil => rfl
      | cons b _ => exfalso; exact List.not_mem_nil (hg_m b (List.mem_cons_self ..))
    | cons a as iha =>
      intro lb' hnd1 hnd2 hf_m hg_m hfg_m hgf_m hPQ_m
      have ha_not : a ∉ as := (List.nodup_cons.mp hnd1).1
      have has_nd : as.Nodup := (List.nodup_cons.mp hnd1).2
      have hfa_in : f a ∈ lb' := hf_m a (List.mem_cons_self ..)
      -- Split `lb'` around `f a`
      have hsplit : ∃ u v : List β, lb' = u ++ f a :: v := List.append_of_mem hfa_in
      obtain ⟨u, v, rfl⟩ := hsplit
      have huv_nd : (u ++ v).Nodup := by
        have h1 : (u ++ f a :: v).Nodup := hnd2
        rw [List.nodup_append] at h1 ⊢
        rcases h1 with ⟨hu, hfav, hdisj⟩
        have hfa_v : f a ∉ v := (List.nodup_cons.mp hfav).1
        have hv : v.Nodup := (List.nodup_cons.mp hfav).2
        refine ⟨hu, hv, fun x hx y hy => hdisj x hx y (List.mem_cons_of_mem (f a) hy)⟩
      have hfa_not_uv : f a ∉ u ++ v := by
        have h1 : (u ++ f a :: v).Nodup := hnd2
        rw [List.nodup_append] at h1
        intro hm
        rcases List.mem_append.mp hm with hu | hv
        · exact h1.2.2 (f a) hu (f a) (List.mem_cons_self ..) rfl
        · exact (List.nodup_cons.mp h1.2.1).1 hv
      have hrec := iha (u ++ v) has_nd huv_nd
        (by
          intro x hx
          have hfx := hf_m x (List.mem_cons_of_mem a hx)
          rcases List.mem_append.mp hfx with hu | hfav
          · exact List.mem_append.mpr (Or.inl hu)
          · rcases List.mem_cons.mp hfav with heq | hv
            · exfalso
              have hxa : x = a := by
                have := hfg_m x (List.mem_cons_of_mem a hx)
                rw [heq, hfg_m a (List.mem_cons_self ..)] at this
                exact this.symm
              exact ha_not (hxa ▸ hx)
            · exact List.mem_append.mpr (Or.inr hv))
        (by
          intro b hb
          have hgb := hg_m b (by
            rcases List.mem_append.mp hb with hu | hv
            · exact List.mem_append.mpr (Or.inl hu)
            · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem (f a) hv)))
          rcases List.mem_cons.mp hgb with heq | hmem
          · exfalso
            have hbf : b = f a := by
              have h1 := hgf_m b (by
                rcases List.mem_append.mp hb with hu | hv
                · exact List.mem_append.mpr (Or.inl hu)
                · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem (f a) hv)))
              rw [heq] at h1; exact h1.symm
            exact hfa_not_uv (hbf ▸ hb)
          · exact hmem)
        (fun x hx => hfg_m x (List.mem_cons_of_mem a hx))
        (fun b hb => hgf_m b (by
          rcases List.mem_append.mp hb with hu | hv
          · exact List.mem_append.mpr (Or.inl hu)
          · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem (f a) hv))))
        (fun x hx => hPQ_m x (List.mem_cons_of_mem a hx))
      unfold countList at hrec ⊢
      rw [listSum_cons, listSum_append, listSum_cons, ← hPQ_m a (List.mem_cons_self ..)]
      rw [listSum_append] at hrec
      omega
  exact haux la lb hnda hndb hf_mem hg_mem hfg hgf hPQ

/-! ## Section 2. Abstract Finite Midpoint Spaces & Equivalence of Core-Free vs Peeling -/

/-- A finite midpoint space `(pts, isMid)` with duplicate-free enumeration `pts`. -/
structure MidpointSpace (α : Type) where
  pts : List α
  pts_nodup : pts.Nodup
  isMid : α → α → α → Bool

/-- `K` is a non-empty midpoint-closed core inside `M` iff `K` is non-empty on `M.pts` and
    every `y ∈ K` is a midpoint of two distinct elements `x, z ∈ K`. -/
def IsMidpointCore {α : Type} (M : MidpointSpace α) (K : α → Bool) : Prop :=
  (∃ y ∈ M.pts, K y = true) ∧
  ∀ y ∈ M.pts, K y = true →
    ∃ x ∈ M.pts, ∃ z ∈ M.pts, K x = true ∧ K z = true ∧ x ≠ z ∧ M.isMid x z y = true

/-- `S` is midpoint-reducible iff `S` contains no non-empty midpoint-closed core `K ⊆ S`. -/
def IsMidpointReducible {α : Type} (M : MidpointSpace α) (S : α → Bool) : Prop :=
  ∀ K : α → Bool, (∀ x ∈ M.pts, K x = true → S x = true) → ¬ IsMidpointCore M K

/-- Hereditary property: every subset of a midpoint-reducible set is midpoint-reducible. -/
theorem isMidpointReducible_subset {α : Type} {M : MidpointSpace α} {T S : α → Bool}
    (hsub : ∀ x ∈ M.pts, T x = true → S x = true)
    (hred : IsMidpointReducible M S) : IsMidpointReducible M T := by
  intro K hKT hcore
  exact hred K (fun x hx hkx => hsub x hx (hKT x hx hkx)) hcore

/-- One round of midpoint peeling: retain `y ∈ S` iff `y` is a midpoint of two distinct elements of `S`. -/
def peelStep {α : Type} [DecidableEq α] (M : MidpointSpace α) (S : α → Bool) (y : α) : Bool :=
  S y && M.pts.any (fun x => S x && M.pts.any (fun z => S z && decide (x ≠ z) && M.isMid x z y))

/-- Iterated peeling for `k` rounds. -/
def peelIter {α : Type} [DecidableEq α] (M : MidpointSpace α) : Nat → (α → Bool) → (α → Bool)
  | 0, S => S
  | k + 1, S => peelIter M k (peelStep M S)

theorem peelStep_sub {α : Type} [DecidableEq α] (M : MidpointSpace α) (S : α → Bool) (y : α) :
    peelStep M S y = true → S y = true := by
  unfold peelStep
  intro h
  exact (Bool.and_eq_true _ _).mp h |>.1

theorem peelStep_core_fixed {α : Type} [DecidableEq α] (M : MidpointSpace α) {K S : α → Bool}
    (hKS : ∀ x ∈ M.pts, K x = true → S x = true)
    (hcore : IsMidpointCore M K) :
    ∀ y ∈ M.pts, K y = true → peelStep M S y = true := by
  intro y hy hky
  obtain ⟨x, hx, z, hz, hkx, hkz, hne, hmid⟩ := hcore.2 y hy hky
  unfold peelStep
  rw [Bool.and_eq_true]
  refine ⟨hKS y hy hky, ?_⟩
  rw [List.any_eq_true]
  refine ⟨x, hx, ?_⟩
  rw [Bool.and_eq_true]
  refine ⟨hKS x hx hkx, ?_⟩
  rw [List.any_eq_true]
  refine ⟨z, hz, ?_⟩
  simp [hKS z hz hkz, hne, hmid]

theorem peelIter_core_preserved {α : Type} [DecidableEq α] (M : MidpointSpace α) {K : α → Bool}
    (hcore : IsMidpointCore M K) :
    ∀ (k : Nat) (S : α → Bool),
      (∀ x ∈ M.pts, K x = true → S x = true) →
      ∀ y ∈ M.pts, K y = true → peelIter M k S y = true
  | 0, _, hKS, y, hy, hky => hKS y hy hky
  | k + 1, S, hKS, y, hy, hky =>
    peelIter_core_preserved M hcore k (peelStep M S) (peelStep_core_fixed M hKS hcore) y hy hky

theorem peelIter_sub {α : Type} [DecidableEq α] (M : MidpointSpace α) :
    ∀ (k : Nat) (S : α → Bool) (x : α), peelIter M k S x = true → S x = true
  | 0, _, _, hx => hx
  | k + 1, S, x, hx => peelStep_sub M S x (peelIter_sub M k (peelStep M S) x hx)

/-- **Exact Equivalence Theorem:** `S` is midpoint-reducible (core-free) iff
    `M.pts.length` rounds of midpoint peeling annihilate `S` completely (`countList = 0`). -/
theorem isMidpointReducible_iff_peels_empty {α : Type} [DecidableEq α] (M : MidpointSpace α) (S : α → Bool) :
    IsMidpointReducible M S ↔ countList M.pts (peelIter M M.pts.length S) = 0 := by
  constructor
  · intro hred
    -- Show by induction on `k` that if `countList M.pts (peelIter M k S) > 0`, then
    -- either `countList` strictly drops by `1` at each step, so `countList ≤ |M.pts| - k`.
    have hdrop : ∀ (k : Nat) (T : α → Bool),
        IsMidpointReducible M T →
        countList M.pts (peelIter M k T) ≤ countList M.pts T - k := by
      intro k
      induction k with
      | zero => intro T _; simp [peelIter]
      | succ m ih =>
        intro T hredT
        by_cases h0 : countList M.pts T = 0
        · have hsub : countList M.pts (peelIter M (m + 1) T) ≤ countList M.pts T :=
            countList_mono M.pts (fun x _ hx => peelIter_sub M (m + 1) T x hx)
          omega
        · -- `T` is non-empty and core-free, so `peelStep M T` must strictly lose at least one element
          have hred_step : IsMidpointReducible M (peelStep M T) :=
            isMidpointReducible_subset (fun x _ hx => peelStep_sub M T x hx) hredT
          have hlt : countList M.pts (peelStep M T) < countList M.pts T := by
            -- If `peelStep M T x = true` for all `x ∈ M.pts` with `T x = true`, then `T` itself is a core!
            by_cases hall : ∀ x ∈ M.pts, T x = true → peelStep M T x = true
            · exfalso
              apply hredT T (fun _ _ hx => hx)
              constructor
              · exact (countList_pos_iff M.pts T).mp (by omega)
              · intro y hy hty
                have hpy := hall y hy hty
                unfold peelStep at hpy
                have h2 := ((Bool.and_eq_true _ _).mp hpy).2
                rw [List.any_eq_true] at h2
                obtain ⟨x, hx, h3⟩ := h2
                have hx_t := ((Bool.and_eq_true _ _).mp h3).1
                have h4 := ((Bool.and_eq_true _ _).mp h3).2
                rw [List.any_eq_true] at h4
                obtain ⟨z, hz, h5⟩ := h4
                have h5a := ((Bool.and_eq_true _ _).mp h5).1
                have hmid := ((Bool.and_eq_true _ _).mp h5).2
                have hz_t := ((Bool.and_eq_true _ _).mp h5a).1
                have hne : x ≠ z := of_decide_eq_true ((Bool.and_eq_true _ _).mp h5a).2
                exact ⟨x, hx, z, hz, hx_t, hz_t, hne, hmid⟩
            · -- Extract witness `x₀ ∈ M.pts` with `T x₀ = true` and `peelStep M T x₀ = false`
              have hex : ∃ x₀ ∈ M.pts, T x₀ = true ∧ peelStep M T x₀ = false := by
                have hlist : ∀ l : List α,
                    (¬ ∀ x ∈ l, T x = true → peelStep M T x = true) →
                    ∃ x₀ ∈ l, T x₀ = true ∧ peelStep M T x₀ = false := by
                  intro l
                  induction l with
                  | nil => intro h; exfalso; exact h (fun _ hx => by cases hx)
                  | cons a as iha =>
                    intro h
                    cases hta : T a with
                    | false =>
                      have hsub : ¬ ∀ x ∈ as, T x = true → peelStep M T x = true := by
                        intro ha'; apply h; intro y hy hty
                        rcases List.mem_cons.mp hy with rfl | hy'
                        · rw [hta] at hty; cases hty
                        · exact ha' y hy' hty
                      obtain ⟨x₀, hx₀, h1, h2⟩ := iha hsub
                      exact ⟨x₀, List.mem_cons_of_mem a hx₀, h1, h2⟩
                    | true =>
                      cases hpa : peelStep M T a with
                      | false => exact ⟨a, List.mem_cons_self .., hta, hpa⟩
                      | true =>
                        have hsub : ¬ ∀ x ∈ as, T x = true → peelStep M T x = true := by
                          intro ha'; apply h; intro y hy hty
                          rcases List.mem_cons.mp hy with rfl | hy'
                          · exact hpa
                          · exact ha' y hy' hty
                        obtain ⟨x₀, hx₀, h1, h2⟩ := iha hsub
                        exact ⟨x₀, List.mem_cons_of_mem a hx₀, h1, h2⟩
                exact hlist M.pts hall
              obtain ⟨x₀, hx₀, htx₀, hpx₀⟩ := hex
              exact countList_lt_of_strict_sub M.pts (fun x _ hx => peelStep_sub M T x hx) x₀ hx₀ hpx₀ htx₀
          have hrec := ih (peelStep M T) hred_step
          change countList M.pts (peelIter M m (peelStep M T)) ≤ countList M.pts T - (m + 1)
          omega
    have hfin := hdrop M.pts.length S hred
    have hle := countList_le_length M.pts S
    omega
  · intro hzero K hKS hcore
    obtain ⟨y, hy, hky⟩ := hcore.1
    have hpy := peelIter_core_preserved M hcore M.pts.length S hKS y hy hky
    have hfalse := (countList_eq_zero_iff M.pts _).mp hzero y hy
    rw [hpy] at hfalse
    cases hfalse

/-- Automorphism / midpoint-preserving embedding invariance:
    an injective midpoint-preserving map `f : M₁ → M₂` pulls back midpoint-reducibility. -/
theorem isMidpointReducible_pullback {α β : Type} [DecidableEq β]
    {M₁ : MidpointSpace α} {M₂ : MidpointSpace β}
    (f : α → β)
    (hf_mem : ∀ x ∈ M₁.pts, f x ∈ M₂.pts)
    (hf_inj : ∀ x ∈ M₁.pts, ∀ y ∈ M₁.pts, f x = f y → x = y)
    (hf_mid : ∀ x ∈ M₁.pts, ∀ z ∈ M₁.pts, ∀ y ∈ M₁.pts,
      M₁.isMid x z y = true → M₂.isMid (f x) (f z) (f y) = true)
    (S : β → Bool) (hred : IsMidpointReducible M₂ S) :
    IsMidpointReducible M₁ (fun x => S (f x)) := by
  intro K hKS hcore
  -- Push forward `K` along `f` to a core `K₂` on `M₂`
  let K₂ : β → Bool := fun b => M₁.pts.any (fun a => K a && decide (f a = b))
  apply hred K₂
  · intro b _ hb
    rw [List.any_eq_true] at hb
    obtain ⟨a, ha, hab⟩ := hb
    have hka := ((Bool.and_eq_true _ _).mp hab).1
    have hfeq : f a = b := of_decide_eq_true ((Bool.and_eq_true _ _).mp hab).2
    rw [← hfeq]
    exact hKS a ha hka
  · constructor
    · obtain ⟨y, hy, hky⟩ := hcore.1
      refine ⟨f y, hf_mem y hy, ?_⟩
      rw [List.any_eq_true]
      exact ⟨y, hy, by simp [hky]⟩
    · intro b _ hb
      rw [List.any_eq_true] at hb
      obtain ⟨y, hy, hyb⟩ := hb
      have hky := ((Bool.and_eq_true _ _).mp hyb).1
      have hfy : f y = b := of_decide_eq_true ((Bool.and_eq_true _ _).mp hyb).2
      obtain ⟨x, hx, z, hz, hkx, hkz, hne, hmid⟩ := hcore.2 y hy hky
      refine ⟨f x, hf_mem x hx, f z, hf_mem z hz, ?_, ?_, ?_, ?_⟩
      · rw [List.any_eq_true]; exact ⟨x, hx, by simp [hkx]⟩
      · rw [List.any_eq_true]; exact ⟨z, hz, by simp [hkz]⟩
      · intro heq; exact hne (hf_inj x hx z hz heq)
      · rw [← hfy]; exact hf_mid x hx z hz y hy hmid

/-! ## Section 3. 3D Cyclic Torus `(ℤ / mℤ)^3` and Unconditional Coset Density Lift -/

/-- Canonical list of all `m^3` triples in `{0..m-1}^3`. -/
def grid3Pts (m : Nat) : List (Nat × Nat × Nat) :=
  (List.range m).flatMap (fun x =>
    (List.range m).flatMap (fun y =>
      (List.range m).map (fun z => (x, y, z))))

theorem mem_grid3Pts {m x y z : Nat} :
    (x, y, z) ∈ grid3Pts m ↔ x < m ∧ y < m ∧ z < m := by
  unfold grid3Pts
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x', hx', y', hy', z', hz', heq⟩
    cases heq; exact ⟨hx', hy', hz'⟩
  · rintro ⟨hx, hy, hz⟩
    exact ⟨x, hx, y, hy, z, hz, rfl⟩

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj hinj (List.nodup_cons.mp hnd).2⟩
    intro hm
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
    exact (List.nodup_cons.mp hnd).1 ((hinj y x heq) ▸ hy)

private theorem nodup_flatMap_disj {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → ∀ b, b ∈ f a₁ → b ∉ f a₂) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.flatMap_cons, List.nodup_append]
    have ha_not := (List.nodup_cons.mp hl).1
    have has_nd := (List.nodup_cons.mp hl).2
    refine ⟨hf a (List.mem_cons_self ..), ?_, ?_⟩
    · exact ih has_nd (fun x hx => hf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne)
    · intro b hb c hc heq
      subst heq
      obtain ⟨a₂, ha₂, hba₂⟩ := List.mem_flatMap.mp hc
      have hne : a ≠ a₂ := fun h => ha_not (h ▸ ha₂)
      exact hdisj a (List.mem_cons_self ..) a₂ (List.mem_cons_of_mem a ha₂) hne b hb hba₂

theorem nodup_grid3Pts (m : Nat) : (grid3Pts m).Nodup := by
  unfold grid3Pts
  apply nodup_flatMap_disj List.nodup_range
  · intro x _
    apply nodup_flatMap_disj List.nodup_range
    · intro y _
      exact nodup_map_inj (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2) List.nodup_range
    · intro y₁ _ y₂ _ hne p hp₁ hp₂
      obtain ⟨z₁, _, rfl⟩ := List.mem_map.mp hp₁
      obtain ⟨z₂, _, heq⟩ := List.mem_map.mp hp₂
      exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
  · intro x₁ _ x₂ _ hne p hp₁ hp₂
    obtain ⟨y₁, _, hp₁'⟩ := List.mem_flatMap.mp hp₁
    obtain ⟨z₁, _, rfl⟩ := List.mem_map.mp hp₁'
    obtain ⟨y₂, _, hp₂'⟩ := List.mem_flatMap.mp hp₂
    obtain ⟨z₂, _, heq⟩ := List.mem_map.mp hp₂'
    exact hne (Prod.mk.inj heq).1.symm

/-- Midpoint predicate in `(ℤ / mℤ)^3`: `x + z ≡ 2 * y (mod m)` coordinatewise. -/
def isMid3 (m : Nat) (a c b : Nat × Nat × Nat) : Bool :=
  decide ((a.1 + c.1) % m = (2 * b.1) % m) &&
  decide ((a.2.1 + c.2.1) % m = (2 * b.2.1) % m) &&
  decide ((a.2.2 + c.2.2) % m = (2 * b.2.2) % m)

/-- The finite midpoint space `(ℤ / mℤ)^3`. -/
def torus3Space (m : Nat) : MidpointSpace (Nat × Nat × Nat) where
  pts := grid3Pts m
  pts_nodup := nodup_grid3Pts m
  isMid := isMid3 m

/-- Cardinality of `S` on `(ℤ / mℤ)^3`. -/
def count3 (m : Nat) (S : Nat × Nat × Nat → Bool) : Nat :=
  countList (grid3Pts m) S

/-- Exact `count3` decomposition as a triple `sumNat`. -/
theorem count3_eq_triple_sum (m : Nat) (S : Nat × Nat × Nat → Bool) :
    count3 m S = sumNat m (fun x => sumNat m (fun y => sumNat m (fun z => if S (x, y, z) then 1 else 0))) := by
  unfold count3 countList grid3Pts
  have hflat : ∀ {α β : Type} (l : List α) (g : α → List β) (f : β → Nat),
      listSum (l.flatMap g) f = listSum l (fun a => listSum (g a) f) := by
    intro α β l g f
    induction l with
    | nil => rfl
    | cons a as ih => rw [List.flatMap_cons, listSum_append, listSum_cons, ih]
  have hmap : ∀ {α β : Type} (l : List α) (g : α → β) (f : β → Nat),
      listSum (l.map g) f = listSum l (fun a => f (g a)) := by
    intro α β l g f
    induction l with
    | nil => rfl
    | cons a as ih => rw [List.map_cons, listSum_cons, listSum_cons, ih]
  rw [hflat, listSum_eq_sumNat]
  apply sumNat_congr; intro x _
  rw [hflat, listSum_eq_sumNat]
  apply sumNat_congr; intro y _
  rw [hmap, listSum_eq_sumNat]

theorem sumNat_mul_partition (q m : Nat) (f : Nat → Nat) :
    sumNat (q * m) f = sumNat m (fun r => sumNat q (fun a => f (m * a + r))) := by
  induction q with
  | zero =>
    simp only [Nat.zero_mul, sumNat]
    exact (sumNat_const m 0).symm
  | succ q ih =>
    have hsplit : (q + 1) * m = q * m + m := Nat.succ_mul q m
    rw [hsplit]
    have hadd : ∀ a b (g : Nat → Nat), sumNat (a + b) g = sumNat a g + sumNat b (fun i => g (a + i)) := by
      intro a b g
      induction b with
      | zero => simp [sumNat]
      | succ k ihk => rw [Nat.add_succ]; simp only [sumNat, ihk]; omega
    rw [hadd (q * m) m f, ih]
    have hrhs : sumNat m (fun r => sumNat (q + 1) (fun a => f (m * a + r))) =
        sumNat m (fun r => sumNat q (fun a => f (m * a + r))) + sumNat m (fun r => f (m * q + r)) := by
      simp only [sumNat]
      exact sumNat_add m _ _
    rw [hrhs]
    congr 1
    exact sumNat_congr (fun r _ => by rw [Nat.mul_comm q m])

/-- **Unconditional 3D Torus Coset-Averaging Density Lift (`torus3_coset_lift`):**
    If every midpoint-reducible subset of `(ℤ / qℤ)^3` has cardinality `≤ B`,
    then for EVERY `m ≥ 1`, every midpoint-reducible subset `S ⊆ (ℤ / (q * m)ℤ)^3` satisfies
    `|S| ≤ B * m^3`, equivalently `q^3 * |S| ≤ B * (q * m)^3`. -/
theorem torus3_coset_lift (q B : Nat)
    (hcap : ∀ T : Nat × Nat × Nat → Bool, IsMidpointReducible (torus3Space q) T → count3 q T ≤ B)
    (m : Nat) (hm : 1 ≤ m) (S : Nat × Nat × Nat → Bool)
    (hred : IsMidpointReducible (torus3Space (q * m)) S) :
    count3 (q * m) S ≤ B * m ^ 3 ∧ q ^ 3 * count3 (q * m) S ≤ B * (q * m) ^ 3 := by
  -- For each residue triple `(rx, ry, rz) ∈ {0..m-1}^3`, the scaled coset
  -- `(x, y, z) ↦ (m*x + rx, m*y + ry, m*z + rz)` embeds `(ℤ/qℤ)^3` midpoint-preservingly into `(ℤ/(q*m)ℤ)^3`!
  have hcoset : ∀ rx ry rz, rx < m → ry < m → rz < m →
      sumNat q (fun x => sumNat q (fun y => sumNat q (fun z =>
        if S (m * x + rx, m * y + ry, m * z + rz) then 1 else 0))) ≤ B := by
    intro rx ry rz hrx hry hrz
    let φ : Nat × Nat × Nat → Nat × Nat × Nat :=
      fun p => (m * p.1 + rx, m * p.2.1 + ry, m * p.2.2 + rz)
    let T : Nat × Nat × Nat → Bool := fun p => S (φ p)
    have hT_red : IsMidpointReducible (torus3Space q) T := by
      apply isMidpointReducible_pullback (M₁ := torus3Space q) (M₂ := torus3Space (q * m)) φ
      · intro p hp
        obtain ⟨hx, hy, hz⟩ := mem_grid3Pts.mp hp
        show φ p ∈ grid3Pts (q * m)
        apply mem_grid3Pts.mpr
        have h1 : m * p.1 + rx < q * m := by
          have : p.1 + 1 ≤ q := hx
          have hmul : (p.1 + 1) * m ≤ q * m := Nat.mul_le_mul_right m this
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p.1 m] at hmul; omega
        have h2 : m * p.2.1 + ry < q * m := by
          have : p.2.1 + 1 ≤ q := hy
          have hmul : (p.2.1 + 1) * m ≤ q * m := Nat.mul_le_mul_right m this
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p.2.1 m] at hmul; omega
        have h3 : m * p.2.2 + rz < q * m := by
          have : p.2.2 + 1 ≤ q := hz
          have hmul : (p.2.2 + 1) * m ≤ q * m := Nat.mul_le_mul_right m this
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p.2.2 m] at hmul; omega
        exact ⟨h1, h2, h3⟩
      · intro p₁ _ p₂ _ heq
        rcases p₁ with ⟨x₁, y₁, z₁⟩
        rcases p₂ with ⟨x₂, y₂, z₂⟩
        have e1 : m * x₁ + rx = m * x₂ + rx := (Prod.mk.inj heq).1
        have e2 : m * y₁ + ry = m * y₂ + ry := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have e3 : m * z₁ + rz = m * z₂ + rz := (Prod.mk.inj (Prod.mk.inj heq).2).2
        have c1 : x₁ = x₂ := Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel e1)
        have c2 : y₁ = y₂ := Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel e2)
        have c3 : z₁ = z₂ := Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel e3)
        subst c1 c2 c3; rfl
      · intro a _ c _ b _ hmid
        simp only [torus3Space, isMid3, Bool.and_eq_true, decide_eq_true_eq] at hmid ⊢
        have hlift : ∀ u v w r, (u + v) % q = (2 * w) % q →
            ((m * u + r) + (m * v + r)) % (q * m) = (2 * (m * w + r)) % (q * m) := by
          intro u v w r hmod
          have h1 : (m * u + r) + (m * v + r) = (u + v) * m + 2 * r := by
            rw [Nat.add_mul, Nat.mul_comm u m, Nat.mul_comm v m]; omega
          have h2 : 2 * (m * w + r) = (2 * w) * m + 2 * r := by
            have : 2 * (m * w) = (2 * w) * m := by ac_rfl
            omega
          rw [h1, h2]
          have hdiv : ∀ k, (k * m + 2 * r) % (q * m) = ((k % q) * m + 2 * r) % (q * m) := by
            intro k
            have hk : k = q * (k / q) + k % q := (Nat.div_add_mod k q).symm
            conv => lhs; rw [hk]
            have hmul : (q * (k / q) + k % q) * m + 2 * r = (k % q) * m + 2 * r + (q * m) * (k / q) := by
              rw [Nat.add_mul]
              have : q * (k / q) * m = (q * m) * (k / q) := by ac_rfl
              omega
            rw [hmul, Nat.add_mul_mod_self_left]
          rw [hdiv (u + v), hdiv (2 * w), hmod]
        exact ⟨⟨hlift a.1 c.1 b.1 rx hmid.1.1, hlift a.2.1 c.2.1 b.2.1 ry hmid.1.2⟩,
               hlift a.2.2 c.2.2 b.2.2 rz hmid.2⟩
      · exact hred
    have hbd := hcap T hT_red
    rw [count3_eq_triple_sum] at hbd
    exact hbd
  have hmain : count3 (q * m) S ≤ B * m ^ 3 := by
    rw [count3_eq_triple_sum]
    rw [sumNat_mul_partition q m]
    have hstep1 : sumNat m (fun rx => sumNat q (fun x =>
        sumNat (q * m) (fun y => sumNat (q * m) (fun z => if S (m * x + rx, y, z) then 1 else 0)))) =
      sumNat m (fun rx => sumNat m (fun ry => sumNat m (fun rz =>
        sumNat q (fun x => sumNat q (fun y => sumNat q (fun z =>
          if S (m * x + rx, m * y + ry, m * z + rz) then 1 else 0)))))) := by
      apply sumNat_congr; intro rx _
      have hy : ∀ x, sumNat (q * m) (fun y => sumNat (q * m) (fun z => if S (m * x + rx, y, z) then 1 else 0)) =
          sumNat m (fun ry => sumNat m (fun rz =>
            sumNat q (fun y => sumNat q (fun z => if S (m * x + rx, m * y + ry, m * z + rz) then 1 else 0)))) := by
        intro x
        rw [sumNat_mul_partition q m]
        apply sumNat_congr; intro ry _
        have hz : ∀ y, sumNat (q * m) (fun z => if S (m * x + rx, m * y + ry, z) then 1 else 0) =
            sumNat m (fun rz => sumNat q (fun z => if S (m * x + rx, m * y + ry, m * z + rz) then 1 else 0)) :=
          fun y => sumNat_mul_partition q m _
        rw [sumNat_congr (fun y _ => hz y), sumNat_swap q m]
      rw [sumNat_congr (fun x _ => hy x), sumNat_swap q m]
      apply sumNat_congr; intro ry _
      exact sumNat_swap q m _
    rw [hstep1]
    have hle1 : sumNat m (fun rx => sumNat m (fun ry => sumNat m (fun rz =>
        sumNat q (fun x => sumNat q (fun y => sumNat q (fun z =>
          if S (m * x + rx, m * y + ry, m * z + rz) then 1 else 0)))))) ≤
        sumNat m (fun _ => sumNat m (fun _ => sumNat m (fun _ => B))) := by
      apply sumNat_le; intro rx hrx
      apply sumNat_le; intro ry hry
      apply sumNat_le; intro rz hrz
      exact hcoset rx ry rz hrx hry hrz
    rw [sumNat_const, sumNat_const, sumNat_const] at hle1
    have hpow : m * (m * (m * B)) = B * m ^ 3 := by
      have : m ^ 3 = m * (m * m) := by simp [Nat.pow_succ]; ac_rfl
      rw [this]; ac_rfl
    omega
  refine ⟨hmain, ?_⟩
  have hmul := Nat.mul_le_mul_left (q ^ 3) hmain
  have heq : q ^ 3 * (B * m ^ 3) = B * (q * m) ^ 3 := by
    rw [Nat.mul_pow]; ac_rfl
  omega

end TorusReducible
