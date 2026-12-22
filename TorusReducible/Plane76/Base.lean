-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.NoLine27

@[expose] public section

namespace TorusReducible.Plane
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

private theorem sumPerm {l k : List Pt3} (hp : l.Perm k) (f : Pt3 → Nat) :
    listSum l f = listSum k f := by
  induction hp with
  | nil => rfl
  | cons x h ih => simp only [listSum_cons, ih]
  | swap => simp only [listSum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem sumMap (l : List Pt3) (g : Pt3 → Pt3) (f : Pt3 → Nat) :
    listSum (l.map g) f = listSum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, listSum_cons, listSum_cons, ih]

private def order (p q : Pt3) : Bool :=
  decide (81*p.1 + 9*p.2.1 + p.2.2 ≤ 81*q.1 + 9*q.2.1 + q.2.2)

private def insertP (p : Pt3) : List Pt3 → List Pt3
  | [] => [p]
  | q :: l => if order p q then p :: q :: l else q :: insertP p l

private def sortP : List Pt3 → List Pt3
  | [] => []
  | p :: l => insertP p (sortP l)

private theorem ins_perm (p : Pt3) (l : List Pt3) : (insertP p l).Perm (p :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons q l ih =>
    rw [insertP]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons q ih).trans (List.Perm.swap p q l)

private theorem sort_perm (l : List Pt3) : (sortP l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons p l ih => exact (ins_perm p (sortP l)).trans (List.Perm.cons p ih)

private theorem orderedPerm {l k : List Pt3}
    (he : sortP l = sortP k) : l.Perm k := by
  apply (sort_perm l).symm.trans
  rw [he]
  exact sort_perm k

def fibre (a b : Nat) : List Pt3 :=
  ptsF3.map (fun p => (p.1, 3*p.2.1+a, 3*p.2.2+b))

private theorem fibre_sum (S : Pt3 → Bool) (a b : Nat) :
    listSum (fibre a b) (fun p => if S p then 1 else 0) = planeFibreCount S a b :=
  sumMap ptsF3 _ _

theorem total (S : Pt3 → Bool) : countList grid399Pts S =
    planeFibreCount S 0 0 + planeFibreCount S 0 1 + planeFibreCount S 0 2 +
    planeFibreCount S 1 0 + planeFibreCount S 1 1 + planeFibreCount S 1 2 +
    planeFibreCount S 2 0 + planeFibreCount S 2 1 + planeFibreCount S 2 2 := by
  have H : grid399Pts.Perm (fibre 0 0 ++ fibre 0 1 ++ fibre 0 2 ++
      fibre 1 0 ++ fibre 1 1 ++ fibre 1 2 ++ fibre 2 0 ++ fibre 2 1 ++ fibre 2 2) := by
    apply orderedPerm
    decide +kernel
  unfold countList
  rw [sumPerm H]
  simp only [listSum_append, fibre_sum]

private def line (k : Nat) (p : Pt3) : Pt3 :=
  match k with
  | 0 => (p.1, 3*p.2.1, p.2.2)
  | 1 => (p.1, 3*p.2.1+1, p.2.2)
  | 2 => (p.1, p.2.2, 3*p.2.1)
  | 3 => (p.1, p.2.2, 3*p.2.1+1)
  | _ => (p.1, (3*p.2.1+p.2.2)%9, p.2.2)

private theorem lineBound {S : Pt3 → Bool} (h : IsMidpointReducible c3c9c9Space S)
    (k : Nat) (hk : k < 5) (a b c d e f : Nat)
    (hp : (grid339Pts.map (line k)).Perm (fibre a b ++ fibre c d ++ fibre e f)) :
    planeFibreCount S a b + planeFibreCount S c d + planeFibreCount S e f ≤ 26 := by
  have H : IsMidpointReducible c3c3c9Space (fun p => S (line k p)) := by
    apply isMidpointReducible_pullback (M₁ := c3c3c9Space) (M₂ := c3c9c9Space) (line k)
    · intro x hx
      have hx' := mem_grid339Pts.mp hx
      apply mem_grid399Pts.mpr
      unfold line
      split <;> simp only <;> omega
    · rintro ⟨x,y,z⟩ hx ⟨u,v,w⟩ hu he
      have Hx := mem_grid339Pts.mp hx
      have Hu := mem_grid339Pts.mp hu
      have hk' : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
      rcases hk' with rfl|rfl|rfl|rfl|rfl <;>
        simp only [line, Prod.mk.injEq] at he Hx Hu ⊢ <;> omega
    · intro x _ z _ y _ hm
      change isMid339 x z y = true at hm
      change isMid399 _ _ _ = true
      have hk' : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
      rcases hk' with rfl|rfl|rfl|rfl|rfl <;>
        simp only [line, isMid339, isMid399, Bool.and_eq_true, decide_eq_true_eq] at hm ⊢ <;> omega
    · exact h
  have B := noLine27_proved _ H
  have hp' := sumPerm hp (fun p => if S p then 1 else 0)
  simp only [sumMap,listSum_append,fibre_sum] at hp'
  unfold countList at B
  rwa [← hp']

theorem exact_shape {S : Pt3 → Bool} (h : IsMidpointReducible c3c9c9Space S)
    (corners : ∀ r ∈ canon4Cap, planeFibreCount S r.1 r.2 = 9)
    (size : 76 ≤ countList grid399Pts S) :
    countList grid399Pts S = 76 ∧
    planeFibreCount S 0 2 = 8 ∧ planeFibreCount S 1 2 = 8 ∧
    planeFibreCount S 2 0 = 8 ∧ planeFibreCount S 2 1 = 8 ∧ planeFibreCount S 2 2 = 8 := by
  have h0 := lineBound h 0 (by decide) 0 0 0 1 0 2 (by apply orderedPerm; decide +kernel)
  have h1 := lineBound h 1 (by decide) 1 0 1 1 1 2 (by apply orderedPerm; decide +kernel)
  have h2 := lineBound h 2 (by decide) 0 0 1 0 2 0 (by apply orderedPerm; decide +kernel)
  have h3 := lineBound h 3 (by decide) 0 1 1 1 2 1 (by apply orderedPerm; decide +kernel)
  have h4 := lineBound h 4 (by decide) 0 0 1 1 2 2 (by apply orderedPerm; decide +kernel)
  have a : planeFibreCount S 0 0 = 9 := corners (0,0) (by decide)
  have b : planeFibreCount S 0 1 = 9 := corners (0,1) (by decide)
  have c : planeFibreCount S 1 0 = 9 := corners (1,0) (by decide)
  have d : planeFibreCount S 1 1 = 9 := corners (1,1) (by decide)
  have ht := total S
  omega
-- The remaining claim is an explicitly bounded statement. A board has 243 bits.
abbrev Board := Fin 3 → Fin 9 → Fin 9 → Bool

def readBoard (B : Board) (p : Pt3) : Bool :=
  B ⟨p.1 % 3, Nat.mod_lt _ (by decide)⟩
    ⟨p.2.1 % 9, Nat.mod_lt _ (by decide)⟩ ⟨p.2.2 % 9, Nat.mod_lt _ (by decide)⟩

def writeBoard (S : Pt3 → Bool) : Board := fun x y z => S (x.val, y.val, z.val)

theorem read_write (S : Pt3 → Bool) (p : Pt3) (hp : p ∈ grid399Pts) :
    readBoard (writeBoard S) p = S p := by
  obtain ⟨hx,hy,hz⟩ := mem_grid399Pts.mp hp
  unfold readBoard writeBoard
  simp only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz]

def restrictTo (ids : List Nat) (S : Pt3 → Bool) (p : Pt3) : Bool :=
  S p && decide (3*(p.2.1%3) + p.2.2%3 ∈ ids)

def tests : List (List Nat) :=
  [[0,1,3,4,8], [0,1,2], [0,3,6], [3,4,5], [1,4,7]]

def locPeels (S : Pt3 → Bool) (ids : List Nat) : Bool :=
  decide (countList grid399Pts
    (peelIter c3c9c9Space grid399Pts.length (restrictTo ids S)) = 0)

theorem test_sound (S : Pt3 → Bool) (ids : List Nat) :
    locPeels S ids = true ↔ IsMidpointReducible c3c9c9Space (restrictTo ids S) := by
  unfold locPeels
  rw [decide_eq_true_eq]
  exact (isMidpointReducible_iff_peels_empty c3c9c9Space (restrictTo ids S)).symm

def sizes (S : Pt3 → Bool) : List Nat :=
  [planeFibreCount S 0 0, planeFibreCount S 0 1, planeFibreCount S 0 2,
   planeFibreCount S 1 0, planeFibreCount S 1 1, planeFibreCount S 1 2,
   planeFibreCount S 2 0, planeFibreCount S 2 1, planeFibreCount S 2 2]

def passes (B : Board) : Bool :=
  let S := readBoard B
  decide (sizes S = [9,9,8,9,9,8,8,8,8]) && tests.all (locPeels S)

def LocalExclusion : Prop := ∀ B : Board, passes B = false

def embed (a b : Nat) (p : Pt3) : Pt3 := (p.1, 3*p.2.1+a, 3*p.2.2+b)

/-- Reducing a line or a cross entails that each of its fibres is a cap. -/
theorem fibre_cap {S : Pt3 → Bool} (h : IsMidpointReducible c3c9c9Space S)
    (a b : Nat) (ha : a < 3) (hb : b < 3) :
    IsCapF3 (fun p => S (embed a b p)) := by
  apply reducible_F3_3_is_cap
  apply isMidpointReducible_pullback (M₁ := torus3Space 3) (M₂ := c3c9c9Space) (embed a b)
  · intro p hp
    have hxyz := mem_ptsF3.mp hp
    apply mem_grid399Pts.mpr
    simp only [embed]
    omega
  · rintro ⟨x,y,z⟩ _ ⟨u,v,w⟩ _ he
    simp only [embed, Prod.mk.injEq] at he ⊢
    omega
  · intro x _ z _ y _ hm
    change isMid3 3 x z y = true at hm
    change isMid399 _ _ _ = true
    simp only [isMid3, Bool.and_eq_true, decide_eq_true_eq] at hm
    unfold isMid399
    rw [Bool.and_eq_true, Bool.and_eq_true]
    have up (u v w r : Nat) (hp : (u + w) % 3 = 2 * v % 3) :
        (3*u+r+(3*w+r))%9 = (2*(3*v+r))%9 := by omega
    exact ⟨⟨decide_eq_true hm.1.1, decide_eq_true (up x.2.1 y.2.1 z.2.1 a hm.1.2)⟩,
      decide_eq_true (up x.2.2 y.2.2 z.2.2 b hm.2)⟩
  · exact h

theorem passing_cap {B : Board} (h : passes B = true)
    (a b : Nat) (ha : a < 3) (hb : b < 3) :
    IsCapF3 (fun p => readBoard B (embed a b p)) := by
  simp only [passes, Bool.and_eq_true, List.all_eq_true] at h
  have H : ∀ i : Nat, i < 9 → ∃ ids ∈ tests, i ∈ ids := by
    intro i hi
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [tests,List.mem_cons,List.not_mem_nil] <;>
      first | exact ⟨[0,1,3,4,8],by decide,by decide⟩ |
              exact ⟨[0,1,2],by decide,by decide⟩ |
              exact ⟨[0,3,6],by decide,by decide⟩ |
              exact ⟨[3,4,5],by decide,by decide⟩ |
              exact ⟨[1,4,7],by decide,by decide⟩
  obtain ⟨ids,hids,hmem⟩ := H (3*a+b) (by omega)
  have hc := fibre_cap ((test_sound _ _).mp (h.2 ids hids)) a b ha hb
  have he : (fun p => restrictTo ids (readBoard B) (embed a b p)) =
      (fun p => readBoard B (embed a b p)) := by
    funext p
    have aux : 3*((embed a b p).2.1%3)+(embed a b p).2.2%3 = 3*a+b := by
      simp only [embed]
      omega
    simp only [restrictTo,aux,decide_eq_true hmem,Bool.and_true]
  rw [he] at hc
  exact hc

theorem counterexample_passes {S : Pt3 → Bool} (h : IsMidpointReducible c3c9c9Space S)
    (corners : ∀ r ∈ canon4Cap, planeFibreCount S r.1 r.2 = 9)
    (size : 76 ≤ countList grid399Pts S) : passes (writeBoard S) = true := by
  obtain ⟨_,f2,f5,f6,f7,f8⟩ := exact_shape h corners size
  have f0 : planeFibreCount S 0 0 = 9 := corners (0,0) (by decide)
  have f1 : planeFibreCount S 0 1 = 9 := corners (0,1) (by decide)
  have f3 : planeFibreCount S 1 0 = 9 := corners (1,0) (by decide)
  have f4 : planeFibreCount S 1 1 = 9 := corners (1,1) (by decide)
  have eq : sizes (readBoard (writeBoard S)) = sizes S := by
    have aux : ∀ a b : Nat, a < 3 → b < 3 →
        planeFibreCount (readBoard (writeBoard S)) a b = planeFibreCount S a b := by
      intro a b ha hb
      unfold planeFibreCount countList
      apply listSum_congr
      intro p hp
      have hxyz := mem_ptsF3.mp hp
      simp only
      exact congrArg (fun c : Bool => if c then (1 : Nat) else 0)
        (read_write S (p.1, 3*p.2.1+a, 3*p.2.2+b) (mem_grid399Pts.mpr
        ⟨hxyz.1,by simp only; omega,by simp only; omega⟩))
    unfold sizes
    rw [aux 0 0 (by decide) (by decide), aux 0 1 (by decide) (by decide),
      aux 0 2 (by decide) (by decide), aux 1 0 (by decide) (by decide),
      aux 1 1 (by decide) (by decide), aux 1 2 (by decide) (by decide),
      aux 2 0 (by decide) (by decide), aux 2 1 (by decide) (by decide),
      aux 2 2 (by decide) (by decide)]
  unfold passes
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, eq]
  constructor
  · simp only [sizes,f0,f1,f2,f3,f4,f5,f6,f7,f8]
  · intro ids _
    apply (test_sound _ _).mpr
    refine isMidpointReducible_subset ?_ h
    intro p hp hr
    unfold restrictTo at hr
    rw [read_write S p hp, Bool.and_eq_true] at hr
    exact hr.1

theorem noPlane76_of_local (check : LocalExclusion) : NoPlane76 := by
  intro S h corners
  apply Nat.le_of_not_gt
  intro large
  have pass := counterexample_passes h corners large
  rw [check _] at pass
  cases pass

theorem shatter222_of_local (check : LocalExclusion) (S : Pt3 → Bool)
    (h : IsMidpointReducible (torus3Space 9) S) : count3 9 S ≤ 222 :=
  c9_cube_shatter_222_only76 (noPlane76_of_local check) S h

theorem lift74_of_local (check : LocalExclusion) (m : Nat) (hm : 1 ≤ m)
    (S : Pt3 → Bool) (h : IsMidpointReducible (torus3Space (9*m)) S) :
    243 * count3 (9*m) S ≤ 74 * (9*m)^3 :=
  torus_v3_shatter_74_243_only76 (noPlane76_of_local check) m hm S h

end TorusReducible.Plane
