-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.CatalogueSound

@[expose] public section

/-! Recovering cap supports from the numeric catalogue. -/
namespace TorusReducible.Plane

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def capIndex (p : Pt3) := 9 * p.1 + 3 * p.2.1 + p.2.2

private theorem idx_eq {p q : Pt3} (hp : p ∈ ptsF3) (hq : q ∈ ptsF3)
    (e : capIndex p = capIndex q) : p = q := by
  have a := mem_ptsF3.mp hp
  have b := mem_ptsF3.mp hq
  unfold capIndex at e
  apply Prod.ext
  · omega
  · apply Prod.ext <;> omega

private def term (T : Pt3 → Bool) (p : Pt3) :=
  if T p then 2 ^ capIndex p else 0

private theorem dropAbove (T : Pt3 → Bool) (i a : Nat) (xs : List Pt3) :
    Nat.testBit (a + listSum xs (term T)) i =
    Nat.testBit (a + listSum xs (fun q => if capIndex q ≤ i then term T q else 0)) i := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [listSum_cons,listSum_cons,← Nat.add_assoc,← Nat.add_assoc]
    by_cases e : capIndex x ≤ i
    · simp only [ite_eq_left e]
      exact ih _
    · simp only [ite_eq_right e,Nat.add_zero]
      cases hx : T x with
      | false =>
        rw [show term T x = 0 by simp [term,hx], Nat.add_zero]
        exact ih _
      | true =>
        rw [show term T x = 2 ^ capIndex x by simp [term,hx], Nat.add_comm a,
          Nat.add_assoc,Nat.testBit_two_pow_add_gt (Nat.lt_of_not_ge e)]
        exact ih _

private theorem singlePower (p : Pt3) (b : Nat) (xs : List Pt3) (hn : xs.Nodup) :
    listSum xs (fun q => if q = p then b else 0) = if p ∈ xs then b else 0 := by
  induction xs with
  | nil => simp [listSum_nil]
  | cons x xs ih =>
    obtain ⟨hx,hn'⟩ := List.nodup_cons.mp hn
    rw [listSum_cons,ih hn']
    by_cases he : x = p
    · subst x
      simp [hx]
    · simp [he,Ne.symm he]

private def low (T : Pt3 → Bool) (p q : Pt3) :=
  if capIndex q < capIndex p then term T q else 0

private theorem low_lt (T : Pt3 → Bool) {p : Pt3} (hp : p ∈ ptsF3) :
    listSum ptsF3 (low T p) < 2 ^ capIndex p := by
  have h : (ptsF3.all fun x =>
      decide (listSum ptsF3 (low (fun _ => true) x) < 2 ^ capIndex x)) = true := by
    decide +kernel
  have hi := of_decide_eq_true (List.all_eq_true.mp h p hp)
  refine Nat.lt_of_le_of_lt (listSum_le ?_) hi
  intro q _
  cases hq : T q <;> simp [low,term,hq]

theorem capCode_bit (T : Pt3 → Bool) {p : Pt3} (hp : p ∈ ptsF3) :
    Nat.testBit (capCode T) (capIndex p) = T p := by
  have hs := dropAbove T (capIndex p) 0 ptsF3
  simp only [Nat.zero_add] at hs
  change Nat.testBit (listSum ptsF3 (term T)) (capIndex p) = T p
  rw [hs]
  have sum : listSum ptsF3 (fun q => if capIndex q ≤ capIndex p then term T q else 0) =
      listSum ptsF3 (fun q => if q = p then term T p else 0) + listSum ptsF3 (low T p) := by
    rw [← listSum_add]
    apply listSum_congr
    intro q hq
    by_cases h : capIndex q = capIndex p
    · have e := idx_eq hq hp h
      subst q
      simp [low]
    · have e : q ≠ p := fun h1 => h (congrArg capIndex h1)
      simp [low,e,show (capIndex q ≤ capIndex p) ↔ (capIndex q < capIndex p) by omega]
  rw [sum,singlePower p _ ptsF3 (by decide +kernel),ite_eq_left hp]
  have hz := Nat.testBit_lt_two_pow (low_lt T hp)
  cases he : T p with
  | false => simpa [term,he] using hz
  | true => rw [show term T p = 2 ^ capIndex p by simp [term,he],
      Nat.testBit_two_pow_add_eq,hz]; rfl

theorem capCode_eq {T U : Pt3 → Bool} :
    capCode T = capCode U ↔ ∀ p ∈ ptsF3, T p = U p := by
  constructor
  · intro e p hp
    rw [← capCode_bit T hp,← capCode_bit U hp,e]
  · intro h
    apply listSum_congr
    intro p hp
    rw [h p hp]

theorem canon_bit_witness (T : Pt3 → Bool) :
    ∃ t ∈ ptsF3, ∀ p ∈ ptsF3, Nat.testBit (canonCode T) (capIndex p) = T (plusPoint p t) := by
  obtain ⟨t,ht,he⟩ := canon_witness T
  refine ⟨t,ht,?_⟩
  intro p hp
  rw [← he]
  exact capCode_bit (fun q => T (plusPoint q t)) hp

end TorusReducible.Plane
