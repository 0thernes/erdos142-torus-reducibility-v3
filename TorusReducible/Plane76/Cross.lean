-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.Base
public import TorusReducible.Plane76.Blocks

@[expose] public section

namespace TorusReducible.Plane.Blocks
set_option maxHeartbeats 80000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 8192

def idx (p : Pt3) := 81*p.1 + 9*p.2.1 + p.2.2
def live (y : Pt3) := core (idx y)
def member (i : Nat) (p : Pt3) := (board (idx p)).testBit i
def witness (i : Nat) (p : Pt3) := (live p).testBit i
def joinMask (f : Pt3 → Nat) (xs : List Pt3) :=
  xs.foldr (fun x acc => f x ||| acc) 0

theorem choose {f : Pt3 → Nat} {xs : List Pt3} {i : Nat}
    (h : (joinMask f xs).testBit i = true) :
    ∃ p ∈ xs, (f p).testBit i = true := by
  induction xs with
  | nil => simp [joinMask] at h
  | cons p l ih =>
    change (f p ||| joinMask f l).testBit i = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    cases h with
    | inl hp => exact ⟨p,by simp,hp⟩
    | inr hl =>
      obtain ⟨q,hq,h⟩ := ih hl
      exact ⟨q,List.mem_cons_of_mem _ hq,h⟩

def partner (y x : Pt3) : Pt3 :=
  ((2*y.1+3-x.1)%3,(2*y.2.1+9-x.2.1)%9,(2*y.2.2+9-x.2.2)%9)

def endpoints (y x : Pt3) : Nat :=
  let z := partner y x
  if x.1 < 3 ∧ x.2.1 < 9 ∧ x.2.2 < 9 ∧ x ≠ z ∧ isMid399 x z y = true
  then live x &&& live z else 0

-- Only one endpoint of each possible diagonal needs to be proposed.
def candidates (y : Pt3) : List Pt3 :=
  match 3*(y.2.1%3) + y.2.2%3 with
  | 0 => ptsF3.map (embed 1 1)
  | 1 => ptsF3.map (embed 1 0)
  | 3 => ptsF3.map (embed 0 1)
  | 4 => ptsF3.map (embed 0 0)
  | 8 => ptsF3.map (embed 0 0) ++ ptsF3.map (embed 0 1)
  | _ => []

def ok (y : Pt3) : Bool :=
  decide (live y &&& (board (idx y) &&& joinMask (endpoints y) (candidates y)) = live y)

theorem nonempty : joinMask live grid399Pts = 2^6732-1 := by decide +kernel
theorem contained : grid399Pts.all ok = true := by decide +kernel

theorem valid {i : Nat} (hi : i < 6732) :
    IsMidpointCore c3c9c9Space (witness i) ∧
    ∀ y ∈ grid399Pts, witness i y = true → member i y = true := by
  have bit : (joinMask live grid399Pts).testBit i = true := by
    rw [nonempty,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  have incl (p : Pt3) (hp : p ∈ grid399Pts) (h : witness i p = true) :
      member i p = true ∧ (joinMask (endpoints p) (candidates p)).testBit i = true := by
    have a := List.all_eq_true.mp contained p hp
    unfold ok at a
    have b := congrArg (fun n : Nat => n.testBit i) (of_decide_eq_true a)
    unfold witness at h
    simp only [Nat.testBit_and,h,Bool.true_and,Bool.and_eq_true] at b
    exact b
  refine ⟨⟨choose bit, ?_⟩,fun p hp h => (incl p hp h).1⟩
  intro p hp h
  obtain ⟨x,_,hx⟩ := choose (incl p hp h).2
  unfold endpoints at hx
  dsimp only at hx
  split at hx
  · rename_i good
    rw [Nat.testBit_and,Bool.and_eq_true] at hx
    exact ⟨x,mem_grid399Pts.mpr ⟨good.1,good.2.1,good.2.2.1⟩,
      partner p x,mem_grid399Pts.mpr ⟨Nat.mod_lt _ (by decide),
      Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩,
      hx.1,hx.2,good.2.2.2.1,good.2.2.2.2⟩
  · simp at hx

theorem blocked {i : Nat} (hi : i < 6732) : ¬ IsMidpointReducible c3c9c9Space (member i) :=
  fun h => h (witness i) (valid hi).2 (valid hi).1

end TorusReducible.Plane.Blocks
