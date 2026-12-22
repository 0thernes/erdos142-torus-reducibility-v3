-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.Codec
public import TorusReducible.Plane76.Forms
public import TorusReducible.Plane76.FormData

@[expose] public section

namespace TorusReducible.Plane.FormBridge

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

def take27 (tab i : Nat) := (tab >>> (27*i)) &&& 134217727
def rep (i : Nat) := take27 repBits i
def moved (i : Nat) := take27 shiftBits i
def pt (i : Nat) : Pt3 := (i/9,(i/3)%3,i%3)
def dot (a p : Pt3) := (a.1*p.1 + a.2.1*p.2.1 + a.2.2*p.2.2)%3
def applyRows (a b c p : Pt3) : Pt3 := (dot a p,dot b p,dot c p)
def plane (a : Pt3) (d : Nat) := take27 planeBits (3*capIndex a+d)
def imageCode (a b c : Pt3) : Nat :=
  (((plane a 0 &&& (plane b 0 ||| plane b 1)) ||| (plane a 1 &&& plane b 0))
    &&& (plane c 0 ||| plane c 1)) |||
  (((plane a 1 &&& (plane b 1 ||| plane b 2)) ||| (plane a 2 &&& plane b 1))
    &&& plane c 2)

def hint (a b c : Pt3) : Nat :=
  ((hintRows[capIndex a]?.getD 0) >>> (12*(27*capIndex b+capIndex c))) &&& 4095

def checkRows (a b c : Pt3) : Bool :=
  let j := hint a b c
  if j < 2106 then decide (imageCode a b c = moved j)
  else
    let p := pt (j-2106)
    decide (2106 < j ∧ j < 2133 ∧ applyRows a b c p = (0,0,0))

def shiftsOK (i : Nat) : Bool :=
  decide (rep i ∈ Join.forms) && ptsF3.all fun t =>
    let m := moved (27*i+capIndex t)
    decide (rep i ≤ m ∧ m < 134217728) &&
      ptsF3.all fun p =>
        m.testBit (capIndex p) == (rep i).testBit (capIndex (plusPoint p t))

theorem planesOK : (ptsF3.all fun a => (List.range 3).all fun d => ptsF3.all fun p =>
    (plane a d).testBit (capIndex p) == decide (dot a p = d)) = true := by decide +kernel
theorem validShifts : ((List.range 78).all shiftsOK) = true := by decide +kernel
theorem validRows : (ptsF3.all fun a => ptsF3.all fun b => ptsF3.all fun c =>
    checkRows a b c) = true := by decide +kernel

end TorusReducible.Plane.FormBridge
