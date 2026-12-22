-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.LineSimd

@[expose] public section

namespace TorusReducible.Plane.Closure.Shard16

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

def repA : Nat := 276138
def repB : Nat := 463750
def aPts : List Nat := [1, 3, 5, 7, 9, 10, 12, 13, 18]
def bPts : List Nat := [1, 2, 7, 8, 9, 12, 16, 17, 18]
def nIters : Nat := 10
def validIdx : List Nat := [11268, 11295, 12613, 13798, 13830, 19573]
def validMasks : List Nat := [42075433, 42107945, 8553769, 71442540, 71475304, 67281004]

theorem shard_ok : simdShardOK repA repB aPts bPts nIters validIdx validMasks = true := by decide +kernel

theorem complete {idx : Nat} (hidx : idx < 63180) (hfree : ¬ LineCore1 repA repB (cap8Mask idx)) :
    cap8Mask idx ∈ validMasks :=
  simdShardOK_sound shard_ok hidx hfree

end TorusReducible.Plane.Closure.Shard16
