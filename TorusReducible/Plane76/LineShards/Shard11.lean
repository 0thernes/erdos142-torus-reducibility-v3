-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.LineSimd

@[expose] public section

namespace TorusReducible.Plane.Closure.Shard11

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

def repA : Nat := 276138
def repB : Nat := 363412
def aPts : List Nat := [1, 3, 5, 7, 9, 10, 12, 13, 18]
def bPts : List Nat := [2, 4, 7, 8, 9, 11, 15, 16, 18]
def nIters : Nat := 11
def validIdx : List Nat := [19425, 20360]
def validMasks : List Nat := [67179952, 68240560]

theorem shard_ok : simdShardOK repA repB aPts bPts nIters validIdx validMasks = true := by decide +kernel

theorem complete {idx : Nat} (hidx : idx < 63180) (hfree : ¬ LineCore1 repA repB (cap8Mask idx)) :
    cap8Mask idx ∈ validMasks :=
  simdShardOK_sound shard_ok hidx hfree

end TorusReducible.Plane.Closure.Shard11
