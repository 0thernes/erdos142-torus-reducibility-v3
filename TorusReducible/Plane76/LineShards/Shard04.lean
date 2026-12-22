-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.LineSimd

@[expose] public section

namespace TorusReducible.Plane.Closure.Shard04

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

def repA : Nat := 276138
def repB : Nat := 302512
def aPts : List Nat := [1, 3, 5, 7, 9, 10, 12, 13, 18]
def bPts : List Nat := [4, 5, 7, 8, 10, 11, 12, 15, 18]
def nIters : Nat := 11
def validIdx : List Nat := []
def validMasks : List Nat := []

theorem shard_ok : simdShardOK repA repB aPts bPts nIters validIdx validMasks = true := by decide +kernel

theorem complete {idx : Nat} (hidx : idx < 63180) (hfree : ¬ LineCore1 repA repB (cap8Mask idx)) :
    cap8Mask idx ∈ validMasks :=
  simdShardOK_sound shard_ok hidx hfree

end TorusReducible.Plane.Closure.Shard04
