-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.LineSimd

@[expose] public section

namespace TorusReducible.Plane.Closure.Shard19

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

def repA : Nat := 19436692
def repB : Nat := 276138
def aPts : List Nat := [2, 4, 7, 10, 12, 15, 19, 21, 24]
def bPts : List Nat := [1, 3, 5, 7, 9, 10, 12, 13, 18]
def nIters : Nat := 10
def validIdx : List Nat := [4593, 11105, 11143, 13740, 17908, 19306, 31778, 42117, 48839, 55593, 55717]
def validMasks : List Nat := [4593932, 37896852, 37767828, 69276848, 34212146, 67192114, 19534384, 6689412, 54542996, 38158598, 21369100]

theorem shard_ok : simdShardOK repA repB aPts bPts nIters validIdx validMasks = true := by decide +kernel

theorem complete {idx : Nat} (hidx : idx < 63180) (hfree : ¬ LineCore1 repA repB (cap8Mask idx)) :
    cap8Mask idx ∈ validMasks :=
  simdShardOK_sound shard_ok hidx hfree

end TorusReducible.Plane.Closure.Shard19
