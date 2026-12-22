-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.LineSimd

@[expose] public section

namespace TorusReducible.Plane.Closure.Shard18

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

def repA : Nat := 276138
def repB : Nat := 19450124
def aPts : List Nat := [1, 3, 5, 7, 9, 10, 12, 13, 18]
def bPts : List Nat := [2, 3, 8, 11, 14, 15, 19, 21, 24]
def nIters : Nat := 10
def validIdx : List Nat := [6710, 9890, 16222, 16958, 44026, 46112, 46115, 46154, 46560, 50650, 57771]
def validMasks : List Nat := [8721164, 4265292, 67441420, 33628941, 20452432, 47195396, 105915652, 38806796, 20455953, 72912968, 43549193]

theorem shard_ok : simdShardOK repA repB aPts bPts nIters validIdx validMasks = true := by decide +kernel

theorem complete {idx : Nat} (hidx : idx < 63180) (hfree : ¬ LineCore1 repA repB (cap8Mask idx)) :
    cap8Mask idx ∈ validMasks :=
  simdShardOK_sound shard_ok hidx hfree

end TorusReducible.Plane.Closure.Shard18
