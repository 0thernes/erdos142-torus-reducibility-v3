-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.LineSimd

@[expose] public section

namespace TorusReducible.Plane.Closure.Shard17

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

def repA : Nat := 276138
def repB : Nat := 19436692
def aPts : List Nat := [1, 3, 5, 7, 9, 10, 12, 13, 18]
def bPts : List Nat := [2, 4, 7, 10, 12, 15, 19, 21, 24]
def nIters : Nat := 7
def validIdx : List Nat := [2328, 5667, 6291, 7641, 9051, 9066, 9976, 11197, 14979, 17350, 19345, 20623, 20849, 20855, 21763, 25027, 25569, 25572, 25592, 25699, 25720, 27436, 31073, 31145, 31148, 31149, 32266, 34920, 34966, 34979, 58260, 58395, 62590, 63114]
def validMasks : List Nat := [3342993, 1247889, 9584793, 2298513, 21055652, 21170220, 4367656, 42156306, 16894116, 33692305, 67276908, 17942688, 34736785, 34802193, 43129345, 43204626, 34740753, 34804241, 43125265, 26362385, 51577361, 21694500, 43190800, 59981840, 59916816, 59965968, 21088416, 58868496, 43189008, 59900688, 59900673, 59900433, 43124881, 21563436]

theorem shard_ok : simdShardOK repA repB aPts bPts nIters validIdx validMasks = true := by decide +kernel

theorem complete {idx : Nat} (hidx : idx < 63180) (hfree : ¬ LineCore1 repA repB (cap8Mask idx)) :
    cap8Mask idx ∈ validMasks :=
  simdShardOK_sound shard_ok hidx hfree

end TorusReducible.Plane.Closure.Shard17
