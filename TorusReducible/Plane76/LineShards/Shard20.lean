-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.LineSimd

@[expose] public section

namespace TorusReducible.Plane.Closure.Shard20

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

def repA : Nat := 19436692
def repB : Nat := 302512
def aPts : List Nat := [2, 4, 7, 10, 12, 15, 19, 21, 24]
def bPts : List Nat := [4, 5, 7, 8, 10, 11, 12, 15, 18]
def nIters : Nat := 7
def validIdx : List Nat := [1450, 2119, 20545, 20608, 20631, 27125, 42856, 42860, 42861, 43262, 43263, 43264, 45123, 45135, 46640, 46734, 46995, 48645, 48662, 48822, 51130, 53423, 53807, 55558, 55559, 55560, 56022, 56033, 58135, 58226, 58297, 58309, 58418, 58420]
def validMasks : List Nat := [934690, 3154836, 17892020, 17907892, 17842868, 20070917, 3408564, 18088628, 19923636, 3408788, 18088852, 19923860, 39060770, 38012195, 3416724, 19932048, 39059747, 26493460, 18104884, 19940004, 5808139, 26558484, 35196995, 38158626, 5128482, 34488610, 70656132, 3285396, 18154132, 19989168, 70648452, 3539844, 20054804, 3277716]

theorem shard_ok : simdShardOK repA repB aPts bPts nIters validIdx validMasks = true := by decide +kernel

theorem complete {idx : Nat} (hidx : idx < 63180) (hfree : ¬ LineCore1 repA repB (cap8Mask idx)) :
    cap8Mask idx ∈ validMasks :=
  simdShardOK_sound shard_ok hidx hfree

end TorusReducible.Plane.Closure.Shard20
