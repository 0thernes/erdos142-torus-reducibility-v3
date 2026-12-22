-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.LineSimd

@[expose] public section

namespace TorusReducible.Plane.Closure.Shard14

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

def repA : Nat := 276138
def repB : Nat := 379205
def aPts : List Nat := [1, 3, 5, 7, 9, 10, 12, 13, 18]
def bPts : List Nat := [0, 2, 6, 8, 11, 14, 15, 16, 18]
def nIters : Nat := 8
def validIdx : List Nat := [8591, 8599, 8669, 8718, 8895, 8948, 8954, 9219, 9235, 9236, 9237, 9640, 9645, 9909, 9928, 9929, 11234, 11328, 11491, 11608, 11611, 12001, 12419, 12647, 12655, 13501, 13564, 13565, 13566, 16620, 16621, 16932, 16940, 16941, 18985, 19352, 19581, 19605, 25602, 29884, 32500, 62936]
def validMasks : List Nat := [19046680, 19075184, 19071537, 19039260, 21184624, 21119600, 21168752, 25297714, 25363056, 25362994, 25363026, 214322, 214196, 4343090, 4408624, 4408432, 42123416, 42141746, 35852337, 35788849, 35850289, 170074, 8586034, 8586546, 8602898, 69341364, 69406896, 69406769, 69406865, 207154, 207028, 33695924, 33761332, 33761329, 180889, 67309748, 67313844, 67315860, 35858449, 21185616, 71516336, 71469082]

theorem shard_ok : simdShardOK repA repB aPts bPts nIters validIdx validMasks = true := by decide +kernel

theorem complete {idx : Nat} (hidx : idx < 63180) (hfree : ¬ LineCore1 repA repB (cap8Mask idx)) :
    cap8Mask idx ∈ validMasks :=
  simdShardOK_sound shard_ok hidx hfree

end TorusReducible.Plane.Closure.Shard14
