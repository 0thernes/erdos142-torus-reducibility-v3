-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.LineSimd

@[expose] public section

namespace TorusReducible.Plane.Closure.Shard22

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

def repA : Nat := 19436692
def repB : Nat := 19440402
def aPts : List Nat := [2, 4, 7, 10, 12, 15, 19, 21, 24]
def bPts : List Nat := [1, 4, 8, 9, 13, 15, 19, 21, 24]
def nIters : Nat := 6
def validIdx : List Nat := [1684, 1963, 4254, 6425, 9045, 9315, 11599, 13597, 15793, 18633, 20359, 20928, 22805, 23359, 25084, 27928, 29746, 32036, 32317, 34785, 37137, 39416, 39693, 41988, 44034, 44308, 46759, 48763, 50756, 53775, 55486, 56059, 57913, 58197, 60476, 62479]
def validMasks : List Nat := [2435153, 2697290, 5325924, 9507428, 21023009, 25217161, 35727441, 69343313, 17090849, 17449761, 68240546, 34686052, 71897609, 71903244, 75842578, 70337570, 19474504, 42518672, 42604704, 71903496, 26265729, 75842818, 75907650, 42518660, 71832657, 70260817, 75768420, 75776586, 71864401, 71897225, 19546401, 42606881, 75792996, 26280548, 42599713, 42600610]

theorem shard_ok : simdShardOK repA repB aPts bPts nIters validIdx validMasks = true := by decide +kernel

theorem complete {idx : Nat} (hidx : idx < 63180) (hfree : ¬ LineCore1 repA repB (cap8Mask idx)) :
    cap8Mask idx ∈ validMasks :=
  simdShardOK_sound shard_ok hidx hfree

end TorusReducible.Plane.Closure.Shard22
