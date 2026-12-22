-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.Normalize
public import TorusReducible.Plane76.Catalogue

@[expose] public section

namespace TorusReducible.Plane

def Listed (k : Nat) (T : Pt3 → Bool) : Prop := capCode T ∈ catalogue k

theorem listed_reps : Representatives Listed := by
  intro k _ T hcap hk
  obtain ⟨t,_,ht⟩ := canon_witness T
  refine ⟨t, ?_⟩
  unfold Listed move3
  rw [ht]
  exact catalogue_complete hcap hk

theorem listed_board {B : Board} (h : passes B = true) :
    ∃ B' : Board, passes B' = true ∧ Listed 9 (sliceAt B' 0 0) ∧
      Listed 9 (sliceAt B' 0 1) ∧ Listed 8 (sliceAt B' 2 2) :=
  normalize_three listed_reps h

theorem noPlane76_of_listed (hc : NormalizedExclusion Listed) : NoPlane76 :=
  noPlane76_of_normalized listed_reps hc

end TorusReducible.Plane
