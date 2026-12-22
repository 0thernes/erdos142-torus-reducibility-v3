-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.Cross
public import TorusReducible.Plane76.NormalizedCatalogue

@[expose] public section

namespace TorusReducible.Plane.Blocks

def six : List (List Nat) := [[0,4,8],[1,3,8],[0,1,2],[0,3,6],[3,4,5],[1,4,7]]

/-- This involves only individual lines. No five-fibre peelability test is assumed. -/
def ListedSix (B : Board) : Prop :=
  Listed 9 (sliceAt B 0 0) ∧ Listed 9 (sliceAt B 0 1) ∧ Listed 8 (sliceAt B 2 2) ∧
  sizes (readBoard B) = [9,9,8,9,9,8,8,8,8] ∧
  ∀ ids ∈ six, locPeels (readBoard B) ids = true

def SixCoverage : Prop :=
  ∀ B : Board, ListedSix B → ∃ i < 6732, ∀ p ∈ grid399Pts,
    member i p = true → restrictTo [0,1,3,4,8] (readBoard B) p = true

theorem subtest {S : Pt3 → Bool} {J K : List Nat}
    (incl : ∀ x ∈ J, x ∈ K) (h : locPeels S K = true) : locPeels S J = true := by
  apply (test_sound _ _).mpr
  refine isMidpointReducible_subset ?_ ((test_sound _ _).mp h)
  intro p _ hp
  simp only [restrictTo, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
  exact ⟨hp.1, incl _ hp.2⟩

theorem split_cross (B : Board) (hp : passes B = true)
    (ha : Listed 9 (sliceAt B 0 0)) (hb : Listed 9 (sliceAt B 0 1))
    (hc : Listed 8 (sliceAt B 2 2)) : ListedSix B := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hp
  refine ⟨ha,hb,hc,hp.1,?_⟩
  intro ids h
  have H : locPeels (readBoard B) [0,1,3,4,8] = true := hp.2 _ (by decide)
  simp only [six,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact subtest (by intro x hx; simp at hx ⊢; omega) H
  · exact subtest (by intro x hx; simp at hx ⊢; omega) H
  all_goals exact hp.2 _ (by decide)

theorem exclusion_of_six (h : SixCoverage) : NormalizedExclusion Listed := by
  intro B hp ha hb hc
  obtain ⟨i,hi,hsub⟩ := h B (split_cross B hp ha hb hc)
  simp only [passes,Bool.and_eq_true,List.all_eq_true] at hp
  have hcros := (test_sound _ _).mp (hp.2 [0,1,3,4,8] (by decide))
  exact blocked hi (isMidpointReducible_subset hsub hcros)

theorem noPlane76_of_six (h : SixCoverage) : NoPlane76 :=
  noPlane76_of_listed (exclusion_of_six h)

end TorusReducible.Plane.Blocks
