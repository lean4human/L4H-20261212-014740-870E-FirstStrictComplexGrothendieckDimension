import Target
import SmallDimensions
import ThreeDimensions

open GrothendieckDimension

theorem wishpool_solution : wishpool_target_prop := by
  change IsLeast {d | 1 ≤ d ∧ ∃ A, SchurBall d A ∧ ¬ RankOneHull d A} 3
  refine ⟨⟨by norm_num, strictMatrix, strictMatrix_schur, strictMatrix_not_hull⟩, ?_⟩
  intro d hd
  obtain ⟨hd, A, hA, hnot⟩ := hd
  by_contra hn
  have hsmall : d = 1 ∨ d = 2 := by omega
  rcases hsmall with rfl | rfl
  · exact hnot (dimension_one hA)
  · exact hnot (dimension_two hA)
