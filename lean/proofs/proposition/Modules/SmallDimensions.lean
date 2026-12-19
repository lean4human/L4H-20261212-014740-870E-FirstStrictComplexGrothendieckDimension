import Definitions
import Support
import CompactHull
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed

open scoped InnerProductSpace Matrix.Norms.Elementwise

namespace GrothendieckDimension

theorem dimension_one {A : CMatrix 1} (h : SchurBall 1 A) : RankOneHull 1 A := by
  obtain ⟨r,x,y,hx,hy,hA⟩ := euclidean_witness h
  refine ⟨1, fun _ => 1, fun _ _ => 1, fun _ j => A 0 j,
    fun _ => zero_le_one, by simp, fun _ _ => by simp, ?_, ?_⟩
  · intro k j
    apply (normSq_le_one_iff _).2
    change ‖A 0 j‖ ≤ 1
    rw [hA 0 j]
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hx 0)).trans (hy j))
  · intro i j
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp

private theorem functional_as_coefficients
    (f : CMatrix 2 →L[ℂ] ℂ) (A : CMatrix 2) :
    f A = ∑ i, ∑ j, f (Matrix.single i j 1) * A i j := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h : Matrix.single i j (A i j) = A i j • Matrix.single i j 1 := by
    ext k l
    by_cases h : i = k ∧ j = l <;> simp [h]
  rw [h, map_smul]
  exact mul_comm _ _

theorem dimension_two {A : CMatrix 2} (h : SchurBall 2 A) : RankOneHull 2 A := by
  apply rankOneHull_of_mem_convexHull
  by_contra hno
  let : LocallyConvexSpace ℝ (CMatrix 2) :=
    inferInstanceAs (LocallyConvexSpace ℝ (Fin 2 → Fin 2 → ℂ))
  obtain ⟨f,r,hf,hr⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (convex_convexHull ℝ (RankOneSet 2))
    (compact_convex_hull (rankOneSet_compact 2)).isClosed hno
  obtain ⟨m,x,y,hx,hy,hA⟩ := euclidean_witness h
  let c : Fin 2 → Fin 2 → ℂ := fun i j => f (Matrix.single i j 1)
  obtain ⟨a,b,ha,hb,hs⟩ := two_row_support c x y hx hy
  have hB : rankOne a b ∈ RankOneSet 2 := ⟨a,b,ha,hb,rfl⟩
  have hlt := hf (rankOne a b) (subset_convexHull ℝ _ hB)
  have hle : RCLike.re (f A) ≤ RCLike.re (f (rankOne a b)) := by
    rw [functional_as_coefficients f A, functional_as_coefficients f (rankOne a b)]
    change (∑ i, ∑ j, c i j * A i j).re ≤
      (∑ i, ∑ j, c i j * (star (a i) * b j)).re
    simpa only [Complex.re_sum, hA] using hs
  exact (not_lt_of_ge hle) (hlt.trans hr)

end GrothendieckDimension
