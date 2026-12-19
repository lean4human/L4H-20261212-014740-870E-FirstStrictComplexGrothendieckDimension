import Disk
import Mathlib.Analysis.InnerProductSpace.Basic

open scoped InnerProductSpace
open Complex

namespace GrothendieckDimension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem row_bound (c₀ c₁ w : ℂ) (y₀ y₁ : E)
    (hy₀ : ‖y₀‖ ≤ 1) (hy₁ : ‖y₁‖ ≤ 1) (hw : ‖w‖ = 1)
    (hcross : (star c₀ * c₁ * ⟪y₀,y₁⟫_ℂ).re ≤ (star c₀ * c₁ * w).re) :
    ‖c₀ • y₀ + c₁ • y₁‖ ≤ ‖c₀ + c₁ * w‖ := by
  have h₀ : ‖c₀ • y₀‖ ≤ ‖c₀‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) hy₀
  have h₁ : ‖c₁ • y₁‖ ≤ ‖c₁‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) hy₁
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [@norm_add_sq ℂ E, @norm_add_sq ℂ ℂ, inner_smul_left, inner_smul_right,
    RCLike.inner_apply, RCLike.re_to_complex]
  simp only [norm_mul, hw, mul_one]
  have he : star c₀ * (c₁ * ⟪y₀,y₁⟫_ℂ) = star c₀ * c₁ * ⟪y₀,y₁⟫_ℂ := by ring
  have he' : c₁ * w * star c₀ = star c₀ * c₁ * w := by ring
  change ‖c₀ • y₀‖ ^ 2 + 2 * (star c₀ * (c₁ * ⟪y₀,y₁⟫_ℂ)).re + ‖c₁ • y₁‖ ^ 2 ≤
    ‖c₀‖ ^ 2 + 2 * (c₁ * w * star c₀).re + ‖c₁‖ ^ 2
  rw [he, he']
  linarith [(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h₀,
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h₁]

private theorem maximizing_phase (z : ℂ) :
    ∃ a : ℂ, ‖a‖ ≤ 1 ∧ (star a * z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨0, by simp, by simp [hz]⟩
  refine ⟨z / (‖z‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_pos_iff.mpr hz).ne']
  · have hconj (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    have hs : star (z / (‖z‖ : ℂ)) = star z / (‖z‖ : ℂ) := by
      change (starRingEnd ℂ) (z / (‖z‖ : ℂ)) = star z / (‖z‖ : ℂ)
      rw [map_div₀]
      congr 1
      exact hconj _
    rw [hs, div_mul_eq_mul_div]
    have hnorm : star z * z = (‖z‖ : ℂ)^2 := Complex.conj_mul' z
    rw [hnorm]
    have hn : (↑‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hz).ne'
    rw [pow_two, mul_div_cancel_right₀ _ hn, Complex.ofReal_re]

theorem two_row_support (c : Fin 2 → Fin 2 → ℂ) (x y : Fin 2 → E)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1) :
    ∃ a b : Fin 2 → ℂ, (∀ i, ‖a i‖ ≤ 1) ∧ (∀ j, ‖b j‖ ≤ 1) ∧
      (∑ i, (∑ j, c i j * ⟪x i,y j⟫_ℂ).re) ≤
        ∑ i, (∑ j, c i j * (star (a i) * b j)).re := by
  let z := ⟪y 0,y 1⟫_ℂ
  have hz : ‖z‖ ≤ 1 := norm_inner_le_norm _ _ |>.trans
    ((mul_le_of_le_one_left (norm_nonneg _) (hy 0)).trans (hy 1))
  obtain ⟨w, hw, h₀, h₁⟩ := push_to_circle (star (c 0 0) * c 0 1)
    (star (c 1 0) * c 1 1) z hz
  have hcross (i : Fin 2) :
      (star (c i 0) * c i 1 * z).re ≤ (star (c i 0) * c i 1 * w).re := by
    fin_cases i
    · exact h₀
    · exact h₁
  choose a ha hpa using fun i : Fin 2 => maximizing_phase (c i 0 + c i 1 * w)
  let b : Fin 2 → ℂ := ![1, w]
  refine ⟨a, b, ha, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [b, hw]
  apply Finset.sum_le_sum
  intro i _
  have hxi := re_inner_le_norm (𝕜 := ℂ) (x i) (c i 0 • y 0 + c i 1 • y 1)
  change (⟪x i,c i 0 • y 0 + c i 1 • y 1⟫_ℂ).re ≤
      ‖x i‖ * ‖c i 0 • y 0 + c i 1 • y 1‖ at hxi
  have hprod := mul_le_of_le_one_left (norm_nonneg (c i 0 • y 0 + c i 1 • y 1)) (hx i)
  have hrow := row_bound (c i 0) (c i 1) w (y 0) (y 1) (hy 0) (hy 1) hw (hcross i)
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  change (c i 0 * ⟪x i,y 0⟫_ℂ + c i 1 * ⟪x i,y 1⟫_ℂ).re ≤
    (c i 0 * (star (a i) * 1) + c i 1 * (star (a i) * w)).re
  rw [mul_one]
  have hr : c i 0 * star (a i) + c i 1 * (star (a i) * w) =
      star (a i) * (c i 0 + c i 1 * w) := by ring
  rw [hr, hpa]
  simpa only [inner_add_right, inner_smul_right] using hxi.trans (hprod.trans hrow)

end GrothendieckDimension
