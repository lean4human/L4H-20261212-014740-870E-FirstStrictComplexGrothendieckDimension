import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue

open Set

namespace GrothendieckDimension

private theorem direction (c d : ℂ) :
    ∃ u : ℂ, u ≠ 0 ∧ (c * u).re = 0 ∧ 0 ≤ (d * u).re := by
  let u := if c = 0 then 1 else Complex.I * star c
  have hu : u ≠ 0 := by
    by_cases hc : c = 0
    · simp [u, hc]
    · simp [u, hc, Complex.I_ne_zero]
  have he : (c * u).re = 0 := by
    by_cases hc : c = 0
    · simp [hc]
    · simp [u, hc, Complex.mul_re, Complex.mul_im]
      ring
  by_cases hd : 0 ≤ (d * u).re
  · exact ⟨u, hu, he, hd⟩
  · exact ⟨-u, neg_ne_zero.mpr hu, by simp only [mul_neg, Complex.neg_re, he, neg_zero],
      by simpa only [mul_neg, Complex.neg_re, neg_nonneg] using le_of_not_ge hd⟩

private theorem re_add_smul (c z u : ℂ) (t : ℝ) :
    (c * (z + t • u)).re = (c * z).re + t * (c * u).re := by
  rw [mul_add, Complex.add_re, Complex.real_smul]
  congr 1
  rw [show c * ((t : ℂ) * u) = (t : ℂ) * (c * u) by ring]
  simp [Complex.mul_re]

theorem push_to_circle (c d z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ (c * z).re ≤ (c * w).re ∧ (d * z).re ≤ (d * w).re := by
  obtain ⟨u, hu, hcu, hdu⟩ := direction c d
  let t := (‖z‖ + 1) / ‖u‖
  have ht : 0 ≤ t := by positivity
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let f : ℝ → ℝ := fun s => ‖z + s • u‖
  have hc : Continuous f := by unfold f; fun_prop
  have hf₀ : f 0 ≤ 1 := by simpa [f] using hz
  have hnorm : ‖t • u‖ = ‖z‖ + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    exact div_mul_cancel₀ _ hu'.ne'
  have hf₁ : 1 ≤ f t := by
    have hh := norm_sub_le (z + t • u) z
    rw [add_sub_cancel_left, hnorm] at hh
    change 1 ≤ ‖z + t • u‖
    linarith
  obtain ⟨s, hs, hval⟩ := intermediate_value_Icc ht hc.continuousOn
      (show (1 : ℝ) ∈ Icc (f 0) (f t) from ⟨hf₀, hf₁⟩)
  refine ⟨z + s • u, hval, ?_, ?_⟩
  · rw [re_add_smul, hcu, mul_zero, add_zero]
  · rw [re_add_smul]
    exact le_add_of_nonneg_right (mul_nonneg hs.1 hdu)

end GrothendieckDimension
