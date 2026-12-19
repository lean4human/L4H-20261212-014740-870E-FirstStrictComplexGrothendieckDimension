import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace GrothendieckDimension

open Finset

variable {m : ℕ}

def avg (w f : Fin m → ℝ) : ℝ := ∑ k, w k * f k

theorem avg_const (w : Fin m → ℝ) (h : ∑ k, w k = 1) (c : ℝ) :
    avg w (fun _ => c) = c := by rw [avg, ← sum_mul, h, one_mul]

theorem avg_congr {w f g : Fin m → ℝ} (h : ∀ k, 0 < w k → f k = g k)
    (hw : ∀ k, 0 ≤ w k) : avg w f = avg w g := by
  apply sum_congr rfl
  intro k _
  rcases (hw k).eq_or_lt with hk | hk
  · simp [← hk]
  · rw [h k hk]

theorem avg_mono {w f g : Fin m → ℝ} (hw : ∀ k, 0 ≤ w k)
    (h : ∀ k, 0 < w k → f k ≤ g k) : avg w f ≤ avg w g := by
  apply sum_le_sum
  intro k _
  rcases (hw k).eq_or_lt with hk | hk
  · simp [← hk]
  · exact mul_le_mul_of_nonneg_left (h k hk) hk.le

theorem avg_add (w f g : Fin m → ℝ) :
    avg w (fun k => f k + g k) = avg w f + avg w g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (w f g : Fin m → ℝ) :
    avg w (fun k => f k - g k) = avg w f - avg w g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_smul (w f : Fin m → ℝ) (c : ℝ) :
    avg w (fun k => c * f k) = c * avg w f := by
  rw [avg, avg, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem avg_zero_positive {w f : Fin m → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hf : ∀ k, 0 ≤ f k) (h : avg w f ≤ 0) (k : Fin m) (hk : 0 < w k) : f k = 0 := by
  apply le_antisymm _ (hf k)
  by_contra hnot
  have hp := mul_pos hk (lt_of_not_ge hnot)
  have hb : w k * f k ≤ avg w f :=
    single_le_sum (fun j _ => mul_nonneg (hw j) (hf j)) (mem_univ k)
  linarith

theorem avg_star_prod_re {w : Fin m → ℝ} (f : Fin m → ℂ) :
    (∑ k, (w k : ℂ) * f k).re = avg w (fun k => (f k).re) := by
  simp [Complex.re_sum, Complex.mul_re, avg]

theorem avg_star_prod_im {w : Fin m → ℝ} (f : Fin m → ℂ) :
    (∑ k, (w k : ℂ) * f k).im = avg w (fun k => (f k).im) := by
  simp [Complex.im_sum, Complex.mul_im, avg]

theorem normSq_sub_eq (x y : ℂ) :
    Complex.normSq (x - y) = Complex.normSq x + Complex.normSq y - 2 * (star x * y).re := by
  simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re]
  ring

theorem normSq_add_eq (x y : ℂ) :
    Complex.normSq (x + y) = Complex.normSq x + Complex.normSq y + 2 * (star x * y).re := by
  simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re]
  ring

theorem avg_normSq_sub (w : Fin m → ℝ) (x y : Fin m → ℂ) :
    avg w (fun k => Complex.normSq (x k - y k)) =
      avg w (fun k => Complex.normSq (x k)) + avg w (fun k => Complex.normSq (y k)) -
        2 * avg w (fun k => (star (x k) * y k).re) := by
  simp_rw [normSq_sub_eq, avg_sub, avg_add, avg_smul]

theorem eq_of_avg_saturated {w : Fin m → ℝ} {x y : Fin m → ℂ}
    (hw : ∀ k, 0 ≤ w k) (hx : avg w (fun k => Complex.normSq (x k)) ≤ 1)
    (hy : avg w (fun k => Complex.normSq (y k)) ≤ 1)
    (hxy : avg w (fun k => (star (x k) * y k).re) = 1) :
    ∀ k, 0 < w k → x k = y k := by
  intro k hk
  have h : avg w (fun j => Complex.normSq (x j - y j)) ≤ 0 := by
    rw [avg_normSq_sub, hxy]
    linarith
  have he := avg_zero_positive hw (fun j => Complex.normSq_nonneg (x j - y j)) h k hk
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp he)

end GrothendieckDimension
