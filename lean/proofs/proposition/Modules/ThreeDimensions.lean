import Definitions
import Weighted

open Complex Finset

namespace GrothendieckDimension

private noncomputable def leftVectors : Fin 3 → Fin 2 → ℂ :=
  ![![1, 0], ![0, 1], ![3/5, 4/5]]

private noncomputable def rightVectors : Fin 3 → Fin 2 → ℂ :=
  ![![1, 0], ![0, 1], ![3/5, (4/5)*I]]

noncomputable def strictMatrix : CMatrix 3 := fun i j =>
  ∑ t, star (leftVectors i t) * rightVectors j t

theorem strictMatrix_schur : SchurBall 3 strictMatrix := by
  refine ⟨2,leftVectors,rightVectors,?_,?_,fun _ _ => rfl⟩
  · intro i
    fin_cases i <;> norm_num [leftVectors, Fin.sum_univ_two, Complex.normSq_apply,
      Complex.div_re, Complex.div_im, Complex.normSq_ofNat]
  · intro i
    fin_cases i <;> norm_num [rightVectors, Fin.sum_univ_two, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_ofNat]

private theorem strictMatrix_entries :
    strictMatrix 0 0 = 1 ∧ strictMatrix 1 1 = 1 ∧ strictMatrix 0 1 = 0 ∧
    strictMatrix 2 0 = 3/5 ∧ strictMatrix 2 1 = 4/5 ∧
    strictMatrix 0 2 = 3/5 ∧ strictMatrix 1 2 = (4/5)*I := by
  norm_num [strictMatrix, leftVectors, rightVectors, Fin.sum_univ_two, map_div₀, map_ofNat]

private theorem avg_norm_le_one {m : ℕ} {w : Fin m → ℝ} {f : Fin m → ℂ}
    (hw : ∀ k, 0 ≤ w k) (hw₁ : ∑ k, w k = 1)
    (hf : ∀ k, Complex.normSq (f k) ≤ 1) :
    avg w (fun k => Complex.normSq (f k)) ≤ 1 := by
  rw [← avg_const w hw₁ 1]
  exact avg_mono hw (fun k _ => hf k)

private theorem full_norm_on_support {m : ℕ} {w : Fin m → ℝ} {f : Fin m → ℂ}
    (hw : ∀ k, 0 ≤ w k) (hw₁ : ∑ k, w k = 1)
    (hf : ∀ k, Complex.normSq (f k) ≤ 1)
    (havg : avg w (fun k => Complex.normSq (f k)) = 1) :
    ∀ k, 0 < w k → Complex.normSq (f k) = 1 := by
  have h : avg w (fun k => 1 - Complex.normSq (f k)) ≤ 0 := by
    rw [avg_sub, avg_const _ hw₁, havg, sub_self]
  intro k hk
  have eq := avg_zero_positive hw (fun i => sub_nonneg.mpr (hf i)) h k hk
  linarith

private theorem normalized_pair {m : ℕ} {w : Fin m → ℝ} {f g : Fin m → ℂ}
    (hw : ∀ k, 0 ≤ w k) (hw₁ : ∑ k, w k = 1)
    (hf : ∀ k, Complex.normSq (f k) ≤ 1) (hg : ∀ k, Complex.normSq (g k) ≤ 1)
    (hp : avg w (fun k => (star (f k) * g k).re) = 1) :
    ∀ k, 0 < w k → f k = g k ∧ Complex.normSq (f k) = 1 := by
  have he := eq_of_avg_saturated hw (avg_norm_le_one hw hw₁ hf) (avg_norm_le_one hw hw₁ hg) hp
  have hn : avg w (fun k => Complex.normSq (f k)) = 1 := by
    rw [← hp]
    apply avg_congr _ hw
    intro k hk
    rw [← he k hk]
    simp [Complex.mul_re, Complex.normSq_apply]
  exact fun k hk => ⟨he k hk, full_norm_on_support hw hw₁ hf hn k hk⟩

private noncomputable def mix (x y : ℂ) : ℂ := ((3/5 : ℝ) : ℂ) * x + ((4/5 : ℝ) : ℂ) * y

private theorem mix_norm (x y : ℂ) :
    Complex.normSq (mix x y) = (9/25) * Complex.normSq x + (16/25) * Complex.normSq y +
      (24/25) * (star x * y).re := by
  simp [mix, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]
  ring

private theorem cross_zero_from_mixing {m : ℕ} {w : Fin m → ℝ} {x y f : Fin m → ℂ}
    (hw : ∀ k, 0 ≤ w k) (hw₁ : ∑ k, w k = 1)
    (hx : ∀ k, 0 < w k → Complex.normSq (x k) = 1)
    (hy : ∀ k, 0 < w k → Complex.normSq (y k) = 1)
    (hcross : avg w (fun k => (star (x k) * y k).re) = 0)
    (hf : ∀ k, Complex.normSq (f k) ≤ 1)
    (hpair : avg w (fun k => (star (f k) * mix (x k) (y k)).re) = 1) :
    ∀ k, 0 < w k → (star (x k) * y k).re = 0 := by
  let g := fun k => mix (x k) (y k)
  have hnorm : avg w (fun k => Complex.normSq (g k)) = 1 := by
    calc
      _ = avg w (fun k => 1 + (24/25) * (star (x k) * y k).re) := by
        apply avg_congr _ hw
        intro k hk
        simp only [g, mix_norm, hx k hk, hy k hk]
        ring
      _ = 1 := by rw [avg_add, avg_const _ hw₁, avg_smul, hcross, mul_zero, add_zero]
  have he := eq_of_avg_saturated hw (avg_norm_le_one hw hw₁ hf) hnorm.le hpair
  intro k hk
  have hfn : Complex.normSq (f k) = 1 := by
    apply full_norm_on_support hw hw₁ hf _ k hk
    calc
      _ = avg w (fun k => Complex.normSq (g k)) :=
        avg_congr (fun k hk => congrArg Complex.normSq (he k hk)) hw
      _ = 1 := hnorm
  have hn : Complex.normSq (mix (x k) (y k)) = 1 := hfn ▸ congrArg Complex.normSq (he k hk).symm
  rw [mix_norm, hx k hk, hy k hk] at hn
  linarith

private theorem mix_pair_re (f x y : ℂ) :
    (star f * mix x y).re = (3/5) * (star f * x).re + (4/5) * (star f * y).re := by
  simp [mix, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

private theorem re_pair_swap (f x : ℂ) : (star f * x).re = (star x * f).re := by
  simp [Complex.mul_re]
  ring

private theorem re_pair_swap_I (f x : ℂ) : (star f * (I * x)).re = (star x * f).im := by
  simp [Complex.mul_re, Complex.mul_im]
  ring

private theorem re_pair_I (f x : ℂ) : (star f * (I * x)).re = -(star f * x).im := by
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem strictMatrix_not_hull : ¬ RankOneHull 3 strictMatrix := by
  rintro ⟨m,w,a,b,hw,hw₁,ha,hb,he⟩
  obtain ⟨h00,h11,h01,h20,h21,h02,h12⟩ := strictMatrix_entries
  have hre i j : avg w (fun k => (star (a k i) * b k j).re) = (strictMatrix i j).re := by
    rw [← avg_star_prod_re, ← he]
  have him i j : avg w (fun k => (star (a k i) * b k j).im) = (strictMatrix i j).im := by
    rw [← avg_star_prod_im, ← he]
  have diag0 := normalized_pair hw hw₁ (fun k => ha k 0) (fun k => hb k 0)
    (by simpa [h00] using hre 0 0)
  have diag1 := normalized_pair hw hw₁ (fun k => ha k 1) (fun k => hb k 1)
    (by simpa [h11] using hre 1 1)
  let x := fun k => a k 0
  let y := fun k => a k 1
  have hx k hk : Complex.normSq (x k) = 1 := (diag0 k hk).2
  have hy k hk : Complex.normSq (y k) = 1 := (diag1 k hk).2
  have hyI (k : Fin m) (hk : 0 < w k) : Complex.normSq (I * y k) = 1 := by simp [Complex.normSq_mul, hy k hk]
  have hRe : avg w (fun k => (star (x k) * y k).re) = 0 := by
    rw [← Complex.zero_re, ← h01, ← hre]
    exact avg_congr (fun k hk => by simp only [x, y, (diag1 k hk).1]) hw
  have hI : avg w (fun k => (star (x k) * (I * y k)).re) = 0 := by
    simp_rw [re_pair_I]
    have hn (r : ℝ) : -r = (-1) * r := by ring
    change avg w (fun k => -(star (x k) * y k).im) = 0
    have heq : (fun k : Fin m => -(star (x k) * y k).im) =
        (fun k : Fin m => (-1 : ℝ) * (star (x k) * y k).im) := funext fun k => hn _
    rw [heq, avg_smul]
    have H : avg w (fun k => (star (x k) * y k).im) = 0 := by
      rw [← Complex.zero_im, ← h01, ← him]
      exact avg_congr (fun k hk => by simp only [x, y, (diag1 k hk).1]) hw
    rw [H, mul_zero]
  have hL : avg w (fun k => (star (a k 2) * mix (x k) (y k)).re) = 1 := by
    simp_rw [mix_pair_re, avg_add, avg_smul]
    have e₀ : avg w (fun k => (star (a k 2) * x k).re) = (3/5 : ℝ) := by
      calc
        _ = avg w (fun k => (star (a k 2) * b k 0).re) :=
          avg_congr (fun k hk => by simp only [x, (diag0 k hk).1]) hw
        _ = _ := by rw [hre, h20]; norm_num [Complex.div_re, Complex.normSq_apply]
    have e₁ : avg w (fun k => (star (a k 2) * y k).re) = (4/5 : ℝ) := by
      calc
        _ = avg w (fun k => (star (a k 2) * b k 1).re) :=
          avg_congr (fun k hk => by simp only [y, (diag1 k hk).1]) hw
        _ = _ := by rw [hre, h21]; norm_num [Complex.div_re, Complex.normSq_apply]
    rw [e₀,e₁]
    norm_num
  have hR : avg w (fun k => (star (b k 2) * mix (x k) (I * y k)).re) = 1 := by
    simp_rw [mix_pair_re, avg_add, avg_smul, re_pair_swap_I]
    have e₀ : avg w (fun k => (star (b k 2) * x k).re) = (3/5 : ℝ) := by
      simp_rw [re_pair_swap, x, hre, h02]
      norm_num [Complex.div_re, Complex.normSq_apply]
    have e₁ : avg w (fun k => (star (y k) * b k 2).im) = (4/5 : ℝ) := by
      simp only [y]
      rw [him, h12]
      norm_num [Complex.div_re, Complex.mul_im, Complex.normSq_apply]
    rw [e₀,e₁]
    norm_num
  have hpos : ∃ k, 0 < w k := by
    by_contra hno
    push Not at hno
    have hsum : (∑ k, w k) ≤ 0 := Finset.sum_nonpos (fun k _ => hno k)
    linarith
  obtain ⟨k,hk⟩ := hpos
  have hr := cross_zero_from_mixing hw hw₁ hx hy hRe (fun k => ha k 2) hL k hk
  have hi := cross_zero_from_mixing hw hw₁ hx hyI hI (fun k => hb k 2) hR k hk
  rw [re_pair_I, neg_eq_zero] at hi
  have hz : star (x k) * y k = 0 := Complex.ext hr hi
  have hs : Complex.normSq (star (x k) * y k) = 1 := by
    simp [Complex.normSq_mul, hx k hk, hy k hk]
  rw [hz] at hs
  norm_num at hs

end GrothendieckDimension
