import Mathlib

def wishpool_target_prop : Prop :=
  let schurBall : (d : ℕ) → Matrix (Fin d) (Fin d) ℂ → Prop :=
    fun d A =>
      ∃ (r : ℕ) (x y : Fin d → Fin r → ℂ),
        (∀ i, Finset.sum Finset.univ (fun t => Complex.normSq (x i t)) ≤ 1) ∧
        (∀ j, Finset.sum Finset.univ (fun t => Complex.normSq (y j t)) ≤ 1) ∧
        ∀ i j, A i j = Finset.sum Finset.univ (fun t => star (x i t) * y j t)
  let rankOneHull : (d : ℕ) → Matrix (Fin d) (Fin d) ℂ → Prop :=
    fun d A =>
      ∃ (m : ℕ) (weights : Fin m → ℝ) (a b : Fin m → Fin d → ℂ),
        (∀ k, 0 ≤ weights k) ∧
        (Finset.sum Finset.univ weights = 1) ∧
        (∀ k i, Complex.normSq (a k i) ≤ 1) ∧
        (∀ k j, Complex.normSq (b k j) ≤ 1) ∧
        ∀ i j, A i j = Finset.sum Finset.univ
          (fun k => (weights k : ℂ) * (star (a k i) * b k j))
  let strictDimensions : Set ℕ :=
    {d | 1 ≤ d ∧ ∃ A, schurBall d A ∧ ¬ rankOneHull d A}
  IsLeast strictDimensions 3
