import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Caratheodory

open scoped InnerProductSpace

namespace GrothendieckDimension

abbrev CMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def SchurBall (d : ℕ) (A : CMatrix d) : Prop :=
  ∃ (r : ℕ) (x y : Fin d → Fin r → ℂ),
    (∀ i, ∑ t, Complex.normSq (x i t) ≤ 1) ∧
    (∀ j, ∑ t, Complex.normSq (y j t) ≤ 1) ∧
    ∀ i j, A i j = ∑ t, star (x i t) * y j t

def RankOneHull (d : ℕ) (A : CMatrix d) : Prop :=
  ∃ (m : ℕ) (weights : Fin m → ℝ) (a b : Fin m → Fin d → ℂ),
    (∀ k, 0 ≤ weights k) ∧ (∑ k, weights k) = 1 ∧
    (∀ k i, Complex.normSq (a k i) ≤ 1) ∧ (∀ k j, Complex.normSq (b k j) ≤ 1) ∧
    ∀ i j, A i j = ∑ k, (weights k : ℂ) * (star (a k i) * b k j)

def rankOne {d : ℕ} (a b : Fin d → ℂ) : CMatrix d :=
  fun i j => star (a i) * b j

def RankOneSet (d : ℕ) : Set (CMatrix d) :=
  {A | ∃ a b : Fin d → ℂ, (∀ i, ‖a i‖ ≤ 1) ∧ (∀ j, ‖b j‖ ≤ 1) ∧ A = rankOne a b}

theorem normSq_le_one_iff (z : ℂ) : Complex.normSq z ≤ 1 ↔ ‖z‖ ≤ 1 := by
  rw [Complex.normSq_eq_norm_sq]
  simpa only [one_pow] using sq_le_sq₀ (norm_nonneg z) (zero_le_one : (0 : ℝ) ≤ 1)

theorem euclidean_witness {d : ℕ} {A : CMatrix d} (h : SchurBall d A) :
    ∃ (r : ℕ) (x y : Fin d → EuclideanSpace ℂ (Fin r)),
      (∀ i, ‖x i‖ ≤ 1) ∧ (∀ j, ‖y j‖ ≤ 1) ∧ ∀ i j, A i j = ⟪x i, y j⟫_ℂ := by
  obtain ⟨r,x,y,hx,hy,hA⟩ := h
  have hn (f : Fin r → ℂ) (hf : ∑ t, Complex.normSq (f t) ≤ 1) :
      ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (Fin r))‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)).mp
    simpa only [EuclideanSpace.norm_sq_eq, Complex.normSq_eq_norm_sq, one_pow] using hf
  refine ⟨r, fun i => WithLp.toLp 2 (x i), fun j => WithLp.toLp 2 (y j),
    fun i => hn _ (hx i), fun j => hn _ (hy j), fun i j => ?_⟩
  rw [hA, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro t _
  change star (x i t) * y j t = y j t * star (x i t)
  exact mul_comm _ _

theorem rankOneSet_compact (d : ℕ) : IsCompact (RankOneSet d) := by
  let S : Set (Fin d → ℂ) := Set.univ.pi fun _ => Metric.closedBall 0 1
  have hS : IsCompact S := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  have he : RankOneSet d = (fun p : (Fin d → ℂ) × (Fin d → ℂ) => rankOne p.1 p.2) '' (S ×ˢ S) := by
    ext A
    constructor
    · rintro ⟨a,b,ha,hb,rfl⟩
      exact ⟨(a,b), ⟨fun i _ => by simpa using ha i, fun j _ => by simpa using hb j⟩, rfl⟩
    · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
      exact ⟨a,b,fun i => by simpa using ha i (Set.mem_univ i),
        fun j => by simpa using hb j (Set.mem_univ j), rfl⟩
  rw [he]
  apply (hS.prod hS).image
  unfold rankOne
  fun_prop

theorem rankOneHull_of_mem_convexHull {d : ℕ} {A : CMatrix d}
    (h : A ∈ convexHull ℝ (RankOneSet d)) : RankOneHull d A := by
  classical
  obtain ⟨ι, fintype, z, w, hmem, _, hpos, hsum, hxsum⟩ :=
    eq_pos_convex_span_of_mem_convexHull h
  let n := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  have hs (k : Fin n) : z (e k) ∈ RankOneSet d := hmem ⟨e k, rfl⟩
  choose a b ha hb hz using hs
  refine ⟨n, fun k => w (e k), a, b,
    fun k => (hpos (e k)).le, ?_,
    fun k i => (normSq_le_one_iff _).2 (ha k i),
    fun k j => (normSq_le_one_iff _).2 (hb k j), ?_⟩
  · exact (e.sum_comp w).trans hsum
  · intro i j
    rw [← hxsum, Matrix.sum_apply]
    simp only [Matrix.smul_apply, Complex.real_smul]
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    rw [hz k]
    rfl

end GrothendieckDimension
