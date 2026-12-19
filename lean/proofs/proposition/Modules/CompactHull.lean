import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

open Set

namespace GrothendieckDimension

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] [Module.Finite ℝ E]

private def weights (n : ℕ) : Set (Fin n → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

private theorem weights_compact (n : ℕ) : IsCompact (weights n) := by
  apply IsCompact.of_isClosed_subset (s := Icc (0 : Fin n → ℝ) 1) isCompact_Icc
  · have he : weights n = (⋂ i : Fin n, {w | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
      ext w
      simp [weights]
    rw [he]
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (by fun_prop) continuous_const
  · intro w hw
    refine ⟨hw.1, ?_⟩
    intro i
    change w i ≤ 1
    rw [← hw.2]
    exact Finset.single_le_sum (f := w) (fun j _ => hw.1 j) (Finset.mem_univ i)

private def combinations (s : Set E) (n : ℕ) : Set E :=
  (fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i) ''
    (weights n ×ˢ (Set.univ.pi fun _ => s))

omit [Module.Finite ℝ E] in
private theorem combinations_compact {s : Set E} (hs : IsCompact s) (n : ℕ) :
    IsCompact (combinations s n) := by
  apply ((weights_compact n).prod (isCompact_univ_pi fun _ => hs)).image
  fun_prop

omit [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] [Module.Finite ℝ E] in
private theorem combinations_subset (s : Set E) (n : ℕ) :
    combinations s n ⊆ convexHull ℝ s := by
  rintro x ⟨⟨w,z⟩, ⟨⟨hw, hsum⟩, hz⟩, rfl⟩
  have h₀ (i : Fin n) (_ : i ∈ Finset.univ) : 0 ≤ w i := hw i
  have h₁ (i : Fin n) (_ : i ∈ Finset.univ) : z i ∈ s := hz i (Set.mem_univ _)
  simpa only [Finset.centerMass_eq_of_sum_1 _ _ hsum] using
    Finset.univ.centerMass_mem_convexHull h₀ (hsum.symm ▸ zero_lt_one) h₁

omit [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] in
private theorem convexHull_eq_bounded_union (s : Set E) :
    convexHull ℝ s = ⋃ n ∈ Iic (Module.finrank ℝ E + 1), combinations s n := by
  classical
  apply le_antisymm
  · intro x hx
    obtain ⟨ι, fintype, z, w, hzs, ha, hw, hsum, hxsum⟩ :=
      eq_pos_convex_span_of_mem_convexHull hx
    let n := Fintype.card ι
    let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
    have hn : n ≤ Module.finrank ℝ E + 1 :=
      ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    apply Set.mem_iUnion₂.mpr
    refine ⟨n, hn, ⟨⟨w ∘ e, z ∘ e⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · exact fun i => (hw (e i)).le
    · exact (e.sum_comp w).trans hsum
    · exact fun i _ => hzs ⟨e i, rfl⟩
    · exact (e.sum_comp (fun i => w i • z i)).trans hxsum
  · exact Set.iUnion₂_subset fun n _ => combinations_subset s n

theorem compact_convex_hull {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  rw [convexHull_eq_bounded_union]
  exact (Set.finite_Iic (Module.finrank ℝ E + 1)).isCompact_biUnion
    (fun n _ => combinations_compact hs n)

end GrothendieckDimension
