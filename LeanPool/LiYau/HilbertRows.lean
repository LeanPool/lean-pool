/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Topology.Separation.CompletelyRegular

/-! # Weak measurability and evaluation on a separable real Hilbert space -/

@[expose] public section

open Set Filter Topology MeasureTheory TopologicalSpace
namespace LiYau
noncomputable section
variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]

omit [CompleteSpace E] in
theorem countable_orthonormal {ι : Type*} {b : ι → E} (a : Orthonormal ℝ b) : Countable ι := by
  have e (i : ι) : ∃ n, dist (b i) (denseSeq E n) < 1/4 :=
    (denseRange_denseSeq E).exists_dist_lt _ (by norm_num)
  choose k h using e
  apply Function.Injective.countable (f := k)
  intro i j hij
  by_contra p
  have q : dist (b i) (b j) ^ 2 = 2 := by
    rw [dist_eq_norm,norm_sub_sq_real,a.1 i,a.1 j,a.2 p]
    norm_num
  have l := dist_triangle (b i) (denseSeq E (k i)) (b j)
  rw [hij,dist_comm (denseSeq E (k j)) (b j)] at l
  have r := h i
  rw [hij] at r
  nlinarith [h j,dist_nonneg (x := b i) (y := b j)]

theorem hilbert_aeStronglyMeasurable {v : X → E}
    (a : ∀ u : E, AEStronglyMeasurable (fun x => inner ℝ u (v x)) μ) :
    AEStronglyMeasurable v μ := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℝ E
  let : Countable ι := countable_orthonormal b.orthonormal
  have j := AEStronglyMeasurable.tsum (L := SummationFilter.unconditional ι)
    (fun i => (a (b i)).smul (aestronglyMeasurable_const (b := b i)))
  apply j.congr
  filter_upwards with x
  simpa only [HilbertBasis.repr_apply_apply] using! (b.hasSum_repr (v x)).tsum_eq

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem dense_seq_limit (v : E) : ∃ k : ℕ → ℕ, Tendsto (fun n => denseSeq E (k n)) atTop (𝓝 v) := by
  obtain ⟨w,i,j⟩ := mem_closure_iff_seq_limit.mp (denseRange_denseSeq E v)
  choose k hk using i
  exact ⟨k,by simpa only [hk] using j⟩

end
end LiYau
