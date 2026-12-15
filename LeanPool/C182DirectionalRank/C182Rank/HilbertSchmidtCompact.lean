/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.NormNum

/-! Square-summability on any complete Hilbert basis implies compactness.
The finite-rank truncations converge in operator norm by a quantitative tail
bound, not merely pointwise convergence on the basis. -/

@[expose] public section
noncomputable section
namespace C182Rank
open Filter ContinuousLinearMap InnerProductSpace
open scoped Topology ComplexInnerProductSpace
variable {ι E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The finite sum of the rank-one contributions of `T` from basis indices in `s`. -/
def hsTruncation (T : E →L[ℂ] F) (b : HilbertBasis ι ℂ E) (s : Finset ι) : E →L[ℂ] F :=
  ∑ i ∈ s, rankOne ℂ (T (b i)) (b i)

omit [CompleteSpace F] in
theorem hs_truncation_isCompact (T : E →L[ℂ] F) (b : HilbertBasis ι ℂ E) (s : Finset ι) :
    IsCompactOperator (hsTruncation T b s) := by
  apply (compactOperator (RingHom.id ℂ) E F).sum_mem
  intro i _
  change IsCompactOperator (rankOne ℂ (T (b i)) (b i))
  rw [rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_rng (ContinuousLinearMap.toSpanSingleton ℂ (T (b
      i)))).comp_clm
    (innerSL ℂ (b i))

omit [CompleteSpace F] in
theorem hs_truncation_apply_tendsto (T : E →L[ℂ] F) (b : HilbertBasis ι ℂ E) (x : E) :
    Tendsto (fun s : Finset ι => hsTruncation T b s x) atTop (𝓝 (T x)) := by
  have h := (b.hasSum_repr x).mapL T
  simpa only [HasSum,SummationFilter.unconditional_filter,hsTruncation,sum_apply,rankOne_apply,
      ← b.repr_apply_apply,map_smul] using h

omit [CompleteSpace F] in
private theorem hs_finite_tail_le (T : E →L[ℂ] F) (b : HilbertBasis ι ℂ E) (t : Finset ι) (x : E) :
    ‖hsTruncation T b t x‖ ≤ Real.sqrt (∑ i ∈ t, ‖T (b i)‖^2) * ‖x‖ := by
  have hb : (∑ i ∈ t, ‖b.repr x i‖^2) ≤ ‖x‖^2 := by
    have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (b.repr x) t
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,b.repr.norm_map] using h
  rw [hsTruncation,sum_apply]
  calc
    ‖∑ i ∈ t, rankOne ℂ (T (b i)) (b i) x‖ ≤
        ∑ i ∈ t, ‖T (b i)‖ * ‖b.repr x i‖ := by
      simpa only [rankOne_apply, norm_smul, b.repr_apply_apply, mul_comm] using
        norm_sum_le t (fun i => rankOne ℂ (T (b i)) (b i) x)
    _ ≤ Real.sqrt (∑ i ∈ t, ‖T (b i)‖^2) * Real.sqrt (∑ i ∈ t, ‖b.repr x i‖^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (∑ i ∈ t, ‖T (b i)‖^2) * Real.sqrt (‖x‖^2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_sq (norm_nonneg x)]

omit [CompleteSpace F] in
theorem hilbert_basis_truncation_error (T : E →L[ℂ] F) (b : HilbertBasis ι ℂ E)
    (hs : Summable (fun i => ‖T (b i)‖ ^ 2)) (s : Finset ι) :
    ‖hsTruncation T b s - T‖ ≤ Real.sqrt ((∑' i, ‖T (b i)‖^2) - ∑ i ∈ s, ‖T (b i)‖^2) := by
  classical
  let w (i : ι) := ‖T (b i)‖^2
  let D := (∑' i, w i) - ∑ i ∈ s, w i
  change ‖hsTruncation T b s - T‖ ≤ Real.sqrt D
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  change ‖hsTruncation T b s x - T x‖ ≤ Real.sqrt D * ‖x‖
  rw [norm_sub_rev]
  have ht := ((hs_truncation_apply_tendsto T b x).sub_const (hsTruncation T b s x)).norm
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop s] with t hst
  have he : hsTruncation T b t x - hsTruncation T b s x = hsTruncation T b (t \ s) x := by
    rw [hsTruncation,hsTruncation,hsTruncation,sum_apply,sum_apply,
      sum_apply,Finset.sum_sdiff_eq_sub hst]
  rw [he]
  have hts : (∑ i ∈ t \ s, w i) ≤ D := by
    rw [Finset.sum_sdiff_eq_sub hst]
    apply sub_le_sub_right
    exact Summable.sum_le_tsum t (fun i _ => sq_nonneg _) hs
  exact (hs_finite_tail_le T b (t \ s) x).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hts) (norm_nonneg x))

theorem isCompactOperator_of_hilbertBasis_sq_summable (T : E →L[ℂ] F) (b : HilbertBasis ι ℂ E)
    (hs : Summable (fun i => ‖T (b i)‖ ^ 2)) : IsCompactOperator T := by
  apply isCompactOperator_of_tendsto (l := atTop) (F := hsTruncation T b)
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun s : Finset ι => norm_nonneg _) (hilbert_basis_truncation_error T b hs)
    have hconst : Tendsto (fun _ : Finset ι => ∑' i, ‖T (b i)‖^2) atTop (𝓝 (∑' i,
        ‖T (b i)‖^2)) := tendsto_const_nhds
    have ht := (hconst.sub hs.hasSum).sqrt
    simpa only [sub_self,Real.sqrt_zero] using ht
  · exact Eventually.of_forall (hs_truncation_isCompact T b)

end C182Rank
