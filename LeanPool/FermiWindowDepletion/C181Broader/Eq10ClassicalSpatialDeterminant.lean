/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.Fredholm.BlockConjugation
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10SpatialAction
import LeanPool.FermiWindowDepletion.C181Broader.Eq10ApertureHilbertBasis
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Eq10 Classical Spatial Determinant -/

@[expose] public section
noncomputable section

open Set Filter Function ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace Topology

namespace C181Broader.PhysicalKernelDeterminant

variable {H Y I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- For one actual aperture map, the band-side action is the real logarithm
of the spatial determinant, including z=0. The same nonzero modes are used
on both sides, so eigenvalue ties retain their full multiplicity. -/
theorem eq10_spatial_determinant_action (G : H →L[ℂ] Y)
    (b : HilbertBasis I ℂ H) (ls : I → ℝ)
    (eig : ∀ i, (G.adjoint ∘L G) (b i) = (ls i : ℂ) • b i)
    {δ z : ℝ} (hδ : 0 < δ) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hn : ∀ i, 0 ≤ ls i) (hfloor : ∀ i, δ ≤ 1 - ls i) (ht : Summable ls)
    [DecidableEq J] (u : HilbertBasis J ℂ Y) :
    Tendsto (fun s : Finset J =>
      -Real.log ((C182Fredholm.compression (eq10SpatialDiscount G z) u s).det.re))
      atTop (𝓝 (∑' i, eq10ModeAction z (ls i))) := by
  classical
  let S : Set I := {i | ls i ≠ 0}
  obtain ⟨B, c, e, _, eigen⟩ := eq10_spatial_hilbertBasis_of_band G b ls eig hn
  have he : Injective e := e.injective
  let ms : B → ℝ := Function.extend e (fun i => ls i.val) 0
  have leftEig (j : B) : (G ∘L G.adjoint) (c j) = (ms j : ℂ) • c j := eigen j
  have msm (i : S) : ms (e i) = ls i.val := he.extend_apply _ _ i
  have msz (j : B) (hj : ¬ ∃ i, e i = j) : ms j = 0 := Function.extend_apply' _ _ _ hj
  have hms0 (j : B) : 0 ≤ ms j := by
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [msm]; exact hn i.val
    · rw [msz j hj]
  have hsup : support ls ⊆ S := fun _ h => h
  have htB : Summable ms :=
    ((hasSum_extend_zero he).2 ((hasSum_subtype_iff_of_support_subset hsup).2 ht.hasSum)).summable
  let f (i : I) := (1-z) * ls i
  let w (j : B) := (1-z) * ms j
  have hnZ : 0 ≤ 1-z := sub_nonneg.mpr hz'
  have hf0 (i : I) : 0 ≤ f i := mul_nonneg hnZ (hn i)
  have hfFloor (i : I) : δ ≤ 1-f i := by
    dsimp only [f]
    linarith only [hfloor i, mul_nonneg hz (hn i)]
  have hw0 (j : B) : 0 ≤ w j := mul_nonneg hnZ (hms0 j)
  let ε := min δ 1
  have hε : 0 < ε := lt_min hδ zero_lt_one
  have hwFloor (j : B) : ε ≤ 1-w j := by
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      dsimp only [w]
      rw [msm]
      exact (min_le_left _ _).trans (hfFloor i.val)
    · dsimp only [w]
      rw [msz j hj, mul_zero, sub_zero]
      exact min_le_right _ _
  have hSourceLog : Summable (fun i => Real.log (1-f i)) :=
    ((ht.mul_left (1-z)).div_const δ).of_norm_bounded
      (fun i => C182Fredholm.singleton_log_bound hδ (hf0 i) (hfFloor i))
  have ha : HasSum (fun i => eq10ModeAction z (ls i)) (∑' i, eq10ModeAction z (ls i)) := by
    have hsame (i : I) : -Real.log (1-f i) = eq10ModeAction z (ls i) := by
      unfold eq10ModeAction
      rw [show 1-f i = z + (1-z) * (1-ls i) by dsimp only [f]; ring]
    exact (hSourceLog.neg.congr hsame).hasSum
  have hzero : eq10ModeAction z 0 = 0 := by
    unfold eq10ModeAction
    rw [show z + (1-z) * (1-0) = 1 by ring, Real.log_one, neg_zero]
  have thatSup : support (fun i => eq10ModeAction z (ls i)) ⊆ S := by
    intro i hi
    by_contra h
    have hn : ls i = 0 := not_ne_iff.mp h
    exact hi (by change eq10ModeAction z (ls i) = 0; rw [hn, hzero])
  have haSub := (hasSum_subtype_iff_of_support_subset thatSup).2 ha
  have haBand := (hasSum_extend_zero he).2 haSub
  have hsum : HasSum (fun j : B => -Real.log (1-w j)) (∑' i, eq10ModeAction z (ls i)) := by
    refine haBand.congr_fun (fun j => ?_)
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [he.extend_apply]
      change -Real.log (1 - (1-z) * ms (e i)) = eq10ModeAction z (ls i.val)
      rw [msm]
      unfold eq10ModeAction
      rw [show 1-(1-z) * ls i.val = z + (1-z) * (1-ls i.val) by ring]
    · rw [Function.extend_apply' _ _ _ hj]
      change -Real.log (1 - (1-z) * ms j) = 0
      rw [msz j hj, mul_zero, sub_zero, Real.log_one, neg_zero]
  have Zsymm : (G ∘L G.adjoint).IsSymmetric := by
    intro v y
    change inner ℂ (G (G.adjoint v)) y = inner ℂ v (G (G.adjoint y))
    rw [← adjoint_inner_right G (G.adjoint v) y, adjoint_inner_left G (G.adjoint y) v]
  have symm : (eq10SpatialDiscount G z).IsSymmetric := by
    apply LinearMap.IsSymmetric.id.sub
    exact Zsymm.smul (Complex.conj_ofReal _)
  have wEig (j : B) :
      (eq10SpatialDiscount G z) (c j) = ((1 - w j : ℝ) : ℂ) • c j := by
    change c j - ((1-z : ℝ) : ℂ) • (G ∘L G.adjoint) (c j) = _
    rw [leftEig, smul_smul]
    dsimp only [w]
    push_cast
    rw [sub_smul, one_smul]
  have htw : Summable w := htB.mul_left (1-z)
  have hdev : Summable (fun j => (1 - w j)-1) := by simpa only [sub_sub_cancel_left] using htw.neg
  have hd := C182Fredholm.hilbert_basis_compression_det (eq10SpatialDiscount G z) symm c _ wEig
    hdev u
  obtain ⟨hprod, hpos⟩ := C182Fredholm.singleton_product_positive w hε hw0 hwFloor htw
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hd
  have hres := ((Real.continuousAt_log hpos.ne').tendsto.comp hre).neg
  rw [hprod.tprod_eq, Real.log_exp, ← tsum_neg, hsum.tsum_eq] at hres
  simpa only [Function.comp_apply] using hres

end C181Broader.PhysicalKernelDeterminant
