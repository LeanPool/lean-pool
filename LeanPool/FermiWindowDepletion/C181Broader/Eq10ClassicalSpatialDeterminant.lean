/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.Fredholm.BlockConjugation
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

/-- The original manuscript scalar occupation cost, re-expressed without a large
operator-geometry import. This is definitionally the same scalar polynomial. -/
def eq10ModeAction (z ell : ℝ) : ℝ := -Real.log (z + (1-z) * (1-ell))

variable {H Y I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- The physical aperture compression, on aperture space rather than band space. -/
def eq10SpatialDiscount (G : H →L[ℂ] Y) (z : ℝ) : Y →L[ℂ] Y :=
  ContinuousLinearMap.id ℂ Y - ((1-z : ℝ) : ℂ) • (G ∘L G.adjoint)

/-- The left Gram of the actual aperture map is the spatial restriction of the
orthogonal Fourier-band projection, with adjoint aperture extension. -/
theorem eq10SpatialDiscount_eq_compression {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (P : Submodule ℂ E) [CompleteSpace P]
    (R : E →L[ℂ] Y) (z : ℝ) :
    eq10SpatialDiscount (R ∘L P.subtypeL) z =
      ContinuousLinearMap.id ℂ Y - ((1-z : ℝ) : ℂ) • (R ∘L P.starProjection ∘L R.adjoint) := by
  simp only [eq10SpatialDiscount, adjoint_comp, Submodule.adjoint_subtypeL,
    Submodule.starProjection, ContinuousLinearMap.comp_assoc]

private theorem eq10_aperture_energy (G : H →L[ℂ] Y) (b : HilbertBasis I ℂ H) (ls : I → ℝ)
    (eig : ∀ i, (G.adjoint ∘L G) (b i) = (ls i : ℂ) • b i) (i : I) :
    ‖G (b i)‖ ^ 2 = ls i := by
  have h := G.apply_norm_sq_eq_inner_adjoint_right (b i)
  change _ = (inner ℂ (b i) ((G.adjoint ∘L G) (b i))).re at h
  rw [eig, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one] at h
  simpa using h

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
  let aa (i : S) : ℂ := ((Real.sqrt (ls i.1))⁻¹ : ℝ)
  let p (i : S) : Y := aa i • G (b i.1)
  have hp₀ (i : S) : 0 < ls i.1 := lt_of_le_of_ne (hn i.1) (Ne.symm i.2)
  have aa_ne (i : S) : aa i ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.2 (hp₀ i)).ne')
  have conj_aa (i : S) : conj (aa i) = aa i := Complex.conj_ofReal _
  have orth : Orthonormal ℂ p := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℂ (aa i • G (b i.1)) (aa j • G (b j.1)) = _
    rw [inner_smul_left, inner_smul_right, conj_aa,
      ← adjoint_inner_right G (b i.1) (G (b j.1)), show G.adjoint (G (b j.1)) = _ from eig j.1,
      inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    by_cases hij : i = j
    · subst j
      simp only [↓reduceIte, mul_one]
      have hsq := Real.sq_sqrt (hn i.1)
      have h : (Real.sqrt (ls i.1))⁻¹ * ((Real.sqrt (ls i.1))⁻¹ * ls i.1) = 1 := by
        field_simp [(Real.sqrt_pos.2 (hp₀ i)).ne']
        nlinarith only [hsq]
      dsimp only [aa]
      exact_mod_cast h
    · have hh : i.1 ≠ j.1 := fun e => hij (Subtype.ext e)
      simp [hij, hh]
  obtain ⟨B, c, hsub, hcoe⟩ := Orthonormal.exists_hilbertBasis_extension orth.toSubtypeRange
  let e (i : S) : B := ⟨p i, hsub ⟨i, rfl⟩⟩
  have he : Injective e := fun i j hij => orth.linearIndependent.injective (congrArg Subtype.val
    hij)
  have ce (i : S) : c (e i) = p i := congrFun hcoe (e i)
  let ms : B → ℝ := Function.extend e (fun i => ls i.1) 0
  have msm (i : S) : ms (e i) = ls i.1 := he.extend_apply _ _ i
  have msz (j : B) (hj : ¬ ∃ i, e i = j) : ms j = 0 := Function.extend_apply' _ _ _ hj
  have hms0 (j : B) : 0 ≤ ms j := by
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [msm]; exact hn i.1
    · rw [msz j hj]
  have zeroBasis (i : I) (hi : ls i = 0) : G (b i) = 0 := by
    have hn := eq10_aperture_energy G b ls eig i
    rw [hi] at hn
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hn)
  have leftEig (j : B) : (G ∘L G.adjoint) (c j) = (ms j : ℂ) • c j := by
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [ce, msm]
      change G (G.adjoint (aa i • G (b i.1))) = (ls i.1 : ℂ) • (aa i • G (b i.1))
      rw [map_smul, show G.adjoint (G (b i.1)) = _ from eig i.1, map_smul, map_smul,
        smul_smul, smul_smul, mul_comm (aa i)]
    · have h0 : G.adjoint (c j) = 0 := by
        apply b.repr.injective
        ext i
        simp only [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply,
          adjoint_inner_right]
        by_cases hi : ls i = 0
        · rw [zeroBasis i hi, inner_zero_left]
        · let k : S := ⟨i, hi⟩
          have hne : e k ≠ j := fun eq => hj ⟨k, eq⟩
          have hh := (orthonormal_iff_ite.mp c.orthonormal) (e k) j
          rw [ite_eq_right hne, ce] at hh
          change inner ℂ (aa k • G (b i)) (c j) = 0 at hh
          rw [inner_smul_left, conj_aa] at hh
          exact (mul_eq_zero.mp hh).resolve_left (aa_ne k)
      rw [msz j hj]
      change G (G.adjoint (c j)) = _
      rw [h0, map_zero, Complex.ofReal_zero, zero_smul]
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
      exact (min_le_left _ _).trans (hfFloor i.1)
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
      change -Real.log (1 - (1-z) * ms (e i)) = eq10ModeAction z (ls i.1)
      rw [msm]
      unfold eq10ModeAction
      rw [show 1-(1-z) * ls i.1 = z + (1-z) * (1-ls i.1) by ring]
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
