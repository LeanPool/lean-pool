/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10FixedBody
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentGram
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10BandMaps
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10SpatialDeterminant
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith

/-! # Eq10 Finite Action Product -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace C181Broader

/-- Normalized Haar measure on the unit circle for the finite action product. -/
local instance eq10FiniteActionHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private theorem laurentMode_spanning {d : ℕ} (K : Finset (Fin d → ℤ)) :
    ⊤ ≤ Submodule.span ℂ (range (eq10TorusLaurentMode K)) := by
  classical
  intro g _
  let b := UnitAddTorus.mFourierCoeff (g : UnitCellL2 d)
  have rep : (∑ k : K, b k.val • eq10TorusLaurentMode K k) = g := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    change (∑ k : K, b k.val • UnitAddTorus.mFourierBasis k.val) = (g : UnitCellL2 d)
    exact (Finset.sum_coe_sort K (fun k => b k • UnitAddTorus.mFourierBasis k)).trans
      (eq10TorusBand_source g)
  rw [← rep]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self k))

private theorem laurentMode_orthonormal {d : ℕ} (K : Finset (Fin d → ℤ)) :
    Orthonormal ℂ (eq10TorusLaurentMode K) := by
  classical
  refine orthonormal_iff_ite.mpr ?_
  intro i j
  change inner ℂ (UnitAddTorus.mFourierBasis i.val) (UnitAddTorus.mFourierBasis j.val) = _
  simpa only [Subtype.ext_iff] using
    (orthonormal_iff_ite.mp UnitAddTorus.mFourierBasis.orthonormal) i.val j.val

/-- The logarithmic determinant of the positive finite-dimensional hard defect
reads identically on every spatial aperture basis. No Fourier coordinates or
monic choices participate in this finite Hilbert-space calculation. -/
private theorem finiteHardGram {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] [FiniteDimensional ℂ X] [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (G : X →L[ℂ] Y) (normGap : ‖G‖ < 1) :
    let T : X →ₗ[ℂ] X := LinearMap.id - (G.adjoint ∘L G).toLinearMap
    0 < T.det.re ∧ IsEq10SpatialAction G 0 (-Real.log T.det.re) := by
  classical
  let T : X →ₗ[ℂ] X := LinearMap.id - (G.adjoint ∘L G).toLinearMap
  have symmT : T.IsSymmetric := by
    intro x y
    change inner ℂ (x - G.adjoint (G x)) y = inner ℂ x (y - G.adjoint (G y))
    rw [inner_sub_left, inner_sub_right, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right]
  let r := Module.finrank ℂ X
  let t : Fin r → ℝ := symmT.eigenvalues rfl
  let O : OrthonormalBasis (Fin r) ℂ X := symmT.eigenvectorBasis rfl
  let B : HilbertBasis (Fin r) ℂ X := O.toHilbertBasis
  let l : Fin r → ℝ := fun i => 1 - t i
  have eig (i : Fin r) : (G.adjoint ∘L G) (B i) = (l i : ℂ) • B i := by
    have coeB : B i = O i := congrFun (OrthonormalBasis.coe_toHilbertBasis O) i
    have hO : T (O i) = (RCLike.ofReal (K := ℂ) (t i)) • O i :=
      symmT.apply_eigenvectorBasis rfl i
    rw [← coeB] at hO
    change B i - G.adjoint (G (B i)) = ((t i : ℝ) : ℂ) • B i at hO
    change G.adjoint (G (B i)) = ((1 - t i : ℝ) : ℂ) • B i
    calc
      _ = B i - (t i : ℂ) • B i := by rw [← hO, sub_sub_cancel]
      _ = _ := by
        rw [Complex.ofReal_sub, Complex.ofReal_one]
        simpa only [one_smul] using (sub_smul (1 : ℂ) (t i : ℂ) (B i)).symm
  have leq (i : Fin r) : l i = ‖G (B i)‖ ^ 2 :=
    (eq10_aperture_energy G B l eig i).symm
  let δ : ℝ := 1 - ‖G‖ ^ 2
  have hδ : 0 < δ := by
    apply sub_pos.mpr
    simpa only [one_pow] using
      (sq_lt_sq₀ (norm_nonneg G) (zero_le_one : 0 ≤ (1 : ℝ))).mpr normGap
  have hn (i : Fin r) : 0 ≤ l i := by rw [leq]; exact sq_nonneg _
  have hfloor (i : Fin r) : δ ≤ 1 - l i := by
    have hG := G.le_opNorm (B i)
    rw [B.orthonormal.norm_eq_one, mul_one] at hG
    have hb := pow_le_pow_left₀ (norm_nonneg _) hG 2
    rw [← leq i] at hb
    exact sub_le_sub_left hb 1
  have tp (i : Fin r) : 0 < t i := by
    have h := hfloor i
    change δ ≤ 1 - (1 - t i) at h
    linarith only [hδ, h]
  have dett : T.det.re = ∏ i, t i := by
    have h : T.det = ∏ i : Fin r, (t i : ℂ) := symmT.det_eq_prod_eigenvalues rfl
    rw [h, ← Complex.ofReal_prod Finset.univ t, Complex.ofReal_re]
  have dpos : 0 < T.det.re := by
    rw [dett]
    exact Finset.prod_pos fun i _ => tp i
  have action : (∑' i, eq10ModeAction 0 (l i)) = -Real.log T.det.re := by
    rw [tsum_fintype, dett, Real.log_prod (fun i _ => (tp i).ne'), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have wt : 1 - l i = t i := by simp [l]
    simp [eq10ModeAction, wt]
  refine ⟨dpos, ?_⟩
  intro J _ u
  rw [← action]
  exact eq10_spatial_determinant_action G B l eig hδ (le_refl 0) zero_le_one
    hn hfloor (hasSum_fintype l).summable u

-- Use the ordinary default heartbeat budget.
/-- The common physical aperture compression action at z=0 on the native finite
Eq. (10) torus band equals the log of the actual Appendix A.1 monic product.
Each residual is a nonzero attained minimum for its leading Laurent character,
with the permitted lower modes chosen in the supplied grade enumeration e. -/
theorem eq10_fixed_cell_hard_action_monic_product {d : ℕ} (hd : 0 < d)
    {L : ℝ} (hL : 0 < L) (K : Finset (Fin d → ℤ)) (e : Fin K.card ≃ K)
    (H : Set (PhysicalSpace d)) (hH : MeasurableSet H)
    (hSmall : ∀ x ∈ H, ∀ i, |x.ofLp i| ≤ L / 8)
    (inside : H ⊆ centralSpatialCell (inv_pos.mpr hL)) :
    let hh : 0 < L⁻¹ := inv_pos.mpr hL
    let U := fixedCellAngularWindow hh H
    let G := eq10TorusInside hh K H inside
    ∃ q : Fin K.card →
        Lp ℂ 2 ((volume : Measure (UnitAddTorus (Fin d))).restrict Uᶜ),
      (∀ j, ∃ w ∈ Submodule.span ℂ ((fun i => fixedCellExteriorMode U (e i).val) '' Set.Iio j),
        q j = fixedCellExteriorMode U (e j).val + w) ∧
      (∀ j w, w ∈ Submodule.span ℂ ((fun i => fixedCellExteriorMode U (e i).val) '' Set.Iio j) →
        ‖q j‖ ^ 2 ≤ ‖fixedCellExteriorMode U (e j).val + w‖ ^ 2) ∧
      (∀ j, 0 < ‖q j‖) ∧
      IsEq10SpatialAction G 0 (-∑ j, Real.log (‖q j‖ ^ 2)) ∧
      (∀ a, IsEq10SpatialAction G 0 a → a = -∑ j, Real.log (‖q j‖ ^ 2)) := by
  classical
  let hh : 0 < L⁻¹ := inv_pos.mpr hL
  let U := fixedCellAngularWindow hh H
  let X := eq10TorusBand K
  let G := eq10TorusInside hh K H inside
  let P : X →ₗ[ℂ] X := (G.adjoint ∘L G).toLinearMap
  let T : X →ₗ[ℂ] X := LinearMap.id - P
  let lb : OrthonormalBasis K ℂ X :=
    OrthonormalBasis.mk (laurentMode_orthonormal K) (laurentMode_spanning K)
  let b := lb.reindex e.symm
  have bval (j : Fin K.card) : b j = eq10TorusLaurentMode K (e j) := by
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    exact congrFun (OrthonormalBasis.coe_mk _ _) _
  let : Module.Finite ℂ X := Module.Finite.of_basis lb.toBasis
  have Pmatrix :
      LinearMap.toMatrix b.toBasis b.toBasis P =
      Matrix.of (fun i j : Fin K.card => ∫ t in U,
        conj (UnitAddTorus.mFourier (e i).val t) * UnitAddTorus.mFourier (e j).val t) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, Matrix.of_apply]
    rw [show b.toBasis j = b j from rfl, bval, bval]
    exact eq10TorusInside_laurent_gram_entry hh H hH inside K (e i) (e j)
  obtain ⟨q, hq, hmin, hprod⟩ := fixedCell_laurent_gram_monic_product U K e
  have detProd : T.det = ∏ i, ((‖q i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← LinearMap.det_toMatrix b.toBasis T]
    change (LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.id - P)).det = _
    rw [map_sub, LinearMap.toMatrix_id, Pmatrix,
      fixedCell_hard_gram_eq_complement U (fixedCellAngularWindow_measurable hh hH) K e]
    exact hprod
  have normGap : ‖G‖ < 1 := eq10TorusInside_norm_lt_one hd hL K H hH hSmall inside
  obtain ⟨dpos, action⟩ := finiteHardGram G normGap
  change 0 < T.det.re at dpos
  change IsEq10SpatialAction G 0 (-Real.log T.det.re) at action
  have detq : T.det.re = ∏ j, ‖q j‖ ^ 2 := by
    rw [detProd, ← Complex.ofReal_prod Finset.univ (fun j => ‖q j‖ ^ 2),
      Complex.ofReal_re]
  have qp (j : Fin K.card) : 0 < ‖q j‖ := by
    by_contra! h
    have hzero := le_antisymm h (norm_nonneg _)
    exact dpos.ne' (detq.trans (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hzero])))
  have checked : IsEq10SpatialAction G 0 (-∑ j, Real.log (‖q j‖ ^ 2)) := by
    rw [← Real.log_prod (fun j _ => pow_ne_zero 2 (qp j).ne'), ← detq]
    exact action
  refine ⟨q, hq, hmin, qp, checked, ?_⟩
  intro a ha
  obtain ⟨J, u, _⟩ := exists_hilbertBasis
    (𝕜 := ℂ) (E := Lp ℂ 2 ((volume : Measure (PhysicalSpace d)).restrict H))
  exact tendsto_nhds_unique (ha u) (checked u)

end C181Broader
