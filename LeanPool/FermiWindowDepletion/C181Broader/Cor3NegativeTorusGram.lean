/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeWeightedEnergy
import all LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeWeightedEnergy
public import LeanPool.FermiWindowDepletion.C181Broader.Eq50FixedCellWeightedGradedLog
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellGramGrade
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellGramGrade
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10FiniteActionProduct
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10BandMaps
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10SpatialDeterminant
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positive discount on the removed region in the actual torus action -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Topology
namespace C181Broader

/-- Normalized Haar measure on the unit circle for the fixed-cell torus Gram calculation. -/
local instance cor3TorusGramHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance cor3TorusGramProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem finite_negative_gram {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] [FiniteDimensional ℂ X] [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (G : X →L[ℂ] Y) (hGap : ‖G‖ < 1) {z : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1) :
    let T : X →ₗ[ℂ] X := LinearMap.id - (1-(z : ℂ)) • (G.adjoint ∘L G).toLinearMap
    0 < T.det.re ∧ IsEq10SpatialAction G z (-Real.log T.det.re) := by
  classical
  let T₀ : X →ₗ[ℂ] X := LinearMap.id - (G.adjoint ∘L G).toLinearMap
  let T : X →ₗ[ℂ] X := LinearMap.id - (1-(z : ℂ)) • (G.adjoint ∘L G).toLinearMap
  have symmT : T₀.IsSymmetric := by
    intro x y
    change inner ℂ (x - G.adjoint (G x)) y = inner ℂ x (y - G.adjoint (G y))
    rw [inner_sub_left, inner_sub_right, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right]
  let r := Module.finrank ℂ X
  let t : Fin r → ℝ := symmT.eigenvalues rfl
  let O : OrthonormalBasis (Fin r) ℂ X := symmT.eigenvectorBasis rfl
  let B : HilbertBasis (Fin r) ℂ X := O.toHilbertBasis
  let ell : Fin r → ℝ := fun i ↦ 1-t i
  let w : Fin r → ℝ := fun i ↦ z + (1-z) * (1-ell i)
  have eig (i : Fin r) : (G.adjoint ∘L G) (B i) = (ell i : ℂ) • B i := by
    have eqB : B i = O i := congrFun (OrthonormalBasis.coe_toHilbertBasis O) i
    have hO : T₀ (O i) = (RCLike.ofReal (K := ℂ) (t i)) • O i :=
      symmT.apply_eigenvectorBasis rfl i
    rw [← eqB] at hO
    change B i - G.adjoint (G (B i)) = ((t i : ℝ) : ℂ) • B i at hO
    change G.adjoint (G (B i)) = ((1-t i : ℝ) : ℂ) • B i
    calc
      _ = B i - (t i : ℂ) • B i := by rw [← hO, sub_sub_cancel]
      _ = _ := by
        rw [Complex.ofReal_sub, Complex.ofReal_one]
        simpa only [one_smul] using (sub_smul (1 : ℂ) (t i : ℂ) (B i)).symm
  have tEig (i : Fin r) : T (O i) = (w i : ℂ) • O i := by
    have eqB : B i = O i := congrFun (OrthonormalBasis.coe_toHilbertBasis O) i
    rw [← eqB]
    change B i - (1-(z : ℂ)) • ((G.adjoint ∘L G) (B i)) = (w i : ℂ) • B i
    rw [eig, smul_smul]
    calc
      _ = (1-((1-(z : ℂ)) * (ell i : ℂ))) • B i := by rw [sub_smul, one_smul]
      _ = _ := by
        congr 1
        simp only [w, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
          Complex.ofReal_one]
        ring
  let δ : ℝ := 1 - ‖G‖ ^ 2
  have hδ : 0 < δ := by
    apply sub_pos.mpr
    simpa only [one_pow] using
      (sq_lt_sq₀ (norm_nonneg G) (zero_le_one : 0 ≤ (1 : ℝ))).mpr hGap
  have leq (i : Fin r) : ell i = ‖G (B i)‖ ^ 2 :=
    (eq10_aperture_energy G B ell eig i).symm
  have hn (i : Fin r) : 0 ≤ ell i := by rw [leq]; exact sq_nonneg _
  have hfloor (i : Fin r) : δ ≤ 1-ell i := by
    have hG := G.le_opNorm (B i)
    rw [B.orthonormal.norm_eq_one, mul_one] at hG
    have hb := pow_le_pow_left₀ (norm_nonneg _) hG 2
    rw [← leq i] at hb
    exact sub_le_sub_left hb 1
  have hw (i : Fin r) : 0 < w i :=
    add_pos_of_pos_of_nonneg hz (mul_nonneg (sub_nonneg.mpr hz₁) (hδ.le.trans (hfloor i)))
  have hmat : LinearMap.toMatrix O.toBasis O.toBasis T = Matrix.diagonal (fun i ↦ (w i : ℂ)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    change inner ℂ (O i) (T (O j)) = _
    rw [tEig j, inner_smul_right, (orthonormal_iff_ite.mp O.orthonormal) i j,
      Matrix.diagonal_apply]
    by_cases h : i=j
    · subst j
      simp
    · simp [h]
  have hdet : T.det.re = ∏ i, w i := by
    rw [← LinearMap.det_toMatrix O.toBasis T, hmat, Matrix.det_diagonal,
      ← Complex.ofReal_prod, Complex.ofReal_re]
  have hact : (∑' i, eq10ModeAction z (ell i)) = -Real.log T.det.re := by
    rw [tsum_fintype, hdet, Real.log_prod (fun i _ ↦ (hw i).ne'), ← Finset.sum_neg_distrib]
    rfl
  refine ⟨hdet ▸ Finset.prod_pos (fun i _ ↦ hw i), ?_⟩
  intro J _ p
  rw [← hact]
  exact eq10_spatial_determinant_action G B ell eig hδ hz.le hz₁ hn hfloor
    (hasSum_fintype ell).summable p

private theorem negative_energy_eq_weighted_exterior {d n : ℕ}
    {L : ℝ} (hL : 0 < L) (H : Set (PhysicalSpace d)) (hH : IsCompact H)
    (hcv : Convex ℝ H) (inside : H ⊆ centralSpatialCell (inv_pos.mpr hL))
    (s u : ℝ) (p : LaurentCoeffs d) :
    let U := fixedCellAngularWindow (inv_pos.mpr hL) H
    let E := (interior U)ᶜ
    cor3NegativeCellEnergy E s u n p =
      eq50FixedCellWeightedEnergy Uᶜ (Real.exp (-(u * s * (n : ℝ)))) p := by
  intro U E
  let z := Real.exp (-(u * s * (n : ℝ)))
  let g (x : UnitAddTorus (Fin d)) := ‖fixedCellLaurentAt x p‖^2
  have gi : Integrable g := (eval_norm_sq_integrable p)
  have hU : MeasurableSet U := fixedCellAngularWindow_measurable (inv_pos.mpr hL)
    hH.isClosed.measurableSet
  have hE : MeasurableSet E := isOpen_interior.measurableSet.compl
  have he : (volume : Measure (UnitAddTorus (Fin d))).restrict E = volume.restrict Uᶜ :=
    fixedCell_closed_exterior_restrict_eq (inv_pos.mpr hL) H hH hcv inside
  have heInt : (∫ x in E, g x) = ∫ x in Uᶜ, g x := by rw [he]
  have hcInt : (∫ x in Eᶜ, g x) = ∫ x in U, g x := by
    have a := integral_add_compl hE gi
    have b := integral_add_compl hU.compl gi
    rw [heInt] at a
    rw [compl_compl] at b
    linarith only [a, b]
  change (∫ x in E, g x) + z * (∫ x in Eᶜ, g x) =
    ∫ x, g x ∂((volume : Measure (UnitAddTorus (Fin d))).restrict Uᶜ +
      ENNReal.ofReal z • volume.restrict (Uᶜ)ᶜ)
  rw [heInt, hcInt, compl_compl,
    integral_add_measure gi.restrict (gi.restrict.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

/-- The literal actual negative-tilt torus action of the full ordered grade,
with requested physical weight exp(−u·s·n), is the sum of the logs of the
attained actual weighted monic minima. The strict boundary is read only
in the energy and is removed by the checked null-boundary theorem. -/
theorem cor3_negative_torus_graded_action {d n : ℕ} (hd : 0 < d)
    (F : Set (Fin d → ℝ)) (hF : IsCompact F)
    {L s u : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (H : Set (PhysicalSpace d)) (hH : IsCompact H) (hcv : Convex ℝ H)
    (hSmall : ∀ x ∈ H, ∀ i, |x.ofLp i| ≤ L / 8)
    (inside : H ⊆ centralSpatialCell (inv_pos.mpr hL)) :
    let hh := inv_pos.mpr hL
    let U := fixedCellAngularWindow hh H
    let E := (interior U)ᶜ
    let z := Real.exp (-(u * s * (n : ℝ)))
    ∃ (K : Finset (LaurentModes d)) (e : Fin K.card ≃ K),
      (∀ k, k ∈ K ↔ k ∈ fixedCellLaurentGrade F n) ∧
      (∀ i j, toLex (e i).val ≤ toLex (e j).val ↔ i ≤ j) ∧
      (∀ j, ∃ p, fixedCellMonic F n (e j).val p ∧
        cor3NegativeCellEnergy E s u n p = eq50FixedCellWeightedOptimalSq F Uᶜ n z (e j).val ∧
        0 < eq50FixedCellWeightedOptimalSq F Uᶜ n z (e j).val) ∧
      IsEq10SpatialAction (eq10TorusInside hh K H inside) z
        (-∑ j, Real.log (eq50FixedCellWeightedOptimalSq F Uᶜ n z (e j).val)) := by
  classical
  dsimp only
  let hh := inv_pos.mpr hL
  let U := fixedCellAngularWindow hh H
  let z := Real.exp (-(u * s * (n : ℝ)))
  have hz : 0 < z := Real.exp_pos _
  have hz₁ : z ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (mul_nonneg hu hs) (Nat.cast_nonneg n)))
  have hU : MeasurableSet U := fixedCellAngularWindow_measurable hh hH.isClosed.measurableSet
  obtain ⟨K, e, hK, he⟩ := fixedCell_exact_grade_enumeration (n:=n) F hF
  obtain ⟨hm, hpos, hlog⟩ := eq50_fixed_cell_weighted_graded_log F Uᶜ hU.compl K e hK he hz
  refine ⟨K, e, hK, he, ?_, ?_⟩
  · intro j
    obtain ⟨p, hp, hval, hgt⟩ := hm j
    exact ⟨p, hp, (negative_energy_eq_weighted_exterior hL H hH hcv inside s u p).trans hval, hgt⟩
  let G := eq10TorusInside hh K H inside
  let P : eq10TorusBand K →ₗ[ℂ] eq10TorusBand K := (G.adjoint ∘L G).toLinearMap
  let T : eq10TorusBand K →ₗ[ℂ] eq10TorusBand K := LinearMap.id - (1-(z : ℂ)) • P
  let b₀ : OrthonormalBasis K ℂ (eq10TorusBand K) :=
    OrthonormalBasis.mk (laurentMode_orthonormal K) (laurentMode_spanning K)
  let b := b₀.reindex e.symm
  have bval (j : Fin K.card) : b j = eq10TorusLaurentMode K (e j) := by
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    exact congrFun (OrthonormalBasis.coe_mk _ _) _
  let : Module.Finite ℂ (eq10TorusBand K) := Module.Finite.of_basis b₀.toBasis
  let PI := Matrix.of (fun i j : Fin K.card ↦ ∫ t in U,
    conj (UnitAddTorus.mFourier (e i).val t) * UnitAddTorus.mFourier (e j).val t)
  let PE := Matrix.of (fun i j : Fin K.card ↦ ∫ t in Uᶜ,
    conj (UnitAddTorus.mFourier (e i).val t) * UnitAddTorus.mFourier (e j).val t)
  let V := (1 : Matrix (Fin K.card) (Fin K.card) ℂ) + ((z : ℂ)⁻¹-1) • PE
  have hp : LinearMap.toMatrix b.toBasis b.toBasis P = PI := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    rw [show b.toBasis j = b j from rfl, bval, bval]
    exact eq10TorusInside_laurent_gram_entry hh H hH.isClosed.measurableSet inside K (e i) (e j)
  have hM : LinearMap.toMatrix b.toBasis b.toBasis T = (z : ℂ) • V := by
    change LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.id-(1-(z : ℂ)) • P) = _
    rw [map_sub, map_smul, LinearMap.toMatrix_id, hp]
    have heq : PE = (1 : Matrix (Fin K.card) (Fin K.card) ℂ) - PI :=
      (fixedCell_hard_gram_eq_complement U hU K e).symm
    have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz.ne'
    ext i j
    have h := congrArg (fun M : Matrix (Fin K.card) (Fin K.card) ℂ ↦ M i j) heq
    change PE i j = (1 : Matrix (Fin K.card) (Fin K.card) ℂ) i j - PI i j at h
    simp only [V, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h]
    field_simp; ring
  have hdet : T.det.re = z^K.card * V.det.re := by
    rw [← LinearMap.det_toMatrix b.toBasis T, hM, Matrix.det_smul, Fintype.card_fin,
      ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
  have hLog : Real.log T.det.re =
      ∑ j, Real.log (eq50FixedCellWeightedOptimalSq F Uᶜ n z (e j).val) := by
    change 0 < V.det.re at hpos
    change Real.log V.det.re = _ at hlog
    rw [hdet, Real.log_mul (pow_ne_zero _ hz.ne') hpos.ne', Real.log_pow, hlog]
    ring
  have hGap : ‖G‖ < 1 := eq10TorusInside_norm_lt_one hd hL K H hH.isClosed.measurableSet hSmall
    inside
  have hact : IsEq10SpatialAction G z (-Real.log T.det.re) :=
    (finite_negative_gram (X := eq10TorusBand K)
      (Y := Lp ℂ 2 ((volume : Measure (PhysicalSpace d)).restrict H)) G hGap (z := z) hz hz₁).2
  rw [hLog] at hact
  exact @hact

end C181Broader
