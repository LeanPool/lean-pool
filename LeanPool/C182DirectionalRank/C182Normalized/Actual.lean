/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Normalized.FiniteTrace
import Mathlib.Tactic.NormNum

/-! # Actual -/

@[expose] public section
noncomputable section

open MeasureTheory Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate ComplexOrder CStarAlgebra
namespace C182TriadOp
open U22V

/-- Exactly the data of the native tagged Fourier operator in the
original triad manuscript, not a finite replacement for those data. -/
structure TriadExteriorData (d : ℕ) where
  /-- The selected pocket labels in the triad. -/
  pockets : Finset (Fin 3)
  /-- The spatial region associated with each pocket label. -/
  Ω : Fin 3 → Set (Site d)
  /-- The spatial observation aperture. -/
  A : Set (Site d)
  measurablePockets : ∀ i, MeasurableSet (Ω i)
  boundedPockets : ∀ i, Bornology.IsBounded (Ω i)
  disjointPockets : Pairwise fun i j => Disjoint (Ω i) (Ω j)
  finiteAperture : volume A ≠ ⊤
  measurableAperture : MeasurableSet A
  boundedAperture : Bornology.IsBounded A
  /-- The scaling radius of the tagged Fourier operator. -/
  R : ℝ
  radius_pos : 0 < R
  dimension_pos : 0 < d

variable {d : ℕ} (a : TriadExteriorData d)

/-- The complex L² space for the probe measure on the selected tagged pockets. -/
abbrev TriadExteriorData.Mode := H2 (probeMeasure a.pockets a.Ω)

/-- The tagged Fourier aperture operator at phase `θ`. -/
def TriadExteriorData.aperture (θ : ℝ) :=
  taggedFourierX a.pockets a.Ω a.A a.boundedPockets a.finiteAperture a.R θ

/-- The aperture operator followed by its adjoint, acting on the mode space. -/
def TriadExteriorData.covariance (θ : ℝ) : a.Mode →L[ℂ] a.Mode :=
  (a.aperture θ).adjoint.comp (a.aperture θ)

/-- The orthogonal projections onto the selected pocket labels, summing to the identity. -/
def TriadExteriorData.marks : MarkedBlocks (ι:=a.pockets) (H:=a.Mode) where
  P := markProj
  selfAdjoint := markProj_selfAdjoint
  mul_eq := fun i j => markProj_mul i j
  sum_eq_one := sum_markProj

theorem TriadExteriorData.covariance_nonneg (θ : ℝ) : 0 ≤ a.covariance θ :=
  nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self _)

theorem TriadExteriorData.covariance_norm_lt_one (θ : ℝ) : ‖a.covariance θ‖ < 1 := by
  obtain ⟨U,hu,hX⟩ := actual_tagged_strict_contraction a.dimension_pos a.pockets a.Ω a.A
    a.measurablePockets a.boundedPockets a.disjointPockets a.finiteAperture
    a.measurableAperture a.boundedAperture a.radius_pos
  let X := a.aperture θ
  have hx : ‖X‖ < 1 := (hX θ).trans_lt hu
  change ‖X.adjoint.comp X‖ < 1
  rw [norm_adjoint_comp_self]
  simpa only [pow_two,one_mul] using pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero

/-- The actual normalized exterior form operator of §3, Eqs. (6)–(7).
Its projections act on count coordinates of the native L² space. -/
def TriadExteriorData.actualNormalized (θ : ℝ) : a.Mode →L[ℂ] a.Mode :=
  a.marks.normalizedGram (a.covariance θ)

/-- The block-diagonal part of the identity minus the aperture covariance. -/
def TriadExteriorData.actualDiagonal (θ : ℝ) : a.Mode →L[ℂ] a.Mode :=
  a.marks.blockDeficiency (a.covariance θ)

/-- The inverse square root of the block-diagonal covariance deficiency. -/
def TriadExteriorData.actualWhitening (θ : ℝ) : a.Mode →L[ℂ] a.Mode :=
  a.marks.blockInverseRoot (a.covariance θ)

/-- The positive square root of the block-diagonal covariance deficiency. -/
def TriadExteriorData.actualRoot (θ : ℝ) : a.Mode →L[ℂ] a.Mode :=
  a.marks.blockRoot (a.covariance θ)

theorem TriadExteriorData.actualDiagonal_strict (θ : ℝ) :
    IsStrictlyPositive (a.actualDiagonal θ) :=
  a.marks.blockDeficiency_strict _ (a.covariance_nonneg θ) (a.covariance_norm_lt_one θ)

theorem TriadExteriorData.actualNormalized_strict (θ : ℝ) :
    IsStrictlyPositive (a.actualNormalized θ) :=
  a.marks.normalizedGram_strict _ (a.covariance_nonneg θ) (a.covariance_norm_lt_one θ)

theorem TriadExteriorData.actualDeficiency_factorization (θ : ℝ) :
    a.actualRoot θ * a.actualNormalized θ * a.actualRoot θ =
      1 - a.covariance θ :=
  a.marks.deficiency_factorization _ (a.actualDiagonal_strict θ)

theorem TriadExteriorData.actualNormalized_exterior_energy (θ : ℝ) (f : a.Mode) :
    (⟪f,a.actualNormalized θ f⟫_ℂ).re =
      ∑ s : Fin 3, ∫ x in a.Aᶜ, ‖fullTaggedWave (a.actualWhitening θ f) a.R θ s x‖^2 := by
  let W := a.actualWhitening θ
  have ws : W.adjoint = W := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  change (⟪f,W ((1 - a.covariance θ) (W f))⟫_ℂ).re = _
  rw [← ws,adjoint_inner_right,ws]
  exact actual_deficiency_form_eq_exterior a.pockets a.Ω a.A a.measurablePockets
    a.boundedPockets a.disjointPockets a.finiteAperture a.measurableAperture a.radius_pos
    θ (W f)

theorem TriadExteriorData.actualNormalized_block (θ : ℝ) (i j : a.pockets) :
    a.marks.P i * (a.actualNormalized θ-1) * a.marks.P j =
      if i=j then 0 else -(a.actualWhitening θ *
        (a.marks.P i * a.covariance θ * a.marks.P j) * a.actualWhitening θ) :=
  a.marks.normalizedGram_block _ (a.actualDiagonal_strict θ) i j

/-- A single marked field has exactly unchanged norm after exterior whitening. -/
theorem TriadExteriorData.actualSingleExterior_energy (θ : ℝ) (f : a.Mode)
    (i : a.pockets) (hi : a.marks.P i f = f) :
    (∑ s : Fin 3, ∫ x in a.Aᶜ, ‖fullTaggedWave (a.actualWhitening θ f) a.R θ s x‖^2) =
      ‖f‖^2 := by
  classical
  have hd := a.marks.marked_frame_diagonal (n:=Unit) (a.covariance θ) (a.covariance_nonneg θ)
    (a.covariance_norm_lt_one θ) (fun _ => f) (fun _ => i) (fun _ => hi) ()
  change ⟪f,a.actualNormalized θ f⟫_ℂ = ⟪f,f⟫_ℂ at hd
  rw [← a.actualNormalized_exterior_energy θ f,hd,inner_self_eq_norm_sq_to_K]
  rw [← RCLike.ofReal_pow]
  rfl

theorem TriadExteriorData.actualFrame_traceCancellation {n : Type*}
    [Fintype n] [DecidableEq n] (θ : ℝ) (v : n → a.Mode)
    (t : n → a.pockets) (hv : ∀ i, a.marks.P (t i) (v i) = v i)
    (ortho : Orthonormal ℂ v) :
    Matrix.trace (frameMatrix v (a.actualNormalized θ) - 1) = 0 :=
  a.marks.marked_frame_trace _ (a.covariance_nonneg θ) (a.covariance_norm_lt_one θ) v t hv ortho


/-- Finite Eq. (6) trace-log cancellation on orthonormal, tag-respecting
frames of the true normalized continuum Gram, without calling this a hole probability. -/
theorem TriadExteriorData.actualFrame_logCost {n : Type*} [Fintype n] [DecidableEq n]
    (θ : ℝ) (v : n → a.Mode) (t : n → a.pockets)
    (hv : ∀ i, a.marks.P (t i) (v i) = v i) (ortho : Orthonormal ℂ v) :
    let M := frameMatrix v (a.actualNormalized θ)
    let h := frameMatrix_posDef v ortho (a.actualNormalized θ) (a.actualNormalized_strict θ)
    (∑ i : n, let x := h.isHermitian.eigenvalues i; x-1-Real.log x) =
      -Real.log M.det.re :=
  finite_traceLog_identity _
    (frameMatrix_posDef v ortho _ (a.actualNormalized_strict θ))
    (a.actualFrame_traceCancellation θ v t hv ortho)

end C182TriadOp
