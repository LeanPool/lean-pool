/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.OddZetaValues.Curves.Integrals.Line
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# Gm as a punctured line

Puncture at zero, with singleton index type. We consistently work with
the coordinate algebra of that punctured line; we also provide an
isomorphism with Laurent polynomials.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.GM

open Polynomial

variable (k : Type) [Field k]

/--
The `GM` construction `puncture` with data `⟨fun _ => 0, Function.injective_of_subsingleton _⟩`.
-/
def puncture : Unit ↪ k := ⟨fun _ => 0, Function.injective_of_subsingleton _⟩

@[simp] theorem puncture_apply (i) : puncture k i = 0 := rfl

/-- The `GM` value assembled from `poleLine (puncture k)`. -/
abbrev line := poleLine (puncture k)

/-- The `GM` value assembled from `(line k).R`. -/
abbrev R := (line k).R

/-- The `GM` value assembled from `(line k).t`. -/
abbrev t : R k := (line k).t

@[simp] theorem d_eq : (line k).d = X := by
  have h : (Set.finite_range (puncture k)).toFinset = {0} := by ext; simp [eq_comm]
  simp only [line, poleLine, h, Line.punctured, Finset.prod_singleton, map_zero, sub_zero]

theorem isUnit_t : IsUnit (t k) := by
  have h := (line k).d_unit
  rwa [d_eq] at h

/-- The `GM` value assembled from `poleDlog (puncture k) ()`. -/
abbrev ω : KaehlerDifferential k (R k) := poleDlog (puncture k) ()

@[simp] theorem coe_poleUnit (i) : (poleUnit (puncture k) i).val = t k := by
  simp [poleUnit_val]

theorem ω_eq : ω k = (Ring.inverse (t k)) • KaehlerDifferential.D k (R k) (t k) := by
  unfold ω
  rw [poleDlog_eq, ← coe_poleUnit k (), Ring.inverse_unit]

local instance : IsLocalization (Submonoid.powers (X : k[X])) (R k) := by
  rw [← d_eq]
  infer_instance

local instance : IsScalarTower k k[X] (LaurentPolynomial k) :=
  .of_algebraMap_eq fun x => by
    rw [Polynomial.algebraMap_eq, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap]

/--
The `GM` value assembled from `(IsLocalization.algEquiv (Submonoid.powers (X : k[X])) _
_).restrictScalars k`.
-/
def laurentEquiv : R k ≃ₐ[k] LaurentPolynomial k :=
  (IsLocalization.algEquiv (Submonoid.powers (X : k[X])) _ _).restrictScalars k

@[simp] theorem laurentEquiv_t : laurentEquiv k (t k) = LaurentPolynomial.T 1 := by
  rw [laurentEquiv, AlgEquiv.restrictScalars_apply, t, Line.t, AlgEquiv.commutes,
    LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]

@[simp] theorem laurentEquiv_symm_T :
    (laurentEquiv k).symm (LaurentPolynomial.T 1) = t k :=
  (laurentEquiv k).symm_apply_eq.mpr (laurentEquiv_t k).symm

variable {k}

section
variable {M : Type*} [CommRing M] (ι : k →+* M)

/-- The `GM` value assembled from `polePt (puncture k) ι z (by simpa using hz)`. -/
def pt (z : M) (hz : IsUnit z) : Sol ι (R k) :=
  polePt (puncture k) ι z (by simpa using hz)

@[simp] theorem pt_t (z : M) (hz) : pt ι z hz (t k) = z := polePt_t ..

theorem ext {x y : Sol ι (R k)} (h : x (t k) = y (t k)) : x = y :=
  (line k).sol_ext h

end

@[simp] theorem val_ne_zero {ι : k →+* ℂ} (x : Sol ι (R k)) : x (t k) ≠ 0 :=
  ((isUnit_t k).map x).ne_zero

/-- The distinguished base used by `GM`, given by `pt (RingHom.id k) 1 isUnit_one`. -/
def base (k : Type) [Field k] : Sol (RingHom.id k) (R k) :=
  pt (RingHom.id k) 1 isUnit_one

@[simp] theorem base_t : (base k) (t k) = 1 := pt_t ..

variable {ι : k →+* ℂ} {x y : Sol ι (R k)}

open Complex

/-- A path with chosen logarithm. -/
def expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) : Path x y where
  toFun s := pt ι (exp (ℓ * (s : ℝ)) * x (t k)) (by simp)
  continuous_toFun := by
    rw [(poleEquiv (puncture k) ι).isInducing.continuous_iff, continuous_induced_rng]
    simp only [Function.comp_def, poleEquiv_apply, pt_t]
    fun_prop
  source' := ext ι (by simp)
  target' := ext ι (by simp [h])

@[simp] theorem expPath_val (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) (s) :
    expPath ℓ h s (t k) = exp (ℓ * (s : ℝ)) * x (t k) :=
  pt_t _ _ (by simp)

theorem single_expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) :
    iteratedIntegral ((Path.Homotopic.Quotient.mk (expPath ℓ h)).map
      (poleEquiv (puncture k) ι).toContinuousMap)
      [poleForm (poleMap (puncture k) ι) ()] = ℓ := by
  have H := single_pole_log (poleMap (puncture k) ι) ()
    ((expPath ℓ h).map (poleEquiv (puncture k) ι).toContinuousMap)
    (fun s => ℓ * (s : ℝ)) (by fun_prop) (by
      intro a ha hqa
      change cexp (ℓ * (a : ℝ) - ℓ * (0 : ℝ)) =
        ((poleEquiv (puncture k) ι) ((expPath ℓ h) a) - (poleMap (puncture k) ι) ()) /
          ((poleEquiv (puncture k) ι) ((expPath ℓ h) 0) - (poleMap (puncture k) ι) ())
      simp [expPath_val, poleEquiv_apply, h])
  simpa using! H

section
variable (curveTopology : CurveTopo)

include curveTopology in
theorem regularWord_ω (γ : πpath x y) :
    regularWord γ [ω k] =
      iteratedIntegral (γ.map (poleEquiv (puncture k) ι).toContinuousMap)
        [poleForm (poleMap (puncture k) ι) ()] := by
  have : IsAnalyticCurve (Sol ι (R k)) := analyticCurve curveTopology
  rw [iteratedIntegral_map _ _ (hol_poleEquiv (puncture k) ι)]
  simp only [regularWord, ω, List.map_cons, List.map_nil, oneForm_poleDlog]
  rfl

include curveTopology in
theorem regularWord_expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) :
    regularWord (.mk (expPath ℓ h)) [ω k] = ℓ := by
  rw [regularWord_ω (curveTopology := curveTopology), single_expPath]

include curveTopology in
theorem exp_regularWord (γ : πpath x y) :
    exp (regularWord γ [ω k]) = y (t k) / x (t k) := by
  rw [regularWord_ω (curveTopology := curveTopology), exp_single_pole]
  simp [poleEquiv_apply]

end

end OAI.NumberTheory.Transcendence.Curves.GM
