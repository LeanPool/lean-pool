/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Modified for Lean Pool from the cutoff-rigidity elliptic regularity development.

module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Weak derivatives and Sobolev classes on a finite-dimensional Euclidean space

Basic definitions of the `ℝⁿ` elliptic regularity development:
test functions, weak directional derivatives, the canonical weak derivative `wd`, global Sobolev
classes `Sob m` and squared norms `sobSq m` (relative to an orthonormal basis `b`).
-/

@[expose] public section

open MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff Distributions

namespace CutoffRigidity.Riemann.Diff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Directional derivative `∂_v f`. -/
noncomputable def pd (v : E) (f : E → ℝ) : E → ℝ := fun x => fderiv ℝ f x v

/-- Smooth compactly supported test function with support inside `Ω`. -/
def IsTest (Ω : Set E) (φ : E → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `w` is the weak derivative of `u` in direction `v` on `Ω`. -/
def HasWDeriv (Ω : Set E) (v : E) (u w : E → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn w Ω ∧
    ∀ φ, IsTest Ω φ → ∫ x, u x * pd v φ x = -∫ x, w x * φ x

/-- Restrict the unbundled weak formulation to an open subset. -/
theorem HasWDeriv.restrictTo {Ω : Set E} {U : Opens E} {v : E} {u w : E → ℝ}
    (h : HasWDeriv Ω v u w) (hU : (U : Set E) ⊆ Ω) :
    HasWeakLineDerivOn volume U u w v := by
  refine hasWeakLineDerivOn_iff_testFunction.mpr
    ⟨inferInstance, h.1.mono_set hU, h.2.1.mono_set hU, fun φ => ?_⟩
  have hderiv (x : E) : lineDeriv ℝ (φ : E → ℝ) x v = pd v φ x :=
    (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
  simpa only [hderiv, smul_eq_mul, mul_comm] using
    h.2.2 φ ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hU⟩

/-- Recover the unbundled weak derivative on the whole space from smooth test functions. -/
theorem HasWDeriv.of_hasWeakLineDerivOn {v : E} {u w : E → ℝ}
    (h : HasWeakLineDerivOn volume (⊤ : Opens E) u w v) : HasWDeriv Set.univ v u w := by
  refine ⟨h.locallyIntegrableOn, h.locallyIntegrableOn_deriv, fun φ hφ => ?_⟩
  let test : 𝓓((⊤ : Opens E), ℝ) := ⟨φ, hφ.1, hφ.2.1, hφ.2.2⟩
  have hderiv (x : E) : lineDeriv ℝ φ x v = pd v φ x :=
    (hφ.1.differentiable (by simp) x).lineDeriv_eq_fderiv
  simpa only [test, TestFunction.coe_mk, smul_eq_mul, mul_comm, hderiv]
    using h.integral_lineDeriv_smul_eq_neg_integral_smul test

/-- Canonical (global, `L²`) weak derivative; junk value `0` when there is none. -/
noncomputable def wd (v : E) (u : E → ℝ) : E → ℝ :=
  open Classical in
  if h : ∃ w, HasWDeriv Set.univ v u w ∧ MemLp w 2 volume then h.choose else 0

variable {ι : Type*} [Fintype ι]

/-- Global Sobolev class `H^m(E)` with respect to the directions `b i`. -/
def Sob (b : OrthonormalBasis ι ℝ E) : ℕ → (E → ℝ) → Prop
  | 0, u => MemLp u 2 volume
  | m + 1, u => MemLp u 2 volume ∧ ∀ i, ∃ w, HasWDeriv Set.univ (b i) u w ∧ Sob b m w

/-- Squared `H^m` norm (junk if `u ∉ H^m`). -/
noncomputable def sobSq (b : OrthonormalBasis ι ℝ E) : ℕ → (E → ℝ) → ℝ
  | 0, u => ∫ x, u x ^ 2
  | m + 1, u => (∫ x, u x ^ 2) + ∑ i, sobSq b m (wd (b i) u)

/-- Squared `H^m` norm of a smooth function, with classical derivatives. -/
noncomputable def sobSmooth (b : OrthonormalBasis ι ℝ E) : ℕ → (E → ℝ) → ℝ
  | 0, u => ∫ x, u x ^ 2
  | m + 1, u => (∫ x, u x ^ 2) + ∑ i, sobSmooth b m (pd (b i) u)

/-- Almost everywhere compact support. -/
def AESupp (f : E → ℝ) : Prop := ∃ R : ℝ, ∀ᵐ x ∂(volume : Measure E), R < ‖x‖ → f x = 0

theorem AESupp.neg {f : E → ℝ} (hf : AESupp f) : AESupp (fun x => -f x) := by
  obtain ⟨R, hR⟩ := hf
  exact ⟨R, by filter_upwards [hR] with x hx h; simp [hx h]⟩

/-- Taking a weak directional derivative preserves almost-everywhere compact support. -/
theorem aesupp_of_hasWDeriv {v : E} {w w' : E → ℝ} (hs : AESupp w)
    (h : HasWDeriv Set.univ v w w') : AESupp w' := by
  obtain ⟨R, hR⟩ := hs
  have hweak := h.restrictTo (U := (⊤ : Opens E)) (Set.subset_univ _)
  have hzero : ∀ᵐ x ∂(volume : Measure E).restrict (⊤ : Opens E),
      x ∈ {x : E | R < ‖x‖} → w x = 0 := by
    simpa only [Opens.coe_top, Measure.restrict_univ, Set.mem_ofPred_eq] using hR
  refine ⟨R, ?_⟩
  simpa only [Opens.coe_top, Measure.restrict_univ, Set.mem_ofPred_eq] using
    hweak.ae_eq_zero_of_isOpen (isOpen_lt continuous_const continuous_norm) hzero

end CutoffRigidity.Riemann.Diff
