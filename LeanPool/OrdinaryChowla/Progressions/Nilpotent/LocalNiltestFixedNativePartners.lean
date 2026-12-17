/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.SampledNativeModel

/-! # Local Niltest Fixed Native Partners -/

@[expose] public section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct

variable {L σ τ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ} {v : τ → ℕ}

/-- Replace the orbit of `T` by `g` while retaining the observable and its bounds. -/
noncomputable def withOrbit (T : D.Niltest w)
    (g : D.filtration.realification.PolynomialOrbit v) : D.Niltest v where
  orbit := g
  observable := T.observable
  normBound := T.normBound
  lipBound := T.lipBound
  norm_le := T.norm_le
  lipschitz := T.lipschitz

theorem withOrbit_complexity (T : D.Niltest w)
    (g : D.filtration.realification.PolynomialOrbit v) (p : ℝ) :
    (T.withOrbit g).ComplexityLE p ↔ T.ComplexityLE p := Iff.rfl

theorem withOrbit_eval (T : D.Niltest w)
    (g : D.filtration.realification.PolynomialOrbit v) (x : τ → ℤ) :
    (T.withOrbit g).eval x = T.observable
      (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval v x g)) := rfl

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

/-- Constant polynomial orbit at the BCH group element `g`. -/
noncomputable def constantGroupOrbit (g : F.Group) : F.PolynomialOrbit w :=
  polynomialOrbitOfLog (monomial (R := ℚ) 0 g.coord)
    ((F.mem_adaptedSubmodule w _).mp
      (F.monomial_mem_adaptedSubmodule w 0 (by
        simp only [map_zero]
        exact F.antitone (Nat.zero_le 1) (by simp [F.one_eq_top]))))

@[simp] theorem polynomialOrbitEval_constantGroupOrbit (g : F.Group) (x : σ → ℤ) :
    F.polynomialOrbitEval w x (F.constantGroupOrbit w g) = g := by
  apply NilpotentLieBCHGroup.ext
  simp [polynomialOrbitEval_coord, constantGroupOrbit, eval_monomial]

end Erdos3.NilpotentLieFiltration

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct

variable {L σ τ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ} {v : τ → ℕ}

/-- Use the observable of `T` along the given orbit translated on the left by `g`. -/
noncomputable def withLeftTranslatedOrbit (T : D.Niltest w) (g : D.RealGroup)
    (orbit : D.filtration.realification.PolynomialOrbit v) : D.Niltest v :=
  T.withOrbit (D.filtration.realification.constantGroupOrbit v g * orbit)

@[simp] theorem withLeftTranslatedOrbit_observable (T : D.Niltest w) (g : D.RealGroup)
    (orbit : D.filtration.realification.PolynomialOrbit v) :
    (T.withLeftTranslatedOrbit g orbit).observable = T.observable := rfl

@[simp] theorem withLeftTranslatedOrbit_complexity (T : D.Niltest w) (g : D.RealGroup)
    (orbit : D.filtration.realification.PolynomialOrbit v) (p : ℝ) :
    (T.withLeftTranslatedOrbit g orbit).ComplexityLE p ↔ T.ComplexityLE p := Iff.rfl

@[simp] theorem withLeftTranslatedOrbit_eval (T : D.Niltest w) (g : D.RealGroup)
    (orbit : D.filtration.realification.PolynomialOrbit v) (x : τ → ℤ) :
    (T.withLeftTranslatedOrbit g orbit).eval x = T.observable
      (g • QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval v x orbit)) := by
  rw [withLeftTranslatedOrbit, withOrbit_eval, map_mul,
    NilpotentLieFiltration.polynomialOrbitEval_constantGroupOrbit]
  rfl

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct

variable {L X Y Ω : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L 0 d} {w : Y → ℕ}

theorem exists_step_zero_ambient_realization (reference : D.Niltest w)
    (localTests : Ω → D.Niltest w)
    (hcommon : ∀ a, (localTests a).observable = reference.observable)
    {p : ℝ} (hcomplexity : reference.ComplexityLE p)
    (hunit : reference.UnitIntervalValued) :
    ∃ ambient : D.Niltest (fun _ : X => 1),
      ambient.observable = reference.observable ∧ ambient.UnitIntervalValued ∧
      ambient.ComplexityLE p ∧
      ∀ a x y, ambient.eval x = (localTests a).eval y := by
  refine ⟨reference.withOrbit 1, rfl, hunit, hcomplexity, ?_⟩
  intro a x y
  rw [eval_step_zero, eval_step_zero, hcommon]
  rfl

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

variable {L Y Ω T K : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : Y → ℕ}

/-- Partner weights obtained by scaling local niltest evaluations by `exp (-p)`. -/
noncomputable def localNiltestPartnerWeight
    (tests : Ω → K → D.Niltest w) (point : Ω → T → Y → ℤ) (p : ℝ) :
    Ω → K → T → ℂ :=
  fun a k t => (Real.exp (-p) : ℂ) * (tests a k).eval (point a t)

theorem localNiltestPartnerWeight_norm_le
    (tests : Ω → K → D.Niltest w) (point : Ω → T → Y → ℤ) (p : ℝ)
    (hcomplexity : ∀ a k, (tests a k).ComplexityLE p) (a : Ω) (k : K) (t : T) :
    ‖localNiltestPartnerWeight tests point p a k t‖ ≤ 1 := by
  rw [localNiltestPartnerWeight, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ Real.exp (-p) * Real.exp p := mul_le_mul_of_nonneg_left
      ((tests a k).eval_budget (hcomplexity a k) _) (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add]; simp

theorem localNiltestPartnerWeight_mean_norm
    (tests : Ω → K → D.Niltest w) (point : Ω → T → Y → ℤ) (p : ℝ)
    (a : Ω) (k : K) (S : Finset T) (v : T → ℂ) :
    ‖𝔼 t ∈ S, v t * localNiltestPartnerWeight tests point p a k t‖ =
      Real.exp (-p) * ‖𝔼 t ∈ S, v t * (tests a k).eval (point a t)‖ := by
  have heq : (fun t => v t * localNiltestPartnerWeight tests point p a k t) =
      (fun t => (Real.exp (-p) : ℂ) * (v t * (tests a k).eval (point a t))) := by
    funext t
    dsimp only [localNiltestPartnerWeight]
    ring
  rw [heq, ← Finset.mul_expect, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)]

end Erdos3

end

end OAI
