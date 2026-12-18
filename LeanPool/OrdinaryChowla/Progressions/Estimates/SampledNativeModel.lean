/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.NiltestVerticalBounds
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.LocalMajorDenseSliceNiltest
public import LeanPool.OrdinaryChowla.Progressions.Lattices.NativeIntegerAffinePullbackHom

/-! # Sampled Native Model -/

@[expose] public section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

/-- Filtered nilmanifold and bounded-complexity test witnessing the required correlation on
the sample. -/
structure NativeSampleCorrelation {σ X : Type*} (w : σ → ℕ)
    (degree : ℕ) (p : ℝ) (S : Finset X) (sample : X → σ → ℤ) (f : X → ℂ) where
  /-- Rational Lie algebra underlying the correlation witness. -/
  L : Type
  /-- Bracket on the Lie algebra of the witness. -/
  [lie : LieRing L]
  /-- Rational Lie algebra structure of the witness. -/
  [algebra : LieAlgebra ℚ L]
  /-- Dimension of the witnessing nilmanifold. -/
  dim : ℕ
  /-- Topology of the real Lie algebra of the witness. -/
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  /-- Rational nilmanifold carrying the correlating test. -/
  model : RationalFilteredNilmanifold L degree dim
  /-- Niltest evaluated along the given sample. -/
  test : model.Niltest w
  complexity : test.ComplexityLE p
  correlation : Real.exp (-p) ≤ ‖𝔼 x ∈ S, f x * star (test.eval (sample x))‖

attribute [local instance] NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

namespace NativeSampleCorrelation

variable {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p q : ℝ}
  {S : Finset X} {sample : X → σ → ℤ} {f : X → ℂ}

/-- Relax the complexity bound and the corresponding exponential correlation threshold. -/
noncomputable def mono (V : NativeSampleCorrelation w s p S sample f) (hpq : p ≤ q) :
    NativeSampleCorrelation w s q S sample f :=
  { V with
    complexity := V.complexity.mono hpq
    correlation := (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans V.correlation }

theorem exists_of_expansion {eta : (σ → ℤ) → ℂ}
    (E : NativeIntegerExpansion w s p eta) (hq : 0 ≤ q)
    (hcorr : Real.exp (-q) ≤ ‖𝔼 x ∈ S, f x * star (eta (sample x))‖) :
    Nonempty (NativeSampleCorrelation w s (q + p) S sample f) := by
  obtain ⟨i, hi⟩ := E.select_sample_correlation S sample f hcorr
  exact ⟨{
    L := E.L i
    dim := E.dim i
    model := E.model i
    test := E.test i
    complexity := (E.complexity i).mono (le_add_of_nonneg_left hq)
    correlation := hi }⟩

end NativeSampleCorrelation

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct Pointwise BigOperators

/-- Representation of a function by sampling a bounded niltest of controlled complexity. -/
structure NativeSampleModel {σ X : Type*} (w : σ → ℕ) (degree : ℕ) (p : ℝ)
    (sample : X → σ → ℤ) (f : X → ℂ) where
  /-- Rational Lie algebra of the sample model. -/
  L : Type
  /-- Lie bracket on the model's rational vector space. -/
  [lie : LieRing L]
  /-- Compatibility of the model's bracket with rational scalars. -/
  [algebra : LieAlgebra ℚ L]
  /-- Dimension of the sampled nilmanifold. -/
  dim : ℕ
  /-- Topology on the realification used to define the sampled test. -/
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  /-- Filtered nilmanifold realizing the sample. -/
  model : RationalFilteredNilmanifold L degree dim
  /-- Test whose sampled values agree with the given function. -/
  test : model.Niltest w
  norm : test.normBound ≤ 1
  complexity : test.ComplexityLE p
  eval : ∀ x, f x = test.eval (sample x)

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {σ X : Type*} {w : σ → ℕ} {degree : ℕ} {p : ℝ}
  {sample : X → σ → ℤ} {f : X → ℂ}

/-- Sample model for the constant function one. -/
noncomputable def NativeSampleModel.constOne (hp : 2 ≤ p) :
    NativeSampleModel w degree p sample (fun _ => 1) where
  L := RationalTorus.Algebra 0
  dim := 0
  model := RationalTorus.trivialNilmanifold degree
  test := RationalFilteredNilmanifold.Niltest.const (RationalTorus.trivialNilmanifold degree) w 1
  norm := by simp [RationalFilteredNilmanifold.Niltest.const]
  complexity := RationalTorus.trivialNilmanifold_const_one_complexity degree w hp
  eval _ := rfl

/-- Use the constant test to witness correlation when the mean is large. -/
noncomputable def NativeSampleCorrelation.ofMean {S : Finset X} (hp : 2 ≤ p)
    (hmean : Real.exp (-p) ≤ ‖𝔼 x ∈ S, f x‖) :
    NativeSampleCorrelation w degree p S sample f where
  L := RationalTorus.Algebra 0
  dim := 0
  model := RationalTorus.trivialNilmanifold degree
  test := RationalFilteredNilmanifold.Niltest.const (RationalTorus.trivialNilmanifold degree) w 1
  complexity := RationalTorus.trivialNilmanifold_const_one_complexity degree w hp
  correlation := by
    simpa only [RationalFilteredNilmanifold.Niltest.eval_const, star_one, mul_one] using hmean

/-- Scale a sampled model by a scalar of norm at most one. -/
noncomputable def NativeSampleModel.smul (F : NativeSampleModel w degree p sample f)
    (c : ℂ) (hc : ‖c‖ ≤ 1) : NativeSampleModel w degree p sample (c • f) where
  L := F.L
  dim := F.dim
  model := F.model
  test := F.test.scaleComplex c
  norm := (F.test.scaleComplex_norm hc).trans F.norm
  complexity := F.test.scaleComplex_complexity hc F.complexity
  eval x := by change c * f x = c * F.test.eval (sample x); rw [F.eval]

theorem NativeSampleModel.norm_le (F : NativeSampleModel w degree p sample f) (x : X) :
    ‖f x‖ ≤ 1 := by
  rw [F.eval]
  exact (F.test.norm_eval_le _).trans F.norm

/-- Retain the sampled function and its complexity bound from a correlation witness. -/
noncomputable def NativeSampleCorrelation.toSampleModel {S : Finset X}
    (V : NativeSampleCorrelation w degree p S sample f) (hV : V.test.normBound ≤ 1) :
    NativeSampleModel w degree p sample (fun x => V.test.eval (sample x)) where
  L := V.L
  dim := V.dim
  model := V.model
  test := V.test
  norm := hV
  complexity := V.complexity
  eval _ := rfl

/-- The zero function and sampled niltests multiplied by a conjugate twist. -/
def twistedNativeSampleFunctions {I : Type*} (w : σ → ℕ) (degree : ℕ) (p : ℝ)
    (sample : X → σ → ℤ) (twist : I → X → ℂ) : Set (X → ℂ) :=
  {f | f = 0 ∨ ∃ i g, Nonempty (NativeSampleModel w degree p sample g) ∧
    f = fun x => star (twist i x) * g x}

theorem twistedNativeSampleFunctions_zero {I : Type*} (twist : I → X → ℂ) :
    (0 : X → ℂ) ∈ twistedNativeSampleFunctions w degree p sample twist := Or.inl rfl

theorem twistedNativeSampleFunctions_balanced {I : Type*} (twist : I → X → ℂ) :
    Balanced ℂ (twistedNativeSampleFunctions w degree p sample twist) := by
  rintro c hc _ ⟨f, hf, rfl⟩
  rcases hf with rfl | ⟨i, g, ⟨G⟩, rfl⟩
  · exact Or.inl (smul_zero c)
  · refine Or.inr ⟨i, c • g, ⟨G.smul c hc⟩, ?_⟩
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem twistedNativeSampleFunctions_norm {I : Type*} (twist : I → X → ℂ)
    (htwist : ∀ i x, ‖twist i x‖ ≤ 1)
    (hf : f ∈ twistedNativeSampleFunctions w degree p sample twist) (x : X) : ‖f x‖ ≤ 1 := by
  rcases hf with rfl | ⟨i, g, ⟨G⟩, rfl⟩
  · simp
  · rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (htwist i x)).trans (G.norm_le x)

end Erdos3

end

section

namespace Erdos3.NativeSampleModel

open CircleFourier
open scoped TensorProduct BigOperators

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

variable {σ X : Type*} {w : σ → ℕ} {degree : ℕ} {p : ℝ}
  {sample : X → σ → ℤ} {f : X → ℂ}

/-- Approximation of a test by controlled vertical components on the same orbit. -/
structure VerticalExpansion (native : NativeSampleModel w degree p sample f)
    (q rho : ℝ) where
  /-- Finite index type of the vertical components. -/
  I : Type
  [finite : Fintype I]
  /-- Rational linear frequency attached to each component. -/
  frequency : I → native.L →ₗ[ℚ] ℚ
  /-- Test corresponding to a single vertical frequency. -/
  component : I → native.model.Niltest w
  card_le : (Fintype.card I : ℝ) ≤ Real.exp (verticalDecompositionBudget q)
  height_le : ∀ i j, rationalLogHeight (frequency i (native.model.basis j)) ≤
    verticalDecompositionBudget q
  orbit_eq : ∀ i, (component i).orbit = native.test.orbit
  norm_eq : ∀ i, (component i).normBound = native.test.normBound
  lip_eq : ∀ i, (component i).lipBound = native.test.lipBound
  vertical : ∀ i (z : native.model.RealGroup),
    z ∈ native.model.filtration.realification.subgroup degree → ∀ x,
      (component i).observable (z • x) =
        character ((realifyFunctional (frequency i) z.coord : ℝ) : CircleFourier.Circle) *
          (component i).observable x
  integral : ∀ i, (∃ x, (component i).observable x ≠ 0) →
    ∀ z : native.model.RealGroup,
      z ∈ native.model.filtration.realification.subgroup degree →
      z ∈ native.model.realLattice → ∃ n : ℤ, realifyFunctional (frequency i) z.coord = n
  preserves_character : ∀ (z : native.model.RealGroup) (c : ℂ),
    (∀ x, native.test.observable (z • x) = c * native.test.observable x) →
      ∀ i x, (component i).observable (z • x) = c * (component i).observable x
  observable_error : ∀ x,
    ‖(∑ i, (component i).observable x) - native.test.observable x‖ ≤ rho

attribute [instance] VerticalExpansion.finite

namespace VerticalExpansion

variable {native : NativeSampleModel w degree p sample f} {q rho : ℝ}
  (E : native.VerticalExpansion q rho)

theorem complexity (i : E.I) : (E.component i).ComplexityLE p := by
  refine ⟨native.complexity.1, ?_⟩
  rw [E.norm_eq, E.lip_eq]
  exact native.complexity.2

theorem normBound_le (i : E.I) : (E.component i).normBound ≤ 1 := by
  rw [E.norm_eq]
  exact native.norm

theorem eval_error (x : σ → ℤ) :
    ‖(∑ i, (E.component i).eval x) - native.test.eval x‖ ≤ rho := by
  simpa only [RationalFilteredNilmanifold.Niltest.eval, E.orbit_eq] using
    E.observable_error (QuotientGroup.mk
      (native.model.filtration.realification.polynomialOrbitEval w x native.test.orbit))

theorem evalReal_error (x : σ → ℝ) :
    ‖(∑ i, (E.component i).evalReal x) - native.test.evalReal x‖ ≤ rho := by
  simpa only [RationalFilteredNilmanifold.Niltest.evalReal, E.orbit_eq] using
    E.observable_error (QuotientGroup.mk
      (native.model.filtration.realification.polynomialOrbitRealEval w x native.test.orbit))

theorem sample_error (x : X) :
    ‖(∑ i, (E.component i).eval (sample x)) - f x‖ ≤ rho := by
  rw [native.eval]
  exact E.eval_error (sample x)

theorem norm_eval_le (i : E.I) (x : σ → ℤ) : ‖(E.component i).eval x‖ ≤ 1 :=
  ((E.component i).norm_eval_le x).trans (E.normBound_le i)

theorem norm_evalReal_le (i : E.I) (x : σ → ℝ) : ‖(E.component i).evalReal x‖ ≤ 1 :=
  ((E.component i).norm_evalReal_le x).trans (E.normBound_le i)

/-- Sample the indexed component as a niltest on the original model. -/
noncomputable def sampleModel (i : E.I) :
    NativeSampleModel w degree p sample (fun x => (E.component i).eval (sample x)) where
  L := native.L
  dim := native.dim
  model := native.model
  test := E.component i
  norm := E.normBound_le i
  complexity := E.complexity i
  eval _ := rfl

theorem coefficient_mass :
    (∑ _i : E.I, ‖(1 : ℂ)‖) ≤ Real.exp (verticalDecompositionBudget q) := by
  simpa using E.card_le

end VerticalExpansion
end Erdos3.NativeSampleModel

end

end OAI
