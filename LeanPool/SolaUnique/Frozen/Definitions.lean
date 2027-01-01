/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sets.Opens

/-!
# De Filippis–Kuusi–Mingione: p-Laplace type problems with signed measure data
For `-div a(x, Du) = μ + ℒ` on a bounded connected Lipschitz `Ω ⊆ ℝⁿ`, `2 < p < n`: the paper's
definitions, three well-definedness lemmas, well-posedness of absolute renormalized solutions
(Dirichlet `thm1`, Neumann `thm2`), and convergence of approximations (`thm3`, `thm3.d`, `thm3.n`).
Each section is one author-approved statement file, with its own `open` lines. -/

@[expose] public section

namespace PLaplace
section Dot
/-- The Euclidean dot product `z · w = ∑ᵢ zᵢ wᵢ` on `ℝⁿ`. -/
def dot {n : ℕ} (z w : Fin n → ℝ) : ℝ :=
  ∑ i, z i * w i
end Dot
section Len
/-- The Euclidean length `|z| = (z · z)^{1/2}` on `ℝⁿ`. -/
noncomputable def len {n : ℕ} (z : Fin n → ℝ) : ℝ :=
  Real.sqrt (dot z z)
end Len
section IsLipschitzDomain
/-- `Ω` is locally the strict epigraph of a Lipschitz function at every boundary point. -/
def IsLipschitzDomain {n : ℕ} (Ω : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ e : Fin n → ℝ, len e = 1 ∧
    ∃ a b L : ℝ, 0 < a ∧ 0 < b ∧ 0 ≤ L ∧ ∃ γ : (Fin n → ℝ) → ℝ, γ 0 = 0 ∧
      (∀ y y' : Fin n → ℝ, dot y e = 0 → dot y' e = 0 → |γ y - γ y'| ≤ L * len (y - y')) ∧
      ∀ (y : Fin n → ℝ) (t : ℝ), dot y e = 0 → len y < a → |t| < b →
        (x + y + t • e ∈ Ω ↔ γ y < t)
end IsLipschitzDomain
section Problem
/-- The boundary value problem: Dirichlet or Neumann. -/
inductive Problem
  | dirichlet
  | neumann
end Problem
section ProblemCarrier
/-- The carrier `𝓜` of the measure data: `Ω` (Dirichlet) or `closure Ω` (Neumann). -/
def Problem.carrier {n : ℕ} : Problem → TopologicalSpace.Opens (Fin n → ℝ) → Set (Fin n → ℝ)
  | .dirichlet, Ω => Ω
  | .neumann, Ω => closure Ω

/-- Each problem's carrier is measurable. -/
theorem Problem.measurableSet_carrier {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) : MeasurableSet (P.carrier Ω) := by
  cases P
  · exact Ω.isOpen.measurableSet
  · exact isClosed_closure.measurableSet

end ProblemCarrier
section Trunc
/-- The truncation operator `T_k(t) = max{-k, min{t, k}}` at a positive height `k`. -/
def trunc (k : ℝ) (_hk : 0 < k) (t : ℝ) : ℝ :=
  max (-k) (min t k)
end Trunc
section IsCaratheodory
open MeasureTheory
/-- `a` is a Carathéodory vector field on `Ω`. -/
def IsCaratheodory {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  (∀ z : Fin n → ℝ, AEMeasurable (fun x => a x z) (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), Continuous (a x)
end IsCaratheodory
section SatisfiesGrowth
open MeasureTheory
/-- Condition (growth) for `a` on `Ω` with exponent `2 < p < n` and constants `0 < ν < Λ`. -/
def SatisfiesGrowth {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) (_hp : 2 < p)
    (_hpn : p < n) (ν Λ : ℝ) (_hν : 0 < ν) (_hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z z₁ z₂ : Fin n → ℝ,
    len (a x z) ≤ Λ * (1 + len z ^ (p - 1)) ∧
    ν * len (z₁ - z₂) ^ p ≤ dot (a x z₁ - a x z₂) (z₁ - z₂)
end SatisfiesGrowth
section SatisfiesHomogeneity
open MeasureTheory
/-- Condition (hom) for the principal field `A` on `Ω` with exponent `2 < p < n` and the constants
`0 < ν < Λ` of (growth). -/
def SatisfiesHomogeneity {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) (_hp : 2 < p)
    (_hpn : p < n) (ν Λ : ℝ) (_hν : 0 < ν) (_hνΛ : ν < Λ)
    (A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ (z z₁ z₂ : Fin n → ℝ) (t : ℝ), 0 ≤ t →
    ν * len (z₁ - z₂) ^ p ≤ dot (A x z₁ - A x z₂) (z₁ - z₂) ∧
    A x (t • z) = t ^ (p - 1) • A x z ∧
    len (A x z₁ - A x z₂) ≤ Λ * (len z₁ + len z₂) ^ (p - 2) * len (z₁ - z₂)
end SatisfiesHomogeneity
section SatisfiesRate
open MeasureTheory
/-- Condition (rate) for `a` and the principal field `A` on `Ω` with exponent `2 < p < n` and the
constants `0 < ν < Λ` of (growth). The rate function `ω` is chosen once, independently of `x`. -/
def SatisfiesRate {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) (_hp : 2 < p)
    (_hpn : p < n) (ν Λ : ℝ) (_hν : 0 < ν) (_hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∃ ω : ℝ → ℝ, BddAbove (ω '' Set.Ici 1) ∧ AntitoneOn ω (Set.Ici 1) ∧
    (∀ r : ℝ, 1 ≤ r → 0 ≤ ω r) ∧
    (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ, 1 ≤ len z →
      len (a x z - A x z) ≤ Λ + len z ^ (p - 1) * ω (len z)) ∧
    ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal (ω r ^ (p / (p - 1)) / r) < ⊤
end SatisfiesRate
section HasWeakGradient
open MeasureTheory
open scoped ContDiff
/-- `G` is a weak gradient of `u` on `Ω`: the integration-by-parts identity against every
`C^∞_c(Ω)` test in every coordinate direction. -/
def HasWeakGradient {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ (i : Fin n) (φ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
    Integrable (fun x => u x * fderiv ℝ φ x (Pi.single i 1))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    Integrable (fun x => G x i * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    ∫ x in (Ω : Set (Fin n → ℝ)), u x * fderiv ℝ φ x (Pi.single i 1) =
      -∫ x in (Ω : Set (Fin n → ℝ)), G x i * φ x
end HasWeakGradient
section MemSobolev
open MeasureTheory
/-- `u ∈ W^{1,s}(Ω)` with weak gradient `G`, for an exponent `1 ≤ s`. -/
def MemSobolev {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (s : ℝ) (_hs : 1 ≤ s)
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  MemLp u (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    MemLp G (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    HasWeakGradient Ω u G
end MemSobolev
section FactOneLeOfReal
/-- `1 ≤ p` gives `1 ≤ ENNReal.ofReal p`. -/
instance factOneLeOfReal {p : ℝ} [hp : Fact (1 ≤ p)] : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by simpa using ENNReal.ofReal_le_ofReal hp.out⟩
end FactOneLeOfReal
section SobolevSubmodule
open MeasureTheory
/-- The weak-gradient graph in `Lᵖ(Ω) × Lᵖ(Ω; ℝⁿ)` with the `p`-product norm. -/
noncomputable def sobolevSubmodule {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) :
    Submodule ℝ (WithLp (ENNReal.ofReal p)
      (Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Fin n → ℝ))))) where
  carrier := {w | HasWeakGradient Ω (⇑(WithLp.ofLp w).1) (fun x i => (WithLp.ofLp w).2 x i)}
  zero_mem' := by
    intro i φ _ _ _
    have e1 : (fun x => ((WithLp.ofLp (0 : WithLp (ENNReal.ofReal p)
        (Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
          Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
            (volume.restrict (Ω : Set (Fin n → ℝ)))))).1 x *
          fderiv ℝ φ x (Pi.single i 1))) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun _ => (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ)))] with x hx
      rw [WithLp.ofLp_zero, Prod.fst_zero, hx]
      simp
    have e2 : (fun x => (WithLp.ofLp (0 : WithLp (ENNReal.ofReal p)
        (Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
          Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
            (volume.restrict (Ω : Set (Fin n → ℝ)))))).2 x i * φ x)
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun _ => (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ)))] with x hx
      rw [WithLp.ofLp_zero, Prod.snd_zero, hx]
      simp
    refine ⟨(integrable_zero _ _ _).congr e1.symm, (integrable_zero _ _ _).congr e2.symm, ?_⟩
    rw [integral_congr_ae e1, integral_congr_ae e2]
    simp
  add_mem' := by
    intro w w' hw hw' i φ hφ hc hs
    obtain ⟨h1, h2, h3⟩ := hw i φ hφ hc hs
    obtain ⟨h1', h2', h3'⟩ := hw' i φ hφ hc hs
    have e1 : (fun x => (WithLp.ofLp (w + w')).1 x * fderiv ℝ φ x (Pi.single i 1))
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => (WithLp.ofLp w).1 x * fderiv ℝ φ x (Pi.single i 1) +
          (WithLp.ofLp w').1 x * fderiv ℝ φ x (Pi.single i 1) := by
      filter_upwards [Lp.coeFn_add (WithLp.ofLp w).1 (WithLp.ofLp w').1] with x hx
      simp only [WithLp.ofLp_add, Prod.fst_add, hx, Pi.add_apply]
      ring
    have e2 : (fun x => (WithLp.ofLp (w + w')).2 x i * φ x)
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => (WithLp.ofLp w).2 x i * φ x + (WithLp.ofLp w').2 x i * φ x := by
      filter_upwards [Lp.coeFn_add (WithLp.ofLp w).2 (WithLp.ofLp w').2] with x hx
      simp only [WithLp.ofLp_add, Prod.snd_add, hx, Pi.add_apply, PiLp.add_apply]
      ring
    refine ⟨(h1.add h1').congr e1.symm, (h2.add h2').congr e2.symm, ?_⟩
    rw [integral_congr_ae e1, integral_congr_ae e2, integral_add h1 h1', integral_add h2 h2',
      h3, h3']
    ring
  smul_mem' := by
    intro c w hw i φ hφ hc hs
    obtain ⟨h1, h2, h3⟩ := hw i φ hφ hc hs
    have e1 : (fun x => (WithLp.ofLp (c • w)).1 x * fderiv ℝ φ x (Pi.single i 1))
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => c * ((WithLp.ofLp w).1 x * fderiv ℝ φ x (Pi.single i 1)) := by
      filter_upwards [Lp.coeFn_smul c (WithLp.ofLp w).1] with x hx
      simp only [WithLp.ofLp_smul, Prod.smul_fst, hx, Pi.smul_apply, smul_eq_mul]
      ring
    have e2 : (fun x => (WithLp.ofLp (c • w)).2 x i * φ x)
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => c * ((WithLp.ofLp w).2 x i * φ x) := by
      filter_upwards [Lp.coeFn_smul c (WithLp.ofLp w).2] with x hx
      simp only [WithLp.ofLp_smul, Prod.smul_snd, hx, Pi.smul_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    refine ⟨(h1.const_mul c).congr e1.symm, (h2.const_mul c).congr e2.symm, ?_⟩
    rw [integral_congr_ae e1, integral_congr_ae e2, integral_const_mul, integral_const_mul, h3]
    ring
end SobolevSubmodule
section SobolevSpace
/-- `W^{1,p}(Ω)`: pairs of `Lᵖ(Ω)` classes `(u, Du)` with `Du` the weak gradient of `u`. -/
abbrev SobolevSpace {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) :=
  ↥(sobolevSubmodule Ω p)
end SobolevSpace
section SobolevSpaceValue
/-- The value `u ∈ Lᵖ(Ω)` of `w = (u, Du) ∈ W^{1,p}(Ω)`, as an `Lᵖ` class. -/
noncomputable def SobolevSpace.value {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    (w : SobolevSpace Ω p) :
    MeasureTheory.Lp ℝ (ENNReal.ofReal p)
      (MeasureTheory.volume.restrict (Ω : Set (Fin n → ℝ))) :=
  (WithLp.ofLp (w : WithLp (ENNReal.ofReal p)
    (MeasureTheory.Lp ℝ (ENNReal.ofReal p)
        (MeasureTheory.volume.restrict (Ω : Set (Fin n → ℝ))) ×
      MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
        (MeasureTheory.volume.restrict (Ω : Set (Fin n → ℝ)))))).1
end SobolevSpaceValue
section SobolevSpaceGrad
/-- The weak gradient `Du ∈ Lᵖ(Ω; ℝⁿ)` of `w = (u, Du) ∈ W^{1,p}(Ω)`, as an `Lᵖ` class. -/
noncomputable def SobolevSpace.grad {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    (w : SobolevSpace Ω p) :
    MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
      (MeasureTheory.volume.restrict (Ω : Set (Fin n → ℝ))) :=
  (WithLp.ofLp (w : WithLp (ENNReal.ofReal p)
    (MeasureTheory.Lp ℝ (ENNReal.ofReal p)
        (MeasureTheory.volume.restrict (Ω : Set (Fin n → ℝ))) ×
      MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
        (MeasureTheory.volume.restrict (Ω : Set (Fin n → ℝ)))))).2
end SobolevSpaceGrad
section ZeroTraceSubspace
open MeasureTheory
open scoped ContDiff
/-- `W^{1,p}_0(Ω)`: the closure in `W^{1,p}(Ω)` of the classes `(φ, Dφ)` of the functions
`φ ∈ C^∞_c(Ω)`. -/
noncomputable def zeroTraceSubspace {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    [Fact (1 ≤ p)] : Submodule ℝ (SobolevSpace Ω p) :=
  (Submodule.span ℝ {w : SobolevSpace Ω p | ∃ φ : (Fin n → ℝ) → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) ∧
    w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ ∧
    (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x i => fderiv ℝ φ x (Pi.single i 1)}).topologicalClosure
end ZeroTraceSubspace
section ProblemTestSubmodule
/-- The test space `V ⊆ W^{1,p}(Ω)`: `W^{1,p}_0(Ω)` (Dirichlet) or all of `W^{1,p}(Ω)` (Neumann). -/
noncomputable def Problem.testSubmodule {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)] :
    Submodule ℝ (SobolevSpace Ω p) :=
  match P with
  | .dirichlet => zeroTraceSubspace Ω p
  | .neumann => ⊤
end ProblemTestSubmodule
section OneSobolev
open MeasureTheory
open scoped ContDiff
/-- The element `(1, 0)` of `W^{1,p}(Ω)` for bounded `Ω`. -/
noncomputable def oneSobolev {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) :
    SobolevSpace Ω p :=
  haveI : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  ⟨WithLp.toLp (ENNReal.ofReal p)
      ((memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ)), 0), by
    intro i φ hφ hc hs
    have hd : ∀ x, DifferentiableAt ℝ φ x := fun x =>
      (hφ.differentiable (by simp)) x
    have hcont : Continuous fun x => fderiv ℝ φ x (Pi.single i 1) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hsupp : HasCompactSupport fun x => fderiv ℝ φ x (Pi.single i 1) :=
      hc.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)
    have hint : Integrable (fun x => fderiv ℝ φ x (Pi.single i 1)) :=
      hcont.integrable_of_hasCompactSupport hsupp
    have e1 : (fun x => (WithLp.ofLp (WithLp.toLp (ENNReal.ofReal p)
        ((memLp_const (p := ENNReal.ofReal p) (1 : ℝ)).toLp (fun _ => (1 : ℝ))
          (μ := volume.restrict (Ω : Set (Fin n → ℝ))), (0 : Lp (EuclideanSpace ℝ (Fin n))
            (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))))))).1 x *
          fderiv ℝ φ x (Pi.single i 1))
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => fderiv ℝ φ x (Pi.single i 1) := by
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp
        (μ := volume.restrict (Ω : Set (Fin n → ℝ))) (p := ENNReal.ofReal p)] with x hx
      exact (congrArg (· * fderiv ℝ φ x (Pi.single i 1)) hx).trans (one_mul _)
    have e2 : (fun x => (WithLp.ofLp (WithLp.toLp (ENNReal.ofReal p)
        ((memLp_const (p := ENNReal.ofReal p) (1 : ℝ)).toLp (fun _ => (1 : ℝ))
          (μ := volume.restrict (Ω : Set (Fin n → ℝ))), (0 : Lp (EuclideanSpace ℝ (Fin n))
            (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))))))).2 x i * φ x)
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun _ => (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ)))] with x hx
      exact (congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i * φ x) hx).trans (by simp)
    refine ⟨hint.restrict.congr e1.symm, (integrable_zero _ _ _).congr e2.symm, ?_⟩
    rw [integral_congr_ae e1, integral_congr_ae e2, integral_zero, neg_zero]
    have hout : ∀ x ∉ (Ω : Set (Fin n → ℝ)), fderiv ℝ φ x (Pi.single i 1) = 0 := by
      intro x hx
      have hx' : x ∉ tsupport φ := fun h => hx (hs h)
      have : fderiv ℝ φ x = 0 :=
        Function.notMem_support.mp fun h => hx' (support_fderiv_subset ℝ h)
      simp [this]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure (Fin n → ℝ))) (f := fun _ => (1 : ℝ)) (g := φ)
      (v := Pi.single i 1)
      (by simp) (by simpa using hint)
      (by simpa using hφ.continuous.integrable_of_hasCompactSupport hc)
      (fun x _ => differentiableAt_const _) (fun x _ => hd x)
    simpa using hibp⟩
end OneSobolev
section ZeroTraceSubspaceIsClosed
/-- The zero-trace space is closed in `W^{1,p}(Ω)`. -/
instance zeroTraceSubspace_isClosed {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    [Fact (1 ≤ p)] : IsClosed (zeroTraceSubspace Ω p : Set (SobolevSpace Ω p)) :=
  Submodule.isClosed_topologicalClosure _
end ZeroTraceSubspaceIsClosed
section TraceSpace
/-- The space of boundary traces of `W^{1,p}(Ω)` on a bounded Lipschitz domain, realized as
`W^{1,p}(Ω) ⧸ W^{1,p}_0(Ω)` with its quotient norm. -/
abbrev TraceSpace {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (_hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] :=
  SobolevSpace Ω p ⧸ zeroTraceSubspace Ω p
end TraceSpace
section Capacity
open MeasureTheory
/-- The Sobolev `p`-capacity of an arbitrary set `E ⊆ ℝⁿ`. -/
noncomputable def capacity {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (E : Set (Fin n → ℝ)) :
    ENNReal :=
  ⨅ (w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p)
    (_ : ∃ G : Set (Fin n → ℝ), IsOpen G ∧ E ⊆ G ∧ ∀ᵐ x ∂(volume.restrict G), 1 ≤ w.value x),
    ENNReal.ofReal (‖w‖ ^ p)
end Capacity
section IsPolar
/-- `E` is polar: its Sobolev `p`-capacity vanishes. -/
def IsPolar {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (E : Set (Fin n → ℝ)) : Prop :=
  capacity p E = 0
end IsPolar
section QuasiEverywhereOn
/-- The property `P₀` holds quasi everywhere on `S`. -/
def QuasiEverywhereOn {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (S : Set (Fin n → ℝ))
    (P₀ : (Fin n → ℝ) → Prop) : Prop :=
  IsPolar p {x | x ∈ S ∧ ¬ P₀ x}
end QuasiEverywhereOn
section IsQuasiContinuousOn
/-- `f` is quasi continuous on `S`. -/
def IsQuasiContinuousOn {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (S : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ G : Set (Fin n → ℝ), IsOpen G ∧ capacity p G < ENNReal.ofReal ε ∧
    ContinuousOn f (S \ G)
end IsQuasiContinuousOn
section IsQuasiContinuousRep
open MeasureTheory
/-- `f` is a quasi continuous representative of `w ∈ W^{1,p}(ℝⁿ)`. -/
def IsQuasiContinuousRep {n : ℕ} (p : ℝ) [Fact (1 ≤ p)]
    (w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) (f : (Fin n → ℝ) → ℝ) :
    Prop :=
  IsQuasiContinuousOn p Set.univ f ∧ f =ᵐ[volume] w.value
end IsQuasiContinuousRep
section IsQuasiRepOn
open MeasureTheory
/-- `f` is the quasi continuous representative of `w ∈ W^{1,p}(Ω)` on `𝓜 = P.carrier Ω`
(Lemma q2). -/
def IsQuasiRepOn {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (_hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (w : SobolevSpace Ω p) (f : (Fin n → ℝ) → ℝ) : Prop :=
  IsQuasiContinuousOn p (P.carrier Ω) f ∧
    f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value ∧
    ∀ (wHat : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) (F : (Fin n → ℝ) → ℝ),
      wHat.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value →
      IsQuasiContinuousRep p wHat F →
      QuasiEverywhereOn p (P.carrier Ω) (fun x => f x = F x)
end IsQuasiRepOn
section ProblemIsSmoothTest
open scoped ContDiff
/-- `φ` is a smooth test of the problem `P`: in `C^∞_c(Ω)` (Dirichlet) or in `C^∞(ℝⁿ)`
(Neumann). -/
def Problem.IsSmoothTest {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (φ : (Fin n → ℝ) → ℝ) : Prop :=
  match P with
  | .dirichlet => ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set (Fin n → ℝ))
  | .neumann => ContDiff ℝ ∞ φ
end ProblemIsSmoothTest
section IsCapacitaryDecomposition
open MeasureTheory
/-- `(μd, μp, μm)` is the capacitary decomposition `μ = μ_d + μ_c⁺ - μ_c⁻` of the finite signed
measure `μ` on `𝓜 = P.carrier Ω`. -/
def IsCapacitaryDecomposition {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (_hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (μ μd : SignedMeasure ↥(P.carrier Ω)) (μp μm : FiniteMeasure ↥(P.carrier Ω)) : Prop :=
  μ = μd + (μp : Measure ↥(P.carrier Ω)).toSignedMeasure -
      (μm : Measure ↥(P.carrier Ω)).toSignedMeasure ∧
    (∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) →
      μd.totalVariation E = 0) ∧
    (μp : Measure ↥(P.carrier Ω)) ⟂ₘ (μm : Measure ↥(P.carrier Ω)) ∧
    (∃ E : Set ↥(P.carrier Ω), MeasurableSet E ∧ IsPolar p (Subtype.val '' E) ∧
      (μp : Measure ↥(P.carrier Ω)) Eᶜ = 0) ∧
    (∃ E : Set ↥(P.carrier Ω), MeasurableSet E ∧ IsPolar p (Subtype.val '' E) ∧
      (μm : Measure ↥(P.carrier Ω)) Eᶜ = 0)
end IsCapacitaryDecomposition
section IsEnergyMeasure
open MeasureTheory
/-- `μ` is an energy measure on `𝓜 = P.carrier Ω` for the exponent `p`, with `Ω` bounded. -/
def IsEnergyMeasure {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (_hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (μ : SignedMeasure ↥(P.carrier Ω)) : Prop :=
  ∃ c : ℝ, ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
    ∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ ∧
      μ.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      |∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μ| ≤ c * ‖w‖
end IsEnergyMeasure
section IsEnergyPairing
open MeasureTheory
/-- `L ∈ V'` is the extension `⟨μ, ·⟩` of the energy measure `μ`. -/
def IsEnergyPairing {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (_hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (μ : SignedMeasure ↥(P.carrier Ω)) (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) : Prop :=
  ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
    ∃ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ ∧
      μ.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      L w = ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μ
end IsEnergyPairing
section IsStrictlyConvergent
open MeasureTheory Filter Topology
open scoped CompactlySupported
/-- Strict convergence `μs j → μ` on `𝓜 = P.carrier Ω` for a bounded open `Ω`
(Definition `defconv`). -/
def IsStrictlyConvergent {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (_hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (μs : ℕ → SignedMeasure ↥(P.carrier Ω)) (μ : SignedMeasure ↥(P.carrier Ω)) : Prop :=
  match P, μs, μ with
  | .dirichlet, μs, μ =>
      (∀ φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ),
        Tendsto (fun j => ∫ᵛ x, φ x ∂<•(μs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ))) ∧
      Tendsto (fun j => (μs j).totalVariation Set.univ) atTop (𝓝 (μ.totalVariation Set.univ))
  | .neumann, μs, μ =>
      (∀ φ : C(↥(Problem.neumann.carrier Ω), ℝ),
        Tendsto (fun j => ∫ᵛ x, φ x ∂<•(μs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ))) ∧
      Tendsto (fun j => (μs j).totalVariation Set.univ) atTop (𝓝 (μ.totalVariation Set.univ))
end IsStrictlyConvergent
section HasTruncatedTraces
open MeasureTheory
/-- (R3): `Tr T_k u = T_k g` for every `k > 0`. -/
def HasTruncatedTraces {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (u : (Fin n → ℝ) → ℝ) (g : TraceSpace Ω hΩb hΩL p) : Prop :=
  ∀ (k : ℝ) (hk : 0 < k) (G : SobolevSpace Ω p), Submodule.Quotient.mk G = g →
    ∃ w : ↥(zeroTraceSubspace Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => trunc k hk (u x) - trunc k hk (G.value x)
end HasTruncatedTraces
section SatisfiesAbsoluteRenormalizedConditions
open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
open Classical in
/-- `u` satisfies, for `(a, μ, ℒ)`, the conditions (R1), (R2), (R4), (R5) of Definition `defsol`
common to both problems. -/
def SatisfiesAbsoluteRenormalizedConditions {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (_hp : 2 < p) (_hpn : p < n)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(P.carrier Ω)) (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (u : (Fin n → ℝ) → ℝ) : Prop :=
  AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
  ∃ (G : (Fin n → ℝ) → (Fin n → ℝ)) (ut : (Fin n → ℝ) → ℝ)
    (μd : SignedMeasure ↥(P.carrier Ω)) (μp μm : FiniteMeasure ↥(P.carrier Ω)),
    IsCapacitaryDecomposition p P Ω hΩb μ μd μp μm ∧
    -- (R1)
    (∀ (s : ℝ) (hs : 1 ≤ s), s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) → MemSobolev Ω s hs u G) ∧
    (∀ (k : ℝ) (hk : 0 < k), ∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) ∧
    -- (R2)
    (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x))) ∧
    -- (R4)
    (∀ f : ℝ → ℝ, (∃ K, LipschitzWith K f) → HasCompactSupport f →
      ∀ η : SobolevSpace Ω p, MemLp η.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ v : ↥(P.testSubmodule Ω p),
        (v : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => f (u x) * η.value x) →
      ∀ ηt : (Fin n → ℝ) → ℝ, IsQuasiRepOn p P Ω hΩb hΩL η ηt →
        Integrable (fun x => dot (a x (G x)) (WithLp.ofLp ((v : SobolevSpace Ω p).grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        μd.Integrable (fun x => f (ut (x : Fin n → ℝ)) * ηt (x : Fin n → ℝ)) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (a x (G x)) (WithLp.ofLp ((v : SobolevSpace Ω p).grad x)) =
          (∫ᵛ x, f (ut (x : Fin n → ℝ)) * ηt (x : Fin n → ℝ) ∂<•μd) + ℒ v) ∧
    -- (R5), sign `+1`
    (∀ φ : ↥(P.carrier Ω) →ᵇ ℝ,
      (∀ N : ℝ, 0 < N → Integrable (fun x =>
          {y | N < u y ∧ u y < 2 * N}.indicator (fun y => dot (a y (G y)) (G y)) x *
            (if hx : x ∈ P.carrier Ω then φ ⟨x, hx⟩ else 0))
        (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
      Tendsto (fun N : ℝ => N⁻¹ * ∫ x in (Ω : Set (Fin n → ℝ)),
          {y | N < u y ∧ u y < 2 * N}.indicator (fun y => dot (a y (G y)) (G y)) x *
            (if hx : x ∈ P.carrier Ω then φ ⟨x, hx⟩ else 0))
        atTop (𝓝 (∫ y, φ y ∂(μp : Measure ↥(P.carrier Ω))))) ∧
    -- (R5), sign `-1`
    (∀ φ : ↥(P.carrier Ω) →ᵇ ℝ,
      (∀ N : ℝ, 0 < N → Integrable (fun x =>
          {y | N < -u y ∧ -u y < 2 * N}.indicator (fun y => dot (a y (G y)) (G y)) x *
            (if hx : x ∈ P.carrier Ω then φ ⟨x, hx⟩ else 0))
        (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
      Tendsto (fun N : ℝ => N⁻¹ * ∫ x in (Ω : Set (Fin n → ℝ)),
          {y | N < -u y ∧ -u y < 2 * N}.indicator (fun y => dot (a y (G y)) (G y)) x *
            (if hx : x ∈ P.carrier Ω then φ ⟨x, hx⟩ else 0))
        atTop (𝓝 (∫ y, φ y ∂(μm : Measure ↥(P.carrier Ω)))))
end SatisfiesAbsoluteRenormalizedConditions
section IsAbsoluteRenormalizedDirichletSolution
open MeasureTheory
/-- `u` is an absolute renormalized solution of the Dirichlet problem for `(a, μ, ℒ)` with
trace `g` (Definition `defsol`, (R1)–(R5)). -/
def IsAbsoluteRenormalizedDirichletSolution {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (g : TraceSpace Ω hΩb hΩL p) (u : (Fin n → ℝ) → ℝ) : Prop :=
  SatisfiesAbsoluteRenormalizedConditions Problem.dirichlet Ω hΩb hΩL p hp hpn a μ ℒ u ∧
    HasTruncatedTraces Ω hΩb hΩL p u g
end IsAbsoluteRenormalizedDirichletSolution
section IsAbsoluteRenormalizedNeumannSolution
open MeasureTheory
/-- `u` is an absolute renormalized solution of the Neumann problem for `(a, μ, ℒ)`
(Definition `defsol`, (R1), (R2), (R4), (R5)). -/
def IsAbsoluteRenormalizedNeumannSolution {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) (u : (Fin n → ℝ) → ℝ) : Prop :=
  SatisfiesAbsoluteRenormalizedConditions Problem.neumann Ω hΩb hΩL p hp hpn a μ ℒ u
end IsAbsoluteRenormalizedNeumannSolution
section SatisfiesEnergyEquation
open MeasureTheory
/-- `U` satisfies the energy equation `-div a(x, DU) = μ + ℒ` with test space `V`. -/
def SatisfiesEnergyEquation {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(P.carrier Ω)) (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (U : SobolevSpace Ω p) : Prop :=
  ∃ L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ, IsEnergyPairing P Ω hΩb hΩL p μ L ∧
    ∀ φ : ↥(P.testSubmodule Ω p),
      Integrable (fun x => dot (a x (WithLp.ofLp (U.grad x)))
          (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp (U.grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) =
        L φ + ℒ φ
end SatisfiesEnergyEquation
section IsEnergyDirichletSolution
open MeasureTheory
/-- `U` is an energy solution of the Dirichlet problem `-div a(x, DU) = μ + ℒ` with
trace `g`. -/
def IsEnergyDirichletSolution {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (g : TraceSpace Ω hΩb hΩL p) (U : SobolevSpace Ω p) : Prop :=
  SatisfiesEnergyEquation Problem.dirichlet Ω hΩb hΩL p a μ ℒ U ∧
    Submodule.Quotient.mk U = g
end IsEnergyDirichletSolution
section IsEnergyNeumannSolution
open MeasureTheory
/-- `U` is an energy solution of the Neumann problem `-div a(x, DU) = μ + ℒ`. -/
def IsEnergyNeumannSolution {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) (U : SobolevSpace Ω p) : Prop :=
  SatisfiesEnergyEquation Problem.neumann Ω hΩb hΩL p a μ ℒ U
end IsEnergyNeumannSolution
section IsDMOPRenormalizedSolution
open MeasureTheory
/-- `v` is a renormalized solution of `-div a₀(x, Dv) = μ`, `v = 0` on `∂Ω`
([DMOP, Definition 2.13]), for a field `a₀` satisfying (DMOP-structure). -/
def IsDMOPRenormalizedSolution {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (a₀ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (v : (Fin n → ℝ) → ℝ) : Prop :=
  -- (DMOP-structure)
  IsCaratheodory Ω a₀ ∧
  (∃ (ν₀ Λ₀ : ℝ) (κ₀ : (Fin n → ℝ) → ℝ), 0 < ν₀ ∧ ν₀ ≤ Λ₀ ∧
    MemLp κ₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ κ₀ x ∧
      (∀ z : Fin n → ℝ, ν₀ * len z ^ p ≤ dot (a₀ x z) z ∧
        len (a₀ x z) ≤ Λ₀ * (κ₀ x + len z ^ (p - 1))) ∧
      (∀ z₁ z₂ : Fin n → ℝ, z₁ ≠ z₂ → 0 < dot (a₀ x z₁ - a₀ x z₂) (z₁ - z₂))) ∧
  -- Definition 2.13
  AEMeasurable v (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
  ∃ (G : (Fin n → ℝ) → (Fin n → ℝ)) (μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)),
    IsCapacitaryDecomposition p Problem.dirichlet Ω hΩb μ μd μp μm ∧
    (∀ (k : ℝ) (hk : 0 < k), ∃ w ∈ zeroTraceSubspace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (v x)) ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |v x| < k}.indicator G) ∧
    (∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      MemLp (fun x => len (G x) ^ (p - 1)) (ENNReal.ofReal q)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
    ∀ w : SobolevSpace Ω p, w ∈ zeroTraceSubspace Ω p →
      MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ (k r : ℝ) (wp wm : (Fin n → ℝ) → ℝ), 0 < k → ∀ hr : (n : ℝ) < r,
        (∃ Gp, MemSobolev Ω r (by linarith) wp Gp) →
        (∃ Gm, MemSobolev Ω r (by linarith) wm Gm) →
        MemLp wp ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        MemLp wm ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        ContinuousOn wp (Ω : Set (Fin n → ℝ)) → ContinuousOn wm (Ω : Set (Fin n → ℝ)) →
        (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), k < v x → w.value x = wp x) →
        (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), v x < -k → w.value x = wm x) →
        ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL w wt →
          Integrable (fun x => dot (a₀ x (G x)) (WithLp.ofLp (w.grad x)))
            (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          μd.Integrable (fun x => wt (x : Fin n → ℝ)) ∧
          Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wp x)
            (μp : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
          Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wm x)
            (μm : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (a₀ x (G x)) (WithLp.ofLp (w.grad x)) =
            (∫ᵛ x, wt (x : Fin n → ℝ) ∂<•μd) +
              (∫ x, wp (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) -
              ∫ x, wm (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω))
end IsDMOPRenormalizedSolution
section IsLiftedSolution
open MeasureTheory
/-- `u` is a lifted solution for the data `(g, ℒ, μ)` (Definition `liftdef`). -/
def IsLiftedSolution {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (_ha : IsCaratheodory Ω a)
    (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (g : TraceSpace Ω hΩb hΩL p) (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (u : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ u₀ : SobolevSpace Ω p, Submodule.Quotient.mk u₀ = g ∧
    (∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
      Integrable (fun x => dot (a x (WithLp.ofLp (u₀.grad x)))
          (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp (u₀.grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) =
        ℒ φ) ∧
    IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn
      (fun x z => a x (WithLp.ofLp (u₀.grad x) + z) - a x (WithLp.ofLp (u₀.grad x))) μ
      (fun x => u x - u₀.value x)
end IsLiftedSolution
section IsNeumannBalanced
open MeasureTheory
/-- The balance condition `μ(closure Ω) + ℒ(1) = 0` of the Neumann problem. -/
def IsNeumannBalanced {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) : Prop :=
  μ Set.univ + ℒ ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩ = 0
end IsNeumannBalanced
section IsStrictEnergyApproximationDirichlet
open MeasureTheory Filter Topology
/-- `(μs, ℒs, gs, U)` is a strict energy approximation of the Dirichlet data `(μ, ℒ, g)`. -/
def IsStrictEnergyApproximationDirichlet {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) (g : TraceSpace Ω hΩb hΩL p)
    (μs : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (ℒs : ℕ → ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (gs : ℕ → TraceSpace Ω hΩb hΩL p) (U : ℕ → SobolevSpace Ω p) : Prop :=
  (∀ j, IsEnergyMeasure Problem.dirichlet Ω hΩb p (μs j)) ∧
    (∀ j, IsEnergyDirichletSolution Ω hΩb hΩL p a (μs j) (ℒs j) (gs j) (U j)) ∧
    IsStrictlyConvergent Problem.dirichlet Ω hΩb μs μ ∧
    Tendsto ℒs atTop (𝓝 ℒ) ∧ Tendsto gs atTop (𝓝 g)
end IsStrictEnergyApproximationDirichlet
section IsStrictEnergyApproximationNeumann
open MeasureTheory Filter Topology
/-- `(μs, ℒs, U)` is a strict energy approximation of the Neumann data `(μ, ℒ)`. -/
def IsStrictEnergyApproximationNeumann {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (μs : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒs : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (U : ℕ → SobolevSpace Ω p) : Prop :=
  (∀ j, IsEnergyMeasure Problem.neumann Ω hΩb p (μs j)) ∧
    (∀ j, IsEnergyNeumannSolution Ω hΩb hΩL p a (μs j) (ℒs j) (U j)) ∧
    IsStrictlyConvergent Problem.neumann Ω hΩb μs μ ∧
    Tendsto ℒs atTop (𝓝 ℒ) ∧
    (∀ j, IsNeumannBalanced Ω hΩb p (μs j) (ℒs j)) ∧
    (∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (U j).value x = 0)
end IsStrictEnergyApproximationNeumann
section Selects
open MeasureTheory Filter Topology
/-- The sequence `U` selects `u` in the sense of (select). -/
def Selects {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (_hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ)
    (_hp : 2 < p) (_hpn : p < n)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (U : ℕ → SobolevSpace Ω p)
    (u : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
    (∀ (s : ℝ) (hs : 1 ≤ s), s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) →
      MemSobolev Ω s hs u G ∧
      Tendsto (fun j => eLpNorm (fun x => (U j).value x - u x) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((U j).grad x) - G x) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0)) ∧
    ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      (∀ j, MemLp (fun x => a x (WithLp.ofLp ((U j).grad x))) (ENNReal.ofReal q)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
      MemLp (fun x => a x (G x)) (ENNReal.ofReal q) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Tendsto (fun j => eLpNorm (fun x => a x (WithLp.ofLp ((U j).grad x)) - a x (G x))
        (ENNReal.ofReal q) (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0)
end Selects
end PLaplace

end
