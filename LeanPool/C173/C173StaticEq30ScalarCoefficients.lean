/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173StaticEq30ScalarKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pointwise literal static numerator coefficients on the actual spatial
shift kernel. The scalar normalizing denominator is handled separately. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal BigOperators

namespace C173.StaticEq30

open Call38 (PairGraph Site pairStiffness)
open Call35 (staticWickNative)
open Pathwise
open RootDensity (initialBright initialDark)

/-- Physical temporal-zero harmonic reference Gibbs law. -/
def initialReference (G : PairGraph) (α κ T : ℝ) : Measure (Site → ℝ) :=
  gibbsMeasure 0 0 (pairStiffness G α κ) T

/-- Literal shifted initial kernel using the actual residual Gibbs law. -/
def scalarKernel (G : PairGraph) (α κ T : ℝ) : Kernel ℝ (Site → ℝ) :=
  initialShiftedKernel ((initialReference G α κ T).map initialDark)

/-- Unnormalized static exponential Taylor coefficient in the observed
initial scalar y. The factorial and sign are applied exactly once. -/
def numeratorJet (G : PairGraph) (α κ T y : ℝ) (n : ℕ) : ℝ :=
  (((-1 : ℝ)^n)/(n.factorial : ℝ)) *
    ∫ x, (Call36.staticQuartic T x)^n ∂scalarKernel G α κ T y

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Literal condensed scalar initial power. Use a constant path only as
an evaluation of the pointwise translated kernel, never as a different law. -/
theorem native_scalar_initial_power_eq_wick
    (G : PairGraph) {α κ T : ℝ} (hK : (pairStiffness G α κ).PosDef)
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H) (y : ℝ) (n : ℕ) :
    (∫ x, (Call36.staticQuartic T x)^n ∂scalarKernel G α κ T y) =
      staticWickNative (adjacency G) n (y/16)
        (initialCovI α κ T) (initialCovA α κ T) (initialCovJ α κ T) / (4*T)^n := by
  let Y : Call34.BrightPath H := ContinuousMap.const _ y
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) Y
  let E : StatePath Site H → Site → ℝ := fun x ↦ x (zeroDate H)
  have hμ : μ.map E = scalarKernel G α κ T y := by
    exact initial_path_pushforward_eq_scalarShift G path hH Y
  have hE : Measurable E := ContinuousMap.measurable_eval _
  have hβ : Measurable (fun x : Site → ℝ ↦ (Call36.staticQuartic T x)^n) := by
    unfold Call36.staticQuartic
    fun_prop
  rw [← hμ, integral_map hE.aemeasurable hβ.aestronglyMeasurable]
  exact native_initial_action_power_eq_wick G hK hα hκ hT path hind hH Y n

/-- The physically equivalent manuscript form of the adjacency coefficient. -/
theorem initialCovA_physical {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) :
    initialCovA α κ T = T*κ / ((α+4*κ)*(α+8*κ)) := by
  unfold initialCovA
  have hp : α+4*κ ≠ 0 := by positivity
  have hm : α+8*κ ≠ 0 := by positivity
  field_simp
  ring

/-- The extra colored-pair weight appearing at a doubled edge. -/
def doubledEdgeWeight (α κ T : ℝ) : ℝ :=
  initialCovA α κ T * initialCovJ α κ T + (1/2)*initialCovA α κ T^2

/-- Exact fourth unnormalized numerator contrast as written in Appendix D,
with the unit-time observed mean y/16 and exact powers of temperature. -/
def fourthRawContrast (α κ T y : ℝ) : ℝ :=
  let b := initialCovA α κ T
  let d := doubledEdgeWeight α κ T
  let m := y/16
  (192*(24:ℝ)^4)/(24*(4*T)^4) * (b^6*m^4+6*b^5*d*m^2+3*b^4*d^2)

variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- All lower coefficients are equal, and the physically unnormalized
fourth contrast is exactly the manuscript bracket. Both kernels retain
their own graph-specific residual Gibbs law. -/
theorem native_scalar_numerator_contrast {α κ T : ℝ}
    (hR : (pairStiffness .rook α κ).PosDef)
    (hS : (pairStiffness .shrikhande α κ).PosDef)
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (y : ℝ) :
    (∀ n < 4, numeratorJet .rook α κ T y n = numeratorJet .shrikhande α κ T y n) ∧
      numeratorJet .rook α κ T y 4 - numeratorJet .shrikhande α κ T y 4 =
        fourthRawContrast α κ T y := by
  have hNR n := native_scalar_initial_power_eq_wick .rook hR hα hκ hT R hiR hH y n
  have hNS n := native_scalar_initial_power_eq_wick .shrikhande hS hα hκ hT S hiS hH y n
  constructor
  · intro n hn
    rw [numeratorJet, numeratorJet, hNR, hNS]
    rw [show adjacency .rook = Call05.rookAdj from rfl,
      show adjacency .shrikhande = Call05.shrikhandeAdj from rfl,
      Call41.staticWickNative_lower_equal n hn]
  · rw [numeratorJet, numeratorJet, hNR, hNS]
    have he := Call41.staticWickNative_four_matching (y/16) (initialCovI α κ T)
      (initialCovA α κ T) (initialCovJ α κ T) (doubledEdgeWeight α κ T) (1/2)
      (by norm_num) rfl
    norm_num [Nat.factorial] at *
    rw [← mul_sub, ← sub_div]
    change (1/24 : ℝ) * ((_ - _) / (4*T)^4) = _
    rw [show adjacency .rook = Call05.rookAdj from rfl,
      show adjacency .shrikhande = Call05.shrikhandeAdj from rfl, he]
    simp only [fourthRawContrast, div_eq_mul_inv, _root_.mul_inv_rev]
    ring

end C173.StaticEq30
