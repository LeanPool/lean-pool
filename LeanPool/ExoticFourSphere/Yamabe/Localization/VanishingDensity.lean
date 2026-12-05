/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Localization.SmallEnergyBounds

/-!
Small energy estimates imply vanishing integrals of the corresponding densities in the limit.
-/

namespace ExoticFourSphere

@[expose] public noncomputable section
namespace Yamabe.Localization.Seam.Frontier
open Filter Topology Set MeasureTheory Manifolds Monopole
open scoped Yamabe.NormedInstances

venues X E

/-- The density component with `spin`. -/
inductive DensityComponent
| spin | sd | asd

namespace DensityComponent

/-- The exponent used to form the density from the spinor or curvature component. -/
def power : DensityComponent → ℕ
  | spin => 4
  | sd | asd => 2

section
variable (a : DensityComponent) (q : Equation X) (B : Bundle X SpinGaugeGroup) (z : Configuration X)

/-- The norm of the chosen spinor, self-dual curvature, or anti-self-dual curvature component. -/
def mag (x : X) : ℝ :=
  match a with
  | spin => ‖z.v x‖
  | sd => ‖q.Fplus B z.A x‖
  | asd => ‖q.Fminus B z.A x‖

/-- Nonnegative gauge-invariant density. -/
def den (x : X) : ℝ :=
  a.mag q B z x ^ a.power

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma nonneg (x : X) : 0 ≤ a.den q B z x := by
  apply pow_nonneg
  cases a <;> exact norm_nonneg _

end

variable {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X} {L ε : ℝ} {s : Set X}

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma bound (a : DensityComponent) (h : SmallEnergyOn q B z L ε s) (K : Set X)
    (hK : IsCompact K) (hs : K ⊆ s) :
    (∫ x in K, a.den q B z x ∂q.metric.volumeMeasure) ≤ ε := by
  cases a
  · exact h.spin_int K hK hs
  · exact h.sd_int K hK hs
  · exact h.asd_int K hK hs

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma smallEnergy_of_bound (point : ∀ x ∈ s, spin.mag q B z x ≤ L)
    (h : ∀ (a : DensityComponent) K, IsCompact K → K ⊆ s →
      (∫ x in K, a.den q B z x ∂q.metric.volumeMeasure) ≤ ε) :
    SmallEnergyOn q B z L ε s :=
  ⟨point, h spin, h sd, h asd⟩

end DensityComponent

end Yamabe.Localization.Seam.Frontier

end

end ExoticFourSphere
