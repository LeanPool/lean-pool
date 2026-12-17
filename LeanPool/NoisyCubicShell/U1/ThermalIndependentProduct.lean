/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.FaceThermalTransfer
public import LeanPool.NoisyCubicShell.U1.ThermalClusterCovariance

/-! # Thermal Independent Product -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Exact finite product of heat and independently supplied clean+detector data. -/
def spinDataProduct {H G : Type*} (μ : H → ℝ) (ν : G → ℝ) (p : H × G) : ℝ :=
  μ p.1 * ν p.2

/-- Transport of a weighted sum along independent maps of the two factors. -/
theorem spinDataProduct_pullback {A A' B B' : Type*} [Fintype A] [Fintype A']
    [Fintype B] [Fintype B'] (P : A → ℝ) (P' : A' → ℝ) (Q : B → ℝ) (Q' : B' → ℝ) (r : A' → A)
    (s : B' → B) (hP : ∀ f : A → ℝ, (∑ a, P a * f a) = ∑ a', P' a' * f (r a'))
    (hQ : ∀ f : B → ℝ, (∑ b, Q b * f b) = ∑ b', Q' b' * f (s b')) (f : A × B → ℝ) :
    (∑ z, spinDataProduct P Q z * f z) =
      ∑ z', spinDataProduct P' Q' z' * f (r z'.1, s z'.2) :=
  by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [spinDataProduct, mul_assoc, ← mul_sum]
  rw [hP]
  apply sum_congr rfl
  intro a _
  rw [hQ]

theorem spinDataProduct_nonneg {H G : Type*} (μ : H → ℝ) (ν : G → ℝ) (hμ : ∀ h, 0 ≤ μ h)
    (hν : ∀ g, 0 ≤ ν g) (p : H × G) : 0 ≤ spinDataProduct μ ν p :=
  mul_nonneg (hμ _) (hν _)

theorem spinDataProduct_total {H G : Type*} [Fintype H] [Fintype G] (μ : H → ℝ) (ν : G → ℝ)
    (hμ : ∑ h, μ h = 1) (hν : ∑ g, ν g = 1) : ∑ p, spinDataProduct μ ν p = 1 :=
  by
  unfold spinDataProduct
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, hν, mul_one, hμ]

theorem spinDataProduct_event {H G : Type*} [Fintype H] [Fintype G] (μ : H → ℝ) (ν : G → ℝ)
    (E : H → G → Prop) :
    finiteEventMass (spinDataProduct μ ν) (fun p => E p.1 p.2) =
      ∑ g, ν g * finiteEventMass μ (fun h => E h g) :=
  by
  unfold finiteEventMass spinDataProduct
  rw [Fintype.sum_prod_type, sum_comm]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro h _
  by_cases he : E h g <;> simp [he, mul_comm]

/-- Average any actual decision over only the clean and detector randomness,
leaving a bounded observer of the full shell thermal vector. -/
def averagedSpinDecision {S G O : Type*} [Fintype G] (ν : G → ℝ) (read : S → G → O)
    (ground : G → Bit) (d : O → Bit) (t : S) : ℝ :=
  ∑ g, ν g * (bitSign (d (read t g)) * bitSign (ground g))

theorem abs_bitSign_eq_one (b : Bit) : |bitSign b| = 1 := by
  by_cases h : b = 0 <;> norm_num [bitSign, h]

theorem averagedSpinDecision_bound {S G O : Type*} [Fintype G] (ν : G → ℝ) (hν : ∀ g, 0 ≤ ν g)
    (ht : ∑ g, ν g = 1) (read : S → G → O) (ground : G → Bit) (d : O → Bit) (t : S) :
    |averagedSpinDecision ν read ground d t| ≤ 1 :=
  by
  unfold averagedSpinDecision
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  simp only [abs_mul, abs_of_nonneg (hν _), abs_bitSign_eq_one, mul_one, ht]

/-- The actual hidden-heat alignment gap is exactly the native thermal
covariance after independent clean/detector values are averaged out. -/
theorem spinDataProduct_alignment_covariance {H S G O : Type*} [Fintype H] [Fintype G]
    (μ : H → ℝ) (ν : G → ℝ) (shell : H → S) (read : S → G → O) (ground : G → Bit)
    (center : H → Bit) (d : O → Bit) :
    let P := spinDataProduct μ ν
    let out (p : H × G) := d (read (shell p.1) p.2)
    let c (p : H × G) := ground p.2
    thermalAlignment P out c (fun p => center p.1) -
        fExpectation μ (fun h => bitSign (center h)) * bitAlignment P out c =
      fCovariance μ (fun h => bitSign (center h))
        (fun h => averagedSpinDecision ν read ground d (shell h)) :=
  by
  dsimp only
  unfold fCovariance fExpectation thermalAlignment bitAlignment spinDataProduct
    averagedSpinDecision
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have he₁ (h : H) :
    (∑ g : G,
        μ h * ν g *
          (bitSign (center h) * (bitSign (d (read (shell h) g)) * bitSign (ground g)))) =
      μ h *
        (bitSign (center h) *
          ∑ g, ν g * (bitSign (d (read (shell h) g)) * bitSign (ground g))) :=
    by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun g _ => by ring
  have he₂ (h : H) :
    (∑ g : G, μ h * ν g * (bitSign (d (read (shell h) g)) * bitSign (ground g))) =
      μ h * (∑ g, ν g * (bitSign (d (read (shell h) g)) * bitSign (ground g))) :=
    by
    rw [mul_sum]
    exact sum_congr rfl fun g _ => by ring
  simp only [he₁, he₂]

end
end U1.OpenFace
