/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntPinSwitch.Costs
public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LeanPool.FPPFluctuations.Lattice.PowGain.LagSwitch
import LeanPool.FPPFluctuations.Lattice.PowGain.LagIntegral
import LeanPool.FPPFluctuations.Lattice.PowSave.Measurable
import Mathlib.MeasureTheory.Measure.Prod

/-! From the endpoint and vertical estimates to a bound on the integrated lag error. -/

public section

open CurvatureVariance CurvatureVariance.Infra.FPP Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

theorem int_pin_switch_mass_le (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1) (N : ℕ) (hn : 2 ≤ N) (t p lam H κ sep : ℝ) (i a : ℤ)
    (hκ : 0 < κ) (hp : |p| ≤ μ.val (pt2 0 1) - 4 * κ)
    (hsep : sep ≤ -(i : ℝ)) (hd : 0 < -(i : ℝ))
    (hH : H / 2 + 2 ≤ κ * -(i : ℝ))
    (hgeo : ∀ᵐ ω ∂P, ∀ y : ℤ, ∃ q : (latticeGraph 1).Walk (vtx 0 0) (vtx N y),
      IsStripWalk 0 N q ∧ q.IsPath ∧ (walkCost ω q : ℝ≥0∞) = stripTime 0 N ω (vtx 0 0) (vtx N y))
    (B : Set (Config 1))
    (hgood : ∀ ω ∉ B, IntPinCommonEndpoint μ N t p lam i 0 a ω ∧
      (μ.val (pt2 0 1) - 2 * κ) * -(i : ℝ) ≤
        (stripTime 0 N ω (vtx 0 i) (vtx 0 0)).toReal) :
    let C := intPinCompetition μ N t p lam i a
    let E := intPinSmallEvent μ N t p lam H i a ∩ intPinSmallEvent μ N t p lam H 0 a
    (volume.prod P) {s : ℝ × Config 1 | s ∈ intNomeetLagWitness C E ∧
      ¬ PowSwitch N sep s.2 C.I₁ C.I₂ C.G₁ C.G₂ C.F s.1} ≤ P B := by
  classical
  intro C E
  let T := {s : ℝ × Config 1 | s ∈ intNomeetLagWitness C E ∧
    ¬ PowSwitch N sep s.2 C.I₁ C.I₂ C.G₁ C.G₂ C.F s.1}
  let D (ω : Config 1) :=
    (famMin C.N ω C.I₁ C.G₁ C.F).toReal - (famMin C.N ω C.I₂ C.G₂ C.F).toReal
  let A := {s : ℝ × Config 1 | s.2 ∈ toMeasurable P B ∧ D s.2 + 1 < s.1 ∧ s.1 < D s.2 + 2}
  have hD : Measurable D :=
    (measurable_int_nomeet_famMin _ _ _ _).ereal_toReal.sub
      (measurable_int_nomeet_famMin _ _ _ _).ereal_toReal
  have ⟨hmA, hA⟩ : MeasurableSet A ∧ (volume.prod P) A = P (toMeasurable P B) :=
    pow_gain_band_mass (measurableSet_toMeasurable P B) hD
  have hmE : MeasurableSet E :=
    (int_pin_smallEvent_measurable _ _ _ _ _ _ _ _).inter
      (int_pin_smallEvent_measurable _ _ _ _ _ _ _ _)
  have hmT : MeasurableSet T := (measurableSet_intNomeetLagWitness C hmE).inter
    (powSave_measurableSet_switch N sep C.I₁ C.I₂ C.G₁ C.G₂ C.F).compl
  have hsub : ∀ᵐ z ∂volume.prod P, z ∈ T → z ∈ A := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun z : ℝ × Config 1 => z ∈ T → z ∈ A) ?_).mpr
    swap
    · rw [show {z | z ∈ T → z ∈ A} = Tᶜ ∪ A by
        ext z
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
        tauto]
      exact hmT.compl.union hmA
    filter_upwards [pow_gain_ae_no_ties P N i 0 p] with lag htie
    filter_upwards [htie, hgeo] with ω hω hroute hz
    obtain ⟨⟨he, hfin₁, hfin₂, hl, hu⟩, hns⟩ := hz
    by_cases hB : ω ∈ B
    · exact ⟨subset_toMeasurable P B hB, hl, hu⟩
    exfalso
    obtain ⟨hend, hv⟩ := hgood ω hB
    have hcost₁ : famMin N ω {i} (fun k => p * k) C.F = powPinCost μ N t p lam i a ω :=
      int_pin_famMin_eq μ N t p lam i a ω
    have hcost₂ : famMin N ω {0} (fun k => p * k) C.F = powPinCost μ N t p lam 0 a ω :=
      int_pin_famMin_eq μ N t p lam 0 a ω
    have hfinite1 : ((famMin N ω {i} (fun k => p * k) C.F).toReal : EReal) =
      famMin N ω {i} (fun k => p * k) C.F := hfin₁
    have hfinite2 : ((famMin N ω {0} (fun k => p * k) C.F).toReal : EReal) =
      famMin N ω {0} (fun k => p * k) C.F := hfin₂
    have hlo' := he.2.1
    have hhi' := he.1.2
    change ((-H / 4 : ℝ) : EReal) ≤ powPinCost μ N t p lam 0 a ω at hlo'
    change powPinCost μ N t p lam i a ω ≤ ((H / 4 : ℝ) : EReal) at hhi'
    rw [← hcost₂, ← hfinite2, EReal.coe_le_coe_iff] at hlo'
    rw [← hcost₁, ← hfinite1, EReal.coe_le_coe_iff] at hhi'
    change (famMin N ω {i} (fun k => p * k) C.F).toReal -
      (famMin N ω {0} (fun k => p * k) C.F).toReal + 2 > lag at hu
    have hlag : lag ≤ H / 2 + 2 := by linarith only [hu, hlo', hhi']
    obtain ⟨y, hy₁, hy₂⟩ := hend
    rw [← hcost₁] at hy₁
    rw [← hcost₂] at hy₂
    have hf (y : ℤ) : C.F y =
        -(N * slopeCost μ t) - p * ((y : ℝ) - N * t) + lam * |(y : ℝ) - a| := by
      dsimp [C, intPinCompetition, powCompetition]
      rw [mul_comm t (N : ℝ)]
    apply hns
    exact pow_gain_switch_of_common_endpoint hn ω i 0 p (μ.val (pt2 0 1)) κ
      (H / 2 + 2) lag sep C.F hκ hp (by simpa only [Int.cast_zero, zero_sub] using hsep)
      (by simpa only [Int.cast_zero, zero_sub] using hd)
      (by simpa only [Int.cast_zero, zero_sub] using hH) hlag
      (by simpa only [Int.cast_zero, zero_sub, contactDist] using hv) ⟨_, hfinite1.symm⟩ ⟨_,
        hfinite2.symm⟩
      hroute ⟨y, by rwa [hf], by rwa [hf]⟩ hω hl hu
  exact (measure_mono_ae hsub).trans_eq (hA.trans (measure_toMeasurable B))

end FPPLattice
