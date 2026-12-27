/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
/-
Downstream port of gpartin/LeanStressEnergyDerivation at fafdcd9bffcc3a0e0457168619d78bc5fb8c193c.
The MIT source notice is retained in LeanPool/C19StressEnergy.lean.
-/
module

public import LeanPool.C19Core.Extensions.CoarseGraining.EnergyBalance

/-! # First spatial moment of native C19 energy -/

@[expose] public section

namespace StressEnergy

open BigOperators LeanDirac C19Core.CoarseGraining

noncomputable section

variable {Site Edge Block : Type} [Fintype Site] [Fintype Edge] [Fintype Block]

/-- The action-derived power flowing from block `b` to block `c`.
This is a scalar interface current, not a postulated momentum tensor. -/
def interfaceCurrent (p : Partition Site Block) (q v : State Site)
    (bond : Edge → Bond Site) (b c : Block) : ℝ :=
  interfacePower (p.sites b) (p.sites c) q v bond

/-- Net outward power of a block, computed from the action's bond gradients. -/
def currentDivergence (p : Partition Site Block) (q v : State Site)
    (bond : Edge → Bond Site) (b : Block) : ℝ :=
  ∑ c, interfaceCurrent p q v bond b c

omit [Fintype Block] in
theorem interfaceCurrent_skew (p : Partition Site Block) (q v : State Site)
    (bond : Edge → Bond Site) (b c : Block) :
    interfaceCurrent p q v bond b c = -interfaceCurrent p q v bond c b := by
  exact interfacePower_swap (p.sites b) (p.sites c) q v bond

theorem currentDivergence_eq_outwardPower (p : Partition Site Block)
    (q v : State Site) (bond : Edge → Bond Site) (b : Block) :
    currentDivergence p q v bond b = outwardPower (p.sites b) q v bond := by
  exact sum_interfacePower p b q v bond

/-- No energy is created by transferring it across internal block interfaces. -/
theorem total_currentDivergence_zero (p : Partition Site Block)
    (q v : State Site) (bond : Edge → Bond Site) :
    ∑ b, currentDivergence p q v bond b = 0 := by
  let J := interfaceCurrent p q v bond
  have hskew : ∀ b c, J b c = -J c b :=
    fun b c => interfaceCurrent_skew p q v bond b c
  change (∑ b, ∑ c, J b c) = 0
  have h : (∑ b, ∑ c, J b c) = -(∑ b, ∑ c, J b c) := by
    calc
      (∑ b, ∑ c, J b c) = ∑ c, ∑ b, J b c := Finset.sum_comm
      _ = ∑ c, ∑ b, -J c b := by
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro b _
        exact hskew b c
      _ = -(∑ c, ∑ b, J c b) := by simp only [Finset.sum_neg_distrib]
  linarith

/-- First moment of exact regional energy in an observer-supplied block coordinate.
The coordinate is a readout; it is not a new field or an action term. -/
def energyMoment (coordinate : Block → ℝ) (p : Partition Site Block)
    (q v : State Site) (bond : Edge → Bond Site) : ℝ :=
  ∑ b, coordinate b * regionEnergy (p.sites b) q v bond

/-- Antisymmetry converts the weighted divergence into an oriented interface moment. -/
theorem weighted_divergence_eq_interface_moment (coordinate : Block → ℝ)
    (p : Partition Site Block) (q v : State Site) (bond : Edge → Bond Site) :
    (∑ b, coordinate b * currentDivergence p q v bond b) =
      (1 / 2 : ℝ) *
        ∑ b, ∑ c, (coordinate b - coordinate c) * interfaceCurrent p q v bond b c := by
  let J := interfaceCurrent p q v bond
  have hskew : ∀ b c, J b c = -J c b :=
    fun b c => interfaceCurrent_skew p q v bond b c
  change (∑ b, coordinate b * ∑ c, J b c) =
    (1 / 2 : ℝ) * ∑ b, ∑ c, (coordinate b - coordinate c) * J b c
  have hswap : (∑ b, ∑ c, coordinate c * J b c) =
      -(∑ b, ∑ c, coordinate b * J b c) := by
    calc
      (∑ b, ∑ c, coordinate c * J b c) =
          ∑ c, ∑ b, coordinate c * J b c := Finset.sum_comm
      _ = ∑ c, ∑ b, -(coordinate c * J c b) := by
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro b _
        rw [hskew b c]
        ring
      _ = -(∑ c, ∑ b, coordinate c * J c b) := by
        simp only [Finset.sum_neg_distrib]
  have hdecomp : (∑ b, ∑ c, (coordinate b - coordinate c) * J b c) =
      2 * (∑ b, ∑ c, coordinate b * J b c) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hswap]
    ring
  rw [hdecomp]
  simp_rw [Finset.mul_sum]
  ring_nf

/-- The action's oriented energy current in the chosen block coordinate. -/
def energyCurrent (coordinate : Block → ℝ) (p : Partition Site Block)
    (q v : State Site) (bond : Edge → Bond Site) : ℝ :=
  -(1 / 2 : ℝ) *
    ∑ b, ∑ c, (coordinate b - coordinate c) * interfaceCurrent p q v bond b c

theorem energyCurrent_eq_weighted_outward (coordinate : Block → ℝ)
    (p : Partition Site Block) (q v : State Site) (bond : Edge → Bond Site) :
    energyCurrent coordinate p q v bond =
      -(∑ b, coordinate b * outwardPower (p.sites b) q v bond) := by
  rw [show (∑ b, coordinate b * outwardPower (p.sites b) q v bond) =
      ∑ b, coordinate b * currentDivergence p q v bond b by
        apply Finset.sum_congr rfl
        intro b _
        rw [currentDivergence_eq_outwardPower]]
  rw [weighted_divergence_eq_interface_moment]
  simp only [energyCurrent]
  ring

/-- Changing the coordinate origin does not change the transported energy current. -/
theorem energyCurrent_translate (coordinate : Block → ℝ) (shift : ℝ)
    (p : Partition Site Block) (q v : State Site) (bond : Edge → Bond Site) :
    energyCurrent (fun b => coordinate b + shift) p q v bond =
      energyCurrent coordinate p q v bond := by
  simp only [energyCurrent, add_sub_add_right_eq_sub]

/-- Each of three observer coordinates gives a component of the energy current.
This is the `T⁰ᵃ` row only; no momentum-stress row is assumed. -/
def spatialEnergyCurrent (coordinate : Fin 3 → Block → ℝ)
    (p : Partition Site Block) (q v : State Site)
    (bond : Edge → Bond Site) (a : Fin 3) : ℝ :=
  energyCurrent (coordinate a) p q v bond

/-- The first spatial moment of regional energy evolves by the action-derived
interface current on the continuous-time native generator. -/
theorem energyMoment_hasDerivAt (coordinate : Block → ℝ)
    (p : Partition Site Block) (q v : State Site) (bond : Edge → Bond Site) :
    HasDerivAt
      (fun t : ℝ => energyMoment coordinate p (stateLine q v t)
        (stateLine v (LeanGauge.acceleration q bond) t) bond)
      (energyCurrent coordinate p q v bond) 0 := by
  have hregion (b : Block) := region_energy_hasDerivAt (p.sites b) q v bond
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ b, coordinate b * regionEnergy (p.sites b) (stateLine q v t)
        (stateLine v (LeanGauge.acceleration q bond) t) bond)
      (∑ b, coordinate b * (-outwardPower (p.sites b) q v bond)) 0 := by
    apply HasDerivAt.fun_sum
    intro b _
    exact (hregion b).const_mul (coordinate b)
  convert hsum using 1
  · rfl
  · rw [show (∑ b, coordinate b * (-outwardPower (p.sites b) q v bond)) =
        -(∑ b, coordinate b * currentDivergence p q v bond b) by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro b _
          rw [currentDivergence_eq_outwardPower]
          ring]
    rw [weighted_divergence_eq_interface_moment]
    simp only [energyCurrent]
    ring

theorem spatial_energy_moment_hasDerivAt (coordinate : Fin 3 → Block → ℝ)
    (p : Partition Site Block) (q v : State Site) (bond : Edge → Bond Site)
    (a : Fin 3) :
    HasDerivAt
      (fun t : ℝ => energyMoment (coordinate a) p (stateLine q v t)
        (stateLine v (LeanGauge.acceleration q bond) t) bond)
      (spatialEnergyCurrent coordinate p q v bond a) 0 := by
  exact energyMoment_hasDerivAt (coordinate a) p q v bond

end
end StressEnergy
