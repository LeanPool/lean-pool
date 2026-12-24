/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
2ce82fd4a2d33f4f4d908b6f029d44d41c8ab724.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Core.Dynamics
public import LeanPool.LatticeDiracDerivation.Gauge.NativeOverlap
public import LeanPool.LatticeDiracDerivation.Gauge.C19Test

/-! # Polarized force and exact closure of the centered update -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

variable {S E : Type}

/-- The amplitude of chi is unrestricted, including zero. -/
def InPlane (s : State S) : Prop :=
  ∀ x, s.psi x 0 = 0 ∧ s.psi x 1 = 0 ∧ s.chi x 2 = 0

/-- Variations normal to the allowed component subspace. -/
def Normal (v : State S) : Prop :=
  ∀ x, v.psi x 2 = 0 ∧ v.chi x 0 = 0 ∧ v.chi x 1 = 0

variable [Fintype S] [Fintype E]

theorem normal_zero (s v : State S) (b : E → Bond S) (hs : InPlane s) (hv : Normal v) :
    substratePotentialFirstVariation 19 s v b = 0 := by
  have site (x : S) : substrateSitePotentialFirstVariation 19 s v x = 0 := by
    obtain ⟨a,c,d⟩ := hs x
    obtain ⟨f,g,h⟩ := hv x
    simp [substrateSitePotentialFirstVariation, substrateRadialWellFirstVariation,
      c3RealPair, Fin.sum_univ_succ, a,c,d,f,g,h]
  have spring (e : Bond S) : substrateChiSpringBondFirstVariation s v e = 0 := by
    simp [substrateChiSpringBondFirstVariation, chiBondDifference, chiBondFirstVariation,
      difference, c3RealPair, Fin.sum_univ_succ, (hs e.source).2.2, (hs e.target).2.2,
      (hv e.source).2.1, (hv e.target).2.1, (hv e.source).2.2, (hv e.target).2.2]
  have area0 (e : Bond S) : exteriorAreaBondFirstVariation 19 s v e = 0 := by
    obtain ⟨a,c,d⟩ := hs e.source
    obtain ⟨f,g,h⟩ := hv e.source
    obtain ⟨i,j,k⟩ := hs e.target
    obtain ⟨l,m,n⟩ := hv e.target
    simp [exteriorAreaBondFirstVariation, bondAreaDifference, bondAreaFirstVariation,
      wedgeFirstVariation, wedge, difference, c3Add, c3RealPair, Fin.sum_univ_succ,
      a,c,d,f,g,h,i,j,k,l,m,n]
  simp [substratePotentialFirstVariation, site, spring, area0]

theorem acceleration_closed (s : State S) (b : E → Bond S) (hs : InPlane s) :
    InPlane (acceleration s b) := by
  have zero (v : ℂ → State S) (hv : ∀ z, Normal (v z)) : force s b v = 0 := by
    simp [force, normal_zero s _ b hs (hv 1), normal_zero s _ b hs (hv Complex.I)]
    rfl
  intro x
  refine ⟨zero (fun z => ⟨probe x 0 z, 0⟩) ?_, zero (fun z => ⟨probe x 1 z, 0⟩) ?_,
    zero (fun z => ⟨0, probe x 2 z⟩) ?_⟩ <;> intro z y <;> simp [probe]

theorem plane_preserved (h : ℝ) (b : E → Bond S) (s : ℕ → State S)
    (start : InPlane (s 0)) (next : InPlane (s 1))
    (step : ∀ n, s (n + 2) = advance h b (s n) (s (n + 1))) (n : ℕ) : InPlane (s n) := by
  suffices ∀ k, InPlane (s k) ∧ InPlane (s (k + 1)) from (this n).1
  intro k
  induction k with
  | zero => exact ⟨start, next⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [step k]
    intro x
    obtain ⟨a,c,d⟩ := ih.1 x
    obtain ⟨f,g,l⟩ := ih.2 x
    obtain ⟨i,j,m⟩ := acceleration_closed _ b ih.2 x
    simp [advance, a,c,d,f,g,l,i,j,m]

end
end LeanGauge
