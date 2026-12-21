/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanLorentzInvariance. -/
module

public import LeanPool.C19FreeWaveLorentz.AlignedInteraction
public import LeanPool.LatticeDiracDerivation.Core.Dynamics
public import LeanPool.LatticeDiracDerivation.Core.OrbitTools

/-! Local two-layer material pickup of the aligned component. -/

@[expose] public section

namespace LeanLorentz.Pickup
noncomputable section
open LeanEinstein.V37Substrate
open Stage1Native (c19Bond purePsiDirection)
variable {L : ℕ} [NeZero L]

/-- Periodic cubic sampling grid of side length L. -/
abbrev Grid (L : ℕ) := PeriodicCubicSite L

/-- The same two site profiles in the shared action coordinates. -/
def pack (q : State (Grid L)) : LeanDirac.State (Grid L) := ⟨q.psi, q.chi⟩

/-- Matter variation corrected by the flat action difference. -/
def weak (q : State (Grid L)) (d : Grid L → C3) :=
  Stage1Native.psiEulerLagrangeForce chi0 q (c19Bond (periodicC19Geometry L)) d -
    LeanEinstein.FlatClock.variationDelta (periodicC19Geometry L) q (purePsiDirection d)

/-- Match the Psi variations used by the crossing proof to the coordinate
force of the shared update, including both orientations of every bond. -/
theorem transfer (q : State (Grid L)) (d : Grid L → C3) :
    -LeanDirac.substratePotentialFirstVariation 19 (pack q) ⟨d, 0⟩
      (LeanDirac.c19Bond (LeanDirac.periodicC19Geometry L)) = weak q d := by
  have e : LeanEinstein.FlatClock.variationDelta (periodicC19Geometry L) q
      (purePsiDirection d) = 0 := by
    simp [LeanEinstein.FlatClock.variationDelta,LeanEinstein.chiSpatialKineticVariation,
      purePsiDirection, Stage1Native.c3RealPair, Stage1Native.c3Zero, difference,
      LeanDirac.c3RealPair, LeanDirac.c3Zero]
  rw [weak,e,sub_zero]
  simp only [LeanDirac.substratePotentialFirstVariation,Stage1Native.psiEulerLagrangeForce,
    Stage1Native.lagrangianStateFirstVariation,Stage1Native.potentialFirstVariation]
  have spring (b : LeanDirac.Bond (Grid L)) :
      LeanDirac.substrateChiSpringBondFirstVariation (pack q) ⟨d,0⟩ b = 0 := by
    simp [LeanDirac.substrateChiSpringBondFirstVariation,LeanDirac.chiBondFirstVariation,
      LeanDirac.difference,LeanDirac.c3RealPair]
  have localEq (i : Grid L) :
      LeanDirac.substrateSitePotentialFirstVariation 19 (pack q) ⟨d,0⟩ i =
        Stage1Native.sitePotentialFirstVariation chi0 q (purePsiDirection d) i := by
    simp only [LeanDirac.substrateSitePotentialFirstVariation,
      LeanDirac.substrateRadialWellFirstVariation, pack, LeanDirac.c3RealPair, Pi.zero_apply,
      star_zero, mul_zero, Complex.zero_re, Finset.sum_const_zero, add_zero, RCLike.star_def,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add, zero_add,
      Stage1Native.sitePotentialFirstVariation, Stage1Native.c3RealPair, purePsiDirection,
      Stage1Native.c3Zero, LeanDirac.c3Zero, mul_eq_mul_right_iff]
    exact Or.inl rfl
  simp only [spring,localEq,Finset.sum_const_zero,add_zero]
  rfl

/-- Real unit impulse supported at the selected lattice site. -/
def pick (x : Grid L) (i : Grid L) : ℝ := if i = x then 1 else 0

theorem coordinate (q : State (Grid L)) (x : Grid L) :
    ((LeanGauge.acceleration (pack q)
      (LeanDirac.c19Bond (LeanDirac.periodicC19Geometry L))).psi x 2).re =
      weak q (axisThreeProbe (pick x)) := by
  have e : LeanGauge.probe x 2 1 = axisThreeProbe (pick x) := by
    funext i j
    fin_cases j <;> simp [LeanGauge.probe,axisThreeProbe,pick,apply_ite Complex.ofReal]
  change -LeanDirac.substratePotentialFirstVariation 19 (pack q)
    ⟨LeanGauge.probe x 2 1,0⟩ _ = _
  rw [e,transfer]

/-- The reference direction comes from the earlier chi sample at this site. -/
def tap (p n : LeanDirac.State (Grid L)) (x : Grid L) :=
  LeanDirac.c3RealPair (n.psi x) (p.chi x)

/-- Local pickup after a single shared update of two committed layers. -/
def read (dt : ℝ) (p q : State (Grid L)) (x : Grid L) :=
  tap (pack p) (LeanGauge.advance dt
    (LeanDirac.c19Bond (LeanDirac.periodicC19Geometry L)) (pack p) (pack q)) x

/-- Crossing preparation with zero second profile. -/
def initial (u : Grid L → ℝ) := crossingState u (fun _ => 0)

private theorem responsive (dt : ℝ) (u : Grid L → ℝ)
    (q : State (Grid L)) (x : Grid L) (quiet : q.psi x 2 = 0) :
    read dt (initial u) q x = chi0 * dt ^ 2 * weak q (axisThreeProbe (pick x)) := by
  rw [← coordinate]
  simp [read,tap,LeanDirac.c3RealPair,LeanGauge.advance,initial,pack,crossingState,
    Fin.sum_univ_three,quiet,Complex.mul_re,Complex.mul_im,pow_two]
  ring

theorem pickup (dt : ℝ) (old u v : Grid L → ℝ) (x : Grid L) :
    read dt (initial old) (crossingState u v) x =
        2 * dt ^ 2 * realSiteDifference (periodicC19Geometry L) u x * v x ∧
    read dt (initial old) (orthogonalCrossingState u v) x = 0 := by
  rw [responsive _ _ _ _ rfl,responsive _ _ _ _ rfl,weak,weak,
    aligned_force_site_form,orthogonal_aligned_force_zero]
  simp [pick,mul_ite,chi0]
  ring

/-- A material pickup on the three-site torus with one localized
transverse sample. No aligned material component is seeded. -/
theorem sharp (h : ℝ) (old v : Grid 3 → ℝ) :
    read h (initial old) (crossingState (pick 0) v) 0 = 48 * h ^ 2 * v 0 ∧
    read h (initial old) (orthogonalCrossingState (pick 0) v) 0 = 0 := by
  have nb : ∀ j : C19Neighbor, periodicC19Neighbor 3 0 j ≠ 0 := by decide
  have D : realSiteDifference (periodicC19Geometry 3) (pick 0) 0 = 24 := by
    have off (j : C19Neighbor) : pick (0 : Grid 3) (periodicC19Neighbor 3 0 j) = 0 :=
      ite_eq_right (nb j)
    have center : pick (0 : Grid 3) 0 = 1 := ite_eq_left rfl
    simp only [realSiteDifference,periodicC19Geometry,off,center,sub_zero,mul_one]
    norm_num [c19Weight, LeanDirac.c19Weight, Fin.sum_univ_succ]
  rw [(pickup h old (pick 0) v 0).1,D,(pickup h old (pick 0) v 0).2]
  constructor
  · ring
  · rfl

/-- Detection is guaranteed exactly when the intervals of possible
readings do not meet. At equality their common midpoint remains possible. -/
theorem resolve (h : ℝ) (old v : Grid 3 → ℝ) (ε : ℝ) :
    let a := read h (initial old) (crossingState (pick 0) v) 0
    let b := read h (initial old) (orthogonalCrossingState (pick 0) v) 0
    (¬ ∃ y : ℝ, |y-a| ≤ ε ∧ |y-b| ≤ ε) ↔ 2*ε < 48*h^2*|v 0| := by
  dsimp only
  rw [(sharp h old v).1,(sharp h old v).2,show 48*h^2*|v 0| = |48*h^2*v 0| by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 48*h^2 by positivity)]]
  generalize 48*h^2*v 0 = x
  constructor
  · intro separate
    by_contra! bound
    apply separate
    refine ⟨x/2,?_,?_⟩ <;> rw [abs_le] <;>
      constructor <;> linarith [(abs_le.mp bound).1,(abs_le.mp bound).2]
  · rintro gap ⟨y,ya,yb⟩
    apply gap.not_ge
    rw [abs_le] at ya yb ⊢
    constructor <;> linarith

end
end LeanLorentz.Pickup
