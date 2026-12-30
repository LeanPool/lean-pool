/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.Busemann.Geometry.DenseDifferentiabilityTilts
import LeanPool.LPPCommonDirection.Busemann.Geometry.DirectionCoordinates
import LeanPool.LPPCommonDirection.Busemann.Geometry.ExtremeCoordinateTilts
import LeanPool.LPPCommonDirection.Busemann.Geometry.ExtremeTiltContinuity
import LeanPool.LPPCommonDirection.Busemann.Geometry.StrictSupportFaceSeparation
import LeanPool.LPPCommonDirection.Busemann.Geometry.SupportOrder
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Order.LeftRight
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ShapeSupport

/-!
# Continuity and order of direction tilts

Differentiability identifies both extreme supporting tilts with the negative gradient.
Supporting-plane comparisons then give continuity and southeast order, with strict inequalities
for distinct tilts. This supports Lemma 3.2(a) of *Geodesics with a common direction in the
planar corner growth model*.
-/

@[expose] public section

open Filter MeasureTheory LPPDifferentiability LPPStatements LPP.Busemann
open scoped NNReal Topology

namespace LPP.NoThreeGeodesics

private theorem directionTilt_support_extreme
    (g : DifferentiableShape)
    (hconc : ∀ (x y : Quadrant) (a b : ℝ≥0), a + b = 1 →
      (a : ℝ) * g.val x + (b : ℝ) * g.val y ≤ g.val (a • x + b • y))
    (hhom : ∀ (c : ℝ≥0) (z : Quadrant), g.val (c • z) = (c : ℝ) * g.val z)
    (ξ : Direction) :
    SupportsAt g.val ξ (directionTilt g ξ) ∧
      ∀ k : SupportTilt g.val, SupportsAt g.val ξ k.val →
        (directionTilt g ξ).1 ≤ k.val.1 ∧ k.val.1 ≤ (directionTilt g ξ).1 := by
  let a : ℝ := (ξ.val.1 : ℝ)
  let U1 : ℝ → ℝ := fun t => quadrantExtension g.val (a + t, 1 - a)
  let U2 : ℝ → ℝ := fun t => quadrantExtension g.val (a, 1 - a + t)
  let hleft : ℝ × ℝ :=
    (-derivWithin U1 (Set.Iio 0) 0, -derivWithin U2 (Set.Ioi 0) 0)
  let hright : ℝ × ℝ :=
    (-derivWithin U1 (Set.Ioi 0) 0, -derivWithin U2 (Set.Iio 0) 0)
  -- Identify the one-sided supporting pairs with the full gradient.
  have hext := coordinate_extreme_tilts_support_and_order g.val hconc hhom ξ
  have hleftSupport : SupportsAt g.val ξ hleft := hext.1
  have hrightSupport : SupportsAt g.val ξ hright := hext.2.1
  have hbounds := hext.2.2
  have hleftEq : hleft = directionTilt g ξ := by
    simpa only [Subtype.coe_mk] using
      support_tilt_eq_directionTilt g hconc hhom ξ
        ⟨hleft, ⟨ξ, hleftSupport⟩⟩ hleftSupport
  have hrightEq : hright = directionTilt g ξ := by
    simpa only [Subtype.coe_mk] using
      support_tilt_eq_directionTilt g hconc hhom ξ
        ⟨hright, ⟨ξ, hrightSupport⟩⟩ hrightSupport
  refine ⟨?_, ?_⟩
  · rw [← hleftEq]
    exact hleftSupport
  · intro k hk
    have hpair := hbounds k.val hk
    have hleftBound : hleft.1 ≤ k.val.1 := by
      simpa only [a, U1, U2, hleft] using hpair.1
    have hrightBound : k.val.1 ≤ hright.1 := by
      simpa only [a, U1, U2, hright] using hpair.2
    exact ⟨by rw [← hleftEq]; exact hleftBound,
      by rw [← hrightEq]; exact hrightBound⟩

private theorem directionTilt_continuous_of_supports
    (g : DifferentiableShape) (hgcont : Continuous g.val)
    (hconc : ∀ (x y : Quadrant) (a b : ℝ≥0), a + b = 1 →
      (a : ℝ) * g.val x + (b : ℝ) * g.val y ≤ g.val (a • x + b • y))
    (hhom : ∀ (c : ℝ≥0) (z : Quadrant), g.val (c • z) = (c : ℝ) * g.val z) :
    Continuous (directionTilt g) := by
  let H : Direction → SupportTilt g.val := fun ξ =>
    ⟨directionTilt g ξ, ⟨ξ, (directionTilt_support_extreme g hconc hhom ξ).1⟩⟩
  have hExtreme : ∀ ξ : Direction,
      SupportsAt g.val ξ (H ξ).val ∧ SupportsAt g.val ξ (H ξ).val ∧
        ∀ k : SupportTilt g.val, SupportsAt g.val ξ k.val →
          (H ξ).val.1 ≤ k.val.1 ∧ k.val.1 ≤ (H ξ).val.1 := by
    intro ξ
    have hs := directionTilt_support_extreme g hconc hhom ξ
    exact ⟨hs.1, hs.1, by
      intro k hk
      simpa only [H, Subtype.coe_mk] using hs.2 k hk⟩
  let e := LPP.Busemann.directionCoordinateHomeomorph
  let F : Set.Ioo (0 : ℝ) 1 → ℝ × ℝ := fun t => directionTilt g (e.symm t)
  -- Convert sided support convergence on the interval into continuity.
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro t
    rw [continuousAt_iff_continuous_left_right]
    constructor
    · rw [ContinuousWithinAt]
      apply tendsto_iff_seq_tendsto.mpr
      intro u hu
      have huWithin := tendsto_nhdsWithin_iff.mp hu
      let u' : ℕ → Set.Ioo (0 : ℝ) 1 := fun n =>
        if hn : u n ∈ Set.Iic t then u n else t
      have huEq : u' =ᶠ[atTop] u := by
        filter_upwards [huWithin.2] with n hn
        dsimp only [u']
        split_ifs with h
        · rfl
        · exact False.elim (h hn)
      have hu' : Tendsto u' atTop (𝓝 t) := Tendsto.congr' huEq.symm huWithin.1
      have huSide (n : ℕ) : u' n ≤ t := by
        dsimp only [u']
        split_ifs with h
        · exact h
        · exact le_rfl
      have hcoord (s : Set.Ioo (0 : ℝ) 1) :
          ((e.symm s).val.1 : ℝ) = s.val := by
        exact congrArg Subtype.val (e.apply_symm_apply s)
      have hξlim : Tendsto (fun n => e.symm (u' n)) atTop (𝓝 (e.symm t)) :=
        e.symm.continuous.tendsto t |>.comp hu'
      have hside (n : ℕ) : ((e.symm (u' n)).val.1 : ℝ) ≤
          ((e.symm t).val.1 : ℝ) := by
        rw [hcoord, hcoord]
        exact_mod_cast huSide n
      have htilt := extreme_left_tilt_tendsto_of_tendsto_from_left
        g.val hgcont hconc hhom H H hExtreme (e.symm t)
        (fun n => e.symm (u' n)) hside hξlim
      have hval : Tendsto
          (fun n => ((H (e.symm (u' n))).val)) atTop
          (𝓝 ((H (e.symm t)).val)) :=
        continuous_subtypeVal.tendsto (H (e.symm t)) |>.comp htilt
      have hF' : Tendsto (fun n => F (u' n)) atTop (𝓝 (F t)) := by
        simpa only [F, H, Subtype.coe_mk] using hval
      change Tendsto (fun n => F (u n)) atTop (𝓝 (F t))
      exact Tendsto.congr' (huEq.mono fun n hn => congrArg F hn) hF'
    · rw [ContinuousWithinAt]
      apply tendsto_iff_seq_tendsto.mpr
      intro u hu
      have huWithin := tendsto_nhdsWithin_iff.mp hu
      let u' : ℕ → Set.Ioo (0 : ℝ) 1 := fun n =>
        if hn : u n ∈ Set.Ici t then u n else t
      have huEq : u' =ᶠ[atTop] u := by
        filter_upwards [huWithin.2] with n hn
        dsimp only [u']
        split_ifs with h
        · rfl
        · exact False.elim (h hn)
      have hu' : Tendsto u' atTop (𝓝 t) := Tendsto.congr' huEq.symm huWithin.1
      have huSide (n : ℕ) : t ≤ u' n := by
        dsimp only [u']
        split_ifs with h
        · exact h
        · exact le_rfl
      have hcoord (s : Set.Ioo (0 : ℝ) 1) :
          ((e.symm s).val.1 : ℝ) = s.val := by
        exact congrArg Subtype.val (e.apply_symm_apply s)
      have hξlim : Tendsto (fun n => e.symm (u' n)) atTop (𝓝 (e.symm t)) :=
        e.symm.continuous.tendsto t |>.comp hu'
      have hside (n : ℕ) : ((e.symm t).val.1 : ℝ) ≤
          ((e.symm (u' n)).val.1 : ℝ) := by
        rw [hcoord, hcoord]
        exact_mod_cast huSide n
      have htilt := extreme_right_tilt_tendsto_of_tendsto_from_right
        g.val hgcont hconc hhom H H hExtreme (e.symm t)
        (fun n => e.symm (u' n)) hside hξlim
      have hval : Tendsto
          (fun n => ((H (e.symm (u' n))).val)) atTop
          (𝓝 ((H (e.symm t)).val)) :=
        continuous_subtypeVal.tendsto (H (e.symm t)) |>.comp htilt
      have hF' : Tendsto (fun n => F (u' n)) atTop (𝓝 (F t)) := by
        simpa only [F, H, Subtype.coe_mk] using hval
      change Tendsto (fun n => F (u n)) atTop (𝓝 (F t))
      exact Tendsto.congr' (huEq.mono fun n hn => congrArg F hn) hF'
  have hcomp : Continuous (fun ξ : Direction => F (e ξ)) := hF.comp e.continuous
  have hcompEq : (fun ξ : Direction => F (e ξ)) = directionTilt g := by
    funext ξ
    change directionTilt g (e.symm (e ξ)) = directionTilt g ξ
    exact congrArg (directionTilt g) (e.symm_apply_apply ξ)
  rw [← hcompEq]
  exact hcomp

/-- The direction tilt is continuous and ordered as in Lemma 3.2(a). -/
theorem Proof.directionTilt_continuous_and_ordered
    (μ : Measure ℝ)
    (_hμ : NotAPointMass μ)
    (_hneg : HasNegativePartMomentAbove μ 2)
    (_hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val) :
    Continuous (directionTilt g) ∧
      (∀ ξ ζ : Direction, ξ.val.1 ≤ ζ.val.1 →
        (directionTilt g ξ).1 ≤ (directionTilt g ζ).1 ∧
          (directionTilt g ζ).2 ≤ (directionTilt g ξ).2) ∧
      (∀ ξ ζ : Direction,
        (directionTilt g ξ).1 ≤ (directionTilt g ζ).1 →
        (directionTilt g ζ).2 ≤ (directionTilt g ξ).2 →
        directionTilt g ξ ≠ directionTilt g ζ →
        (directionTilt g ξ).1 < (directionTilt g ζ).1 ∧
          (directionTilt g ζ).2 < (directionTilt g ξ).2) := by
  rcases hShape with ⟨hgcont, hhom, hconc, _⟩
  -- Differentiability collapses the two extreme supports to the tilt.
  have hcontinuous := directionTilt_continuous_of_supports g hgcont hconc hhom
  let H : Direction → SupportTilt g.val := fun ξ =>
    ⟨directionTilt g ξ, ⟨ξ, (directionTilt_support_extreme g hconc hhom ξ).1⟩⟩
  refine ⟨hcontinuous, ?_, ?_⟩
  -- Order the first coordinates using the support comparison.
  · intro ξ ζ hξζ
    by_cases hlt : (ξ.val.1 : ℝ) < (ζ.val.1 : ℝ)
    · have hfirst := support_first_coord_le_of_direction_lt
        g.val hhom ξ ζ (H ξ) (H ζ) hlt
        (directionTilt_support_extreme g hconc hhom ξ).1
        (directionTilt_support_extreme g hconc hhom ζ).1
      have hsecond : (directionTilt g ζ).2 ≤ (directionTilt g ξ).2 := by
        rcases eq_or_lt_of_le (by simpa only [H, Subtype.coe_mk] using hfirst) with heq | hstrict
        · have hEq := (supportTilt_coordinate_order g.val hhom (H ξ) (H ζ)).2 heq
          have hval : directionTilt g ξ = directionTilt g ζ := by
            change (H ξ).val = (H ζ).val
            exact congrArg Subtype.val hEq
          rw [hval]
        · exact le_of_lt ((supportTilt_coordinate_order g.val hhom (H ξ) (H ζ)).1 hstrict).1
      exact ⟨by simpa only [H, Subtype.coe_mk] using hfirst, hsecond⟩
    · have heq : (ξ.val.1 : ℝ) = (ζ.val.1 : ℝ) := le_antisymm hξζ (le_of_not_gt hlt)
      have hdir : ξ = ζ := LPP.Busemann.interiorDirection_eq_of_first_coordinate heq
      subst ζ
      exact ⟨le_rfl, le_rfl⟩
  -- A distinct pair cannot have equality in either coordinate.
  · intro ξ ζ hfirst hsecond hne
    have hfirst' : (H ξ).val.1 ≤ (H ζ).val.1 := by
      simpa only [H, Subtype.coe_mk] using hfirst
    have hfirstNe : (H ξ).val.1 ≠ (H ζ).val.1 := by
      intro heq
      have hEq := (supportTilt_coordinate_order g.val hhom (H ξ) (H ζ)).2 heq
      apply hne
      exact congrArg Subtype.val hEq
    have hfirstStrict := lt_of_le_of_ne hfirst' hfirstNe
    have hsecond' : (H ζ).val.2 ≤ (H ξ).val.2 := by
      simpa only [H, Subtype.coe_mk] using hsecond
    have hsecondNe : (H ζ).val.2 ≠ (H ξ).val.2 := by
      intro heq
      rcases lt_or_eq_of_le hfirst' with hstrict | heqFirst
      · exact (ne_of_lt ((supportTilt_coordinate_order g.val hhom (H ξ) (H ζ)).1 hstrict).1) heq
      · have hEq := (supportTilt_coordinate_order g.val hhom (H ξ) (H ζ)).2 heqFirst
        apply hne
        exact congrArg Subtype.val hEq
    have hsecondStrict := lt_of_le_of_ne hsecond' hsecondNe
    exact ⟨by simpa only [H, Subtype.coe_mk] using hfirstStrict,
      by simpa only [H, Subtype.coe_mk] using hsecondStrict⟩

end LPP.NoThreeGeodesics
