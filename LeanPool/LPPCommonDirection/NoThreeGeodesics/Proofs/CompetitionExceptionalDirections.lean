/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import Mathlib.Tactic
import LeanPool.LPPCommonDirection.Busemann.Geometry.GeodesicCocycleConfinement
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.SignedCocyclePaths
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionIndexedProcess
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionDirectionSeparation
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionTiltProperties
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceIntervalSeparation
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessOrderEvent
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.SelectedRayGeometry
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionThreshold
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionInitialSplit
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionInterfaceLimit
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.RecoveringPathOrder
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ShapeSupport
import LeanPool.LPPCommonDirection.Busemann.Geometry.DirectionCoordinates

/-!
# Exceptional directions of the competition interface

Directions with more than one geodesic form a countably infinite set. Each occurs as a
competition direction at a descendant root; separated face brackets produce infinitely many such
directions. This supports Remark 4.4(3) of *Geodesics with a common direction in the planar
corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter Set
open LPPDifferentiability LPPStatements LPP.Busemann
open LPP.GeodesicGeometry
open scoped NNReal Topology LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

private theorem signedCocyclePath_next
    (B : LatticeField) (tieEast : Bool) (u : Lattice) (k : ℕ) :
    GeodesicGeometry.signedCocyclePath B tieEast u (k + 1) =
      GeodesicGeometry.signedCocycleSuccessor B tieEast
        (GeodesicGeometry.signedCocyclePath B tieEast u k) := by
  rw [GeodesicGeometry.signedCocyclePath_eq_iterate,
    GeodesicGeometry.signedCocyclePath_eq_iterate]
  exact Function.iterate_succ_apply' _ _ _

private theorem threshold_rays_bracketed
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (ω : WeightEnvironment) (hω : ω ∈ P.event)
    (hWithin : ∀ ξ : Direction, cocycleSoutheastLE (P.minus ξ ω) (P.plus ξ ω))
    (hCross : ∀ ξ ζ : Direction, (ξ.1.1 : ℝ) < (ζ.1.1 : ℝ) →
      cocycleSoutheastLE (P.plus ξ ω) (P.minus ζ ω))
    (u : Lattice) (a d b : Direction)
    (hClo : (a.1.1 : ℝ) ≤ d.1.1) (hCupper : (d.1.1 : ℝ) ≤ b.1.1) :
    let γa := GeodesicGeometry.signedCocyclePath (P.minus a ω) false u
    let γb := GeodesicGeometry.signedCocyclePath (P.plus b ω) true u
    let γcMinus := GeodesicGeometry.signedCocyclePath (P.minus d ω) false u
    let γcPlus := GeodesicGeometry.signedCocyclePath (P.plus d ω) true u
    (∀ n, (γa n).1 ≤ (γcMinus n).1) ∧ (∀ n, (γcMinus n).1 ≤ (γb n).1) ∧
      (∀ n, (γa n).1 ≤ (γcPlus n).1) ∧ (∀ n, (γcPlus n).1 ≤ (γb n).1) := by
  intro γa γb γcMinus γcPlus
  have hLawsA := P.cocycles_on_event ω hω a
  have hLawsB := P.cocycles_on_event ω hω b
  have hLawsC := P.cocycles_on_event ω hω d
  -- Cocycle order squeezes each threshold path between the bracket paths.
  have hLowerMinus (n : ℕ) : (γa n).1 ≤ (γcMinus n).1 := by
    by_cases hac : a = d
    · simp [γa, γcMinus, hac]
    · have hlt : (a.1.1 : ℝ) < (d.1.1 : ℝ) := by
        apply lt_of_le_of_ne hClo
        intro h
        exact hac (interiorDirection_eq_of_first_coordinate h)
      exact recovering_signedCocyclePath_fst_le ω (P.minus a ω) (P.minus d ω)
          (P.cocycles_on_event ω hω a).2.1
          (P.cocycles_on_event ω hω d).2.1 (cocycleSoutheastLE_trans (hWithin a) (hCross a
            d hlt)) false u n
  have hUpperMinus (n : ℕ) : (γcMinus n).1 ≤ (γb n).1 := by
    by_cases hcb : d = b
    · calc
        (γcMinus n).1 ≤
            (GeodesicGeometry.signedCocyclePath (P.plus d ω) false u n).1 :=
          recovering_signedCocyclePath_fst_le ω (P.minus d ω) (P.plus d ω)
            (P.cocycles_on_event ω hω d).2.1
            (P.cocycles_on_event ω hω d).2.2.2 (hWithin d) false u n
        _ ≤ (γcPlus n).1 :=
          signedCocyclePath_north_le_east ω (P.plus d ω)
            hLawsC.2.2.1 hLawsC.2.2.2 u n
        _ = (γb n).1 := by simp [γb, γcPlus, hcb]
    · have hlt : (d.1.1 : ℝ) < (b.1.1 : ℝ) := by
        apply lt_of_le_of_ne hCupper
        intro h
        exact hcb (interiorDirection_eq_of_first_coordinate h)
      calc
        (γcMinus n).1 ≤
            (GeodesicGeometry.signedCocyclePath (P.plus d ω) false u n).1 :=
          recovering_signedCocyclePath_fst_le ω (P.minus d ω) (P.plus d ω)
            (P.cocycles_on_event ω hω d).2.1
            (P.cocycles_on_event ω hω d).2.2.2 (hWithin d) false u n
        _ ≤ (GeodesicGeometry.signedCocyclePath (P.minus b ω) false u n).1 :=
          recovering_signedCocyclePath_fst_le ω (P.plus d ω) (P.minus b ω)
            (P.cocycles_on_event ω hω d).2.2.2
            (P.cocycles_on_event ω hω b).2.1 (hCross d b hlt) false u n
        _ ≤ (γb n).1 := by
          calc
            _ ≤ (GeodesicGeometry.signedCocyclePath (P.minus b ω) true u n).1 :=
              signedCocyclePath_north_le_east ω (P.minus b ω)
                hLawsB.1 hLawsB.2.1 u n
            _ ≤ (γb n).1 :=
              recovering_signedCocyclePath_fst_le ω (P.minus b ω) (P.plus b ω)
                (P.cocycles_on_event ω hω b).2.1
                (P.cocycles_on_event ω hω b).2.2.2 (hWithin b) true u n
  have hLowerPlus (n : ℕ) : (γa n).1 ≤ (γcPlus n).1 := by
    by_cases hac : a = d
    · calc
        (γa n).1 ≤ (GeodesicGeometry.signedCocyclePath
            (P.minus d ω) true u n).1 := by
          simpa [γa, hac] using
            signedCocyclePath_north_le_east ω (P.minus d ω)
              hLawsC.1 hLawsC.2.1 u n
        _ ≤ (γcPlus n).1 :=
          recovering_signedCocyclePath_fst_le ω (P.minus d ω) (P.plus d ω)
            (P.cocycles_on_event ω hω d).2.1
            (P.cocycles_on_event ω hω d).2.2.2 (hWithin d) true u n
    · have hlt : (a.1.1 : ℝ) < (d.1.1 : ℝ) := by
        apply lt_of_le_of_ne hClo
        intro h
        exact hac (interiorDirection_eq_of_first_coordinate h)
      calc
        (γa n).1 ≤
            (GeodesicGeometry.signedCocyclePath (P.minus a ω) true u n).1 :=
          signedCocyclePath_north_le_east ω (P.minus a ω)
            hLawsA.1 hLawsA.2.1 u n
        _ ≤ (GeodesicGeometry.signedCocyclePath (P.plus a ω) true u n).1 :=
          recovering_signedCocyclePath_fst_le ω (P.minus a ω) (P.plus a ω)
            (P.cocycles_on_event ω hω a).2.1
            (P.cocycles_on_event ω hω a).2.2.2 (hWithin a) true u n
        _ ≤ (GeodesicGeometry.signedCocyclePath (P.minus d ω) true u n).1 :=
          recovering_signedCocyclePath_fst_le ω (P.plus a ω) (P.minus d ω)
            (P.cocycles_on_event ω hω a).2.2.2
            (P.cocycles_on_event ω hω d).2.1 (hCross a d hlt) true u n
        _ ≤ (γcPlus n).1 :=
          recovering_signedCocyclePath_fst_le ω (P.minus d ω) (P.plus d ω)
            (P.cocycles_on_event ω hω d).2.1
            (P.cocycles_on_event ω hω d).2.2.2 (hWithin d) true u n
  have hUpperPlus (n : ℕ) : (γcPlus n).1 ≤ (γb n).1 := by
    by_cases hcb : d = b
    · simp [γb, γcPlus, hcb]
    · have hlt : (d.1.1 : ℝ) < (b.1.1 : ℝ) := by
        apply lt_of_le_of_ne hCupper
        intro h
        exact hcb (interiorDirection_eq_of_first_coordinate h)
      calc
        (γcPlus n).1 ≤ (GeodesicGeometry.signedCocyclePath
            (P.minus b ω) true u n).1 :=
          recovering_signedCocyclePath_fst_le ω (P.plus d ω) (P.minus b ω)
            (P.cocycles_on_event ω hω d).2.2.2
            (P.cocycles_on_event ω hω b).2.1 (hCross d b hlt) true u n
        _ ≤ (γb n).1 :=
          recovering_signedCocyclePath_fst_le ω (P.minus b ω) (P.plus b ω)
            (P.cocycles_on_event ω hω b).2.1
            (P.cocycles_on_event ω hω b).2.2.2 (hWithin b) true u n
  -- The horizontal squeeze and common level identify both paths at the split vertex.
  exact ⟨hLowerMinus, hUpperMinus, hLowerPlus, hUpperPlus⟩

private theorem competition_bracket_multiple
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : DifferentiableShape)
    (P : DirectionIndexedBusemannProcess μ g)
    (ω : WeightEnvironment) (hω : ω ∈ P.event)
    (c : Lattice → Direction)
    (hc : ∀ y : Lattice,
      𝒰[g, c y] = {c y} ∧
      (∀ (ζ : Direction) (plus : Bool), ζ.1.1 < (c y).1.1 →
        branchField P ζ plus ω (y + e₁) (y + e₂) < 0) ∧
      (∀ (ζ : Direction) (plus : Bool), (c y).1.1 < ζ.1.1 →
        0 < branchField P ζ plus ω (y + e₁) (y + e₂)) ∧
      P.minus (c y) ω (y + e₁) (y + e₂) ≤ 0 ∧
      0 ≤ P.plus (c y) ω (y + e₁) (y + e₂))
    (hWithin : ∀ ξ : Direction,
      cocycleSoutheastLE (P.minus ξ ω) (P.plus ξ ω))
    (hCross : ∀ ξ ζ : Direction, (ξ.1.1 : ℝ) < (ζ.1.1 : ℝ) →
      cocycleSoutheastLE (P.plus ξ ω) (P.minus ζ ω))
    (hSelected : ∀ (ξ : Direction) (u : Lattice),
      (IsSemiInfiniteGeodesic ω u
          (selectedCocycleGeodesic (branchField P ξ false ω) false u) ∧
        IsFaceDirected g ξ
          (selectedCocycleGeodesic (branchField P ξ false ω) false u)) ∧
      (IsSemiInfiniteGeodesic ω u
          (selectedCocycleGeodesic (branchField P ξ true ω) true u) ∧
        IsFaceDirected g ξ
          (selectedCocycleGeodesic (branchField P ξ true ω) true u)))
    (left right : Direction → Direction)
    (hInterval : ∀ ξ : Direction,
      𝒰[g, ξ] = {η | (left ξ).1.1 ≤ η.1.1 ∧ η.1.1 ≤ (right ξ).1.1})
    (u : Lattice) (a b : Direction)
    (hab : (a.1.1 : ℝ) < (b.1.1 : ℝ))
    (hsep : (right a).1.1 < (left b).1.1) :
    ∃ z, c z ∈ multipleGeodesicDirections ω g u ∧
      (a.1.1 : ℝ) ≤ (c z).1.1 ∧ (c z).1.1 ≤ (b.1.1 : ℝ) := by
  let γa : ℕ → Lattice := GeodesicGeometry.signedCocyclePath
    (P.minus a ω) false u
  let γb : ℕ → Lattice := GeodesicGeometry.signedCocyclePath
    (P.plus b ω) true u
  have hA : IsSemiInfiniteGeodesic ω u γa ∧ IsFaceDirected g a γa := by
    simpa [γa, selectedCocycleGeodesic, branchField, busemannMinus] using
      (hSelected a u).1
  have hB : IsSemiInfiniteGeodesic ω u γb ∧ IsFaceDirected g b γb := by
    simpa [γb, selectedCocycleGeodesic, branchField, busemannPlus] using
      (hSelected b u).2
  have hLawsA := P.cocycles_on_event ω hω a
  have hLawsB := P.cocycles_on_event ω hω b
  have hEndpointOrder : ∀ n, (γa n).1 ≤ (γb n).1 := by
    intro n
    calc
      (γa n).1 ≤ (GeodesicGeometry.signedCocyclePath
          (P.minus a ω) true u n).1 :=
        signedCocyclePath_north_le_east ω (P.minus a ω)
          hLawsA.1 hLawsA.2.1 u n
      _ ≤ (GeodesicGeometry.signedCocyclePath
          (P.plus a ω) true u n).1 :=
        recovering_signedCocyclePath_fst_le ω (P.minus a ω) (P.plus a ω)
          (P.cocycles_on_event ω hω a).2.1
          (P.cocycles_on_event ω hω a).2.2.2 (hWithin a) true u n
      _ ≤ (GeodesicGeometry.signedCocyclePath
          (P.minus b ω) true u n).1 :=
        recovering_signedCocyclePath_fst_le ω (P.plus a ω) (P.minus b ω)
          (P.cocycles_on_event ω hω a).2.2.2
          (P.cocycles_on_event ω hω b).2.1 (hCross a b hab) true u n
      _ ≤ (γb n).1 :=
        recovering_signedCocyclePath_fst_le ω (P.minus b ω) (P.plus b ω)
          (P.cocycles_on_event ω hω b).2.1
          (P.cocycles_on_event ω hω b).2.2.2 (hWithin b) true u n
  -- Strictly separated faces make the bracket rays split at their first divergence.
  have hDistinct : γa ≠ γb :=
    different_face_rays_ne g left right hInterval
      a b u γa γb hA.1.1 hA.1.2.1 hA.2 hB.1.1 hB.1.2.1 hB.2 hsep
  obtain ⟨k, hSame, hNorth, hEast, _hPrefix⟩ :=
    first_split_of_ordered_rays u γa γb hA.1.1 hA.1.2.1 hB.1.1 hB.1.2.1
      hDistinct hEndpointOrder
  let z := γa k
  have hBAtZ : γb k = z := hSame.symm
  have hThreshold := hc z
  rcases hThreshold with ⟨_hSingleton, hBelow, hAbove, _hMinusSign, _hPlusSign⟩
  have hDiagA : P.minus a ω (z + e₁) (z + e₂) ≤ 0 := by
    have hstep : GeodesicGeometry.signedCocyclePath (P.minus a ω) false z 1 =
        z + e₂ := by
      calc
        GeodesicGeometry.signedCocyclePath (P.minus a ω) false z 1 =
            GeodesicGeometry.signedCocycleSuccessor (P.minus a ω) false z :=
          signedCocyclePath_one (P.minus a ω) false z
        _ = z + e₂ := by
          have hnext := signedCocyclePath_next (P.minus a ω) false u k
          have hvalue : GeodesicGeometry.signedCocyclePath
              (P.minus a ω) false u (k + 1) = z + e₂ := by
            simpa [γa, z, Nat.add_comm] using hNorth
          rw [hnext] at hvalue
          change GeodesicGeometry.signedCocycleSuccessor
            (P.minus a ω) false z = z + e₂ at hvalue
          exact hvalue
    exact diagonal_nonpos_of_signedCocyclePath_north (P.minus a ω) hLawsA.1 z hstep
  have hDiagB : 0 ≤ P.plus b ω (z + e₁) (z + e₂) := by
    have hstep : GeodesicGeometry.signedCocyclePath (P.plus b ω) true z 1 =
        z + e₁ := by
      calc
        GeodesicGeometry.signedCocyclePath (P.plus b ω) true z 1 =
            GeodesicGeometry.signedCocycleSuccessor (P.plus b ω) true z :=
          signedCocyclePath_one (P.plus b ω) true z
        _ = z + e₁ := by
          have hnext := signedCocyclePath_next (P.plus b ω) true u k
          have hvalue : GeodesicGeometry.signedCocyclePath
              (P.plus b ω) true u (k + 1) = z + e₁ := by
            simpa [γb, z, hBAtZ, Nat.add_comm] using hEast
          rw [hnext] at hvalue
          have hroot : GeodesicGeometry.signedCocyclePath
              (P.plus b ω) true u k = z := by
            simpa [γb] using hBAtZ
          rw [hroot] at hvalue
          exact hvalue
    exact diagonal_nonneg_of_signedCocyclePath_east (P.plus b ω) hLawsB.2.2.1 z hstep
  -- The threshold signs place its direction between the two bracket directions.
  have hClo : (a.1.1 : ℝ) ≤ (c z).1.1 := by
    by_contra h
    have hlt : (c z).1.1 < a.1.1 := by exact_mod_cast (lt_of_not_ge h)
    have hpos := hAbove a false hlt
    have hpos' : 0 < P.minus a ω (z + e₁) (z + e₂) := by
      simpa [branchField, busemannMinus] using hpos
    linarith
  have hCupper : (c z).1.1 ≤ (b.1.1 : ℝ) := by
    by_contra h
    have hlt : b.1.1 < (c z).1.1 := by exact_mod_cast (lt_of_not_ge h)
    have hneg' := hBelow b true hlt
    have hneg'' : P.plus b ω (z + e₁) (z + e₂) < 0 := by
      simpa [branchField, busemannPlus] using hneg'
    linarith
  have hLawsC := P.cocycles_on_event ω hω (c z)
  let γcMinus : ℕ → Lattice :=
    GeodesicGeometry.signedCocyclePath (P.minus (c z) ω) false u
  let γcPlus : ℕ → Lattice :=
    GeodesicGeometry.signedCocyclePath (P.plus (c z) ω) true u
  have hCSelected := hSelected (c z) u
  have hCM : IsSemiInfiniteGeodesic ω u γcMinus ∧
      IsFaceDirected g (c z) γcMinus := by
    simpa [γcMinus, selectedCocycleGeodesic, branchField, busemannMinus] using
      hCSelected.1
  have hCP : IsSemiInfiniteGeodesic ω u γcPlus ∧
      IsFaceDirected g (c z) γcPlus := by
    simpa [γcPlus, selectedCocycleGeodesic, branchField, busemannPlus] using
      hCSelected.2
  obtain ⟨hLowerMinus, hUpperMinus, hLowerPlus, hUpperPlus⟩ :=
    threshold_rays_bracketed P ω hω hWithin hCross u a (c z) b hClo hCupper
  change (∀ n, (γa n).1 ≤ (γcMinus n).1) at hLowerMinus
  change (∀ n, (γcMinus n).1 ≤ (γb n).1) at hUpperMinus
  change (∀ n, (γa n).1 ≤ (γcPlus n).1) at hLowerPlus
  change (∀ n, (γcPlus n).1 ≤ (γb n).1) at hUpperPlus
  have hAtZMinus : γcMinus k = z := by
    have hx : (γcMinus k).1 = z.1 := by
      have h := hLowerMinus k
      have ht := hUpperMinus k
      rw [← hSame] at ht
      dsimp [z] at *
      exact le_antisymm (by omega) (by omega)
    have hlevel := LPP.Busemann.same_level_of_same_root_up_right_steps
      u γa γcMinus hA.1.1 hCM.1.1 hA.1.2.1 hCM.1.2.1 k
    apply Prod.ext
    · exact hx
    · dsimp [z] at hx hlevel ⊢
      omega
  have hAtZPlus : γcPlus k = z := by
    have hx : (γcPlus k).1 = z.1 := by
      have h := hLowerPlus k
      have ht := hUpperPlus k
      rw [← hSame] at ht
      dsimp [z] at *
      exact le_antisymm (by omega) (by omega)
    have hlevel := LPP.Busemann.same_level_of_same_root_up_right_steps
      u γa γcPlus hA.1.1 hCP.1.1 hA.1.2.1 hCP.1.2.1 k
    apply Prod.ext
    · exact hx
    · dsimp [z] at hx hlevel ⊢
      omega
  -- The threshold signs then force opposite outgoing steps from that vertex.
  have hCMinusNext : γcMinus (k + 1) = z + e₂ := by
    have hdiag := hc z |>.2.2.2.1
    have hstep := signedCocyclePath_north_of_diagonal_nonpos
      (P.minus (c z) ω) hLawsC.1 z hdiag
    calc
      γcMinus (k + 1) =
          GeodesicGeometry.signedCocycleSuccessor (P.minus (c z) ω) false z := by
        change GeodesicGeometry.signedCocyclePath (P.minus (c z) ω) false u
            (k + 1) = _
        have hroot : GeodesicGeometry.signedCocyclePath
            (P.minus (c z) ω) false u k = z := by
          simpa [γcMinus] using hAtZMinus
        rw [signedCocyclePath_next, hroot]
      _ = GeodesicGeometry.signedCocyclePath (P.minus (c z) ω) false z 1 :=
        (signedCocyclePath_one (P.minus (c z) ω) false z).symm
      _ = z + e₂ := hstep
  have hCPlusNext : γcPlus (k + 1) = z + e₁ := by
    have hdiag := (hc z).2.2.2.2
    have hstep := signedCocyclePath_east_of_diagonal_nonneg
      (P.plus (c z) ω) hLawsC.2.2.1 z hdiag
    calc
      γcPlus (k + 1) =
          GeodesicGeometry.signedCocycleSuccessor (P.plus (c z) ω) true z := by
        change GeodesicGeometry.signedCocyclePath (P.plus (c z) ω) true u
            (k + 1) = _
        have hroot : GeodesicGeometry.signedCocyclePath
            (P.plus (c z) ω) true u k = z := by
          simpa [γcPlus] using hAtZPlus
        rw [signedCocyclePath_next, hroot]
      _ = GeodesicGeometry.signedCocyclePath (P.plus (c z) ω) true z 1 :=
        (signedCocyclePath_one (P.plus (c z) ω) true z).symm
      _ = z + e₁ := hstep
  have hPathsNe : γcMinus ≠ γcPlus := by
    intro hEq
    have hstepEq := congrArg (fun π : ℕ → Lattice => π (k + 1)) hEq
    rw [hCMinusNext, hCPlusNext] at hstepEq
    have hne : z + e₂ ≠ z + e₁ := by
      intro hEq'
      have hfst := congrArg Prod.fst hEq'
      simp only [latticeEast, latticeNorth, Prod.fst_add] at hfst
      omega
    exact hne hstepEq
  refine ⟨z, ?_, hClo, hCupper⟩
  change ∃ π ∈ faceDirectedGeodesics ω g (c z) u,
    ∃ ρ ∈ faceDirectedGeodesics ω g (c z) u, π ≠ ρ
  exact ⟨γcMinus, hCM, γcPlus, hCP, hPathsNe⟩

/-- Remark 4.4(3): exceptional directions are countably infinite and occur at descendant roots. -/
theorem competition_exceptional_directions
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2) (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.1) :
    ∀ᵐ ω ∂weightLaw μ, ∀ u : Lattice,
      (multipleGeodesicDirections ω g u).Countable ∧ (multipleGeodesicDirections ω g u).Infinite ∧
      multipleGeodesicDirections ω g u ⊆ competitionDirection ω '' {z : Lattice | u ≤ z} := by
  have hAbs : HasAbsoluteMomentAbove μ 2 :=
    has_absolute_moment_above_two_of_part_moments μ hneg hpos
  obtain ⟨P⟩ := exists_direction_indexed_busemann_process μ hμ hAbs g hShape
  classical
  -- Reuse the common order and selected-ray events for the path comparisons.
  obtain ⟨Eorder, hOrderMeas, hOrderFull, _hOrderShift, _hOrderSubset,
      hOrder, _hFaceConstant, _hFaceSign⟩ :=
    exists_process_order_event μ hμ hAbs g hShape P
  obtain ⟨Eselected, hSelectedMeas, hSelectedFull, _hSelectedShift,
      _hSelectedSubset, hSelected⟩ :=
    exists_selected_ray_geometry_event μ hμ hAbs g hShape P
  obtain ⟨left, right, hFaces, _hEqualOrDisjoint, hTiltSeparation⟩ :=
    Proof.gFace_interval_and_separation μ hμ hneg hpos g hShape
  obtain ⟨Esplit, hSplitMeas, hSplitFull, hSplitSubset, hSplit⟩ :=
    exists_competition_initial_split_event μ hμ hneg hpos g hShape P
  obtain ⟨Elimit, hLimitMeas, hLimitFull, _hLimitSubset, hLimit⟩ :=
    exists_competition_interface_limit_event μ hμ hneg hpos g hShape P
  have hThresholdAE := exists_competition_thresholds μ hμ hneg hpos g hShape P
  have hSplitAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ Esplit :=
    (mem_ae_iff_prob_eq_one hSplitMeas).2 hSplitFull
  have hLimitAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ Elimit :=
    (mem_ae_iff_prob_eq_one hLimitMeas).2 hLimitFull
  have hOrderAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ Eorder :=
    (mem_ae_iff_prob_eq_one hOrderMeas).2 hOrderFull
  have hSelectedAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ Eselected :=
    (mem_ae_iff_prob_eq_one hSelectedMeas).2 hSelectedFull
  filter_upwards [hThresholdAE, hSplitAE, hLimitAE, hOrderAE, hSelectedAE]
      with ω hThreshold hSplitMem hLimitMem hOrderMem hSelectedMem
  obtain ⟨c, hc⟩ := hThreshold
  have hω : ω ∈ P.event := hSplitSubset hSplitMem
  have hOrderAt := hOrder ω hOrderMem
  have hWithin : ∀ ξ, cocycleSoutheastLE (P.minus ξ ω) (P.plus ξ ω) :=
    fun ξ => (hOrderAt ξ).1
  have hCross : ∀ ξ ζ, (ξ.1.1 : ℝ) < (ζ.1.1 : ℝ) →
      cocycleSoutheastLE (P.plus ξ ω) (P.minus ζ ω) :=
    fun ξ ζ hξζ => (hOrderAt ξ).2 ζ hξζ
  have hSelectedAt : ∀ (ξ : Direction) (u : Lattice),
      (IsSemiInfiniteGeodesic ω u
          (selectedCocycleGeodesic (branchField P ξ false ω) false u) ∧
        IsFaceDirected g ξ
          (selectedCocycleGeodesic (branchField P ξ false ω) false u)) ∧
      (IsSemiInfiniteGeodesic ω u
          (selectedCocycleGeodesic (branchField P ξ true ω) true u) ∧
        IsFaceDirected g ξ
          (selectedCocycleGeodesic (branchField P ξ true ω) true u)) := by
    intro ξ u
    have h := hSelected ω hSelectedMem ξ u
    exact ⟨h.1, h.2.1⟩
  have hFaceInterval (ξ : Direction) :
      𝒰[g, ξ] = {η | (left ξ).1.1 ≤ η.1.1 ∧
        η.1.1 ≤ (right ξ).1.1} := (hFaces ξ).2.1
  have hThresholdAt (y : Lattice) := hc y
  have hClassifySplit (ξ : Direction) (z : Lattice)
      (hsplit : HasInitialSplit ω g ξ z) : ξ = c z := by
    have h := hSplit ω hSplitMem z (c z) (hThresholdAt z).1
      (hThresholdAt z).2.1 (hThresholdAt z).2.2.1
      (hThresholdAt z).2.2.2.1 (hThresholdAt z).2.2.2.2
    exact (h ξ).mp hsplit
  have hLimitAt (z : Lattice) : competitionDirection ω z = c z :=
    (hLimit ω hLimitMem z (c z) (hThresholdAt z).1
      (hThresholdAt z).2.1 (hThresholdAt z).2.2.1
      (hThresholdAt z).2.2.2.1 (hThresholdAt z).2.2.2.2).2
  intro u
  -- The split event assigns each multiple-geodesic direction to a later root.
  have hRootImage : multipleGeodesicDirections ω g u ⊆
      competitionDirection ω '' {z : Lattice | u ≤ z} := by
    intro ξ hξ
    rcases hξ with ⟨π, hπ, ρ, hρ, hne⟩
    obtain ⟨z, huz, hsplit⟩ :=
      distinct_face_geodesics_give_initial_split ω g ξ u π ρ hπ hρ hne
    have hξc := hClassifySplit ξ z hsplit
    refine ⟨z, huz, ?_⟩
    calc
      competitionDirection ω z = c z := hLimitAt z
      _ = ξ := hξc.symm
  -- The lattice-root image is countable, so its subset is countable.
  have hRootImageCount :
      (competitionDirection ω '' {z : Lattice | u ≤ z}).Countable := by
    apply (Set.countable_range (fun z : Lattice => competitionDirection ω z)).mono
    rintro ξ ⟨z, _hz, rfl⟩
    exact ⟨z, rfl⟩
  have hCountable : (multipleGeodesicDirections ω g u).Countable :=
    hRootImageCount.mono hRootImage
  -- Select successive brackets that leave the preceding compact face.
  let idx : ℕ → ℕ := Nat.rec 0 (fun _ i =>
    Classical.choose (exists_later_direction_outside_face g left right
      hFaceInterval i))
  have hidxStep (n : ℕ) : idx n < idx (n + 1) ∧
      eastApproachSequence (idx (n + 1)) ∉
        𝒰[g, eastApproachSequence (idx n)] := by
    change idx n < Classical.choose
        (exists_later_direction_outside_face g left right hFaceInterval (idx n)) ∧
      eastApproachSequence
          (Classical.choose (exists_later_direction_outside_face g left right
            hFaceInterval (idx n))) ∉ 𝒰[g, eastApproachSequence (idx n)]
    exact Classical.choose_spec
      (exists_later_direction_outside_face g left right hFaceInterval (idx n))
  have hidxStrict : StrictMono idx :=
    strictMono_nat_of_lt_succ fun n => (hidxStep n).1
  have hBracketStrict : StrictMono
      (fun n : ℕ =>
        ((eastApproachSequence (idx n)).1.1 : ℝ)) :=
    strictMono_eastApproachSequence_fst.comp hidxStrict
  let a (i : ℕ) : Direction := eastApproachSequence (idx (2 * i))
  let b (i : ℕ) : Direction := eastApproachSequence (idx (2 * i + 1))
  have hab (i : ℕ) : ((a i).1.1 : ℝ) < ((b i).1.1 : ℝ) := by
    have h := hBracketStrict (by omega : 2 * i < 2 * i + 1)
    simpa [a, b] using h
  have hbOutside (i : ℕ) : b i ∉ 𝒰[g, a i] := by
    simpa [a, b] using (hidxStep (2 * i)).2
  have hDirectionTiltOrder (i : ℕ) :
      (directionTilt g (a i)).1 ≤ (directionTilt g (b i)).1 ∧
      (directionTilt g (b i)).2 ≤ (directionTilt g (a i)).2 := by
    have h := (Proof.directionTilt_continuous_and_ordered μ hμ hneg hpos g hShape).2.1
      (a i) (b i) (le_of_lt (hab i))
    exact h
  have hDirectionTiltNe (i : ℕ) :
      directionTilt g (a i) ≠ directionTilt g (b i) := by
    intro hEq
    apply hbOutside i
    change shapeGradient g (b i) = shapeGradient g (a i)
    exact (directionTilt_eq_iff_shapeGradient_eq g (b i) (a i)).mp hEq.symm
  have hSeparation (i : ℕ) : (right (a i)).1.1 < (left (b i)).1.1 :=
    (hTiltSeparation (a i) (b i)).mp
      ⟨hDirectionTiltOrder i, hDirectionTiltNe i⟩
  have hBracketRoot (i : ℕ) :
      ∃ z, c z ∈ multipleGeodesicDirections ω g u ∧
        (a i).1.1 ≤ (c z).1.1 ∧ (c z).1.1 ≤ (b i).1.1 :=
    competition_bracket_multiple μ g P ω hω c hc
      hWithin hCross hSelectedAt left right hFaceInterval u (a i) (b i)
      (hab i) (hSeparation i)
  let root (i : ℕ) : Lattice := Classical.choose (hBracketRoot i)
  let rootDirection (i : ℕ) : Direction := c (root i)
  have hRootDirectionMem (i : ℕ) :
      rootDirection i ∈ multipleGeodesicDirections ω g u :=
    (Classical.choose_spec (hBracketRoot i)).1
  have hRootDirectionBounds (i : ℕ) :
      ((a i).1.1 : ℝ) ≤ ((rootDirection i).1.1 : ℝ) ∧
        ((rootDirection i).1.1 : ℝ) ≤ ((b i).1.1 : ℝ) :=
    (Classical.choose_spec (hBracketRoot i)).2
  have hRootDirectionStrict : StrictMono
      (fun i : ℕ => ((rootDirection i).1.1 : ℝ)) := by
    intro i j hij
    have hMiddle : 2 * i + 1 < 2 * j := by omega
    have hBracketMiddle := hBracketStrict hMiddle
    have hBounds := hRootDirectionBounds i
    have hBounds' := hRootDirectionBounds j
    exact lt_of_le_of_lt hBounds.2
      (lt_of_lt_of_le (by simpa [a, b] using hBracketMiddle) hBounds'.1)
  -- The disjoint brackets force the selected root directions to be distinct.
  have hRootDirectionInjective : Function.Injective rootDirection := by
    intro i j hEq
    have hcoordEq : ((rootDirection i).1.1 : ℝ) =
        ((rootDirection j).1.1 : ℝ) :=
      congrArg (fun ξ : Direction => (ξ.1.1 : ℝ)) hEq
    exact hRootDirectionStrict.injective hcoordEq
  have hInfinite : (multipleGeodesicDirections ω g u).Infinite :=
    Set.infinite_of_injective_forall_mem hRootDirectionInjective
      hRootDirectionMem
  exact ⟨hCountable, hInfinite, hRootImage⟩

end LPP.NoThreeGeodesics
