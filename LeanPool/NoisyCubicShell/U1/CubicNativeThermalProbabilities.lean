/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicNativePlanarThermal
public import LeanPool.NoisyCubicShell.U1.ThermalTwoCopyDeletion

/-! # Cubic Native Thermal Probabilities -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The exact native good gas mass on arbitrary collections; forbidden collections
have zero probability. -/
def torusNativeGasMass (N : ℕ) [NeZero N] (ell : ℕ) (u : ℝ)
    (G : Finset (TorusSmallSpec N ell)) : ℝ :=
  gasMass (pairAllowed (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val))
    (fun U => u ^ U.val.card) G

theorem torusNativeGasMass_nonneg (N : ℕ) [NeZero N] (ell : ℕ) (u : ℝ) (hu : 0 ≤ u)
    (G : Finset (TorusSmallSpec N ell)) : 0 ≤ torusNativeGasMass N ell u G :=
  gasMass_nonneg _ (pairAllowed_empty _) _ (fun _ => pow_nonneg hu _) G

theorem torusNativeGasMass_total (N : ℕ) [NeZero N] (ell : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    ∑ G, torusNativeGasMass N ell u G = 1 :=
  gasMass_total _ (pairAllowed_empty _) _ (fun _ => pow_nonneg hu _)

/-- The actual thermal parity is insensitive to species not reaching the site. -/
theorem torusGasFill_filter_hit (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (G : Finset (TorusSmallSpec N ell)) (p : TorusSite N) :
    torusGasFill N ell hEll G p =
      ∑ U ∈ G.filter (fun U => torusFillHits N ell hEll U p = true),
        torusSmallFill N ell hEll U p :=
  by
  unfold torusGasFill
  simp only [Finset.sum_apply]
  symm
  apply sum_subset (filter_subset _ _)
  intro U hU hn
  by_contra h
  exact hn (mem_filter.mpr ⟨hU, by simp [torusFillHits, h]⟩)

/-- A specified physical site is thermally misaligned with probability at most the
summed rooted activities, uniformly down to the original torus. -/
theorem native_thermal_point_fault (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (p : TorusSite N) (u : ℝ) (hu : 0 ≤ u) (hSmall : 157464 * u < 1) :
    finiteEventMass (torusNativeGasMass N ell u) (fun G => torusGasFill N ell hEll G p ≠ 0) ≤
      157464 * u / (1 - 157464 * u) :=
  by
  let F :=
    (univ : Finset (TorusSmallSpec N ell)).filter
      (fun U => torusFillHits N ell hEll U p = true)
  have hCover (G : Finset (TorusSmallSpec N ell)) (hG : torusGasFill N ell hEll G p ≠ 0) :
    ∃ U ∈ F, U ∈ G := by
    rw [torusGasFill_filter_hit] at hG
    by_contra hn
    apply hG
    apply sum_eq_zero
    intro U hU
    exact
      False.elim
        (hn ⟨U, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hU).2⟩, (mem_filter.mp hU).1⟩)
  have hSite :=
    per_site_activity_bound (fun U : TorusSmallSpec N ell => torusFillHits N ell hEll U p)
      (fun U => U.val.card) (fun U => card_pos.mpr U.property.2.1.1) 157464 u (by norm_num) hu
      hSmall
      (fun k => by
        simpa [torusFillHits] using
          (show
            (((univ : Finset (TorusSmallSpec N ell)).filter
                    (fun U => torusSmallFill N ell hEll U p ≠ 0 ∧ U.val.card = k)).card :
                ℝ) ≤
              (157464 : ℝ) ^ k
            by exact_mod_cast nativeSmallFill_hit_census N ell hEll p k))
  refine
    (finiteEventMass_cover_sum _ (torusNativeGasMass_nonneg N ell u hu) _ F (fun U G => U ∈ G)
          hCover).trans
      ?_
  refine (sum_le_sum (fun U _ => ?_)).trans hSite
  have h :=
    gas_delete
      (pairAllowed (fun A B : TorusSmallSpec N ell => torusContourConflict N A.val B.val))
      (pairAllowed_empty _) (pairAllowed_hereditary _) (fun W => u ^ W.val.card)
      (fun _ => pow_nonneg hu _) { U }
  unfold torusNativeGasMass
  simp only [jointOccupation, mem_singleton, forall_eq, gasOcc, decide_eq_true_eq,
    prod_singleton] at h
  exact h

/-- Finite correlated thermal contest, with the detector hypothesis isolated to
the checked independent detector estimate at a fixed heat with a quarter of faults. -/
theorem native_planar_thermal_contest {Q : Type*} [Fintype Q] (N : ℕ) [NeZero N] (ell : ℕ)
    (hEll : 2 * ell + 1 ≤ N) (E : Finset (TorusSite N)) (hE : E.Nonempty) (axis : CubicPrime)
    (b : ZMod N) (hPlane : ∀ p ∈ E, torusAxis N axis p = b) (u B δ : ℝ) (hu : 0 ≤ u)
    (hB : 0 ≤ B) (hSmall : 157464 * (u * Real.exp (8 * 3 * B)) ≤ 1 / 9)
    (conditional : Finset (TorusSmallSpec N ell) → Q → ℝ) (hcond : ∀ G q, 0 ≤ conditional G q)
    (hNorm : ∀ G, ∑ q, conditional G q = 1) (wins : Q → Prop)
    (hDetector :
      ∀ G,
        4 * (E.filter (fun p => torusGasFill N ell hEll G p ≠ 0)).card ≤ E.card →
          finiteEventMass (conditional G) wins ≤ Real.exp (-δ ^ 2 * (E.card : ℝ) / 8)) :
    finiteEventMass (mixtureMass (torusNativeGasMass N ell u) conditional) wins ≤
      Real.exp (-δ ^ 2 * (E.card : ℝ) / 8) + Real.exp (-B * Real.sqrt E.card) :=
  by
  let good (G : Finset (TorusSmallSpec N ell)) :=
    4 * (E.filter (fun p => torusGasFill N ell hEll G p ≠ 0)).card ≤ E.card
  have h :=
    mixture_contest_le (torusNativeGasMass N ell u) conditional wins good
      (torusNativeGasMass_nonneg N ell u hu) (torusNativeGasMass_total N ell u hu) _
      (Real.exp_nonneg _) (fun G => finiteEventMass_le_one_of_total _ (hcond G) (hNorm G) _)
      hDetector
  refine h.trans (add_le_add le_rfl ?_)
  refine
    (finiteEventMass_mono_pred _ (torusNativeGasMass_nonneg N ell u hu) ?_).trans
      (native_planar_thermal_fault_tail N ell hEll E hE axis b hPlane u B hu hB hSmall)
  intro G hG
  have hh :
    (E.card : ℝ) < 4 * ((E.filter (fun p => torusGasFill N ell hEll G p ≠ 0)).card : ℝ) := by
    exact_mod_cast lt_of_not_ge hG
  linarith only [hh]

end
end U1.Chi
