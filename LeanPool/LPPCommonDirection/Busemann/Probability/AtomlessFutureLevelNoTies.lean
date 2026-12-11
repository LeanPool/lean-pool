/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.Additive
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.Recovery
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.AtomlessCoordinateAvoidance

import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# No outgoing ties for atomless weights

A recovering additive field measurable from future levels has distinct outgoing increments
almost surely when the weights are atomless. This gives the probability argument in Lemma 7.2 of
the common-direction paper.
-/

public section

open MeasureTheory ProbabilityTheory LPPDifferentiability

namespace LPP.Busemann

/-- A future-level measurable additive field that recovers the weights has
distinct outgoing increments at all sites almost surely under an iid law with
null singletons. This is the no-ties claim in Lemma 7.2 (`lem:notie`). -/
theorem ae_outgoing_ne_of_future_level_measurable_of_no_atoms
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (B : Lattice → Lattice → Environment → ℝ)
    (hMeas : ∀ (m : ℤ) (x y : Lattice), m ≤ x.1 + x.2 → m ≤ y.1 + y.2 →
      @Measurable Environment ℝ
        (⨆ (z : Lattice) (_ : m ≤ z.1 + z.2),
          MeasurableSpace.comap (fun ω : Environment => ω z) inferInstance)
        inferInstance (B x y))
    (hCocycle : ∀ᵐ ω ∂environmentLaw μ,
      isAdditive (fun x y => B x y ω) ∧ recoversEnvironment ω (fun x y => B x y ω)) :
    ∀ᵐ ω ∂environmentLaw μ, ∀ x : Lattice,
      B x (x + (1, 0)) ω ≠ B x (x + (0, 1)) ω := by
  apply ae_all_iff.mpr
  intro x
  let e : Lattice := x + (1, 0)
  let n : Lattice := x + (0, 1)
  let u : Lattice := e + (0, 1)
  let a : Lattice := e + (1, 0)
  let b : Lattice := n + (0, 1)
  let k : ℤ := x.1 + x.2 + 2
  have hu : u = n + (1, 0) := by
    ext <;> simp only [u, e, n, Prod.fst_add, Prod.snd_add, add_zero]
  have he : e ≠ n := by
    intro h
    have hh := congrArg Prod.fst h
    simp only [e, n, Prod.fst_add, add_zero] at hh
    omega
  have hLevelE : e.1 + e.2 < k := by
    simp only [e, k, Prod.fst_add, Prod.snd_add, add_zero]
    omega
  have hLevelU : k ≤ u.1 + u.2 := by
    simp only [u, e, k, Prod.fst_add, Prod.snd_add, add_zero]
    omega
  have hLevelA : k ≤ a.1 + a.2 := by
    simp only [a, e, k, Prod.fst_add, Prod.snd_add, add_zero]
    omega
  have hLevelB : k ≤ b.1 + b.2 := by
    simp only [b, n, k, Prod.fst_add, Prod.snd_add, add_zero]
    omega
  -- Both later increments and the north weight omit the east site.
  let offSite : MeasurableSpace Environment :=
    ⨆ (z : Lattice) (_ : z ≠ e),
      MeasurableSpace.comap (fun ω : Environment => ω z) inferInstance
  have hLater :
      (⨆ (z : Lattice) (_ : k ≤ z.1 + z.2),
        MeasurableSpace.comap (fun ω : Environment => ω z) inferInstance) ≤ offSite := by
    refine iSup_le fun z => iSup_le fun hz => ?_
    have hze : z ≠ e := fun h => (not_le_of_gt hLevelE) (h ▸ hz)
    exact le_iSup_of_le z (le_iSup_of_le hze le_rfl)
  have hNorth : @Measurable Environment ℝ offSite inferInstance (fun ω => ω n) :=
    measurable_iff_comap_le.mpr (le_iSup_of_le n (le_iSup_of_le he.symm le_rfl))
  have hEastChild := (hMeas k u a hLevelU hLevelA).mono hLater le_rfl
  have hNorthChild := (hMeas k u b hLevelU hLevelB).mono hLater le_rfl
  let F : Environment → ℝ := fun ω => ω n + min (B u a ω) 0 - min 0 (B u b ω)
  have hF : @Measurable Environment ℝ offSite inferInstance F :=
    (hNorth.add (hEastChild.min measurable_const)).sub (measurable_const.min hNorthChild)
  have hAvoid :=
    LPPDifferentiability.ae_ne_coordinate_of_measurable_off_site_of_no_atoms μ e F hF
  -- Recovery at the two neighbors expresses their difference using those later increments.
  filter_upwards [hCocycle, hAvoid] with ω hω hNe
  obtain ⟨hAdd, hRecover⟩ := hω
  have hRecoverE := hRecover e
  change min (B e a ω) (B e u ω) = ω e at hRecoverE
  have hRecoverN := hRecover n
  change min (B n (n + (1, 0)) ω) (B n b ω) = ω n at hRecoverN
  rw [← hu] at hRecoverN
  have hEast : B e u ω + min (B u a ω) 0 = ω e := by
    rw [← min_add_add_left, add_zero, hAdd e u a]
    exact hRecoverE
  have hNorthEdge : B n u ω + min 0 (B u b ω) = ω n := by
    rw [← min_add_add_left, add_zero, hAdd n u b]
    exact hRecoverN
  intro hTie
  change B x e ω = B x n ω at hTie
  have hCross := hAdd x e n
  have hCommon := hAdd e n u
  change ω e ≠ ω n + min (B u a ω) 0 - min 0 (B u b ω) at hNe
  apply hNe
  linarith only [hEast, hNorthEdge, hTie, hCross, hCommon]

end LPP.Busemann
