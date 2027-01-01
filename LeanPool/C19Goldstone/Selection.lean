/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Goldstone.Stability

/-! # Exact nearby occupied orbits and the state-selection test -/

@[expose] public section
namespace C19Goldstone

open C19Jeans C19Bogoliubov C19Core.CoarseGraining LeanDirac Complex Filter
open scoped Topology
noncomputable section

theorem seed_rate_strict : restRate seed < 361 := by
  norm_num [seed, restRate, occupation, calibrationWell]

theorem rest_rate_continuous : Continuous restRate := by
  unfold restRate occupation calibrationWell
  fun_prop

/-- There is an open family of exact occupied preparations around the seed.
The non-strict carrier-band condition is strict at this particular seed. -/
theorem nearby_backgrounds : ∀ᶠ b in 𝓝 seed, Background b := by
  have hid : Tendsto (fun b : ℝ => b) (𝓝 seed) (𝓝 seed) := tendsto_id
  have hrate : Tendsto restRate (𝓝 seed) (𝓝 (restRate seed)) :=
    rest_rate_continuous.continuousAt
  filter_upwards [hid.eventually (lt_mem_nhds seed_background.positive),
    hid.eventually (gt_mem_nhds seed_background.belowVacuum),
    hrate.eventually (gt_mem_nhds seed_rate_strict)] with b hp hv hr
  exact ⟨hp, hv, hr.le⟩

/-- Every arbitrarily small interval above the seed contains a different
exact occupied background. -/
theorem nearby_distinct_background (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, seed < b ∧ b < seed + ε ∧ Background b := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp nearby_backgrounds
  let t := min δ ε / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htd : t < δ := by dsimp [t]; have h := min_le_left δ ε; linarith
  have hte : t < ε := by dsimp [t]; have h := min_le_right δ ε; linarith
  refine ⟨seed + t, by linarith, by linarith, ?_⟩
  apply hball
  rw [Metric.mem_ball]
  simp [abs_of_pos ht, htd]

/-- An exact orbit's regulator density is its preparation parameter at every
site and tick. The χ channel remains live in the full native update. -/
theorem exact_orbit_chi_density {Site : Type} {b : ℝ}
    (hb : Background b) (n : ℕ) (i : Site) :
    normSq ((history b n).chi i 1) = b := by
  simp [history, layer, stateOfLayer, polarizedLayer, normSq_apply]
  nlinarith [chi_sq hb]

/-- Distinct arbitrarily close exact preparations never approach the seed
in χ density. This rules out unrestricted local attraction to this one orbit;
it does not rule out selection within a specified conserved sector. -/
theorem no_unique_local_chi_selection {Site : Type} [Fintype Site]
    (g : C19Lattice Site) (i : Site) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, seed < b ∧ b < seed + ε ∧ Background b ∧
      (∀ n, LeanGauge.advance timeStep (c19Bond g)
        (history b n) (history b (n + 1)) = history b (n + 2)) ∧
      ¬ Tendsto (fun n : ℕ => normSq ((history b n).chi i 1))
        atTop (𝓝 seed) := by
  obtain ⟨b, hs, he, hb⟩ := nearby_distinct_background ε hε
  refine ⟨b, hs, he, hb, exact_history g hb, ?_⟩
  rw [show (fun n : ℕ => normSq ((history b n).chi i 1)) = fun _ => b by
    funext n; exact exact_orbit_chi_density hb n i]
  intro ht
  have hlim : b = seed := (tendsto_nhds_unique tendsto_const_nhds ht)
  linarith

end
end C19Goldstone
