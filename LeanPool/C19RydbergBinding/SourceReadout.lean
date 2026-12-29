/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19FieldSectors.Stage2.MeasuredBalance

/-! # First-order matter coupling and polarization obstruction -/

@[expose] public section

namespace Rydberg.Source

open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction
open scoped LeanEinstein.Stage2 Topology
open Filter
noncomputable section

/-- Combined onsite matter frequency coefficient on the occupied source family. -/
def onsiteRate (s x load : ℝ) : ℝ := radius s x ^ 2 + population s x load

local notation "wellSlope" => LeanEinstein.Stage2.slope

theorem slope_below_one : wellSlope < 1 := by norm_num [LeanEinstein.Stage2.slope]

/-- On the actual occupied preparation the carrier reads both the dent
and the change in surrounding matter population. -/
theorem onsite_rate_variation (x l : ℝ) :
    HasDerivAt (fun s => onsiteRate s x l)
      (-2 * χref * (1 - wellSlope) * x + 12 * l / χref) 0 := by
  have dr : HasDerivAt (fun s : ℝ => χref - s * x) (-x) 0 := by
    change HasDerivAt ((fun _ : ℝ => (χref : ℝ)) - fun s : ℝ => s * x) (-x) 0
    simpa only [zero_sub, one_mul] using
      (hasDerivAt_const (0 : ℝ) (χref : ℝ)).sub ((hasDerivAt_id' (0 : ℝ)).mul_const x)
  have dy := dr.pow 2
  have dw := (((dy.sub_const (19 ^ 2)).pow 5).const_mul 3).div_const (19 ^ 8)
  have q := ((((hasDerivAt_id' (0 : ℝ)).const_mul 12).mul_const l).div dr (by norm_num))
  convert (dy.add (((hasDerivAt_const 0 K).sub dw).add q)) using 1
  · ext s
    rfl
  · norm_num [LeanEinstein.Stage2.slope]
    ring

/-- The background matter phase is already site-dependent at first order
for exterior sites with different source values. -/
theorem exterior_carrier_variation (h x : ℝ) :
    HasDerivAt (fun s => (V2.harmonicPhaseStep h (onsiteRate s x 0)).re)
      (h ^ 2 * χref * (1 - wellSlope) * x) 0 := by
  have e := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    (((onsite_rate_variation x 0).const_mul (h ^ 2)).div_const 2)
  convert e using 1
  · ext s
    rfl
  · ring

theorem distinct_exterior_carrier_variations (h x y : ℝ) (hh : h ≠ 0) (hxy : x ≠ y) :
    deriv (fun s => (V2.harmonicPhaseStep h (onsiteRate s x 0)).re) 0 ≠
      deriv (fun s => (V2.harmonicPhaseStep h (onsiteRate s y 0)).re) 0 := by
  rw [(exterior_carrier_variation h x).deriv, (exterior_carrier_variation h y).deriv]
  have hp : 0 < h ^ 2 * χref * (1 - wellSlope) :=
    mul_pos (mul_pos (sq_pos_of_ne_zero hh) (by norm_num)) (sub_pos.mpr slope_below_one)
  intro e
  exact hxy (mul_left_cancel₀ hp.ne' e)

/-- Inverse-distance clock coefficient in the resolved radial limit. -/
def continuumClockDepth (n : ℕ) (a : ℝ) (i : Site) : ℝ :=
  deriv (fun s => relativeDent (s / a) n i) 0

/-- The negative clock shift coefficient is inherited from the exact
point-source first variation. Here the readout is only the onsite
coefficient in squared-frequency units. -/
theorem exterior_rate_from_clock_depth (n : ℕ) (a : ℝ) (i : Site) (ha : 0 < a) :
    deriv (fun s => onsiteRate (s / a) (c19SliceKernel i) 0) 0 =
      -2 * χref ^ 2 * (1 - wellSlope) * continuumClockDepth n a i := by
  have hh : HasDerivAt (fun s : ℝ => s / a) (1 / a) 0 := (hasDerivAt_id' (0 : ℝ)).div_const a
  have hc₀ : HasDerivAt (fun s => relativeDent s n i) (c19SliceKernel i / χref) (0 / a) := by
    rw [zero_div]
    exact (measuredWeakSourceResponse n).clockDerivative i
  have hp₀ : HasDerivAt (fun s => onsiteRate s (c19SliceKernel i) 0)
      (-2 * χref * (1 - wellSlope) * c19SliceKernel i + 12 * 0 / χref) (0 / a) := by
    rw [zero_div]
    exact onsite_rate_variation (c19SliceKernel i) 0
  have hc : HasDerivAt (fun s : ℝ => relativeDent (s / a) n i)
      ((c19SliceKernel i / χref) * (1 / a)) 0 :=
    hc₀.comp (h₂ := fun s : ℝ => relativeDent s n i) (h := fun s : ℝ => s / a) (0 : ℝ) hh
  have hP : HasDerivAt (fun s : ℝ => onsiteRate (s / a) (c19SliceKernel i) 0)
      ((-2 * χref * (1 - wellSlope) * c19SliceKernel i + 12 * 0 / χref) * (1 / a)) 0 :=
    hp₀.comp (h₂ := fun s : ℝ => onsiteRate s (c19SliceKernel i) 0)
      (h := fun s : ℝ => s / a) (0 : ℝ) hh
  unfold continuumClockDepth
  rw [hP.deriv, hc.deriv]
  field_simp [ha.ne']
  ring

/-- Positive strength of the attractive first variation in the matter row. -/
def sourceStrength : ℝ := χref * (1 - wellSlope) / (2 * Real.pi)

theorem source_strength_pos : 0 < sourceStrength := by
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr slope_below_one))
    (mul_pos (by norm_num) Real.pi_pos)

/-- At every fixed nonzero measured separation, the actual exterior
onsite rate variation has an attractive inverse-distance limit. -/
theorem point_onsite_rate_limit (n : ℕ) (a : ℕ → ℝ) (i : ℕ → Site)
    (ha : ∀ j, 0 < a j) (mesh : Tendsto a atTop (𝓝 0))
    {d : ℝ} (hd : 0 < d)
    (sep : Tendsto (fun j => a j * latticeRadius (i j)) atTop (𝓝 d)) :
    Tendsto (fun j => deriv (fun s => onsiteRate (s / a j) (c19SliceKernel (i j)) 0) 0)
      atTop (𝓝 (-sourceStrength / d)) := by
  have h := (continuum_point n a i ha mesh hd sep).const_mul (-2 * χref ^ 2 * (1 - wellSlope))
  have e : -2 * χref ^ 2 * (1 - wellSlope) * (((12 * D / χref) / (4 * Real.pi * (12 * D))) / d) =
      -sourceStrength / d := by
    unfold sourceStrength
    field_simp [background_interior.2.1.ne', Real.pi_ne_zero, hd.ne']
    ring
  rw [e] at h
  exact h.congr' (Eventually.of_forall fun j =>
    (exterior_rate_from_clock_depth n (a j) (i j) (ha j)).symm)

theorem actual_exterior_point_rate_limit (n : ℕ) (a : ℕ → ℝ) (i : ℕ → Site)
    (ha : ∀ j, 0 < a j) (mesh : Tendsto a atTop (𝓝 0)) {d : ℝ} (hd : 0 < d)
    (sep : Tendsto (fun j => a j * latticeRadius (i j)) atTop (𝓝 d))
    (away : ∀ᶠ j in atTop, i j ≠ 0) :
    Tendsto (fun j => deriv (fun s => onsiteRate (s / a j) (c19SliceKernel (i j))
      (radialLaplacian infiniteGeometry c19SliceKernel (i j))) 0) atTop (𝓝 (-sourceStrength / d))
        := by
  apply (point_onsite_rate_limit n a i ha mesh hd sep).congr'
  filter_upwards [away] with j hj
  rw [c19_slice_kernel_fundamental, ite_eq_right hj]

/-- The balancing matter population leaves the exterior restoring
onsite rate unchanged, even though the matter rate varies. -/
theorem exterior_regulator_rate (s : ℝ) (i : Site) (hi : i ≠ 0) :
    population s (c19SliceKernel i) (radialLaplacian infiniteGeometry c19SliceKernel i) +
      w (radius s (c19SliceKernel i) ^ 2) = K := by
  rw [c19_slice_kernel_fundamental, ite_eq_right hi]
  simp [population]

/-- The normalized kinetic block from the reciprocal area and direct
χ spring in `Rydberg.Native.homogeneous_area_block`. -/
def kineticBlock (p c : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  ((2 / 361) * c * (c * u.1 - p * u.2), 2 * u.2 - (2 / 361) * p * (c * u.1 - p * u.2))

/-- Matter-only scalar onsite perturbation on the coupled probe. -/
def matterPotential (q : ℝ) (u : ℝ × ℝ) : ℝ × ℝ := (q * u.1, 0)

theorem mixing_and_matter_potential_do_not_commute (p c q : ℝ)
    (hp : p ≠ 0) (hc : c ≠ 0) (hq : q ≠ 0) :
    ∃ u, kineticBlock p c (matterPotential q u) ≠ matterPotential q (kineticBlock p c u) := by
  refine ⟨(1, 0), fun h => ?_⟩
  have e := congrArg Prod.snd h
  have en : (2 / 361 : ℝ) * p * (c * q) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hp) (mul_ne_zero hc hq)
  apply en
  simpa [kineticBlock, matterPotential] using e

/-- The positive occupied reference and the attractive onsite limit
obstruct simultaneous diagonalization by a constant change of basis. -/
theorem occupied_source_blocks_do_not_commute (d : ℝ) (hd : 0 < d) :
    ∃ u, kineticBlock (Real.sqrt bath) χref (matterPotential (-sourceStrength / d) u) ≠
      matterPotential (-sourceStrength / d) (kineticBlock (Real.sqrt bath) χref u) :=
  mixing_and_matter_potential_do_not_commute _ _ _
    (Real.sqrt_pos.mpr background_interior.1).ne' (by norm_num)
    (div_ne_zero (neg_ne_zero.mpr source_strength_pos.ne') hd.ne')


end
end Rydberg.Source
