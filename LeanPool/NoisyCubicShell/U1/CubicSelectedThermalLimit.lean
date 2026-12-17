/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicFixedBoxLaw

/-! # Cubic Selected Thermal Limit -/

@[expose] public section

namespace U1.Chi
open Finset Filter U1.OpenFace
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Start the manuscript's exact dyadic-minus-one torus sequence after the
irrelevant finite prefix, so the original cube-root cutoff is always legal. -/
def cubicSelectedPeriod (j : ℕ) : ℕ :=
  2 ^ (j + 4) - 1

theorem cubicSelectedPeriod_large (j : ℕ) : 8 ≤ cubicSelectedPeriod j :=
  by
  unfold cubicSelectedPeriod
  have h : 2 ^ 4 ≤ (2 : ℕ) ^ (j + 4) := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at h
  omega

instance cubicSelectedPeriod_nonzero (j : ℕ) : NeZero (cubicSelectedPeriod j) :=
  ⟨by have := cubicSelectedPeriod_large j; omega⟩

theorem cubicSelectedPeriod_tendsto : Tendsto cubicSelectedPeriod atTop atTop :=
  by
  apply tendsto_atTop.mpr
  intro n
  refine eventually_atTop.mpr ⟨n, fun j hj => ?_⟩
  have h := Nat.lt_two_pow_self (n := j + 4)
  unfold cubicSelectedPeriod
  omega

theorem finite_observations_bounded {W : Type*} [Finite W] (q : W → Site) :
    ∃ R : ℕ, ∀ w, cubicShort R (q w) := by
  let := Fintype.ofFinite W
  let r (w : W) := max (q w).1.natAbs (max (q w).2.1.natAbs (q w).2.2.natAbs)
  let R := (univ : Finset W).sup r
  refine ⟨R, fun w i => ?_⟩
  have h : r w ≤ R := le_sup (f := r) (mem_univ _)
  cases i
  · have h' : (q w).1.natAbs ≤ r w := le_max_left _ _
    change -(R : ℤ) ≤ (q w).1 ∧ (q w).1 ≤ R
    omega
  · have h' : (q w).2.1.natAbs ≤ r w := (le_max_left _ _).trans (le_max_right _ _)
    change -(R : ℤ) ≤ (q w).2.1 ∧ (q w).2.1 ≤ R
    omega
  · have h' : (q w).2.2.natAbs ≤ r w := (le_max_right _ _).trans (le_max_right _ _)
    change -(R : ℤ) ≤ (q w).2.2 ∧ (q w).2.2 ≤ R
    omega

theorem projectedTypedBox_has_buffer (N : ℕ) (r M : ℕ) (p : Site) (hp : cubicShort r p) :
    possibleFillRoots N (2 * M) (torusProject N p) ⊆ cubicProjectedTypedBox N (r + 2 * M) :=
  by
  intro a ha
  obtain ⟨i, hI, rfl⟩ := mem_image.mp ha
  let v := cubicCenteredVector (2 * M) i.2
  have hv₀ : v ∈ cubicSignedSites (2 * M) := mem_image.mpr ⟨i.2, mem_univ _, rfl⟩
  have hv := (mem_cubicSignedSites _ _).mp hv₀
  have hpv : cubicShort (r + 2 * M) (-p + (-v)) :=
    cubicShort_add (cubicShort_negate hp) (cubicShort_negate hv)
  refine mem_image.mpr ⟨(i.1, -p + (-v)), (mem_cubicTypedBox _ _).mpr hpv, Prod.ext rfl ?_⟩
  change torusProject N (-p + (-v)) = -torusProject N p - torusProject N v
  rw [map_add, map_neg, map_neg, sub_eq_add_neg]

/-- Finite local observable of the exact native thermal correction at one
selected period, before ground signs and detectors are independently applied. -/
def selectedThermalExpect {W : Type*} (u : ℝ) (q : W → Site) (f : (W → Bit) → ℝ) (j : ℕ) :
    ℝ :=
  let N := cubicSelectedPeriod j
  let : NeZero N := cubicSelectedPeriod_nonzero j
  let ell := cubicWrapCutoff N
  ∑ G,
    torusNativeGasMass N ell u G *
      f
        (fun w =>
          torusGasFill N ell (cubicWrapCutoff_legal (cubicSelectedPeriod_large j)) G
            (torusProject N (q w)))

/-- One signed lattice catalog approximates all large tori at a fixed
observation set and buffer length. No periodic restriction depends on j. -/
theorem selectedThermal_fixed_box_eventually {W : Type*} [Fintype W] (u : ℝ) (hu : 0 ≤ u)
    (hu₁ : u ≤ 1) (hSmall : 629856 * u < 1) (q : W → Site) (f : (W → Bit) → ℝ)
    (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1) (r : ℕ) (hr : ∀ w, cubicShort r (q w)) (M : ℕ) :
    let R := r + 2 * M
    let v :=
      ∑ G, cubicFixedGasMass R u G * f (fun w => ∑ U ∈ G, (cubicFixedFill R U).coeff (-(q w)))
    ∀ᶠ j : ℕ in atTop,
      |selectedThermalExpect u q f j - v| ≤
        (Fintype.card W : ℝ) * ((629856 * u) ^ M / (1 - 629856 * u)) :=
  by
  let R := r + 2 * M
  have hPeriod :
    ∀ᶠ j : ℕ in atTop,
      2 * (R + 2) + 2 * (R + (cubicTypedBox R).card + 1) + 1 ≤ cubicSelectedPeriod j :=
    cubicSelectedPeriod_tendsto.eventually (eventually_ge_atTop _)
  have hCutoff :
    ∀ᶠ j : ℕ in atTop, (cubicTypedBox R).card + 1 ≤ cubicWrapCutoff (cubicSelectedPeriod j) :=
    (cubicWrapCutoff_tendsto.comp cubicSelectedPeriod_tendsto).eventually
      (eventually_ge_atTop _)
  filter_upwards [hPeriod, hCutoff] with j hj hk
  let N := cubicSelectedPeriod j
  let : NeZero N := cubicSelectedPeriod_nonzero j
  let ell := cubicWrapCutoff N
  have hN : 2 * (R + 2) < N := by change _ < cubicSelectedPeriod j; omega
  have hCut : (cubicTypedBox R).card < ell := by
    change _ < cubicWrapCutoff (cubicSelectedPeriod j); omega
  have hMargin : 2 * (R + (cubicTypedBox R).card + 1) < N := by
    change _ < cubicSelectedPeriod j; omega
  have hEll : 2 * ell + 1 ≤ N := cubicWrapCutoff_legal (cubicSelectedPeriod_large j)
  have h :=
    native_thermal_restricted_compare N ell hEll (cubicProjectedTypedBox N R)
      (fun w => torusProject N (q w)) M
      (fun w => projectedTypedBox_has_buffer N r M (q w) (hr w)) u hu hu₁ hSmall f hf₀ hf₁
  dsimp only at h
  rw [fixedBox_correction_law N ell R hN hCut hEll hMargin q
      (fun w => cubicShort_mono (by omega) (hr w)) u f] at h
  exact h

/-- The actual native thermal correction has a unique local limit along the
prescribed tori on every finite observable with values in [0,1]. -/
theorem selectedThermal_local_limit {W : Type*} [Finite W] (u : ℝ) (hu : 0 ≤ u)
    (hSmall : 629856 * u < 1) (q : W → Site) (f : (W → Bit) → ℝ) (hf₀ : ∀ x, 0 ≤ f x)
    (hf₁ : ∀ x, f x ≤ 1) : ∃ l : ℝ, Tendsto (selectedThermalExpect u q f) atTop (𝓝 l) := by
  let := Fintype.ofFinite W
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hu₁ : u ≤ 1 := by linarith only [hSmall, hu]
  obtain ⟨r, hr⟩ := finite_observations_bounded q
  have ht :
    Tendsto (fun M : ℕ => (Fintype.card W : ℝ) * ((629856 * u) ^ M / (1 - 629856 * u))) atTop
      (𝓝 0) :=
    by
    have he :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 629856 * u by positivity) hSmall
    convert (he.div_const (1 - 629856 * u)).const_mul (Fintype.card W : ℝ) using 1
    simp
  obtain ⟨M, hM⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨J, hJ⟩ :=
    eventually_atTop.mp
      (selectedThermal_fixed_box_eventually u hu hu₁ hSmall q f hf₀ hf₁ r hr M)
  refine ⟨J, fun m hm n hn => ?_⟩
  let R := r + 2 * M
  let v :=
    ∑ G, cubicFixedGasMass R u G * f (fun w => ∑ U ∈ G, (cubicFixedFill R U).coeff (-(q w)))
  calc
    dist (selectedThermalExpect u q f m) (selectedThermalExpect u q f n) ≤
        dist (selectedThermalExpect u q f m) v + dist (selectedThermalExpect u q f n) v :=
      dist_triangle_right _ _ _
    _ < ε := by
      rw [Real.dist_eq, Real.dist_eq]
      have hl :
        |selectedThermalExpect u q f m - v| ≤
          (Fintype.card W : ℝ) * ((629856 * u) ^ M / (1 - 629856 * u)) :=
        hJ m hm
      have hr :
        |selectedThermalExpect u q f n - v| ≤
          (Fintype.card W : ℝ) * ((629856 * u) ^ M / (1 - 629856 * u)) :=
        hJ n hn
      linarith only [hM, hl, hr]

end
end U1.Chi
