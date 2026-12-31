/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.TrialSpectrum
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Radial sampling and the fixed source patch -/

@[expose] public section

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction LeanEinstein LeanEinstein.Stage2
open LeanEinstein.V37WeakSourceBalance Filter
open scoped Topology BigOperators
noncomputable section

/-- Sample the continuum radial shape at a lattice radius scaled by source strength. -/
def radialShape (k b s : ℝ) (i : CubicSite) : ℝ :=
  (1 + b * (s * latticeRadius i)) * Real.exp (-k * (s * latticeRadius i))

/-- Matter stiffness residual of the unnormalized radial trial shape. -/
def rawRadialResidual (k b s : ℝ) (i : CubicSite) : ℝ :=
  let u := radialShape k b s
  let c := dentRadius s
  (matterRate s i - trialRate k s) * u i +
    (2 / 361) * c i * (∑ d : C19Neighbor,
      c19Weight d * (c i * u i - c (infiniteGeometry.neighbor i d) * u (infiniteGeometry.neighbor
        i d)))

/-- Finite sampled radial packet with the lattice volume normalization. -/
def scaledRadialSample (sites : Finset CubicSite) (s k b : ℝ) : L2 :=
  (s * Real.sqrt s) • radialSample sites s k b

theorem scaled_radial_sample_apply (sites : Finset CubicSite) (s k b : ℝ)
    (i : CubicSite) (hi : i ∈ sites) :
    scaledRadialSample sites s k b i = (((s * Real.sqrt s) * radialShape k b s i : ℝ) : ℂ) := by
  have sample : radialSample sites s k b i = (radialShape k b s i : ℂ) := by
    rw [radialSample, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem i hi]
    · exact lp.single_apply_self _ _ _
    · intro j _ hj
      exact lp.single_apply_ne 2 j _ (Ne.symm hj)
  change ((s * Real.sqrt s : ℝ) : ℂ) * radialSample sites s k b i = _
  simp only [sample, Complex.ofReal_mul]

/-- The real scalar residual is the exact matter trial-row defect wherever
the sample contains the site's full C19 stencil. -/
theorem raw_radial_residual_matches_samples {s : ℝ} (bg : PacketSource s) (n : ℕ)
    (u : L2) (k b : ℝ) (i : CubicSite)
    (hi : u i = (((s * Real.sqrt s) * radialShape k b s i : ℝ) : ℂ))
    (neighbors : ∀ d : C19Neighbor, u (infiniteGeometry.neighbor i d) =
      (((s * Real.sqrt s) * radialShape k b s (infiniteGeometry.neighbor i d) : ℝ) : ℂ)) :
    (packetResponse bg n (u, 0)).1 i - ((trialRate k s - matterRate s 0 : ℝ) : ℂ) * u i =
      (((s * Real.sqrt s) * rawRadialResidual k b s i : ℝ) : ℂ) := by
  let f := radialShape k b s
  let a := s * Real.sqrt s
  let p := rotatingResident s n
  let r := radialProfile s
  let localArea := Native.area p r u (0 : L2)
  have ha (j : CubicSite) (uj : u j = ((a * f j : ℝ) : ℂ)) :
      localArea j = ((dentRadius s j * (a * f j) : ℝ) : ℂ) := by
    unfold localArea Native.area
    simp only [FunLike.coe_zero, Pi.zero_apply, mul_zero, sub_zero, r, radialProfile]
    simp only [uj, Complex.ofReal_mul]
  have layer : Native.stencil localArea i =
      ((a * ∑ d : C19Neighbor, c19Weight d * (dentRadius s i * f i -
        dentRadius s (infiniteGeometry.neighbor i d) * f (infiniteGeometry.neighbor i d)) : ℝ) :
          ℂ) := by
    change scalarC19Laplacian infiniteGeometry localArea i = _
    unfold scalarC19Laplacian
    simp only [ha i hi]
    have other (d : C19Neighbor) := ha _ (neighbors d)
    simp only [other]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  change (packetResponse bg n (u, 0)).1 i - ((trialRate k s - matterRate s 0 : ℝ) : ℂ) * u i =
    ((a * rawRadialResidual k b s i : ℝ) : ℂ)
  have law := (packet_response_sites bg n (u, 0) i).1
  change _ = Native.matter p r u (0 : L2) i - (matterRate s 0 : ℂ) * u i at law
  rw [law]
  have dens : Complex.normSq (p i) = pointPopulation s i := rotating_resident_density bg n i
  unfold Native.matter
  change ((Complex.normSq (p i) + Complex.normSq (r i) : ℝ) : ℂ) * u i+
    (2 / 361) * starRingEnd ℂ (r i) * Native.stencil localArea i -(matterRate s 0 : ℂ) * u i-
      ((trialRate k s - matterRate s 0 : ℝ) : ℂ) * u i = _
  have ui : u i = ((a * f i : ℝ) : ℂ) := hi
  rw [dens, layer, ui]
  simp only [r, radialProfile, Complex.normSq_ofReal, Complex.conj_ofReal, rawRadialResidual,
    matterRate]
  change _ = ((a * ((dentRadius s i ^ 2 + pointPopulation s i - trialRate k s) * f i +
    (2 / 361) * dentRadius s i * (∑ d : C19Neighbor, c19Weight d * (dentRadius s i * f i -
      dentRadius s (infiniteGeometry.neighbor i d) * f (infiniteGeometry.neighbor i d)))) : ℝ) : ℂ)
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_pow]
  ring

theorem raw_radial_residual_matches_native {s : ℝ} (bg : PacketSource s) (n : ℕ)
    (sites : Finset CubicSite) (k b : ℝ) (i : CubicSite) (hi : i ∈ sites)
    (neighbors : ∀ d : C19Neighbor, infiniteGeometry.neighbor i d ∈ sites) :
    let u := scaledRadialSample sites s k b
    (packetResponse bg n (u, 0)).1 i - ((trialRate k s - matterRate s 0 : ℝ) : ℂ) * u i =
      (((s * Real.sqrt s) * rawRadialResidual k b s i : ℝ) : ℂ) :=
  raw_radial_residual_matches_samples bg n (scaledRadialSample sites s k b) k b i
    (scaled_radial_sample_apply sites s k b i hi)
    (fun d => scaled_radial_sample_apply sites s k b _ (neighbors d))

theorem raw_radial_residual_differentiable_at_zero (k b : ℝ) (i : CubicSite) :
    DifferentiableAt ℝ (fun s => rawRadialResidual k b s i) 0 := by
  have shape (j : CubicSite) : DifferentiableAt ℝ (fun s => radialShape k b s j) 0 := by
    unfold radialShape
    fun_prop
  have rad (j : CubicSite) : DifferentiableAt ℝ (fun s => dentRadius s j) 0 := by
    unfold dentRadius
    fun_prop
  have pop (j : CubicSite) : DifferentiableAt ℝ (fun s => pointPopulation s j) 0 := by
    unfold pointPopulation w
    apply DifferentiableAt.add
    · have power := (((rad j).pow 2).sub (differentiableAt_const ((19 : ℝ) ^ 2))).pow 5
      exact (((differentiableAt_const (3 : ℝ)).mul power).div_const (19 ^ 8)).neg
    · apply DifferentiableAt.div
        (((differentiableAt_const (12 : ℝ)).mul differentiableAt_id).mul
          (differentiableAt_const (if j = 0 then (1 : ℝ) else 0))) (rad j)
      simp [dentRadius]
  have rate : DifferentiableAt ℝ (fun s => matterRate s i - trialRate k s) 0 := by
    unfold matterRate trialRate
    fun_prop
  have stencil : DifferentiableAt ℝ (fun s =>
      ∑ d : C19Neighbor, c19Weight d * (dentRadius s i * radialShape k b s i -
        dentRadius s (infiniteGeometry.neighbor i d) * radialShape k b s
          (infiniteGeometry.neighbor i d))) 0 := by
    apply DifferentiableAt.fun_sum
    intro d _
    fun_prop
  exact (rate.mul (shape i)).add (((differentiableAt_const (2 / 361 : ℝ)).mul (rad i)).mul stencil)

theorem raw_radial_residual_at_zero (k b : ℝ) (i : CubicSite) :
    rawRadialResidual k b 0 i = 0 := by
  norm_num [rawRadialResidual, radialShape, trialRate, matterRate, pointPopulation, dentRadius, w]

/-- A fixed source patch contributes a vanishing residual after division
by the binding scale. The radial cusp is sampled directly at the origin. -/
theorem radial_core_site_limit (k b : ℝ) (i : CubicSite) (s : ℕ → ℝ)
    (mesh : Tendsto s atTop (𝓝 0)) (positive : ∀ n, 0 < s n) :
    Tendsto (fun n => ((s n) * Real.sqrt (s n)) * rawRadialResidual k b (s n) i / (s n) ^ 2)
      atTop (𝓝 0) := by
  have punctured : Tendsto s atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨mesh, Eventually.of_forall fun n => (positive n).ne'⟩
  have quot :
      Tendsto (fun n => rawRadialResidual k b (s n) i / (s n)) atTop
        (𝓝 (deriv (fun t => rawRadialResidual k b t i) 0)) := by
    have h := (raw_radial_residual_differentiable_at_zero k b i).hasDerivAt.tendsto_slope.comp
      punctured
    simpa only [Function.comp_def, slope_def_field, raw_radial_residual_at_zero, sub_zero] using h
  have roots : Tendsto (fun n => Real.sqrt (s n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp mesh
  have h := roots.mul quot
  rw [zero_mul] at h
  refine h.congr (fun n => ?_)
  field_simp [(positive n).ne']

/-- The exact residual of a sampled radial packet vanishes on every
fixed finite source patch at the scale of the proposed binding shift. -/
theorem native_radial_core_patch_limit (k b : ℝ) (core : Finset CubicSite)
    (s : ℕ → ℝ) (bg : ∀ n, PacketSource (s n)) (sites : ℕ → Finset CubicSite)
    (layer : ℕ → ℕ) (mesh : Tendsto s atTop (𝓝 0))
    (stencil : ∀ n i, i ∈ core → i ∈ sites n ∧
      ∀ d : C19Neighbor, infiniteGeometry.neighbor i d ∈ sites n) :
    Tendsto (fun n => ∑ i ∈ core,
      let u := scaledRadialSample (sites n) (s n) k b
      ‖(packetResponse (bg n) (layer n) (u, 0)).1 i-
        ((trialRate k (s n) - matterRate (s n) 0 : ℝ) : ℂ) * u i‖ / (s n) ^ 2) atTop (𝓝 0) := by
  have pointwise (i : CubicSite) (hi : i ∈ core) :
      Tendsto (fun n =>
      let u := scaledRadialSample (sites n) (s n) k b
      ‖(packetResponse (bg n) (layer n) (u, 0)).1 i-
        ((trialRate k (s n) - matterRate (s n) 0 : ℝ) : ℂ) * u i‖ / (s n) ^ 2) atTop (𝓝 0) := by
    have positive (n : ℕ) := (bg n).strength.1
    have h := (radial_core_site_limit k b i s mesh positive).abs
    rw [abs_zero] at h
    refine h.congr fun n => ?_
    obtain ⟨center, hops⟩ := stencil n i hi
    dsimp only
    rw [raw_radial_residual_matches_native (bg n) (layer n) (sites n) k b i center hops,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (s n))]
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum core pointwise

/-- Moving the radial multiplier through the C19 stencil exposes the
exact cross differences. This is the product identity used to isolate
the spatial error from the onsite Coulomb limit. -/
theorem native_stencil_product (f g : Native.Profile) (i : CubicSite) :
    Native.stencil (fun j => f j * g j) i =
      f i * Native.stencil g i + g i * Native.stencil f i-
        ∑ d : C19Neighbor, (c19Weight d : ℂ)*
          (f i - f (infiniteGeometry.neighbor i d)) * (g i - g (infiniteGeometry.neighbor i d))
            := by
  change scalarC19Laplacian infiniteGeometry _ i = _
  simp only [Native.stencil, scalarC19Laplacian, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  ring

private theorem eventually_on_resolved_exterior (s : ℕ → ℝ) (mesh : Tendsto s atTop (𝓝 0))
    (positive : ∀ n, 0 ≤ s n) (r : ℝ) (hr : 0 < r) {P : CubicSite → Prop}
    (far : ∀ᶠ i in cofinite, P i) :
    ∀ᶠ n in atTop, ∀ i : CubicSite, r ≤ s n * latticeRadius i → P i := by
  let bad := {i | P i}ᶜ
  have finite : bad.Finite := mem_cofinite.mp far
  obtain ⟨R, hR⟩ := (finite.image latticeRadius).bddAbove
  have h : Tendsto (fun n => s n * R) atTop (𝓝 0) := by simpa using mesh.mul_const R
  filter_upwards [h.eventually_lt_const hr] with n hn i hi
  by_contra miss
  have atSite : latticeRadius i ≤ R := hR ⟨i, miss, rfl⟩
  exact (not_lt_of_ge hi) ((mul_le_mul_of_nonneg_left atSite (positive n)).trans_lt hn)

/-- The native Coulomb onsite limit is uniform beyond any positive
resolved radius, including along lattice axes and diagonals. -/
theorem native_coulomb_uniform_exterior (s : ℕ → ℝ) (bg : ∀ n, PacketSource (s n))
    (mesh : Tendsto s atTop (𝓝 0)) (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i : CubicSite, r ≤ s n * latticeRadius i →
      |(matterRate (s n) i - 361) / (s n) ^ 2 + 38 / (4 * Real.pi * (s n * latticeRadius i))| < ε
        := by
  let c := 1 / (4 * Real.pi)
  let δ := ε * r / 76
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have far : ∀ᶠ i in cofinite, |latticeRadius i * c19SliceKernel i - c| < δ := by
    simpa only [c, Real.dist_eq] using (Metric.tendsto_nhds.1 c19_slice_kernel_asymptotic) δ hδ
  obtain ⟨M, hM, green⟩ := c19_slice_kernel_inverse_distance_bound
  let K := M / r
  let C := 3 * (38 * K) ^ 5 / 19 ^ 8
  have Knonneg : 0 ≤ K := div_nonneg hM hr.le
  have hrem : Tendsto (fun n => (s n) ^ 2 * K ^ 2 + C * (s n) ^ 8) atTop (𝓝 0) := by
    simpa using ((mesh.pow 2).mul_const (K ^ 2)).add ((mesh.pow 8).const_mul C)
  filter_upwards [eventually_on_resolved_exterior s mesh (fun n => (bg n).strength.1.le) r hr far,
    hrem.eventually_lt_const (show 0 < ε / 2 by positivity)] with n farN small i hi
  let t := s n
  let G := c19SliceKernel i
  let R := latticeRadius i
  have ht : 0 < t := (bg n).strength.1
  have hG : 0 ≤ G := green_nonnegative i
  have hsR : r ≤ t * R := hi
  have hR : 0 < R := pos_of_mul_pos_right (hr.trans_le hsR) ht.le
  have i0 : i ≠ 0 := by
    intro iz
    subst i
    have coeff : (fun j : Fin 3 => ((0 : CubicSite) j : ℝ)) = 0 := by funext j; simp
    have z : latticeRadius 0 = 0 := by unfold latticeRadius; rw [coeff]; simp
    change 0 < latticeRadius 0 at hR
    linarith
  have GreenCap : G ≤ t * K := by
    have cap := (le_abs_self _).trans (green i)
    have first : G ≤ M / R := cap.trans (div_le_div_of_nonneg_left hM hR (by linarith))
    have next : M / R ≤ t * K := by
      dsimp [K]
      apply (div_le_iff₀ hR).2
      have scaled := mul_le_mul_of_nonneg_left hsR (div_nonneg hM hr.le)
      field_simp [hr.ne'] at scaled ⊢
      nlinarith only [scaled]
    exact first.trans next
  have firstError : |G / t - c / (t * R)| < ε / 76 := by
    rw [show G / t - c / (t * R) = (R * G - c) / (t * R) by field_simp [ht.ne', hR.ne']]
    rw [abs_div, abs_of_pos (mul_pos ht hR)]
    apply (div_lt_iff₀ (mul_pos ht hR)).2
    have h := farN i hi
    change |R * G - c| < δ at h
    have hmono := mul_le_mul_of_nonneg_left hsR (show 0 ≤ ε / 76 by positivity)
    dsimp [δ] at h
    linarith only [h, hmono]
  have pop := exterior_population_bound t i i0 ht.le (by linarith [(bg n).radius i |>.1])
  have popBound : pointPopulation t i / t ^ 2 ≤ C * t ^ 8 := by
    have leBase : 38 * t * G ≤ 38 * K * t ^ 2 := by
      have := mul_le_mul_of_nonneg_left GreenCap (show 0 ≤ 38 * t by positivity)
      nlinarith only [this]
    have powBound := pow_le_pow_left₀ (show 0 ≤ 38 * t * G by positivity) leBase 5
    apply (div_le_iff₀ (sq_pos_of_pos ht)).2
    dsimp [C]
    nlinarith only [pop, div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left powBound (by norm_num : (0 : ℝ) ≤ 3)) (by norm_num : (0 : ℝ) ≤
        19 ^ 8)]
  have square := pow_le_pow_left₀ hG GreenCap 2
  have hsmall : G ^ 2 + pointPopulation t i / t ^ 2 < ε / 2 := by
    change t ^ 2 * K ^ 2 + C * t ^ 8 < ε / 2 at small
    nlinarith only [square, popBound, small]
  have popNonneg : 0 ≤ pointPopulation t i / t ^ 2 := div_nonneg ((bg n).population i).1
    (sq_nonneg _)
  change |(matterRate t i - 361) / t ^ 2 + 38 / (4 * Real.pi * (t * R))| < ε
  have split : (matterRate t i - 361) / t ^ 2 + 38 / (4 * Real.pi * (t * R)) =
      -38 * (G / t - c / (t * R)) + (G ^ 2 + pointPopulation t i / t ^ 2) := by
    dsimp [matterRate, dentRadius, G, c]
    field_simp [ht.ne', hR.ne', Real.pi_ne_zero]
    ring
  rw [split]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_of_nonneg (add_nonneg (sq_nonneg _) popNonneg)]
  norm_num
  linarith only [firstError, hsmall]

end
end Rydberg.Quiet
