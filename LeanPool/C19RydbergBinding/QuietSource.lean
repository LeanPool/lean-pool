/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.NativeProbe
public import LeanPool.C19RydbergBinding.SourceReadout

/-! # The freely evolving quiet point source -/

@[expose] public section

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction LeanEinstein LeanEinstein.Stage2
open LeanEinstein.V37WeakSourceBalance Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

private theorem neighbor_weight_pos (j : C19Neighbor) : 0 < normalizedWeight j := by
  unfold normalizedWeight
  exact div_pos (LeanDirac.c19_weight_positive j) (by norm_num)

private def rail (x : CubicSite) (n : ℕ) : CubicSite :=
  fun j => x j + if j = 0 then (n : ℤ) else 0

private theorem rail_next (x : CubicSite) (n : ℕ) :
    infiniteGeometry.neighbor (rail x n) 0 = rail x (n + 1) := by
  funext j
  fin_cases j
  · change x 0 + (n : ℤ) + 1 = x 0 + (↑(n + 1) : ℤ)
    omega
  · change x 1 + (0 : ℤ) + 0 = x 1 + 0
    simp
  · change x 2 + (0 : ℤ) + 0 = x 2 + 0
    simp

private theorem rail_injective (x : CubicSite) : Function.Injective (rail x) := by
  intro m n h
  have e := congrFun h 0
  simp [rail] at e
  omega

/-- Positivity follows on the same infinite C19 graph from the equation
and the far-field boundary, without choosing a modified core kernel. -/
theorem green_nonnegative (x : CubicSite) : 0 ≤ c19SliceKernel x := by
  by_contra! hx
  let S : Set CubicSite := {y | c19SliceKernel y ≤ c19SliceKernel x}
  have hE : ∀ᶠ y : CubicSite in cofinite, c19SliceKernel x < c19SliceKernel y :=
    kernel_decay.eventually (Ioi_mem_nhds hx)
  have hf : S.Finite := by simpa only [S, not_lt] using eventually_cofinite.mp hE
  have hxS : x ∈ S := by change c19SliceKernel x ≤ c19SliceKernel x; exact le_rfl
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image S c19SliceKernel hf ⟨x, hxS⟩
  have hm' : c19SliceKernel m ≤ c19SliceKernel x := hm
  have allMin (y : CubicSite) : c19SliceKernel m ≤ c19SliceKernel y := by
    by_cases he : y ∈ S
    · exact hmin y he
    · exact hm'.trans (le_of_lt (lt_of_not_ge he))
  have trap (y : CubicSite) (hy : c19SliceKernel y = c19SliceKernel m)
      (n : C19Neighbor) :
      c19SliceKernel (infiniteGeometry.neighbor y n) = c19SliceKernel m := by
    let a (j : C19Neighbor) := normalizedWeight j*
      (c19SliceKernel (infiniteGeometry.neighbor y j) - c19SliceKernel y)
    have ha (j : C19Neighbor) : 0 ≤ a j := by
      dsimp [a]
      rw [hy]
      exact mul_nonneg (neighbor_weight_pos j).le (sub_nonneg.mpr (allMin _))
    have hsum : ∑ j, a j = -radialLaplacian infiniteGeometry c19SliceKernel y := by
      rw [radialLaplacian, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by unfold a; ring
    have hl : 0 ≤ radialLaplacian infiniteGeometry c19SliceKernel y := by
      rw [c19_slice_kernel_fundamental]
      split <;> norm_num
    have hz : ∑ j, a j = 0 := le_antisymm (hsum.trans_le (neg_nonpos.mpr hl))
      (Finset.sum_nonneg fun j _ => ha j)
    have hn := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ha j)).mp hz n (Finset.mem_univ n)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left (neighbor_weight_pos n).ne')).trans hy
  have along (n : ℕ) : c19SliceKernel (rail m n) = c19SliceKernel m := by
    induction n with
    | zero =>
      have e : rail m 0 = m := by
        funext j
        by_cases h : j = 0 <;> simp [rail, h]
      rw [e]
    | succ n ih => rw [← rail_next]; exact trap (rail m n) ih 0
  have hRail : Tendsto (fun n => c19SliceKernel (rail m n)) cofinite (𝓝 0) :=
    kernel_decay.comp (rail_injective m).tendsto_cofinite
  have hConst : Tendsto (fun n : ℕ => c19SliceKernel (rail m n)) cofinite (𝓝 (c19SliceKernel m)) :=
    tendsto_const_nhds.congr fun n => (along n).symm
  linarith only [tendsto_nhds_unique hConst hRail, hm', hx]

/-- Static radial regulator amplitude determined by the C19 Green function. -/
def dentRadius (s : ℝ) (i : CubicSite) : ℝ := 19 - s * c19SliceKernel i

/-- Occupied matter population required by the quiet point-source balance. -/
def pointPopulation (s : ℝ) (i : CubicSite) : ℝ :=
  -w (dentRadius s i ^ 2) + 12 * s * (if i = 0 then 1 else 0) / dentRadius s i

/-- The exact two-field quiet point-source history parameterized by source strength. -/
def history (s : ℝ) := rotatingLayers (1 / 19) 0 (dentRadius s) (pointPopulation s)

theorem quiet_balance (s : ℝ) (i : CubicSite) (hr : dentRadius s i ≠ 0) :
    12 * radialLaplacian infiniteGeometry (dentRadius s) i +
      (w (dentRadius s i ^ 2) + pointPopulation s i) * dentRadius s i = 0 := by
  have h : radialLaplacian infiniteGeometry (dentRadius s) i =
      -s * radialLaplacian infiniteGeometry c19SliceKernel i := by
    unfold radialLaplacian
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold dentRadius; ring
  rw [h, c19_slice_kernel_fundamental, pointPopulation]
  field_simp [hr]
  ring

theorem quiet_admissible :
    ∃ η > 0, ∀ s ∈ Set.Icc 0 η, ∀ i,
      dentRadius s i ∈ Set.Icc 18 19 ∧ pointPopulation s i ∈ Set.Icc 0 2 ∧
      0 ≤ V2.centeredPhaseRateSq (1 / 19) (dentRadius s i ^ 2 + pointPopulation s i) := by
  obtain ⟨M, hM, hbound⟩ := c19_slice_kernel_inverse_distance_bound
  have hM1 : 0 < M + 1 := by linarith
  refine ⟨(M + 1)⁻¹, inv_pos.mpr hM1, fun s hs i => ?_⟩
  have hG := green_nonnegative i
  have hGm : c19SliceKernel i ≤ M := (le_abs_self _).trans ((hbound i).trans
    (div_le_self hM (by linarith [lattice_radius_nonnegative i])))
  have hsM : s * (M + 1) ≤ 1 := (le_div_iff₀ hM1).mp (by simpa [one_div] using hs.2)
  have hs1 : s ≤ 1 := hsM.trans' (by nlinarith [mul_nonneg hs.1 hM])
  have hSG : s * c19SliceKernel i ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) hs.1).trans hsM
  have hr : dentRadius s i ∈ Set.Icc 18 19 := by
    constructor <;> unfold dentRadius <;> nlinarith only [hSG, mul_nonneg hs.1 hG]
  have hd : 361 - dentRadius s i ^ 2 ∈ Set.Icc 0 37 := by
    constructor <;> nlinarith only [hr.1, hr.2, sq_nonneg (dentRadius s i - 18),
      mul_nonneg (sub_nonneg.mpr hr.2) (show 0 ≤ 19 + dentRadius s i by linarith [hr.1])]
  have hw : -w (dentRadius s i ^ 2) = 3 * (361 - dentRadius s i ^ 2) ^ 5 / 19 ^ 8 := by
    unfold w
    ring
  have hw₀ : 0 ≤ -w (dentRadius s i ^ 2) := by rw [hw]; positivity [hd.1]
  have hw₁ : -w (dentRadius s i ^ 2) ≤ 1 := by
    rw [hw]
    have hd₅ := pow_le_pow_left₀ hd.1 hd.2 5
    nlinarith only [hd₅]
  have hterm : 12 * s / dentRadius s i ∈ Set.Icc 0 1 := by
    have pos : 0 < dentRadius s i := by linarith [hr.1]
    exact ⟨by positivity [hs.1], (div_le_one pos).2 (by linarith [hs1, hr.1])⟩
  have hp : pointPopulation s i ∈ Set.Icc 0 2 := by
    unfold pointPopulation
    split
    · simpa only [mul_one] using
        (show -w (dentRadius s i ^ 2) + 12 * s / dentRadius s i ∈ Set.Icc 0 2 from
          ⟨by linarith [hterm.1], by linarith [hterm.2]⟩)
    · simpa using (show -w (dentRadius s i ^ 2) ∈ Set.Icc 0 2 from ⟨hw₀, by linarith⟩)
  refine ⟨hr, hp, mul_nonneg (by positivity [hp.1]) ?_⟩
  have bound : dentRadius s i ^ 2 ≤ 361 := by linarith only [hd.1]
  nlinarith only [bound, hp.2]

/-- An exact native source with static χ and positive core population.
Both probe rows are still varied about this history. -/
theorem quiet_point_history :
    ∃ η > 0, ∀ s ∈ Set.Icc 0 η, Stage1.FreelyEvolves (1 / 19) (history s) ∧
      ∀ n i, density ((history s n).psi i) = pointPopulation s i ∧
        (history s n).chi i = c3ScaleReal (dentRadius s i) haloDirection := by
  obtain ⟨η, hη, H⟩ := quiet_admissible
  refine ⟨η, hη, fun s hs => ?_⟩
  have hp i := (H s hs i).2.1.1
  have hz i := (H s hs i).2.2
  constructor
  · intro n
    rw [← show FlatClock.incident 19 = Stage1.incidentPotential infiniteGeometry by
      funext q i p c
      exact Stage1.incident_is_native q i p c]
    apply (FlatClock.flat_rotating_step_iff 19 (1 / 19) 0 (by norm_num) _ _ hp
      (by norm_num [V2.centeredPhaseRateSq]) hz n).2
    intro i
    simpa [w, sub_zero] using quiet_balance s i (by linarith [(H s hs i).1.1] : dentRadius s i ≠ 0)
  · intro n i
    have h := FlatClock.orbit_readings (h := 1 / 19) (by norm_num) _ _ hp hz n i
    exact ⟨h.1, h.2.1⟩

/-- The quiet history cancels the onsite transverse regulator term
off the origin. The spring and reciprocal area force remain live. -/
theorem quiet_restoring_at_layer (s : ℝ) (n : ℕ) (i : CubicSite) (u v : Rydberg.Native.Profile)
    (populationReading : density ((history s n).psi i) = pointPopulation s i)
    (radiusReading : (history s n).chi i = c3ScaleReal (dentRadius s i) haloDirection) :
    let p : Rydberg.Native.Profile := fun j => (history s n).psi j 2
    let c : Rydberg.Native.Profile := fun j => (history s n).chi j 2
    let core : ℝ := 12 * s * (if i = 0 then 1 else 0) / dentRadius s i
    Rydberg.Native.restoring p c u v i =
      (core : ℂ) * v i + 2 * Rydberg.Native.stencil v i -
        (2 / 361) * conj (p i) * Rydberg.Native.stencil (Rydberg.Native.area p c u v) i := by
  dsimp only
  have hp : Complex.normSq ((history s n).psi i 2) = pointPopulation s i := by
    have hd : Complex.normSq ((history s n).psi i 2) = density ((history s n).psi i) := by
      simp [history, rotatingLayers, density, c3ScaleComplex, haloDirection, basis,
        Fin.sum_univ_three]
    exact hd.trans populationReading
  have hc : Complex.normSq ((history s n).chi i 2) = dentRadius s i ^ 2 := by
    simp [radiusReading, LeanDirac.c3ScaleReal, haloDirection, basis,
      Complex.normSq_ofReal, pow_two]
  have hcore : pointPopulation s i + 3 * (dentRadius s i ^ 2 - 361) ^ 5 / 19 ^ 8 =
      12 * s * (if i = 0 then 1 else 0) / dentRadius s i := by
    unfold pointPopulation w
    norm_num
  unfold Rydberg.Native.restoring
  rw [hp, hc, hcore]

/-- At any exterior site the source population is fifth order in
the local dent. The nonlinear term is retained in the exact history. -/
theorem exterior_population_bound (s : ℝ) (i : CubicSite) (hi : i ≠ 0)
    (hs : 0 ≤ s) (hr : 0 ≤ dentRadius s i) :
    pointPopulation s i ≤ 3 * (38 * s * c19SliceKernel i) ^ 5 / 19 ^ 8 := by
  have hD : 0 ≤ s * c19SliceKernel i := mul_nonneg hs (green_nonnegative i)
  have r19 : dentRadius s i ≤ 19 := by unfold dentRadius; linarith
  have hd : 361 - dentRadius s i ^ 2 = (s * c19SliceKernel i) * (19 + dentRadius s i) := by
    unfold dentRadius
    ring
  have h₀ : 0 ≤ 361 - dentRadius s i ^ 2 := by rw [hd]; positivity
  have h₁ : 361 - dentRadius s i ^ 2 ≤ 38 * s * c19SliceKernel i := by
    rw [hd, mul_assoc]
    nlinarith only [mul_le_mul_of_nonneg_left (show 19 + dentRadius s i ≤ 38 by linarith) hD]
  have h := pow_le_pow_left₀ h₀ h₁ 5
  have hw : -w (dentRadius s i ^ 2) = 3 * (361 - dentRadius s i ^ 2) ^ 5 / 19 ^ 8 := by
    unfold w
    ring
  rw [pointPopulation, ite_eq_right hi, mul_zero, zero_div, add_zero, hw]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (by norm_num)

/-- Physical radius is held fixed when the source is weakened and
the bound-state length grows. The observed ratio is not needed. -/
theorem green_on_binding_scale (s : ℕ → ℝ) (i : ℕ → Site) (hs : ∀ n, 0 < s n)
    (mesh : Tendsto s atTop (𝓝 0)) {d : ℝ} (hd : 0 < d)
    (distance : Tendsto (fun n => s n * latticeRadius (i n)) atTop (𝓝 d)) :
    Tendsto (fun n => c19SliceKernel (i n) / s n) atTop (𝓝 (1 / (4 * Real.pi * d))) := by
  have large : Tendsto (fun n => latticeRadius (i n)) atTop atTop := by
    have him := tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨mesh, Eventually.of_forall hs⟩)
    apply (Filter.Tendsto.pos_mul_atTop hd distance him).congr'
    exact Eventually.of_forall fun n => by
      change s n * latticeRadius (i n) * (s n)⁻¹ = _
      field_simp [(hs n).ne']
  have far : Tendsto i atTop cofinite := by
    apply le_cofinite_iff_compl_singleton_mem.mpr
    intro q
    change ∀ᶠ n in atTop, i n ≠ q
    filter_upwards [large.eventually_gt_atTop (latticeRadius q)] with n hn
    intro hq
    simp [hq] at hn
  have h := (c19_slice_kernel_asymptotic.comp far).div distance hd.ne'
  have hEq : (1 / (4 * Real.pi)) / d = 1 / (4 * Real.pi * d) := by
    field_simp [Real.pi_ne_zero, hd.ne']
  rw [hEq] at h
  apply h.congr'
  filter_upwards [large.eventually_gt_atTop 0] with n hn
  change (latticeRadius (i n) * c19SliceKernel (i n)) / (s n * latticeRadius (i n)) = _
  field_simp [(hs n).ne', hn.ne']

/-- The defect in the squared-frequency onsite term approaches the
attractive inverse-distance law on the quiet native source. This
pointwise exterior statement does not treat a probe's core or evolution. -/
theorem quiet_onsite_binding_limit (s : ℕ → ℝ) (i : ℕ → Site) (hs : ∀ n, 0 < s n)
    (mesh : Tendsto s atTop (𝓝 0)) {d : ℝ} (hd : 0 < d)
    (distance : Tendsto (fun n => s n * latticeRadius (i n)) atTop (𝓝 d))
    (away : ∀ᶠ n in atTop, i n ≠ 0) :
    Tendsto (fun n => (dentRadius (s n) (i n) ^ 2 + pointPopulation (s n) (i n) - 361) / (s n) ^ 2)
      atTop (𝓝 (-38 / (4 * Real.pi * d))) := by
  let g (n : ℕ) := c19SliceKernel (i n) / s n
  let l := 1 / (4 * Real.pi * d)
  have hg : Tendsto g atTop (𝓝 l) := green_on_binding_scale s i hs mesh hd distance
  let shape (n : ℕ) := -38 * g n + (s n) ^ 2 * (g n) ^ 2
  have hshape : Tendsto shape atTop (𝓝 (-38 * l)) := by
    simpa [shape] using (hg.const_mul (-38 : ℝ)).add ((mesh.pow 2).mul (hg.pow 2))
  have hwell : Tendsto (fun n => 3 * (s n) ^ 8 * (shape n) ^ 5 / 19 ^ 8) atTop (𝓝 0) := by
    simpa using (((mesh.pow 8).const_mul (3 : ℝ)).mul (hshape.pow 5)).div_const (19 ^ 8)
  have htotal := hshape.sub hwell
  rw [sub_zero, show -38 * l = -38 / (4 * Real.pi * d) by unfold l; ring] at htotal
  apply htotal.congr'
  filter_upwards [away] with n hn
  have hrad : dentRadius (s n) (i n) ^ 2 - 361 = (s n) ^ 2 * shape n := by
    dsimp [shape, g, dentRadius]
    field_simp [(hs n).ne']
    ring
  rw [pointPopulation, ite_eq_right hn, mul_zero, zero_div, add_zero, w]
  rw [show dentRadius (s n) (i n) ^ 2 + -(3 * (dentRadius (s n) (i n) ^ 2 - 19 ^ 2) ^ 5 / 19 ^ 8)
    - 361 =
      (dentRadius (s n) (i n) ^ 2 - 361) - 3 * (dentRadius (s n) (i n) ^ 2 - 361) ^ 5 / 19 ^ 8 by
        ring, hrad]
  field_simp [(hs n).ne']

/-- At a fixed resolved distance the mixed matter factor becomes
negligible even after division by the binding-frequency scale. -/
theorem quiet_exterior_mixing_vanishes (s : ℕ → ℝ) (i : ℕ → Site) (hs : ∀ n, 0 < s n)
    (mesh : Tendsto s atTop (𝓝 0)) {d : ℝ} (hd : 0 < d)
    (distance : Tendsto (fun n => s n * latticeRadius (i n)) atTop (𝓝 d))
    (away : ∀ᶠ n in atTop, i n ≠ 0) :
    Tendsto (fun n => Real.sqrt (pointPopulation (s n) (i n)) / (s n) ^ 2) atTop (𝓝 0) := by
  let g (n : ℕ) := c19SliceKernel (i n) / s n
  have hg : Tendsto g atTop (𝓝 (1 / (4 * Real.pi * d))) :=
    green_on_binding_scale s i hs mesh hd distance
  let shape (n : ℕ) := -38 * g n + (s n) ^ 2 * (g n) ^ 2
  have hshape : Tendsto shape atTop (𝓝 (-38 * (1 / (4 * Real.pi * d)))) := by
    simpa [shape] using (hg.const_mul (-38 : ℝ)).add ((mesh.pow 2).mul (hg.pow 2))
  have htemp : Tendsto (fun n => -(3 * (s n) ^ 6 * (shape n) ^ 5 / 19 ^ 8)) atTop (𝓝 0) := by
    simpa using ((((mesh.pow 6).const_mul (3 : ℝ)).mul (hshape.pow 5)).div_const (19 ^ 8)).neg
  have hpop : Tendsto (fun n => pointPopulation (s n) (i n) / (s n) ^ 4) atTop (𝓝 0) := by
    apply htemp.congr'
    filter_upwards [away] with n hn
    have hrad : dentRadius (s n) (i n) ^ 2 - 361 = (s n) ^ 2 * shape n := by
      dsimp [shape, g, dentRadius]
      field_simp [(hs n).ne']
      ring
    rw [pointPopulation, ite_eq_right hn, mul_zero, zero_div, add_zero, w,
      show (19 : ℝ) ^ 2 = 361 by norm_num, hrad]
    field_simp [(hs n).ne']
  have he := Real.continuous_sqrt.continuousAt.tendsto.comp hpop
  rw [Real.sqrt_zero] at he
  apply he.congr'
  exact Eventually.of_forall fun n => by
    change Real.sqrt (pointPopulation (s n) (i n) / (s n) ^ 4) = _
    rw [Real.sqrt_div' _ (by positivity)]
    congr 1
    rw [show s n ^ 4 = (s n ^ 2) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_pos (pow_pos (hs n) 2)]

/-- The origin survives the weak-source limit in a different order:
its matter population is linear in source strength. -/
theorem quiet_core_population_derivative :
    HasDerivAt (fun s => pointPopulation s 0) (12 / 19) 0 := by
  have hR : HasDerivAt (fun s : ℝ => dentRadius s 0) (-c19SliceKernel 0) 0 := by
    change HasDerivAt ((fun _ : ℝ => 19) - fun s : ℝ => s * c19SliceKernel 0) _ _
    simpa only [one_mul, zero_sub] using
      (hasDerivAt_const (0 : ℝ) (19 : ℝ)).sub ((hasDerivAt_id' (0 : ℝ)).mul_const (c19SliceKernel
        0))
  have hd := (((hR.pow 2).sub_const (19 ^ 2)).pow 5).const_mul 3
  have hq := (((hasDerivAt_id' (0 : ℝ)).const_mul 12).div hR (by simp [dentRadius]))
  convert (hd.div_const (19 ^ 8)).neg.add hq using 1
  · funext s
    simp [pointPopulation, w]
  · norm_num [dentRadius]

end
end Rydberg.Quiet
