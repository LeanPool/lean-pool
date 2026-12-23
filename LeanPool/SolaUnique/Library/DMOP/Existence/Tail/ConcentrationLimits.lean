/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ApproximateData
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ConcentrationTests
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Flux

/-!
# Limits in the concentration bound

Use narrow convergence, convergence of the diffuse terms, and vanishing
capacity cutoffs to pass to the limit in the mass bound.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

open scoped ContDiff

/-- Young's inequality with a weight: for `p > 1`, `ν > 0` there is `c ≥ 0` with
`s t ≤ ν s^p + c t^{p'}` for all `s, t ≥ 0`. -/
theorem DE1_young_eps {p ν : ℝ} (hp : 1 < p) (hν : 0 < ν) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s * t ≤ ν * s ^ p + c * t ^ (p / (p - 1)) := by
  have hp0 : 0 < p := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (by linarith)
  set d : ℝ := (ν * p) ^ (1 / p) with hd
  have hd0 : 0 < d := by positivity
  refine ⟨1 / (d ^ (p / (p - 1)) * (p / (p - 1))), by positivity, fun s t hs ht => ?_⟩
  have hy := Real.young_inequality_of_nonneg (mul_nonneg hd0.le hs) (div_nonneg ht hd0.le) hpq
  have e1 : d * s * (t / d) = s * t := by field_simp
  have e2 : (d * s) ^ p / p = ν * s ^ p := by
    rw [Real.mul_rpow hd0.le hs, hd, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne',
      Real.rpow_one]
    field_simp
  have e3 : (t / d) ^ (p / (p - 1)) / (p / (p - 1)) =
      1 / (d ^ (p / (p - 1)) * (p / (p - 1))) * t ^ (p / (p - 1)) := by
    rw [Real.div_rpow ht hd0.le]
    field_simp
  rw [e1, e2, e3] at hy
  exact hy

/-- Narrow convergence of the densities tested with a bounded continuous function. -/
theorem DE1_tendsto_narrow {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {ρ : ℕ → (Fin n → ℝ) → NNReal} (hρm : ∀ j, Measurable (ρ j))
    (hi : ∀ j, Integrable (fun x => (ρ j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {μ₀ : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    (hlim : Tendsto (fun j => DE1_densityMeasure (ρ j) (hi j)) atTop (𝓝 μ₀))
    {φ : (Fin n → ℝ) → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) :
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), (ρ j x : ℝ) * φ x) atTop
      (𝓝 (∫ x, φ (x : Fin n → ℝ) ∂(μ₀ : Measure ↥(Problem.dirichlet.carrier Ω)))) := by
  let fb : BoundedContinuousFunction ↥(Problem.dirichlet.carrier Ω) ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x : ↥(Problem.dirichlet.carrier Ω) => φ (x : Fin n → ℝ),
        hφ.comp continuous_subtype_val⟩ (2 * C) fun x y => by
      have h1 := hC x
      have h2 := hC y
      change dist (φ x) (φ y) ≤ 2 * C
      rw [Real.dist_eq]
      have := abs_sub (φ x) (φ y)
      linarith
  have h1 := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) fb
  refine h1.congr fun j => ?_
  exact DE1_integral_density (ρ j) (hρm j) φ

/-- Dominated convergence for `h(v_j) F`, `h` bounded continuous, `v_j → u` a.e. -/
theorem DE1_tendsto_comp_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {v : ℕ → α → ℝ} {u : α → ℝ} (hv : ∀ j, AEStronglyMeasurable (v j) μ)
    (hu : ∀ᵐ x ∂μ, Tendsto (fun j => v j x) atTop (𝓝 (u x)))
    {h : ℝ → ℝ} (hh : Continuous h) {C : ℝ} (hC : ∀ t, |h t| ≤ C)
    {F : α → ℝ} (hF : Integrable F μ) :
    Tendsto (fun j => ∫ x, h (v j x) * F x ∂μ) atTop (𝓝 (∫ x, h (u x) * F x ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun x => C * |F x|)
    (fun j => (hh.comp_aestronglyMeasurable (hv j)).mul hF.aestronglyMeasurable)
    (hF.abs.const_mul C)
    (fun j => Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _))
    (hu.mono fun x hx => ((hh.tendsto _).comp hx).mul_const _)

/-- Dominated convergence for `fj_j h(v_j) φ`, `|fj_j| ≤ |f|`, `fj_j → f` a.e. -/
theorem DE1_tendsto_fj_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) {fj : ℕ → α → ℝ}
    (hfjm : ∀ j, AEStronglyMeasurable (fj j) μ) (hfjle : ∀ j x, |fj j x| ≤ |f x|)
    (hfjlim : ∀ᵐ x ∂μ, Tendsto (fun j => fj j x) atTop (𝓝 (f x)))
    {v : ℕ → α → ℝ} {u : α → ℝ} (hv : ∀ j, AEStronglyMeasurable (v j) μ)
    (hu : ∀ᵐ x ∂μ, Tendsto (fun j => v j x) atTop (𝓝 (u x)))
    {h : ℝ → ℝ} (hh : Continuous h) (hC : ∀ t, |h t| ≤ 1)
    {φ : α → ℝ} (hφ : AEStronglyMeasurable φ μ) (hφ1 : ∀ x, |φ x| ≤ 1) :
    Tendsto (fun j => ∫ x, fj j x * (h (v j x) * φ x) ∂μ) atTop
      (𝓝 (∫ x, f x * (h (u x) * φ x) ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun x => |f x|)
    (fun j => (hfjm j).mul ((hh.comp_aestronglyMeasurable (hv j)).mul hφ))
    hf.abs
    (fun j => Eventually.of_forall fun x => by
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 := hfjle j x
      have h2 := hC (v j x)
      have h3 := hφ1 x
      calc |fj j x| * (|h (v j x)| * |φ x|) ≤ |f x| * (1 * 1) :=
            mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) zero_le_one)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
        _ = |f x| := by ring)
    (by
      filter_upwards [hfjlim, hu] with x h1 h2
      exact h1.mul (((hh.tendsto _).comp h2).mul_const _))

/-- Dominated convergence to `0` for `h_N(u) F` when `h_N → 0` pointwise, `|h_N| ≤ 1`. -/
theorem DE1_tendsto_vanish {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℝ} (hu : AEStronglyMeasurable u μ) {hN : ℕ → ℝ → ℝ}
    (hc : ∀ N, Continuous (hN N)) (hb : ∀ N t, |hN N t| ≤ 1)
    (h0 : ∀ t, Tendsto (fun N => hN N t) atTop (𝓝 0)) {F : α → ℝ} (hF : Integrable F μ) :
    Tendsto (fun N => ∫ x, hN N (u x) * F x ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (F := fun N x => hN N (u x) * F x)
    (f := fun _ => 0) (fun x => |F x|)
    (fun N => ((hc N).comp_aestronglyMeasurable hu).mul hF.aestronglyMeasurable) hF.abs
    (fun N => Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |hN N (u x)| * |F x| ≤ 1 * |F x| :=
            mul_le_mul_of_nonneg_right (hb N _) (abs_nonneg _)
        _ = |F x| := one_mul _)
    (Eventually.of_forall fun x => by simpa using (h0 (u x)).mul_const (F x))
  simpa using h

/-- The far-tail profiles `θ_N(t) = max(-1, min(0, t + N))` tend to `0` as `N → ∞`. -/
theorem DE1_theta_tendsto (t : ℝ) :
    Tendsto (fun N : ℕ => max (-1) (min 0 (t + (N : ℝ)))) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈-t⌉₊] with N hN
  have h1 : -t ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

/-- The cutoffs `m_N(t) = max(0, min(1, 1 - N - t))` tend to `0` as `N → ∞`. -/
theorem DE1_mcut_tendsto (t : ℝ) :
    Tendsto (fun N : ℕ => max 0 (min 1 (1 - (N : ℝ) - t))) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈1 - t⌉₊] with N hN
  have h1 : 1 - t ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  rw [max_eq_left (min_le_of_right_le (by linarith))]

/-- The flux and vector terms of the bad-mass bound pass to the limit: for `h` bounded continuous
and `φ` smooth with compact support, `∫ h(w_j) (a(x, Dw_j) - g)·Dφ → ∫ h(u) (a(x, G) - g)·Dφ`
(`DE1_tendsto_flux` and dominated convergence), and the same with the opposite sign. -/
theorem DE1_tendsto_flux_sub {n : ℕ} (hn : 2 ≤ n) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ)) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} (hΛ : 0 < Λ) {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {w : ℕ → SobolevSpace Ω p} {C : ℝ}
    (hC : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w j).value x) atTop (𝓝 (u x)))
    (hG : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => WithLp.ofLp ((w j).grad x)) atTop (𝓝 (G x)))
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {h : ℝ → ℝ} (hh : Continuous h) {Ch : ℝ} (hCh : ∀ t, |h t| ≤ Ch)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x => dot (a x (G x) - g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), h ((w j).value x) *
        dot (a x (WithLp.ofLp ((w j).grad x)) - g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      atTop (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), h (u x) *
        dot (a x (G x) - g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))) ∧
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), h ((w j).value x) *
        dot (g x - a x (WithLp.ofLp ((w j).grad x))) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      atTop (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), h (u x) *
        dot (g x - a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  have hcont : Continuous fun x => (fun i => fderiv ℝ φ x (Pi.single i 1) : Fin n → ℝ) :=
    continuous_pi fun i => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgc : HasCompactSupport fun x => (fun i => fderiv ℝ φ x (Pi.single i 1) : Fin n → ℝ) :=
    (hφc.fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : (Fin n → ℝ) →L[ℝ] ℝ => fun i => L (Pi.single i 1)) (by
        funext i
        simp)
  have hn0 : (n : ℝ) < n + 1 := by linarith
  have hDr : MemLp (fun x => (fun i => fderiv ℝ φ x (Pi.single i 1) : Fin n → ℝ))
      (ENNReal.ofReal (n + 1)) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hcont.memLp_of_hasCompactSupport hgc).restrict _
  have hDp : MemLp (fun x => (fun i => fderiv ℝ φ x (Pi.single i 1) : Fin n → ℝ))
      (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hcont.memLp_of_hasCompactSupport hgc).restrict _
  obtain ⟨hIa, hTa⟩ := DE1_tendsto_flux hn hΩ hp hpn ha hΛ hk₀ hgrow hC hu hG hh hCh hn0 hDr
  obtain ⟨hIa1, -⟩ := DE1_tendsto_flux hn hΩ hp hpn ha hΛ hk₀ hgrow hC hu hG
    (h := fun _ => 1) continuous_const (Ch := 1) (fun _ => by norm_num) hn0 hDr
  have hgD : Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := DE1_integrable_dot hp hg hDp
  have hwm : ∀ j, AEStronglyMeasurable (fun x => (w j).value x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j => Lp.aestronglyMeasurable _
  have hum : AEStronglyMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae atTop hwm hu
  have hTg := DE1_tendsto_comp_mul hwm hu hh hCh hgD
  -- integrability along the sequence
  obtain ⟨CD, hCD⟩ : ∃ CD : ℝ, ∀ x, len (fun i => fderiv ℝ φ x (Pi.single i 1)) ≤ CD := by
    have hlc : Continuous fun x => len (fun i => fderiv ℝ φ x (Pi.single i 1)) :=
      DE1_continuous_len.comp hcont
    have hls : HasCompactSupport fun x => len (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
      refine hgc.comp_left (g := fun v : Fin n → ℝ => len v) ?_
      have h := DE1_len_smul 0 (fun _ : Fin n => (0 : ℝ))
      rw [abs_zero, zero_mul] at h
      convert h using 2
      funext i
      simp
    obtain ⟨CD, hCD⟩ := hlc.bounded_above_of_compact_support hls
    exact ⟨CD, fun x => (Real.le_norm_self _).trans (hCD x)⟩
  have hIj : ∀ j, Integrable (fun x => h ((w j).value x) *
      dot (a x (WithLp.ofLp ((w j).grad x))) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j => by
    have hDw : AEStronglyMeasurable (fun x => WithLp.ofLp ((w j).grad x))
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
    have hA1 := (DE1_memLp_flux hp ha hk₀ hgrow (w j)).integrable
      (ENNReal.one_le_ofReal.2 (by
        rw [le_div_iff₀ (by linarith)]
        linarith))
    refine (hA1.const_mul (|Ch| * |CD|)).mono'
      ((hh.comp_aestronglyMeasurable (hwm j)).mul (continuous_dot.comp_aestronglyMeasurable
        ((aestronglyMeasurable_caratheodory_comp ha hDw).prodMk hcont.aestronglyMeasurable)))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hCh ((w j).value x)
    have h2 := abs_dot_le (a x (WithLp.ofLp ((w j).grad x)))
      (fun i => fderiv ℝ φ x (Pi.single i 1))
    have h3 := hCD x
    have h4 := len_nonneg (a x (WithLp.ofLp ((w j).grad x)))
    have h5 := len_nonneg (fun i => fderiv ℝ φ x (Pi.single i 1))
    calc |h ((w j).value x)| * |dot (a x (WithLp.ofLp ((w j).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))|
        ≤ |Ch| * (len (a x (WithLp.ofLp ((w j).grad x))) * |CD|) :=
          mul_le_mul (h1.trans (le_abs_self _)) (h2.trans (mul_le_mul_of_nonneg_left
            (h3.trans (le_abs_self _)) h4)) (abs_nonneg _) (abs_nonneg _)
      _ = |Ch| * |CD| * len (a x (WithLp.ofLp ((w j).grad x))) := by ring
  have hgj : ∀ j, Integrable (fun x => h ((w j).value x) *
      dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    DE1_integrable_bdd_mul hgD (hh.comp_aestronglyMeasurable (hwm j))
      (Eventually.of_forall fun x => hCh _)
  have hgu : Integrable (fun x => h (u x) * dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul hgD (hh.comp_aestronglyMeasurable hum)
      (Eventually.of_forall fun x => hCh _)
  have e1 : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), h ((w j).value x) *
      dot (a x (WithLp.ofLp ((w j).grad x)) - g x) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
      (∫ x in (Ω : Set (Fin n → ℝ)), h ((w j).value x) *
        dot (a x (WithLp.ofLp ((w j).grad x))) (fun i => fderiv ℝ φ x (Pi.single i 1))) -
      ∫ x in (Ω : Set (Fin n → ℝ)), h ((w j).value x) *
        dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)) := fun j => by
    rw [← integral_sub (hIj j) (hgj j)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [dot_sub_left]
    ring
  have e2 : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), h ((w j).value x) *
      dot (g x - a x (WithLp.ofLp ((w j).grad x))) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
      (∫ x in (Ω : Set (Fin n → ℝ)), h ((w j).value x) *
        dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1))) -
      ∫ x in (Ω : Set (Fin n → ℝ)), h ((w j).value x) *
        dot (a x (WithLp.ofLp ((w j).grad x))) (fun i => fderiv ℝ φ x (Pi.single i 1)) :=
    fun j => by
    rw [← integral_sub (hgj j) (hIj j)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [dot_sub_left]
    ring
  have l1 : ∫ x in (Ω : Set (Fin n → ℝ)), h (u x) *
      dot (a x (G x) - g x) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
      (∫ x in (Ω : Set (Fin n → ℝ)), h (u x) *
        dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) -
      ∫ x in (Ω : Set (Fin n → ℝ)), h (u x) * dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1))
          := by
    rw [← integral_sub hIa hgu]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [dot_sub_left]
    ring
  have l2 : ∫ x in (Ω : Set (Fin n → ℝ)), h (u x) *
      dot (g x - a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
      (∫ x in (Ω : Set (Fin n → ℝ)), h (u x) * dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1))) -
      ∫ x in (Ω : Set (Fin n → ℝ)), h (u x) *
        dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
    rw [← integral_sub hgu hIa]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [dot_sub_left]
    ring
  refine ⟨?_, ?_, ?_⟩
  · refine ((hIa1.sub hgD).congr (Eventually.of_forall fun x => ?_))
    simp only [Pi.sub_apply, one_mul]
    rw [dot_sub_left]
  · rw [l1]
    exact (hTa.sub hTg).congr fun j => (e1 j).symm
  · rw [l2]
    exact (hTg.sub hTa).congr fun j => (e2 j).symm

/-- Cutoffs supported in shrinking neighbourhoods of a Lebesgue-null compact set tend to `0` in the
weak sense: `∫ ψ_m F → 0` for every integrable `F` (dominated convergence). -/
theorem DE1_tendsto_psi_int {n : ℕ} {μ : Measure (Fin n → ℝ)} {K : Set (Fin n → ℝ)}
    (hK : IsClosed K) (hK0 : μ K = 0) {r : ℝ} (hr : 0 < r) {ψ : ℕ → (Fin n → ℝ) → ℝ}
    (hψm : ∀ m, Continuous (ψ m))
    (hψs : ∀ m : ℕ, tsupport (ψ m) ⊆ Metric.thickening (r / ((m : ℝ) + 1)) K)
    (hψ01 : ∀ m x, 0 ≤ ψ m x ∧ ψ m x ≤ 1) {F : (Fin n → ℝ) → ℝ} (hF : Integrable F μ) :
    Tendsto (fun m => ∫ x, ψ m x * F x ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (F := fun m x => ψ m x * F x)
    (f := fun _ => 0) (fun x => |F x|)
    (fun m => (hψm m).aestronglyMeasurable.mul hF.aestronglyMeasurable) hF.abs
    (fun m => Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hψ01 m x).1]
      calc ψ m x * |F x| ≤ 1 * |F x| :=
            mul_le_mul_of_nonneg_right (hψ01 m x).2 (abs_nonneg _)
        _ = |F x| := one_mul _)
    (by
      have hae : ∀ᵐ x ∂μ, x ∉ K := measure_eq_zero_iff_ae_notMem.1 hK0
      filter_upwards [hae] with x hx
      have hx' : x ∉ ⋂ m : ℕ, Metric.thickening (r / ((m : ℝ) + 1)) K := by
        rw [← hK.closure_eq] at hx
        intro hmem
        apply hx
        rw [Metric.closure_eq_iInter_thickening]
        simp only [Set.mem_iInter] at hmem ⊢
        intro δ hδ
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hδ hr)
        have hlt : r / ((m : ℝ) + 1) < δ := by
          rw [lt_div_iff₀ hr] at hm
          calc r / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) * r := by ring
            _ < δ := hm
        exact Metric.thickening_mono hlt.le K (hmem m)
      simp only [Set.mem_iInter, not_forall] at hx'
      obtain ⟨m, hm⟩ := hx'
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with m' hm'
      have hsub : Metric.thickening (r / ((m' : ℝ) + 1)) K ⊆
          Metric.thickening (r / ((m : ℝ) + 1)) K := by
        refine Metric.thickening_mono ?_ K
        have hmm : (m : ℝ) ≤ m' := by exact_mod_cast hm'
        exact div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
      have hnot : x ∉ tsupport (ψ m') := fun h => hm (hsub (hψs m' h))
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul])
  simpa using h

/-- Hölder: `∫ A Φ_m → 0` if `A ∈ Lᵖ'` and `∫ Φ_m^p ≤ 1/(m+1)`, `A, Φ_m ≥ 0`. -/
theorem DE1_tendsto_holder {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} (hp : 1 < p)
    {A : (Fin n → ℝ) → ℝ}
    (hA : MemLp A (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hA0 : ∀ x, 0 ≤ A x) {Φ : ℕ → (Fin n → ℝ) → ℝ}
    (hΦ : ∀ m, MemLp (Φ m) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hΦ0 : ∀ m x, 0 ≤ Φ m x)
    (hΦb : ∀ m : ℕ, ∫⁻ x, ENNReal.ofReal (Φ m x ^ p) ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1))) :
    Tendsto (fun m => ∫ x in (Ω : Set (Fin n → ℝ)), A x * Φ m x) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  set c : ℝ := (∫ x in (Ω : Set (Fin n → ℝ)), A x ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hA0 x) _) _
  have hbound : ∀ m : ℕ, ∫ x in (Ω : Set (Fin n → ℝ)), A x * Φ m x ≤
      c * (1 / ((m : ℝ) + 1)) ^ (1 / p) := fun m => by
    refine (integral_mul_le_Lp_mul_Lq_of_nonneg hpq (Eventually.of_forall hA0)
      (Eventually.of_forall (hΦ0 m)) hA (hΦ m)).trans (mul_le_mul_of_nonneg_left ?_ hc0)
    refine Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (hΦ0 m x) _) ?_
      (by positivity)
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x =>
      Real.rpow_nonneg (hΦ0 m x) _) ((hΦ m).aestronglyMeasurable.aemeasurable.pow_const _
        |>.aestronglyMeasurable)]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((setLIntegral_le_lintegral _ _).trans
      (hΦb m))
  have hlim : Tendsto (fun m : ℕ => c * (1 / ((m : ℝ) + 1)) ^ (1 / p)) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat).rpow_const (p := 1 / p)
      (Or.inr (by positivity))
    rw [Real.zero_rpow (by positivity)] at h1
    simpa using h1.const_mul c
  exact squeeze_zero (fun m => integral_nonneg fun x => mul_nonneg (hA0 x) (hΦ0 m x)) hbound hlim

/-- A bounded scalar profile supported in a truncation range has vanishing flux pairing
with capacity cutoffs whose gradient energy tends to zero. -/
theorem DE1_profile_capacity_flux_limit {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hum : AEStronglyMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hGm : AEStronglyMeasurable G (volume.restrict (Ω : Set (Fin n → ℝ))))
    {k : ℝ} {Vk : SobolevSpace Ω p}
    (hVk : (fun x => WithLp.ofLp (Vk.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < k}.indicator G)
    {E : ℝ → ℝ} (hEc : Continuous E) {D : ℝ} (hD : 0 ≤ D) (hEabs : ∀ t, |E t| ≤ D)
    (hEzero : ∀ t, k ≤ |t| → E t = 0)
    {ψs : ℕ → (Fin n → ℝ) → ℝ}
    (hψc : ∀ m, ContDiff ℝ ∞ (ψs m)) (hψs : ∀ m, HasCompactSupport (ψs m))
    (hψgrad : ∀ m : ℕ, ∫⁻ x, ENNReal.ofReal (len (fun i => fderiv ℝ (ψs m) x (Pi.single i 1)) ^ p) ≤
      ENNReal.ofReal (1 / ((m : ℝ) + 1))) :
    Tendsto (fun m => ∫ x in (Ω : Set (Fin n → ℝ)),
      E (u x) * dot (a x (G x) - g x) (fun i => fderiv ℝ (ψs m) x (Pi.single i 1))) atTop
      (𝓝 0) := by
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    ((Real.HolderConjugate.conjExponent hp).symm).ennrealOfReal
  have hgl := PLaplace.memLp_len hg
  have hA : MemLp (fun x => D * (len (a x (WithLp.ofLp (Vk.grad x))) + len (g x)))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((DE1_memLp_flux hp ha hk₀ hgrow Vk).add hgl).const_mul _
  have hA0 : ∀ x, 0 ≤ D * (len (a x (WithLp.ofLp (Vk.grad x))) + len (g x)) := fun x =>
    mul_nonneg (hD) (add_nonneg (len_nonneg _) (len_nonneg _))
  have hDψc : ∀ m, Continuous fun x =>
      (fun i => fderiv ℝ (ψs m) x (Pi.single i 1) : Fin n → ℝ) := fun m =>
    continuous_pi fun i => ((hψc m).continuous_fderiv (by simp)).clm_apply continuous_const
  have hDψs : ∀ m, HasCompactSupport fun x =>
      (fun i => fderiv ℝ (ψs m) x (Pi.single i 1) : Fin n → ℝ) := fun m =>
    ((hψs m).fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : (Fin n → ℝ) →L[ℝ] ℝ => fun i => L (Pi.single i 1)) (by
        funext i
        simp)
  have hlen0 : len (fun _ : Fin n => (0 : ℝ)) = 0 := by
    have h := DE1_len_smul 0 (fun _ : Fin n => (0 : ℝ))
    rw [abs_zero, zero_mul] at h
    convert h using 2
    funext i
    simp
  have hΦ : ∀ m, MemLp (fun x => len (fun i => fderiv ℝ (ψs m) x (Pi.single i 1)))
      (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) := fun m =>
    ((DE1_continuous_len.comp (hDψc m)).memLp_of_hasCompactSupport
      ((hDψs m).comp_left (g := fun v : Fin n → ℝ => len v) hlen0)).restrict _
  have haGm : AEStronglyMeasurable (fun x => a x (G x) - g x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (aestronglyMeasurable_caratheodory_comp ha hGm).sub hg.aestronglyMeasurable
  have hH : Tendsto (fun m => ∫ x in (Ω : Set (Fin n → ℝ)),
      D * (len (a x (WithLp.ofLp (Vk.grad x))) + len (g x)) *
        len (fun i => fderiv ℝ (ψs m) x (Pi.single i 1))) atTop (𝓝 0) :=
    DE1_tendsto_holder hp hA hA0 hΦ (fun m x => len_nonneg _)
      hψgrad
  refine squeeze_zero_norm (fun m => ?_) hH
  have hmeas : AEStronglyMeasurable (fun x =>
      E (u x) * dot (a x (G x) - g x) (fun i => fderiv ℝ (ψs m) x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hEc.comp_aestronglyMeasurable hum).mul (continuous_dot.comp_aestronglyMeasurable
      (haGm.prodMk (hDψc m).aestronglyMeasurable))
  have hpt : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ‖E (u x) * dot (a x (G x) - g x) (fun i => fderiv ℝ (ψs m) x (Pi.single i 1))‖ ≤
      D * (len (a x (WithLp.ofLp (Vk.grad x))) + len (g x)) *
        len (fun i => fderiv ℝ (ψs m) x (Pi.single i 1)) := by
    filter_upwards [hVk] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hux : |u x| < k
    · have hGx : G x = WithLp.ofLp (Vk.grad x) := by
        rw [hx, Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hux)]
      rw [hGx]
      have h1 := hEabs (u x)
      have h2 := abs_dot_le (a x (WithLp.ofLp (Vk.grad x)) - g x)
        (fun i => fderiv ℝ (ψs m) x (Pi.single i 1))
      have h3 := DE1_len_sub_le (a x (WithLp.ofLp (Vk.grad x))) (g x)
      calc |E (u x)| * |dot (a x (WithLp.ofLp (Vk.grad x)) - g x)
            (fun i => fderiv ℝ (ψs m) x (Pi.single i 1))|
          ≤ D * ((len (a x (WithLp.ofLp (Vk.grad x))) + len (g x)) *
            len (fun i => fderiv ℝ (ψs m) x (Pi.single i 1))) :=
            mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_right h3 (len_nonneg _)))
              (abs_nonneg _) hD
        _ = _ := by ring
    · have hS0 : E (u x) = 0 := hEzero _ (le_of_not_gt hux)
      rw [hS0, abs_zero, zero_mul]
      exact mul_nonneg (hA0 x) (len_nonneg _)
  have hAΦ := hA.integrable_mul (hΦ m)
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (hAΦ.mono' hmeas.norm (hpt.mono fun x hx => by rwa [norm_norm])) hAΦ hpt)


/-- The far-tail profile produces a vanishing sum of the diffuse, flux, and Young correction
terms as its truncation level tends to infinity. -/
theorem DE1_far_tail_limit {n : ℕ} (hn : 2 ≤ n) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ)) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} (hΛ : 0 < Λ) {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {f : (Fin n → ℝ) → ℝ} (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {Eg : (Fin n → ℝ) → ℝ} (hEg : Integrable Eg (volume.restrict (Ω : Set (Fin n → ℝ))))
    {w : ℕ → SobolevSpace Ω p}
    {C : ℝ}
    (hC : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w j).value x) atTop (𝓝 (u x)))
    (hG : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => WithLp.ofLp ((w j).grad x)) atTop (𝓝 (G x)))
    (hum : AEStronglyMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    {χ : (Fin n → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχb : ∀ x, |χ x| ≤ 1) :
Tendsto (fun N : ℕ =>
      (∫ x in (Ω : Set (Fin n → ℝ)), f x * (max (-1) (min 0 (u x + (N : ℝ))) * χ x)) +
      (∫ x in (Ω : Set (Fin n → ℝ)), max (-1) (min 0 (u x + (N : ℝ))) *
        dot (g x - a x (G x)) (fun i => fderiv ℝ χ x (Pi.single i 1))) +
      ∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (1 - (N : ℝ) - u x)) * Eg x) atTop (𝓝 0) := by
  -- the far-tail level
  obtain ⟨hIχ, -, -⟩ := DE1_tendsto_flux_sub hn hΩ hp hpn ha hΛ hk₀ hgrow hC hu hG hg
    (h := fun _ => (1 : ℝ)) continuous_const (Ch := 1) (fun _ => by norm_num) hχ hχc
  have hIχ' : Integrable (fun x => dot (g x - a x (G x)) (fun i => fderiv ℝ χ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hIχ.neg.congr (Eventually.of_forall fun x => by
      simp only [Pi.neg_apply]
      rw [dot_sub_left, dot_sub_left]
      ring)
  have hfχ : Integrable (fun x => f x * χ x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hf hχ.continuous.aestronglyMeasurable
      (Eventually.of_forall hχb)).congr (Eventually.of_forall fun x => by ring)
  have hθc : ∀ N : ℕ, Continuous (fun t : ℝ => max (-1) (min 0 (t + (N : ℝ)))) := fun N =>
    continuous_const.max (continuous_const.min (continuous_id.add continuous_const))
  have hθb : ∀ (N : ℕ) (t : ℝ), |max (-1) (min 0 (t + (N : ℝ)))| ≤ 1 := fun N t =>
    abs_le.2 ⟨((DE1_theta N).2.2.1 t).1, by linarith [((DE1_theta N).2.2.1 t).2]⟩
  have h1 : Tendsto (fun N : ℕ => ∫ x in (Ω : Set (Fin n → ℝ)),
      max (-1) (min 0 (u x + (N : ℝ))) * (f x * χ x)) atTop (𝓝 0) :=
    DE1_tendsto_vanish (hN := fun N t => max (-1) (min 0 (t + (N : ℝ)))) hum hθc hθb
      DE1_theta_tendsto hfχ
  have h2 : Tendsto (fun N : ℕ => ∫ x in (Ω : Set (Fin n → ℝ)),
      max (-1) (min 0 (u x + (N : ℝ))) *
        dot (g x - a x (G x)) (fun i => fderiv ℝ χ x (Pi.single i 1))) atTop (𝓝 0) :=
    DE1_tendsto_vanish (hN := fun N t => max (-1) (min 0 (t + (N : ℝ)))) hum hθc hθb
      DE1_theta_tendsto hIχ'
  have h3 : Tendsto (fun N : ℕ => ∫ x in (Ω : Set (Fin n → ℝ)),
      max 0 (min 1 (1 - (N : ℝ) - u x)) * Eg x) atTop (𝓝 0) :=
    DE1_tendsto_vanish (hN := fun N t => max 0 (min 1 (1 - (N : ℝ) - t))) hum
      (fun N => (DE1_mcut N).1)
      (fun N t => abs_le.2 ⟨by linarith [((DE1_mcut N).2.1 t).1], ((DE1_mcut N).2.1 t).2⟩)
      DE1_mcut_tendsto hEg
  have h4 := (h1.add h2).add h3
  rw [add_zero, add_zero] at h4
  refine h4.congr fun N => ?_
  have e : ∫ x in (Ω : Set (Fin n → ℝ)), max (-1) (min 0 (u x + (N : ℝ))) * (f x * χ x) =
      ∫ x in (Ω : Set (Fin n → ℝ)), f x * (max (-1) (min 0 (u x + (N : ℝ))) * χ x) :=
    integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [e]


end PLaplace.DMOP

end
