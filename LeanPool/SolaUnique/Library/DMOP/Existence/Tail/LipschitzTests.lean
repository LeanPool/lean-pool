/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
public import LeanPool.SolaUnique.Frozen.Definitions
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ProductTermLimits
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Common.ScalarComposition
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation

/-!
# Passage to Lipschitz tests

Averaged difference quotients extend the product identity from tests with
continuous derivative to all admissible Lipschitz tests.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

open scoped ContDiff

/-- Difference quotients of a Lipschitz `h` constant off `[-M, M]`: for `0 < ε ≤ 1`,
`h_ε(t) = ε⁻¹ ∫_t^{t+ε} h` is `L`-Lipschitz, `L ε`-close to `h`, has the continuous derivative
`(h(t+ε) - h(t))/ε`, and is constant on `[M, ∞)` (value `h(M)`) and on `(-∞, -(M+1)]` (value
`h(-M)`). -/
theorem DE1_diffQuot {h : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L h) {M : ℝ}
    (hhM : ∀ t, M ≤ t → h t = h M) (hhm : ∀ t, t ≤ -M → h t = h (-M)) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ hε : ℝ → ℝ, LipschitzWith L hε ∧ (∀ t, |hε t - h t| ≤ L * ε) ∧
      (∀ t, deriv hε t = (h (t + ε) - h t) / ε) ∧ Continuous (deriv hε) ∧
      (∀ t, M ≤ t → hε t = h M) ∧ (∀ t, t ≤ -(M + 1) → hε t = h (-M)) := by
  have hc := hL.continuous
  have hH : ∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, h s) (h t) t := fun t =>
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hint : ∀ a b : ℝ, IntervalIntegrable h volume a b := fun a b =>
    hc.intervalIntegrable a b
  obtain ⟨hq, hqd⟩ : ∃ hq : ℝ → ℝ, hq = fun t => ε⁻¹ * ∫ s in t..t + ε, h s := ⟨_, rfl⟩
  have e1 : ∀ t, hq t = ε⁻¹ * ((∫ s in (0 : ℝ)..t + ε, h s) - ∫ s in (0 : ℝ)..t, h s) :=
    fun t => by rw [hqd, intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)]
  have hd : ∀ t, HasDerivAt hq ((h (t + ε) - h t) / ε) t := by
    intro t
    have h1 : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t + ε, h s) (h (t + ε)) t :=
      (hH (t + ε)).comp_add_const t ε
    have h2 := (h1.sub (hH t)).const_mul ε⁻¹
    have e2 : hq = fun y => ε⁻¹ * ((fun t => ∫ s in (0 : ℝ)..t + ε, h s) -
        fun t => ∫ s in (0 : ℝ)..t, h s) y := funext fun y => e1 y
    rw [e2, div_eq_inv_mul]
    exact h2
  have hderiv : ∀ t, deriv hq t = (h (t + ε) - h t) / ε := fun t => (hd t).deriv
  have hdb : ∀ t, |(h (t + ε) - h t) / ε| ≤ L := fun t => by
    have := hL.dist_le_mul (t + ε) t
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε] at this
    rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
    exact this
  refine ⟨hq, ?_, ?_, hderiv, ?_, ?_, ?_⟩
  · refine lipschitzWith_of_nnNorm_deriv_le (fun t => (hd t).differentiableAt) fun t => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, hderiv, Real.norm_eq_abs]
    exact hdb t
  · intro t
    have h1 : hq t - h t = ε⁻¹ * ∫ s in t..t + ε, (h s - h t) := by
      rw [hqd, intervalIntegral.integral_sub (hint _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
    have h2 : ‖∫ s in t..t + ε, (h s - h t)‖ ≤ (L * ε) * |t + ε - t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [Set.uIoc_of_le (by linarith)] at hs
      have := hL.dist_le_mul s t
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (show (0 : ℝ) ≤ s - t by linarith [hs.1])]
        at this
      rw [Real.norm_eq_abs]
      exact this.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) L.val_nonneg)
    rw [add_sub_cancel_left, abs_of_pos hε, Real.norm_eq_abs] at h2
    rw [h1, abs_mul, abs_inv, abs_of_pos hε]
    calc ε⁻¹ * |∫ s in t..t + ε, (h s - h t)| ≤ ε⁻¹ * (L * ε * ε) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hε.le)
      _ = L * ε := by field_simp
  · rw [show deriv hq = fun t => (h (t + ε) - h t) / ε from funext hderiv]
    exact ((hc.comp (continuous_id.add continuous_const)).sub hc).div_const ε
  · intro t ht
    rw [hqd]
    simp only
    rw [intervalIntegral.integral_congr (g := fun _ => h M) fun s hs => by
      rw [Set.uIcc_of_le (by linarith)] at hs
      exact hhM s (ht.trans hs.1), intervalIntegral.integral_const, smul_eq_mul,
      add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  · intro t ht
    rw [hqd]
    simp only
    rw [intervalIntegral.integral_congr (g := fun _ => h (-M)) fun s hs => by
      rw [Set.uIcc_of_le (by linarith)] at hs
      exact hhm s (by linarith [hs.2]), intervalIntegral.integral_const, smul_eq_mul,
      add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]

/-- If `c φ` and `T_M u` are values of elements of `W^{1,p}_0(Ω)`, then so is `k(u) φ` for every
Lipschitz `k` with `k(0) = c`, constant on `[M, ∞)` and on `(-∞, -M]`:
`k(u) φ = (k - c)(T_M u) φ + c φ` (`DE1_comp_mul_mem_zero`). -/
theorem DE1_mul_mem_zero_of_const {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {φ : (Fin n → ℝ) → ℝ} {Gφ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : MemSobolev Ω p Fact.out φ Gφ)
    (hφb : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) {c : ℝ}
    (hc : ∃ z ∈ zeroTraceSubspace Ω p,
      z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => c * φ x))
    {u : (Fin n → ℝ) → ℝ} {M : ℝ} (hM : 0 < M) (V : SobolevSpace Ω p)
    (hV : V ∈ zeroTraceSubspace Ω p)
    (hVu : V.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc M hM (u x)))
    {k : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L k) (hk0 : k 0 = c)
    (hkM : ∀ t, M ≤ t → k t = k M) (hkm : ∀ t, t ≤ -M → k t = k (-M)) :
    ∃ z ∈ zeroTraceSubspace Ω p,
      z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => k (u x) * φ x) := by
  obtain ⟨k', hk'⟩ : ∃ k' : ℝ → ℝ, k' = fun t => k t - k 0 := ⟨_, rfl⟩
  have hL' : LipschitzWith L k' := LipschitzWith.of_dist_le_mul fun s t => by
    rw [hk', dist_sub_right]
    exact hL.dist_le_mul s t
  have h'0 : k' 0 = 0 := by
    rw [hk']
    exact sub_self _
  have hb : ∀ t, |k' t| ≤ L * M := fun t => by
    have e1 := hL.dist_le_mul (trunc M hM t) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero, comp_trunc_eq_of_constOutside hM hkM hkm] at e1
    rw [hk']
    exact e1.trans (mul_le_mul_of_nonneg_left (abs_trunc_le_both M hM t).2 L.val_nonneg)
  obtain ⟨z1, hz1, hz1v⟩ := DE1_comp_mul_mem_zero hΩ hp hL' h'0 hb hφ hφb V hV
  obtain ⟨z0, hz0, hz0v⟩ := hc
  refine ⟨z1 + z0, add_mem hz1 hz0, ?_⟩
  have e1 : (z1 + z0).value = z1.value + z0.value := rfl
  filter_upwards [e1 ▸ Lp.coeFn_add z1.value z0.value, hz1v, hz0v, hVu] with x hx1 hx2 hx3 hx4
  rw [hx1, Pi.add_apply, hx2, hx3, hx4, hk']
  simp only
  rw [comp_trunc_eq_of_constOutside hM hkM hkm, hk0]
  ring

private theorem DE1_shifted_lipschitz_approximation {h : ℝ → ℝ} {L : NNReal}
    (hL : LipschitzWith L h) {M : ℝ} (hM : 0 < M)
    (hhM : ∀ t, M ≤ t → h t = h M) (hhm : ∀ t, t ≤ -M → h t = h (-M)) :
    ∃ k : ℕ → ℝ → ℝ,
      (∀ m, LipschitzWith L (k m)) ∧
      (∀ m, k m 0 = h 0) ∧
      (∀ m, Continuous (deriv (k m))) ∧
      (∀ m t, M + 1 ≤ t → k m t = k m (M + 1)) ∧
      (∀ m t, t ≤ -(M + 1) → k m t = k m (-(M + 1))) ∧
      (∀ t, Tendsto (fun m => k m t) atTop (𝓝 (h t))) ∧
      (∀ m t, |k m t| ≤ (|h 0| + L * M) + 2 * L) ∧
      (∀ m t, |deriv (k m) t| ≤ L) ∧
      (∀ m t, M + 1 ≤ |t| → deriv (k m) t = 0) ∧
      (∀ t, DifferentiableAt ℝ h t →
        Tendsto (fun m => deriv (k m) t) atTop (𝓝 (deriv h t))) := by
  have hCh := abs_le_of_lipschitz_constOutside hL hM hhM hhm
  have hεpos : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 2) := fun m => by positivity
  have hε1 : ∀ m : ℕ, 1 / ((m : ℝ) + 2) ≤ 1 := fun m => by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  choose hq hqL hqc hqd hqcont hqtop hqbot using fun m : ℕ =>
    DE1_diffQuot hL hhM hhm (hεpos m) (hε1 m)
  obtain ⟨k, hkd⟩ : ∃ k : ℕ → ℝ → ℝ, k = fun m t => hq m t - hq m 0 + h 0 := ⟨_, rfl⟩
  have hkL : ∀ m, LipschitzWith L (k m) := fun m => LipschitzWith.of_dist_le_mul fun s t => by
    rw [hkd]
    simp only
    rw [dist_add_right, dist_sub_right]
    exact (hqL m).dist_le_mul s t
  have hkderiv : ∀ m t, deriv (k m) t = (h (t + 1 / ((m : ℝ) + 2)) - h t) / (1 / ((m : ℝ) + 2)) :=
    fun m t => by
      rw [hkd]
      simp only
      rw [deriv_add_const, deriv_sub_const, hqd m t]
  have hkcont : ∀ m, Continuous (deriv (k m)) := fun m => by
    rw [show deriv (k m) = deriv (hq m) from funext fun t => by rw [hkderiv, hqd]]
    exact hqcont m
  have hktop : ∀ m t, M + 1 ≤ t → k m t = k m (M + 1) := fun m t ht => by
    rw [hkd]
    simp only
    rw [hqtop m t (by linarith), hqtop m (M + 1) (by linarith)]
  have hkbot : ∀ m t, t ≤ -(M + 1) → k m t = k m (-(M + 1)) := fun m t ht => by
    rw [hkd]
    simp only
    rw [hqbot m t ht, hqbot m (-(M + 1)) le_rfl]
  have hkclose : ∀ m t, |k m t - h t| ≤ 2 * L * (1 / ((m : ℝ) + 2)) := fun m t => by
    rw [hkd]
    simp only
    have h1 := hqc m t
    have h2 := hqc m 0
    rw [show hq m t - hq m 0 + h 0 - h t = (hq m t - h t) - (hq m 0 - h 0) by ring]
    refine (abs_sub _ _).trans ?_
    linarith
  have hεlim : Tendsto (fun m : ℕ => 2 * (L : ℝ) * (1 / ((m : ℝ) + 2))) atTop (𝓝 0) := by
    have : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr
        fun m => by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
    simpa using this.const_mul (2 * (L : ℝ))
  have hkpt : ∀ t, Tendsto (fun m => k m t) atTop (𝓝 (h t)) := fun t => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun m => norm_nonneg _) (fun m => by
      rw [Real.norm_eq_abs]
      exact hkclose m t) hεlim
  have hkb : ∀ m t, |k m t| ≤ (|h 0| + L * M) + 2 * L := fun m t => by
    have h1 := hkclose m t
    have h2 := hCh t
    have h3 : 2 * (L : ℝ) * (1 / ((m : ℝ) + 2)) ≤ 2 * L :=
      mul_le_of_le_one_right (by positivity) (hε1 m)
    have h4 := abs_sub_abs_le_abs_sub (k m t) (h t)
    linarith
  -- the derivatives: bounded, zero off `(-(M+1), M+1)`, convergent where `h` is differentiable
  have hkdb : ∀ m t, |deriv (k m) t| ≤ L := fun m t => by
    rw [← Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitz (hkL m)
  have hkd0 : ∀ m t, M + 1 ≤ |t| → deriv (k m) t = 0 := fun m t ht => by
    rw [hkderiv]
    have hε := hεpos m
    have hε' := hε1 m
    rcases le_abs'.1 ht with ht' | ht'
    · rw [hhm t (by linarith), hhm _ (by linarith), sub_self, zero_div]
    · rw [hhM t (by linarith), hhM _ (by linarith), sub_self, zero_div]
  have hkdlim : ∀ t, DifferentiableAt ℝ h t →
      Tendsto (fun m => deriv (k m) t) atTop (𝓝 (deriv h t)) := fun t hdt => by
    have hs := hasDerivAt_iff_tendsto_slope.1 hdt.hasDerivAt
    have hεlim' : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      have := hεlim.const_mul (1 / (2 * (L : ℝ) + 1))
      have hc : ∀ m : ℕ, 1 / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) := fun m =>
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact squeeze_zero (fun m => (hεpos m).le) hc
        (tendsto_one_div_add_atTop_nhds_zero_nat)
    have ht : Tendsto (fun m : ℕ => t + 1 / ((m : ℝ) + 2)) atTop (𝓝[≠] t) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
      · simpa using (tendsto_const_nhds (x := t)).add hεlim'
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [hεpos m]
    refine (hs.comp ht).congr fun m => ?_
    rw [Function.comp_apply, slope_def_field, hkderiv, add_sub_cancel_left]
  have hk0 : ∀ m, k m 0 = h 0 := fun m => by rw [hkd]; simp
  exact ⟨k, hkL, hk0, hkcont, hktop, hkbot, hkpt, hkb, hkdb, hkd0, hkdlim⟩

section ProductOfSmooth

variable {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    (hdiff : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → μd.totalVariation E = 0)
    {f : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hrepr : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      μd.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      Integrable (fun x => f x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μd =
        (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hrep : TruncationRep hn Ω hΩ p hp u G U)
    (hTk : ∀ (k : ℝ) (hk : 0 < k), ∃ V ∈ zeroTraceSubspace Ω p,
      V.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) ∧
      (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator G)

include hn Ω hΩ p hp ha hk₀ hgrow hdiff hf hg hrepr hrep hTk

/-- From `h` with continuous derivative to Lipschitz `h`: if the product identity of the limit
holds for every Lipschitz `k` with continuous `k'` (hypothesis `HS`), it holds for every Lipschitz
`h` constant off `[-M, M]` with `h(u) φ ∈ W^{1,p}_0(Ω)`. Apply `HS` to the shifted difference
quotients `k_m = h_{ε_m} - h_{ε_m}(0) + h(0)` (`DE1_diffQuot`, constant off `[-(M+1), M+1]`) and
pass to the limit: `k_m → h` uniformly, `k_m' → h'` at every point where `h` is differentiable,
which
is a.e. (Rademacher), and `G = 0` a.e. where `u` takes values in the exceptional null set
(vanishing of the weak gradient on null preimages). The
diffuse terms are rewritten with `DE1_diffuse_product`. -/
theorem DE1_product_of_smooth
    {φ : (Fin n → ℝ) → ℝ} {Gφ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : MemSobolev Ω p Fact.out φ Gφ)
    (hφb : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hφc : ContinuousOn φ (Ω : Set (Fin n → ℝ)))
    (hflux : Integrable (fun x => dot (a x (G x)) (Gφ x)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (HS : ∀ (k : ℝ → ℝ) (Lk : NNReal) (Mk : ℝ), 0 < Mk → LipschitzWith Lk k →
      Continuous (deriv k) → (∀ t, Mk ≤ t → k t = k Mk) → (∀ t, t ≤ -Mk → k t = k (-Mk)) →
      (∃ z ∈ zeroTraceSubspace Ω p,
        z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => k (u x) * φ x)) →
      (∫ x in (Ω : Set (Fin n → ℝ)), deriv k (u x) * φ x * dot (a x (G x)) (G x)) +
          ∫ x in (Ω : Set (Fin n → ℝ)), k (u x) * dot (a x (G x)) (Gφ x) =
        (∫ᵛ x, k ((max ((-Mk : ℝ) : EReal) (min (Mk : EReal) (U (x : Fin n → ℝ)))).toReal) *
            φ x ∂<•μd) +
          k Mk * (∫ x, φ (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) -
          k (-Mk) * ∫ x, φ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)))
    {h : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L h) {M : ℝ} (hM : 0 < M)
    (hhM : ∀ t, M ≤ t → h t = h M) (hhm : ∀ t, t ≤ -M → h t = h (-M))
    (hz : ∃ z ∈ zeroTraceSubspace Ω p,
      z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h (u x) * φ x)) :
    (∫ x in (Ω : Set (Fin n → ℝ)), deriv h (u x) * φ x * dot (a x (G x)) (G x)) +
        ∫ x in (Ω : Set (Fin n → ℝ)), h (u x) * dot (a x (G x)) (Gφ x) =
      (∫ᵛ x, h ((max ((-M : ℝ) : EReal) (min (M : EReal) (U (x : Fin n → ℝ)))).toReal) *
          φ x ∂<•μd) +
        h M * (∫ x, φ (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) -
        h (-M) * ∫ x, φ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  obtain ⟨Cφ, hCφ0, hCφ⟩ : ∃ Cφ : ℝ, 0 ≤ Cφ ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |φ x| ≤ Cφ :=
    ⟨_, lpNorm_nonneg, (ae_le_lpNorm_exponent_top hφb).mono fun x hx => by
      rwa [Real.norm_eq_abs] at hx⟩
  have hCh := abs_le_of_lipschitz_constOutside hL hM hhM hhm
  have hM1 : (0 : ℝ) < M + 1 := by linarith
  -- `h(0) φ ∈ W^{1,p}_0(Ω)`
  obtain ⟨V, hV0, hVv, -⟩ := hTk M hM
  obtain ⟨z0, hz00, hz0v⟩ := DE1_mul_mem_zero_of_trunc hΩ hp hL hM hhM hhm hφ hφb V hV0 hVv hz
    0 (zero_mem _)
  have hc0 : ∃ z ∈ zeroTraceSubspace Ω p,
      z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h 0 * φ x) := by
    refine ⟨z0, hz00, ?_⟩
    have e0 : (0 : SobolevSpace Ω p).value = 0 := rfl
    filter_upwards [hz0v, e0 ▸ Lp.coeFn_zero ℝ (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ)))] with x h1 h2
    rw [h1, h2]
    rfl
  -- `T_{M+1} u`
  obtain ⟨V', hV'0, hV'v, hV'g⟩ := hTk (M + 1) hM1
  -- the shifted difference quotients `k_m`
  obtain ⟨k, hkL, hk0, hkcont, hktop, hkbot, hkpt, hkb, hkdb, hkd0, hkdlim⟩ :=
    DE1_shifted_lipschitz_approximation hL hM hhM hhm
  have hkz : ∀ m, ∃ z ∈ zeroTraceSubspace Ω p,
      z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => k m (u x) * φ x) := fun m =>
    DE1_mul_mem_zero_of_const hΩ hp hφ hφb hc0 hM1 V' hV'0 hV'v (hkL m)
      (hk0 m) (hktop m) (hkbot m)
  have hid := fun m => HS (k m) L (M + 1) hM1 (hkL m) (hkcont m) (hktop m) (hkbot m) (hkz m)
  -- uniform convergence `k_m → h`
  -- the weak gradient vanishes a.e. on the preimage of the null exceptional set of `h`
  have hN : volume {t : ℝ | ¬ DifferentiableAt ℝ h t} = 0 := ae_iff.1 hL.ae_differentiableAt
  have hst := grad_zero_on_null_preimage hp1 (DE1_memSobolevLoc hp1 V') hN
  have hGz : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |u x| < M + 1 →
      ¬ DifferentiableAt ℝ h (u x) → G x = 0 := by
    filter_upwards [hst, hV'v, hV'g] with x h1 h2 h3 hux hnd
    have hv : V'.value x = u x := by rw [h2, DE1_trunc_of_abs_le hM1 hux.le]
    have h4 := h1 (by rw [hv]; exact hnd)
    rw [Set.indicator_of_mem (show x ∈ {x | |u x| < M + 1} from hux)] at h3
    rw [← h3]
    funext i
    exact congrFun h4 i
  -- integrable dominating functions on `{|u| < M + 1}`
  have hA' := DE1_memLp_flux hp ha hk₀ hgrow V'
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    hpq.ennrealOfReal
  have hE1 : Integrable (fun x => (L : ℝ) * Cφ * (len (a x (WithLp.ofLp (V'.grad x))) *
      ‖V'.grad x‖)) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hA'.integrable_mul (Lp.memLp V'.grad).norm).const_mul _
  have hE2 : Integrable (fun x => Cφ * L * |dot (g x) (WithLp.ofLp (V'.grad x))|)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_dot hp hg (memSobolev_of_sobolevSpace V').2.1).abs.const_mul _
  have hum : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))) := hrep.1
  have hGm : AEStronglyMeasurable G (volume.restrict (Ω : Set (Fin n → ℝ))) := hrep.2.1
  have hdkm : ∀ m, AEStronglyMeasurable (fun x => deriv (k m) (u x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun m =>
    ((hkcont m).measurable.comp_aemeasurable hum).aestronglyMeasurable
  have hkm : ∀ m, AEStronglyMeasurable (fun x => k m (u x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun m =>
    ((hkL m).continuous.measurable.comp_aemeasurable hum).aestronglyMeasurable
  -- (1) the energy term
  have hT1 : Tendsto (fun m => ∫ x in (Ω : Set (Fin n → ℝ)), deriv (k m) (u x) * φ x *
      dot (a x (G x)) (G x)) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), deriv h (u x) * φ x * dot (a x (G x)) (G x))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun m => ((hdkm m).mul
      hφb.aestronglyMeasurable).mul (continuous_dot.comp_aestronglyMeasurable
        ((aestronglyMeasurable_caratheodory_comp ha hGm).prodMk hGm))) hE1 (fun m => ?_) ?_
    · filter_upwards [hCφ, hV'g] with x hx hxV
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      by_cases hux : |u x| < M + 1
      · rw [Set.indicator_of_mem (show x ∈ {x | |u x| < M + 1} from hux)] at hxV
        have h2 : |dot (a x (G x)) (G x)| ≤ len (a x (WithLp.ofLp (V'.grad x))) * ‖V'.grad x‖ := by
          rw [norm_ofLp_eq_len, hxV]
          exact abs_dot_le _ _
        calc |deriv (k m) (u x)| * |φ x| * |dot (a x (G x)) (G x)|
            ≤ L * Cφ * (len (a x (WithLp.ofLp (V'.grad x))) * ‖V'.grad x‖) :=
              mul_le_mul (mul_le_mul (hkdb m _) hx (abs_nonneg _) L.val_nonneg) h2 (abs_nonneg _)
                (mul_nonneg L.val_nonneg hCφ0)
          _ = _ := rfl
      · rw [hkd0 m _ (not_lt.1 hux), abs_zero, zero_mul, zero_mul]
        exact mul_nonneg (mul_nonneg L.val_nonneg hCφ0) (mul_nonneg (len_nonneg _) (norm_nonneg _))
    · filter_upwards [hGz] with x hx
      by_cases hux : |u x| < M + 1
      · by_cases hd : DifferentiableAt ℝ h (u x)
        · exact ((hkdlim _ hd).mul_const _).mul_const _
        · have hG0 := hx hux hd
          simp only [hG0, dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
          exact tendsto_const_nhds
      · simp only [hkd0 _ _ (not_lt.1 hux), deriv_eq_zero_of_constOutside hhM hhm
          (show M ≤ |u x| by linarith [not_lt.1 hux]), zero_mul]
        exact tendsto_const_nhds
  -- (2) the flux term
  have hT2 : Tendsto (fun m => ∫ x in (Ω : Set (Fin n → ℝ)), k m (u x) *
      dot (a x (G x)) (Gφ x)) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), h (u x) * dot (a x (G x)) (Gφ x))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun m => (hkm m).mul
      hflux.aestronglyMeasurable) (hflux.abs.const_mul ((|h 0| + L * M) + 2 * L))
      (fun m => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hkb m _) (abs_nonneg _)
    · exact (hkpt _).mul_const _
  -- (3) the diffuse terms
  have hDm := fun m => (DE1_diffuse_product hn Ω hΩ p hp hdiff hf hg hrepr hrep hφ hφb hφc
    (hkL m) hM1 (hktop m) (hkbot m) (hkz m)).2.2.2
  have hD := (DE1_diffuse_product hn Ω hΩ p hp hdiff hf hg hrepr hrep hφ hφb hφc hL hM hhM hhm
    hz).2.2.2
  have hA : Tendsto (fun m => ∫ x in (Ω : Set (Fin n → ℝ)), f x * (k m (u x) * φ x)) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), f x * (h (u x) * φ x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => |f x| * (((|h 0| + L * M) + 2 * L) * Cφ))
      (fun m => hf.aestronglyMeasurable.mul ((hkm m).mul hφb.aestronglyMeasurable))
      (hf.abs.mul_const _) (fun m => ?_) (Eventually.of_forall fun x => ?_)
    · filter_upwards [hCφ] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hkb m _) hx (abs_nonneg _)
        ((abs_nonneg _).trans (hkb m 0))) (abs_nonneg _)
    · exact ((hkpt _).mul_const _).const_mul _
  have hB : Tendsto (fun m => ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (k m (u x) • Gφ x)) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (h (u x) • Gφ x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ((|h 0| + L * M) + 2 * L) * |dot (g x) (Gφ x)|)
      (fun m => continuous_dot.comp_aestronglyMeasurable (hg.aestronglyMeasurable.prodMk
        ((hkm m).smul hφ.2.1.aestronglyMeasurable)))
      ((DE1_integrable_dot hp hg hφ.2.1).abs.const_mul _) (fun m => Eventually.of_forall
        fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [dot_smul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hkb m _) (abs_nonneg _)
    · simp only [dot_smul]
      exact (hkpt _).mul_const _
  have hC : Tendsto (fun m => ∫ x in (Ω : Set (Fin n → ℝ)),
      dot (g x) (φ x • (deriv (k m) (u x) • G x))) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (φ x • (deriv h (u x) • G x)))) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun m => continuous_dot.comp_aestronglyMeasurable (hg.aestronglyMeasurable.prodMk
        (hφb.aestronglyMeasurable.smul ((hdkm m).smul hGm)))) hE2 (fun m => ?_) ?_
    · filter_upwards [hCφ, hV'g] with x hx hxV
      rw [dot_smul, dot_smul, Real.norm_eq_abs, abs_mul, abs_mul]
      by_cases hux : |u x| < M + 1
      · rw [Set.indicator_of_mem (show x ∈ {x | |u x| < M + 1} from hux)] at hxV
        rw [← hxV]
        calc |φ x| * (|deriv (k m) (u x)| * |dot (g x) (WithLp.ofLp (V'.grad x))|)
            ≤ Cφ * (L * |dot (g x) (WithLp.ofLp (V'.grad x))|) :=
              mul_le_mul hx (mul_le_mul_of_nonneg_right (hkdb m _) (abs_nonneg _))
                (by positivity) hCφ0
          _ = _ := by ring
      · rw [hkd0 m _ (not_lt.1 hux), abs_zero, zero_mul, mul_zero]
        positivity
    · filter_upwards [hGz] with x hx
      simp only [dot_smul]
      by_cases hux : |u x| < M + 1
      · by_cases hd : DifferentiableAt ℝ h (u x)
        · exact ((hkdlim _ hd).mul_const _).const_mul _
        · have hG0 := hx hux hd
          simp only [hG0, dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
          exact tendsto_const_nhds
      · simp only [hkd0 _ _ (not_lt.1 hux), deriv_eq_zero_of_constOutside hhM hhm
          (show M ≤ |u x| by linarith [not_lt.1 hux]), zero_mul, mul_zero]
        exact tendsto_const_nhds
  -- (4) the singular coefficients
  have hS1 : Tendsto (fun m => k m (M + 1)) atTop (𝓝 (h M)) := by
    rw [← hhM (M + 1) (by linarith)]
    exact hkpt _
  have hS2 : Tendsto (fun m => k m (-(M + 1))) atTop (𝓝 (h (-M))) := by
    rw [← hhm (-(M + 1)) (by linarith)]
    exact hkpt _
  -- uniqueness of the limit
  have hL' := hT1.add hT2
  have hR := ((hA.add (hB.add hC)).add (hS1.mul_const
    (∫ x, φ (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))))).sub
    (hS2.mul_const (∫ x, φ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω))))
  have heq := tendsto_nhds_unique (hL'.congr fun m => by rw [hid m, hDm m]) hR
  rw [heq, hD]

end ProductOfSmooth

end PLaplace.DMOP

end
