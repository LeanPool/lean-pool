/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ApproximateData
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.Concentration
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph

/-!
# Energy near the polar carriers

Test with a truncated profile times a capacity cutoff to bound the
truncated energy near each carrier. Reflection treats the negative side.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

open scoped ContDiff

/-- The near-carrier profile `E(t) = min(2M (1 + θ_{L+1}(t)), max(0, min(2M, M - t)))` for
`0 < M < L + 1`: Lipschitz, with values in `[0, 2M]`, zero off `[-(L+M+2), L+M+2]`, and
`E' ≤ 2M θ_{L+1}' - 1_{|t| < M}`. -/
theorem DE1_ecut {L M : ℝ} (hM : 0 < M) (hLM : M < L + 1) :
    LipschitzWith (max (Real.toNNReal (2 * M)) 1) (fun t : ℝ =>
      min (2 * M * (1 + max (-1) (min 0 (t + (L + 1))))) (max 0 (min (2 * M) (M - t)))) ∧
    (∀ t, 0 ≤ min (2 * M * (1 + max (-1) (min 0 (t + (L + 1))))) (max 0 (min (2 * M) (M - t))) ∧
      min (2 * M * (1 + max (-1) (min 0 (t + (L + 1))))) (max 0 (min (2 * M) (M - t))) ≤ 2 * M) ∧
    (∀ t, L + M + 2 ≤ t →
      min (2 * M * (1 + max (-1) (min 0 (t + (L + 1))))) (max 0 (min (2 * M) (M - t))) = 0) ∧
    (∀ t, t ≤ -(L + M + 2) →
      min (2 * M * (1 + max (-1) (min 0 (t + (L + 1))))) (max 0 (min (2 * M) (M - t))) = 0) ∧
    (∀ t, deriv (fun t : ℝ =>
      min (2 * M * (1 + max (-1) (min 0 (t + (L + 1))))) (max 0 (min (2 * M) (M - t)))) t ≤
      2 * M * deriv (fun t : ℝ => max (-1) (min 0 (t + (L + 1)))) t -
        (if |t| < M then 1 else 0)) := by
  obtain ⟨hθl, hθmono, hθb, hθ0, hθm1, hθd, hθd0⟩ := DE1_theta (L + 1)
  have hM2 : (0 : ℝ) ≤ 2 * M := by linarith
  have h1 : LipschitzWith (Real.toNNReal (2 * M))
      (fun t : ℝ => 2 * M * (1 + max (-1) (min 0 (t + (L + 1))))) :=
    LipschitzWith.of_dist_le_mul fun s t => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hM2]
      have h := hθl.dist_le_mul s t
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
      calc |2 * M * (1 + max (-1) (min 0 (s + (L + 1)))) -
            2 * M * (1 + max (-1) (min 0 (t + (L + 1))))|
          = |2 * M * (max (-1) (min 0 (s + (L + 1))) - max (-1) (min 0 (t + (L + 1))))| := by
            congr 1
            ring
        _ = 2 * M * |max (-1) (min 0 (s + (L + 1))) - max (-1) (min 0 (t + (L + 1)))| := by
            rw [abs_mul, abs_of_nonneg hM2]
        _ ≤ 2 * M * |s - t| := mul_le_mul_of_nonneg_left h hM2
  have h2 : LipschitzWith 1 (fun t : ℝ => max 0 (min (2 * M) (M - t))) :=
    ((DE1_lip_const_sub M).const_min (2 * M)).const_max 0
  have hθb' : ∀ t, -1 ≤ max (-1) (min 0 (t + (L + 1))) ∧ max (-1) (min 0 (t + (L + 1))) ≤ 0 :=
    hθb
  refine ⟨h1.min h2, fun t => ⟨le_min (by nlinarith [(hθb' t).1]) (le_max_left _ _),
    (min_le_right _ _).trans (max_le hM2 (min_le_left _ _))⟩, fun t ht => ?_, fun t ht => ?_,
    fun t => ?_⟩
  · rw [min_eq_right (le_trans (max_le (le_refl 0) (min_le_of_right_le (by linarith)))
      (by nlinarith [(hθb' t).1])), max_eq_left (min_le_of_right_le (by linarith))]
  · have e : max (-1) (min 0 (t + (L + 1))) = -1 := hθm1 t (by linarith)
    rw [e]
    simp only [add_neg_cancel, mul_zero]
    exact min_eq_left (le_max_left _ _)
  · rcases lt_or_ge t (-M) with ht | ht
    · -- `E = 2M (1 + θ_{L+1})` near `t`
      have e : (fun t : ℝ =>
          min (2 * M * (1 + max (-1) (min 0 (t + (L + 1))))) (max 0 (min (2 * M) (M - t))))
          =ᶠ[𝓝 t] fun s => 2 * M * (1 + max (-1) (min 0 (s + (L + 1)))) := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        have hs' : s < -M := hs
        rw [min_eq_left (show (2 : ℝ) * M ≤ M - s by linarith), max_eq_right hM2]
        exact min_eq_left (by nlinarith [(hθb' s).2])
      have hd : deriv (fun s : ℝ => 2 * M * (1 + max (-1) (min 0 (s + (L + 1))))) t =
          2 * M * deriv (fun t : ℝ => max (-1) (min 0 (t + (L + 1)))) t := by
        rw [deriv_const_mul_field, deriv_const_add]
      have hnt : ¬ |t| < M := by
        rw [abs_lt]
        intro h
        linarith [h.1]
      rw [e.deriv_eq, hd]
      simp only [hnt, ↓reduceIte, sub_zero, le_refl]
    · -- `E = max(0, min(2M, M - t))` near `t`, nonincreasing, `= M - t` on `(-M, M)`
      have hL1 : -(L + 1) < t := by linarith
      have e : (fun t : ℝ =>
          min (2 * M * (1 + max (-1) (min 0 (t + (L + 1))))) (max 0 (min (2 * M) (M - t))))
          =ᶠ[𝓝 t] fun s => max 0 (min (2 * M) (M - s)) := by
        filter_upwards [Ioi_mem_nhds hL1] with s hs
        have hs' : -(L + 1) < s := hs
        rw [hθ0 s (by linarith), add_zero, mul_one]
        exact min_eq_right (max_le hM2 (min_le_left _ _))
      rw [e.deriv_eq, hθd0 t hL1, mul_zero, zero_sub]
      by_cases htM : |t| < M
      · simp only [htM, ↓reduceIte]
        have e2 : (fun s : ℝ => max 0 (min (2 * M) (M - s))) =ᶠ[𝓝 t] fun s => M - s := by
          have hIoo : Set.Ioo (-M) M ∈ 𝓝 t := Ioo_mem_nhds (abs_lt.1 htM).1 (abs_lt.1 htM).2
          filter_upwards [hIoo] with s hs
          rw [min_eq_right (by linarith [hs.1]), max_eq_right (by linarith [hs.2])]
        rw [e2.deriv_eq, deriv_const_sub, deriv_id'']
      · simp only [htM, ↓reduceIte, neg_zero]
        have hanti : Antitone (fun s : ℝ => max 0 (min (2 * M) (M - s))) := fun s s' hss =>
          max_le_max le_rfl (min_le_min le_rfl (by linarith))
        exact hanti.deriv_nonpos

/-- The near-carrier test (a Lipschitz profile `h ≥ 0`, constant off `[-K, K]`, with
`h' ≤ c θ_{L+1}' - 1_{|t|<M}`, and `ψ ≤ χ`): with `Y = a(x, Dw)·Dw - g·Dw + E_g ≥ 0`,
`∫ ψ 1_{|w|<M} Y ≤ c ∫ θ_{L+1}'(w) χ Y + Lh ∫ ψ E_g + ∫ h(w) (a(x, Dw) - g)·Dψ - ∫ fj h(w) ψ +
H₀ ∫ ρM ψ`. -/
theorem DE1_near_le {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {Eg : (Fin n → ℝ) → ℝ} (hEg : Integrable Eg (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hEg0 : ∀ x, 0 ≤ Eg x)
    (hY : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
      0 ≤ dot (a x z) z - dot (g x) z + Eg x)
    {fj : (Fin n → ℝ) → ℝ} (hfj : Integrable fj (volume.restrict (Ω : Set (Fin n → ℝ))))
    {ρP ρM : (Fin n → ℝ) → NNReal}
    (hρP : Integrable (fun x => (ρP x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hρM : Integrable (fun x => (ρM x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (w : SobolevSpace Ω p)
    (hw : ∀ z : SobolevSpace Ω p, z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), (fj x + (ρP x : ℝ) - (ρM x : ℝ)) * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
    (hT : ∀ (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (w.value x)))
    {χ : (Fin n → ℝ) → ℝ} (hχ : Continuous χ) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ (Ω : Set (Fin n → ℝ))) (hψ0 : ∀ x, 0 ≤ ψ x) (hψχ : ∀ x, ψ x ≤ χ x)
    {L M c H₀ K : ℝ} (hc : 0 ≤ c) (hK : 0 < K) {h : ℝ → ℝ} {Lh : NNReal} (hhl : LipschitzWith Lh h)
    (hhb : ∀ t, 0 ≤ h t ∧ h t ≤ H₀) (hhK : ∀ t, K ≤ t → h t = h K)
    (hhk : ∀ t, t ≤ -K → h t = h (-K))
    (hhd : ∀ t, deriv h t ≤ c * deriv (fun t : ℝ => max (-1) (min 0 (t + (L + 1)))) t -
      (if |t| < M then 1 else 0)) :
    ∫ x in (Ω : Set (Fin n → ℝ)), ψ x * (if |w.value x| < M then
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
          dot (g x) (WithLp.ofLp (w.grad x)) + Eg x else 0) ≤
      c * (∫ x in (Ω : Set (Fin n → ℝ)),
        deriv (fun t : ℝ => max (-1) (min 0 (t + (L + 1)))) (w.value x) * χ x *
          (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
            dot (g x) (WithLp.ofLp (w.grad x)) + Eg x)) +
      (Lh : ℝ) * (∫ x in (Ω : Set (Fin n → ℝ)), ψ x * Eg x) +
      (∫ x in (Ω : Set (Fin n → ℝ)), h (w.value x) *
          dot (a x (WithLp.ofLp (w.grad x)) - g x) (fun i => fderiv ℝ ψ x (Pi.single i 1))) -
      (∫ x in (Ω : Set (Fin n → ℝ)), fj x * (h (w.value x) * ψ x)) +
      H₀ * ∫ x in (Ω : Set (Fin n → ℝ)), (ρM x : ℝ) * ψ x := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨-, -, -, -, -, hθd0, -⟩ := DE1_theta (L + 1)
  set θ : ℝ → ℝ := fun t => max (-1) (min 0 (t + (L + 1))) with hθ
  have hθd : ∀ t, 0 ≤ deriv θ t ∧ deriv θ t ≤ 1 := hθd0
  obtain ⟨V, hV, hVv⟩ := hT K hK
  obtain ⟨hI1, hI2, hE⟩ := DE1_smooth_identity hΩ hp ha hk₀ hgrow w hw hK V hV hVv hhl hhK hhk
    hψ hψc hψs
  obtain ⟨hm, hb, -⟩ := DE1_smooth_mem (p := p) hψ hψc hψs
  obtain ⟨Cψ, hCψ⟩ : ∃ C, ∀ x, |ψ x| ≤ C := by
    obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hψc
    exact ⟨C, fun x => by rw [← Real.norm_eq_abs]; exact hC x⟩
  have hH0 : 0 ≤ H₀ := (hhb 0).1.trans (hhb 0).2
  have hwm : AEStronglyMeasurable (fun x => w.value x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    Lp.aestronglyMeasurable _
  have hhm : AEStronglyMeasurable (fun x => h (w.value x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := hhl.continuous.comp_aestronglyMeasurable hwm
  have hhdm : AEStronglyMeasurable (fun x => deriv h (w.value x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((measurable_deriv h).comp_aemeasurable hwm.aemeasurable).aestronglyMeasurable
  have hθdm : AEStronglyMeasurable (fun x => deriv θ (w.value x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((measurable_deriv θ).comp_aemeasurable hwm.aemeasurable).aestronglyMeasurable
  have hψm : AEStronglyMeasurable ψ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hψ.continuous.aestronglyMeasurable
  have hhd1 : ∀ t, |deriv h t| ≤ Lh := fun t => by
    have h' := norm_deriv_le_of_lipschitz (x₀ := t) hhl
    rwa [Real.norm_eq_abs] at h'
  have hhψ : ∀ x, |h (w.value x) * ψ x| ≤ H₀ * Cψ := fun x => by
    rw [abs_mul, abs_of_nonneg (hhb _).1]
    exact mul_le_mul (hhb _).2 (hCψ x) (abs_nonneg _) hH0
  have hhdψ : ∀ x, |deriv h (w.value x) * ψ x| ≤ Lh * Cψ := fun x => by
    rw [abs_mul]
    exact mul_le_mul (hhd1 _) (hCψ x) (abs_nonneg _) Lh.2
  have hθχ : ∀ x, |deriv θ (w.value x) * χ x| ≤ 1 := fun x => by
    rw [abs_mul, abs_of_nonneg (hθd _).1, abs_of_nonneg (hχ01 x).1]
    nlinarith [(hθd (w.value x)).1, (hθd (w.value x)).2, (hχ01 x).1, (hχ01 x).2]
  have hgDw : Integrable (fun x => dot (g x) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := DE1_integrable_dot hp hg
          (memSobolev_of_sobolevSpace w).2.1
  have hgDψ : Integrable (fun x => dot (g x) (fun i => fderiv ℝ ψ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := DE1_integrable_dot hp hg hm.2.1
  have hdot := DE1_integrable_dot_flux hp ha hk₀ hgrow w
  have hYi : Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
      dot (g x) (WithLp.ofLp (w.grad x)) + Eg x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((hdot.sub hgDw).add hEg).congr (Eventually.of_forall fun x => by
      simp only [Pi.add_apply, Pi.sub_apply])
  -- the integrable pieces
  have i1 : Integrable (fun x => fj x * (h (w.value x) * ψ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hfj (hhm.mul hψm) (Eventually.of_forall hhψ)).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have i2 : Integrable (fun x => (ρP x : ℝ) * (h (w.value x) * ψ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hρP (hhm.mul hψm) (Eventually.of_forall hhψ)).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have i3 : Integrable (fun x => (ρM x : ℝ) * (h (w.value x) * ψ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hρM (hhm.mul hψm) (Eventually.of_forall hhψ)).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have i4 : Integrable (fun x => h (w.value x) * dot (g x) (fun i => fderiv ℝ ψ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul hgDψ hhm (Eventually.of_forall fun x =>
      abs_le.2 ⟨by linarith [(hhb (w.value x)).1], (hhb (w.value x)).2⟩)
  have i5 : Integrable (fun x => deriv h (w.value x) * ψ x * dot (g x) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul hgDw (hhdm.mul hψm) (Eventually.of_forall hhdψ)
  have i6 : Integrable (fun x => deriv θ (w.value x) * χ x *
      (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
        dot (g x) (WithLp.ofLp (w.grad x)) + Eg x)) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul hYi (hθdm.mul hχ.aestronglyMeasurable) (Eventually.of_forall hθχ)
  have i7 : Integrable (fun x => ψ x * Eg x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul hEg hψm (Eventually.of_forall hCψ)
  have i8 : Integrable (fun x => (ρM x : ℝ) * ψ x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hρM hψm (Eventually.of_forall hCψ)).congr
      (Eventually.of_forall fun x => by ring)
  have i9 : Integrable (fun x => ψ x * (if |w.value x| < M then
      dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
        dot (g x) (WithLp.ofLp (w.grad x)) + Eg x else 0))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have hS : MeasurableSet {x : Fin n → ℝ | |w.value x| < M} :=
      measurableSet_lt (continuous_abs.measurable.comp (Lp.stronglyMeasurable w.value).measurable)
        (measurable_const : Measurable fun _ : Fin n → ℝ => M)
    refine (hYi.abs.const_mul Cψ).mono' (hψm.mul ((hYi.aestronglyMeasurable.indicator hS).congr
      (Eventually.of_forall fun x => ?_))) (Eventually.of_forall fun x => ?_)
    · simp only [Set.indicator, Set.mem_ofPred_eq]
    · rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hCψ x) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hCψ x))
      split_ifs
      · exact le_refl _
      · rw [abs_zero]
        exact abs_nonneg _
  -- the identity, split
  have eF : ∫ x in (Ω : Set (Fin n → ℝ)), (fj x + (ρP x : ℝ) - (ρM x : ℝ)) *
      (h (w.value x) * ψ x) = (∫ x in (Ω : Set (Fin n → ℝ)), fj x * (h (w.value x) * ψ x)) +
        (∫ x in (Ω : Set (Fin n → ℝ)), (ρP x : ℝ) * (h (w.value x) * ψ x)) -
        ∫ x in (Ω : Set (Fin n → ℝ)), (ρM x : ℝ) * (h (w.value x) * ψ x) := by
    rw [← DE1_integral_add_sub i1 i2 i3]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have eG : ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x)
      (h (w.value x) • (fun i => fderiv ℝ ψ x (Pi.single i 1)) +
        ψ x • (deriv h (w.value x) • WithLp.ofLp (w.grad x))) =
      (∫ x in (Ω : Set (Fin n → ℝ)), h (w.value x) *
        dot (g x) (fun i => fderiv ℝ ψ x (Pi.single i 1))) +
      ∫ x in (Ω : Set (Fin n → ℝ)), deriv h (w.value x) * ψ x *
        dot (g x) (WithLp.ofLp (w.grad x)) := by
    rw [← integral_add i4 i5]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [dot_add_right, dot_smul, dot_smul, dot_smul]
    ring
  have eA : ∫ x in (Ω : Set (Fin n → ℝ)), h (w.value x) *
      dot (a x (WithLp.ofLp (w.grad x)) - g x) (fun i => fderiv ℝ ψ x (Pi.single i 1)) =
      (∫ x in (Ω : Set (Fin n → ℝ)), h (w.value x) * dot (a x (WithLp.ofLp (w.grad x)))
        (fun i => fderiv ℝ ψ x (Pi.single i 1))) -
      ∫ x in (Ω : Set (Fin n → ℝ)), h (w.value x) *
        dot (g x) (fun i => fderiv ℝ ψ x (Pi.single i 1)) := by
    rw [← integral_sub hI2 i4]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [dot_sub_left]
    ring
  -- the comparison
  have c1 : ∫ x in (Ω : Set (Fin n → ℝ)), ψ x * (if |w.value x| < M then
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
          dot (g x) (WithLp.ofLp (w.grad x)) + Eg x else 0) ≤
      c * (∫ x in (Ω : Set (Fin n → ℝ)), deriv θ (w.value x) * χ x *
          (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
            dot (g x) (WithLp.ofLp (w.grad x)) + Eg x)) +
      (Lh : ℝ) * (∫ x in (Ω : Set (Fin n → ℝ)), ψ x * Eg x) -
      ((∫ x in (Ω : Set (Fin n → ℝ)), deriv h (w.value x) * ψ x *
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x))) -
      (∫ x in (Ω : Set (Fin n → ℝ)), deriv h (w.value x) * ψ x *
        dot (g x) (WithLp.ofLp (w.grad x)))) := by
    have hF1 : Integrable (fun x => c * (deriv θ (w.value x) * χ x *
        (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
          dot (g x) (WithLp.ofLp (w.grad x)) + Eg x))) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      i6.const_mul c
    have hF2 : Integrable (fun x => (Lh : ℝ) * (ψ x * Eg x))
        (volume.restrict (Ω : Set (Fin n → ℝ))) := i7.const_mul _
    have hF3 : Integrable (fun x => deriv h (w.value x) * ψ x *
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
        deriv h (w.value x) * ψ x * dot (g x) (WithLp.ofLp (w.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) := hI1.sub i5
    rw [← integral_sub hI1 i5, ← integral_const_mul, ← integral_const_mul,
      ← DE1_integral_add_sub hF1 hF2 hF3]
    refine integral_mono_ae i9 ((hF1.add hF2).sub hF3) ?_
    filter_upwards [hY] with x hx
    have hYx := hx (WithLp.ofLp (w.grad x))
    set Yx := dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
      dot (g x) (WithLp.ofLp (w.grad x)) + Eg x with hYdef
    have hd := hhd (w.value x)
    have hd1 := hhd1 (w.value x)
    have hθx := hθd (w.value x)
    have hψx := hψ0 x
    have hχx := hψχ x
    have hEx := hEg0 x
    have e : deriv h (w.value x) * ψ x *
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
        deriv h (w.value x) * ψ x * dot (g x) (WithLp.ofLp (w.grad x)) =
        deriv h (w.value x) * ψ x * Yx - deriv h (w.value x) * ψ x * Eg x := by
      rw [hYdef]
      ring
    rw [e]
    have k1 : 0 ≤ (c * deriv θ (w.value x) - (if |w.value x| < M then 1 else 0) -
        deriv h (w.value x)) * (ψ x * Yx) := mul_nonneg (by linarith) (mul_nonneg hψx hYx)
    have k2 : 0 ≤ c * deriv θ (w.value x) * ((χ x - ψ x) * Yx) :=
      mul_nonneg (mul_nonneg hc hθx.1) (mul_nonneg (by linarith) hYx)
    have k3 : 0 ≤ ((Lh : ℝ) + deriv h (w.value x)) * (ψ x * Eg x) :=
      mul_nonneg (by linarith [(abs_le.1 hd1).1]) (mul_nonneg hψx hEx)
    split_ifs with hlt
    · simp only [hlt, ↓reduceIte] at k1
      nlinarith [k1, k2, k3]
    · simp only [hlt, ↓reduceIte] at k1
      nlinarith [k1, k2, k3]
  have c2 : ∫ x in (Ω : Set (Fin n → ℝ)), (ρM x : ℝ) * (h (w.value x) * ψ x) ≤
      H₀ * ∫ x in (Ω : Set (Fin n → ℝ)), (ρM x : ℝ) * ψ x := by
    rw [← integral_const_mul]
    refine integral_mono i3 (i8.const_mul H₀) fun x => ?_
    simp only
    have h1 := (hhb (w.value x)).2
    have h2 := hψ0 x
    have h3 : (0 : ℝ) ≤ ρM x := (ρM x).2
    nlinarith [mul_nonneg h3 h2, mul_nonneg (mul_nonneg h3 h2) (hhb (w.value x)).1]
  have c3 : 0 ≤ ∫ x in (Ω : Set (Fin n → ℝ)), (ρP x : ℝ) * (h (w.value x) * ψ x) :=
    integral_nonneg fun x => mul_nonneg (ρP x).2 (mul_nonneg (hhb _).1 (hψ0 x))
  rw [eA]
  have := hE
  rw [eF, eG] at this
  linarith

/-- The energy of the truncations near the positive carrier is small: for a compact polar `K`
with a neighbourhood `V` of `μm`-measure `≤ η`, the cutoff `χ` around `K` and capacity cutoffs
`ψ_m` of `K`, `∫ ψ_m 1_{|w_j|<M} Y_j ≤ (6M + 2) η` eventually in `j`, for all large `m`
(`DE1_near_le` with the profile `DE1_ecut`, `DE1_tail_le` at a far level, and the limits as in
`DE1_conc_pos`). -/
theorem DE1_near_lim {n : ℕ} (hn : 2 ≤ n) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ)) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} (hΛ : 0 < Λ) {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {f : (Fin n → ℝ) → ℝ} (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    {fj : ℕ → (Fin n → ℝ) → ℝ}
    (hfjm : ∀ j, AEStronglyMeasurable (fj j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfjle : ∀ j x, |fj j x| ≤ |f x|)
    (hfjlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => fj j x) atTop (𝓝 (f x)))
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {Eg : (Fin n → ℝ) → ℝ} (hEg : Integrable Eg (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hEg0 : ∀ x, 0 ≤ Eg x)
    (hY : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
      0 ≤ dot (a x z) z - dot (g x) z + Eg x)
    {μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    {ρP ρM : ℕ → (Fin n → ℝ) → NNReal} (hρMm : ∀ j, Measurable (ρM j))
    (hiP : ∀ j, Integrable (fun x => (ρP j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hiM : ∀ j, Integrable (fun x => (ρM j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hM : Tendsto (fun j => DE1_densityMeasure (ρM j) (hiM j)) atTop (𝓝 μm))
    {w : ℕ → SobolevSpace Ω p}
    (hw : ∀ j (z : SobolevSpace Ω p), z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), (fj j x + (ρP j x : ℝ) - (ρM j x : ℝ)) * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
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
    (hUg : ∀ k : ℝ, 0 < k → ∃ V : SobolevSpace Ω p,
      (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator G)
    {M : ℝ} (hM0 : 0 < M) {η : ℝ} (hη : 0 < η)
    {K : Set (Fin n → ℝ)} (hKc : IsCompact K) (hKp : IsPolar p K) {V : Set (Fin n → ℝ)}
    (hVo : IsOpen V)
    (hVμm : (μm : Measure ↥(Problem.dirichlet.carrier Ω)) (Subtype.val ⁻¹' V) ≤ ENNReal.ofReal η)
    {χ : (Fin n → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ V ∩ (Ω : Set (Fin n → ℝ))) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    {r : ℝ} (hr : 0 < r) (hχ1 : ∀ x ∈ Metric.thickening r K, χ x = 1)
    {ψs : ℕ → (Fin n → ℝ) → ℝ}
    (hψs : ∀ m : ℕ, ContDiff ℝ ∞ (ψs m) ∧ HasCompactSupport (ψs m) ∧
      tsupport (ψs m) ⊆ Metric.thickening (r / ((m : ℝ) + 1)) K ∧
      (∀ x, 0 ≤ ψs m x ∧ ψs m x ≤ 1) ∧ (∀ x ∈ K, ψs m x = 1) ∧
      ∫⁻ x, ENNReal.ofReal (len (fun i => fderiv ℝ (ψs m) x (Pi.single i 1)) ^ p) ≤
        ENNReal.ofReal (1 / ((m : ℝ) + 1))) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ᶠ j in atTop, ∫ x in (Ω : Set (Fin n → ℝ)), ψs m x *
      (if |(w j).value x| < M then
        dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp ((w j).grad x)) -
          dot (g x) (WithLp.ofLp ((w j).grad x)) + Eg x else 0) ≤ (6 * M + 2) * η := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp0 : 0 < p := by linarith
  have hfj : ∀ j, Integrable (fj j) (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    hf.abs.mono' (hfjm j) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact hfjle j x)
  have hT : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) :=
    fun j k hk => by
    obtain ⟨v, hv0, hvv, -⟩ := hC j k hk
    exact ⟨v, hv0, hvv⟩
  have hwm : ∀ j, AEStronglyMeasurable (fun x => (w j).value x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j => Lp.aestronglyMeasurable _
  have hum : AEStronglyMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae atTop hwm hu
  have hrΩ : Metric.thickening r K ⊆ (Ω : Set (Fin n → ℝ)) := fun x hx =>
    (hχs (subset_tsupport _ (by
      rw [Function.mem_support, hχ1 x hx]
      norm_num))).2
  have hK0 : (volume.restrict (Ω : Set (Fin n → ℝ))) K = 0 :=
    measure_mono_null_ae (Eventually.of_forall fun _ h => h)
      (Measure.restrict_le_self.absolutelyContinuous (DE1_volume_eq_zero_of_isPolar hKp))
  have hχb : ∀ x, |χ x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [hχ01 x], (hχ01 x).2⟩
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
  have hR : Tendsto (fun N : ℕ =>
      (∫ x in (Ω : Set (Fin n → ℝ)), f x * (max (-1) (min 0 (u x + (N : ℝ))) * χ x)) +
      (∫ x in (Ω : Set (Fin n → ℝ)), max (-1) (min 0 (u x + (N : ℝ))) *
        dot (g x - a x (G x)) (fun i => fderiv ℝ χ x (Pi.single i 1))) +
      ∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (1 - (N : ℝ) - u x)) * Eg x) atTop (𝓝 0) := by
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
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hR) η hη
  set N₁ : ℕ := N₀ + ⌈M⌉₊ with hN₁
  have hR1 := hN₀ (N₁ + 1) (by omega)
  rw [Real.dist_eq, sub_zero] at hR1
  push_cast at hR1
  have hL0 : (0 : ℝ) ≤ (N₁ : ℝ) := Nat.cast_nonneg _
  have hLM : M < (N₁ : ℝ) + 1 := by
    have h1 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have h2 : (⌈M⌉₊ : ℝ) ≤ (N₁ : ℝ) := by
      rw [hN₁]
      push_cast
      linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
    linarith
  -- the near-carrier profile
  obtain ⟨hEl, hEb, hEK0, hEk0, hEd⟩ := DE1_ecut (L := (N₁ : ℝ)) hM0 hLM
  set E : ℝ → ℝ := fun t => min (2 * M * (1 + max (-1) (min 0 (t + ((N₁ : ℝ) + 1)))))
    (max 0 (min (2 * M) (M - t))) with hEdef
  have hEc : Continuous E := hEl.continuous
  have hEabs : ∀ t, |E t| ≤ 2 * M := fun t => abs_le.2 ⟨by linarith [(hEb t).1], (hEb t).2⟩
  have hk : (0 : ℝ) < (N₁ : ℝ) + M + 2 := by linarith
  obtain ⟨Vk, hVk⟩ := hUg _ hk
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    ((Real.HolderConjugate.conjExponent hp).symm).ennrealOfReal
  have hgl : MemLp (fun x => len (g x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have hE' := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp_memLp' hg
    exact hE'.norm.ae_eq (Eventually.of_forall fun x => by
      simp only
      rw [norm_ofLp_eq_len]
      rfl)
  have hA : MemLp (fun x => 2 * M * (len (a x (WithLp.ofLp (Vk.grad x))) + len (g x)))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((DE1_memLp_flux hp ha hk₀ hgrow Vk).add hgl).const_mul _
  have hA0 : ∀ x, 0 ≤ 2 * M * (len (a x (WithLp.ofLp (Vk.grad x))) + len (g x)) := fun x =>
    mul_nonneg (by linarith) (add_nonneg (len_nonneg _) (len_nonneg _))
  have hDψc : ∀ m, Continuous fun x =>
      (fun i => fderiv ℝ (ψs m) x (Pi.single i 1) : Fin n → ℝ) := fun m =>
    continuous_pi fun i => ((hψs m).1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDψs : ∀ m, HasCompactSupport fun x =>
      (fun i => fderiv ℝ (ψs m) x (Pi.single i 1) : Fin n → ℝ) := fun m =>
    ((hψs m).2.1.fderiv (𝕜 := ℝ)).comp_left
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
  have hGm : AEStronglyMeasurable G (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (PiLp.continuous_ofLp 2
        _).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable _)) hG
  have haGm : AEStronglyMeasurable (fun x => a x (G x) - g x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (aestronglyMeasurable_caratheodory_comp ha hGm).sub hg.aestronglyMeasurable
  have hZ2 : Tendsto (fun m => ∫ x in (Ω : Set (Fin n → ℝ)),
      E (u x) * dot (a x (G x) - g x) (fun i => fderiv ℝ (ψs m) x (Pi.single i 1))) atTop
      (𝓝 0) := by
    have hH : Tendsto (fun m => ∫ x in (Ω : Set (Fin n → ℝ)),
        2 * M * (len (a x (WithLp.ofLp (Vk.grad x))) + len (g x)) *
          len (fun i => fderiv ℝ (ψs m) x (Pi.single i 1))) atTop (𝓝 0) :=
      DE1_tendsto_holder hp hA hA0 hΦ (fun m x => len_nonneg _)
        (fun m => (hψs m).2.2.2.2.2)
    refine squeeze_zero_norm (fun m => ?_) hH
    have hmeas : AEStronglyMeasurable (fun x =>
        E (u x) * dot (a x (G x) - g x) (fun i => fderiv ℝ (ψs m) x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (hEc.comp_aestronglyMeasurable hum).mul (continuous_dot.comp_aestronglyMeasurable
        (haGm.prodMk (hDψc m).aestronglyMeasurable))
    have hpt : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        ‖E (u x) * dot (a x (G x) - g x) (fun i => fderiv ℝ (ψs m) x (Pi.single i 1))‖ ≤
        2 * M * (len (a x (WithLp.ofLp (Vk.grad x))) + len (g x)) *
          len (fun i => fderiv ℝ (ψs m) x (Pi.single i 1)) := by
      filter_upwards [hVk] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hux : |u x| < (N₁ : ℝ) + M + 2
      · have hGx : G x = WithLp.ofLp (Vk.grad x) := by
          rw [hx, Set.indicator_of_mem (show x ∈ {x | |u x| < (N₁ : ℝ) + M + 2} from hux)]
        rw [hGx]
        have h1 := hEabs (u x)
        have h2 := abs_dot_le (a x (WithLp.ofLp (Vk.grad x)) - g x)
          (fun i => fderiv ℝ (ψs m) x (Pi.single i 1))
        have h3 := DE1_len_sub_le (a x (WithLp.ofLp (Vk.grad x))) (g x)
        calc |E (u x)| * |dot (a x (WithLp.ofLp (Vk.grad x)) - g x)
              (fun i => fderiv ℝ (ψs m) x (Pi.single i 1))|
            ≤ 2 * M * ((len (a x (WithLp.ofLp (Vk.grad x))) + len (g x)) *
              len (fun i => fderiv ℝ (ψs m) x (Pi.single i 1))) :=
              mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_right h3 (len_nonneg _)))
                (abs_nonneg _) (by linarith)
          _ = _ := by ring
      · have hS0 : E (u x) = 0 := by
          rcases le_abs'.1 (not_lt.1 hux) with h | h
          · exact hEk0 _ (by linarith)
          · exact hEK0 _ h
        rw [hS0, abs_zero, zero_mul]
        exact mul_nonneg (hA0 x) (len_nonneg _)
    have hAΦ := hA.integrable_mul (hΦ m)
    exact (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (hAΦ.mono' hmeas.norm (hpt.mono fun x hx => by rwa [norm_norm])) hAΦ hpt)
  have hZ1 : Tendsto (fun m => ∫ x in (Ω : Set (Fin n → ℝ)), ψs m x * Eg x) atTop (𝓝 0) :=
    DE1_tendsto_psi_int hKc.isClosed hK0 hr (fun m => (hψs m).1.continuous)
      (fun m => (hψs m).2.2.1) (fun m => (hψs m).2.2.2.1) hEg
  have hfS : Integrable (fun x => f x * E (u x)) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hf (hEc.comp_aestronglyMeasurable hum)
      (Eventually.of_forall fun x => hEabs (u x))).congr (Eventually.of_forall fun x => by
        simp only
        ring)
  have hZ3 : Tendsto (fun m => ∫ x in (Ω : Set (Fin n → ℝ)), f x * (E (u x) * ψs m x)) atTop
      (𝓝 0) := by
    have h := DE1_tendsto_psi_int hKc.isClosed hK0 hr (fun m => (hψs m).1.continuous)
      (fun m => (hψs m).2.2.1) (fun m => (hψs m).2.2.2.1) hfS
    refine h.congr fun m => integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  set Lc : NNReal := max (Real.toNNReal (2 * M)) 1 with hLc
  have hZ := ((hZ1.const_mul (Lc : ℝ)).add hZ2).sub hZ3
  rw [mul_zero, add_zero, sub_zero] at hZ
  obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_atTop.1 hZ) η hη
  refine ⟨m₀, fun m hm => ?_⟩
  have hZ0 := hm₀ m hm
  rw [Real.dist_eq, sub_zero] at hZ0
  obtain ⟨hψ, hψc, hψsupp, hψ01, -, -⟩ := hψs m
  have hψth : tsupport (ψs m) ⊆ Metric.thickening r K := hψsupp.trans (Metric.thickening_mono
    (div_le_self hr.le (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])) K)
  have hψΩ : tsupport (ψs m) ⊆ (Ω : Set (Fin n → ℝ)) := hψth.trans hrΩ
  have hψχ : ∀ x, ψs m x ≤ χ x := fun x => by
    by_cases hx : x ∈ tsupport (ψs m)
    · rw [hχ1 x (hψth hx)]
      exact (hψ01 x).2
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact (hχ01 x).1
  have hψb : ∀ x, |ψs m x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [hψ01 x], (hψ01 x).2⟩
  -- the measure side
  have hχμ : ∫ x, χ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)) ≤ η := by
    have hVm : MeasurableSet (Subtype.val ⁻¹' V : Set ↥(Problem.dirichlet.carrier Ω)) :=
      hVo.measurableSet.preimage measurable_subtype_coe
    calc ∫ x, χ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω))
        ≤ ∫ x, (Subtype.val ⁻¹' V : Set ↥(Problem.dirichlet.carrier Ω)).indicator 1 x
            ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)) := by
          refine integral_mono (Integrable.of_bound
            ((hχ.continuous.comp continuous_subtype_val).aestronglyMeasurable) 1
            (Eventually.of_forall fun x => ?_)) ((integrable_const 1).indicator hVm) fun x => ?_
          · rw [Real.norm_eq_abs]
            exact hχb _
          · by_cases hx : x ∈ (Subtype.val ⁻¹' V : Set ↥(Problem.dirichlet.carrier Ω))
            · rw [Set.indicator_of_mem hx]
              exact (hχ01 _).2
            · rw [Set.indicator_of_notMem hx]
              have hnot : (x : Fin n → ℝ) ∉ tsupport χ := fun h => hx (hχs h).1
              simp only
              rw [image_eq_zero_of_notMem_tsupport hnot]
      _ = (μm : Measure ↥(Problem.dirichlet.carrier Ω)).real
            (Subtype.val ⁻¹' V : Set ↥(Problem.dirichlet.carrier Ω)) := integral_indicator_one hVm
      _ ≤ η := ENNReal.toReal_le_of_le_ofReal hη.le hVμm
  have hψμ : ∫ x, ψs m (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)) ≤
      ∫ x, χ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)) :=
    integral_mono (Integrable.of_bound ((hψ.continuous.comp
        continuous_subtype_val).aestronglyMeasurable)
      1 (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hψb _))
      (Integrable.of_bound ((hχ.continuous.comp continuous_subtype_val).aestronglyMeasurable)
      1 (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hχb _))
      fun x => hψχ _
  -- the limits of the terms
  have hθc' : Continuous (fun t : ℝ => max (-1) (min 0 (t + ((N₁ : ℝ) + 1)))) :=
    continuous_const.max (continuous_const.min (continuous_id.add continuous_const))
  have hθb' : ∀ t : ℝ, |max (-1) (min 0 (t + ((N₁ : ℝ) + 1)))| ≤ 1 := fun t =>
    abs_le.2 ⟨((DE1_theta ((N₁ : ℝ) + 1)).2.2.1 t).1,
      by linarith [((DE1_theta ((N₁ : ℝ) + 1)).2.2.1 t).2]⟩
  have hmb : ∀ (L t : ℝ), |max 0 (min 1 (1 - L - t))| ≤ 1 := fun L t =>
    abs_le.2 ⟨by linarith [((DE1_mcut L).2.1 t).1], ((DE1_mcut L).2.1 t).2⟩
  have x2 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), (ρM j x : ℝ) * χ x) atTop
      (𝓝 (∫ x, χ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)))) :=
    DE1_tendsto_narrow hρMm hiM hM hχ.continuous hχb
  have t8 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), (ρM j x : ℝ) * ψs m x) atTop
      (𝓝 (∫ x, ψs m (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)))) :=
    DE1_tendsto_narrow hρMm hiM hM hψ.continuous hψb
  have y1 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      fj j x * (max (-1) (min 0 ((w j).value x + ((N₁ : ℝ) + 1))) * χ x)) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)),
        f x * (max (-1) (min 0 (u x + ((N₁ : ℝ) + 1))) * χ x))) :=
    DE1_tendsto_fj_mul hf hfjm hfjle hfjlim hwm hu
      (h := fun t => max (-1) (min 0 (t + ((N₁ : ℝ) + 1)))) hθc' hθb'
      hχ.continuous.aestronglyMeasurable hχb
  have y3 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      max (-1) (min 0 ((w j).value x + ((N₁ : ℝ) + 1))) *
        dot (g x - a x (WithLp.ofLp ((w j).grad x))) (fun i => fderiv ℝ χ x (Pi.single i 1)))
      atTop (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), max (-1) (min 0 (u x + ((N₁ : ℝ) + 1))) *
        dot (g x - a x (G x)) (fun i => fderiv ℝ χ x (Pi.single i 1)))) :=
    (DE1_tendsto_flux_sub hn hΩ hp hpn ha hΛ hk₀ hgrow hC hu hG hg
      (h := fun t => max (-1) (min 0 (t + ((N₁ : ℝ) + 1)))) hθc' hθb' hχ hχc).2.2
  have y4 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      max 0 (min 1 (1 - ((N₁ : ℝ) + 1) - (w j).value x)) * Eg x) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (1 - ((N₁ : ℝ) + 1) - u x)) * Eg x)) :=
    DE1_tendsto_comp_mul hwm hu (h := fun t => max 0 (min 1 (1 - ((N₁ : ℝ) + 1) - t)))
      (DE1_mcut _).1 (hmb _) hEg
  have t6 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), E ((w j).value x) *
        dot (a x (WithLp.ofLp ((w j).grad x)) - g x) (fun i => fderiv ℝ (ψs m) x (Pi.single i 1)))
      atTop (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)),
        E (u x) * dot (a x (G x) - g x) (fun i => fderiv ℝ (ψs m) x (Pi.single i 1)))) :=
    (DE1_tendsto_flux_sub hn hΩ hp hpn ha hΛ hk₀ hgrow hC hu hG hg (h := E) hEc hEabs hψ
      hψc).2.1
  have t7 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), fj j x * (E ((w j).value x) * ψs m x))
      atTop (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), f x * (E (u x) * ψs m x))) := by
    have hE1 : ∀ t, |E t / (2 * M)| ≤ 1 := fun t => by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * M), div_le_one (by linarith)]
      exact hEabs t
    have h := DE1_tendsto_fj_mul hf hfjm hfjle hfjlim hwm hu (h := fun t => E t / (2 * M))
      (hEc.div_const _) hE1 hψ.continuous.aestronglyMeasurable hψb
    have h2 := h.const_mul (2 * M)
    have e : ∀ (F : (Fin n → ℝ) → ℝ) (v : (Fin n → ℝ) → ℝ), 2 * M * ∫ x in (Ω : Set (Fin n → ℝ)),
        F x * (E (v x) / (2 * M) * ψs m x) = ∫ x in (Ω : Set (Fin n → ℝ)),
          F x * (E (v x) * ψs m x) := fun F v => by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      field_simp
    simp only [e] at h2
    exact h2
  have hb := ((((((((y1.add x2).add y3).add y4).const_mul (2 * M)).add
    (tendsto_const_nhds (x := (Lc : ℝ) * ∫ x in (Ω : Set (Fin n → ℝ)), ψs m x * Eg x))).add
    t6).sub t7).add (t8.const_mul (2 * M)))
  refine (hb.eventually (gt_mem_nhds (a := (6 * M + 2) * η) ?_)).mono fun j hj => ?_
  · rw [abs_lt] at hR1 hZ0
    nlinarith [hR1.2, hZ0.2, hχμ, hψμ]
  · -- the bound for one index
    have hN := DE1_near_le hΩ hp ha hk₀ hgrow hg hEg hEg0 hY (hfj j) (hiP j) (hiM j) (w j) (hw j)
      (hT j) hχ.continuous hχ01 hψ hψc hψΩ (fun x => (hψ01 x).1) hψχ (L := (N₁ : ℝ))
      (M := M) (c := 2 * M) (H₀ := 2 * M) (K := (N₁ : ℝ) + M + 2) (by linarith) hk hEl hEb
      (fun t ht => by
        rw [show E t = 0 from hEK0 t ht, show E ((N₁ : ℝ) + M + 2) = 0 from hEK0 _ le_rfl])
      (fun t ht => by
        rw [show E t = 0 from hEk0 t ht, show E (-((N₁ : ℝ) + M + 2)) = 0 from hEk0 _ le_rfl])
      hEd
    have hT2 := DE1_tail_le hΩ hp ha hk₀ hgrow hg hEg hEg0 (hfj j) (hiP j) (hiM j) (w j) (hw j)
      (hT j) hχ hχc (hχs.trans Set.inter_subset_right) hχ01
      (show (0 : ℝ) ≤ (N₁ : ℝ) + 1 by linarith)
    have hρP0 : 0 ≤ ∫ x in (Ω : Set (Fin n → ℝ)), (ρP j x : ℝ) *
        (χ x * -max (-1) (min 0 ((w j).value x + ((N₁ : ℝ) + 1)))) := by
      refine integral_nonneg fun x => mul_nonneg (ρP j x).2 (mul_nonneg (hχ01 x).1 ?_)
      linarith [((DE1_theta ((N₁ : ℝ) + 1)).2.2.1 ((w j).value x)).2]
    have hM2 : (0 : ℝ) ≤ 2 * M := by linarith
    have := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left hρP0).trans hT2) hM2
    exact (hN.trans (by linarith [this])).trans hj.le

/-- `DE1_near_lim` near the carrier of `μm` (where `w_j → -∞`): the reflection `w ↦ -w`,
`a ↦ -a(x, -·)`, `fj ↦ -fj`, `g ↦ -g`, `ρP ↔ ρM`; the integrand `Y` is invariant. -/
theorem DE1_near_neg {n : ℕ} (hn : 2 ≤ n) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ)) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} (hΛ : 0 < Λ) {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {f : (Fin n → ℝ) → ℝ} (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    {fj : ℕ → (Fin n → ℝ) → ℝ}
    (hfjm : ∀ j, AEStronglyMeasurable (fj j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfjle : ∀ j x, |fj j x| ≤ |f x|)
    (hfjlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => fj j x) atTop (𝓝 (f x)))
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {Eg : (Fin n → ℝ) → ℝ} (hEg : Integrable Eg (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hEg0 : ∀ x, 0 ≤ Eg x)
    (hY : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
      0 ≤ dot (a x z) z - dot (g x) z + Eg x)
    {μp : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    {ρP ρM : ℕ → (Fin n → ℝ) → NNReal} (hρPm : ∀ j, Measurable (ρP j))
    (hiP : ∀ j, Integrable (fun x => (ρP j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hiM : ∀ j, Integrable (fun x => (ρM j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hP : Tendsto (fun j => DE1_densityMeasure (ρP j) (hiP j)) atTop (𝓝 μp))
    {w : ℕ → SobolevSpace Ω p}
    (hw : ∀ j (z : SobolevSpace Ω p), z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), (fj j x + (ρP j x : ℝ) - (ρM j x : ℝ)) * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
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
    (hUg : ∀ k : ℝ, 0 < k → ∃ V : SobolevSpace Ω p,
      (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator G)
    {M : ℝ} (hM0 : 0 < M) {η : ℝ} (hη : 0 < η)
    {K : Set (Fin n → ℝ)} (hKc : IsCompact K) (hKp : IsPolar p K) {V : Set (Fin n → ℝ)}
    (hVo : IsOpen V)
    (hVμp : (μp : Measure ↥(Problem.dirichlet.carrier Ω)) (Subtype.val ⁻¹' V) ≤ ENNReal.ofReal η)
    {χ : (Fin n → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ V ∩ (Ω : Set (Fin n → ℝ))) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    {r : ℝ} (hr : 0 < r) (hχ1 : ∀ x ∈ Metric.thickening r K, χ x = 1)
    {ψs : ℕ → (Fin n → ℝ) → ℝ}
    (hψs : ∀ m : ℕ, ContDiff ℝ ∞ (ψs m) ∧ HasCompactSupport (ψs m) ∧
      tsupport (ψs m) ⊆ Metric.thickening (r / ((m : ℝ) + 1)) K ∧
      (∀ x, 0 ≤ ψs m x ∧ ψs m x ≤ 1) ∧ (∀ x ∈ K, ψs m x = 1) ∧
      ∫⁻ x, ENNReal.ofReal (len (fun i => fderiv ℝ (ψs m) x (Pi.single i 1)) ^ p) ≤
        ENNReal.ofReal (1 / ((m : ℝ) + 1))) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ᶠ j in atTop, ∫ x in (Ω : Set (Fin n → ℝ)), ψs m x *
      (if |(w j).value x| < M then
        dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp ((w j).grad x)) -
          dot (g x) (WithLp.ofLp ((w j).grad x)) + Eg x else 0) ≤ (6 * M + 2) * η := by
  -- the reflected objects
  have hval : ∀ y : SobolevSpace Ω p, (-y).value = -y.value := fun y => rfl
  have hgrad : ∀ y : SobolevSpace Ω p, (-y).grad = -y.grad := fun y => rfl
  have hvn : ∀ y : SobolevSpace Ω p, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      (-y).value x = -y.value x := fun y => by
    rw [hval]
    exact Lp.coeFn_neg _
  have hgn : ∀ y : SobolevSpace Ω p, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      WithLp.ofLp ((-y).grad x) = -WithLp.ofLp (y.grad x) := fun y => by
    filter_upwards [(hgrad y) ▸ Lp.coeFn_neg y.grad] with x hx
    rw [hx]
    rfl
  have ha' : IsCaratheodory Ω (fun x z => -a x (-z)) :=
    ⟨fun z => (ha.1 (-z)).neg, ha.2.mono fun x hx => (hx.comp continuous_neg).neg⟩
  have hgrow' : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len ((fun x z => -a x (-z)) x z) ≤ Λ * (k₀ x + len z ^ (p - 1)) := by
    filter_upwards [hgrow] with x hx
    refine ⟨hx.1, fun z => ?_⟩
    have h := hx.2 (-z)
    rw [DE1_len_neg] at h
    rw [DE1_len_neg]
    exact h
  have hY' : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
      0 ≤ dot ((fun x z => -a x (-z)) x z) z - dot ((fun x => -g x) x) z + Eg x := by
    filter_upwards [hY] with x hx z
    have h := hx (-z)
    rw [DE1_dot_neg_left, DE1_dot_neg_left, ← DE1_dot_neg_right, ← DE1_dot_neg_right]
    exact h
  have hw' : ∀ j (z : SobolevSpace Ω p), z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot ((fun x z => -a x (-z)) x (WithLp.ofLp ((-w j).grad x)))
        (WithLp.ofLp (z.grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot ((fun x z => -a x (-z)) x (WithLp.ofLp ((-w j).grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), ((fun j x => -fj j x) j x + (ρM j x : ℝ) - (ρP j x : ℝ)) *
          z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot ((fun x => -g x) x) (WithLp.ofLp (z.grad x)) := by
    intro j z hz
    obtain ⟨hI, hE⟩ := hw j z hz
    have hae : (fun x => dot ((fun x z => -a x (-z)) x (WithLp.ofLp ((-w j).grad x)))
        (WithLp.ofLp (z.grad x))) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => -dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)) := by
      filter_upwards [hgn (w j)] with x hx
      rw [hx, neg_neg, DE1_dot_neg_left]
    refine ⟨hI.neg.congr (hae.mono fun x hx => hx.symm), ?_⟩
    rw [integral_congr_ae hae, integral_neg, hE, neg_add]
    congr 1
    · rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
    · rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        simp only
        rw [DE1_dot_neg_left])
  have hC' : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((-w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(-w j).value x| < k then (-w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k := by
    intro j k hk
    obtain ⟨v, hv0, hvv, hvg, hvn'⟩ := hC j k hk
    refine ⟨-v, neg_mem hv0, ?_, ?_, ?_⟩
    · filter_upwards [hvn v, hvn (w j), hvv] with x h1 h2 h3
      rw [h1, h2, h3, DE1_trunc_neg]
    · filter_upwards [(hgrad v) ▸ Lp.coeFn_neg v.grad, (hgrad (w j)) ▸ Lp.coeFn_neg (w j).grad,
        hvn (w j), hvg] with x h1 h2 h3 h4
      rw [h1, Pi.neg_apply, h4, h3, abs_neg, h2, Pi.neg_apply]
      split_ifs <;> simp
    · rw [hgrad, norm_neg]
      exact hvn'
  have hu' : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (-w j).value x) atTop (𝓝 (-u x)) := by
    filter_upwards [hu, ae_all_iff.2 fun j => hvn (w j)] with x h1 h2
    exact h1.neg.congr fun j => (h2 j).symm
  have hG' : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => WithLp.ofLp ((-w j).grad x)) atTop (𝓝 (-G x)) := by
    filter_upwards [hG, ae_all_iff.2 fun j => hgn (w j)] with x h1 h2
    exact h1.neg.congr fun j => (h2 j).symm
  have hUg' : ∀ k : ℝ, 0 < k → ∃ V : SobolevSpace Ω p,
      (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |(fun x => -u x) x| < k}.indicator (fun x => -G x) := by
    intro k hk
    obtain ⟨V, hV⟩ := hUg k hk
    refine ⟨-V, ?_⟩
    filter_upwards [hgn V, hV] with x h1 h2
    rw [h1, h2]
    simp only [abs_neg]
    by_cases hx : |u x| < k
    · rw [Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hx),
        Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hx)]
    · rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hx),
        Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hx), neg_zero]
  obtain ⟨m₀, hm₀⟩ := DE1_near_lim hn hΩ hp hpn ha' hΛ hk₀ hgrow' hf.neg
    (fj := fun j x => -fj j x) (fun j => (hfjm j).neg)
    (fun j x => by simp only [abs_neg, Pi.neg_apply]; exact hfjle j x)
    (hfjlim.mono fun x hx => hx.neg) hg.neg hEg hEg0 hY' hρPm hiM hiP hP hw' hC' hu' hG' hUg'
    hM0 hη hKc hKp hVo hVμp hχ hχc hχs hχ01 hr hχ1 hψs
  refine ⟨m₀, fun m hm => (hm₀ m hm).mono fun j hj => le_of_eq_of_le ?_ hj⟩
  refine integral_congr_ae ?_
  filter_upwards [hvn (w j), hgn (w j)] with x h1 h2
  rw [h1, h2, abs_neg]
  simp only [Pi.neg_apply, DE1_dot_neg_left, DE1_dot_neg_right, neg_neg]

end PLaplace.DMOP

end
