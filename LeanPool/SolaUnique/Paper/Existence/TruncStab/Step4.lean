/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation
public import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Continuity
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.NullPreimage

/-!
# Strong convergence of truncations

`lem:trunc-stab#step4`. Fatou's lemma applied to the
truncated jets gives the limit jet in the energy space. We use a dominated part of the
gradient error on the inner set and the two regional estimates on its complement.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PLaplace.Paper.lem_trunc_stab

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} [Fact (1 ≤ p)]

local notation "X" => (Fin n → ℝ)
local notation "E₂" => (EuclideanSpace ℝ (Fin n))
local notation "mΩ" => volume.restrict (Ω : Set X)

private theorem jet_local {v : X → ℝ} {G : X → X} (h : MemSobolev Ω 1 le_rfl v G) :
    MemSobolevLoc Ω 1 le_rfl v G :=
  ⟨fun _ _ hV => h.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
    fun _ _ hV => h.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
    h.2.2⟩


private theorem trunc_jet {v : X → ℝ} {D : X → X} (hv : MemSobolev Ω 1 le_rfl v D)
    {k : ℝ} (hk : 0 < k) {w : SobolevSpace Ω p}
    (hw : w.value =ᵐ[mΩ] fun x => trunc k hk (v x)) :
    ∀ᵐ x ∂mΩ, w.grad x = WithLp.toLp 2 (if |v x| < k then D x else 0) := by
  have ht := trunc_locJet le_rfl k hk (jet_local hv)
  have hc := memSobolev_of_sobolevSpace w
  have hj : MemSobolevLoc Ω p Fact.out (fun x => trunc k hk (v x))
      (fun x => WithLp.ofLp (w.grad x)) :=
    ⟨fun _ _ hV => (hc.1.ae_eq hw).mono_measure (Measure.restrict_mono
        (subset_closure.trans hV) le_rfl),
      fun _ _ hV => hc.2.1.mono_measure (Measure.restrict_mono
        (subset_closure.trans hV) le_rfl), hasWeakGradient_congr_ae hc.2.2 hw .rfl⟩
  filter_upwards [weakGradient_ae_eq_of_memLpLoc hj ht] with x hx
  exact congrArg (WithLp.toLp 2) hx

private theorem level_zero {v : X → ℝ} {D : X → X} (hv : MemSobolev Ω 1 le_rfl v D)
    (k : ℝ) : ∀ᵐ x ∂mΩ, |v x| = k → D x = 0 := by
  have hz : volume ({k, -k} : Set ℝ) = 0 :=
    ((Set.finite_singleton (-k)).insert k).countable.measure_zero volume
  filter_upwards [grad_zero_on_null_preimage le_rfl (jet_local hv) hz] with x hx he
  apply hx
  rcases le_total 0 (v x) with h | h
  · exact Or.inl ((abs_of_nonneg h).symm.trans he)
  · exact Or.inr (neg_eq_iff_eq_neg.mp ((abs_of_nonpos h).symm.trans he))

private theorem ae_trunc_grad {u : X → ℝ} {G : X → X} {v : ℕ → X → ℝ} {D : ℕ → X → X}
    (hu : MemSobolev Ω 1 le_rfl u G) (hv : ∀ i, MemSobolev Ω 1 le_rfl (v i) (D i))
    (ha : ∀ᵐ x ∂mΩ, Tendsto (fun i => v i x) atTop (𝓝 (u x)) ∧
      Tendsto (fun i => D i x) atTop (𝓝 (G x)))
    {k : ℝ} (hk : 0 < k) {T : ℕ → SobolevSpace Ω p}
    (hT : ∀ i, (T i).value =ᵐ[mΩ] fun x => trunc k hk (v i x)) :
    ∀ᵐ x ∂mΩ, Tendsto (fun i => (T i).grad x) atTop
      (𝓝 (WithLp.toLp 2 (if |u x| < k then G x else 0))) := by
  filter_upwards [ha, level_zero hu k,
    ae_all_iff.mpr (fun i => trunc_jet (hv i) hk (hT i))] with x hx hz he
  have h := T5_tendsto_ite k hx.1 hx.2 hz
  exact (((PiLp.continuous_toLp 2 _).tendsto _).comp h).congr fun i => (he i).symm

private theorem strip_to_trunc {v : X → ℝ} {D : X → X} (hv : MemSobolev Ω 1 le_rfl v D)
    {k : ℝ} (hk : 0 < k) {w : SobolevSpace Ω p}
    (hw : w.value =ᵐ[mΩ] fun x => trunc k hk (v x)) {B : ℝ}
    (hb : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let Y := {y | 0 < σ * v y ∧ σ * v y < 0 + k}.indicator (fun y => len (D y) ^ p)
      Integrable Y mΩ ∧ (∫ x, Y x ∂mΩ) ≤ B * (1 + k)) :
    ‖w.grad‖ ^ p ≤ 2 * B * (1 + k) := by
  obtain ⟨hi, h1⟩ := hb 1 (Or.inl rfl)
  obtain ⟨hj, h2⟩ := hb (-1) (Or.inr rfl)
  rw [two_mul, add_mul, ← integral_Lp_norm_rpow]
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  rw [← integral_add hi hj]
  refine integral_congr_ae ?_
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  filter_upwards [trunc_jet hv hk hw, level_zero hv 0] with x hx hz
  rw [hx, norm_toLp_eq_len]
  simp only [Set.indicator, Set.mem_ofPred_eq, one_mul, neg_one_mul, zero_add]
  rcases lt_trichotomy (v x) 0 with h | h | h
  · rw [abs_of_neg h, ite_eq_right (by simp [h.not_gt] : ¬ (0 < v x ∧ v x < k)), zero_add]
    simp only [neg_pos.mpr h, true_and]
    split <;> simp [len_zero, Real.zero_rpow hp0.ne']
  · have hh := hz (by rw [h, abs_zero])
    simp [h, hh, len_zero, Real.zero_rpow hp0.ne']
  · rw [abs_of_pos h, ite_eq_right (by simp [h.not_gt] : ¬ (0 < -v x ∧ -v x < k)), add_zero]
    simp only [h, true_and]
    split <;> simp [len_zero, Real.zero_rpow hp0.ne']

private theorem fatou_grad {f : X → E₂} (hf : AEStronglyMeasurable f mΩ)
    (z : ℕ → Lp E₂ (ENNReal.ofReal p) mΩ)
    (ht : ∀ᵐ x ∂mΩ, Tendsto (fun i => z i x) atTop (𝓝 (f x)))
    {A : ℝ} (hb : ∀ i, ‖z i‖ ^ p ≤ A) : MemLp f (ENNReal.ofReal p) mΩ := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  have h : ∫⁻ x, ‖f x‖ₑ ^ p ∂mΩ ≤ ENNReal.ofReal A := by
    refine le_trans (le_of_eq ?_) ((lintegral_liminf_le' (u := atTop)
      (f := fun i x => ‖z i x‖ₑ ^ p)
      (fun i => (Lp.aestronglyMeasurable (z i)).eNorm.pow_const p)).trans ?_)
    · refine lintegral_congr_ae ?_
      filter_upwards [ht] with x hx
      exact (((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
        ((continuous_eNorm.tendsto _).comp hx)).liminf_eq.symm
    · refine liminf_le_of_frequently_le' (Frequently.of_forall fun i => ?_)
      rw [← ofReal_Lp_norm_rpow Fact.out]
      exact ENNReal.ofReal_le_ofReal (hb i)
  rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp0),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp0.le]
  exact (ENNReal.rpow_le_rpow h (by positivity)).trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))

private theorem limit_class [IsFiniteMeasure mΩ]
    {u : X → ℝ} {G : X → X} {v : ℕ → X → ℝ} {D : ℕ → X → X}
    (hu : MemSobolev Ω 1 le_rfl u G) (hv : ∀ i, MemSobolev Ω 1 le_rfl (v i) (D i))
    (ha : ∀ᵐ x ∂mΩ, Tendsto (fun i => v i x) atTop (𝓝 (u x)) ∧
      Tendsto (fun i => D i x) atTop (𝓝 (G x)))
    {k : ℝ} (hk : 0 < k) {T : ℕ → SobolevSpace Ω p}
    (hT : ∀ i, (T i).value =ᵐ[mΩ] fun x => trunc k hk (v i x))
    {A : ℝ} (hb : ∀ i, ‖(T i).grad‖ ^ p ≤ A) :
    ∃ U : SobolevSpace Ω p, U.value =ᵐ[mΩ] fun x => trunc k hk (u x) := by
  let H := fun x => if |u x| < k then G x else 0
  have hjet := trunc_locJet le_rfl k hk (jet_local hu)
  have hat := ae_trunc_grad hu hv ha hk hT
  have hmeas : AEStronglyMeasurable (fun x => WithLp.toLp 2 (H x)) mΩ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun i => Lp.aestronglyMeasurable (T i).grad) hat
  have hE := fatou_grad hmeas (fun i => (T i).grad) hat hb
  have hH : MemLp H (ENNReal.ofReal p) mΩ :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' hE
  have hval : MemLp (fun x => trunc k hk (u x)) (ENNReal.ofReal p) mΩ :=
    MemLp.of_bound ((continuous_trunc k hk).comp_aestronglyMeasurable hu.1.aestronglyMeasurable)
      k (Eventually.of_forall fun x => abs_trunc_le_height k hk _)
  obtain ⟨U, hU, -⟩ := exists_sobolev_of_memSobolev_fact
    (show MemSobolev Ω p Fact.out (fun x => trunc k hk (u x)) H from ⟨hval, hH, hjet.2.2⟩)
  exact ⟨U, hU⟩

private theorem dominated_error {α : Type*} [MeasurableSpace α] {m : Measure α}
    {A R : ℕ → α → ℝ} {H : α → ℝ}
    (hA : ∀ i, Integrable (A i) m) (hA0 : ∀ i x, 0 ≤ A i x)
    (ht : ∀ᵐ x ∂m, Tendsto (fun i => A i x) atTop (𝓝 0))
    (hH : Integrable H m) (hH0 : ∀ x, 0 ≤ H x)
    (hR : ∀ i, Integrable (R i) m) (hR0 : Tendsto (fun i => ∫ x, R i x ∂m) atTop (𝓝 0))
    (he : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∃ e : α → ℝ, Integrable e m ∧
      (∫ x, e x ∂m) ≤ δ ∧ ∀ᵐ x ∂m, A i x ≤ min (A i x) (H x) + R i x + e x) :
    Tendsto (fun i => ∫ x, A i x ∂m) atTop (𝓝 0) := by
  have hmin (i : ℕ) : Integrable (fun x => min (A i x) (H x)) m := (hA i).inf hH
  have hD : Tendsto (fun i => ∫ x, min (A i x) (H x) ∂m) atTop (𝓝 0) := by
    have hlim : Tendsto (fun i => ∫ x, min (A i x) (H x) ∂m) atTop (𝓝 (∫ _ : α, (0 : ℝ) ∂m)) := by
      refine tendsto_integral_of_dominated_convergence H
        (fun i => (hmin i).aestronglyMeasurable) hH ?_ ?_
      · exact fun i => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hA0 i x) (hH0 x))]
          exact min_le_right _ _
      · filter_upwards [ht] with x hx
        simpa only [min_eq_left (hH0 x)] using hx.min (tendsto_const_nhds (x := H x))
    rwa [integral_zero] at hlim
  have hsum := hD.add hR0
  rw [zero_add] at hsum
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun i =>
    ha.trans_le (integral_nonneg (hA0 i)), fun b hb => ?_⟩
  filter_upwards [he (b / 2) (by positivity), hsum.eventually (gt_mem_nhds (half_pos hb))]
    with i hi hsmall
  obtain ⟨e, hei, he', hle⟩ := hi
  refine (integral_mono_ae (hA i) (((hmin i).add (hR i)).add hei) hle).trans_lt ?_
  rw [integral_add' ((hmin i).add (hR i)) hei, integral_add' (hmin i) (hR i)]
  linarith only [hsmall, he']

private theorem inner_bound {p a d g e : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hg : 0 ≤ g) (he : 0 ≤ e) (h : a ≤ 2 * g + d) :
    a ^ p ≤ min (a ^ p) (4 ^ p * g ^ p) + 2 ^ p * d ^ p + e := by
  have hA := Real.rpow_nonneg ha p
  have hG := Real.rpow_nonneg hg p
  have hD := Real.rpow_nonneg hd p
  apply le_add_of_le_of_nonneg _ he
  rcases le_total a (4 * g) with h' | h'
  · have hh := Real.rpow_le_rpow ha h' hp.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hg] at hh
    rw [min_eq_left hh]
    exact le_add_of_nonneg_right (by positivity)
  · have hh := Real.rpow_le_rpow ha (show a ≤ 2 * d by linarith only [h, h']) hp.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hd] at hh
    exact le_add_of_nonneg_of_le (le_min hA (by positivity)) hh

private theorem gradient_relation {u v : X → ℝ} {G D : X → X}
    (hu : MemSobolev Ω 1 le_rfl u G) (hv : MemSobolev Ω 1 le_rfl v D)
    {w : SobolevSpace Ω p} (hw : w.value =ᵐ[mΩ] fun x => v x - u x) :
    ∀ᵐ x ∂mΩ, WithLp.toLp 2 (D x) = WithLp.toLp 2 (G x) + w.grad x := by
  have h : MemSobolev Ω 1 le_rfl (⇑w.value) (fun x => D x - G x) :=
    ⟨(hv.1.sub hu.1).ae_eq hw.symm, hv.2.1.sub hu.2.1,
      hasWeakGradient_congr_ae (hasWeakGradient_sub hv.2.2 hu.2.2) hw.symm .rfl⟩
  have h' := memSobolevLoc_of_sobolevSpace Fact.out w
  filter_upwards [weakGradient_ae_eq_of_memLpLoc (jet_local h) h'] with x hx
  have hd : WithLp.toLp 2 (D x) - WithLp.toLp 2 (G x) = w.grad x :=
    congrArg (WithLp.toLp 2) hx
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp hd

private theorem gradient_split {u v : X → ℝ} {G D : X → X}
    (hu : MemSobolev Ω 1 le_rfl u G) (hv : MemSobolev Ω 1 le_rfl v D)
    {k : ℝ} (hk : 0 < k) {w U V H : SobolevSpace Ω p}
    (hw : w.value =ᵐ[mΩ] fun x => v x - u x)
    (hU : U.value =ᵐ[mΩ] fun x => trunc k hk (u x))
    (hV : V.value =ᵐ[mΩ] fun x => trunc k hk (v x))
    (hH : H.value =ᵐ[mΩ] fun x => trunc (k + 1) (by positivity) (u x))
    {e : X → ℝ} (he : ∀ᵐ x ∂mΩ, 0 ≤ e x ∧
      (k + 1 ≤ |u x| → |v x| < k → ‖V.grad x‖ ^ p ≤ e x)) :
    ∀ᵐ x ∂mΩ, ‖(V.grad - U.grad : Lp E₂ (ENNReal.ofReal p) mΩ) x‖ ^ p ≤
      min (‖(V.grad - U.grad : Lp E₂ (ENNReal.ofReal p) mΩ) x‖ ^ p) (4 ^ p * ‖H.grad x‖ ^ p) +
        2 ^ p * ‖w.grad x‖ ^ p + e x := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  filter_upwards [trunc_jet hu hk hU, trunc_jet hv hk hV, trunc_jet hu (by positivity) hH,
    gradient_relation hu hv hw, Lp.coeFn_sub V.grad U.grad, he] with x hx hy hz hd hsub he'
  rw [hsub, Pi.sub_apply]
  by_cases h : |u x| < k + 1
  · apply inner_bound hp0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) he'.1
    rw [hz, ite_eq_left h]
    have h₁ : ‖U.grad x‖ ≤ ‖WithLp.toLp 2 (G x)‖ := by
      rw [hx]; split <;> simp
    have h₂ : ‖V.grad x‖ ≤ ‖WithLp.toLp 2 (G x)‖ + ‖w.grad x‖ := by
      rw [hy]
      split
      · rw [hd]; exact norm_add_le _ _
      · simp only [WithLp.toLp_zero, norm_zero]; positivity
    exact (norm_sub_le _ _).trans (by linarith only [h₁, h₂])
  · rw [hx, ite_eq_right (by linarith : ¬ |u x| < k), WithLp.toLp_zero, sub_zero]
    apply le_add_of_nonneg_of_le (by positivity)
    by_cases h' : |v x| < k
    · exact he'.2 (le_of_not_gt h) h'
    · simpa only [hy, ite_eq_right h', WithLp.toLp_zero, norm_zero, Real.zero_rpow hp0.ne']
        using he'.1

private theorem grad_strong {u : X → ℝ} {G : X → X} {v : ℕ → X → ℝ} {D : ℕ → X → X}
    (hu : MemSobolev Ω 1 le_rfl u G) (hv : ∀ i, MemSobolev Ω 1 le_rfl (v i) (D i))
    (ha : ∀ᵐ x ∂mΩ, Tendsto (fun i => v i x) atTop (𝓝 (u x)) ∧
      Tendsto (fun i => D i x) atTop (𝓝 (G x)))
    {k : ℝ} (hk : 0 < k) {w T : ℕ → SobolevSpace Ω p} {U H : SobolevSpace Ω p}
    (hw : ∀ i, (w i).value =ᵐ[mΩ] fun x => v i x - u x) (hw0 : Tendsto w atTop (𝓝 0))
    (hU : U.value =ᵐ[mΩ] fun x => trunc k hk (u x))
    (hT : ∀ i, (T i).value =ᵐ[mΩ] fun x => trunc k hk (v i x))
    (hH : H.value =ᵐ[mΩ] fun x => trunc (k + 1) (by positivity) (u x))
    (he : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∃ e : X → ℝ, Integrable e mΩ ∧
      (∫ x, e x ∂mΩ) ≤ δ ∧ ∀ᵐ x ∂mΩ, 0 ≤ e x ∧
      (k + 1 ≤ |u x| → |v i x| < k → ‖(T i).grad x‖ ^ p ≤ e x)) :
    Tendsto (fun i => (T i).grad) atTop (𝓝 U.grad) := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  let z := fun i => (T i).grad - U.grad
  have hlim : ∀ᵐ x ∂mΩ, Tendsto (fun i => ‖z i x‖ ^ p) atTop (𝓝 0) := by
    filter_upwards [ae_trunc_grad hu hv ha hk hT, trunc_jet hu hk hU,
      ae_all_iff.mpr (fun i => Lp.coeFn_sub (T i).grad U.grad)] with x hx hxU hxz
    rw [← hxU] at hx
    have hz : Tendsto (fun i => z i x) atTop (𝓝 0) := by
      have hh := hx.sub_const (U.grad x)
      rw [sub_self] at hh
      exact hh.congr fun i => (hxz i).symm
    simpa only [norm_zero, Real.zero_rpow hp0.ne'] using hz.norm.rpow_const (p := p) (Or.inr hp0.le)
  have hg : Tendsto (fun i => (w i).grad) atTop (𝓝 0) :=
    (continuous_sobolev_grad.tendsto 0).comp hw0
  have hR : Tendsto (fun i => ∫ x, 2 ^ p * ‖(w i).grad x‖ ^ p ∂mΩ) atTop (𝓝 0) := by
    simp_rw [integral_const_mul, integral_Lp_norm_rpow]
    simpa only [norm_zero, Real.zero_rpow hp0.ne', mul_zero] using
      (hg.norm.rpow_const (p := p) (Or.inr hp0.le)).const_mul ((2 : ℝ) ^ p)
  have hpow : Tendsto (fun i => ∫ x, ‖z i x‖ ^ p ∂mΩ) atTop (𝓝 0) := by
    refine dominated_error (fun i => integrable_norm_rpow (z i))
      (fun i x => Real.rpow_nonneg (norm_nonneg _) _) hlim
      ((integrable_norm_rpow H.grad).const_mul ((4 : ℝ) ^ p)) (fun x => by positivity)
      (fun i => (integrable_norm_rpow (w i).grad).const_mul _) hR ?_
    intro δ hδ
    filter_upwards [he δ hδ] with i hi
    obtain ⟨e, he1, he2, he3⟩ := hi
    exact ⟨e, he1, he2, gradient_split hu (hv i) hk (hw i) hU (hT i) hH he3⟩
  simp_rw [integral_Lp_norm_rpow] at hpow
  have hl := hpow.rpow_const (p := p⁻¹) (Or.inr (by positivity))
  rw [Real.zero_rpow (by positivity : p⁻¹ ≠ 0)] at hl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact hl.congr fun i => Real.rpow_rpow_inv (norm_nonneg _) hp0.ne'

private theorem value_strong {u : X → ℝ} {v : ℕ → X → ℝ}
    {k : ℝ} (hk : 0 < k) {w T : ℕ → SobolevSpace Ω p} {U : SobolevSpace Ω p}
    (hw : ∀ i, (w i).value =ᵐ[mΩ] fun x => v i x - u x) (hw0 : Tendsto w atTop (𝓝 0))
    (hU : U.value =ᵐ[mΩ] fun x => trunc k hk (u x))
    (hT : ∀ i, (T i).value =ᵐ[mΩ] fun x => trunc k hk (v i x)) :
    Tendsto (fun i => (T i).value) atTop (𝓝 U.value) := by
  have hv : Tendsto (fun i => (w i).value) atTop (𝓝 0) :=
    (continuous_sobolev_value.tendsto 0).comp hw0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) (by simpa using hv.norm)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hw i, hU, hT i, Lp.coeFn_sub (T i).value U.value] with x hx hu ht he
  rw [he, Pi.sub_apply, hu, ht, hx, ← dist_eq_norm, ← dist_eq_norm]
  simpa only [NNReal.coe_one, one_mul] using (T4_lipschitzWith_trunc k hk).dist_le_mul (v i x) (u x)

private theorem combine_regions {p ν φ a b y e : ℝ} (hν : 0 < ν)
    (hφ : 0 ≤ φ) (hφ' : 1 - φ ≤ p * (a + b)) (hy : 0 ≤ y) (he : ν * y ≤ e) :
    y ≤ ν⁻¹ * (φ * e) + p * (a * y + b * y) := by
  calc
    y = φ * y + (1 - φ) * y := by ring
    _ ≤ ν⁻¹ * (φ * e) + p * (a * y + b * y) := by
      apply add_le_add
      · rw [le_inv_mul_iff₀ hν, mul_left_comm]
        exact mul_le_mul_of_nonneg_left he hφ
      · rw [← add_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hφ' hy

private theorem outer_error {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    (u : X → ℝ) {v : ℕ → X → ℝ} {D : ℕ → X → X}
    (hv : ∀ i, MemSobolev Ω 1 le_rfl (v i) (D i))
    {k : ℝ} (hk : 0 < k) {T : ℕ → SobolevSpace Ω p}
    (hT : ∀ i, (T i).value =ᵐ[mΩ] fun x => trunc k hk (v i x))
    (hreg : ∀ ε : ℝ, 0 < ε → ∃ ψp ψm φ : X → ℝ,
      (∀ x, 0 ≤ ψp x ∧ 0 ≤ ψm x ∧ 0 ≤ φ x ∧ 1 - φ x ≤ p * (ψp x + ψm x)) ∧
      (∀ ψ : X → ℝ, ψ = ψp ∨ ψ = ψm →
        (∀ i, Integrable (fun x => ψ x * ‖(T i).grad x‖ ^ p) mΩ) ∧
        ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
          (∫ x, ψ x * ‖(T i).grad x‖ ^ p ∂mΩ) ≤ 7 * k / ν * ε + δ) ∧
      (let F := fun i => {x | |v i x| < k}.indicator (fun x =>
          min 1 |v i x - u x| * φ x * dot (b x (D i x)) (D i x))
       (∀ i, Integrable (F i) mΩ) ∧
       ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, (∫ x, F i x ∂mΩ) ≤ 2 * k * ε + δ)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∃ e : X → ℝ, Integrable e mΩ ∧
      (∫ x, e x ∂mΩ) ≤ δ ∧ ∀ᵐ x ∂mΩ, 0 ≤ e x ∧
      (k + 1 ≤ |u x| → |v i x| < k → ‖(T i).grad x‖ ^ p ≤ e x) := by
  intro δ hδ
  have hp0 : 0 < p := by linarith
  have hν := hb.2.1
  let A := ν⁻¹ * (2 * k + 1) + p * (2 * (7 * k / ν + 1))
  have hA : 0 < A := by unfold A; positivity
  let ε := δ / A
  have hε : 0 < ε := div_pos hδ hA
  obtain ⟨ψp, ψm, φ, hφ, hnear, hi, hfar⟩ := hreg ε hε
  obtain ⟨hip, hp'⟩ := hnear ψp (Or.inl rfl)
  obtain ⟨him, hm'⟩ := hnear ψm (Or.inr rfl)
  filter_upwards [hp' ε hε, hm' ε hε, hfar ε hε] with i h1 h2 h3
  let F := {x | |v i x| < k}.indicator (fun x =>
    min 1 |v i x - u x| * φ x * dot (b x (D i x)) (D i x))
  let Y := fun x => ‖(T i).grad x‖ ^ p
  let P := fun x => ψp x * Y x
  let M := fun x => ψm x * Y x
  have hF : Integrable F mΩ := hi i
  have hP : Integrable P mΩ := hip i
  have hM : Integrable M mΩ := him i
  refine ⟨fun x => ν⁻¹ * F x + p * (P x + M x),
    (hF.const_mul _).add ((hP.add hM).const_mul _), ?_, ?_⟩
  · have hpm : Integrable (fun x => P x + M x) mΩ := hP.add hM
    rw [integral_add (hF.const_mul _) (hpm.const_mul _), integral_const_mul, integral_const_mul,
      integral_add hP hM]
    refine (add_le_add (mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hν.le))
      (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hp0.le)).trans_eq ?_
    change ν⁻¹ * (2 * k * ε + ε) + p * (7 * k / ν * ε + ε + (7 * k / ν * ε + ε)) = δ
    calc
      _ = ε * A := by unfold A; ring
      _ = δ := div_mul_cancel₀ _ hA.ne'
  · filter_upwards [(fieldlem Ω p hp hpn ν Λ b hb).1, trunc_jet (hv i) hk (hT i)] with x hx htx
    obtain ⟨hp', hm', hφ', hφ''⟩ := hφ x
    have hco := hx.2 (D i x)
    have h0 := Real.rpow_nonneg (len_nonneg (D i x)) p
    have hY : 0 ≤ Y x := Real.rpow_nonneg (norm_nonneg _) _
    constructor
    · have hF0 : 0 ≤ F x := by
        unfold F
        rw [Set.indicator]
        split
        · exact mul_nonneg (mul_nonneg (le_min zero_le_one (abs_nonneg _)) hφ')
            ((mul_nonneg hν.le h0).trans hco)
        · exact le_rfl
      exact add_nonneg (mul_nonneg (inv_nonneg.mpr hν.le) hF0)
        (mul_nonneg hp0.le (add_nonneg (mul_nonneg hp' hY) (mul_nonneg hm' hY)))
    · intro hu hvx
      have hθ : 1 ≤ |v i x - u x| := by
        have h := abs_sub_abs_le_abs_sub (u x) (v i x)
        rw [abs_sub_comm (u x)] at h
        linarith only [hu, hvx, h]
      have hy : Y x = len (D i x) ^ p := by
        unfold Y
        rw [htx, ite_eq_left hvx, norm_toLp_eq_len]
      have he : ν * Y x ≤ dot (b x (D i x)) (D i x) := by rw [hy]; exact hco
      unfold F
      rw [Set.indicator_of_mem (show x ∈ {y | |v i y| < k} from hvx), min_eq_left hθ, one_mul]
      exact combine_regions hν hφ' hφ'' hY he

/-- `lem:trunc-stab#step4`. Under the extracted convergence
and the estimates on strips and on the two regions, every choice of truncations
converges strongly. The two signs together give the energy constant `2 * B`. -/
theorem step4 (hΩb : Bornology.IsBounded (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {u : X → ℝ} {G : X → X} {v : ℕ → X → ℝ} {D : ℕ → X → X}
    (hu : MemSobolev Ω 1 le_rfl u G) (hv : ∀ i, MemSobolev Ω 1 le_rfl (v i) (D i))
    (ha : ∀ᵐ x ∂mΩ, Tendsto (fun i => v i x) atTop (𝓝 (u x)) ∧
      Tendsto (fun i => D i x) atTop (𝓝 (G x)))
    (w : ℕ → SobolevSpace Ω p)
    (hw : ∀ i, (w i).value =ᵐ[mΩ] fun x => v i x - u x) (hw0 : Tendsto w atTop (𝓝 0))
    (htr : ∀ i (k : ℝ) (hk : 0 < k), ∃ T : SobolevSpace Ω p,
      T.value =ᵐ[mΩ] fun x => trunc k hk (v i x))
    (B : ℝ) (hstrip : ∀ i (k : ℝ), 0 < k → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let Y := {y | 0 < σ * v i y ∧ σ * v i y < 0 + k}.indicator (fun y => len (D i y) ^ p)
      Integrable Y mΩ ∧ (∫ x, Y x ∂mΩ) ≤ B * (1 + k))
    (k : ℝ) (hk : 0 < k)
    (hreg : ∀ T : ℕ → SobolevSpace Ω p,
      (∀ i, (T i).value =ᵐ[mΩ] fun x => trunc k hk (v i x)) →
      ∀ ε : ℝ, 0 < ε → ∃ ψp ψm φ : X → ℝ,
      (∀ x, 0 ≤ ψp x ∧ 0 ≤ ψm x ∧ 0 ≤ φ x ∧ 1 - φ x ≤ p * (ψp x + ψm x)) ∧
      (∀ ψ : X → ℝ, ψ = ψp ∨ ψ = ψm →
        (∀ i, Integrable (fun x => ψ x * ‖(T i).grad x‖ ^ p) mΩ) ∧
        ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
          (∫ x, ψ x * ‖(T i).grad x‖ ^ p ∂mΩ) ≤ 7 * k / ν * ε + δ) ∧
      (let F := fun i => {x | |v i x| < k}.indicator (fun x =>
          min 1 |v i x - u x| * φ x * dot (b x (D i x)) (D i x))
       (∀ i, Integrable (F i) mΩ) ∧
       ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, (∫ x, F i x ∂mΩ) ≤ 2 * k * ε + δ)) :
    ∃ U : SobolevSpace Ω p, U.value =ᵐ[mΩ] (fun x => trunc k hk (u x)) ∧
      (∀ T : ℕ → SobolevSpace Ω p, (∀ i, (T i).value =ᵐ[mΩ] fun x => trunc k hk (v i x)) →
        Tendsto T atTop (𝓝 U)) ∧
      (∫ x, ‖U.grad x‖ ^ p ∂mΩ) ≤ 2 * B * (1 + k) := by
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hex (t : ℝ) (ht : 0 < t) : ∃ U : SobolevSpace Ω p,
      U.value =ᵐ[mΩ] fun x => trunc t ht (u x) := by
    choose T hT using fun i => htr i t ht
    exact limit_class hu hv ha ht hT (fun i =>
      strip_to_trunc (hv i) ht (hT i) (hstrip i t ht))
  obtain ⟨U, hU⟩ := hex k hk
  obtain ⟨H, hH⟩ := hex (k + 1) (by positivity)
  have hc (T : ℕ → SobolevSpace Ω p)
      (hT : ∀ i, (T i).value =ᵐ[mΩ] fun x => trunc k hk (v i x)) :
      Tendsto T atTop (𝓝 U) :=
    tendsto_of_sobolev_components (value_strong hk hw hw0 hU hT)
      (grad_strong hu hv ha hk hw hw0 hU hT hH (outer_error hb u hv hk hT (hreg T hT)))
  refine ⟨U, hU, hc, ?_⟩
  choose T hT using fun i => htr i k hk
  have hg := (continuous_sobolev_grad.tendsto U).comp (hc T hT)
  have hp0 : 0 < p := by linarith
  rw [integral_Lp_norm_rpow]
  exact le_of_tendsto (hg.norm.rpow_const (p := p) (Or.inr hp0.le))
    (Eventually.of_forall fun i => strip_to_trunc (hv i) hk (hT i) (hstrip i k hk))

end PLaplace.Paper.lem_trunc_stab

end
