/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.Noise

/-! # Cancellation -/

@[expose] public section

/-!
# Cancellation of centered density derivatives

R, `cancel_b`, `cancel_bd`, and Z, `eq:bulk-cancellation`,
`eq:terminal-cancellation`. The parameter below is the entire replica,
so that both adjacent jumps remain in the same quenched law.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF.LocalCancellation

variable {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]
  [SecondCountableTopology T]

omit [SecondCountableTopology T] in
/-- A bounded continuous family paired with a fixed integrable function is
jointly integrable; ZH-E6 §7.8, the signed-Fubini justification. -/
theorem integrable_bounded_pairing (q : Measure T) [IsProbabilityMeasure q]
    {f : T → ℝ → ℝ} (hf : Continuous (fun p : T × ℝ => f p.1 p.2))
    (hb : ∀ s z, |f s z| ≤ 1) {h : ℝ → ℝ} (hh : Integrable h) :
    Integrable (fun p : T × ℝ => f p.1 p.2 * h p.2) (q.prod volume) := by
  apply Integrable.mono' ((integrable_const (1 : ℝ) (μ := q)).mul_prod hh.abs)
    (hf.aestronglyMeasurable.mul (hh.aestronglyMeasurable.comp_snd))
  filter_upwards [] with p
  simpa only [Real.norm_eq_abs, Pi.mul_apply, Function.uncurry, abs_mul, one_mul] using!
    mul_le_mul_of_nonneg_right (hb p.1 p.2) (abs_nonneg (h p.2))

omit [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T] in
/-- Equal product boundary values make the off-diagonal derivative pairings
antisymmetric; ZH-E6 §7.8, symmetrization after (23). -/
theorem pairing_antisymmetric_of_boundary {f h : T → ℝ → ℝ}
    (hf : Continuous (fun p : T × ℝ => f p.1 p.2)) (hb : ∀ s z, |f s z| ≤ 1)
    (hhi : ∀ t, Integrable (h t))
    (hd : ∀ t z, HasDerivAt (f t) (-h t z) z) {a b : ℝ}
    (hbot : ∀ t, Tendsto (f t) atBot (𝓝 a))
    (htop : ∀ t, Tendsto (f t) atTop (𝓝 b)) (hab : b * b = a * a) :
    ∀ s t, Integrable (fun z => f s z * h t z) ∧
      (∫ z, f s z * h t z) = -(∫ z, f t z * h s z) := by
  have hi (s t : T) : Integrable (fun z => f s z * h t z) :=
    (hhi t).bdd_mul
      (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb s z)
  intro s t
  refine ⟨hi s t, ?_⟩
  have hder (z : ℝ) : HasDerivAt (fun z => f s z * f t z)
      (-(f s z * h t z + f t z * h s z)) z := by
    convert (hd s z).mul (hd t z) using 1; ring
  have hint : (∫ z, -(f s z * h t z + f t z * h s z)) = 0 := by
    have hi' : Integrable (fun z => -(f s z * h t z + f t z * h s z)) := by
      simpa only [Pi.neg_apply, Pi.add_apply] using! ((hi s t).add (hi t s)).neg
    have hFTC := integral_of_hasDerivAt_of_tendsto hder hi'
      ((hbot s).mul (hbot t)) ((htop s).mul (htop t))
    simpa only [hab, sub_self] using hFTC
  rw [integral_neg, integral_add (hi s t) (hi t s)] at hint
  linarith only [hint]

/-- Symmetrization of a bounded family whose pairings are antisymmetric;
ZH-E6 §7.8, the double-integral cancellation in (23). -/
theorem centered_pairing_cancellation (q : Measure T) [IsProbabilityMeasure q]
    {f h : T → ℝ → ℝ} (hf : Continuous (fun p : T × ℝ => f p.1 p.2))
    (hh : Continuous (fun p : T × ℝ => h p.1 p.2)) (hb : ∀ s z, |f s z| ≤ 1)
    (hhi : ∀ t, Integrable (h t)) (hbound : ∀ t, (∫ z, |h t z|) ≤ 2)
    (hanti : ∀ s t, Integrable (fun z => f s z * h t z) ∧
      (∫ z, f s z * h t z) = -(∫ z, f t z * h s z)) :
    (∀ z, Integrable (fun s => f s z) q) ∧
    (∀ t, Integrable (fun z => (f t z - ∫ s, f s z ∂q) * h t z)) ∧
    Integrable (fun t => ∫ z, (f t z - ∫ s, f s z ∂q) * h t z) q ∧
    (∫ t, (∫ z, (f t z - ∫ s, f s z ∂q) * h t z) ∂q) = 0 := by
  let K : T → T → ℝ := fun s t => ∫ z, f s z * h t z
  have hfi (z : ℝ) : Integrable (fun s => f s z) q :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun s => by simpa only [Real.norm_eq_abs] using hb s z)
  have havg (t : T) : Integrable (fun z => (∫ s, f s z ∂q) * h t z) := by
    have hi := (integrable_bounded_pairing q hf hb (hhi t)).integral_prod_right
    simpa only [← integral_mul_const] using! hi
  have hci (t : T) : Integrable (fun z => (f t z - ∫ s, f s z ∂q) * h t z) := by
    simpa only [sub_mul, Pi.sub_apply] using! ((hanti t t).1.sub (havg t))
  have hKbound (s t : T) : |K s t| ≤ 2 := by
    have ha := GaussianAnalysis.OneJumpLocalization.absolute_profile_bound
      (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (hhi t) (hb s)
    exact abs_integral_le_integral_abs.trans
      (ha.2.trans (by simpa only [one_mul] using hbound t))
  have hKm : StronglyMeasurable (Function.uncurry K) := by
    have hc : Continuous (fun p : (T × T) × ℝ => f p.1.1 p.2 * h p.1.2 p.2) :=
      (hf.comp (continuous_fst.fst.prodMk continuous_snd)).mul
        (hh.comp (continuous_fst.snd.prodMk continuous_snd))
    exact hc.stronglyMeasurable.integral_prod_right
  have hKi : Integrable (Function.uncurry K) (q.prod q) :=
    Integrable.mono' (integrable_const (2 : ℝ)) hKm.aestronglyMeasurable
      (Eventually.of_forall fun p => by
        simpa only [Real.norm_eq_abs, Function.uncurry] using hKbound p.1 p.2)
  -- Signed Fubini moves only the centered average, after absolute domination.
  have hcenter (t : T) :
      (∫ z, (f t z - ∫ s, f s z ∂q) * h t z) = -∫ s, K s t ∂q := by
    have hp := integrable_bounded_pairing q hf hb (hhi t)
    have hd : K t t = 0 := by linarith only [(hanti t t).2]
    calc
      _ = K t t - ∫ z, (∫ s, f s z ∂q) * h t z := by
        simp_rw [sub_mul]
        exact integral_sub (hanti t t).1 (havg t)
      _ = -∫ s, K s t ∂q := by
        rw [hd, zero_sub]
        congr 1
        simp_rw [← integral_mul_const]
        exact integral_integral_swap hp.swap
  have hz : (∫ t, ∫ s, K s t ∂q ∂q) = 0 := by
    have hswap := integral_integral_swap hKi
    have hneg : (∫ s, ∫ t, K s t ∂q ∂q) = -(∫ t, ∫ s, K s t ∂q ∂q) := by
      calc
        _ = ∫ s, ∫ t, -K t s ∂q ∂q := by
          apply integral_congr_ae
          exact Eventually.of_forall fun s => integral_congr_ae
            (Eventually.of_forall fun t => (hanti s t).2)
        _ = _ := by simp only [integral_neg]
    linarith only [hswap, hneg]
  refine ⟨hfi, hci, ?_, ?_⟩
  · simpa only [hcenter, Function.uncurry, Pi.neg_apply] using! hKi.integral_prod_right.neg
  · simp_rw [hcenter]
    rw [integral_neg, hz, neg_zero]


/-- Centering removes a path-independent terminal anchor before contraction;
R, `cancel_bd`, Z, `eq:terminal-cancellation`. -/
theorem center_anchor {Ω : Type*} [MeasurableSpace Ω] (q : Measure Ω) [IsProbabilityMeasure q]
    (f : Ω → ℝ) (hf : Integrable f q) (c : ℝ) (t : Ω) :
    (f t - c) - (∫ s, f s - c ∂q) = f t - ∫ s, f s ∂q := by
  rw [integral_sub hf (integrable_const c), integral_const,
    probReal_univ, one_smul]
  ring

/-- The full-replica bulk contraction vanishes by the two zero boundary
limits and exchange of the replicas; R, `cancel_b`, Z, `eq:bulk-cancellation`. -/
theorem bulk_cancellation (q : Measure T) [IsProbabilityMeasure q]
    (φ : RealMollifier) (ε : {r : ℝ // 0 < r})
    (a b : T → ℝ) (ha : Continuous a) (hb : Continuous b) :
    let f := fun t z => theta φ ε (a t - z) - theta φ ε (b t - z)
    let h := fun t z => φ.rescale ε (a t - z) - φ.rescale ε (b t - z)
    (∀ z, Integrable (fun t => f t z) q) ∧
    (∀ t, Integrable (fun z => (f t z - ∫ s, f s z ∂q) * h t z)) ∧
    Integrable (fun t => ∫ z, (f t z - ∫ s, f s z ∂q) * h t z) q ∧
    (∫ t, (∫ z, (f t z - ∫ s, f s z ∂q) * h t z) ∂q) = 0 := by
  let f := fun t z => theta φ ε (a t - z) - theta φ ε (b t - z)
  let h := fun t z => φ.rescale ε (a t - z) - φ.rescale ε (b t - z)
  have hp := OneJumpLocalization.theta_properties φ ε
  have hf : Continuous (fun p : T × ℝ => f p.1 p.2) :=
    (hp.1.comp ((ha.comp continuous_fst).sub continuous_snd)).sub
      (hp.1.comp ((hb.comp continuous_fst).sub continuous_snd))
  have hc := φ.rescale_continuous ε
  have hh : Continuous (fun p : T × ℝ => h p.1 p.2) :=
    (hc.comp ((ha.comp continuous_fst).sub continuous_snd)).sub
      (hc.comp ((hb.comp continuous_fst).sub continuous_snd))
  have hfb (t : T) (z : ℝ) : |f t z| ≤ 1 :=
    (abs_sub _ _).trans (by linarith only [hp.2.1 (a t - z), hp.2.1 (b t - z)])
  have hi (t : T) : Integrable (h t) :=
    (OneJumpLocalization.slope_profile_properties φ ε (a t)).1.sub
      (OneJumpLocalization.slope_profile_properties φ ε (b t)).1
  have hbound (t : T) : (∫ z, |h t z|) ≤ 2 := by
    have h₁ := OneJumpLocalization.slope_profile_properties φ ε (a t)
    have h₂ := OneJumpLocalization.slope_profile_properties φ ε (b t)
    apply (integral_mono (hi t).abs (h₁.1.add h₂.1) fun z => ?_).trans
      (show (∫ z, φ.rescale ε (a t - z) + φ.rescale ε (b t - z)) = 2 by
        rw [integral_add h₁.1 h₂.1, h₁.2.1, h₂.2.1]; norm_num).le
    change |φ.rescale ε (a t - z) - φ.rescale ε (b t - z)| ≤
      φ.rescale ε (a t - z) + φ.rescale ε (b t - z)
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (h₁.2.2 z), abs_of_nonneg (h₂.2.2 z)])
  have hd (t : T) (z : ℝ) : HasDerivAt (f t) (-h t z) z := by
    have h₁ : HasDerivAt (fun u => theta φ ε (a t - u)) (-φ.rescale ε (a t - z)) z := by
      simpa only [Function.comp_def, mul_neg_one] using
        (hp.2.2 (a t - z)).comp z ((hasDerivAt_id z).const_sub (a t))
    have h₂ : HasDerivAt (fun u => theta φ ε (b t - u)) (-φ.rescale ε (b t - z)) z := by
      simpa only [Function.comp_def, mul_neg_one] using
        (hp.2.2 (b t - z)).comp z ((hasDerivAt_id z).const_sub (b t))
    simpa only [f, h, neg_sub_neg, neg_sub] using h₁.fun_sub h₂
  have hl := OneJumpLocalization.theta_limits φ ε
  have hbot (t : T) : Tendsto (f t) atBot (𝓝 0) := by
    have h₁ := hl.1.comp (tendsto_atTop_add_const_left atBot (a t) tendsto_neg_atBot_atTop)
    have h₂ := hl.1.comp (tendsto_atTop_add_const_left atBot (b t) tendsto_neg_atBot_atTop)
    simpa only [Function.comp_def, ← sub_eq_add_neg, sub_self] using h₁.sub h₂
  have htop (t : T) : Tendsto (f t) atTop (𝓝 0) := by
    have h₁ := hl.2.comp (tendsto_atBot_add_const_left atTop (a t) tendsto_neg_atTop_atBot)
    have h₂ := hl.2.comp (tendsto_atBot_add_const_left atTop (b t) tendsto_neg_atTop_atBot)
    simpa only [Function.comp_def, ← sub_eq_add_neg, sub_self] using h₁.sub h₂
  exact centered_pairing_cancellation q hf hh hfb hi hbound
    (pairing_antisymmetric_of_boundary hf hfb hi hd hbot htop rfl)

/-- The terminal contraction vanishes after its deterministic anchor is
removed: both product boundary values are one quarter;
R, `cancel_bd`, Z, `eq:terminal-cancellation`. -/
theorem terminal_cancellation (q : Measure T) [IsProbabilityMeasure q]
    (φ : RealMollifier) (ε : {r : ℝ // 0 < r})
    (a : T → ℝ) (ha : Continuous a) :
    let f := fun t z => theta φ ε (a t - z)
    let h := fun t z => φ.rescale ε (a t - z)
    (∀ z, Integrable (fun t => f t z) q) ∧
    (∀ t, Integrable (fun z => (f t z - ∫ s, f s z ∂q) * h t z)) ∧
    Integrable (fun t => ∫ z, (f t z - ∫ s, f s z ∂q) * h t z) q ∧
    (∫ t, (∫ z, (f t z - ∫ s, f s z ∂q) * h t z) ∂q) = 0 := by
  let f := fun t z => theta φ ε (a t - z)
  let h := fun t z => φ.rescale ε (a t - z)
  have hp := OneJumpLocalization.theta_properties φ ε
  have hf : Continuous (fun p : T × ℝ => f p.1 p.2) :=
    hp.1.comp ((ha.comp continuous_fst).sub continuous_snd)
  have hh : Continuous (fun p : T × ℝ => h p.1 p.2) :=
    (φ.rescale_continuous ε).comp ((ha.comp continuous_fst).sub continuous_snd)
  have hfb (t : T) (z : ℝ) : |f t z| ≤ 1 := (hp.2.1 _).trans (by norm_num)
  have hi (t : T) : Integrable (h t) := (OneJumpLocalization.slope_profile_properties φ ε (a t)).1
  have hbound (t : T) : (∫ z, |h t z|) ≤ 2 := by
    have h₁ := OneJumpLocalization.slope_profile_properties φ ε (a t)
    simpa only [h, abs_of_nonneg (h₁.2.2 _), h₁.2.1] using (by norm_num : (1 : ℝ) ≤ 2)
  have hd (t : T) (z : ℝ) : HasDerivAt (f t) (-h t z) z := by
    simpa only [Function.comp_def, mul_neg_one] using
      (hp.2.2 (a t - z)).comp z ((hasDerivAt_id z).const_sub (a t))
  have hl := OneJumpLocalization.theta_limits φ ε
  have hbot (t : T) : Tendsto (f t) atBot (𝓝 (1 / 2)) := by
    simpa only [Function.comp_def, ← sub_eq_add_neg] using
      hl.1.comp (tendsto_atTop_add_const_left atBot (a t) tendsto_neg_atBot_atTop)
  have htop (t : T) : Tendsto (f t) atTop (𝓝 (-(1 / 2))) := by
    simpa only [Function.comp_def, ← sub_eq_add_neg] using
      hl.2.comp (tendsto_atBot_add_const_left atTop (a t) tendsto_neg_atTop_atBot)
  exact centered_pairing_cancellation q hf hh hfb hi hbound
    (pairing_antisymmetric_of_boundary hf hfb hi hd hbot htop (by norm_num))

private theorem noise_sum_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → LocalNoise.Noise n) (i : Fin (n + 1)) : (∑ j, f j) i = ∑ j, f j i := by
  exact map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) => Lp ℝ 2 (volume : Measure ℝ)) i) f
    Finset.univ

private theorem single_inner {n : ℕ} (i : Fin (n + 1))
    (a : Lp ℝ 2 (volume : Measure ℝ)) (v : LocalNoise.Noise n) :
    inner ℝ (PiLp.single 2 i a) v = inner ℝ a (v i) := by
  classical
  rw [PiLp.inner_apply]
  rw [Finset.sum_eq_single i]
  · rw [PiLp.single_eq_same]
  · intro j _ hji
    rw [PiLp.single_eq_of_ne 2 hji, inner_zero_left]
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

private theorem loading_terminal {n : ℕ} (g : ℝ → Lp ℝ 2 (volume : Measure ℝ))
    (x : ℝ) (k : Fin (n + 1)) (γ : JumpTimes (n - k.val)) :
    LocalNoise.loading g x k γ (Fin.last n) = g (x + jump γ (Fin.last (n - k.val))) := by
  rw [LocalNoise.loading, PiLp.add_apply, noise_sum_apply, PiLp.single_eq_same]
  have hz (j : Fin (n - k.val)) :
      (PiLp.single 2 ⟨k.val + j.val, by omega⟩
        (g (x + jump γ j.succ) - g (x + jump γ j.castSucc)) : LocalNoise.Noise n) (Fin.last n) = 0
          := by
    apply PiLp.single_eq_of_ne
    intro h
    have he := congrArg Fin.val h
    have hj := j.isLt
    have hk := k.isLt
    simp only [Fin.val_last] at he
    omega
  rw [Finset.sum_eq_zero (fun j _ => hz j), add_zero]

private theorem loading_bulk {n : ℕ} (g : ℝ → Lp ℝ 2 (volume : Measure ℝ))
    (x : ℝ) (γ : JumpTimes n) (i : Fin n) :
    LocalNoise.loading g x 0 γ i.castSucc = g (x + jump γ i.succ) - g (x + jump γ i.castSucc) := by
  classical
  unfold LocalNoise.loading
  simp only [Fin.val_zero, Nat.sub_zero, Nat.zero_add]
  change (PiLp.single 2 (Fin.last n) (g (x + jump γ (Fin.last n))) +
    ∑ j : Fin n, PiLp.single 2 j.castSucc (g (x + jump γ j.succ) - g (x + jump γ j.castSucc)) :
      LocalNoise.Noise n) i.castSucc = _
  rw [PiLp.add_apply, noise_sum_apply,
    PiLp.single_eq_of_ne 2 (by
      intro h
      have he := congrArg Fin.val h
      have hi := i.isLt
      simp only [Fin.val_castSucc, Fin.val_last] at he
      omega), zero_add]
  rw [Finset.sum_eq_single i]
  · simp only [PiLp.single_eq_same]
  · intro j _ hji
    exact PiLp.single_eq_of_ne
      (β := fun _ : Fin (n + 1) => Lp ℝ 2 (volume : Measure ℝ)) 2
      (by intro h; exact hji (Fin.castSucc_inj.mp h).symm)
      (g (x + jump γ j.succ) - g (x + jump γ j.castSucc))
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

/-- Pairing the upper energy loading with the lower spatial insertion gives
the printed four-point and terminal kernel;
Z, `eq:covariance-kernel`, `eq:bulk-Malliavin-derivative`, `eq:terminal-Malliavin-derivative`. -/
theorem loading_pairing {n : ℕ} (φ : RealMollifier) (ε : Scale)
    (k : Fin (n + 1)) (x y : ℝ)
    (η : JumpTimes (n - k.val)) (γ : JumpTimes n) :
    inner ℝ (LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) y k η)
      (LocalNoise.loading (φ.slopeTest ⟨ε.val, ε.property.1⟩) x 0 γ) =
      pairingIntegrand (primitiveε φ ε).val k x y (η, γ) := by
  have hp (a w : ℝ) : inner ℝ (φ.intervalTest ⟨ε.val, ε.property.1⟩ a)
      (φ.slopeTest ⟨ε.val, ε.property.1⟩ w) =
      (primitiveε φ ε).val (a - w) + (primitiveε φ ε).val w := by
    rw [real_inner_comm]
    exact ((φ.slope_interval_contraction_provider ⟨ε.val, ε.property.1⟩ w a).2.2.1).trans (add_comm
      _ _)
  rw [LocalNoise.loading, inner_add_left, sum_inner]
  rw [single_inner, loading_terminal (n := n) (φ.slopeTest ⟨ε.val, ε.property.1⟩) x 0 γ]
  simp only [Fin.val_zero, Nat.sub_zero]
  have hbulk (j : Fin (n - k.val)) :
      inner ℝ (PiLp.single 2 ⟨k.val + j.val, by omega⟩
        (φ.intervalTest ⟨ε.val, ε.property.1⟩ (y + jump η j.succ) -
          φ.intervalTest ⟨ε.val, ε.property.1⟩ (y + jump η j.castSucc)))
        (LocalNoise.loading (φ.slopeTest ⟨ε.val, ε.property.1⟩) x 0 γ) =
        (primitiveε φ ε).val (y + jump η j.succ - x - jump γ ⟨k.val + j.val + 1, by omega⟩) -
        (primitiveε φ ε).val (y + jump η j.castSucc - x - jump γ ⟨k.val + j.val + 1, by omega⟩) -
        (primitiveε φ ε).val (y + jump η j.succ - x - jump γ ⟨k.val + j.val, by omega⟩) +
        (primitiveε φ ε).val (y + jump η j.castSucc - x - jump γ ⟨k.val + j.val, by omega⟩) := by
    rw [single_inner]
    have he := loading_bulk (n := n) (φ.slopeTest ⟨ε.val, ε.property.1⟩) x γ
      ⟨k.val + j.val, by omega⟩
    change (LocalNoise.loading (φ.slopeTest ⟨ε.val, ε.property.1⟩) x 0 γ)
      ⟨k.val + j.val, by omega⟩ = _ at he
    rw [he]
    simp only [Fin.succ_mk, Fin.castSucc_mk]
    simp only [inner_sub_left, inner_sub_right, hp, sub_add_eq_sub_sub]
    ring
  simp_rw [hbulk]
  rw [hp]
  simp only [pairingIntegrand, sub_add_eq_sub_sub]
  ring

/-- The level-zero noise pairs with the first bulk segment;
Z, `eq:white-noise-kernel`. -/
theorem loading_noise_pairing {n : ℕ} (hn : 0 < n) (φ : RealMollifier) (ε : Scale)
    (x y : ℝ) (η : JumpTimes n) :
    inner ℝ (LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) y 0 η)
      (PiLp.single 2 (0 : Fin (n + 1)) (φ.slopeTest ⟨ε.val, ε.property.1⟩ x)) =
      (primitiveε φ ε).val (y + jump η ⟨1, by omega⟩ - x) - (primitiveε φ ε).val (y - x) := by
  have hp (a w : ℝ) : inner ℝ (φ.slopeTest ⟨ε.val, ε.property.1⟩ w)
      (φ.intervalTest ⟨ε.val, ε.property.1⟩ a) =
      (primitiveε φ ε).val w + (primitiveε φ ε).val (a - w) :=
    (φ.slope_interval_contraction_provider ⟨ε.val, ε.property.1⟩ w a).2.2.1
  rw [real_inner_comm, single_inner (n := n) 0 (φ.slopeTest ⟨ε.val, ε.property.1⟩ x)]
  have he := loading_bulk (n := n) (φ.intervalTest ⟨ε.val, ε.property.1⟩) y η ⟨0, hn⟩
  change LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) y 0 η (0 : Fin (n + 1)) = _ at he
  rw [he]
  rw [inner_sub_right, hp, hp]
  simp only [Fin.succ_mk, Fin.castSucc_mk]
  rw [show jump η (⟨0, by omega⟩ : Fin (n + 1)) = 0 from jump_zero η, add_zero]
  ring

/-- An energy started above level zero is orthogonal to its noise;
Z, the zero derivative preceding `eq:multilevel-chain-rule`. -/
theorem loading_noise_pairing_of_pos {n : ℕ} (φ : RealMollifier) (ε : Scale)
    (k : Fin (n + 1)) (hk : 0 < k.val) (x y : ℝ)
    (η : JumpTimes (n - k.val)) :
    inner ℝ (LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) y k η)
      (PiLp.single 2 (0 : Fin (n + 1)) (φ.slopeTest ⟨ε.val, ε.property.1⟩ x)) = 0 := by
  rw [real_inner_comm, single_inner, LocalNoise.loading, PiLp.add_apply, noise_sum_apply]
  have hn : 0 < n := by have := k.isLt; omega
  have ht : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at he
    omega
  rw [PiLp.single_eq_of_ne 2 ht]
  have hz (j : Fin (n - k.val)) :
      (PiLp.single 2 ⟨k.val + j.val, by omega⟩
        (φ.intervalTest ⟨ε.val, ε.property.1⟩ (y + jump η j.succ) -
          φ.intervalTest ⟨ε.val, ε.property.1⟩ (y + jump η j.castSucc)) : LocalNoise.Noise n) 0 = 0
            := by
    apply PiLp.single_eq_of_ne
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_zero] at he
    omega
  rw [Finset.sum_eq_zero (fun j _ => hz j), add_zero, inner_zero_right]

private theorem intervalFunction_theta (φ : RealMollifier) (ε : PositiveReal) (a z : ℝ) :
    φ.intervalFunction ε a z = theta φ ε (a - z) - theta φ ε (-z) := by
  have hp := φ.rescale_properties_provider ε
  have hd (u : ℝ) : HasDerivAt (fun u => theta φ ε (u - z)) (φ.rescale ε (u - z)) u := by
    simpa only [Function.comp_def, id_eq, mul_one] using!
      ((OneJumpLocalization.theta_properties φ ε).2.2 (u - z)).comp u ((hasDerivAt_id u).sub_const
        z)
  rw [(φ.intervalFunction_properties_provider ε a).2.2.1 z |>.2]
  have he (u : ℝ) : φ.rescale ε (z - u) = φ.rescale ε (u - z) := by
    simpa only [neg_sub] using hp.2.1 (u - z)
  simp_rw [he]
  simpa only [zero_sub] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((hp.1.continuous.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 a)

private theorem centered_L2_profile (q : Measure T) [IsProbabilityMeasure q]
    (E V : T → Lp ℝ 2 (volume : Measure ℝ)) (f h : T → ℝ → ℝ)
    (hi : Integrable E q) (hE : ∀ t, (E t : ℝ → ℝ) =ᵐ[volume] f t)
    (hV : ∀ t, (V t : ℝ → ℝ) =ᵐ[volume] h t)
    (hf : Continuous (fun p : T × ℝ => f p.1 p.2)) (hb : ∀ t z, |f t z| ≤ 1)
    (hh : ∀ t, Integrable (h t))
    (hc : Integrable (fun t => ∫ z, (f t z - ∫ s, f s z ∂q) * h t z) q ∧
      (∫ t, (∫ z, (f t z - ∫ s, f s z ∂q) * h t z) ∂q) = 0) :
    Integrable (fun t => inner ℝ (E t - ∫ s, E s ∂q) (V t)) q ∧
      (∫ t, inner ℝ (E t - ∫ s, E s ∂q) (V t) ∂q) = 0 := by
  -- The L² representatives identify the uncentered scalar contraction.
  have hp (s t : T) : inner ℝ (E s) (V t) = ∫ z, f s z * h t z := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hE s, hV t] with z hz ht
    simp only [Real.inner_apply, hz, ht]
  have he (t : T) : inner ℝ (E t - ∫ s, E s ∂q) (V t) = ∫ z, (f t z - ∫ s, f s z ∂q) * h t z := by
    -- Absolute domination justifies moving the probability average by Fubini.
    have hj := integrable_bounded_pairing q hf hb (hh t)
    have hd : Integrable (fun z => f t z * h t z) :=
      (hh t).bdd_mul (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          simpa only [Real.norm_eq_abs, Function.comp_def, id_eq] using! hb t z)
    have hm := hj.integral_prod_right
    simp only [integral_mul_const] at hm
    have hmean : inner ℝ (∫ s, E s ∂q) (V t) = ∫ s, inner ℝ (E s) (V t) ∂q := by
      rw [real_inner_comm, ← integral_inner hi]
      exact integral_congr_ae (Eventually.of_forall fun s => real_inner_comm _ _)
    rw [inner_sub_left, hmean, hp]
    simp_rw [hp]
    rw [integral_integral_swap hj]
    simp only [integral_mul_const]
    rw [← integral_sub hd hm]
    exact integral_congr_ae (Eventually.of_forall fun z => (sub_mul _ _ _).symm)
  exact ⟨hc.1.congr (Eventually.of_forall fun t => (he t).symm),
    (integral_congr_ae (Eventually.of_forall he)).trans hc.2⟩

/-- The centered energy-loading contraction is the sum of the bulk and
terminal profile cancellations, with the terminal anchor removed first;
R, `cancel_b`, `cancel_bd`, Z, `eq:bulk-cancellation`, `eq:terminal-cancellation`. -/
theorem centered_loading_cancellation {n : ℕ} (φ : RealMollifier) (ε : Scale)
    (q : Measure (JumpTimes n)) [IsProbabilityMeasure q] (x : ℝ)
    (hi : Integrable (LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) x 0) q) :
    let g := LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) x 0
    let v := LocalNoise.loading (φ.slopeTest ⟨ε.val, ε.property.1⟩) x 0
    Integrable (fun γ => inner ℝ (g γ - ∫ η, g η ∂q) (v γ)) q ∧
      (∫ γ, inner ℝ (g γ - ∫ η, g η ∂q) (v γ) ∂q) = 0 := by
  let δ : PositiveReal := ⟨ε.val, ε.property.1⟩
  let g : JumpTimes n → LocalNoise.Noise n := LocalNoise.loading (φ.intervalTest δ) x 0
  let v : JumpTimes n → LocalNoise.Noise n := LocalNoise.loading (φ.slopeTest δ) x 0
  let a := fun (j : Fin (n + 1)) (γ : JumpTimes n) => x + jump γ j
  have ha (j : Fin (n + 1)) : Continuous (a j) := continuous_const.add (LocalNoise.continuous_jump
    j)
  have ht := OneJumpLocalization.theta_properties φ δ
  have hb (u w : ℝ) : |theta φ δ u - theta φ δ w| ≤ 1 :=
    (abs_sub _ _).trans (by linarith only [ht.2.1 u, ht.2.1 w])
  have hproj (j : Fin (n + 1)) : (∫ γ, g γ ∂q) j = ∫ γ, g γ j ∂q :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) => Lp ℝ 2 (volume : Measure ℝ))
      j).integral_comp_comm hi).symm
  -- Identify each bulk Hilbert coordinate with its two adjacent-jump profiles.
  have hbulk (j : Fin n) :
      Integrable (fun γ => inner ℝ ((g γ - ∫ η, g η ∂q) j.castSucc) (v γ j.castSucc)) q ∧
      (∫ γ, inner ℝ ((g γ - ∫ η, g η ∂q) j.castSucc) (v γ j.castSucc) ∂q) = 0 := by
    have hc := bulk_cancellation q φ δ (a j.succ) (a j.castSucc) (ha _) (ha _)
    have hE (γ : JumpTimes n) : (g γ j.castSucc : ℝ → ℝ) =ᵐ[volume]
        fun z => theta φ δ (a j.succ γ - z) - theta φ δ (a j.castSucc γ - z) := by
      rw [loading_bulk]
      filter_upwards [Lp.coeFn_sub (φ.intervalTest δ (a j.succ γ)) (φ.intervalTest δ (a j.castSucc
        γ)),
        (φ.tests_coeFn_provider δ (a j.succ γ)).2, (φ.tests_coeFn_provider δ (a j.castSucc γ)).2]
          with z hz hu hw
      rw [hz, Pi.sub_apply, hu, hw, intervalFunction_theta, intervalFunction_theta]; ring
    have hV (γ : JumpTimes n) : (v γ j.castSucc : ℝ → ℝ) =ᵐ[volume]
        fun z => φ.rescale δ (a j.succ γ - z) - φ.rescale δ (a j.castSucc γ - z) := by
      rw [loading_bulk]
      filter_upwards [Lp.coeFn_sub (φ.slopeTest δ (a j.succ γ)) (φ.slopeTest δ (a j.castSucc γ)),
        (φ.tests_coeFn_provider δ (a j.succ γ)).1, (φ.tests_coeFn_provider δ (a j.castSucc γ)).1]
          with z hz hu hw
      rw [hz, Pi.sub_apply, hu, hw]
    have hh := centered_L2_profile q (fun γ => g γ j.castSucc) (fun γ => v γ j.castSucc) _ _
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) => Lp ℝ 2 (volume : Measure ℝ))
        j.castSucc).integrable_comp hi)
      hE hV ((ht.1.comp ((ha j.succ).comp continuous_fst |>.sub continuous_snd)).sub
        (ht.1.comp ((ha j.castSucc).comp continuous_fst |>.sub continuous_snd))) (fun _ _ => hb _ _)
      (fun γ => (OneJumpLocalization.slope_profile_properties φ δ (a j.succ γ)).1.sub
        (OneJumpLocalization.slope_profile_properties φ δ (a j.castSucc γ)).1) ⟨hc.2.2.1, hc.2.2.2⟩
    simpa only [PiLp.sub_apply, hproj] using hh
  -- The terminal anchor cancels before applying the terminal FTC cancellation.
  have hterm : Integrable (fun γ => inner ℝ ((g γ - ∫ η, g η ∂q) (Fin.last n)) (v γ (Fin.last n))) q
    ∧
      (∫ γ, inner ℝ ((g γ - ∫ η, g η ∂q) (Fin.last n)) (v γ (Fin.last n)) ∂q) = 0 := by
    have hc := terminal_cancellation q φ δ (a (Fin.last n)) (ha _)
    have he (γ : JumpTimes n) (z : ℝ) := center_anchor q (fun η => theta φ δ (a (Fin.last n) η - z))
      (hc.1 z) (theta φ δ (-z)) γ
    have hE (γ : JumpTimes n) : (g γ (Fin.last n) : ℝ → ℝ) =ᵐ[volume]
        fun z => theta φ δ (a (Fin.last n) γ - z) - theta φ δ (-z) := by
      have heq : g γ (Fin.last n) = φ.intervalTest δ (a (Fin.last n) γ) :=
        loading_terminal (φ.intervalTest δ) x (0 : Fin (n + 1)) γ
      rw [heq]
      exact ((φ.tests_coeFn_provider δ (a (Fin.last n) γ)).2).trans
        (Eventually.of_forall fun z => intervalFunction_theta φ δ _ z)
    have hV (γ : JumpTimes n) : (v γ (Fin.last n) : ℝ → ℝ) =ᵐ[volume]
        fun z => φ.rescale δ (a (Fin.last n) γ - z) := by
      have heq : v γ (Fin.last n) = φ.slopeTest δ (a (Fin.last n) γ) :=
        loading_terminal (φ.slopeTest δ) x (0 : Fin (n + 1)) γ
      rw [heq]; exact (φ.tests_coeFn_provider δ (a (Fin.last n) γ)).1
    have hc' : Integrable (fun γ => ∫ z, ((theta φ δ (a (Fin.last n) γ - z) - theta φ δ (-z)) -
          ∫ η, theta φ δ (a (Fin.last n) η - z) - theta φ δ (-z) ∂q) * φ.rescale δ (a (Fin.last n) γ
            - z)) q ∧
        (∫ γ, (∫ z, ((theta φ δ (a (Fin.last n) γ - z) - theta φ δ (-z)) -
          ∫ η, theta φ δ (a (Fin.last n) η - z) - theta φ δ (-z) ∂q) * φ.rescale δ (a (Fin.last n) γ
            - z)) ∂q) = 0 := by
      simp only [he]; exact ⟨hc.2.2.1, hc.2.2.2⟩
    have hh := centered_L2_profile q (fun γ => g γ (Fin.last n)) (fun γ => v γ (Fin.last n)) _ _
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) => Lp ℝ 2 (volume : Measure ℝ)) (Fin.last
        n)).integrable_comp hi)
      hE hV ((ht.1.comp ((ha (Fin.last n)).comp continuous_fst |>.sub continuous_snd)).sub
        (ht.1.comp continuous_snd.neg)) (fun _ _ => hb _ _)
      (fun γ => (OneJumpLocalization.slope_profile_properties φ δ (a (Fin.last n) γ)).1) hc'
    simpa only [PiLp.sub_apply, hproj] using hh
  -- Sum the finitely many absolutely integrable coordinate contractions.
  have he (γ : JumpTimes n) : inner ℝ (g γ - ∫ η, g η ∂q) (v γ) =
      (∑ j : Fin n, inner ℝ ((g γ - ∫ η, g η ∂q) j.castSucc) (v γ j.castSucc)) +
        inner ℝ ((g γ - ∫ η, g η ∂q) (Fin.last n)) (v γ (Fin.last n)) := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  have hs := integrable_finsetSum Finset.univ (fun j _ => (hbulk j).1)
  refine ⟨(hs.add hterm.1).congr (Eventually.of_forall fun γ => (he γ).symm), ?_⟩
  calc
    _ = ∫ γ : JumpTimes n, (∑ j : Fin n, inner ℝ ((g γ - ∫ η, g η ∂q) j.castSucc) (v γ j.castSucc))
      +
        inner ℝ ((g γ - ∫ η, g η ∂q) (Fin.last n)) (v γ (Fin.last n)) ∂q :=
      integral_congr_ae (Eventually.of_forall he)
    _ = 0 := by
      rw [integral_add hs hterm.1, integral_finsetSum _ (fun j _ => (hbulk j).1), hterm.2]
      simp only [(hbulk _).2, Finset.sum_const_zero, add_zero]

/-- Averaging the Hilbert pairing over two quenched replicas gives the
cutoff covariance kernel; Z, `eq:covariance-kernel`. -/
theorem averaged_loading_pairing {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (x y : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1))
    (hi : Integrable (LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) y.val k)
      (Q_L M φ ε A χ hχ L y k)) :
    Integrable (fun γ => inner ℝ
      (∫ η, LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) y.val k η
        ∂Q_L M φ ε A χ hχ L y k)
      (LocalNoise.loading (φ.slopeTest ⟨ε.val, ε.property.1⟩) x.val 0 γ))
      (Q_L M φ ε A χ hχ L x 0) ∧
    (∫ γ, inner ℝ
      (∫ η, LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) y.val k η
        ∂Q_L M φ ε A χ hχ L y k)
      (LocalNoise.loading (φ.slopeTest ⟨ε.val, ε.property.1⟩) x.val 0 γ)
        ∂Q_L M φ ε A χ hχ L x 0) = K_L M φ ε A χ hχ L k x y := by
  let μ : Measure (JumpTimes n) := Q_L M φ ε A χ hχ L x 0
  let ν : Measure (JumpTimes (n - k.val)) := Q_L M φ ε A χ hχ L y k
  have : IsProbabilityMeasure μ := Q_L_probability M φ ε A χ hχ L x 0
  have : IsProbabilityMeasure ν := Q_L_probability M φ ε A χ hχ L y k
  have hK : Integrable (pairingIntegrand (primitiveε φ ε).val k x.val y.val) (ν.prod μ) :=
    (kernel_L_spec M φ ε A χ hχ L k x y).1
  have he (γ : JumpTimes n) : inner ℝ
      (∫ η, LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) y.val k η
        ∂Q_L M φ ε A χ hχ L y k)
      (LocalNoise.loading (φ.slopeTest ⟨ε.val, ε.property.1⟩) x.val 0 γ) =
      ∫ η, pairingIntegrand (primitiveε φ ε).val k x.val y.val (η, γ)
        ∂Q_L M φ ε A χ hχ L y k := by
    rw [real_inner_comm, ← integral_inner hi]
    apply integral_congr_ae
    exact Eventually.of_forall fun η => (real_inner_comm _ _).trans
      (loading_pairing φ ε k x.val y.val η γ)
  refine ⟨hK.integral_prod_right.congr (Eventually.of_forall fun γ => (he γ).symm), ?_⟩
  calc
    _ = ∫ γ : JumpTimes n, ∫ η,
        pairingIntegrand (primitiveε φ ε).val k x.val y.val (η, γ) ∂ν ∂μ :=
      integral_congr_ae (Eventually.of_forall he)
    _ = _ := (integral_prod_symm _ hK).symm

/-- Averaging the first-segment pairing gives the cutoff level-zero noise
kernel, with zero contribution from a higher start;
Z, `eq:white-noise-kernel`. -/
theorem averaged_noise_pairing {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (φ : RealMollifier) (ε : Scale)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (x y : Icc (-(A : ℝ)) A)
    (k : Fin (n.val + 1))
    (hi : Integrable (LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) y.val k)
      (Q_L M φ ε A χ hχ L y k)) :
    inner ℝ (∫ η, LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) y.val k η
      ∂Q_L M φ ε A χ hχ L y k)
      (PiLp.single 2 (0 : Fin (n.val + 1)) (φ.slopeTest ⟨ε.val, ε.property.1⟩ x.val)) =
        if k = 0 then J_L M φ ε A χ hχ L x y else 0 := by
  rw [real_inner_comm, ← integral_inner hi]
  by_cases hk : k = 0
  · subst k
    rw [ite_eq_left rfl]
    change (∫ η, inner ℝ
        (PiLp.single 2 (0 : Fin (n.val + 1)) (φ.slopeTest ⟨ε.val, ε.property.1⟩ x.val))
        (LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) y.val 0 η)
        ∂Q_L M φ ε A χ hχ L y 0) =
      ∫ η, noiseIntegrand (primitiveε φ ε).val x.val y.val η ∂Q_L M φ ε A χ hχ L y 0
    apply integral_congr_ae
    exact Eventually.of_forall fun η => (real_inner_comm _ _).trans
      (loading_noise_pairing n.pos φ ε x.val y.val η)
  · rw [ite_eq_right hk]
    have hkj : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk (Fin.ext h))
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun η => by
      change inner ℝ
        (PiLp.single 2 (0 : Fin (n.val + 1)) (φ.slopeTest ⟨ε.val, ε.property.1⟩ x.val))
        (LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) y.val k η) = 0
      rw [real_inner_comm]
      exact loading_noise_pairing_of_pos φ ε k hkj x.val y.val η

end PathLaws.StationaryOCY.BF.LocalCancellation
