/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoShortTimeActual
public import LeanPool.C187.C187KatoResolvent

/-! All-horizon exponential mass of the native configuration Brownian pair occupation. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

/-- A discounted first moment bounds every native ordered coefficient at every horizon. -/
theorem orderedOccupationMoment_le_discounted {X : Type*} [MeasurableSpace X]
    (P : ℝ → X → Measure X) (V : X → ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r)
    {q : ℝ≥0∞} (hq : q ≠ ∞)
    (hrow : ∀ x, (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r * s)) *
      (∫⁻ y, V y ∂P s x)) ≤ q)
    (n : ℕ) (T : ℝ) (hT : 0 ≤ T) (x : X) :
    C187.orderedOccupationMoment P V n T x ≤
      ENNReal.ofReal (Real.exp (r * T)) * q ^ n := by
  induction n generalizing T x with
  | zero =>
    simp only [C187.orderedOccupationMoment, pow_zero, mul_one]
    have h := ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hr hT))
    simpa using h
  | succ n ih =>
    let E (t : ℝ) := ENNReal.ofReal (Real.exp (r * t))
    let D (s : ℝ) := ENNReal.ofReal (Real.exp (-r * s))
    have hsplit (s : ℝ) : E (T - s) = D s * E T := by
      dsimp [E, D]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2; ring
    have hqp : q ^ n ≠ ∞ := by finiteness
    have hconst : E T * q ^ n ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hqp
    have htime : (∫⁻ s in Icc (0 : ℝ) T, D s * (∫⁻ y, V y ∂P s x)) ≤ q := by
      rw [← restrict_Ioc_eq_restrict_Icc]
      exact (lintegral_mono_set (show Ioc (0 : ℝ) T ⊆ Ioi 0 from fun _ h => h.1)).trans (hrow x)
    rw [C187.orderedOccupationMoment]
    calc
      _ ≤ ∫⁻ s in Icc (0 : ℝ) T, (D s * (∫⁻ y, V y ∂P s x)) * (E T * q ^ n) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) T))]
          with s hs
        calc
          _ ≤ ∫⁻ y, V y * (E (T-s) * q ^ n) ∂P s x :=
            lintegral_mono fun y => mul_le_mul_right (ih (T-s) (sub_nonneg.mpr hs.2) y) _
          _ = (∫⁻ y, V y ∂P s x) * (E (T-s) * q ^ n) :=
            lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              hqp)
          _ = _ := by rw [hsplit]; ac_rfl
      _ = (∫⁻ s in Icc (0 : ℝ) T, D s * (∫⁻ y, V y ∂P s x)) * (E T * q ^ n) :=
        lintegral_mul_const' _ _ hconst
      _ ≤ q * (E T * q ^ n) := mul_le_mul_left htime _
      _ = _ := by change _ = E T * q ^ (n+1); rw [pow_succ]; ac_rfl

attribute [local irreducible] configFreeLaw pairPotential

private theorem small_discounted_configRow {L : ℕ}
    (V : KatoConfiguration L → ℝ≥0∞) (hV : Measurable V)
    {T : ℝ} (hT : 0 < T) {q : ℝ≥0∞}
    (hocc : ∀ x : KatoConfiguration L,
      (∫⁻ t in Ioc (0 : ℝ) T, ∫⁻ y, V y ∂configFreeLaw x t.toNNReal) ≤ q)
    (x : KatoConfiguration L) :
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(Real.log 2 / T) * s)) *
      (∫⁻ y, V y ∂configFreeLaw x s.toNNReal)) ≤ 2 * q := by
  let P : ℝ → KatoConfiguration L → Measure (KatoConfiguration L) :=
    fun t z => configFreeLaw z t.toNNReal
  let Q : ℝ × KatoConfiguration L → ℝ≥0∞ :=
    (fun p : KatoConfiguration L × ℝ => ∫⁻ y, V y ∂configFreeLaw p.1 p.2.toNNReal) ∘ Prod.swap
  have hs : Measurable (Prod.swap : ℝ × KatoConfiguration L → KatoConfiguration L × ℝ) :=
    measurable_swap
  have hQ : Measurable Q :=
    (measurable_configFreeLaw_average (L := L) (f := V) hV).comp hs
  have hsemi : ∀ s > 0, ∀ t > 0, ∀ z : KatoConfiguration L,
      Q (s + t, z) = ∫⁻ y, Q (t, y) ∂P s z := by
    intro s hs' t ht z
    have heq : (s + t).toNNReal = s.toNNReal + t.toNNReal := Real.toNNReal_add hs'.le ht.le
    exact (congrArg (fun time => ∫⁻ y, V y ∂configFreeLaw z time) heq).trans
      (lintegral_configFreeLaw_comp z s.toNNReal t.toNNReal hV).symm
  have hprob (s : ℝ) (_hs : 0 < s) (z : KatoConfiguration L) : IsProbabilityMeasure (P s z) := by
    change IsProbabilityMeasure (configFreeLaw z s.toNNReal)
    infer_instance
  have hbound (z : KatoConfiguration L) : (∫⁻ t in Ioc (0 : ℝ) T, Q (t,z)) ≤ q := hocc z
  change (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(Real.log 2 / T) * t)) * Q (t,x)) ≤ 2 * q
  exact C187.discounted_occupation_le (X := KatoConfiguration L) (Q := Q) hQ P hprob hsemi hT
      hbound x

private theorem scaled_first_le_configKato {L : ℕ} (w : KatoPlane → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (T : ℝ) (x : KatoConfiguration L) :
    (∫⁻ t in Ioc (0 : ℝ) T, ∫⁻ y, scaledAbsolutePairWeight w c y ∂configFreeLaw x t.toNNReal) ≤
      ENNReal.ofReal c * configurationKato L w T := by
  let U (y : KatoConfiguration L) := ENNReal.ofReal |pairPotential w y|
  have hscale (y : KatoConfiguration L) :
      scaledAbsolutePairWeight w c y = ENNReal.ofReal c * U y :=
    ENNReal.ofReal_mul hc
  calc
    _ = ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal c * ∫⁻ y, U y ∂configFreeLaw x t.toNNReal := by
      apply lintegral_congr
      intro t
      simp_rw [hscale]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal c * ∫⁻ t in Ioc (0 : ℝ) T, ∫⁻ y, U y ∂configFreeLaw x t.toNNReal :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right (le_iSup (fun z : KatoConfiguration L =>
      ∫⁻ t in Ioc (0 : ℝ) T, ∫⁻ y, U y ∂configFreeLaw z t.toNNReal) x) _

/-- At every scale the literal potential has a discounted free row bounded by one half. -/
theorem exists_scaledAbsolutePairWeight_discounted_row {L : ℕ} {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ r > 0, ∀ x : KatoConfiguration L,
      (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r * s)) *
        (∫⁻ y, scaledAbsolutePairWeight w c y ∂configFreeLaw x s.toNNReal)) ≤
          (2 : ℝ≥0∞)⁻¹ := by
  let V : KatoConfiguration L → ℝ≥0∞ := scaledAbsolutePairWeight w c
  have hV : Measurable V := by
    have hu : Measurable (fun x : KatoConfiguration L => |pairPotential w x|) := by
      simpa only [Real.norm_eq_abs] using (measurable_pairPotential (L := L) hw).norm
    exact (hu.const_mul c).ennreal_ofReal
  have hsmall : Tendsto (fun T => ENNReal.ofReal c * configurationKato L w T)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c)
      (configurationKato_tendsto_zero (L := L) hw hKato) (Or.inr ENNReal.ofReal_ne_top)
  have hevent : ∀ᶠ T in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal c * configurationKato L w T < (4 : ℝ≥0∞)⁻¹ :=
    hsmall.eventually_lt tendsto_const_nhds (by simp)
  have hpos : ∀ᶠ T : ℝ in 𝓝[>] 0, 0 < T := self_mem_nhdsWithin
  obtain ⟨T, hT, hTsmall⟩ := (hpos.and hevent).exists
  have hocc (x : KatoConfiguration L) : (∫⁻ t in Ioc (0 : ℝ) T, ∫⁻ y, V y ∂configFreeLaw
      x t.toNNReal)
      ≤ (4 : ℝ≥0∞)⁻¹ := (scaled_first_le_configKato w hc T x).trans hTsmall.le
  refine ⟨Real.log 2 / T, div_pos (Real.log_pos (by norm_num)) hT, fun x => ?_⟩
  refine (small_discounted_configRow V hV hT hocc x).trans (le_of_eq ?_)
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

end C187.PassB
