/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.HeatKernel

/-!
# Paper, Remark `small-times`

If the kernel inequality `LY` holds for `0 < t < t₀`, then `LY(A, Λ + A/t₀, δ)` holds.

Proof (as in the paper): Lemma `Harnack-form` on `(0, t₀)` gives the kernel Harnack inequality
for `0 < s < r < t₀`; integrating it against `p_a(x,·)` and using the semigroup identity, the
function `(s, y) ↦ p_{a+s}(x,y)` satisfies the Harnack inequality on `(0, t₀)`, hence (Lemma
`Harnack-form` again) `Γ(log p_{a+s}(x,·)) ≤ δ ∂ₜ log p_{a+s}(x,·) + Λ + A/s` for `0 < s < t₀`.
For `t ≥ t₀` we take `s = t₀t/(t+t₀) < t₀` and `a = t - s`, for which `A/s = A/t₀ + A/t`
exactly; no limit `s ↑ t₀` is needed.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau



variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

namespace HeatKernelSpace

variable (H : HeatKernelSpace X)
variable [OpensMeasurableSpace X] [SecondCountableTopology X] [GeodesicSpace X]

/-- The small-time hypothesis of Remark `small-times`. -/
def LYBelow (A Λ δ t₀ : ℝ) : Prop :=
  ∀ t, 0 < t → t < t₀ → ∀ x : X, H.Floc univ (H.logp x t) ∧
    ∀ᵐ y ∂H.μ, H.Γ (H.logp x t) y ≤ δ * H.logp' x t y + Λ + A / t

/-- Lemma `Harnack-form` on `(0, t₀)`: the kernel Harnack inequality for small times. -/
lemma harnack_below {A Λ δ t₀ : ℝ} (hδ : 0 < δ) (hsmall : H.LYBelow A Λ δ t₀) (z : X) :
    ∀ s ∈ Ioo (0:ℝ) t₀, ∀ r ∈ Ioo (0:ℝ) t₀, s < r → ∀ y y' : X,
      H.logp z s y ≤ H.logp z r y' + harnackGap A Λ δ s r (dist y y') :=
  (LY_iff_harnack H.toEnergyStructure (a := 0) (b := t₀) hδ le_rfl
    (H.logp z) (H.logp' z) (H.logp_cont z) (H.logp'_cont z)
    (fun _r hr y => H.logp_hasDerivAt z hr.1 y)).mp (fun r hr => hsmall r hr.1 hr.2 z)

/-- Integrating the kernel Harnack inequality against `p_a(x,·)`: the function
`(s, y) ↦ log p_{a+s}(x,y)` satisfies the Harnack inequality on `(0, t₀)`. -/
lemma harnack_shift {A Λ δ t₀ a : ℝ} (hδ : 0 < δ) (ha : 0 < a)
    (hsmall : H.LYBelow A Λ δ t₀) (x : X) {s r : ℝ} (hs : s ∈ Ioo (0 : ℝ) t₀)
    (hr : r ∈ Ioo (0 : ℝ) t₀) (hsr : s < r) (y y' : X) :
    H.logp x (a + s) y ≤ H.logp x (a + r) y' + harnackGap A Λ δ s r (dist y y') := by
  have hr0 : 0 < r := hr.1
  have hs0 : 0 < s := hs.1
  have hpt : ∀ z, H.p a x z * H.p s z y ≤
      Real.exp (harnackGap A Λ δ s r (dist y y')) * (H.p a x z * H.p r z y') := by
    intro z
    have h1 := H.harnack_below hδ hsmall z s hs r hr hsr y y'
    have h2 : H.p s z y ≤ H.p r z y' * Real.exp (harnackGap A Λ δ s r (dist y y')) := by
      have e1 : H.p s z y = Real.exp (H.logp z s y) := (Real.exp_log (H.pos s hs0 z y)).symm
      have e2 : H.p r z y' = Real.exp (H.logp z r y') := (Real.exp_log (H.pos r hr0 z y')).symm
      rw [e1, e2, ← Real.exp_add]
      exact Real.exp_le_exp.mpr h1
    have h3 := mul_le_mul_of_nonneg_left h2 (H.pos a ha x z).le
    calc H.p a x z * H.p s z y
        ≤ H.p a x z * (H.p r z y' * Real.exp (harnackGap A Λ δ s r (dist y y'))) := h3
      _ = Real.exp (harnackGap A Λ δ s r (dist y y')) * (H.p a x z * H.p r z y') := by ring
  have hint : Integrable (fun z => H.p a x z * H.p r z y') H.μ := by
    apply Integrable.of_integral_ne_zero
    rw [← H.semigroup a ha r hr0 x y']
    exact (H.pos _ (by linarith) x y').ne'
  have hmono : H.p (a + s) x y ≤
      Real.exp (harnackGap A Λ δ s r (dist y y')) * H.p (a + r) x y' := by
    rw [H.semigroup a ha s hs0 x y, H.semigroup a ha r hr0 x y', ← integral_const_mul]
    exact integral_mono_of_nonneg
      (Eventually.of_forall fun z => mul_nonneg (H.pos a ha x z).le (H.pos s hs0 z y).le)
      (hint.const_mul _) (Eventually.of_forall hpt)
  have hpos := H.pos (a + r) (by linarith) x y'
  have hpos' := H.pos (a + s) (by linarith) x y
  unfold logp
  calc Real.log (H.p (a + s) x y)
      ≤ Real.log (Real.exp (harnackGap A Λ δ s r (dist y y')) * H.p (a + r) x y') :=
        Real.log_le_log hpos' hmono
    _ = Real.log (H.p (a + r) x y') + harnackGap A Λ δ s r (dist y y') := by
        rw [Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp, add_comm]

omit [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [GeodesicSpace X] in
lemma shift_mapsTo {t₀ a : ℝ} (ha : 0 ≤ a) :
    MapsTo (fun q : ℝ × X => ((a + q.1, q.2) : ℝ × X))
      (Ioo 0 t₀ ×ˢ univ) (Ioo 0 (a + t₀) ×ˢ univ) := by
  intro q hq
  exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, mem_univ _⟩

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [GeodesicSpace X] in
lemma shift_cont (x : X) {t₀ a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun q : ℝ × X => H.logp x (a + q.1) q.2) (Ioo 0 t₀ ×ˢ univ) := by
  have hgc : Continuous (fun q : ℝ × X => ((a + q.1, q.2) : ℝ × X)) :=
    (continuous_const.add continuous_fst).prodMk continuous_snd
  have hc := (H.logp_cont x (b := a + t₀)).comp hgc.continuousOn (shift_mapsTo (t₀ := t₀) ha)
  exact hc.congr fun _ _ => rfl

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [GeodesicSpace X] in
lemma shift_cont' (x : X) {t₀ a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun q : ℝ × X => H.logp' x (a + q.1) q.2) (Ioo 0 t₀ ×ˢ univ) := by
  have hgc : Continuous (fun q : ℝ × X => ((a + q.1, q.2) : ℝ × X)) :=
    (continuous_const.add continuous_fst).prodMk continuous_snd
  have hc := (H.logp'_cont x (b := a + t₀)).comp hgc.continuousOn (shift_mapsTo (t₀ := t₀) ha)
  exact hc.congr fun _ _ => rfl

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [GeodesicSpace X] in
lemma shift_deriv (x : X) {t₀ a : ℝ} (ha : 0 < a) :
    ∀ r ∈ Ioo (0:ℝ) t₀, ∀ y,
      HasDerivAt (fun s => H.logp x (a + s) y) (H.logp' x (a + r) y) r := by
  intro r hr y
  have h : 0 < a + r := by linarith [hr.1]
  exact (H.logp_hasDerivAt x h y).comp_const_add a r

/-- The shifted kernel `(s, y) ↦ p_{a+s}(x,y)` satisfies the slice Li–Yau inequality on
`(0, t₀)`, provided the kernel satisfies it for `0 < t < t₀`. -/
theorem LY_shift {A Λ δ t₀ a : ℝ} (hδ : 0 < δ) (ha : 0 < a)
    (hsmall : H.LYBelow A Λ δ t₀) (x : X) {s : ℝ} (hs : 0 < s) (hst : s < t₀) :
    H.Floc univ (fun y => H.logp x (a + s) y) ∧
      ∀ᵐ y ∂H.μ, H.Γ (fun y => H.logp x (a + s) y) y ≤ δ * H.logp' x (a + s) y + Λ + A / s :=
  (LY_iff_harnack H.toEnergyStructure (a := 0) (b := t₀) (A := A) (Λ := Λ) hδ le_rfl
    (fun s y => H.logp x (a + s) y) (fun s y => H.logp' x (a + s) y)
    (H.shift_cont x ha.le) (H.shift_cont' x ha.le) (H.shift_deriv x ha)).mpr
    (fun _ hs _ hr hsr y y' => H.harnack_shift hδ ha hsmall x hs hr hsr y y') s ⟨hs, hst⟩

/-- Paper, Remark `small-times`: if the kernel inequality holds for `0 < t < t₀`, then the
kernel satisfies `LY(A, Λ + A/t₀, δ)`. -/
theorem LY_of_small_times {A Λ δ t₀ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (ht₀ : 0 < t₀)
    (hsmall : H.LYBelow A Λ δ t₀) :
    H.LY A (Λ + A / t₀) δ := by
  intro t ht x
  have hA0 : 0 ≤ A / t₀ := div_nonneg hA ht₀.le
  by_cases htt : t < t₀
  · obtain ⟨h1, h2⟩ := hsmall t ht htt x
    exact ⟨h1, h2.mono fun y hy => by linarith⟩
  · replace htt : t₀ ≤ t := not_lt.mp htt
    set s := t₀ * t / (t + t₀) with hs_def
    have hsum : 0 < t + t₀ := by linarith
    have hs : 0 < s := div_pos (mul_pos ht₀ ht) hsum
    have hst₀ : s < t₀ := by
      rw [hs_def, div_lt_iff₀ hsum]; nlinarith
    have hst : s < t := by
      rw [hs_def, div_lt_iff₀ hsum]; nlinarith
    have hAs : A / s = A / t₀ + A / t := by
      rw [hs_def]; field_simp
    obtain ⟨h1, h2⟩ := H.LY_shift (a := t - s) hδ (by linarith) hsmall x hs hst₀
    have e : t - s + s = t := by ring
    rw [e] at h1 h2
    exact ⟨h1, h2.mono fun y hy => by rw [hAs] at hy; linarith⟩

end HeatKernelSpace

end LiYau
