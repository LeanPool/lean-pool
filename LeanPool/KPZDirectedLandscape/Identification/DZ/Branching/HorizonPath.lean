/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Inputs
public import LeanPool.KPZDirectedLandscape.Identification.Existence.MarginalFact
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw

import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepErr
import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepHorizon
import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepShape
import Mathlib.Topology.Order.Compact

/-!
# `R ◇ L_{0,s}` as a random continuous path

`exists_horizonPath`: for `0 < s ≤ 1` there is a measurable `C(ℝ)^k`-valued map agreeing almost
surely with `(H_i - H_i(0))_i`, `H_i = R_i ◇ L_{0,s}`, and by DZ Theorem 2.9 its law is
`horizonLaw a`. Almost surely `R_i` has linear growth and `L_{0,s}` a parabolic shape, so near any
endpoint the supremum defining `H_i` may be taken over a compact set and `H_i` is continuous.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace KPZIdentification.DZ.Branching

open KPZDirectedLandscape KPZIdentification.Transport PathLaws.DL.Draft

/-- The shape bound of the slab `L_{0,s}` with constant `ρ`. -/
private def SlabShape (ρ s : ℝ) (S : C(ℝ × ℝ, ℝ)) : Prop :=
  ∀ x w : ℝ, |S (x, w) + (x - w) ^ 2 / s| ≤ ρ * tailStepErr s (|x| + |w|)

private theorem isClosed_slabShape (ρ s : ℝ) : IsClosed {S | SlabShape ρ s S} := by
  simp only [SlabShape, ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun w => isClosed_le
    (((continuous_eval_const (x, w)).add continuous_const).abs) continuous_const

/-- Linear growth of `f` and the shape bound make `f ◇ S` continuous. -/
private theorem continuous_leftComp_of_shape {f : C(ℝ, ℝ)} {S : C(ℝ × ℝ, ℝ)} {α Λ ρ s : ℝ}
    (hα : 0 ≤ α) (hρ : 0 ≤ ρ) (hs : 0 < s) (hs1 : s ≤ 1) (hf : ∀ x, f x ≤ α * |x| + Λ)
    (hS : SlabShape ρ s S) : Continuous (leftComp f S) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  set b := |y| + 1
  have hb : 0 ≤ b := by positivity
  set P := α + 16 * ρ
  set Q := |Λ| + 2 * (ρ * (136 + 16 * b)) + b ^ 2 + |f 0| + b ^ 2 / s
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ Q := by positivity
  set M := 2 * P + 2 * Q + 1
  have hM : 0 ≤ M := by positivity
  have hfar : ∀ z, |z| ≤ b → ∀ x, M < |x| → f x + S (x, z) ≤ f 0 + S (0, z) := by
    intro z hz x hx
    have k1 := mul_le_mul_of_nonneg_left
      (tailStepErr_le_lin hs hs1 (by positivity : 0 ≤ |x| + |z|)) hρ
    have k2 := mul_le_mul_of_nonneg_left
      (tailStepErr_le_lin hs hs1 (by positivity : 0 ≤ |(0 : ℝ)| + |z|)) hρ
    have h1 := (abs_le.mp (hS x z)).2
    have h2 := (abs_le.mp (hS 0 z)).1
    have h3 := hf x
    have h4 : (x - z) ^ 2 ≤ (x - z) ^ 2 / s := le_div_self (sq_nonneg _) hs hs1
    have hz2 : z ^ 2 ≤ b ^ 2 := by rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg z) hz 2
    have h5 : (0 - z) ^ 2 / s ≤ b ^ 2 / s := by
      rw [zero_sub, neg_sq]; exact div_le_div_of_nonneg_right hz2 hs.le
    have h6 : |x| ^ 2 / 2 - b ^ 2 ≤ (x - z) ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg (x - 2 * z)]
    have hρz : ρ * |z| ≤ ρ * b := mul_le_mul_of_nonneg_left hz hρ
    have hx1 : 1 ≤ |x| := by linarith
    have h7 : P * |x| + Q ≤ |x| ^ 2 / 2 := by nlinarith
    rw [abs_zero, zero_add] at k2 h2
    have e1 : P * |x| = α * |x| + 16 * (ρ * |x|) := by ring
    have e2 : Q = |Λ| + 2 * (ρ * (136 + 16 * b)) + b ^ 2 + |f 0| + b ^ 2 / s := rfl
    have := le_abs_self Λ
    have := neg_abs_le (f 0)
    linarith
  have hcont : Continuous fun y' => sSup ((fun x => f x + S (x, y')) '' Icc (-M) M) :=
    isCompact_Icc.continuous_sSup (f := fun y' x => f x + S (x, y')) (by
      simp only [Function.HasUncurry.uncurry, id]
      fun_prop)
  refine hcont.continuousAt.congr (eventually_of_mem (Metric.ball_mem_nhds y one_pos)
    fun y' hy' => ?_)
  have hy'b : |y'| ≤ b := by
    rw [Metric.mem_ball, Real.dist_eq] at hy'
    have := abs_sub_abs_le_abs_sub y' y
    linarith
  have hbdd : BddAbove ((fun x => f x + S (x, y')) '' Icc (-M) M) :=
    (isCompact_Icc.image_of_continuousOn (by fun_prop)).bddAbove
  have hle : ∀ x, f x + S (x, y') ≤ sSup ((fun x => f x + S (x, y')) '' Icc (-M) M) := by
    intro x
    rcases le_or_gt |x| M with h | h
    · exact le_csSup hbdd ⟨x, abs_le.mp h, rfl⟩
    · exact (hfar y' hy'b x h).trans (le_csSup hbdd ⟨0, ⟨by linarith, hM⟩, rfl⟩)
  refine le_antisymm (csSup_le ⟨_, 0, ⟨by linarith, hM⟩, rfl⟩ ?_) (ciSup_le hle)
  rintro _ ⟨x, -, rfl⟩
  exact le_ciSup (f := fun x => f x + S (x, y')) ⟨_, by rintro _ ⟨x, rfl⟩; exact hle x⟩ x

/-- Laws of random continuous tuples are determined by the tuples as functions. -/
private theorem measure_eq_of_map_coe {k : ℕ} {ν₁ ν₂ : Measure (Fin k → C(ℝ, ℝ))}
    (h : ν₁.map (fun R i y => R i y) = ν₂.map (fun (R : Fin k → C(ℝ, ℝ)) i (y : ℝ) => R i y)) :
    ν₁ = ν₂ := by
  have hm := measurable_horizon_coe k
  have hgen : (MeasurableSpace.pi : MeasurableSpace (Fin k → C(ℝ, ℝ))) =
      MeasurableSpace.comap (fun R i (y : ℝ) => R i y) MeasurableSpace.pi := by
    simp only [MeasurableSpace.pi, ContinuousMap.measurableSpace_eq_iSup_comap_eval,
      MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  refine Measure.ext fun S hS => ?_
  rw [hgen] at hS
  obtain ⟨S', hS', rfl⟩ := hS
  rw [← Measure.map_apply hm hS', h, Measure.map_apply hm hS']

/-- An increasing sequence of events whose complements have vanishing probability has full
measure. -/
private theorem ae_exists_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {p : ℕ → Ω → Prop} {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (h : ∀ n, ν {ω | ¬ p n ω} ≤ ENNReal.ofReal (u n)) : ∀ᵐ ω ∂ν, ∃ n, p n ω := by
  have h0 : Tendsto (fun n => ENNReal.ofReal (u n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hu
  refine le_antisymm (ge_of_tendsto' h0 fun n => (measure_mono fun ω hω => ?_).trans (h n)) bot_le
  exact fun hp => hω ⟨n, hp⟩

/-- **`R ◇ L_{0,s}` as a random element of `C(ℝ)^k`**, with the stationary-horizon law. -/
theorem exists_horizonPath {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) (hSH : StationaryHorizonInvarianceStatement P) {k : ℕ}
    {a : Fin k → ℝ} (ha : StrictMono a) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ Hc : (Fin k → C(ℝ, ℝ)) × Field → Fin k → C(ℝ, ℝ), Measurable Hc ∧
      (∀ᵐ p ∂((horizonLaw a).prod (dovFieldLaw P : Measure Field)), ∀ i x,
        Hc p i x = compFromZero (p.1 i) p.2 hs x - compFromZero (p.1 i) p.2 hs 0) ∧
      ((horizonLaw a).prod (dovFieldLaw P : Measure Field)).map Hc = horizonLaw a := by
  classical
  obtain ⟨α, C, c, hα, hc, htail⟩ := tailStep_horizon_tail ha
  obtain ⟨c', δ', -, -, Rg, -, hRg0, -, hshape⟩ := tailStep_dov_shape hP
  set ν := (horizonLaw a).prod (dovFieldLaw P : Measure Field)
  let G₁ : Set (Fin k → C(ℝ, ℝ)) := ⋃ n : ℕ, (tailStepHorizonBad α (n + 1))ᶜ
  let G₂ : Set Field := ⋃ n : ℕ, fieldSlab 0 s hs ⁻¹' {S | SlabShape n s S}
  have hG₁ : MeasurableSet G₁ :=
    MeasurableSet.iUnion fun n => (measurableSet_tailStepHorizonBad _ _).compl
  have hG₂ : MeasurableSet G₂ := MeasurableSet.iUnion fun n =>
    (measurable_fieldSlab 0 s hs) (isClosed_slabShape _ _).measurableSet
  have ae₁ : ∀ᵐ R ∂(horizonLaw a), R ∈ G₁ := by
    have hlim : Tendsto (fun n : ℕ => C * Real.exp (-(c * ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => c * ((n : ℝ) + 1)) atTop atTop :=
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop hc
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
    have h := ae_exists_of_tendsto (ν := horizonLaw a)
      (p := fun n R => R ∈ (tailStepHorizonBad (k := k) α ((n : ℝ) + 1))ᶜ) hlim fun n => by
        simpa using htail (n + 1) (by positivity)
    filter_upwards [h] with R hR
    exact mem_iUnion.2 hR
  have ae₂ : ∀ᵐ L ∂(dovFieldLaw P : Measure Field), L ∈ G₂ := by
    filter_upwards [hshape] with L hL
    obtain ⟨n, hn⟩ := exists_nat_ge (Rg L)
    refine mem_iUnion.2 ⟨n, fun x w => ?_⟩
    have h := hL 0 s hs le_rfl hs1 x w
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right hn (tailStepErr_nonneg _ _ hs))
  have hcont : ∀ p ∈ G₁ ×ˢ G₂, ∀ i, Continuous (compFromZero (p.1 i) p.2 hs) := by
    rintro ⟨R, L⟩ ⟨h1, h2⟩ i
    obtain ⟨n, hn⟩ := mem_iUnion.1 h1
    obtain ⟨m, hm⟩ := mem_iUnion.1 h2
    refine continuous_leftComp_of_shape (Λ := (n : ℝ) + 1) hα (Nat.cast_nonneg m) hs hs1
      (fun x => ?_) hm
    by_contra hlt
    exact hn ⟨i, Or.inr ⟨x, not_le.1 hlt⟩⟩
  have hmG : MeasurableSet (G₁ ×ˢ G₂) := hG₁.prod hG₂
  let Hc : (Fin k → C(ℝ, ℝ)) × Field → Fin k → C(ℝ, ℝ) := fun p i =>
    if hp : p ∈ G₁ ×ˢ G₂ then ⟨fun x => compFromZero (p.1 i) p.2 hs x -
      compFromZero (p.1 i) p.2 hs 0, (hcont p hp i).sub continuous_const⟩ else 0
  have hval (p : (Fin k → C(ℝ, ℝ)) × Field) (i : Fin k) (x : ℝ) : Hc p i x =
      if p ∈ G₁ ×ˢ G₂ then horizonEvolve 0 s hs p i x else 0 := by
    by_cases hp : p ∈ G₁ ×ˢ G₂
    · simp only [Hc, dite_eq_left hp, ite_eq_left hp]; rfl
    · simp only [Hc, dite_eq_right hp, ite_eq_right hp]; rfl
  have hHc : Measurable Hc := by
    refine measurable_pi_iff.2 fun i => ContinuousMap.measurable_iff_eval.mpr fun x => ?_
    simp only [hval]
    exact Measurable.ite hmG ((measurable_pi_apply x).comp
      ((measurable_pi_apply i).comp (measurable_horizonEvolve 0 s hs))) measurable_const
  have hae : ∀ᵐ p ∂ν, p ∈ G₁ ×ˢ G₂ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae₁,
      Measure.quasiMeasurePreserving_snd.ae ae₂] with p h1 h2
    exact ⟨h1, h2⟩
  refine ⟨Hc, hHc, ?_, measure_eq_of_map_coe ?_⟩
  · filter_upwards [hae] with p hp i x
    rw [hval, ite_eq_left hp]
    rfl
  · rw [Measure.map_map (measurable_horizon_coe k) hHc, ← hSH k a ha 0 s hs]
    refine Measure.map_congr ?_
    filter_upwards [hae] with p hp
    funext i x
    change Hc p i x = _
    rw [hval, ite_eq_left hp]

end KPZIdentification.DZ.Branching

end
