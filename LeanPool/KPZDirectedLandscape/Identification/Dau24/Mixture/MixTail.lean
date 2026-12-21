/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Mixture.MixMeasure
public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Mixture.Ratio
import LeanPool.KPZDirectedLandscape.Identification.Dau24.Mixture.WallMonotone
import LeanPool.KPZDirectedLandscape.Identification.Dau24.Tails.Package

/-! # MIX-M: mass and exponential tail of the mixing measure

DAU24-PLAN §2.6 (N7). For the mixing measure `m` (`mixMeasure`) with `E X⁴ < ∞`:

* `one_le_mixMeasure_univ`, `mixMeasure_univ_lt_top`: `1 ≤ m(ℝ) = E X < ∞`;
* `mixMeasure_tail`: `m{|σ| > u} ≤ C e^{-cu}`.

For the tail: on `NI_J` one has `X(0) > A₂(0)`, `X(T) > A₂(T)`, so a slope `|X(T) - X(0)| > Tu`
forces `X(T) > A₂(0) + Tu` or `X(0) > A₂(T) + Tu`, two increasing events. Hence (DAU-MCJ and the
Gibbs property) the conditional probability of a large slope is at most some `r(L)` with
`E r = P(A₁(T) > A₂(0) + Tu) + P(A₁(0) > A₂(T) + Tu)`, exponentially small, and
`X r ≤ λ X² + λ⁻¹ r²`. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace KPZIdentification.Dau24.Mixture

open PathLaws PathLaws.DL PathLaws.DL.Draft PathLaws.BrownianBridgeGibbs
  KPZIdentification.Dau24.Interface KPZIdentification.Dau24.Tails

variable {S : ℝ} {T : ℝ≥0} {P : ProbabilityMeasure LineEnsemble}

/-- The total mass of the mixing measure is the mean avoidance ratio. -/
theorem mixMeasure_univ (hS : -S < S) (hS0 : -S ≤ 0) (hTS : (T : ℝ) ≤ S) :
    mixMeasure P hS hS0 hTS univ = ∫⁻ L, avoidRatio hS T L ∂(P : Measure LineEnsemble) := by
  rw [← lintegral_one, lintegral_mixMeasure P hS hS0 hTS measurable_const]
  simp only [lintegral_one, Measure.restrict_apply_univ, avoidRatio]

private theorem topAvoid_subset_jAvoid (L : LineEnsemble) :
    topAvoid (-S) S L ⊆ jAvoid S T (L 1) := fun _ hX u _ => hX u

theorem one_le_mixMeasure_univ (hP : IsParabolicAiryLineEnsembleLaw P) (hS : -S < S)
    (hS0 : -S ≤ 0) (hTS : (T : ℝ) ≤ S) : 1 ≤ mixMeasure P hS hS0 hTS univ := by
  rw [mixMeasure_univ]
  have hZ := (top_gibbs_lintegral hP hS (fun _ => 0) measurable_const).1
  calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂(P : Measure LineEnsemble) := by simp
    _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [hZ] with L hL
        rw [avoidRatio, ← ENNReal.inv_mul_cancel hL.ne' (measure_ne_top _ _)]
        exact mul_le_mul_right (measure_mono (topAvoid_subset_jAvoid L)) _

private theorem le_one_add_pow_four (x : ℝ≥0∞) : x ≤ 1 + x ^ 4 := by
  rcases le_total x 1 with h | h
  · exact h.trans le_self_add
  · exact (le_self_pow₀ h (by norm_num)).trans le_add_self

private theorem sq_le_one_add_pow_four (x : ℝ≥0∞) : x ^ 2 ≤ 1 + x ^ 4 := by
  rcases le_total x 1 with h | h
  · exact (pow_le_one₀ bot_le h).trans le_self_add
  · exact (pow_le_pow_right₀ h (by norm_num)).trans le_add_self

theorem mixMeasure_univ_lt_top (hS : -S < S) (hS0 : -S ≤ 0) (hTS : (T : ℝ) ≤ S)
    (hX : ∫⁻ L, avoidRatio hS T L ^ 4 ∂(P : Measure LineEnsemble) < ∞) :
    mixMeasure P hS hS0 hTS univ < ∞ := by
  rw [mixMeasure_univ]
  refine (lintegral_mono fun L => le_one_add_pow_four _).trans_lt ?_
  rw [lintegral_add_left measurable_const]
  exact ENNReal.add_lt_top.2 ⟨by simp, hX⟩

/-- Exponential upper tail of the difference of two one-point values of the ensemble. -/
private theorem ale_difference_tail (hP : IsParabolicAiryLineEnsembleLaw P) (i j : ℕ) (s t : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ v : ℝ, 0 ≤ v →
      (P : Measure LineEnsemble) {L | v + L j t < L i s} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h₁⟩ := ale_rank_one_point_tail hP i s
  obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := ale_rank_one_point_tail hP j t
  refine ⟨C₁ + C₂, min c₁ c₂ / 2, by positivity, by positivity, fun v hv => ?_⟩
  have hv2 : 0 ≤ v / 2 := by positivity
  have hsub : {L : LineEnsemble | v + L j t < L i s} ⊆
      {L | v / 2 < |L i s|} ∪ {L | v / 2 < |L j t|} := by
    intro L hL
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon
    have h3 : v + L j t < L i s := hL
    linarith [le_abs_self (L i s), neg_abs_le (L j t), hcon.1, hcon.2]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P : Measure LineEnsemble) _)]
  apply ENNReal.ofReal_le_ofReal
  have e₁ : Real.exp (-(c₁ * (v / 2))) ≤ Real.exp (-(min c₁ c₂ / 2 * v)) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_left c₁ c₂])
  have e₂ : Real.exp (-(c₂ * (v / 2))) ≤ Real.exp (-(min c₁ c₂ / 2 * v)) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_right c₁ c₂])
  calc (P : Measure LineEnsemble).real {L | v + L j t < L i s}
      ≤ (P : Measure LineEnsemble).real {L | v / 2 < |L i s|} +
          (P : Measure LineEnsemble).real {L | v / 2 < |L j t|} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ C₁ * Real.exp (-(c₁ * (v / 2))) + C₂ * Real.exp (-(c₂ * (v / 2))) :=
        add_le_add (h₁ _ hv2) (h₂ _ hv2)
    _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left e₁ hC₁.le)
          (mul_le_mul_of_nonneg_left e₂ hC₂.le)

/-- Weighted arithmetic–geometric inequality in `ℝ≥0∞`. -/
private theorem mul_le_weighted_sq {l : ℝ≥0∞} (h0 : l ≠ 0) (ht : l ≠ ∞) (x r : ℝ≥0∞) :
    x * r ≤ l * x ^ 2 + l⁻¹ * r ^ 2 := by
  rcases le_total r (l * x) with h | h
  · calc x * r ≤ x * (l * x) := mul_le_mul_right h x
      _ = l * x ^ 2 := by ring
      _ ≤ _ := le_self_add
  · calc x * r = l⁻¹ * (l * x) * r := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]
      _ ≤ l⁻¹ * r * r := mul_le_mul_left (mul_le_mul_right h _) _
      _ = l⁻¹ * r ^ 2 := by ring
      _ ≤ _ := le_add_self

private theorem ofReal_combine {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 0 ≤ e) : ENNReal.ofReal a * ENNReal.ofReal b +
      ENNReal.ofReal c * 2 * ENNReal.ofReal e = ENNReal.ofReal (a * b + c * 2 * e) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ha,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hc, ENNReal.ofReal_ofNat]

/-- The increasing test dominating a large slope on `NI_J`: the number of true events among
`X(T) > v + g(0)` and `X(0) > v + g(T)`. -/
private noncomputable def slopeTest (hS0 : -S ≤ 0) (hTS : (T : ℝ) ≤ S) (v : ℝ)
    (q : (ℝ × ℝ × C(ℝ, ℝ)) × C(Icc (-S) S, ℝ)) : ℝ≥0∞ :=
  {q : (ℝ × ℝ × C(ℝ, ℝ)) × C(Icc (-S) S, ℝ) |
    v + q.1.2.2 0 < q.2 (ptT hS0 hTS)}.indicator 1 q +
  {q : (ℝ × ℝ × C(ℝ, ℝ)) × C(Icc (-S) S, ℝ) |
    v + q.1.2.2 T < q.2 (ptZero hS0 hTS)}.indicator 1 q

private theorem measurableSet_slope (t : ℝ) (u : Icc (-S) S) (v : ℝ) :
    MeasurableSet {q : (ℝ × ℝ × C(ℝ, ℝ)) × C(Icc (-S) S, ℝ) | v + q.1.2.2 t < q.2 u} :=
  measurableSet_lt
    (((ContinuousMap.measurable_eval t).comp measurable_fst.snd.snd).const_add v)
    ((ContinuousMap.measurable_eval u).comp measurable_snd)

private theorem measurable_slopeTest (hS0 : -S ≤ 0) (hTS : (T : ℝ) ≤ S) (v : ℝ) :
    Measurable (slopeTest hS0 hTS v) :=
  (measurable_one.indicator (measurableSet_slope _ _ v)).add
    (measurable_one.indicator (measurableSet_slope _ _ v))

private theorem slopeTest_le_two (hS0 : -S ≤ 0) (hTS : (T : ℝ) ≤ S) (v : ℝ)
    (q : (ℝ × ℝ × C(ℝ, ℝ)) × C(Icc (-S) S, ℝ)) : slopeTest hS0 hTS v q ≤ 2 := by
  rw [← one_add_one_eq_two]
  exact add_le_add (indicator_le_self' (fun _ _ => bot_le) q)
    (indicator_le_self' (fun _ _ => bot_le) q)

private theorem slopeTest_mono (hS0 : -S ≤ 0) (hTS : (T : ℝ) ≤ S) (v : ℝ)
    (e : ℝ × ℝ × C(ℝ, ℝ)) {X X' : C(Icc (-S) S, ℝ)} (h : ∀ u, X u ≤ X' u) :
    slopeTest hS0 hTS v (e, X) ≤ slopeTest hS0 hTS v (e, X') := by
  have key (t : ℝ) (u : Icc (-S) S) :
      {q : (ℝ × ℝ × C(ℝ, ℝ)) × C(Icc (-S) S, ℝ) | v + q.1.2.2 t < q.2 u}.indicator
        (1 : (ℝ × ℝ × C(ℝ, ℝ)) × C(Icc (-S) S, ℝ) → ℝ≥0∞) (e, X) ≤
      {q : (ℝ × ℝ × C(ℝ, ℝ)) × C(Icc (-S) S, ℝ) | v + q.1.2.2 t < q.2 u}.indicator 1 (e, X') := by
    by_cases hX : v + e.2.2 t < X u
    · rw [indicator_of_mem (show (e, X) ∈ {q : (ℝ × ℝ × C(ℝ, ℝ)) × C(Icc (-S) S, ℝ) |
          v + q.1.2.2 t < q.2 u} from hX),
        indicator_of_mem (show (e, X') ∈ {q : (ℝ × ℝ × C(ℝ, ℝ)) × C(Icc (-S) S, ℝ) |
          v + q.1.2.2 t < q.2 u} from hX.trans_le (h u))]
      rfl
    · rw [indicator_of_notMem (show (e, X) ∉ {q : (ℝ × ℝ × C(ℝ, ℝ)) × C(Icc (-S) S, ℝ) |
          v + q.1.2.2 t < q.2 u} from hX)]
      exact bot_le
  exact add_le_add (key _ _) (key _ _)

/-- On `NI_J`, a slope larger than `u` in absolute value is seen by `slopeTest` at `v = T u`. -/
private theorem slope_le_slopeTest (hS0 : -S ≤ 0) (hT : (0 : ℝ) < T) (hTS : (T : ℝ) ≤ S) (u : ℝ)
    (e : ℝ × ℝ × C(ℝ, ℝ)) {X : C(Icc (-S) S, ℝ)} (hX : X ∈ jAvoid S T e.2.2) :
    {σ : ℝ | u < |σ|}.indicator (1 : ℝ → ℝ≥0∞) (midDrift hS0 hTS X) ≤
      slopeTest hS0 hTS (T * u) (e, X) := by
  by_cases h : u < |midDrift hS0 hTS X|
  swap
  · rw [indicator_of_notMem (show midDrift hS0 hTS X ∉ {σ : ℝ | u < |σ|} from h)]
    exact bot_le
  rw [indicator_of_mem (show midDrift hS0 hTS X ∈ {σ : ℝ | u < |σ|} from h), Pi.one_apply]
  have h0 : e.2.2 0 < X (ptZero hS0 hTS) := hX (ptZero hS0 hTS) (Or.inl le_rfl)
  have h1 : e.2.2 T < X (ptT hS0 hTS) := hX (ptT hS0 hTS) (Or.inr le_rfl)
  have hdiv : (T : ℝ) * midDrift hS0 hTS X = X (ptT hS0 hTS) - X (ptZero hS0 hTS) :=
    mul_div_cancel₀ _ hT.ne'
  rcases lt_abs.1 h with h | h
  · have h2 : T * u + e.2.2 0 < X (ptT hS0 hTS) := by
      nlinarith [mul_lt_mul_of_pos_left h hT]
    refine le_trans (le_of_eq ?_) le_self_add
    rw [indicator_of_mem (show (e, X) ∈ {q : (ℝ × ℝ × C(ℝ, ℝ)) × C(Icc (-S) S, ℝ) |
      T * u + q.1.2.2 0 < q.2 (ptT hS0 hTS)} from h2)]
    rfl
  · have h2 : T * u + e.2.2 T < X (ptZero hS0 hTS) := by
      nlinarith [mul_lt_mul_of_pos_left h hT]
    refine le_trans (le_of_eq ?_) le_add_self
    rw [indicator_of_mem (show (e, X) ∈ {q : (ℝ × ℝ × C(ℝ, ℝ)) × C(Icc (-S) S, ℝ) |
      T * u + q.1.2.2 T < q.2 (ptZero hS0 hTS)} from h2)]
    rfl

/-- **MIX-M.** The mixing measure has an exponential tail. -/
theorem mixMeasure_tail (hP : IsParabolicAiryLineEnsembleLaw P) (hS : -S < S) (hS0 : -S ≤ 0)
    (hT : (0 : ℝ) < T) (hTS : (T : ℝ) ≤ S)
    (hX : ∫⁻ L, avoidRatio hS T L ^ 4 ∂(P : Measure LineEnsemble) < ∞) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ u : ℝ, 0 ≤ u →
      mixMeasure P hS hS0 hTS {σ | u < |σ|} ≤ ENNReal.ofReal (C * Real.exp (-(c * u))) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h₁⟩ := ale_difference_tail hP 0 1 T 0
  obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := ale_difference_tail hP 0 1 0 T
  obtain ⟨-, -, -, hstrict, -⟩ := ale_package_hyps hP
  set M := ∫⁻ L, avoidRatio hS T L ^ 4 ∂(P : Measure LineEnsemble)
  set k := min c₁ c₂ * T
  have hk : 0 < k := mul_pos (lt_min hc₁ hc₂) hT
  refine ⟨1 + M.toReal + 2 * (C₁ + C₂), k / 2, by positivity, by positivity, fun u hu => ?_⟩
  have hTu : 0 ≤ (T : ℝ) * u := by positivity
  have hset : MeasurableSet {σ : ℝ | u < |σ|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  let Ψ := slopeTest hS0 hTS (T * u)
  have hΨ : Measurable Ψ := measurable_slopeTest hS0 hTS _
  let r : LineEnsemble → ℝ≥0∞ := fun L => (topBridge hS L (topAvoid (-S) S L))⁻¹ *
    ∫⁻ X in topAvoid (-S) S L, Ψ ((L 0 (-S), L 0 S, L 1), X) ∂topBridge hS L
  obtain ⟨hZ, hgibbs⟩ := top_gibbs_lintegral hP hS Ψ hΨ
  have hr2 : ∀ L, r L ≤ 2 := fun L => by
    calc r L ≤ (topBridge hS L (topAvoid (-S) S L))⁻¹ *
          ∫⁻ _ in topAvoid (-S) S L, 2 ∂topBridge hS L :=
          mul_le_mul_right (lintegral_mono fun X => slopeTest_le_two hS0 hTS _ _) _
      _ = (topBridge hS L (topAvoid (-S) S L))⁻¹ * topBridge hS L (topAvoid (-S) S L) * 2 := by
          rw [setLIntegral_const]; ring
      _ ≤ 1 * 2 := mul_le_mul_left (ENNReal.inv_mul_le_one _) _
      _ = 2 := one_mul _
  -- The mean of `r` is a one-point probability of the ensemble.
  have hrint : ∫⁻ L, r L ∂(P : Measure LineEnsemble) ≤
      ENNReal.ofReal ((C₁ + C₂) * Real.exp (-(k * u))) := by
    have hline (i : ℕ) (t : ℝ) : Measurable fun L : LineEnsemble => L i t :=
      (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
    have hm (s t : ℝ) : MeasurableSet {L : LineEnsemble | T * u + L 1 t < L 0 s} :=
      measurableSet_lt ((hline 1 t).const_add _) (hline 0 s)
    have heq : ∫⁻ L, r L ∂(P : Measure LineEnsemble) =
        (P : Measure LineEnsemble) {L | T * u + L 1 0 < L 0 T} +
          (P : Measure LineEnsemble) {L | T * u + L 1 T < L 0 0} := by
      rw [← lintegral_indicator_one (hm T 0), ← lintegral_indicator_one (hm 0 T),
        ← lintegral_add_left (measurable_one.indicator (hm T 0))]
      exact hgibbs.symm
    rw [heq, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ((h₁ _ hTu).trans ?_) ((h₂ _ hTu).trans ?_) <;>
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ?_)
    · simp only [k]; nlinarith [mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hTu]
    · exact hC₁.le
    · simp only [k]; nlinarith [mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hTu]
    · exact hC₂.le
  set l := ENNReal.ofReal (Real.exp (-(k / 2 * u)))
  have hl0 : l ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hlt : l ≠ ∞ := ENNReal.ofReal_ne_top
  -- Pointwise domination by `X r`.
  have hpt : mixMeasure P hS hS0 hTS {σ | u < |σ|} ≤
      ∫⁻ L, (l * (1 + avoidRatio hS T L ^ 4) + l⁻¹ * 2 * r L) ∂(P : Measure LineEnsemble) := by
    rw [← lintegral_indicator_one hset,
      lintegral_mixMeasure P hS hS0 hTS (measurable_one.indicator hset)]
    apply lintegral_mono_ae
    filter_upwards [hZ, hstrict] with L hL hLs
    have hB0 : topBridge hS L (jAvoid S T (L 1)) ≠ 0 :=
      (hL.trans_le (measure_mono (topAvoid_subset_jAvoid L))).ne'
    have hmono := jAvoid_lintegral_le_wallAvoid (T := T) hS (L 0 (-S)) (L 0 S) (L 1)
      (hLs (-S) zero_lt_one) (hLs S zero_lt_one)
      (φ := fun X => Ψ ((L 0 (-S), L 0 S, L 1), X))
      (hΨ.comp measurable_prodMk_left) (fun X X' h => slopeTest_mono hS0 hTS _ _ h)
    calc (topBridge hS L (topAvoid (-S) S L))⁻¹ *
          ∫⁻ X in jAvoid S T (L 1), {σ : ℝ | u < |σ|}.indicator 1 (midDrift hS0 hTS X)
            ∂topBridge hS L
        ≤ (topBridge hS L (topAvoid (-S) S L))⁻¹ *
          ∫⁻ X in jAvoid S T (L 1), Ψ ((L 0 (-S), L 0 S, L 1), X) ∂topBridge hS L :=
          mul_le_mul_right (setLIntegral_mono' (measurableSet_jAvoid (L 1))
            fun X hX => slope_le_slopeTest hS0 hT hTS u (L 0 (-S), L 0 S, L 1) hX) _
      _ = avoidRatio hS T L * ((topBridge hS L (jAvoid S T (L 1)))⁻¹ *
          ∫⁻ X in jAvoid S T (L 1), Ψ ((L 0 (-S), L 0 S, L 1), X) ∂topBridge hS L) := by
          rw [avoidRatio, mul_assoc, ← mul_assoc (topBridge hS L (jAvoid S T (L 1))),
            ENNReal.mul_inv_cancel hB0 (measure_ne_top _ _), one_mul]
      _ ≤ avoidRatio hS T L * r L := mul_le_mul_right hmono _
      _ ≤ l * avoidRatio hS T L ^ 2 + l⁻¹ * r L ^ 2 := mul_le_weighted_sq hl0 hlt _ _
      _ ≤ l * (1 + avoidRatio hS T L ^ 4) + l⁻¹ * 2 * r L := by
          refine add_le_add (mul_le_mul_right (sq_le_one_add_pow_four _) _) ?_
          rw [mul_assoc, pow_two]
          exact mul_le_mul_right (mul_le_mul_left (hr2 L) _) _
  have hXm : Measurable fun L => avoidRatio hS T L :=
    (measurable_topAvoid_prob hS).inv.mul (measurable_jAvoid_prob hS)
  have hlinv : l⁻¹ = ENNReal.ofReal (Real.exp (k / 2 * u)) := by
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg]
  have hX4 : Measurable fun L => l * (1 + avoidRatio hS T L ^ 4) :=
    ((hXm.pow_const 4).const_add 1).const_mul l
  have hsplit : ∫⁻ L, (l * (1 + avoidRatio hS T L ^ 4) + l⁻¹ * 2 * r L)
      ∂(P : Measure LineEnsemble) =
      l * (1 + M) + l⁻¹ * 2 * ∫⁻ L, r L ∂(P : Measure LineEnsemble) := by
    rw [lintegral_add_left hX4, lintegral_const_mul' _ _ hlt, lintegral_add_left measurable_const,
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hl0) (by norm_num)),
      lintegral_const, measure_univ, mul_one]
  rw [hsplit] at hpt
  refine hpt.trans ?_
  have hM : (1 : ℝ≥0∞) + M = ENNReal.ofReal (1 + M.toReal) := by
    rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hX.ne]
  calc l * (1 + M) + l⁻¹ * 2 * ∫⁻ L, r L ∂(P : Measure LineEnsemble)
      ≤ l * (1 + M) + l⁻¹ * 2 * ENNReal.ofReal ((C₁ + C₂) * Real.exp (-(k * u))) :=
        add_le_add_right (mul_le_mul_right hrint _) _
    _ = ENNReal.ofReal (Real.exp (-(k / 2 * u)) * (1 + M.toReal) +
          Real.exp (k / 2 * u) * 2 * ((C₁ + C₂) * Real.exp (-(k * u)))) := by
        rw [hM, hlinv]
        exact ofReal_combine (by positivity) (by positivity) (by positivity) (by positivity)
    _ = _ := by
        have he : Real.exp (k / 2 * u) * Real.exp (-(k * u)) = Real.exp (-(k / 2 * u)) := by
          rw [← Real.exp_add]; congr 1; ring
        congr 1
        calc _ = Real.exp (-(k / 2 * u)) * (1 + M.toReal) +
              2 * (C₁ + C₂) * (Real.exp (k / 2 * u) * Real.exp (-(k * u))) := by ring
          _ = _ := by rw [he]; ring

end KPZIdentification.Dau24.Mixture

end
