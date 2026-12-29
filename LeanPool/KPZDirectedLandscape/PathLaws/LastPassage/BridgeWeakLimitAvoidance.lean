/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAvoidingBridgeNormalizedLaw
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Perturbations of lower barriers for bridge avoidance -/

@[expose] public section

namespace PathLaws.DL

/-- A uniform pointwise bound controls the difference of the infima of two
bounded-below families, by `le_csInf` and `csInf_le`. This is an auxiliary
bound for the conditioning transfer in the proof of Corwin–Hammond
Lemmas 2.6–2.7, Section 6. -/
theorem abs_sInf_range_sub_le_of_forall_abs_sub_le
    {X : Type*} [Nonempty X] {f g : X → ℝ} {D : ℝ}
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g))
    (h : ∀ x, |f x - g x| ≤ D) :
    |sInf (Set.range f) - sInf (Set.range g)| ≤ D := by
  -- Bound the first infimum by every value of the second family plus D.
  have hA_le_g : sInf (Set.range f) - D ≤ sInf (Set.range g) := by
    apply le_csInf (Set.range_nonempty g)
    intro y hy
    rcases hy with ⟨x, rfl⟩
    have hA_le_fx : sInf (Set.range f) ≤ f x := csInf_le hf ⟨x, rfl⟩
    have hfx_le_gx_add : f x ≤ g x + D := by
      linarith [(abs_le.mp (h x)).2]
    linarith
  -- Exchange the two families to obtain the reverse bound.
  have hB_le_f : sInf (Set.range g) - D ≤ sInf (Set.range f) := by
    apply le_csInf (Set.range_nonempty f)
    intro y hy
    rcases hy with ⟨x, rfl⟩
    have hB_le_gx : sInf (Set.range g) ≤ g x := csInf_le hg ⟨x, rfl⟩
    have hgx_le_fx_add : g x ≤ f x + D := by
      have := (abs_le.mp (h x)).1
      linarith
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Changing the lower wall changes every pointwise gap by at most the uniform
wall distance, by `ContinuousMap.dist_apply_le_dist` (Corwin–Hammond §6,
Lemmas 2.6–2.7). -/
theorem bridge_barrier_gap_dist_le
    (b b' : C(Set.Icc (0 : ℝ) 1, ℝ))
    (p : C(Set.Icc (0 : ℝ) 1, ℝ)) (u : Set.Icc (0 : ℝ) 1) :
    |(p u - b u) - (p u - b' u)| ≤ dist b b' := by
  -- Evaluation is bounded by the uniform distance between the two walls.
  have h := ContinuousMap.dist_apply_le_dist (f := b) (g := b') u
  rw [Real.dist_eq] at h
  have he : (p u - b u) - (p u - b' u) = -(b u - b' u) := by ring
  rw [he, abs_neg]
  exact h

/-- A barrier gap changes by at most the sum of the uniform path and wall
distances, by `ContinuousMap.dist_apply_le_dist` (Corwin–Hammond §6,
Lemmas 2.6–2.7). -/
theorem bridge_gap_dist_le
    (b b' p p' : C(Set.Icc (0 : ℝ) 1, ℝ)) (u : Set.Icc (0 : ℝ) 1) :
    |(p u - b u) - (p' u - b' u)| ≤ dist p p' + dist b b' := by
  -- Bound the path and wall changes separately in the uniform metric.
  have hp := ContinuousMap.dist_apply_le_dist (f := p) (g := p') u
  have hb := ContinuousMap.dist_apply_le_dist (f := b) (g := b') u
  rw [Real.dist_eq] at hp hb
  have he : (p u - b u) - (p' u - b' u) = (p u - p' u) - (b u - b' u) := by
    ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add hp hb)

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BoundedContinuousFunction NNReal

private abbrev Window := Icc (0 : ℝ) 1
private abbrev Curve := C(Window, ℝ)
private abbrev Rows (n : ℕ) := Fin n → Curve
private abbrev GapIndex (n : ℕ) := Option (Fin n ⊕ {ij : Fin n × Fin n // ij.1 < ij.2})

private def gapCurve {n : ℕ} (b : Curve) (p : Rows n) : GapIndex n → Curve
  | none => ContinuousMap.const _ 1
  | some (.inl i) => p i - b
  | some (.inr ij) => p ij.val.2 - p ij.val.1

private def gapValue {n : ℕ} (b : Curve) (p : Rows n) (z : GapIndex n × Window) : ℝ :=
  gapCurve b p z.1 z.2

private theorem compact_gap_range {n : ℕ} (b : Curve) (p : Rows n) :
    IsCompact (range (gapValue b p)) := by
  -- The range is a finite union of compact curve images.
  have he : range (gapValue b p) = ⋃ i, range (gapCurve b p i) := by
    ext r
    constructor
    · rintro ⟨⟨i, u⟩, rfl⟩
      exact mem_iUnion.mpr ⟨i, u, rfl⟩
    · intro hr
      obtain ⟨i, u, rfl⟩ := mem_iUnion.mp hr
      exact ⟨(i, u), rfl⟩
  rw [he]
  exact isCompact_iUnion fun i => isCompact_range (gapCurve b p i).continuous

private noncomputable def minGap {n : ℕ} (b : Curve) (p : Rows n) : ℝ :=
  sInf (range (gapValue b p))

private theorem minGap_le {n : ℕ} (b : Curve) (p : Rows n) (z : GapIndex n × Window) :
    minGap b p ≤ gapValue b p z :=
  csInf_le (compact_gap_range b p).bddBelow ⟨z, rfl⟩

private theorem minGap_pos {n : ℕ} (b : Curve) (p : Rows n) :
    0 < minGap b p ↔ (∀ i u, b u < p i u) ∧ ∀ u, StrictMono (fun i => p i u) := by
  -- A positive minimum bounds each constraint from below.
  constructor
  · intro h
    exact ⟨fun i u => sub_pos.mp (h.trans_le (minGap_le b p (some (.inl i), u))),
      fun u i j hij => sub_pos.mp (h.trans_le (minGap_le b p (some (.inr ⟨(i,j), hij⟩), u)))⟩
  · intro h
    -- The compact range attains its minimum, including for the empty row family.
    have hm := (compact_gap_range b p).sInf_mem (range_nonempty (gapValue b p))
    obtain ⟨⟨i,u⟩, hi⟩ := hm
    change gapValue b p (i,u) = minGap b p at hi
    rw [← hi]
    rcases i with _ | (i | ij)
    · exact zero_lt_one
    · exact sub_pos.mpr (h.1 i u)
    · exact sub_pos.mpr (h.2 u ij.property)

private theorem minGap_dist {n : ℕ} (b b' : Curve) (p p' : Rows n) :
    dist (minGap b p) (minGap b' p') ≤ 2 * dist p p' + dist b b' := by
  -- Apply the checked infimum estimate to the compact ranges.
  rw [Real.dist_eq]
  apply abs_sInf_range_sub_le_of_forall_abs_sub_le
    (compact_gap_range b p).bddBelow (compact_gap_range b' p').bddBelow
  rintro ⟨_ | (i | ij), u⟩
  · change |(1 : ℝ) - 1| ≤ _
    rw [sub_self, abs_zero]
    positivity
  · exact (bridge_gap_dist_le b b' (p i) (p' i) u).trans
      (by linarith [dist_le_pi_dist p p' i, dist_nonneg (x := p) (y := p')])
  · exact (bridge_gap_dist_le (p ij.val.1) (p' ij.val.1) (p ij.val.2) (p' ij.val.2) u).trans
      (by linarith [dist_le_pi_dist p p' ij.val.1, dist_le_pi_dist p p' ij.val.2,
        dist_nonneg (x := b) (y := b')])

private theorem continuous_minGap {n : ℕ} (b : Curve) : Continuous (minGap b : Rows n → ℝ) := by
  -- With the wall fixed, the minimum is Lipschitz in the product uniform metric.
  apply (show LipschitzWith 2 (minGap b : Rows n → ℝ) from ?_).continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro p p'
  simpa using minGap_dist b b p p'


private noncomputable def ramp (δ r : ℝ) : ℝ := max 0 (min 1 (r / δ))

private theorem ramp_bounds (δ r : ℝ) : 0 ≤ ramp δ r ∧ ramp δ r ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Bounded tests converge on positive-gap restrictions when the gaps converge
uniformly on measurable sets of arbitrarily high mass; this is the cutoff
argument in Lean’s derivation of the omitted §6 invariance-principle step for
Corwin–Hammond Lemma 2.7. -/
theorem tendsto_positive_gap_integral {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (Q : ℕ → ProbabilityMeasure E)
    (P : ProbabilityMeasure E) (hQ : Tendsto Q atTop (𝓝 P))
    (g : E → ℝ) (gs : ℕ → E → ℝ) (hg : Continuous g) (hgs : ∀ k, Continuous (gs k))
    (hclose : ∀ δ > 0, ∀ η > 0, ∃ C : Set E, MeasurableSet C ∧
      (∀ᶠ k in atTop, (Q k : Measure E) Cᶜ < ENNReal.ofReal η ∧
        ∀ p ∈ C, |gs k p - g p| < δ))
    (hzero : (P : Measure E) {p | g p = 0} = 0) (f : E →ᵇ ℝ) :
    (∀ k, Integrable f ((Q k : Measure E).restrict {p | 0 < gs k p})) ∧
    Integrable f ((P : Measure E).restrict {p | 0 < g p}) ∧
    Tendsto (fun k => ∫ p in {p | 0 < gs k p}, f p ∂(Q k : Measure E)) atTop
      (𝓝 (∫ p in {p | 0 < g p}, f p ∂(P : Measure E))) := by
  -- Bounded tests remain integrable under the restricted probability measures.
  refine ⟨fun k => (f.integrable (μ := (Q k : Measure E))).integrableOn,
    (f.integrable (μ := (P : Measure E))).integrableOn, ?_⟩
  let M := ‖f‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hf : ∀ p, ‖f p‖ ≤ M := fun p => (f.norm_coe_le_norm p).trans (by dsimp [M]; linarith)
  let S (δ : ℝ) := {p | |g p| ≤ δ}
  have hS (δ : ℝ) : IsClosed (S δ) := isClosed_le hg.abs continuous_const
  -- Closed bands of radius tending to zero have mass tending to zero.
  let d (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hd (k : ℕ) : 0 < d k := by dsimp [d]; positivity
  have hdt : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hanti : Antitone (fun k => S (d k)) := by
    intro i j hij p hp
    change |g p| ≤ d i
    change |g p| ≤ d j at hp
    exact hp.trans (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (show (i : ℝ) ≤ (j : ℝ) by exact_mod_cast hij) 1))
  have hinter : (⋂ k, S (d k)) = {p | g p = 0} := by
    ext p
    simp only [mem_iInter, mem_ofPred_eq, S]
    constructor
    · intro hp
      exact abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hdt hp)
        (abs_nonneg _))
    · intro hp k
      simpa [hp] using (hd k).le
  have hmass : Tendsto (fun k => (P : Measure E) (S (d k))) atTop (𝓝 0) := by
    rw [← hzero, ← hinter]
    exact tendsto_measure_iInter_atTop (fun k => (hS _).measurableSet.nullMeasurableSet)
      hanti ⟨0, measure_ne_top _ _⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / (6 * M)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨j, hj⟩ := (hmass.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr hη))).exists
  let δ := d j
  have hδ : 0 < δ := hd j
  -- Portmanteau controls the same fixed closed band under the approximants.
  have hband := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hQ (hS δ)
  have hsmall : ∀ᶠ k in atTop, (Q k : Measure E) (S δ) < ENNReal.ofReal η :=
    eventually_lt_of_limsup_lt (hband.trans_lt hj)
  obtain ⟨C, hC, hcloseC⟩ := hclose δ hδ η hη
  -- At this fixed radius the ramp times the test is bounded and continuous.
  have hramp : LipschitzWith ‖δ⁻¹‖₊ (ramp δ) := by
    have hs : LipschitzWith ‖δ⁻¹‖₊ (fun r : ℝ => r / δ) := by
      simpa only [div_eq_mul_inv, smul_eq_mul, mul_comm] using
        (lipschitzWith_smul (δ⁻¹) : LipschitzWith ‖δ⁻¹‖₊ ((δ⁻¹) • · : ℝ → ℝ))
    exact (hs.const_min 1).const_max 0
  let F : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => ramp δ (g p) * f p) ((hramp.continuous.comp hg).mul f.continuous)
    M (fun p => by
      rw [norm_mul, Real.norm_of_nonneg (ramp_bounds δ (g p)).1]
      exact (mul_le_mul_of_nonneg_right (ramp_bounds δ (g p)).2 (norm_nonneg _)).trans
        (by simpa using hf p))
  have hF : ∀ᶠ k in atTop,
      dist (∫ p, F p ∂(Q k : Measure E)) (∫ p, F p ∂(P : Measure E)) < ε / 3 :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ F).eventually
      (Metric.ball_mem_nhds _ (by positivity))
  -- The error is at most M on the band or outside C, and vanishes elsewhere.
  have herr (μ : ProbabilityMeasure E) (q : E → ℝ) (hq : Continuous q)
      (C : Set E) (hC : MeasurableSet C)
      (hc : ∀ p ∈ C, |q p - g p| < δ) :
      IntegrableOn f {p | 0 < q p} (μ : Measure E) ∧
      Integrable F (μ : Measure E) ∧
      dist (∫ p in {p | 0 < q p}, f p ∂(μ : Measure E))
        (∫ p, F p ∂(μ : Measure E)) ≤ M * (μ : Measure E).real (S δ ∪ Cᶜ) := by
    let A := {p | 0 < q p}
    have hA : MeasurableSet A := (isOpen_lt continuous_const hq).measurableSet
    have hfi : IntegrableOn f A (μ : Measure E) :=
      (f.integrable (μ := (μ : Measure E))).integrableOn
    have hFi : Integrable F (μ : Measure E) := F.integrable (μ := (μ : Measure E))
    have hi : Integrable (A.indicator f) (μ : Measure E) := (f.integrable (μ := (μ : Measure
      E))).indicator hA
    have hconst : Integrable ((S δ ∪ Cᶜ).indicator (fun _ => M)) (μ : Measure E) :=
      (integrable_const _).indicator ((hS δ).measurableSet.union hC.compl)
    refine ⟨hfi, hFi, ?_⟩
    change dist (∫ p in A, f p ∂(μ : Measure E)) _ ≤ _
    rw [← integral_indicator hA, Real.dist_eq, ← integral_sub hi hFi,
      ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [mul_comm M, ← smul_eq_mul, ← setIntegral_const, ← integral_indicator ((hS
      δ).measurableSet.union hC.compl)]
    apply integral_mono (hi.sub hFi).norm hconst
    intro p
    have hR := ramp_bounds δ (g p)
    change ‖A.indicator f p - ramp δ (g p) * f p‖ ≤ _
    by_cases hp : p ∈ S δ ∪ Cᶜ
    · rw [indicator_of_mem hp]
      by_cases ha : p ∈ A
      · rw [indicator_of_mem ha, ← one_sub_mul, norm_mul,
          Real.norm_of_nonneg (sub_nonneg.mpr hR.2)]
        exact (mul_le_mul_of_nonneg_right (show 1 - ramp δ (g p) ≤ 1 from sub_le_self _ hR.1)
          (norm_nonneg _)).trans
          (by simpa using hf p)
      · rw [indicator_of_notMem ha, zero_sub, norm_neg, norm_mul, Real.norm_of_nonneg hR.1]
        exact (mul_le_mul_of_nonneg_right hR.2 (norm_nonneg _)).trans (by simpa using hf p)
    · rw [indicator_of_notMem hp]
      have hn : δ < |g p| := lt_of_not_ge (fun h => hp (Or.inl h))
      have hpc : p ∈ C := by
        by_contra h; exact hp (Or.inr h)
      have hcp := abs_lt.mp (hc p hpc)
      rcases lt_or_ge (g p) 0 with hneg | hnonneg
      · rw [abs_of_neg hneg] at hn
        have hna : p ∉ A := by change ¬ 0 < q p; linarith
        have hr : ramp δ (g p) = 0 := max_eq_left
          ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg hneg.le hδ.le))
        rw [indicator_of_notMem hna, hr, zero_mul, sub_self, norm_zero]
      · rw [abs_of_nonneg hnonneg] at hn
        have ha : p ∈ A := by change 0 < q p; linarith
        have hr : ramp δ (g p) = 1 := by
          unfold ramp
          rw [min_eq_left ((le_div_iff₀ hδ).mpr (by simpa using hn.le)), max_eq_right zero_le_one]
        rw [indicator_of_mem ha, hr, one_mul, sub_self, norm_zero]
  -- Split the error budget between the band and the complement of the high-mass set.
  have hbudget (μ : ProbabilityMeasure E) (D : Set E)
      (hm : (μ : Measure E) (S δ) < ENNReal.ofReal η)
      (hd : (μ : Measure E) Dᶜ < ENNReal.ofReal η) :
      M * (μ : Measure E).real (S δ ∪ Dᶜ) < ε / 3 := by
    have hm' := ENNReal.toReal_lt_of_lt_ofReal hm
    have hd' := ENNReal.toReal_lt_of_lt_ofReal hd
    have hu := measureReal_union_le (μ := (μ : Measure E)) (S δ) Dᶜ
    have heq : M * (η + η) = ε / 3 := by dsimp [η]; field_simp; ring
    calc
      M * (μ : Measure E).real (S δ ∪ Dᶜ) ≤
          M * ((μ : Measure E).real (S δ) + (μ : Measure E).real Dᶜ) :=
        mul_le_mul_of_nonneg_left hu hM.le
      _ < M * (η + η) := mul_lt_mul_of_pos_left (add_lt_add hm' hd') hM
      _ = ε / 3 := heq
  filter_upwards [hcloseC, hsmall, hF] with k hk hs ht
  have h₁ := (herr (Q k) (gs k) (hgs k) C hC hk.2).2.2.trans_lt
    (hbudget (Q k) C hs hk.1)
  have huniv : (P : Measure E) (Set.univ : Set E)ᶜ < ENNReal.ofReal η := by
    simp [ENNReal.ofReal_pos.mpr hη]
  have h₂ := (herr P g hg Set.univ MeasurableSet.univ (fun p _ => by simpa using hδ)).2.2.trans_lt
    (hbudget P Set.univ hj huniv)
  -- Combine the two approximation errors with convergence of the ramp test.
  refine (dist_triangle _ (∫ p, F p ∂(Q k : Measure E)) _).trans_lt ?_
  have h₃ := dist_triangle (∫ p, F p ∂(Q k : Measure E))
    (∫ p, F p ∂(P : Measure E)) (∫ p in {p | 0 < g p}, f p ∂(P : Measure E))
  rw [dist_comm (∫ p, F p ∂(P : Measure E))] at h₃
  linarith

private theorem coupled_minGap_ne_zero {n : ℕ} (x y : Fin n → ℝ) (b : Curve)
    (c : ℝ) (hc : 0 < c) (hx : StrictMono x) (hy : StrictMono y)
    (hxb : ∀ i, b ⟨0, by norm_num⟩ < x i) (hyb : ∀ i, b ⟨1, by norm_num⟩ < y i) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin n => (standardWienerPathLaw : Measure NonnegativePath)),
      minGap b (fun i => normalizedBridgePath (x i) (y i) c (w i)) ≠ 0 := by
  -- Any negative witness forces a negative minimum. Otherwise all gaps are positive.
  filter_upwards [ae_normalizedBridge_gaps_dichotomy x y b c hc hx hy hxb hyb] with w hw
  let p : Rows n := fun i => normalizedBridgePath (x i) (y i) c (w i)
  change minGap b p ≠ 0
  intro hz
  have ha : ∀ i u, b u < p i u := by
    intro i
    rcases hw.1 i with h | ⟨u, hu⟩
    · exact h
    · have hm : minGap b p ≤ p i u - b u := minGap_le b p (some (.inl i), u)
      linarith
  have ho : ∀ u, StrictMono (fun i => p i u) := by
    intro u i j hij
    rcases hw.2 i j hij with h | ⟨v, hv⟩
    · exact h u
    · have hm : minGap b p ≤ p j v - p i v := minGap_le b p (some (.inr ⟨(i,j), hij⟩), v)
      linarith
  exact (ne_of_gt ((minGap_pos b p).mpr ⟨ha, ho⟩)) hz

/-- Under free weak convergence and uniform wall convergence, bounded tests
integrated over strictly ordered paths above the wall converge to the
corresponding restricted Brownian bridge integrals. If the Brownian acceptance
mass is positive, the approximants eventually have positive acceptance mass
and their normalized restrictions converge against the same tests.
This uses `ae_normalizedBridge_gaps_dichotomy`, the auxiliary
`bridge_gap_dist_le` perturbation bound, and
`map_physicalBridge_product_eq_normalized`. The normalized restriction is
Corwin–Hammond Definition 2.3. The walk-to-bridge conditioning transfer is
used in the proof of Lemmas 2.6–2.7, Section 6. -/
theorem tendsto_bridge_avoiding_restriction {n : ℕ} (L : ℝ≥0) (hL : 0 < L)
    (a : ℝ) (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (b : C(Set.Icc (0 : ℝ) 1, ℝ)) (bs : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ))
    (hb : Tendsto bs atTop (𝓝 b))
    (hxb : ∀ i, b ⟨0, by norm_num⟩ < x i) (hyb : ∀ i, b ⟨1, by norm_num⟩ < y i)
    (Q : ℕ → ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)))
    (P : ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)))
    (hQ : Tendsto Q atTop (𝓝 P))
    (hP :
      let H : a + (L : ℝ) * 0 < a + (L : ℝ) * 1 := by
        have hp : (0 : ℝ) < L := by exact_mod_cast hL
        simp only [mul_zero, add_zero, mul_one]
        exact lt_add_of_pos_right a hp
      (P : Measure _) =
        (Measure.pi (fun i => (brownianBridgeLaw H (x i) (y i) standardWienerPathLaw :
          Measure C(Set.Icc (a + (L : ℝ) * 0) (a + (L : ℝ) * 1), ℝ)))).map
          (fun p i => (p i).comp (BrownianBridgeGibbs.affineIntervalTime L a)))
    (f : (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) →ᵇ ℝ) :
    let A := fun wall : C(Set.Icc (0 : ℝ) 1, ℝ) =>
      {p : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) |
        (∀ i u, wall u < p i u) ∧ ∀ u, StrictMono (fun i => p i u)}
    let R := fun (μ : Measure (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ))) wall =>
      (μ (A wall))⁻¹ • μ.restrict (A wall)
    (∀ k, Integrable f ((Q k : Measure _).restrict (A (bs k)))) ∧
    Integrable f ((P : Measure _).restrict (A b)) ∧
    Tendsto (fun k => ∫ p in A (bs k), f p ∂(Q k : Measure _)) atTop
      (𝓝 (∫ p in A b, f p ∂(P : Measure _))) ∧
    (0 < (P : Measure _) (A b) →
      IsProbabilityMeasure (R (P : Measure _) b) ∧
      Integrable f (R (P : Measure _) b) ∧
      (∀ᶠ k in atTop, 0 < (Q k : Measure _) (A (bs k)) ∧
        IsProbabilityMeasure (R (Q k : Measure _) (bs k)) ∧ Integrable f (R (Q k : Measure _) (bs
          k))) ∧
      Tendsto (fun k => ∫ p, f p ∂(R (Q k : Measure _) (bs k))) atTop
        (𝓝 (∫ p, f p ∂(R (P : Measure _) b))) ∧
      ∃ N : ℕ, ∃ (K : ℕ → ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)))
        (Klim : ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ))),
        (∀ k, (K k : Measure _) = R (Q (k + N) : Measure _) (bs (k + N))) ∧
        (Klim : Measure _) = R (P : Measure _) b ∧ Tendsto K atTop (𝓝 Klim)) := by
  intro A R
  -- Transport the Brownian product to the coupled representation for the nullity argument.
  let W : Measure (Fin n → NonnegativePath) :=
    Measure.pi fun _ => (standardWienerPathLaw : Measure NonnegativePath)
  let c := Real.sqrt (L : ℝ)
  let T : (Fin n → NonnegativePath) → Rows n :=
    fun w i => normalizedBridgePath (x i) (y i) c (w i)
  have hmap : (P : Measure (Rows n)) = W.map T := hP.trans (map_physicalBridge_product_eq_normalized
    L hL a x y)
  have hT : Measurable T := by
    apply Measurable.of_eval
    intro i
    exact (measurable_normalizedBridgePath (x i) (y i) c).comp (measurable_pi_apply i)
  have hz : (P : Measure (Rows n)) {p | minGap b p = 0} = 0 := by
    rw [hmap, Measure.map_apply hT (isClosed_eq (continuous_minGap b)
      continuous_const).measurableSet]
    have h := ae_iff.mp (coupled_minGap_ne_zero x y b c
      (Real.sqrt_pos.2 (by exact_mod_cast hL)) hx hy hxb hyb)
    simpa only [W, T, preimage_ofPred_eq, not_ne_iff] using h
  -- Change the strict event into the positive-minimum event for the cutoff argument.
  have he (wall : Curve) : A wall = {p | 0 < minGap wall p} := by
    ext p
    exact (minGap_pos wall p).symm
  have htest (F : Rows n →ᵇ ℝ) :
      (∀ k, Integrable F ((Q k : Measure (Rows n)).restrict (A (bs k)))) ∧
      Integrable F ((P : Measure (Rows n)).restrict (A b)) ∧
      Tendsto (fun k => ∫ p in A (bs k), F p ∂(Q k : Measure (Rows n))) atTop
        (𝓝 (∫ p in A b, F p ∂(P : Measure (Rows n)))) := by
    -- Carry both bounded-test integrability facts through the event rewrite.
    simp only [he]
    refine tendsto_positive_gap_integral Q P hQ _ _ (continuous_minGap b)
      (fun k => continuous_minGap (bs k)) ?_ hz F
    intro δ hδ η hη
    refine ⟨Set.univ, MeasurableSet.univ, ?_⟩
    filter_upwards [hb.eventually (Metric.ball_mem_nhds b hδ)] with k hk
    refine ⟨by simpa using (ENNReal.ofReal_pos.mpr hη), ?_⟩
    intro p _
    have hm := minGap_dist (bs k) b p p
    rw [dist_self, mul_zero, zero_add, Real.dist_eq] at hm
    exact hm.trans_lt hk
  refine ⟨(htest f).1, (htest f).2.1, (htest f).2.2, fun hp => ?_⟩
  -- Test with one to obtain the acceptance masses and eventual positivity.
  have hm (μ : Measure (Rows n)) (wall : Curve) :
      (∫ _ in A wall, (1 : ℝ) ∂μ) = (μ (A wall)).toReal := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hden := (htest (1 : Rows n →ᵇ ℝ)).2.2
  have hdp : 0 < ∫ _ in A b, (1 : ℝ) ∂(P : Measure (Rows n)) := by
    rw [hm]
    exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  have hpos : ∀ᶠ k in atTop, 0 < (Q k : Measure (Rows n)) (A (bs k)) := by
    filter_upwards [hden.eventually (eventually_gt_nhds hdp)] with k hk
    have hreal : 0 < ((Q k : Measure (Rows n)) (A (bs k))).toReal := by
      rw [← hm (Q k) (bs k)]
      exact hk
    apply pos_iff_ne_zero.mpr
    intro hz
    simp [hz] at hreal
  -- Identify the normalized laws and their tested integrals using the accepted quotient formula.
  have hnorm (F : Rows n →ᵇ ℝ) (μ : ProbabilityMeasure (Rows n)) (wall : Curve)
      (hpos' : 0 < (μ : Measure (Rows n)) (A wall)) :
      IsProbabilityMeasure (R (μ : Measure (Rows n)) wall) ∧ Integrable F (R (μ : Measure (Rows n))
        wall) ∧
      (∫ p, F p ∂(R (μ : Measure (Rows n)) wall)) =
        (∫ p in A wall, F p ∂(μ : Measure (Rows n))) / (∫ _ in A wall, (1 : ℝ) ∂(μ : Measure (Rows
          n))) := by
    refine ⟨?_, integral_normalized_avoiding_restriction (μ : Measure (Rows n)) wall F hpos'
      (F.integrable (μ := (μ : Measure (Rows n)))).integrableOn (integrable_const 1)⟩
    simpa [R, ProbabilityTheory.cond] using
      (cond_isProbabilityMeasure (μ := (μ : Measure (Rows n)))
        (s := A wall) hpos'.ne')
  have hnormalized (F : Rows n →ᵇ ℝ) :
      Tendsto (fun k => ∫ p, F p ∂(R (Q k : Measure (Rows n)) (bs k))) atTop
        (𝓝 (∫ p, F p ∂(R (P : Measure (Rows n)) b))) := by
    rw [(hnorm F P b hp).2.2]
    refine (((htest F).2.2).div hden hdp.ne').congr' ?_
    filter_upwards [hpos] with k hk
    exact (hnorm F (Q k) (bs k) hk).2.2.symm
  refine ⟨(hnorm f P b hp).1, (hnorm f P b hp).2.1, ?_, hnormalized f, ?_⟩
  · filter_upwards [hpos] with k hk
    exact ⟨hk, (hnorm f (Q k) (bs k) hk).1, (hnorm f (Q k) (bs k) hk).2.1⟩
  · -- Package the positive tail as probability measures and apply the weak topology criterion.
    obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
    let K (k : ℕ) : ProbabilityMeasure (Rows n) :=
      ⟨R (Q (k + N) : Measure (Rows n)) (bs (k + N)),
        (hnorm f (Q (k + N)) (bs (k + N)) (hN _ (Nat.le_add_left _ _))).1⟩
    let Klim : ProbabilityMeasure (Rows n) := ⟨R (P : Measure (Rows n)) b, (hnorm f P b hp).1⟩
    refine ⟨N, K, Klim, fun _ => rfl, rfl, ?_⟩
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      (fun F => (hnormalized F).comp (tendsto_add_atTop_nat N))

end PathLaws.DL
