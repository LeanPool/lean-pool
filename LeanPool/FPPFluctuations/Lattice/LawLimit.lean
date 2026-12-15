/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Limit laws and rigidity for the aperture argument

Coordinate tightness gives subsequences in law. Joint measurability allows Rademacher's theorem
to be applied at almost every deterministic point of a random Lipschitz function. The remaining
lemmas handle bounded differences, diagonal translation invariance and determinism.
-/

public section

namespace FPPLattice

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem lawLimit_tsum_budget (ε : ℝ) (hε : 0 < ε) :
    (∑' i : ℕ, ENNReal.ofReal ((ε / 2) * (1 / 2 : ℝ) ^ i)) = ENNReal.ofReal ε := by
  have hgeom : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hsum : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ i) :=
    summable_geometric_of_abs_lt_one hgeom
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hsum.mul_left _)]
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hgeom]
  congr 1
  ring

/-- **Subsequences in law** (aperture.tex l.539, l.559, "pass to a further subsequence so that
`U_N` converges in law"): a sequence of random elements of `ℕ → ℝ` (a countable dense family of
values of the random Lipschitz functions, with the bounded derivatives and the uniform `r`
appended) whose coordinates are each tight has a subsequence converging in law. -/
theorem exists_subseq_tendsto_map {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (X : ℕ → Ω → ℕ → ℝ) (hX : ∀ n, Measurable (X n))
    (htight : ∀ (i : ℕ) (ε : ℝ), 0 < ε → ∃ M : ℝ, ∀ n,
      (P : Measure Ω) {ω | M < |X n ω i|} ≤ ENNReal.ofReal ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Λ : ProbabilityMeasure (ℕ → ℝ),
      Tendsto (fun k => P.map (X (φ k))) atTop (𝓝 Λ) := by
  let laws := fun n => P.map (X n)
  have ht : IsTightMeasureSet {((μ : ProbabilityMeasure (ℕ → ℝ)) : Measure (ℕ → ℝ)) |
      μ ∈ range laws} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro δ hδ
    by_cases htop : δ = ∞
    · exact ⟨∅, isCompact_empty, fun _ _ => htop ▸ le_top⟩
    let ε := δ.toReal
    have hε : 0 < ε := ENNReal.toReal_pos hδ.ne' htop
    have hbudget (i : ℕ) : 0 < (ε / 2) * (1 / 2 : ℝ) ^ i := by positivity
    choose M hM using fun i => htight i _ (hbudget i)
    let box : Set (ℕ → ℝ) := univ.pi (fun i => Icc (-M i) (M i))
    have hbox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
    refine ⟨box, hbox, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    change (P.map (X n) : Measure (ℕ → ℝ)) boxᶜ ≤ δ
    rw [P.map_apply' (hX n).aemeasurable hbox.isClosed.measurableSet.compl]
    have hpre : X n ⁻¹' boxᶜ = ⋃ i, {ω | M i < |X n ω i|} := by
      ext ω
      simp only [mem_preimage, mem_compl_iff, box, mem_univ_pi, mem_Icc, ← abs_le,
        not_forall, not_le, mem_iUnion, mem_ofPred_eq]
    rw [hpre]
    calc
      _ ≤ ∑' i, (P : Measure Ω) {ω | M i < |X n ω i|} := measure_iUnion_le _
      _ ≤ ∑' i, ENNReal.ofReal ((ε / 2) * (1 / 2 : ℝ) ^ i) :=
        tsum_le_tsum (fun i => hM i n)
      _ = δ := (lawLimit_tsum_budget ε hε).trans (ENNReal.ofReal_toReal htop)
  obtain ⟨Λ, _, φ, hφ, hΛ⟩ :=
    (isCompact_closure_of_isTightMeasureSet ht).tendsto_subseq
      (x := laws) (fun n => subset_closure (mem_range_self n))
  exact ⟨φ, hφ, Λ, hΛ⟩

/-- Rademacher for random Lipschitz functions (aperture.tex l.539: "for Lebesgue almost every
`a, b` the limiting function is almost surely differentiable there by the Lipschitz bound,
Rademacher's theorem and Fubini's theorem"). -/
theorem ae_ae_differentiableAt_of_lipschitzWith {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (f : Ω → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : Measurable (Function.uncurry f)) (K : ℝ≥0) (hK : ∀ ω, LipschitzWith K (f ω)) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), ∀ᵐ ω ∂P,
      DifferentiableAt ℝ (f ω) z := by
  let G : Ω → C(EuclideanSpace ℝ (Fin 2), ℝ) := fun ω => ⟨f ω, (hK ω).continuous⟩
  have hG : Measurable G :=
    ContinuousMap.measurable_iff_eval.2 fun z => hf.comp (measurable_id.prodMk measurable_const)
  have hdiff : MeasurableSet
      {p : C(EuclideanSpace ℝ (Fin 2), ℝ) × EuclideanSpace ℝ (Fin 2) |
        DifferentiableAt ℝ (p.1 : EuclideanSpace ℝ (Fin 2) → ℝ) p.2} :=
    measurableSet_of_differentiableAt_with_param ℝ continuous_eval
  have hjoint : MeasurableSet {p : Ω × EuclideanSpace ℝ (Fin 2) |
      DifferentiableAt ℝ (f p.1) p.2} :=
    hdiff.preimage ((hG.comp measurable_fst).prodMk measurable_snd)
  exact (Measure.ae_ae_comm hjoint).mp
    (Eventually.of_forall fun ω => (hK ω).ae_differentiableAt)

/-- For each fixed input, the truncation eventually acts as the identity. -/
private theorem lawLimit_eventually_eq_clamp (x : ℝ) :
    (fun n : ℕ => max (-(n : ℝ)) (min (n : ℝ) x)) =ᶠ[atTop] fun _ => x := by
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hxn : |x| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  exact (congrArg (max (-(n : ℝ))) (min_eq_right (abs_le.mp hxn).2)).trans
    (max_eq_right (abs_le.mp hxn).1)

/-- aperture.tex l.592: "identically distributed random variables with bounded difference have
mean difference zero by truncation" (no integrability of either variable is assumed). -/
theorem integral_sub_eq_zero_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (h : IdentDistrib X Y P P) (C : ℝ)
    (hC : ∀ᵐ ω ∂P, |X ω - Y ω| ≤ C) : ∫ ω, (X ω - Y ω) ∂P = 0 := by
  let clamp : ℕ → ℝ → ℝ := fun n x => max (-(n : ℝ)) (min (n : ℝ) x)
  have hlip (n : ℕ) : LipschitzWith 1 (clamp n) :=
    (LipschitzWith.id.const_min n).const_max (-↑n)
  have hmeas (n : ℕ) : Measurable (clamp n) := (hlip n).continuous.measurable
  have hnorm (n : ℕ) (x : ℝ) : ‖clamp n x‖ ≤ (n : ℝ) := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (neg_le_self (Nat.cast_nonneg n)) (min_le_left _ _)⟩
  have hClampInt (n : ℕ) {Z : Ω → ℝ} (hZ : AEMeasurable Z P) :
      Integrable (clamp n ∘ Z) P :=
    (integrable_const (n : ℝ)).mono'
      ((hmeas n).comp_aemeasurable hZ).aestronglyMeasurable
      (Eventually.of_forall fun ω => hnorm n (Z ω))
  have hmean (n : ℕ) : ∫ ω, (clamp n (X ω) - clamp n (Y ω)) ∂P = 0 := by
    rw [integral_sub (f := fun ω => clamp n (X ω)) (g := fun ω => clamp n (Y ω))
      (hClampInt n h.aemeasurable_fst) (hClampInt n h.aemeasurable_snd)]
    exact sub_eq_zero.mpr (h.comp (hmeas n)).integral_eq
  have hlim := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => C)
    (F := fun n ω => clamp n (X ω) - clamp n (Y ω))
    (f := fun ω => X ω - Y ω)
    (fun n => ((hClampInt n h.aemeasurable_fst).sub (hClampInt n
    h.aemeasurable_snd)).aestronglyMeasurable)
    (integrable_const C) ?_ ?_
  · have hzero := hlim.congr' (Eventually.of_forall hmean)
    exact tendsto_nhds_unique hzero tendsto_const_nhds
  · intro n
    filter_upwards [hC] with ω hω
    have hd := (hlip n).dist_le_mul (X ω) (Y ω)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hd
    exact (Real.norm_eq_abs _).trans_le (hd.trans hω)
  · exact Eventually.of_forall fun ω =>
      tendsto_const_nhds.congr' ((lawLimit_eventually_eq_clamp (X ω)).sub
        (lawLimit_eventually_eq_clamp (Y ω))).symm

private theorem lawLimit_eq_of_ae_deriv_zero {g : ℝ → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hderiv : ∀ᵐ t ∂volume, deriv g t = 0) (s : ℝ) :
    g s = g 0 := by
  have hac : AbsolutelyContinuousOnInterval g 0 s :=
    hg.lipschitzOnWith.absolutelyContinuousOnInterval
  have heq : ∫ t in (0 : ℝ)..s, deriv g t = ∫ _ in (0 : ℝ)..s, (0 : ℝ) :=
    intervalIntegral.integral_congr_ae (hderiv.mono fun _ ht _ => ht)
  rw [hac.integral_deriv_eq_sub, intervalIntegral.integral_zero] at heq
  exact sub_eq_zero.mp heq

/-- aperture.tex l.594–598 ("absolute continuity on lines, first on almost every such line and then
continuity"): a Lipschitz function on the plane whose derivative along `(1, 1)` vanishes almost
everywhere is invariant under the diagonal translations. -/
theorem eq_of_fderiv_diag_eq_zero {f : EuclideanSpace ℝ (Fin 2) → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f)
    (h0 : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      fderiv ℝ f z (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) = 0)
    (z : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    f (z + s • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)) = f z := by
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  let good := {x : EuclideanSpace ℝ (Fin 2) |
    DifferentiableAt ℝ f x ∧ fderiv ℝ f x v = 0}
  have hm : MeasurableSet good :=
    (measurableSet_of_differentiableAt ℝ f).inter
      (measurableSet_eq_fun
        ((ContinuousLinearMap.measurable_apply v).comp (measurable_fderiv ℝ f)) measurable_const)
  have ha : ∀ᵐ x ∂volume, x ∈ good := hf.ae_differentiableAt.and h0
  -- Use every point of the plane as a possible base point. For each fixed parameter,
  -- translation preserves volume, so Fubini gives good lines for almost every base point.
  have hall : ∀ᵐ x ∂volume, ∀ᵐ t ∂(volume : Measure ℝ), x + t • v ∈ good := by
    have hj : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin 2) | p.2 + p.1 • v ∈ good} :=
      hm.preimage (by fun_prop)
    exact (Measure.ae_ae_comm hj).mp (Eventually.of_forall fun t =>
      (measurePreserving_add_right volume (t • v)).quasiMeasurePreserving.ae ha)
  have hline (x : EuclideanSpace ℝ (Fin 2)) (hx : ∀ᵐ t ∂(volume : Measure ℝ), x + t • v ∈ good) :
      f (x + s • v) = f x := by
    let line : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => x + t • v
    have hlip : LipschitzWith ‖v‖₊ line := LipschitzWith.of_dist_le_mul fun a b => by
      simp only [line, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, coe_nnNorm]
      exact (mul_comm _ _).le
    have hd : ∀ᵐ t ∂volume, deriv (f ∘ line) t = 0 := by
      filter_upwards [hx] with t ht
      have hlin : HasDerivAt line v t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
      exact ((ht.1.hasFDerivAt.comp_hasDerivAt t hlin).deriv).trans ht.2
    simpa only [Function.comp_apply, line, zero_smul, add_zero] using
      lawLimit_eq_of_ae_deriv_zero (hf.comp hlip) hd s
  have hae : ∀ᵐ x ∂volume, f (x + s • v) = f x := hall.mono hline
  have hclosed : IsClosed {x | f (x + s • v) = f x} :=
    isClosed_eq (hf.continuous.comp (continuous_id.add continuous_const)) hf.continuous
  have hdense := Measure.dense_of_ae (μ := volume) hae
  have hz : z ∈ closure {x | f (x + s • v) = f x} := hdense z
  rwa [hclosed.closure_eq] at hz

private theorem lawLimit_arctan_bound (x : ℝ) : ‖Real.arctan x‖ ≤ Real.pi / 2 := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩

/-- The determinism step (aperture.tex l.601): a real random variable that is the limit in
probability of two families of variables independent of each other for each index is almost
surely constant. -/
theorem exists_ae_eq_const_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) {Y₁ Y₂ : ℕ → Ω → ℝ}
    (h₁ : ∀ L, Measurable (Y₁ L)) (h₂ : ∀ L, Measurable (Y₂ L))
    (hind : ∀ L, IndepFun (Y₁ L) (Y₂ L) P)
    (hlim₁ : TendstoInMeasure P Y₁ atTop Y) (hlim₂ : TendstoInMeasure P Y₂ atTop Y) :
    ∃ y : ℝ, ∀ᵐ ω ∂P, Y ω = y := by
  obtain ⟨φ, hφ, hφlim⟩ := hlim₁.exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hψlim⟩ := (hlim₂.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  -- A bounded injective transform lets independence pass to the two limiting moments.
  let A := fun n => Real.arctan ∘ Y₁ (φ (ψ n))
  let B := fun n => Real.arctan ∘ Y₂ (φ (ψ n))
  let W := Real.arctan ∘ Y
  let M := Real.pi / 2
  have hArc := Real.continuous_arctan
  have hA (n : ℕ) : AEStronglyMeasurable (A n) P :=
    (hArc.measurable.comp (h₁ _)).aestronglyMeasurable
  have hB (n : ℕ) : AEStronglyMeasurable (B n) P :=
    (hArc.measurable.comp (h₂ _)).aestronglyMeasurable
  have hW : AEStronglyMeasurable W P := (hArc.measurable.comp hY).aestronglyMeasurable
  have hlimA : ∀ᵐ ω ∂P, Tendsto (fun n => A n ω) atTop (𝓝 (W ω)) :=
    hφlim.mono fun _ h => hArc.continuousAt.tendsto.comp (h.comp hψ.tendsto_atTop)
  have hlimB : ∀ᵐ ω ∂P, Tendsto (fun n => B n ω) atTop (𝓝 (W ω)) :=
    hψlim.mono fun _ h => hArc.continuousAt.tendsto.comp h
  have hprod (x y : ℝ) : ‖Real.arctan x * Real.arctan y‖ ≤ M * M := by
    rw [norm_mul]
    exact mul_le_mul (lawLimit_arctan_bound _) (lawLimit_arctan_bound _) (norm_nonneg _)
      (by dsimp [M]; positivity)
  have hμA := tendsto_integral_of_dominated_convergence (fun _ => M) hA
    (integrable_const M) (fun _ => Eventually.of_forall fun _ => lawLimit_arctan_bound _) hlimA
  have hμB := tendsto_integral_of_dominated_convergence (fun _ => M) hB
    (integrable_const M) (fun _ => Eventually.of_forall fun _ => lawLimit_arctan_bound _) hlimB
  have hμAB := tendsto_integral_of_dominated_convergence (fun _ => M * M)
    (fun n => (hA n).mul (hB n)) (integrable_const (M * M))
    (fun _ => Eventually.of_forall fun _ => hprod _ _)
    (hlimA.mp (hlimB.mono fun _ hb ha => ha.mul hb))
  have hfactor (n : ℕ) : ∫ ω, A n ω * B n ω ∂P = (∫ ω, A n ω ∂P) * (∫ ω, B n ω ∂P) :=
    ((hind _).comp hArc.measurable hArc.measurable).integral_fun_mul_eq_mul_integral (hA n) (hB n)
  let m := ∫ ω, W ω ∂P
  have hsecond : ∫ ω, W ω * W ω ∂P = m * m :=
    tendsto_nhds_unique (hμAB.congr' (Eventually.of_forall hfactor)) (hμA.mul hμB)
  have hiW : Integrable W P := (integrable_const M).mono' hW
    (Eventually.of_forall fun _ => lawLimit_arctan_bound _)
  have hiWW : Integrable (fun ω => W ω * W ω) P :=
    (integrable_const (M * M)).mono' (hW.mul hW) (Eventually.of_forall fun _ => hprod _ _)
  have hiExpanded : Integrable (fun ω => W ω * W ω - (2 * m) * W ω + m * m) P :=
    (hiWW.sub (hiW.const_mul (2 * m))).add (integrable_const (m * m))
  have hexpand (ω : Ω) : (W ω - m) ^ 2 = W ω * W ω - (2 * m) * W ω + m * m := by ring
  have hvariance : ∫ ω, (W ω - m) ^ 2 ∂P = 0 := by
    simp_rw [hexpand]
    have hiLinear : Integrable (fun ω => (2 * m) * W ω) P := hiW.const_mul _
    have hiSub : Integrable (fun ω => W ω * W ω - (2 * m) * W ω) P := hiWW.sub hiLinear
    rw [integral_add hiSub (integrable_const (m * m)), integral_sub hiWW hiLinear,
      integral_const_mul, hsecond, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    change m * m - 2 * m * m + m * m = 0
    ring
  have heqSq : ∀ᵐ ω ∂P, (W ω - m) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg (W ω - m))
      (by simpa only [hexpand] using hiExpanded)).mp hvariance
  have heq : ∀ᵐ ω ∂P, W ω = m :=
    heqSq.mono fun _ h => sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
  obtain ⟨ω₀, hω₀⟩ := heq.exists
  exact ⟨Y ω₀, heq.mono fun ω hω => Real.arctan_injective (hω.trans hω₀.symm)⟩

end FPPLattice
