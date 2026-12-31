/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.RandomWalk.BridgeFiniteDistributions
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgeFiniteLaws
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.Scheffe
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Finite observation limits for simple walk bridges -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal BigOperators

namespace PathLaws.DL

/-- At rank one the ordered bridge is the original product bridge law, by
`orderedBrownianBridgeKernel` and `orderedBridgeRestricted`. -/
theorem orderedBrownianBridgeKernel_rank_one (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x : Fin 1 → ℝ) (y : {y : Fin 1 → ℝ // StrictMono y}) :
    orderedBrownianBridgeKernel T hT x y =
      Measure.pi (fun i => (brownianBridgeLaw hT (x i) (y.val i)
        standardWienerPathLaw :
        Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) := by
  -- A singleton index admits no strictly ordered pair, so every path is ordered.
  have h : {X : Fin 1 → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) |
      ∀ u, StrictMono (fun i => X i u)} = Set.univ := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro u i j hij
    exact (not_lt_of_ge (Subsingleton.elim i j ▸ le_refl j) hij).elim
  -- The product bridge is a probability measure, so its normalization is one.
  change (orderedBridgeRestricted T hT x y.val Set.univ)⁻¹ •
    orderedBridgeRestricted T hT x y.val = _
  simp only [orderedBridgeRestricted, h, Measure.restrict_univ]
  simp only [measure_univ, inv_one, one_smul]

/-- In the finite observation argument for Corwin–Hammond §6, Lemmas 2.6–2.7,
pointwise convergence of nonnegative probability densities implies convergence in L¹. -/
theorem tendsto_integral_abs_sub_of_probability_densities {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : ℕ → X → ℝ) (g : X → ℝ)
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hfn : ∀ n x, 0 ≤ f n x) (hgn : ∀ x, 0 ≤ g x)
    (hfm : ∀ n, ∫ x, f n x ∂μ = 1) (hgm : ∫ x, g x ∂μ = 1)
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    (∀ n, Integrable (fun x => |f n x - g x|) μ) ∧
      Tendsto (fun n => ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0) := by
  -- Pointwise hypotheses give the almost-everywhere inputs of Scheffé's theorem.
  have hfn' : ∀ n, 0 ≤ᵐ[μ] f n := fun n => Eventually.of_forall (hfn n)
  have hgn' : 0 ≤ᵐ[μ] g := Eventually.of_forall hgn
  have hlim' : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)) :=
    Eventually.of_forall hlim
  -- Unit masses give the required convergence of integrated densities.
  have hmass : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    simp_rw [hfm, hgm]
    exact tendsto_const_nhds
  exact PathLaws.tendsto_integral_abs_sub_of_ae_tendsto_of_integral_tendsto
    μ f g hf hg hfn' hgn' hlim' hmass

/-- The real spread density is integrable and has mass one by
`RandomWalk.lintegral_walkBridgeSpreadDensity` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem integral_walkBridgeSpreadDensity_toReal {m k : ℕ} {a : ℝ} (ha : 0 < a)
    (i : Fin k → ℕ) (z : ℤ) (hz : |z| ≤ (m : ℤ)) (hp : Even ((m : ℤ) + z)) :
    Integrable (fun x => (RandomWalk.walkBridgeSpreadDensity (m := m) a i z x).toReal) ∧
      (∫ x, (RandomWalk.walkBridgeSpreadDensity (m := m) a i z x).toReal) = 1 := by
  -- Finite mass gives finiteness almost everywhere and allows conversion to a real density.
  have hm := RandomWalk.measurable_walkBridgeSpreadDensity (m := m) a i z
  have hmass := RandomWalk.lintegral_walkBridgeSpreadDensity ha i z hz hp
  have hfin : (∫⁻ x, RandomWalk.walkBridgeSpreadDensity (m := m) a i z x) ≠ ⊤ := by
    rw [hmass]
    exact ENNReal.one_ne_top
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin, ?_⟩
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hfin), hmass, ENNReal.toReal_one]

/-- Scalar finite observation density from
`orderedBrownianBridgeKernel_finite_lintegral` at rank one. -/
theorem brownianBridgeLaw_finite_lintegral {k : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a b : ℝ) (t : Fin k → ℝ≥0) (ht0 : ∀ j, (0 : ℝ) < t j)
    (ht : StrictMono t) (htT : ∀ j, t j < T)
    (F : (Fin k → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, F (fun j => X ⟨t j, (t j).coe_nonneg, NNReal.coe_le_coe.mpr (htT j).le⟩)
      ∂(brownianBridgeLaw hT a b standardWienerPathLaw :
        Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) =
    ∫⁻ z, ENNReal.ofReal
      ((∏ j : Fin (k + 1), gaussianPDFReal
        ((Fin.snoc (Fin.cons a z) b : Fin (k + 2) → ℝ) j.castSucc)
        ((Fin.snoc (Fin.cons 0 t) T : Fin (k + 2) → ℝ≥0) j.succ - (Fin.snoc (Fin.cons 0 t) T : Fin
          (k + 2) → ℝ≥0) j.castSucc)
        ((Fin.snoc (Fin.cons a z) b : Fin (k + 2) → ℝ) j.succ)) / gaussianPDFReal a T b) * F z
          ∂volume := by
  -- Both endpoint vectors and every observation lie in the singleton chamber.
  have hs (v : Fin 1 → ℝ) : StrictMono v := fun i j hij =>
    (lt_irrefl i (Subsingleton.elim j i ▸ hij)).elim
  let y : {v : Fin 1 → ℝ // StrictMono v} := ⟨fun _ => b, hs _⟩
  have hc : {z : Fin k → Fin 1 → ℝ | ∀ j, StrictMono (z j)} = Set.univ :=
    Set.eq_univ_of_forall fun z j => hs (z j)
  -- Evaluate the singleton path coordinate and each singleton volume coordinate.
  let B := (brownianBridgeLaw hT a b standardWienerPathLaw :
    Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
  have hpath := measurePreserving_funUnique (α := Fin 1) B
  have hvol : MeasurePreserving (fun z : Fin k → Fin 1 → ℝ => fun j => z j 0) :=
    volume_preserving_pi (fun _ => volume_preserving_funUnique (Fin 1) ℝ)
  have hobs : Measurable (fun X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
      fun j => X ⟨t j, (t j).coe_nonneg, NNReal.coe_le_coe.mpr (htT j).le⟩) :=
    .of_eval fun _ => ContinuousMap.measurable_eval _
  have h := orderedBrownianBridgeKernel_finite_lintegral T hT (fun _ => a) (hs _) y
    t ht0 ht htT (fun z => F (fun j => z j 0)) (hF.comp hvol.measurable)
  rw [orderedBrownianBridgeKernel_rank_one, hc, Measure.restrict_univ] at h
  refine (hpath.lintegral_comp (hF.comp hobs)).symm.trans ?_
  refine h.trans ?_
  -- The rank-one determinants are scalar Gaussian transitions.
  let D := fun z : Fin k → ℝ => ENNReal.ofReal
    ((∏ j : Fin (k + 1), gaussianPDFReal
      ((Fin.snoc (Fin.cons a z) b : Fin (k + 2) → ℝ) j.castSucc)
      ((Fin.snoc (Fin.cons 0 t) T : Fin (k + 2) → ℝ≥0) j.succ - (Fin.snoc (Fin.cons 0 t) T : Fin (k
        + 2) → ℝ≥0) j.castSucc)
      ((Fin.snoc (Fin.cons a z) b : Fin (k + 2) → ℝ) j.succ)) / gaussianPDFReal a T b)
  have hv (l : Fin (k + 2)) :
      Measurable (fun z : Fin k → ℝ => (Fin.snoc (Fin.cons a z) b : Fin (k + 2) → ℝ) l) := by
    refine Fin.lastCases ?_ (fun j => ?_) l
    · simpa only [Fin.snoc_last] using measurable_const
    · rw [show (fun z : Fin k → ℝ => (Fin.snoc (Fin.cons a z) b : Fin (k + 2) → ℝ) j.castSucc) =
          fun z : Fin k → ℝ => (Fin.cons a z : Fin (k + 1) → ℝ) j by simp only [Fin.snoc_castSucc]]
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa only [Fin.cons_zero] using measurable_const
      · simpa only [Fin.cons_succ] using measurable_pi_apply i
  have hD : Measurable D := by
    dsimp only [D]
    unfold gaussianPDFReal
    fun_prop
  change _ = ∫⁻ z, D z * F z ∂volume
  refine Eq.trans ?_ (hvol.lintegral_comp (hD.mul hF))
  apply lintegral_congr
  intro z
  have he (l : Fin (k + 2)) :
      (Fin.snoc (Fin.cons (fun _ : Fin 1 => a) z) y.val : Fin (k + 2) → Fin 1 → ℝ) l 0 =
        (Fin.snoc (Fin.cons a (fun j => z j 0)) b : Fin (k + 2) → ℝ) l := by
    refine Fin.lastCases ?_ (fun j => ?_) l
    · simp only [Fin.snoc_last, y]
    · simp only [Fin.snoc_castSucc]
      exact Fin.cases rfl (fun _ => rfl) j
  have hd1 (A : Fin 1 → Fin 1 → ℝ) : Matrix.det A = A 0 0 := Matrix.det_fin_one A
  simp only [hd1, D, he, y]

/-- Uniform finite observations over the bridge words counted by
`RandomWalk.walkProbability`. -/
noncomputable def walkBridgeObservationLaw {m k : ℕ} (s a : ℝ)
    (i : Fin k → ℕ) (z : ℤ) (hz : |z| ≤ (m : ℤ)) (hp : Even ((m : ℤ) + z)) :
    ProbabilityMeasure (Fin k → ℝ) := by
  let B := Finset.univ.filter (fun e : Fin m → Bool => RandomWalk.walkPosition e m = z)
  have hcard : B.card ≠ 0 := by
    have h := RandomWalk.walkProbability_pos hz hp
    change 0 < (B.card : ℝ) / (2 : ℝ) ^ m at h
    intro hc
    rw [hc, Nat.cast_zero, zero_div] at h
    exact lt_irrefl _ h
  refine ⟨∑ e ∈ B, (B.card : ℝ≥0∞)⁻¹ •
    Measure.dirac (fun j => s + (RandomWalk.walkPosition e (i j) : ℝ) * a), ⟨?_⟩⟩
  -- Feasibility gives a nonempty finite collection, so the uniform weights sum to one.
  rw [_root_.sum_apply _ _ Set.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hcard) (ENNReal.natCast_ne_top _)

/-- Rounding the parity-cell measure gives the uniform walk bridge readout, by
`RandomWalk.lintegral_round_walkBridgeSpreadDensity`. -/
theorem walkBridgeObservationLaw_eq_map {m k : ℕ} (s a : ℝ) (ha : 0 < a)
    (i : Fin k → ℕ) (z : ℤ) (hz : |z| ≤ (m : ℤ)) (hp : Even ((m : ℤ) + z))
    (hi : ∀ j, i j ≤ m) :
    (walkBridgeObservationLaw s a i z hz hp : Measure (Fin k → ℝ)) =
      (volume.withDensity (RandomWalk.walkBridgeSpreadDensity (m := m) a i z)).map
        (fun x j => s + (RandomWalk.bridgeCellSite (i j) a (x j) : ℝ) * a) := by
  apply Measure.ext_of_lintegral
  intro F hF
  let r := fun (x : Fin k → ℝ) j => (RandomWalk.bridgeCellSite (i j) a (x j) : ℝ) * a
  let G := fun x : Fin k → ℝ => F (fun j => s + x j)
  have hr : Measurable r := RandomWalk.measurable_scaled_bridgeCellSite a i
  have hG : Measurable G := hF.comp (.of_eval fun j => measurable_const.add (measurable_pi_apply j))
  have hsr : Measurable (fun x j => s + r x j) :=
    .of_eval fun j => measurable_const.add ((measurable_pi_apply j).comp hr)
  -- Pull the test through translation and rounding and evaluate the finite Dirac sum.
  rw [lintegral_map hF hsr]
  change _ = ∫⁻ x, G (r x) ∂volume.withDensity (RandomWalk.walkBridgeSpreadDensity (m := m) a i z)
  rw [lintegral_withDensity_eq_lintegral_mul _ (RandomWalk.measurable_walkBridgeSpreadDensity a i z)
    (show Measurable (fun x => G (r x)) from hG.comp hr)]
  refine Eq.trans ?_ ((RandomWalk.lintegral_round_walkBridgeSpreadDensity ha i z hi G hG).symm.trans
    (lintegral_congr fun _ => mul_comm _ _))
  let B := Finset.univ.filter (fun e : Fin m → Bool => RandomWalk.walkPosition e m = z)
  change (∫⁻ x, F x ∂(∑ e ∈ B, (B.card : ℝ≥0∞)⁻¹ •
    Measure.dirac (fun j => s + (RandomWalk.walkPosition e (i j) : ℝ) * a))) = _
  simp only [lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul, G, B, mul_comm]

private theorem tendsto_integral_rounded_density {k : ℕ}
    (f : ℕ → (Fin k → ℝ) → ℝ) (g : (Fin k → ℝ) → ℝ)
    (hf : ∀ n, Integrable (f n) volume) (hg : Integrable g volume)
    (hL : Tendsto (fun n => ∫ x, |f n x - g x|) atTop (𝓝 0))
    (r : ℕ → (Fin k → ℝ) → (Fin k → ℝ)) (hr : ∀ n, Measurable (r n))
    (hrlim : ∀ x, Tendsto (fun n => r n x) atTop (𝓝 x)) (F : BoundedContinuousFunction (Fin k
      → ℝ) ℝ) :
    (∀ n, Integrable (fun x => f n x * F (r n x))) ∧
      Integrable (fun x => g x * F x) ∧
      Tendsto (fun n => ∫ x, f n x * F (r n x)) atTop (𝓝 (∫ x, g x * F x)) := by
  -- With the limiting density fixed, dominated convergence handles rounding.
  have hbound (n) (x) : ‖g x * F (r n x)‖ ≤ ‖F‖ * ‖g x‖ := by
    rw [norm_mul, mul_comm ‖F‖]
    exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (norm_nonneg _)
  have hmeas (n : ℕ) := F.continuous.measurable.comp (hr n)
  have hgr (n) : Integrable (fun x => g x * F (r n x)) :=
    (hg.norm.const_mul _).mono' (hg.aestronglyMeasurable.mul (hmeas n).aestronglyMeasurable)
      (Eventually.of_forall (hbound n))
  have hbase : Integrable (fun x => g x * F x) := by
    refine (hg.norm.const_mul ‖F‖).mono'
      (hg.aestronglyMeasurable.mul F.continuous.measurable.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by
      rw [norm_mul, mul_comm ‖F‖]
      exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm x) (norm_nonneg _)
  have hdom : Tendsto (fun n => ∫ x, g x * F (r n x)) atTop (𝓝 (∫ x, g x * F x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖F‖ * ‖g x‖)
      (fun n => (hgr n).aestronglyMeasurable) (hg.norm.const_mul _)
      (fun n => Eventually.of_forall (hbound n))
    exact Eventually.of_forall fun x =>
      tendsto_const_nhds.mul (F.continuous.continuousAt.tendsto.comp (hrlim x))
  -- Replacing the limiting density by the walk density costs at most its L¹ error.
  have hfr (n) : Integrable (fun x => f n x * F (r n x)) := by
    refine ((hf n).norm.const_mul ‖F‖).mono'
      ((hf n).aestronglyMeasurable.mul (hmeas n).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by
      rw [norm_mul, mul_comm ‖F‖]
      exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (norm_nonneg _)
  have herr (n) : ‖(∫ x, f n x * F (r n x)) - (∫ x, g x * F (r n x))‖ ≤
      ‖F‖ * ∫ x, |f n x - g x| := by
    rw [← integral_sub (hfr n) (hgr n), ← integral_const_mul]
    apply norm_integral_le_of_norm_le (((hf n).sub hg).abs.const_mul _)
    exact Eventually.of_forall fun x => by
      rw [← sub_mul, norm_mul, Real.norm_eq_abs (f n x - g x), mul_comm ‖F‖]
      exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (abs_nonneg _)
  have hzero : Tendsto (fun n => (∫ x, f n x * F (r n x)) - (∫ x, g x * F (r n x)))
      atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.2
    simp only [dist_zero_right]
    exact squeeze_zero (fun _ => norm_nonneg _) herr (by simpa using hL.const_mul ‖F‖)
  refine ⟨hfr, hbase, ?_⟩
  simpa only [sub_add_cancel, zero_add] using hzero.add hdom

/-- Finite observation convergence of the uniform walk bridge with deterministic
initial translation (Corwin–Hammond §6, Lemmas 2.6–2.7), using
`RandomWalk.tendsto_walkBridgeSpreadDensity` and `brownianBridgeLaw_finite_lintegral`. -/
theorem tendsto_walkBridgeObservationLaw {k : ℕ} (ε : ℕ → ℝ) (m : ℕ → ℕ)
    (z : ℕ → ℤ) (i : ℕ → Fin k → ℕ) (T : ℝ≥0) (s d : ℝ) (t : Fin k → ℝ≥0)
    (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hT : (0 : ℝ) < T) (hm : Tendsto (fun n => (m n : ℝ) * ε n) atTop (𝓝 (T : ℝ)))
    (hz : Tendsto (fun n => (z n : ℝ) * Real.sqrt (ε n)) atTop (𝓝 d))
    (hcone : ∀ n, |z n| ≤ (m n : ℤ)) (hp : ∀ n, Even ((m n : ℤ) + z n))
    (ht : StrictMono t) (ht0 : ∀ j, (0 : ℝ) < t j) (htT : ∀ j, t j < T)
    (hi : ∀ j, Tendsto (fun n => (i n j : ℝ) * ε n) atTop (𝓝 (t j : ℝ))) :
    Tendsto (fun n => walkBridgeObservationLaw s (Real.sqrt (ε n))
      (i n) (z n) (hcone n) (hp n)) atTop
      (𝓝 ((brownianBridgeLaw hT s (s + d) standardWienerPathLaw).map
        (fun X j => X ⟨t j, (t j).coe_nonneg, NNReal.coe_le_coe.mpr (htT j).le⟩))) := by
  -- Identify the centered Brownian observation measure with its Gaussian quotient.
  let τ : Fin (k + 2) → ℝ≥0 := Fin.snoc (Fin.cons 0 t) T
  let u (x : Fin k → ℝ) : Fin (k + 2) → ℝ := Fin.snoc (Fin.cons 0 x) d
  let g := fun x => (∏ j : Fin (k + 1), gaussianPDFReal (u x j.castSucc)
    (τ j.succ - τ j.castSucc) (u x j.succ)) / gaussianPDFReal 0 T d
  let G := fun x => ENNReal.ofReal (g x)
  let obs := fun (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) j =>
    X ⟨t j, (t j).coe_nonneg, NNReal.coe_le_coe.mpr (htT j).le⟩
  let B := (brownianBridgeLaw hT 0 d standardWienerPathLaw).map obs
  have hobs : Measurable obs := .of_eval fun _ => ContinuousMap.measurable_eval _
  have hu (l : Fin (k + 2)) : Measurable (fun x => u x l) := by
    refine Fin.lastCases ?_ (fun j => ?_) l
    · simpa only [u, Fin.snoc_last] using measurable_const
    · simp only [u, Fin.snoc_castSucc]
      refine Fin.cases ?_ (fun p => ?_) j
      · simpa only [Fin.cons_zero] using measurable_const
      · simpa only [Fin.cons_succ] using measurable_pi_apply p
  have hg : Measurable g := by
    dsimp only [g]
    unfold gaussianPDFReal
    fun_prop
  have hG : Measurable G := hg.ennreal_ofReal
  have hgn (x) : 0 ≤ g x := by
    dsimp only [g]
    unfold gaussianPDFReal
    positivity
  have hB : (B : Measure (Fin k → ℝ)) = volume.withDensity G := by
    apply Measure.ext_of_lintegral
    intro F hF
    rw [show (B : Measure (Fin k → ℝ)) =
      (brownianBridgeLaw hT 0 d standardWienerPathLaw : Measure _).map obs by rfl,
      lintegral_map hF hobs, lintegral_withDensity_eq_lintegral_mul _ hG hF]
    exact brownianBridgeLaw_finite_lintegral T hT 0 d t ht0 ht htT F hF
  -- The Brownian law has mass one, so its real density is integrable and normalized.
  have hmass : (∫⁻ x, G x) = 1 := by
    rw [← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ,
      ← hB, measure_univ]
  have hGt : ∀ᵐ x ∂(volume : Measure (Fin k → ℝ)), G x < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hGR : (fun x => (G x).toReal) = g := funext fun x => ENNReal.toReal_ofReal (hgn x)
  have hgi : Integrable g volume := hGR ▸
    integrable_toReal_of_lintegral_ne_top hG.aemeasurable (by rw [hmass]; exact ENNReal.one_ne_top)
  have hgm : (∫ x, g x) = 1 := by
    rw [← hGR, integral_toReal hG.aemeasurable hGt, hmass, ENNReal.toReal_one]
  -- Compare each nonnegative clock increment with the real increment in the local limit.
  have hτ (l : Fin (k + 2)) :
      (τ l : ℝ) = (Fin.cons 0 (Fin.snoc (fun j => (t j : ℝ)) (T : ℝ)) :
        Fin (k + 2) → ℝ) l := by
    refine Fin.lastCases ?_ (fun j => ?_) l
    · simp [τ, ← Fin.cons_snoc_eq_snoc_cons]
    · simp only [τ, Fin.snoc_castSucc, Fin.cons_snoc_eq_snoc_cons]
      exact Fin.cases rfl (fun _ => rfl) j
  have hτm : Monotone τ := by
    rw [show τ = Fin.cons 0 (Fin.snoc t T) from (Fin.cons_snoc_eq_snoc_cons _ _ _).symm]
    change Monotone (Matrix.vecCons 0 (Fin.snoc t T))
    rw [monotone_vecCons]
    refine ⟨zero_le, ?_⟩
    intro a b
    refine Fin.lastCases ?_ (fun b' => ?_) b
    · refine Fin.lastCases ?_ (fun a' => ?_) a
      · intro _
        exact le_rfl
      · intro _
        simpa only [Fin.snoc_castSucc, Fin.snoc_last] using (htT a').le
    · refine Fin.lastCases ?_ (fun a' => ?_) a
      · intro hab
        exact (not_lt_of_ge hab (Fin.castSucc_lt_last b')).elim
      · intro hab
        simpa only [Fin.snoc_castSucc] using ht.monotone
          (Fin.castSucc_le_castSucc_iff.mp hab)
  let D := fun n => RandomWalk.walkBridgeSpreadDensity (m := m n) (Real.sqrt (ε n)) (i n) (z n)
  let f := fun n x => (D n x).toReal
  have hD (n) : Measurable (D n) := RandomWalk.measurable_walkBridgeSpreadDensity _ _ _
  have hfn (n) := integral_walkBridgeSpreadDensity_toReal (Real.sqrt_pos.2 (hε n))
    (i n) (z n) (hcone n) (hp n)
  have hpt (x) : Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
    have h := RandomWalk.tendsto_walkBridgeSpreadDensity ε m z i (T : ℝ) d
      (fun j => (t j : ℝ)) x hε hε0 hT hm hz hp
      (fun _ _ hij => NNReal.coe_lt_coe.mpr (ht hij)) ht0
      (fun j => NNReal.coe_lt_coe.mpr (htT j)) hi
    dsimp only [g]
    have hgap (j : Fin (k + 1)) := NNReal.coe_sub (hτm (Fin.castSucc_le_succ j))
    simp_rw [gaussianPDFReal, hgap, hτ, u,
      ← Fin.cons_snoc_eq_snoc_cons, sub_zero]
    exact h
  -- Both real densities have mass one, turning pointwise convergence into L¹ convergence.
  have hL := (tendsto_integral_abs_sub_of_probability_densities volume f g
    (fun n => (hfn n).1) hgi (fun _ _ => ENNReal.toReal_nonneg) hgn
    (fun n => (hfn n).2) hgm hpt).2
  -- The rounding maps converge pointwise to identity, with the cell-width bound.
  let r := fun n (x : Fin k → ℝ) j =>
    (RandomWalk.bridgeCellSite (i n j) (Real.sqrt (ε n)) (x j) : ℝ) * Real.sqrt (ε n)
  have hr (n) : Measurable (r n) := RandomWalk.measurable_scaled_bridgeCellSite _ _
  have hrlim (x) : Tendsto (fun n => r n x) atTop (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.2
    refine squeeze_zero (g := fun n => 2 * Real.sqrt (ε n)) (fun _ => dist_nonneg) (fun n => ?_) ?_
    · rw [dist_comm]
      exact RandomWalk.dist_scaled_bridgeCellSite_le (Real.sqrt_pos.2 (hε n)) (i n) x
    · have hroot := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hε0
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using hroot.const_mul 2
  -- Pull bounded continuous tests through the deterministic translation on both laws.
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro F
  let A : C(Fin k → ℝ, Fin k → ℝ) := ⟨fun x j => s + x j, continuous_pi fun j =>
    continuous_const.add (continuous_apply j)⟩
  let H := F.compContinuous A
  -- The lattice observation times eventually lie within the bridge duration.
  have hin : ∀ᶠ n in atTop, ∀ j, i n j ≤ m n := eventually_all.2 fun j => by
    filter_upwards [(hi j).eventually_lt hm (NNReal.coe_lt_coe.mpr (htT j))] with n hn
    exact_mod_cast (lt_of_mul_lt_mul_right hn (hε n).le).le
  have hwalk : ∀ᶠ n in atTop,
      (∫ x, F x ∂(walkBridgeObservationLaw s (Real.sqrt (ε n))
        (i n) (z n) (hcone n) (hp n) : Measure (Fin k → ℝ))) = ∫ x, f n x * H (r n x) := by
    filter_upwards [hin] with n hn
    rw [walkBridgeObservationLaw_eq_map _ _ (Real.sqrt_pos.2 (hε n)) _ _ _ _ hn]
    have hmassn := RandomWalk.lintegral_walkBridgeSpreadDensity (Real.sqrt_pos.2 (hε n))
      (i n) (z n) (hcone n) (hp n)
    have htop : ∀ᵐ x ∂(volume : Measure (Fin k → ℝ)), D n x < ⊤ :=
      ae_lt_top (hD n) (by rw [hmassn]; exact ENNReal.one_ne_top)
    change (∫ x, F x ∂(volume.withDensity (D n)).map (A ∘ r n)) = _
    rw [integral_map (A.continuous.measurable.comp (hr n)).aemeasurable
      F.continuous.measurable.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (hD n) htop]
    rfl
  -- The affine bridge path from s to s + d is the centered path plus s.
  have htranslate :
      ((brownianBridgeLaw hT s (s + d) standardWienerPathLaw).map obs :
        Measure (Fin k → ℝ)) = (B : Measure (Fin k → ℝ)).map A := by
    change ((standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map
      (brownianBridgePath hT s (s + d))).map obs =
      (((standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map
        (brownianBridgePath hT 0 d)).map obs).map A
    have hpath₁ : Measurable (brownianBridgePath hT s (s + d)) :=
      measurable_brownianBridgePath hT s (s + d)
    have hpath₀ : Measurable (brownianBridgePath hT 0 d) :=
      measurable_brownianBridgePath hT 0 d
    rw [Measure.map_map hobs hpath₁, Measure.map_map hobs hpath₀,
      Measure.map_map A.continuous.measurable (hobs.comp hpath₀)]
    congr 1
    funext w j
    simp only [Function.comp_apply, A, obs, ContinuousMap.coe_mk, brownianBridgePath,
      add_sub_cancel_left, sub_zero, add_zero]
    ring
  have hlim :
      (∫ x, F x ∂((brownianBridgeLaw hT s (s + d) standardWienerPathLaw).map obs :
        Measure (Fin k → ℝ))) = ∫ x, g x * H x := by
    rw [htranslate, integral_map A.continuous.measurable.aemeasurable
      F.continuous.measurable.aestronglyMeasurable, hB,
      integral_withDensity_eq_integral_toReal_smul hG hGt]
    simp only [H, BoundedContinuousFunction.compContinuous_apply,
      smul_eq_mul, show ∀ x, (G x).toReal = g x from congrFun hGR]
  change Tendsto _ atTop (𝓝 (∫ x, F x ∂((brownianBridgeLaw hT s (s + d)
    standardWienerPathLaw).map obs : Measure (Fin k → ℝ))))
  rw [hlim]
  exact (tendsto_integral_rounded_density f g (fun n => (hfn n).1) hgi hL r hr hrlim H).2.2.congr'
    (hwalk.mono fun _ h => h.symm)

end PathLaws.DL
