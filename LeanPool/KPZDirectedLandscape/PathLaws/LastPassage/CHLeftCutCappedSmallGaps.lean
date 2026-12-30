/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHStripFeasibleDisplacement
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHConditionalGaussianSmallGap
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHConditionalGaussianMixture
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHStripBridgeUpperTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHConditionalGaussianThetaSplit

/-! # CH left cut capped small gaps -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace PathLaws.DL

open CHResidual PathLaws.BrownianBridgeGibbs

-- The raw observation may fail the cut-compatibility conditions. In that case
-- the graph section is empty; otherwise it is the accepted height section.
private theorem raw_leftCutGraph_sections {n : ℕ} {T : ℝ} (h : 1 < T)
    (x y : Fin (n + 1) → ℝ) (f : Interval T → ℝ)
    (r : Fin (n + 1) → C(LeftInterval, ℝ) × C(RightInterval T, ℝ)) :
    let raw := fun q : (Fin (n + 1) → Pieces T h.le) × (Fin (n + 1) → ℝ) =>
      (fun i => (q.1 i).val, q.2)
    let Q := {z | (r, z) ∈ raw '' leftCutGraph h x y f}
    (∀ z ∈ Q, StrictAnti z) ∧
      (∀ z ∈ Q, ∀ d, StrictAnti d → (∀ i, 0 < d i) → z + d ∈ Q) := by
  intro raw Q
  classical
  by_cases hr : ∃ p : Fin (n + 1) → Pieces T h.le, (fun i => (p i).val) = r
  · obtain ⟨p, hp⟩ := hr
    have hQ : Q = {z | (p, z) ∈ leftCutGraph h x y f} := by
      ext z
      constructor
      · rintro ⟨⟨p', z'⟩, hz, heq⟩
        have heqp : p' = p := by
          funext i
          apply Subtype.ext
          have hh := congrArg Prod.fst heq
          exact (congrFun hh i).trans (congrFun hp.symm i)
        have heqz : z' = z := congrArg Prod.snd heq
        change (p, z) ∈ leftCutGraph h x y f
        simpa only [heqp, heqz] using hz
      · intro hz
        exact ⟨(p, z), hz, Prod.ext hp rfl⟩
    rw [hQ]
    obtain ⟨ho, hd, _⟩ := leftCutGraph_sections h x y f p
    exact ⟨ho, fun z hz d hd' hp' => hd z hz d hd'.antitone (fun i => (hp' i).le)⟩
  · have hQ : Q = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨⟨p, z'⟩, _, hp⟩ := hz
      exact hr ⟨p, congrArg Prod.fst hp⟩
    simp only [hQ, mem_empty_iff_false, IsEmpty.forall_iff, implies_true, and_self]

-- At elapsed time one the Gaussian mean is the convex combination of the
-- two endpoints, and its variance is bounded below uniformly for T > 2.
private theorem leftCut_gaussian_parameters {n : ℕ} {T : ℝ≥0} (hT : 2 < (T : ℝ))
    (M : ℝ) (x y : Fin (n + 1) → ℝ)
    (hx : ∀ i, |x i| ≤ M) (hy : ∀ i, |y i| ≤ M) :
    (∀ i, |x i + (y i - x i) / T| ≤ M) ∧
      (1 / 2 : ℝ) ≤ (Real.toNNReal (((T : ℝ) - 1) / T) : ℝ) := by
  have hTpos : (0 : ℝ) < T := by linarith
  have ht : (0 : ℝ) ≤ 1 / T := by positivity
  have ht1 : (1 : ℝ) / T ≤ 1 := (div_le_one hTpos).2 (by linarith)
  constructor
  · intro i
    have hxlo := (abs_le.mp (hx i)).1
    have hxhi := (abs_le.mp (hx i)).2
    have hylo := (abs_le.mp (hy i)).1
    have hyhi := (abs_le.mp (hy i)).2
    have hlo : -M ≤ (1 - 1 / T) * x i + (1 / T) * y i := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hxlo),
        mul_nonneg ht (sub_nonneg.mpr hylo)]
    have hhi : (1 - 1 / T) * x i + (1 / T) * y i ≤ M := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hxhi),
        mul_nonneg ht (sub_nonneg.mpr hyhi)]
    have heq : x i + (y i - x i) / T = (1 - 1 / T) * x i + (1 / T) * y i := by ring
    rw [heq]
    apply abs_le.mpr
    exact ⟨hlo, hhi⟩
  · rw [Real.coe_toNNReal _ (div_nonneg (by linarith) hTpos.le)]
    apply (le_div_iff₀ hTpos).2
    linarith

/-- Actual-height section estimate used as an auxiliary to the centered estimate
in Corwin–Hammond Lemma 5.10; the uniform conditional Gaussian small-gap bound
is supplied by Lemma 5.12. Writing the height as `z₀ = a₀ + N₀`, when
`|a₀| ≤ M ≤ M′` the centered event `N₀ ≤ M′` is contained in the actual-height
event `z₀ ≤ M′ + M ≤ 2M′`. Thus monotonicity permits the actual-height cap
`2M′` (and `M′ + M` also suffices), while the paper's `Θ` continues to use the
same centered cutoff `M′`. -/
theorem ch_raw_leftCut_section_pair_bound (n : ℕ)
    (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {T : ℝ} (h : 1 < T) (x y : Fin (n + 1) → ℝ) (f : Interval T → ℝ)
      (a : Fin (n + 1) → ℝ) (v : ℝ≥0), (1 / 2 : ℝ) ≤ v →
      (∀ i, |a i| ≤ M) →
      let raw := fun q : (Fin (n + 1) → Pieces T h.le) × (Fin (n + 1) → ℝ) =>
        (fun i => (q.1 i).val, q.2)
      let G := raw '' leftCutGraph h x y f
      ∀ (r : Fin (n + 1) → C(LeftInterval, ℝ) × C(RightInterval T, ℝ)),
      MeasurableSet G → ∀ i j : Fin (n + 1), i < j →
      cond (Measure.pi fun i => gaussianReal (a i) v) {z | (r, z) ∈ G}
        {z | z i - z j ≤ δ ∧ z 0 ≤ M} ≤ ENNReal.ofReal ε := by
  obtain ⟨η, hη, hsmall⟩ := ch_conditional_gaussian_small_gap n M (1 / 2) ε hM (by norm_num) hε
  refine ⟨η / 2, by linarith, ?_⟩
  intro T h x y f a v hv ha raw G r hG i j hij
  let Q : Set (Fin (n + 1) → ℝ) := {z | (r, z) ∈ G}
  have hQ : MeasurableSet Q := measurable_prodMk_left hG
  obtain ⟨ho, hd⟩ := raw_leftCutGraph_sections h x y f r
  have hb := hsmall a v hv ha Q hQ ho hd i j hij
  apply le_trans (measure_mono ?_) hb.le
  intro z hz
  exact ⟨lt_of_le_of_lt hz.1 (by linarith), hz.2⟩

-- Integrate the section estimate with its acceptance weight; the threshold is
-- uniform in the residual realization.
private theorem raw_leftCut_pair_bound (n : ℕ)
    (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {T : ℝ} (h : 1 < T) (x y : Fin (n + 1) → ℝ) (f : Interval T → ℝ)
      (a : Fin (n + 1) → ℝ) (v : ℝ≥0), (1 / 2 : ℝ) ≤ v →
      (∀ i, |a i| ≤ M) →
      ∀ (μ : Measure (Fin (n + 1) → C(LeftInterval, ℝ) × C(RightInterval T, ℝ)))
        [IsProbabilityMeasure μ],
      let raw := fun q : (Fin (n + 1) → Pieces T h.le) × (Fin (n + 1) → ℝ) =>
        (fun i => (q.1 i).val, q.2)
      let G := raw '' leftCutGraph h x y f
      MeasurableSet G → ∀ i j : Fin (n + 1), i < j →
      cond (μ.prod (Measure.pi fun i => gaussianReal (a i) v)) G
        (Prod.snd ⁻¹' {z | z i - z j ≤ δ ∧ z 0 ≤ M}) ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hsection⟩ := ch_raw_leftCut_section_pair_bound n M ε hM hε
  refine ⟨δ, hδ, ?_⟩
  intro T h x y f a v hv ha μ _ raw G hG i j hij
  let E : Set (Fin (n + 1) → ℝ) := {z | z i - z j ≤ δ ∧ z 0 ≤ M}
  have hE : MeasurableSet E :=
    (measurableSet_le ((measurable_pi_apply i).sub (measurable_pi_apply j)) measurable_const).inter
      (measurableSet_le (measurable_pi_apply 0) measurable_const)
  apply ch_cond_prod_event_le_of_section_cond μ (Measure.pi fun i => gaussianReal (a i) v) hG hE
    ENNReal.ofReal_ne_top
  filter_upwards with r
  have hs := hsection h x y f a v hv ha r hG i j hij
  change cond (Measure.pi fun i => gaussianReal (a i) v)
    {z | (r, z) ∈ G} E ≤ ENNReal.ofReal ε
  exact hs

-- The split observation is measurable by the measurable chord maps used in
-- `left_cut_measurable_floor`, with the product indices reversed.
private theorem leftCut_observation_measurable {n : ℕ} {T : ℝ≥0}
    (h : (1 : ℝ≥0) < T) (x y : Fin (n + 1) → ℝ) :
    Measurable (fun (p : Fin (n + 1) → C(Interval T, ℝ)) =>
      (fun i : Fin (n + 1) => (leftCutPieces h (x i) (y i) (p i.rev)).val,
       fun i : Fin (n + 1) => p i.rev (leftCut (show (1 : ℝ) < T from h).le))) := by
  have h₁ : (1 : ℝ) < T := h
  refine (Measurable.of_eval fun i => ?_).prodMk
    (Measurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i.rev))
  have hz := ContinuousMap.measurable_eval (Y := ℝ) (leftCut (T := T) h₁.le)
  have hl : Measurable (fun p : C(Interval T, ℝ) => brownianBridgePath zero_lt_one
      (x i) (p (leftCut h₁.le)) (ContinuousMap.const NNReal 0)) :=
    (continuous_brownianBridgePath_joint_provider (s := (0 : ℝ)) (t := (1 : ℝ))
      zero_lt_one).measurable.comp ((measurable_const.prodMk hz).prodMk measurable_const)
  have hr : Measurable (fun p : C(Interval T, ℝ) => brownianBridgePath h₁
      (p (leftCut h₁.le)) (y i) (ContinuousMap.const NNReal 0)) :=
    (continuous_brownianBridgePath_joint_provider h₁).measurable.comp
      ((hz.prodMk measurable_const).prodMk measurable_const)
  exact (((measurable_prefixPath h.le).sub hl).prodMk
    ((measurable_bridgeSuffix (T := T) (c := 1)).sub hr)).comp
      (measurable_pi_apply i.rev)

/-- The capped adjacent-gap estimate at the physical left cut in
Corwin–Hammond Lemma 5.10, equations (43)–(44). The strip conditioning retains
the literal wall and the top-height cap uses actual heights. -/
theorem ch_left_cut_capped_small_gaps (n : ℕ) (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {T : ℝ≥0} (hT : 2 < (T : ℝ))
      (x y : Fin (n + 1) → ℝ) (_hx : StrictAnti x) (_hy : StrictAnti y)
      (_hxm : ∀ i, |x i| ≤ M) (_hym : ∀ i, |y i| ≤ M)
      (f : Interval T → ℝ) (g : C(Interval T, ℝ)) (_hfg : ∀ t, f t ≤ g t)
      (_hxg : g ⟨0, le_rfl, T.coe_nonneg⟩ < x (Fin.last n))
      (_hyg : g ⟨T, T.coe_nonneg, le_rfl⟩ < y (Fin.last n)),
      let h : (1 : ℝ≥0) < T := (show (1 : ℝ) < 2 by norm_num).trans hT
      let h₀ : (0 : ℝ) < T := zero_lt_one.trans h
      let μ := Measure.pi fun i : Fin (n + 1) => (brownianBridgeLaw h₀ (x i.rev) (y i.rev)
        standardWienerPathLaw : Measure C(Interval T, ℝ))
      let A := {p : Fin (n + 1) → C(Interval T, ℝ) |
        (∀ t ∈ stripTimes T, StrictMono (fun i => p i t)) ∧ ∀ t ∈ stripTimes T, f t < p 0 t}
      cond μ A {p | p (Fin.last n) (leftCut (show (1 : ℝ) < T from h).le) ≤ M ∧
        ∃ j : Fin n, p j.castSucc.rev (leftCut (show (1 : ℝ) < T from h).le) -
          p j.succ.rev (leftCut (show (1 : ℝ) < T from h).le) ≤ δ} < ENNReal.ofReal ε := by
  classical
  -- Give each possible gap a budget with a strict margin for the union.
  let b : ℝ := ε / (2 * (n + 1 : ℕ))
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨δ, hδ, hpair⟩ := raw_leftCut_pair_bound n M b hM hb
  refine ⟨δ, hδ, ?_⟩
  intro T hT x y hx hy hxm hym f g hfg hxg hyg h h₀ μ A
  -- The accepted split law transfers the literal conditioning to its Borel graph.
  obtain ⟨_, _, _, _, hG, _, hlaw, _⟩ := left_cut_measurable_floor hT x y hx hy f g hfg hxg hyg
  have hparams := leftCut_gaussian_parameters hT M x y hxm hym
  let F := fun (p : Fin (n + 1) → C(Interval T, ℝ)) =>
    (fun i : Fin (n + 1) => (leftCutPieces h (x i) (y i) (p i.rev)).val,
      fun i : Fin (n + 1) => p i.rev (leftCut (show (1 : ℝ) < T from h).le))
  have hF : Measurable F := leftCut_observation_measurable h x y
  let E : Fin n → Set (Fin (n + 1) → ℝ) := fun j =>
    {z | z j.castSucc - z j.succ ≤ δ ∧ z 0 ≤ M}
  have hEm (j : Fin n) : MeasurableSet (E j) :=
    (measurableSet_le ((measurable_pi_apply j.castSucc).sub (measurable_pi_apply j.succ))
      measurable_const).inter
      (measurableSet_le (measurable_pi_apply 0) measurable_const)
  -- Integrate each actual-height pair event, then transport it to paths.
  have hbound (j : Fin n) : cond μ A (F ⁻¹' (Prod.snd ⁻¹' E j)) ≤ ENNReal.ofReal b := by
    rw [← Measure.map_apply hF (measurable_snd (hEm j)), hlaw]
    exact hpair (show (1 : ℝ) < T from h) x y f _ _ hparams.2 hparams.1 _ hG
      j.castSucc j.succ (by simp [Fin.lt_def])
  -- Reverse the bottom-up path indices and take the finite gap union.
  have hsubset : {p : Fin (n + 1) → C(Interval T, ℝ) |
      p (Fin.last n) (leftCut (show (1 : ℝ) < T from h).le) ≤ M ∧
        ∃ j : Fin n, p j.castSucc.rev (leftCut (show (1 : ℝ) < T from h).le) -
          p j.succ.rev (leftCut (show (1 : ℝ) < T from h).le) ≤ δ} ⊆
      ⋃ j : Fin n, F ⁻¹' (Prod.snd ⁻¹' E j) := by
    rintro p ⟨hcap, j, hj⟩
    apply mem_iUnion.mpr
    refine ⟨j, ?_⟩
    simpa [F, E, Fin.rev_zero] using And.intro hj hcap
  calc
    _ ≤ cond μ A (⋃ j : Fin n, F ⁻¹' (Prod.snd ⁻¹' E j)) := measure_mono hsubset
    _ ≤ ∑ j : Fin n, cond μ A (F ⁻¹' (Prod.snd ⁻¹' E j)) := by
      simpa only [tsum_fintype] using measure_iUnion_le (fun j : Fin n => F ⁻¹' (Prod.snd ⁻¹' E j))
    _ ≤ ∑ _j : Fin n, ENNReal.ofReal b := Finset.sum_le_sum (fun j _ => hbound j)
    _ < ENNReal.ofReal ε := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ n)]
      apply (ENNReal.ofReal_lt_ofReal_iff hε).2
      dsimp [b]
      push_cast
      have hn : (0 : ℝ) < n + 1 := by positivity
      have : (n : ℝ) < 2 * (n + 1) := by linarith
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n + 1))).2 (by nlinarith)
/-- Uniform physical top-height cutoff at the left cut, obtained from
`ch_strip_bridge_top_upper_tail` (Corwin–Hammond Lemma 5.9), with the squared
budget used in the Θ argument of Lemma 5.10. -/
theorem ch_left_cut_uniform_top_tail (n : ℕ) (K : ℝ≥0) (M U b : ℝ)
    (hU : 3 ≤ U) (hb : 0 < b) :
    ∃ H : ℝ, M ≤ H ∧ ∀ (T : ℝ≥0) (hT : 3 ≤ (T : ℝ)) (_hTU : (T : ℝ) ≤ U)
      (f : ℝ → ℝ)
      (_hCM : ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc (0 : ℝ) (T : ℝ)) g ∧
        (∀ t ∈ Icc (0 : ℝ) (T : ℝ), f t ≤ g t) ∧
        (∀ v : ℝ → ℝ, ConcaveOn ℝ (Icc (0 : ℝ) (T : ℝ)) v →
          (∀ t ∈ Icc (0 : ℝ) (T : ℝ), f t ≤ v t) → ∀ t ∈ Icc (0 : ℝ) (T : ℝ), g t ≤ v t) ∧
        LipschitzWith K (fun t : Icc (0 : ℝ) T => g t))
      (x y : Fin (n + 1) → ℝ) (_hx : StrictMono x) (_hy : StrictMono y)
      (_hxm : ∀ i, |x i| ≤ M) (_hym : ∀ i, |y i| ≤ M)
      (_hfx : f 0 < x 0) (_hfy : f T < y 0),
      let h₀ : (0 : ℝ) < T := by linarith
      let μ := Measure.pi fun i : Fin (n + 1) => (brownianBridgeLaw h₀ (x i) (y i)
        standardWienerPathLaw : Measure C(Interval T, ℝ))
      let A := {p : Fin (n + 1) → C(Interval T, ℝ) |
        (∀ s ∈ stripTimes T, StrictMono (fun i => p i s)) ∧ ∀ s ∈ stripTimes T, f s < p 0 s}
      cond μ A {p | H < p (Fin.last n) (leftCut (show (1 : ℝ) ≤ T by linarith))} <
        ENNReal.ofReal (b * b) := by
  -- Choose the Gaussian tail parameter before the bridge data.
  obtain ⟨c, hc, htail⟩ := ch_strip_bridge_top_upper_tail n
  have hp : Tendsto (fun r : ℝ => r ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have hn : Tendsto (fun r : ℝ => -c * r ^ 2) atTop atBot :=
    hp.const_mul_atTop_of_neg (by linarith)
  have he : Tendsto (fun r : ℝ => Real.exp (-c * r ^ 2)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hn
  have hev : ∀ᶠ r : ℝ in atTop, Real.exp (-c * r ^ 2) < b * b :=
    he.eventually (Iio_mem_nhds (mul_pos hb hb))
  obtain ⟨R, hRtail, hR⟩ := (hev.and (Filter.eventually_gt_atTop (0 : ℝ))).exists
  -- Replace the duration-dependent threshold by its uniform bound at U.
  let H := M + (K : ℝ) * U + (((n+1 : ℕ) : ℝ) + R) * Real.sqrt U
  have hHM : M ≤ H := by
    dsimp [H]
    have : 0 ≤ (K : ℝ) * U + (((n+1 : ℕ) : ℝ) + R) * Real.sqrt U := by positivity
    linarith
  refine ⟨H, hHM, ?_⟩
  intro T hT hTU f hCM x y hx hy hxm hym hfx hfy h₀ μ A
  let t : Interval T := leftCut (show (1 : ℝ) ≤ T by linarith)
  have hthreshold : M + (K : ℝ) * T + (((n+1 : ℕ) : ℝ) + R) * Real.sqrt T ≤ H := by
    dsimp [H]
    gcongr
  have ht := htail T hT K M R hR f hCM x y hx hy hfx hfy
    ((abs_le.mp (hxm _)).2) ((abs_le.mp (hym _)).2) t (Or.inl rfl)
  -- The larger threshold gives a subevent of the accepted physical tail.
  have hsub : {p : Fin (n + 1) → C(Interval T, ℝ) | H < p (Fin.last n) t} ⊆
      {p | M + (K : ℝ) * T + (((n+1 : ℕ) : ℝ) + R) * Real.sqrt T < p (Fin.last n) t} :=
    fun _ hp => hthreshold.trans_lt hp
  exact (measure_mono hsub).trans_lt (by
    simpa [μ, A, stripTimes] using ht.trans_le (ENNReal.ofReal_le_ofReal hRtail.le))

-- Transport an actual-height tail from the physical law to the same graph law.
private theorem leftCut_product_tail_bound {n : ℕ} {T : ℝ≥0}
    (hT : 2 < (T : ℝ)) (x y : Fin (n + 1) → ℝ) (hx : StrictAnti x) (hy : StrictAnti y)
    (f : Interval T → ℝ) (g : C(Interval T, ℝ)) (hfg : ∀ t, f t ≤ g t)
    (hxg : g ⟨0, le_rfl, T.coe_nonneg⟩ < x (Fin.last n))
    (hyg : g ⟨T, T.coe_nonneg, le_rfl⟩ < y (Fin.last n))
    (H M' : ℝ) (q : ℝ≥0∞) (hH : H < M' + (x 0 + (y 0 - x 0) / T)) :
    let h : (1 : ℝ≥0) < T := (show (1 : ℝ) < 2 by norm_num).trans hT
    let h₀ : (0 : ℝ) < T := zero_lt_one.trans h
    let μ := Measure.pi fun i : Fin (n + 1) => (brownianBridgeLaw h₀ (x i.rev) (y i.rev)
      standardWienerPathLaw : Measure C(Interval T, ℝ))
    let A := {p : Fin (n + 1) → C(Interval T, ℝ) |
      (∀ s ∈ stripTimes T, StrictMono (fun i => p i s)) ∧ ∀ s ∈ stripTimes T, f s < p 0 s}
    let μ₁ := (brownianBridgeLaw zero_lt_one 0 0 standardWienerPathLaw : Measure C(LeftInterval, ℝ))
    let μ₂ := (brownianBridgeLaw (s := (1 : ℝ)) (t := (T : ℝ)) h 0 0
      standardWienerPathLaw : Measure C(RightInterval T, ℝ))
    let ν := (Measure.pi fun _ : Fin (n + 1) => μ₁.prod μ₂).prod
      (Measure.pi fun i => gaussianReal (x i + (y i - x i) / T)
        (Real.toNNReal (((T : ℝ) - 1) / T)))
    let raw := fun p : (Fin (n + 1) → Pieces T (show (1 : ℝ) < T from h).le) ×
        (Fin (n + 1) → ℝ) => (fun i => (p.1 i).val, p.2)
    let G := raw '' leftCutGraph (show (1 : ℝ) < T from h) x y f
    cond μ A {p | H < p (Fin.last n) (leftCut (show (1 : ℝ) < T from h).le)} ≤ q →
    cond ν G (Prod.snd ⁻¹' {z | M' + (x 0 + (y 0 - x 0) / T) < z 0}) ≤ q := by
  intro h h₀ μ A μ₁ μ₂ ν raw G htail
  obtain ⟨_, _, _, _, _, _, hlaw, _⟩ := left_cut_measurable_floor hT x y hx hy f g hfg hxg hyg
  let F := fun (p : Fin (n + 1) → C(Interval T, ℝ)) =>
    (fun i : Fin (n + 1) => (leftCutPieces h (x i) (y i) (p i.rev)).val,
      fun i : Fin (n + 1) => p i.rev (leftCut (show (1 : ℝ) < T from h).le))
  have hF : Measurable F := leftCut_observation_measurable h x y
  have hE : MeasurableSet {z : Fin (n + 1) → ℝ | M' + (x 0 + (y 0 - x 0) / T) < z 0} :=
    measurableSet_lt measurable_const (measurable_pi_apply 0)
  rw [← hlaw, Measure.map_apply hF (measurable_snd hE)]
  apply (measure_mono ?_).trans htail
  intro p hp
  change H < p (Fin.last n) (leftCut (show (1 : ℝ) < T from h).le)
  have hp' : M' + (x 0 + (y 0 - x 0) / T) <
      p (Fin.last n) (leftCut (show (1 : ℝ) < T from h).le) := by
    simpa [F, Fin.rev_zero] using hp
  exact hH.trans hp'

-- The complement of a height tail fits the actual-height section cap.
private theorem leftCut_low_section_bound (n : ℕ) (C b : ℝ) (hC : 0 ≤ C) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {T : ℝ} (h : 1 < T) (x y : Fin (n + 1) → ℝ)
      (f : Interval T → ℝ) (a : Fin (n + 1) → ℝ) (v : ℝ≥0), (1 / 2 : ℝ) ≤ v →
      (∀ i, |a i| ≤ C) →
      let raw := fun q : (Fin (n + 1) → Pieces T h.le) × (Fin (n + 1) → ℝ) =>
        (fun i => (q.1 i).val, q.2)
      let G := raw '' leftCutGraph h x y f
      ∀ (r : Fin (n + 1) → C(LeftInterval, ℝ) × C(RightInterval T, ℝ)),
      MeasurableSet G → ∀ i j : Fin (n + 1), i < j → ∀ L : ℝ, L ≤ C →
      cond (Measure.pi fun i => gaussianReal (a i) v) {z | (r, z) ∈ G}
        ({z | z i - z j ≤ δ} \ {z | L < z 0}) ≤ ENNReal.ofReal b := by
  obtain ⟨δ, hδ, hsection⟩ := ch_raw_leftCut_section_pair_bound n C b hC hb
  refine ⟨δ, hδ, ?_⟩
  intro T h x y f a v hv ha raw G r hG i j hij L hL
  apply (measure_mono ?_).trans (hsection h x y f a v hv ha r hG i j hij)
  intro z hz
  exact ⟨hz.1, (le_of_not_gt hz.2).trans hL⟩

-- Apply the printed A2 bound once and the A1 bound for every adjacent pair.
private theorem theta_pair_union_bound {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {G : Set (Ω × X)} (hG : MeasurableSet G) {T : Set X} (hT : MeasurableSet T)
    (n : ℕ) (E : Fin n → Set X) (hE : ∀ j, MeasurableSet (E j))
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞)
    (htail : cond (μ.prod ν) G (Prod.snd ⁻¹' T) ≤ q * q)
    (hlow : ∀ j, ∀ᵐ ω ∂μ,
      cond ν ((fun z => (ω, z)) ⁻¹' G) (E j \ T) ≤ q) :
    cond (μ.prod ν) G (Prod.snd ⁻¹' (⋃ j, E j)) ≤
      q + ∑ _j : Fin n, 2 * q := by
  let S := {ω | cond ν ((fun z => (ω, z)) ⁻¹' G) T ≤ q}
  have hcompl : cond (μ.prod ν) G (Prod.fst ⁻¹' Sᶜ) ≤ q :=
    ch_theta_compl_bound μ ν hG hT hq0 hqtop htail
  have hpair (j : Fin n) : cond (μ.prod ν) G
      (Prod.fst ⁻¹' S ∩ Prod.snd ⁻¹' E j) ≤ 2 * q :=
    ch_theta_gap_bound μ ν hG (hE j) hT hqtop (hlow j)
  have hsubset : Prod.snd ⁻¹' (⋃ j, E j) ⊆
      Prod.fst ⁻¹' Sᶜ ∪ ⋃ j, (Prod.fst ⁻¹' S ∩ Prod.snd ⁻¹' E j) := by
    intro p hp
    by_cases hs : p.1 ∈ S
    · right
      obtain ⟨j, hj⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨j, hs, hj⟩
    · exact Or.inl hs
  have hunion : cond (μ.prod ν) G (⋃ j, (Prod.fst ⁻¹' S ∩ Prod.snd ⁻¹' E j)) ≤
      ∑ _j : Fin n, 2 * q := by
    calc
      _ ≤ ∑ j : Fin n, cond (μ.prod ν) G (Prod.fst ⁻¹' S ∩ Prod.snd ⁻¹' E j) := by
        simpa only [tsum_fintype] using
          (measure_iUnion_le (fun j : Fin n => Prod.fst ⁻¹' S ∩ Prod.snd ⁻¹' E j))
      _ ≤ _ := Finset.sum_le_sum fun j _ => hpair j
  calc
    _ ≤ cond (μ.prod ν) G (Prod.fst ⁻¹' Sᶜ ∪ ⋃ j, (Prod.fst ⁻¹' S ∩ Prod.snd ⁻¹' E j)) :=
      measure_mono hsubset
    _ ≤ cond (μ.prod ν) G (Prod.fst ⁻¹' Sᶜ) +
        cond (μ.prod ν) G (⋃ j, (Prod.fst ⁻¹' S ∩ Prod.snd ⁻¹' E j)) := measure_union_le _ _
    _ ≤ q + ∑ _j : Fin n, 2 * q := add_le_add hcompl hunion

/-- The physical left-cut argument in Corwin–Hammond Lemma 5.10, equation (44).
The observation r records the left and right chord-subtracted pieces of each row.
The event Θ consists of observations whose conditional section probability of
z₀ > M′ + a₀ under the Gaussian midpoint law is at most b. Here M′ is the
centered cutoff, and the endpoints and duration determine the mean a₀.
The term A₁ is the conditioned probability on Θ of the union of adjacent
gap events zⱼ − zⱼ₊₁ ≤ δ. The term A₂ is the conditioned probability of Θᶜ,
counted once. The global conditioned probability of z₀ > M′ + a₀ bounds
b A₂ from above and is itself at most b², as in the page 38 estimate.
The observation pushforward and event preimage identities are Lean
derivations transferring the probabilities under the original
strip-conditioned bridge law. -/
theorem ch_strip_left_cut_small_gaps_theta (n : ℕ) (K : ℝ≥0) (M U ε : ℝ)
    (hM : 0 ≤ M) (hU : 3 ≤ U) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (T : ℝ≥0) (hT : 3 ≤ (T : ℝ)) (_hTU : (T : ℝ) ≤ U)
      (f : ℝ → ℝ)
      (_hCM : ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc (0 : ℝ) (T : ℝ)) g ∧
        (∀ t ∈ Icc (0 : ℝ) (T : ℝ), f t ≤ g t) ∧
        (∀ v : ℝ → ℝ, ConcaveOn ℝ (Icc (0 : ℝ) (T : ℝ)) v →
          (∀ t ∈ Icc (0 : ℝ) (T : ℝ), f t ≤ v t) → ∀ t ∈ Icc (0 : ℝ) (T : ℝ), g t ≤ v t) ∧
        LipschitzWith K (fun t : Icc (0 : ℝ) T => g t))
      (x y : Fin (n + 1) → ℝ) (_hx : StrictMono x) (_hy : StrictMono y)
      (_hxm : ∀ i, |x i| ≤ M) (_hym : ∀ i, |y i| ≤ M)
      (_hfx : f 0 < x 0) (_hfy : f T < y 0)
      (t : Icc (0 : ℝ) T), (_ht : t.val = 1) →
      let h₀ : (0 : ℝ) < T := by linarith
      let μ := Measure.pi fun i : Fin (n + 1) => (brownianBridgeLaw h₀ (x i) (y i)
        standardWienerPathLaw : Measure C(Interval T, ℝ))
      let A := {p : Fin (n + 1) → C(Interval T, ℝ) |
        (∀ s ∈ stripTimes T, StrictMono (fun i => p i s)) ∧ ∀ s ∈ stripTimes T, f s < p 0 s}
      ENNReal.ofReal (1 - ε) < cond μ A {p | ∀ j : Fin n,
        δ < p j.castSucc.rev t - p j.succ.rev t} := by
  classical
  -- Reserve a strict margin for A2 and all adjacent-pair contributions to A1.
  let e : ℝ := min ε (1 / 2)
  have he : 0 < e := lt_min hε (by norm_num)
  have heε : e ≤ ε := min_le_left _ _
  have he1 : e ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let b : ℝ := e / (2 * (2 * n + 1))
  have hb : 0 < b := by dsimp [b]; positivity
  have hbudget : (2 * (n : ℝ) + 1) * b < e := by
    dsimp [b]
    have hp : (0 : ℝ) < 2 * (2 * n + 1) := by positivity
    rw [← mul_div_assoc, div_lt_iff₀ hp]
    nlinarith
  obtain ⟨H, hHM, htail⟩ := ch_left_cut_uniform_top_tail n K M U b hU hb
  -- The centered cutoff exceeds the physical cutoff even at the smallest mean.
  let M' := H + M + 1
  let C := M' + M
  have hMC : M ≤ C := by dsimp [C, M']; linarith
  obtain ⟨δ, hδ, hlow⟩ := leftCut_low_section_bound n C b (hM.trans hMC) hb
  refine ⟨δ, hδ, ?_⟩
  intro T hT hTU f hCM x y hx hy hxm hym hfx hfy t ht h₀ μ A
  have hT2 : (2 : ℝ) < T := by linarith
  let h : (1 : ℝ≥0) < T := (show (1 : ℝ) < 2 by norm_num).trans hT2
  have htcut : t = leftCut (show (1 : ℝ) < T from h).le := Subtype.ext ht
  let xt := fun i : Fin (n + 1) => x i.rev
  let yt := fun i : Fin (n + 1) => y i.rev
  have hxt : StrictAnti xt := by
    apply Fin.strictAnti_iff_succ_lt.mpr
    apply (adjacent_order_iff_reversed_strictMono n xt).mpr
    simpa [xt] using hx
  have hyt : StrictAnti yt := by
    apply Fin.strictAnti_iff_succ_lt.mpr
    apply (adjacent_order_iff_reversed_strictMono n yt).mpr
    simpa [yt] using hy
  obtain ⟨g, hg, hfg, hleast, hLip⟩ := hCM
  obtain ⟨hg0, hgT⟩ := ch_leastConcaveMajorant_endpoints h₀ f g hg hfg hleast
  let Gwall : C(Interval T, ℝ) := ⟨fun s => g s, hLip.continuous⟩
  have hfg' : ∀ s : Interval T, f s ≤ Gwall s := fun s => hfg s s.property
  have hxg : Gwall ⟨0, le_rfl, T.coe_nonneg⟩ < xt (Fin.last n) := by
    simpa [Gwall, xt, hg0] using hfx
  have hyg : Gwall ⟨T, T.coe_nonneg, le_rfl⟩ < yt (Fin.last n) := by
    simpa [Gwall, yt, hgT] using hfy
  -- The literal wall-conditioned law has this Borel graph representation.
  obtain ⟨_, hpos, _, _, hG, _, hlaw, _⟩ :=
    left_cut_measurable_floor hT2 xt yt hxt hyt (fun s => f s) Gwall hfg' hxg hyg
  have hparams := leftCut_gaussian_parameters hT2 M xt yt (fun i => hxm i.rev) (fun i => hym i.rev)
  let a := fun i : Fin (n + 1) => xt i + (yt i - xt i) / T
  let v := Real.toNNReal (((T : ℝ) - 1) / T)
  let μ₁ := (brownianBridgeLaw zero_lt_one 0 0 standardWienerPathLaw : Measure C(LeftInterval, ℝ))
  let μ₂ := (brownianBridgeLaw (s := (1 : ℝ)) (t := (T : ℝ)) h 0 0
    standardWienerPathLaw : Measure C(RightInterval T, ℝ))
  let μr := Measure.pi fun _ : Fin (n + 1) => μ₁.prod μ₂
  let ν := Measure.pi fun i : Fin (n + 1) => gaussianReal (a i) v
  let raw := fun q : (Fin (n + 1) → Pieces T (show (1 : ℝ) < T from h).le) × (Fin (n + 1) → ℝ) =>
    (fun i => (q.1 i).val, q.2)
  let G := raw '' leftCutGraph (show (1 : ℝ) < T from h) xt yt (fun s => f s)
  let F := fun (p : Fin (n + 1) → C(Interval T, ℝ)) =>
    (fun i : Fin (n + 1) => (leftCutPieces h (xt i) (yt i) (p i.rev)).val,
      fun i : Fin (n + 1) => p i.rev (leftCut (show (1 : ℝ) < T from h).le))
  have hF : Measurable F := leftCut_observation_measurable h xt yt
  let Q : Set (Fin (n + 1) → ℝ) := {z | M' + a 0 < z 0}
  have hQ : MeasurableSet Q := measurableSet_lt measurable_const (measurable_pi_apply 0)
  have hH : H < M' + a 0 := by
    have ha := (abs_le.mp (hparams.1 0)).1
    dsimp [M', a] at *
    linarith
  have hphysical := htail T hT hTU f ⟨g, hg, hfg, hleast, hLip⟩ x y hx hy hxm hym hfx hfy
  -- Pull the residual-height tail back to physical time and use the top tail.
  have hprod : cond (μr.prod ν) G (Prod.snd ⁻¹' Q) ≤ ENNReal.ofReal b * ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_mul hb.le]
    apply leftCut_product_tail_bound hT2 xt yt hxt hyt (fun s => f s) Gwall hfg' hxg hyg H M'
      (ENNReal.ofReal (b * b)) hH
    simpa [xt, yt, μ, A] using hphysical.le
  let E : Fin n → Set (Fin (n + 1) → ℝ) := fun j => {z | z j.castSucc - z j.succ ≤ δ}
  have hE (j : Fin n) : MeasurableSet (E j) :=
    measurableSet_le ((measurable_pi_apply j.castSucc).sub (measurable_pi_apply j.succ))
      measurable_const
  have hsections (j : Fin n) : ∀ᵐ r ∂μr,
      cond ν ((fun z => (r, z)) ⁻¹' G) (E j \ Q) ≤ ENNReal.ofReal b := by
    filter_upwards with r
    apply hlow (show (1 : ℝ) < T from h) xt yt (fun s => f s) a v hparams.2
      (fun i => (hparams.1 i).trans hMC) r hG j.castSucc j.succ (by simp [Fin.lt_def])
    dsimp [C, Q]
    have ha := (abs_le.mp (hparams.1 0)).2
    linarith
  -- A2 is bounded once, while A1 is the finite union over the same Θ.
  have hunion := theta_pair_union_bound μr ν hG hQ n E hE
    (ne_of_gt (ENNReal.ofReal_pos.mpr hb)) ENNReal.ofReal_ne_top hprod hsections
  let B : Set (Fin (n + 1) → C(Interval T, ℝ)) := {p | ∃ j : Fin n,
    p j.castSucc.rev t - p j.succ.rev t ≤ δ}
  have hBm : MeasurableSet B := by
    have : B = ⋃ j : Fin n, {p : Fin (n + 1) → C(Interval T, ℝ) |
        p j.castSucc.rev t - p j.succ.rev t ≤ δ} := by ext p; simp [B]
    rw [this]
    exact MeasurableSet.iUnion fun j => measurableSet_le
      (((ContinuousMap.measurable_eval t).comp (measurable_pi_apply j.castSucc.rev)).sub
        ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply j.succ.rev))) measurable_const
  have hpre : B = F ⁻¹' (Prod.snd ⁻¹' (⋃ j, E j)) := by
    ext p
    simp [B, F, E, htcut]
  have hlaw' : (cond μ A).map F = cond (μr.prod ν) G := by
    simpa [μ, A, F, xt, yt, μr, μ₁, μ₂, ν, a, v, G, raw] using hlaw
  -- Transport the pair union back to paths and use the strict budget.
  have hbad : cond μ A B < ENNReal.ofReal e := by
    rw [hpre, ← Measure.map_apply hF (measurable_snd (MeasurableSet.iUnion hE)), hlaw']
    apply lt_of_le_of_lt hunion
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ n),
      ← ENNReal.ofReal_add hb.le (by positivity)]
    apply (ENNReal.ofReal_lt_ofReal_iff he).2
    nlinarith [hbudget]
  let : IsProbabilityMeasure (cond μ A) := cond_isProbabilityMeasure (ne_of_gt (by simpa [μ, A, xt,
    yt] using hpos))
  -- Positivity makes the conditioned law a probability, so complement the bad event.
  have hgood : {p : Fin (n + 1) → C(Interval T, ℝ) | ∀ j : Fin n,
      δ < p j.castSucc.rev t - p j.succ.rev t} = Bᶜ := by
    ext p; simp only [mem_ofPred_eq, mem_compl_iff, B, not_exists, not_le]
  apply lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (show 1 - ε ≤ 1 - e by linarith))
  rw [hgood, measure_compl hBm (measure_ne_top _ _), measure_univ,
    ENNReal.ofReal_sub 1 he.le, ENNReal.ofReal_one]
  have he1' : ENNReal.ofReal e ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal he1
  exact (ENNReal.cancel_of_ne (ne_top_of_le_ne_top ENNReal.one_ne_top
    tsub_le_self)).tsub_lt_tsub_left_of_le he1' hbad

end PathLaws.DL
