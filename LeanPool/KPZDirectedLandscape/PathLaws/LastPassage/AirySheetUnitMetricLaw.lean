/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetCompactLimitAttainment
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetMeasurableComposition
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetCornerGapTransfer
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetDisjointRowLaw
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetDisjointJointLimit
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetLimitDiagonalGap
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetPrelimitWindowMass
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetQuadrangleLimit
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetRoundedRowAspect
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetSliceStrictGap

/-! # Airy sheet unit metric law -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace PathLaws.DL

local notation "Sheet" => C(ℝ × ℝ, ℝ)

/-- The square-window equalities and global upper bound identify the parent
with the measurable composition, using `airySheetMeasurableComposition_eq_of_maximizers`
and `airySheetCompactComposition_attains` (DOV Proposition 9.2). -/
theorem airySheet_parent_eq_measurableComposition_of_windows
    (q : Sheet × (Sheet × Sheet))
    (hupper : ∀ x y w : ℝ, q.2.1 (x, w) + q.2.2 (w, y) ≤ q.1 (x, y))
    (hwindow : ∀ m : ℕ, ∃ R : ℝ, ∃ hR : 0 ≤ R,
      ∀ p ∈ Set.Icc (-(m : ℝ)) m ×ˢ Set.Icc (-(m : ℝ)) m,
        q.1 p = airySheetCompactComposition R hR q.2.1 q.2.2 p) :
    q.1 = airySheetMeasurableComposition q.2 ∧
      ∀ x y : ℝ, ∃ w : ℝ, q.1 (x, y) = q.2.1 (x, w) + q.2.2 (w, y) ∧
        ∀ v : ℝ, q.2.1 (x, v) + q.2.2 (v, y) ≤ q.1 (x, y) := by
  -- The window witness works uniformly on each endpoint square.
  have hmax : ∀ m : ℕ, ∃ N : ℕ, ∀ p ∈ airySheetEndpointSquare m,
      ∃ w ∈ Set.Icc (-(N : ℝ)) (N : ℝ),
        ∀ v : ℝ, q.2.1 (p.1, v) + q.2.2 (v, p.2) ≤
          q.2.1 (p.1, w) + q.2.2 (w, p.2) := by
    intro m
    obtain ⟨R, hR, heq⟩ := hwindow m
    obtain ⟨N, hN⟩ := exists_nat_gt R
    refine ⟨N, ?_⟩
    intro p hp
    obtain ⟨w, hw, hwval, _⟩ := airySheetCompactComposition_attains R hR q.2.1 q.2.2 p
    have hp' : p ∈ Set.Icc (-(m : ℝ)) m ×ˢ Set.Icc (-(m : ℝ)) m :=
      ⟨abs_le.mp hp.1, abs_le.mp hp.2⟩
    have hvalue := (heq p hp').trans hwval
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · linarith [hw.1]
    · linarith [hw.2]
    · intro v
      rw [← hvalue]
      exact hupper p.1 p.2 v
  -- Each point lies in a square and its compact maximizer attains the parent.
  have hattain : ∀ x y : ℝ, ∃ w : ℝ,
      q.1 (x, y) = q.2.1 (x, w) + q.2.2 (w, y) ∧
        ∀ v : ℝ, q.2.1 (x, v) + q.2.2 (v, y) ≤ q.1 (x, y) := by
    intro x y
    obtain ⟨m, hm⟩ := exists_nat_gt (max |x| |y|)
    have hp : (x, y) ∈ Set.Icc (-(m : ℝ)) m ×ˢ Set.Icc (-(m : ℝ)) m :=
      ⟨abs_le.mp ((le_max_left _ _).trans hm.le),
        abs_le.mp ((le_max_right _ _).trans hm.le)⟩
    obtain ⟨R, hR, heq⟩ := hwindow m
    obtain ⟨w, _, hw, _⟩ := airySheetCompactComposition_attains R hR q.2.1 q.2.2 (x, y)
    exact ⟨w, (heq (x, y) hp).trans hw, hupper x y⟩
  refine ⟨?_, hattain⟩
  ext ⟨x, y⟩
  obtain ⟨w, hw, hbound⟩ := hattain x y
  rw [hw]
  exact (airySheetMeasurableComposition_eq_of_maximizers q.2 hmax (x, y) w
    (fun v => by rw [← hw]; exact hbound v)).symm

/-- The compact-limit hypotheses identify the output law and give attained
composition and all square-window identities on the same joint event, by
`airySheet_limit_upper_ae` and `airySheet_limit_compact_window_ae`
(DOV Proposition 9.2). -/
theorem airySheet_output_law_of_compact_limits
    (Qn : ℕ → ProbabilityMeasure (Sheet × (Sheet × Sheet)))
    (T : ProbabilityMeasure (Sheet × (Sheet × Sheet)))
    (Q : ProbabilityMeasure (Sheet × Sheet)) (σ : ProbabilityMeasure Sheet)
    (hlim : Tendsto Qn atTop (𝓝 T))
    (hchild : T.map Prod.snd = Q) (hparent : T.map Prod.fst = σ)
    (hupper : ∀ x y w : ℚ, ∀ᶠ n in atTop,
      (Qn n : Measure (Sheet × (Sheet × Sheet)))
        {q | q.2.1 (x, w) + q.2.2 (w, y) ≤ q.1 (x, y)} = 1)
    (hwindow : ∀ m : ℕ, ∀ η : ℝ, 0 < η → ∃ R : ℝ, ∃ hR : 0 ≤ R,
      ∀ᶠ n in atTop, 1 - ENNReal.ofReal η ≤
        (Qn n : Measure (Sheet × (Sheet × Sheet)))
          {q | ∀ p ∈ Set.Icc (-(m : ℝ)) m ×ˢ Set.Icc (-(m : ℝ)) m,
            q.1 p = airySheetCompactComposition R hR q.2.1 q.2.2 p}) :
    Q.map airySheetMeasurableComposition = σ ∧
      ∀ᵐ q ∂(T : Measure (Sheet × (Sheet × Sheet))),
        q.1 = airySheetMeasurableComposition q.2 ∧
        (∀ m : ℕ, ∃ R : ℝ, ∃ hR : 0 ≤ R,
          ∀ p ∈ Set.Icc (-(m : ℝ)) m ×ˢ Set.Icc (-(m : ℝ)) m,
            q.1 p = airySheetCompactComposition R hR q.2.1 q.2.2 p) ∧
        ∀ x y : ℝ, ∃ w : ℝ, q.1 (x, y) = q.2.1 (x, w) + q.2.2 (w, y) ∧
          ∀ v : ℝ, q.2.1 (x, v) + q.2.2 (v, y) ≤ q.1 (x, y) := by
  -- Preserve all deterministic square windows on one conull event.
  have hw : ∀ᵐ q ∂(T : Measure (Sheet × (Sheet × Sheet))), ∀ m : ℕ,
      ∃ R : ℝ, ∃ hR : 0 ≤ R,
        ∀ p ∈ Set.Icc (-(m : ℝ)) m ×ˢ Set.Icc (-(m : ℝ)) m,
          q.1 p = airySheetCompactComposition R hR q.2.1 q.2.2 p := by
    apply ae_all_iff.mpr
    intro m
    exact airySheet_limit_compact_window_ae Qn T hlim _ (hwindow m)
  have hresult : ∀ᵐ q ∂(T : Measure (Sheet × (Sheet × Sheet))),
      q.1 = airySheetMeasurableComposition q.2 ∧
      ∀ x y : ℝ, ∃ w : ℝ, q.1 (x, y) = q.2.1 (x, w) + q.2.2 (w, y) ∧
        ∀ v : ℝ, q.2.1 (x, v) + q.2.2 (v, y) ≤ q.1 (x, y) := by
    filter_upwards [airySheet_limit_upper_ae Qn T hlim hupper, hw] with q hu hq
    exact airySheet_parent_eq_measurableComposition_of_windows q hu hq
  refine ⟨?_, ?_⟩
  -- Equal random fields have equal pushforward laws.
  · apply ProbabilityMeasure.toMeasure_injective
    have hc := congrArg ProbabilityMeasure.toMeasure hchild
    have hp := congrArg ProbabilityMeasure.toMeasure hparent
    simp only [ProbabilityMeasure.toMeasure_map] at hc hp ⊢
    rw [← hc, Measure.map_map measurable_airySheetMeasurableComposition measurable_snd, ← hp]
    exact Measure.map_congr (hresult.mono (fun _ h => h.1.symm))
  · filter_upwards [hresult, hw] with q hq hqw
    exact ⟨hq.1, hqw, hq.2⟩

private noncomputable def brownianSheetTriple {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (a b : ℕ) (ω : Ω) : Sheet × (Sheet × Sheet) :=
  let f : RowProfiles (a + (b + 1)) := fun i => B (-(i.val : ℤ)) ω
  (preliminaryAirySheet f, (finiteCompactLeftField f, finiteCompactRightField f))

private theorem probabilityMap_comp {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (P : ProbabilityMeasure α)
    {f : α → β} {g : β → γ} (hf : AEMeasurable f P.toMeasure) (hg : Measurable g) :
    (P.map f).map g = P.map (g ∘ f) :=
  ProbabilityMeasure.toMeasure_injective (hg.aemeasurable.map_map_of_aemeasurable hf)

private theorem measurable_scaleField_of_pos (c : ℝ) (hc : 0 < c) :
    Measurable (scaleField c) :=
  (continuous_scaleField_positive.comp (continuous_id.prodMk
    (continuous_const : Continuous (fun _ : Sheet => (⟨c, hc⟩ : {r : ℝ // 0 < r}))))).measurable

private theorem brownianSheetTriple_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ j, IsTwoSidedBrownianReal (B j) P.toMeasure) (a b : ℕ) :
    AEMeasurable (brownianSheetTriple B a b) P.toMeasure := by
  -- Read the parent and both affine row blocks from the same Brownian environment.
  unfold brownianSheetTriple finiteCompactLeftField finiteCompactRightField
  dsimp only
  apply AEMeasurable.prodMk
  · exact continuous_preliminaryAirySheet.measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun i => (hB (-(i.val : ℤ))).aemeasurable_and_zero_provider.1)
  · apply AEMeasurable.prodMk
    all_goals
      apply (measurable_scaleField_of_pos _ (by positivity)).comp_aemeasurable
      apply continuous_preliminaryAirySheet.measurable.comp_aemeasurable
      apply AEMeasurable.of_eval
      intro i
      exact (continuous_brownianAffinePath _ _ _).measurable.comp_aemeasurable
        ((hB _).aemeasurable_and_zero_provider.1)

private theorem brownianSheetTriple_joint_subseq {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ j, IsTwoSidedBrownianReal (B j) P.toMeasure)
    (hind : iIndepFun B P.toMeasure) (σ : ProbabilityMeasure Sheet)
    (hfull : TendstoInDistribution
      (fun n ω => preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω))
      atTop id (fun _ => P.toMeasure) σ.toMeasure)
    (a b : ℕ → ℕ) (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hθ : Tendsto (fun n => (⟨(a n + 1 : ℝ) / (a n + b n + 2), by positivity⟩ :
      {c : ℝ // 0 < c})) atTop (𝓝 ⟨θ, hθ₀⟩))
    (hρ : Tendsto (fun n => (⟨(b n + 1 : ℝ) / (a n + b n + 2), by positivity⟩ :
      {c : ℝ // 0 < c})) atTop (𝓝 ⟨1 - θ, sub_pos.mpr hθ₁⟩)) :
    ∃ T : ProbabilityMeasure (Sheet × (Sheet × Sheet)), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => P.map (brownianSheetTriple B (a (φ n)) (b (φ n)))) atTop (𝓝 T) ∧
      T.map Prod.snd = (σ.map (scaleField θ)).prod (σ.map (scaleField (1 - θ))) ∧
      T.map Prod.fst = σ := by
  -- Independence of the disjoint blocks identifies the child projection.
  obtain ⟨U, φ, hφ, hlim, hchildren, hparent⟩ :=
    disjoint_row_parent_joint_subseq P σ B hB hind id hfull a b ha hb
      ⟨θ, hθ₀⟩ ⟨1 - θ, sub_pos.mpr hθ₁⟩ hθ hρ
  -- Swap the parent and child-pair coordinates for the compact-limit argument.
  let swap : (Sheet × Sheet) × Sheet → Sheet × (Sheet × Sheet) := Prod.swap
  have hswap : Continuous swap := continuous_swap
  have hmeas (n : ℕ) : AEMeasurable
      (fun ω => (brownianSheetTriple B (a n) (b n) ω).swap) P.toMeasure :=
    continuous_swap.measurable.comp_aemeasurable (brownianSheetTriple_aemeasurable P B hB _ _)
  change Tendsto (fun n => P.map (fun ω =>
    (brownianSheetTriple B (a (φ n)) (b (φ n)) ω).swap)) atTop (𝓝 U) at hlim
  refine ⟨U.map swap, φ, hφ, ?_, ?_, ?_⟩
  · apply (U.tendsto_map_of_tendsto_of_continuous _ hlim hswap).congr'
    exact Eventually.of_forall fun n => probabilityMap_comp P (hmeas (φ n)) hswap.measurable
  · exact (probabilityMap_comp U hswap.measurable.aemeasurable measurable_snd).trans hchildren
  · have hid : σ.map id = σ :=
      ProbabilityMeasure.toMeasure_injective Measure.map_id
    exact (probabilityMap_comp U hswap.measurable.aemeasurable measurable_fst).trans
      (hparent.trans hid)

private theorem brownianSheetTriple_diagonal_gap_mass
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ j, IsTwoSidedBrownianReal (B j) P.toMeasure)
    (hind : iIndepFun B P.toMeasure)
    (a b : ℕ → ℕ) (ha : Tendsto a atTop atTop)
    (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hθ : Tendsto (fun n => (a n + 1 : ℝ) / (a n + b n + 2)) atTop (𝓝 θ))
    (x : ℤ) (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ M : ℕ, ∀ᶠ n in atTop,
      1 - ENNReal.ofReal η ≤
        ((P.map (brownianSheetTriple B (a n) (b n))).map Prod.snd : Measure (Sheet × Sheet))
          (airySheetDiagonalGap (x : ℝ) R M 1) := by
  obtain ⟨K, c, L, _, hc, hL, hgap⟩ := brownian_diagonal_field_strict_gap_good_set
  -- Choose the gap radius from the Brownian tail before fixing the exterior window.
  have ht : Tendsto (fun m : ℝ => K * Real.exp (-c * m ^ ((3 : ℝ) / 2))) atTop (𝓝 0) := by
    have hp := tendsto_rpow_atTop (show (0 : ℝ) < 3 / 2 by norm_num)
    have he := Real.tendsto_exp_atBot.comp (hp.const_mul_atTop_of_neg (neg_neg_of_pos hc))
    simpa only [mul_zero, Function.comp_apply] using he.const_mul K
  obtain ⟨m, hmtail, hm⟩ := ((ht.eventually_lt_const hη).and (eventually_ge_atTop (1 : ℝ))).exists
  let R := L * (m + 1) ^ 2 + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  refine ⟨R, hR, fun M => ?_⟩
  -- Physical admissibility is eventual on each bounded seam window.
  have hx : (x : ℝ) ∈ Set.Icc (-|(x : ℝ)|) |(x : ℝ)| := abs_le.mp le_rfl
  filter_upwards [eventually_finiteCompact_window_admissible a b ha θ hθ₀ hθ₁ hθ
    |(x : ℝ)| M] with n hadm
  obtain ⟨G, hG, htail, hgood⟩ := hgap (a n) (b n) P.toMeasure B hB hind (x : ℝ) m hm
  let F := Prod.snd ∘ brownianSheetTriple B (a n) (b n)
  let D := airySheetDiagonalGap (x : ℝ) R M 1
  have hsub : G ⊆ F ⁻¹' D := by
    intro ω hω w hw hfar
    have hphysical := hadm _ hx _ hx w hw
    have hstrict : L * (m + 1) ^ 2 < |w - (x : ℝ)| := by dsimp [R] at hfar; linarith
    have htime (v : ℝ) : 2 * (a n + b n + 2 : ℝ) ^ (-(1 : ℝ) / 3) * v =
        2 * v * (a n + b n + 2 : ℝ) ^ (-(1 : ℝ) / 3) := by ring
    -- Enlarging the strict radius permits a closed exterior guard with margin one.
    have hgap₂ := hgood ω hω w (by simpa only [htime] using hphysical.1)
      (by simpa only [htime] using hphysical.2) hstrict
    simp only [zero_sub] at hgap₂
    change (F ω).1 (x, w) + (F ω).2 (w, x) + 2 ≤ (F ω).1 (x, x) + (F ω).2 (x, x) at hgap₂
    change (F ω).1 (x, w) + (F ω).2 (w, x) + 1 ≤
      (F ω).1 (x, x) + (F ω).2 (x, x)
    linarith only [hgap₂]
  -- Push the mass of the null-measurable good set to the closed gap event.
  have htail' : P.toMeasure Gᶜ ≤ ENNReal.ofReal η := by
    have h := ENNReal.ofReal_le_ofReal (htail.trans hmtail.le)
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using h
  have hmass : 1 - ENNReal.ofReal η ≤ P.toMeasure G := by
    rw [← compl_compl G, measure_compl₀ hG.compl (measure_ne_top _ _), measure_univ]
    exact tsub_le_tsub_left htail' _
  have htriple := brownianSheetTriple_aemeasurable P B hB (a n) (b n)
  rw [probabilityMap_comp P htriple measurable_snd,
    ProbabilityMeasure.map_apply' P (measurable_snd.comp_aemeasurable htriple)
      (airySheetDiagonalGap_isClosed _ _ _ _).measurableSet]
  exact hmass.trans (measure_mono hsub)

private theorem brownian_preliminary_limit_quadrangle {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ j, IsTwoSidedBrownianReal (B j) P.toMeasure) (σ : ProbabilityMeasure Sheet)
    (hlim : Tendsto (fun n : ℕ => P.map (fun ω =>
      preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω))) atTop (𝓝 σ)) :
    ∀ᵐ s ∂(σ : Measure Sheet), ∀ x x' y y' : ℝ, x ≤ x' → y ≤ y' →
      s (x, y') + s (x', y) ≤ s (x, y) + s (x', y') := by
  -- Express the preliminary laws as maps of the actual row-profile laws.
  let rows (n : ℕ) (ω : Ω) (i : Fin (n + 1)) := B (-(i.val : ℤ)) ω
  let rowLaw (n : ℕ) := P.map (rows n)
  have hrows (n : ℕ) : AEMeasurable (rows n) P.toMeasure :=
    AEMeasurable.of_eval fun i => (hB (-(i.val : ℤ))).aemeasurable_and_zero_provider.1
  exact preliminaryAirySheet_limit_quadrangle rowLaw (fun n => n) strictMono_id
    (fun n => P.map (preliminaryAirySheet ∘ rows n))
    (fun n => (continuous_preliminaryAirySheet.measurable.aemeasurable.map_map_of_aemeasurable
      (hrows n)).symm)
    σ hlim

private theorem scaleField_quadrangle_ae (σ : ProbabilityMeasure Sheet)
    (hquad : ∀ᵐ s ∂(σ : Measure Sheet), ∀ x x' y y' : ℝ, x ≤ x' → y ≤ y' →
      s (x, y') + s (x', y) ≤ s (x, y) + s (x', y'))
    (c : ℝ) (hc : 0 < c) :
    ∀ᵐ s ∂(σ.map (scaleField c) : Measure Sheet), ∀ x x' y y' : ℝ, x ≤ x' → y ≤ y' →
      s (x, y') + s (x', y) ≤ s (x, y) + s (x', y') := by
  let E : Set Sheet := {s | ∀ x x' y y' : ℝ, x ≤ x' → y ≤ y' →
    s (x, y') + s (x', y) ≤ s (x, y) + s (x', y')}
  have hE : IsClosed E := by
    -- Each ordered quadrangle comparison is a closed evaluation inequality.
    rw [show E = ⋂ x : ℝ, ⋂ x' : ℝ, ⋂ y : ℝ, ⋂ y' : ℝ, ⋂ (_ : x ≤ x'), ⋂ (_ : y ≤ y'),
      {s : Sheet | s (x, y') + s (x', y) ≤ s (x, y) + s (x', y')} by
        ext s
        simp only [E, mem_ofPred_eq, mem_iInter]]
    iterate 6 (apply isClosed_iInter; intro)
    exact isClosed_le ((continuous_eval_const _).add (continuous_eval_const _))
      ((continuous_eval_const _).add (continuous_eval_const _))
  exact (ae_map_iff (measurable_scaleField_of_pos c hc).aemeasurable hE.measurableSet).2 <| by
    filter_upwards [hquad] with s hs x x' y y' hx hy
    -- Positive rescaling preserves the coordinate order and the value comparison.
    have hscale : 0 ≤ c ^ (-(2 : ℝ) / 3) := Real.rpow_nonneg hc.le _
    have h := hs _ _ _ _ (mul_le_mul_of_nonneg_right hx hscale)
      (mul_le_mul_of_nonneg_right hy hscale)
    simpa only [scaleField, ContinuousMap.smul_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, smul_eq_mul, mul_add] using
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hc.le ((1 : ℝ) / 3))

private theorem airySheet_joint_eq_map_composition
    (T : ProbabilityMeasure (Sheet × (Sheet × Sheet))) (Q : ProbabilityMeasure (Sheet × Sheet))
    (hchild : T.map Prod.snd = Q)
    (hcomp : ∀ᵐ q ∂(T : Measure (Sheet × (Sheet × Sheet))),
      q.1 = airySheetMeasurableComposition q.2) :
    (T : Measure (Sheet × (Sheet × Sheet))) =
      (Q : Measure (Sheet × Sheet)).map (fun q => (airySheetMeasurableComposition q, q)) := by
  -- The parent is determined by the child pair on the joint conull event.
  have hc := congrArg ProbabilityMeasure.toMeasure hchild
  have hm : Measurable (fun q : Sheet × Sheet => (airySheetMeasurableComposition q, q)) :=
    measurable_airySheetMeasurableComposition.prodMk measurable_id
  rw [← hc, ProbabilityMeasure.toMeasure_map,
    Measure.map_map hm measurable_snd]
  exact Measure.map_id.symm.trans (Measure.map_congr (hcomp.mono fun q hq => Prod.ext hq rfl))

private theorem sheetSeamMaximizers_localized_on_compact
    (q : Sheet × Sheet)
    (hA : ∀ x x' y y' : ℝ, x ≤ x' → y ≤ y' →
      q.1 (x, y') + q.1 (x', y) ≤ q.1 (x, y) + q.1 (x', y'))
    (hB : ∀ x x' y y' : ℝ, x ≤ x' → y ≤ y' →
      q.2 (x, y') + q.2 (x', y) ≤ q.2 (x, y) + q.2 (x', y'))
    (hgap : ∀ x : ℤ, ∃ R : ℝ, 0 ≤ R ∧ ∀ w : ℝ, R ≤ |w - (x : ℝ)| →
      q.1 (x, w) + q.2 (w, x) + 1 ≤ q.1 (x, x) + q.2 (x, x))
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p ∈ K, sheetSeamMaximizers q.1 q.2 p ⊆ Set.Icc (-R) R := by
  -- One integer square contains the compact endpoint set.
  obtain ⟨M, _, hM⟩ := (hK.image continuous_fst).isBounded.exists_pos_norm_le
  obtain ⟨N, _, hN⟩ := (hK.image continuous_snd).isBounded.exists_pos_norm_le
  obtain ⟨k, hk⟩ := exists_nat_gt (max M N)
  obtain ⟨Rl, hRl, hl⟩ := hgap (-(k : ℤ))
  obtain ⟨Rr, _, hr⟩ := hgap (k : ℤ)
  simp only [Int.cast_neg, Int.cast_natCast] at hl hr
  -- Enlarge the two diagonal radii to one seam window for the entire square.
  let R := (k : ℝ) + max Rl Rr
  have hR : (k : ℝ) ≤ R := le_add_of_nonneg_right (hRl.trans (le_max_left _ _))
  have hleft (w : ℝ) (hw : w < -R) :
      q.1 (-(k : ℝ), w) + q.2 (w, -(k : ℝ)) + 1 ≤
        q.1 (-(k : ℝ), -(k : ℝ)) + q.2 (-(k : ℝ), -(k : ℝ)) := by
    apply hl
    rw [abs_of_nonpos (show w - -(k : ℝ) ≤ 0 by linarith only [hw, hR])]
    dsimp [R] at hw
    linarith only [hw, le_max_left Rl Rr]
  have hright (w : ℝ) (hw : R < w) :
      q.1 (k, w) + q.2 (w, k) + 1 ≤ q.1 (k, k) + q.2 (k, k) := by
    apply hr
    rw [abs_of_nonneg (show 0 ≤ w - (k : ℝ) by linarith only [hw, hR])]
    dsimp [R] at hw
    linarith only [hw, le_max_right Rl Rr]
  refine ⟨R, (Nat.cast_nonneg k).trans hR, fun p hp => ?_⟩
  have hx : p.1 ∈ Set.Icc (-(k : ℝ)) k :=
    abs_le.mp ((hM _ ⟨p, hp, rfl⟩).trans ((le_max_left _ _).trans hk.le))
  have hy : p.2 ∈ Set.Icc (-(k : ℝ)) k :=
    abs_le.mp ((hN _ ⟨p, hp, rfl⟩).trans ((le_max_right _ _).trans hk.le))
  -- The quadrangle comparisons carry the corner gaps to each endpoint pair.
  exact sheetSeamMaximizers_subset_Icc_of_corner_gap q.1 q.2 hA hB k R 1 hR one_pos
    hleft hright p.1 p.2 hx hy

/-- DOV Proposition 9.2 at unit total duration. The finite corner-tightness
argument identifies the composition law and yields attainment on compact
windows. Lean's auxiliary diagonal-gap transfer confines all limiting
maximizers uniformly on compact endpoint sets, so each maximizing set is
compact. The quadrangle argument from DOV Lemma 9.1 then orders both extrema,
as described after the proof of the proposition. -/
theorem airySheet_unit_metric_law {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ j, IsTwoSidedBrownianReal (B j) P.toMeasure) (hind : iIndepFun B P.toMeasure)
    (σ : ProbabilityMeasure Sheet)
    (hlim : Tendsto (fun n : ℕ => P.map (fun ω =>
      preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω))) atTop (𝓝 σ))
    (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    let Q := (σ.map (scaleField θ)).prod (σ.map (scaleField (1 - θ)))
    Q.map airySheetMeasurableComposition = σ ∧
      ∀ᵐ q ∂(Q : Measure (Sheet × Sheet)),
        (∀ m : ℕ, ∃ R : ℝ, ∃ hR : 0 ≤ R,
          ∀ p ∈ Set.Icc (-(m : ℝ)) m ×ˢ Set.Icc (-(m : ℝ)) m,
            airySheetMeasurableComposition q p = airySheetCompactComposition R hR q.1 q.2 p) ∧
        (∀ x y : ℝ, ∃ w : ℝ,
          airySheetMeasurableComposition q (x, y) = q.1 (x, w) + q.2 (w, y) ∧
          ∀ v : ℝ, q.1 (x, v) + q.2 (v, y) ≤ airySheetMeasurableComposition q (x, y)) ∧
        (∀ K : Set (ℝ × ℝ), IsCompact K → ∃ R : ℝ, 0 ≤ R ∧
          ∀ p ∈ K, sheetSeamMaximizers q.1 q.2 p ⊆ Set.Icc (-R) R) ∧
        (∀ p, IsCompact (sheetSeamMaximizers q.1 q.2 p) ∧
          (sheetSeamMaximizers q.1 q.2 p).Nonempty) ∧
        ∃ left right : ℝ × ℝ → ℝ, Monotone left ∧ Monotone right ∧
          ∀ p, IsLeast (sheetSeamMaximizers q.1 q.2 p) (left p) ∧
            IsGreatest (sheetSeamMaximizers q.1 q.2 p) (right p) := by
  -- Round the two durations and extract a joint limit in the common environment.
  obtain ⟨a, b, _, _, ha, hb, hθ, hρ⟩ := roundedRowAspect_positiveClocks θ hθ₀ hθ₁
  have hclock := continuous_subtype_val.continuousAt.tendsto.comp hθ
  have hfull : TendstoInDistribution
      (fun n ω => preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω))
      atTop id (fun _ => P.toMeasure) σ.toMeasure := by
    refine ⟨fun n => continuous_preliminaryAirySheet.measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun i => (hB (-(i.val : ℤ))).aemeasurable_and_zero_provider.1),
      aemeasurable_id, ?_⟩
    have hid : σ.map id = σ := ProbabilityMeasure.toMeasure_injective Measure.map_id
    change Tendsto _ atTop (𝓝 (σ.map id))
    rwa [hid]
  obtain ⟨T, φ, hφ, hT, hchild, hparent⟩ :=
    brownianSheetTriple_joint_subseq P B hB hind σ hfull a b ha hb θ hθ₀ hθ₁ hθ hρ
  let Q := (σ.map (scaleField θ)).prod (σ.map (scaleField (1 - θ)))
  let Qn (n : ℕ) := P.map (brownianSheetTriple B (a (φ n)) (b (φ n)))
  change T.map Prod.snd = Q at hchild
  -- The same prelimit parent dominates each fixed seam, and window equality has high mass.
  have hupper (x y w : ℚ) : ∀ᶠ n in atTop, (Qn n : Measure (Sheet × (Sheet × Sheet)))
      {q | q.2.1 (x, w) + q.2.2 (w, y) ≤ q.1 (x, y)} = 1 := by
    filter_upwards [hφ.tendsto_atTop.eventually
      (airySheet_prelimit_upper P B hB a b ha θ hθ₀ hθ₁ hclock x y w)] with n hn
    simp only [zero_sub] at hn
    exact hn
  have hwindow (m : ℕ) (η : ℝ) (hη : 0 < η) : ∃ R : ℝ, ∃ hR : 0 ≤ R,
      ∀ᶠ n in atTop, 1 - ENNReal.ofReal η ≤
        (Qn n : Measure (Sheet × (Sheet × Sheet)))
          {q | ∀ p ∈ Set.Icc (-(m : ℝ)) m ×ˢ Set.Icc (-(m : ℝ)) m,
            q.1 p = airySheetCompactComposition R hR q.2.1 q.2.2 p} := by
    obtain ⟨R, hR, hmass⟩ := airySheet_prelimit_window_mass P B hB hind a b ha θ hθ₀ hθ₁ hclock m η
      hη
    refine ⟨R, hR, ?_⟩
    filter_upwards [hφ.tendsto_atTop.eventually hmass] with n hn
    simp only [zero_sub] at hn
    exact hn
  -- Identify the output law before deriving confinement and extrema.
  obtain ⟨hlaw, hcomp⟩ := airySheet_output_law_of_compact_limits Qn T Q σ
    hT hchild hparent hupper hwindow
  change Q.map airySheetMeasurableComposition = σ ∧ _
  refine ⟨hlaw, ?_⟩
  -- Transport the joint window identities and attained values to the child pair.
  have hgraph := airySheet_joint_eq_map_composition T Q hchild (hcomp.mono fun _ h => h.1)
  rw [hgraph] at hcomp
  have hpair := ae_of_ae_map
    (measurable_airySheetMeasurableComposition.prodMk measurable_id).aemeasurable
    (hcomp.mono fun _ h => h.2)
  -- The auxiliary diagonal gaps pass through the same subsequence's child projection.
  have hchildlim : Tendsto (fun n => (Qn n).map Prod.snd) atTop (𝓝 Q) := by
    rw [← hchild]
    exact T.tendsto_map_of_tendsto_of_continuous Qn hT continuous_snd
  have hgap := airySheet_limit_diagonal_gap_ae _ Q hchildlim (by
    intro x η hη
    obtain ⟨R, hR, hmass⟩ :=
      brownianSheetTriple_diagonal_gap_mass P B hB hind a b ha θ hθ₀ hθ₁ hclock x η hη
    exact ⟨R, hR, fun M => hφ.tendsto_atTop.eventually (hmass M)⟩)
  -- Both marginals inherit the quadrangle inequalities under positive scaling.
  have hquad := brownian_preliminary_limit_quadrangle P B hB σ hlim
  have hqA := scaleField_quadrangle_ae σ hquad θ hθ₀
  have hqB := scaleField_quadrangle_ae σ hquad (1 - θ) (sub_pos.mpr hθ₁)
  have hfst : (Q : Measure (Sheet × Sheet)).map Prod.fst = (σ.map (scaleField θ)).toMeasure := by
    change Measure.map Prod.fst (Measure.prod _ _) = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : (Q : Measure (Sheet × Sheet)).map Prod.snd = (σ.map (scaleField (1 - θ))).toMeasure
    := by
    change Measure.map Prod.snd (Measure.prod _ _) = _
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  rw [← hfst] at hqA
  rw [← hsnd] at hqB
  filter_upwards [hpair, hgap, ae_of_ae_map measurable_fst.aemeasurable hqA,
    ae_of_ae_map measurable_snd.aemeasurable hqB] with q hq hg hA hB'
  have hlocal := sheetSeamMaximizers_localized_on_compact q hA hB' hg
  -- Each seam argmax is closed and confined, and the attained value gives a member.
  have hc (p : ℝ × ℝ) : IsCompact (sheetSeamMaximizers q.1 q.2 p) := by
    obtain ⟨R, _, hR⟩ := hlocal {p} isCompact_singleton
    exact IsCompact.of_isClosed_subset isCompact_Icc (isClosed_sheetSeamMaximizers q.1 q.2 p)
      (hR p (mem_singleton p))
  have hn (p : ℝ × ℝ) : (sheetSeamMaximizers q.1 q.2 p).Nonempty := by
    obtain ⟨w, hw, hbound⟩ := hq.2 p.1 p.2
    exact ⟨w, fun v => (hbound v).trans_eq hw⟩
  -- Use the quadrangle argument for the least and greatest maximizers.
  exact ⟨hq.1, hq.2, hlocal, fun p => ⟨hc p, hn p⟩,
    exists_monotone_sheetSeam_extremes q.1 q.2 hA hB' hc hn⟩

end PathLaws.DL
