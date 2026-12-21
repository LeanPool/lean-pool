/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryActualClockLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetUniquenessFromCouplings
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryFiniteCDF
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryFredholmZeroCount
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryFredholmGapMixing
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryTopRowCylinderMixing
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.FiniteLowerRectangleWeakLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryOrderedGridTimeSymmetries
public import Mathlib.Data.Finset.Pi

/-! # Airy actual top row law -/

@[expose] public section

open Filter MeasureTheory
open PathLaws.BrownianBridgeGibbs
open scoped Topology

namespace PathLaws.DL

/-- The actual limiting top row has no atom at any fixed clock. This transfers
`detrended_clock_subseq_coordinate_atomless` through the literal padded melon
path limit. -/
theorem airy_actualTopRow_coordinate_atomless
    (Q : ℕ → ProbabilityMeasure LineEnsemble)
    (hpad : ∀ n, (Q n : Measure LineEnsemble) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
    (P : ProbabilityMeasure LineEnsemble) (hQ : Tendsto Q atTop (𝓝 P))
    (s u : ℝ) : (P : Measure LineEnsemble) {L | L 0 s + s^2 = u} = 0 := by
  let e : LineEnsemble → ℕ → ℝ := fun L i => L i s + s^2
  have he : Continuous e := continuous_pi fun i =>
    ((continuous_eval_const s).comp (continuous_apply i)).add continuous_const
  have hm (n : ℕ) : (Q n).map e = detrendedPaddedClockLaw s n := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, hpad, Measure.map_map]
    · change Measure.map _ _ = Measure.map _ _
      congr 1
      funext f i
      simp only [Function.comp_def, e]
      split <;> simp_all
    · exact he.measurable
    · exact Measurable.of_eval fun i => by split <;> fun_prop
  have hc : Tendsto (fun n => detrendedPaddedClockLaw s (id n)) atTop
      (𝓝 (P.map e)) := by
    simpa only [id_eq, ← hm, Function.comp_def] using
      ((ProbabilityMeasure.continuous_map he).continuousAt.tendsto.comp hQ)
  have ha := detrended_clock_subseq_coordinate_atomless s (P.map e) id
    (strictMono_id) hc 0 u
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply he.measurable] at ha
  · exact ha
  · exact measurableSet_singleton u |>.preimage (measurable_pi_apply 0)

/-- Finite upper rectangles are continuity sets for the actual top-row law,
by `airy_actualTopRow_coordinate_atomless`. Consequently their probabilities
converge along the padded melon laws. -/
theorem airy_actualTopRow_rectangle_tendsto
    (Q : ℕ → ProbabilityMeasure LineEnsemble)
    (hpad : ∀ n, (Q n : Measure LineEnsemble) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
    (P : ProbabilityMeasure LineEnsemble) (hQ : Tendsto Q atTop (𝓝 P))
    {k : ℕ} (t b : Fin k → ℝ) :
    Tendsto (fun n => (Q n : Measure LineEnsemble).real
      {L | ∀ i, L 0 (t i) + (t i)^2 ≤ b i}) atTop
      (𝓝 ((P : Measure LineEnsemble).real
        {L | ∀ i, L 0 (t i) + (t i)^2 ≤ b i})) := by
  let e : LineEnsemble → Fin k → ℝ := fun L i => L 0 (t i) + (t i)^2
  let R : Set (Fin k → ℝ) := Set.pi Set.univ fun i => Set.Iic (b i)
  have he : Continuous e := continuous_pi fun i =>
    ((continuous_eval_const (t i)).comp (continuous_apply 0)).add continuous_const
  have hR : MeasurableSet R := MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Iic
  -- Weak convergence passes through the finite evaluation map; coordinate
  -- atomlessness supplies the continuity-corner hypothesis.
  have hm := (ProbabilityMeasure.continuous_map he).continuousAt.tendsto.comp hQ
  have hatom (i : Fin k) : (P.map e : Measure (Fin k → ℝ))
      {v : Fin k → ℝ | v i = b i} = 0 := by
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply he.measurable (measurableSet_eq_fun (measurable_pi_apply _)
        measurable_const)]
    exact airy_actualTopRow_coordinate_atomless Q hpad P hQ (t i) (b i)
  have hrect := PathLaws.tendsto_lower_rectangle_of_tendsto hm b hatom
  have hl := (ENNReal.continuousAt_toReal (measure_ne_top (↑(P.map e)) R)).tendsto.comp
    hrect
  have hp (M : ProbabilityMeasure LineEnsemble) :
      (M.map e : Measure _).real R = (M : Measure LineEnsemble).real
        {L | ∀ i, L 0 (t i) + (t i)^2 ≤ b i} := by
    rw [measureReal_def, ProbabilityMeasure.toMeasure_map, Measure.map_apply he.measurable hR,
      ← measureReal_def]
    congr 1
    ext L
    simp [e, R, Pi.le_def]
  have hl' := hl.congr' (Eventually.of_forall fun n => hp (Q n))
  rw [← hp P]
  exact hl'


open Classical in
/-- The actual top-row rectangle is the zero atom of the same count law and
Fredholm PGF supplied by `tendsto_rescaledBrownianMelonLaw_finite_cdf`. -/
theorem airy_actualTopRow_zero_count
    (Q : ℕ → ProbabilityMeasure LineEnsemble)
    (hpad : ∀ n, (Q n : Measure LineEnsemble) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
    (P : ProbabilityMeasure LineEnsemble) (hQ : Tendsto Q atTop (𝓝 P))
    {k : ℕ} (t b : Fin k → ℝ) (ht : StrictMono t) :
    let e : Fin k × Fin 1 ≃ Fin (k * 1) := finProdFinEquiv
    let X := Fin k × ℝ
    let μ : Measure X := Measure.count.prod volume
    let K (z : Fin (k * 1) → ℝ) (x x' : X) :=
      physicalAirySpectralKernel (t x'.1-t x.1)
        (x.2+(t x.1)^2) (x'.2+(t x'.1)^2) *
          (1 - ∏ j : Fin 1, if b x'.1 - (t x'.1)^2 < x'.2 then
            z (e (x'.1, j)) else 1)
    ∃ q : (Fin (k * 1) → ℕ) → ℝ, (∀ c, 0 ≤ q c) ∧ Summable q ∧
      (∑' c, q c = 1) ∧
      (P : Measure LineEnsemble).real {L | ∀ i, L 0 (t i) + (t i)^2 ≤ b i} =
        q (fun _ => 0) ∧
      ∀ z : Fin (k * 1) → ℝ, (∀ a, 0 < z a) → (∀ a, z a ≤ 1) →
        (∀ m, Integrable (fun v : Fin m → X => (Matrix.of fun i j => K z (v i) (v j)).det)
          (Measure.pi fun _ => μ)) ∧
        (∑' c, q c * ∏ a, z a ^ c a) =
          ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
            ∫ v : Fin m → X, (Matrix.of fun i j => K z (v i) (v j)).det ∂(Measure.pi fun _ => μ)
              := by
  intro e X μ K
  -- Use the finite CDF and retain its count law and generating function.
  obtain ⟨q, hq, hs, h1, hc, hp⟩ :=
    tendsto_rescaledBrownianMelonLaw_finite_cdf t ht (fun _ _ => 0)
      (fun i _ => b i - (t i)^2)
  refine ⟨q, hq, hs, h1, ?_, hp⟩
  -- The rank-zero orthant contains only the zero vector.
  have horth : (∑ c ∈ Finset.pi Finset.univ
      (fun _ : Fin (k * 1) => Finset.Iic (0 : ℕ)),
        q (fun a => c a (Finset.mem_univ a))) = q (fun _ => 0) := by
    have hz : Finset.Iic (0 : ℕ) = {0} := by ext x; simp
    rw [hz, Finset.pi_const_singleton, Finset.sum_singleton]
  rw [horth] at hc
  -- Pull the rectangle back through the literal padding and reindex its clocks.
  have hevent (n : ℕ) :
      (Q n : Measure LineEnsemble).real {L | ∀ i, L 0 (t i) + (t i)^2 ≤ b i} =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.real
        {f | ∀ a : Fin (k*1), f ⟨0, Nat.succ_pos n⟩ (t (e.symm a).1) ≤
          b (e.symm a).1 - (t (e.symm a).1)^2} := by
    have hm : Measurable (fun (f : Fin (n + 1) → C(ℝ, ℝ)) i =>
        if h : i < n + 1 then f ⟨i, h⟩ else 0) := by
      apply Measurable.of_eval
      intro i
      split <;> fun_prop
    have hS : MeasurableSet {L : LineEnsemble | ∀ i, L 0 (t i) + (t i)^2 ≤ b i} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le
        ((((continuous_eval_const (t i)).comp (continuous_apply 0)).add
          continuous_const).measurable) measurable_const
    apply congrArg ENNReal.toReal
    calc
      _ = ((rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
          (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0)) _ := congrArg (fun μ : Measure
            LineEnsemble => μ _) (hpad n)
      _ = _ := by
            refine (Measure.map_apply (μ := (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ :
              ℕ+)).toMeasure) hm hS).trans ?_
            congr 1
            ext f
            simp only [Set.mem_ofPred_eq]
            constructor
            · intro h a
              apply (le_sub_iff_add_le).2
              convert h (e.symm a).1 using 1; simp
            · intro h i
              have hi := h (e (i, 0))
              convert (le_sub_iff_add_le).1 hi using 1 <;> simp
  -- Uniqueness of the two limits identifies the actual rectangle probability.
  have hc' : Tendsto (fun n => (Q n : Measure LineEnsemble).real
      {L | ∀ i, L 0 (t i) + (t i)^2 ≤ b i}) atTop (𝓝 (q (fun _ => 0))) := by
    convert hc using 1
    funext n
    rw [hevent n]
    simp only [dite_eq_left (fun _ => Nat.succ_pos n)]
    rfl
  exact tendsto_nhds_unique (airy_actualTopRow_rectangle_tendsto Q hpad P hQ t b) hc'
open Classical in
/-- The constant-vector specialization of `airy_actualTopRow_zero_count`
expresses the count generating function in terms of the total count. -/
theorem airy_actualTopRow_scalar_pgf (Q : ℕ → ProbabilityMeasure LineEnsemble)
    (hpad : ∀ n, (Q n : Measure LineEnsemble) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
    (P : ProbabilityMeasure LineEnsemble) (hQ : Tendsto Q atTop (𝓝 P))
    {k : ℕ} (t b : Fin k → ℝ) (ht : StrictMono t) :
    let X := Fin k × ℝ
    let μ : Measure X := Measure.count.prod volume
    ∃ q : (Fin (k * 1) → ℕ) → ℝ, (∀ c, 0 ≤ q c) ∧ Summable q ∧
      (∑' c, q c = 1) ∧
      (P : Measure LineEnsemble).real {L | ∀ i, L 0 (t i) + (t i)^2 ≤ b i} = q (fun _ => 0) ∧
      ∀ z : ℝ, 0 < z → z ≤ 1 →
        (∀ m, Integrable (fun v : Fin m → X => (Matrix.of fun i j =>
          physicalAirySpectralKernel (t (v j).1-t (v i).1)
            ((v i).2+(t (v i).1)^2) ((v j).2+(t (v j).1)^2) *
              (1 - if b (v j).1 - (t (v j).1)^2 < (v j).2 then z else 1)).det)
          (Measure.pi fun _ => μ)) ∧
        (∑' c, q c * z ^ (∑ i, c i)) =
          ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
            ∫ v : Fin m → X, (Matrix.of fun i j =>
              physicalAirySpectralKernel (t (v j).1-t (v i).1)
                ((v i).2+(t (v i).1)^2) ((v j).2+(t (v j).1)^2) *
                  (1 - if b (v j).1 - (t (v j).1)^2 < (v j).2 then z else 1)).det
              ∂(Measure.pi fun _ => μ) := by
  intro X μ
  obtain ⟨q, hq, hs, h1, hc, hp⟩ := airy_actualTopRow_zero_count Q hpad P hQ t b ht
  refine ⟨q, hq, hs, h1, hc, ?_⟩
  intro z hz hz1
  -- The constant vector turns the product of powers into a power of the sum.
  have h := hp (fun _ => z) (fun _ => hz) (fun _ => hz1)
  simpa only [Finset.prod_pow_eq_pow_sum, Fin.prod_univ_one] using h


open Classical in
/-- Labelwise translations preserve counting times Lebesgue measure. This is
the unit-slope coordinate change of `affine_count_product_integral`. -/
theorem measurePreserving_labelHeightTranslation {k : ℕ} (d : Fin k → ℝ) :
    MeasurePreserving (fun x : Fin k × ℝ => (x.1, x.2 + d x.1))
      (Measure.count.prod volume) (Measure.count.prod volume) := by
  exact (MeasurePreserving.id (Measure.count : Measure (Fin k))).skew_product
    (by fun_prop) (Eventually.of_forall fun i => map_add_right_eq_self volume (d i))

open Classical in
/-- The upper CDF of the actual detrended top curve is the physical gap
series. The kernel is the Airy kernel of Bulk Definition 2.3 and equation (3);
identifying its CDF on the actual limit is a Lean derivation from the count PGF
and `fredholm_zero_count_of_pgf`. -/
theorem airy_actualTopRow_upper_cdf
    (Q : ℕ → ProbabilityMeasure LineEnsemble)
    (hpad : ∀ n, (Q n : Measure LineEnsemble) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
    (P : ProbabilityMeasure LineEnsemble) (hQ : Tendsto Q atTop (𝓝 P))
    {k : ℕ} (t b : Fin k → ℝ) (ht : StrictMono t) (a : ℝ) (ha : ∀ i, a ≤ b i) :
    (P.map airySheetActualTopRow : Measure C(ℝ, ℝ)).real {f | ∀ i, f (t i) ≤ b i} =
      physicalAiryGapSeries t b a := by
  let X := Fin k × ℝ
  let μ : Measure X := Measure.count.prod volume
  let μa : Measure X := Measure.count.prod (volume.restrict (Set.Ioi a))
  let A : Set X := {x | b x.1 < x.2}
  let B : Set X := Set.univ ×ˢ Set.Ioi a
  let K₀ (x y : X) := physicalAirySpectralKernel (t y.1 - t x.1) x.2 y.2
  let K := physicalAiryGapKernel t (fun _ => a)
  have hA : MeasurableSet A :=
    measurableSet_lt ((measurable_of_finite b).comp measurable_fst) measurable_snd
  have hB : MeasurableSet B := MeasurableSet.univ.prod measurableSet_Ioi
  have hAB : A ⊆ B := fun x hx => ⟨Set.mem_univ _, (ha x.1).trans_lt hx⟩
  obtain ⟨q, hq, hs, _, hrectangle, hp⟩ := airy_actualTopRow_scalar_pgf Q hpad P hQ t b ht
  let D (z : ℝ) (m : ℕ) (v : Fin m → X) :=
    (Matrix.of fun i j => K₀ (v i) (v j) * A.indicator (fun _ => 1 - z) (v j)).det
  -- Outside the product half-line, an inactive coordinate gives a zero column.
  have hrestrict (m : ℕ) :
      Measure.pi (fun _ : Fin m => μa) =
        (Measure.pi fun _ : Fin m => μ).restrict (Set.univ.pi fun _ => B) := by
    rw [Measure.restrict_pi_pi]
    have hb : μa = μ.restrict B := by
      dsimp only [μa, μ, B]
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    simp_rw [hb]
  have hcut (z : ℝ) (m : ℕ) :
      (∫ v, D z m v ∂(Measure.pi fun _ => μ)) =
      ∫ v : Fin m → X, (Matrix.of fun i j =>
        K (v i) (v j) * A.indicator (fun _ => 1 - z) (v j)).det
        ∂(Measure.pi fun _ => μa) := by
    rw [hrestrict, ← integral_indicator (MeasurableSet.univ_pi fun _ => hB)]
    apply integral_congr_ae
    filter_upwards [] with v
    by_cases hv : v ∈ Set.univ.pi (fun _ => B)
    · rw [Set.indicator_of_mem hv]
      apply congrArg Matrix.det
      ext i j
      have hi : a < (v i).2 := (hv i (Set.mem_univ i)).2
      have hj : a < (v j).2 := (hv j (Set.mem_univ j)).2
      simp only [K, K₀, Matrix.of_apply, physicalAiryGapKernel, hi, hj, and_self, ite_true]
    · rw [Set.indicator_of_notMem hv]
      obtain ⟨j, hj⟩ : ∃ j, v j ∉ B := by
        simpa only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] using hv
      apply Matrix.det_eq_zero_of_column_eq_zero j
      intro i
      simp only [Matrix.of_apply, Set.indicator_of_notMem (fun hj' => hj (hAB hj')), mul_zero]
  have hpgf (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
      (∑' c, q c * z ^ (∑ i, c i)) =
        ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
          ∫ v : Fin m → X, (Matrix.of fun i j =>
            K (v i) (v j) * A.indicator (fun _ => 1 - z) (v j)).det
            ∂(Measure.pi fun _ => μa) := by
    rw [(hp z hz hz1).2]
    congr 1
    funext m
    rw [← hcut z m]
    congr 1
    have hmask (x : X) : A.indicator (fun _ => 1 - z) x =
        1 - (if b x.1 < x.2 then z else 1) := by
      by_cases hx : b x.1 < x.2 <;> simp [A, hx]
    have hcoef := parabolic_count_coefficient (d := k) (r := 1) (m := m) t
      (fun i _ => b i - (t i)^2) (fun _ => z)
    simp only [Fin.prod_univ_one] at hcoef
    simp only [sub_add_cancel] at hcoef
    dsimp only [D, K₀]
    simpa only [hmask, μ] using hcoef
  -- Use the shared finite-clock envelope on the baseline, and zero off it.
  obtain ⟨δ, hδ, _, hgap, _⟩ := exists_airy_clock_gap t (fun _ : Fin 0 => 0)
  let c := δ / 4
  have hc : 0 < c := by dsimp [c]; linarith
  obtain ⟨C, hC, hentry⟩ := physicalAirySpectralKernel_shared_bound hc
    (show 2*c < δ by dsimp [c]; linarith)
  let w := fun x : X => Real.exp (-c*x.2)
  have hwpos (x : X) : 0 < w x := Real.exp_pos _
  have hwm : Measurable w := by dsimp [w]; fun_prop
  have hhalf : IntegrableOn (fun x : ℝ => Real.exp (-c*x)^2) (Set.Ioi a) := by
    convert integrableOn_exp_mul_Ioi (show -2*c < 0 by linarith) a using 1
    ext x
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hw : Integrable (fun x => w x ^ 2) μa := by
    simpa only [μa, w, one_mul] using
      (integrable_const (μ := (Measure.count : Measure (Fin k))) (1 : ℝ)).mul_prod hhalf
  have hbound (x y : X) : |K x y| ≤ C * w x * w y := by
    by_cases hxy : a < x.2 ∧ a < y.2
    · simpa only [K, physicalAiryGapKernel, ite_eq_left hxy, w] using hentry _ _ _ (hgap x.1 y.1)
    · simp only [K, physicalAiryGapKernel, ite_eq_right hxy, abs_zero]
      exact mul_nonneg (mul_nonneg hC (hwpos x).le) (hwpos y).le
  -- At zero, both masks select heights above b and the baseline guard is redundant.
  have hzero := fredholm_zero_count_of_pgf μa A hA K
    (measurable_physicalAiryGapKernel t _) w hwpos hwm hw C hC hbound q hq hs hpgf
  have hseries : q (fun _ => 0) = physicalAiryGapSeries t b a := by
    rw [hzero, physicalAiryGapSeries]
    congr 1
    funext m
    congr 1
    apply integral_congr_ae
    filter_upwards [] with v
    apply congrArg Matrix.det
    ext i j
    change (if v i ∈ A ∧ v j ∈ A then K (v i) (v j) else 0) =
      physicalAiryGapKernel t b (v i) (v j)
    split
    · rename_i hij
      have hi : a < (v i).2 := (hAB hij.1).2
      have hj : a < (v j).2 := (hAB hij.2).2
      simp only [K, physicalAiryGapKernel, ite_eq_left (show b (v i).1 < (v i).2 ∧
        b (v j).1 < (v j).2 from hij), ite_eq_left (And.intro hi hj)]
    · rename_i hij
      simp only [physicalAiryGapKernel, ite_eq_right (show ¬(b (v i).1 < (v i).2 ∧
        b (v j).1 < (v j).2) from hij)]
  -- Pull the closed cylinder back through the actual top-row map.
  have hset : MeasurableSet {f : C(ℝ, ℝ) | ∀ i, f (t i) ≤ b i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le (ContinuousMap.measurable_eval _) measurable_const
  rw [measureReal_def, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply measurable_airySheet_actualTopRow hset, ← measureReal_def]
  exact hrectangle.trans hseries


open Classical in
/-- The actual detrended top-row law is stationary under all real shifts and
ergodic under both unit shifts, as used in DOV `P:uniq-sheet`, which cites
Prähofer–Spohn (5.15) for these properties. The
finite-dimensional step uses `stationary_ergodic_of_upper_cdf`. -/
theorem airy_actualTopRow_stationary_ergodic
    (Q : ℕ → ProbabilityMeasure LineEnsemble)
    (hpad : ∀ n, (Q n : Measure LineEnsemble) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
    (P : ProbabilityMeasure LineEnsemble) (hQ : Tendsto Q atTop (𝓝 P)) :
    let μ : Measure C(ℝ, ℝ) := (P.map airySheetActualTopRow).toMeasure
    (∀ s : ℝ, MeasurePreserving (ErgodicTheory.curveTimeShift s) μ μ) ∧
      Ergodic (ErgodicTheory.curveTimeShift 1) μ ∧
      Ergodic (ErgodicTheory.curveTimeShift (-1)) μ := by
  intro μ
  have : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (P.map airySheetActualTopRow).toMeasure)
  apply stationary_ergodic_of_upper_cdf μ
  · intro n t b ht s
    -- A lower bound for the finite set of thresholds works for both cylinders.
    obtain ⟨a, ha⟩ := (Set.finite_range b).bddBelow
    have hb (i : Fin n) : a ≤ b i := ha (Set.mem_range_self i)
    have hts : StrictMono (fun i => t i + s) := fun _ _ hij => add_lt_add_of_lt_of_le (ht hij)
      le_rfl
    have heq : μ.real {f | ∀ i, f (t i + s) ≤ b i} =
        μ.real {f | ∀ i, f (t i) ≤ b i} := calc
      _ = physicalAiryGapSeries (fun i => t i + s) b a :=
        airy_actualTopRow_upper_cdf Q hpad P hQ _ b hts a hb
      _ = physicalAiryGapSeries t b a := physicalAiryGapSeries_shift t b a s
      _ = _ := (airy_actualTopRow_upper_cdf Q hpad P hQ t b ht a hb).symm
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top μ _)).mp heq
  · intro n m t b u g ht hu
    obtain ⟨a, ha⟩ := ((Set.finite_range b).union (Set.finite_range g)).bddBelow
    have hb (i : Fin n) : a ≤ b i := ha (Or.inl (Set.mem_range_self i))
    have hg (j : Fin m) : a ≤ g j := ha (Or.inr (Set.mem_range_self j))
    have hab (i : Fin (n+m)) : a ≤ Fin.append b g i := by
      refine Fin.addCases ?_ ?_ i
      · simpa only [Fin.append_left] using hb
      · simpa only [Fin.append_right] using hg
    -- The two increasing blocks form an increasing tuple once all cross gaps are positive.
    have hsep : ∀ᶠ r : ℕ in atTop, ∀ i j, t i < u j + (r : ℝ) := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      obtain ⟨N, hN⟩ := exists_nat_gt (t i - u j)
      filter_upwards [eventually_ge_atTop N] with r hr
      have hcast : (N : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
      linarith
    have horder : ∀ᶠ r : ℕ in atTop, StrictMono (Fin.append t (fun j => u j + (r : ℝ))) := by
      filter_upwards [hsep] with r hr
      intro i j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simpa only [Fin.append_left] using
            (fun hij : i.castAdd m < j.castAdd m => ht (show i < j from hij))
        · simpa only [Fin.append_left, Fin.append_right] using
            (fun _ : i.castAdd m < j.natAdd n => hr i j)
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · intro hij
          have hval : n + i.val < j.val := hij
          omega
        · simpa only [Fin.append_right] using
            (fun hij : i.natAdd n < j.natAdd n =>
              add_lt_add_of_lt_of_le (hu ((Fin.natAdd_lt_natAdd_iff n).mp hij))
                (le_refl (r : ℝ)))
    -- The intersection cylinder is the cylinder on the appended time tuple.
    have happ (r : ℕ) :
        {f : C(ℝ, ℝ) | ∀ i, f (Fin.append t (fun j => u j + (r : ℝ)) i) ≤ Fin.append b g i} =
          {f | ∀ i, f (t i) ≤ b i} ∩ {f | ∀ j, f (u j + (r : ℝ)) ≤ g j} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.forall_fin_add,
        Fin.append_left, Fin.append_right]
    rw [airy_actualTopRow_upper_cdf Q hpad P hQ t b ht a hb,
      airy_actualTopRow_upper_cdf Q hpad P hQ u g hu a hg]
    apply (tendsto_physicalAiryGapSeries_concat t u b g a hb hg).2.2.2.congr'
    filter_upwards [horder] with r hr
    rw [← happ r]
    exact (airy_actualTopRow_upper_cdf Q hpad P hQ _ _ hr a hab).symm

end PathLaws.DL
