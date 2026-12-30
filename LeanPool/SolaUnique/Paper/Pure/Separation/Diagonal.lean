/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.S1
public import LeanPool.SolaUnique.Paper.Pure.Separation.Neighborhoods.Spec
public import LeanPool.SolaUnique.Paper.Pure.Separation.WeakMetric
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! # Separation: Diagonal -/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace PLaplace.Paper.lemSeparation

/-- Euclidean distance to a piece, including the value `∞` for the empty piece. -/
@[expose] noncomputable def pieceDistance {n : ℕ} {S : Set (Fin n → ℝ)}
    (K : Set S) (x : Fin n → ℝ) : ENNReal :=
  ⨅ y ∈ K, ENNReal.ofReal (len (x - (y : Fin n → ℝ)))

/-- The restriction of a continuous test on `Ω‾` to the measure carrier. -/
@[expose] def closureTest {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ)) : C(↥(P.carrier Ω), ℝ) :=
  φ.comp ⟨fun y => ⟨y, carrier_subset_closure P Ω y.property⟩,
    continuous_subtypeVal.subtype_mk _⟩

private theorem pieceDistance_eq_at_min {n : ℕ} {S : Set (Fin n → ℝ)}
    {K : Set S} (hK : IsCompact K) (hKn : K.Nonempty) (x : Fin n → ℝ) :
    ∃ y ∈ K, pieceDistance K x = ENNReal.ofReal (len (x - (y : Fin n → ℝ))) := by
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hKn
    (A17_continuous_len_sub continuous_const continuous_subtypeVal).continuousOn
  exact ⟨y, hy, le_antisymm (iInf₂_le y hy) (le_iInf₂ fun z hz =>
    ENNReal.ofReal_le_ofReal (isMinOn_iff.mp hmin z hz))⟩

private theorem compact_distance_le {n : ℕ} {S : Set (Fin n → ℝ)}
    {K : Set S} (hK : IsCompact K) {a : ℝ} (ha : 0 ≤ a) :
    IsCompact {x | pieceDistance K x ≤ ENNReal.ofReal a} := by
  let B : Set (Fin n → ℝ) := {z | len z ≤ a}
  have hlen : Continuous (len : (Fin n → ℝ) → ℝ) := by
    unfold len dot
    fun_prop
  have hB : IsCompact B := Metric.isCompact_of_isClosed_isBounded
    (isClosed_le hlen continuous_const)
    (Metric.isBounded_closedBall.subset fun x hx =>
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (norm_le_len x).trans hx))
  have hh : {x | pieceDistance K x ≤ ENNReal.ofReal a} =
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.1 + z.2) '' ((Subtype.val '' K) ×ˢ B) := by
    ext x
    constructor
    · intro hx
      rcases K.eq_empty_or_nonempty with hE | hN
      · simp [pieceDistance, hE, ENNReal.ofReal_ne_top] at hx
      · obtain ⟨y, hy, heq⟩ := pieceDistance_eq_at_min hK hN x
        rw [mem_ofPred_eq, heq, ENNReal.ofReal_le_ofReal_iff ha] at hx
        exact ⟨(y, x - y), ⟨mem_image_of_mem _ hy, hx⟩, by
          change (y : Fin n → ℝ) + (x - (y : Fin n → ℝ)) = x
          abel⟩
    · rintro ⟨⟨y, z⟩, ⟨⟨a, haK, rfl⟩, hz⟩, rfl⟩
      change pieceDistance K ((a : Fin n → ℝ) + z) ≤ _
      refine (iInf₂_le a haK).trans (ENNReal.ofReal_le_ofReal ?_)
      change len z ≤ _ at hz
      rw [add_comm, add_sub_cancel_right]
      exact hz
  rw [hh]
  exact ((hK.image continuous_subtypeVal).prod hB).image (continuous_fst.add continuous_snd)

private theorem open_distance_lt {n : ℕ} {S : Set (Fin n → ℝ)} (K : Set S) (a : ENNReal) :
    IsOpen {x | pieceDistance K x < a} := by
  have heq : {x | pieceDistance K x < a} =
      ⋃ y ∈ K, {x : Fin n → ℝ | ENNReal.ofReal (len (x - (y : Fin n → ℝ))) < a} := by
    ext x
    simp only [pieceDistance, mem_ofPred_eq, iInf_lt_iff, mem_iUnion]
  rw [heq]
  exact isOpen_biUnion fun _ _ => isOpen_lt
    (ENNReal.continuous_ofReal.comp (A17_continuous_len_sub continuous_id continuous_const))
    continuous_const

private theorem exists_smooth_cutoff {n : ℕ} {S : Set (Fin n → ℝ)}
    {K : Set S} (hK : IsCompact K) (l : ℕ) :
    ∃ θ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, 0 < l → pieceDistance K x ≤ ENNReal.ofReal (1 / (2 * l : ℝ)) → θ x = 1) ∧
      (∀ x, ENNReal.ofReal (1 / (l : ℝ)) ≤ pieceDistance K x → θ x = 0) := by
  by_cases hl : l = 0
  · subst l
    exact ⟨0, contDiff_const, HasCompactSupport.zero, fun _ => ⟨le_rfl, zero_le_one⟩,
      fun _ h _ => (Nat.lt_irrefl _ h).elim, fun _ _ => rfl⟩
  let U := {x | pieceDistance K x < ENNReal.ofReal (1 / (l : ℝ))}
  let L := {x | pieceDistance K x ≤ ENNReal.ofReal (1 / (2 * l : ℝ))}
  have hlr : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl)
  have hL : IsCompact L := compact_distance_le hK (by positivity)
  have hlu : L ⊆ U := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (one_div_lt_one_div_of_lt hlr (by linarith only [hlr])))
  obtain ⟨θ, hθ, hθrange, hθsupp, hθL⟩ :=
    exists_contDiff_support_eq_eq_one_iff (open_distance_lt K _) hL.isClosed hlu
  refine ⟨θ, hθ, ?_, fun x => hθrange (mem_range_self x), fun x _ hx => (hθL x).mp hx, ?_⟩
  · have hB := compact_distance_le hK (a := 1 / (l : ℝ)) (by positivity)
    apply hB.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hB.isClosed
    rw [hθsupp]
    intro x hx
    change pieceDistance K x < ENNReal.ofReal (1 / (l : ℝ)) at hx
    exact hx.le
  · intro x hx
    apply Function.notMem_support.mp
    rw [hθsupp]
    exact not_lt.mpr hx

private theorem inverse_nat_tendsto :
    Tendsto (fun l : ℕ => 1 / (l : ℝ)) atTop (𝓝 0) := by
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      tendsto_natCast_atTop_atTop

private theorem cutoff_tendsto {n : ℕ} {S : Set (Fin n → ℝ)} {K : Set S}
    (hK : IsCompact K) (θ : ℕ → (Fin n → ℝ) → ℝ)
    (hone : ∀ (l : ℕ) x, 0 < l → pieceDistance K x ≤ ENNReal.ofReal (1 / (2 * l : ℝ)) → θ l x = 1)
    (hzero : ∀ (l : ℕ) x, ENNReal.ofReal (1 / (l : ℝ)) ≤ pieceDistance K x → θ l x = 0) (x : S) :
    Tendsto (fun l => θ l x) atTop (𝓝 (K.indicator (fun _ => 1) x)) := by
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with l hl
    have hz : pieceDistance K x = 0 := by
      exact bot_unique ((iInf₂_le x hx).trans_eq (by simp only [sub_self, len_zero,
          ENNReal.ofReal_zero, bot_eq_zero]))
    exact (hone l x hl (by rw [hz]; exact bot_le)).symm
  · rw [indicator_of_notMem hx]
    apply tendsto_const_nhds.congr'
    rcases K.eq_empty_or_nonempty with hE | hN
    · exact Eventually.of_forall fun l => (hzero l x (by simp [pieceDistance, hE])).symm
    · obtain ⟨y, hy, heq⟩ := pieceDistance_eq_at_min hK hN (x : Fin n → ℝ)
      have hp : 0 < len ((x : Fin n → ℝ) - (y : Fin n → ℝ)) :=
        lt_of_le_of_ne (len_nonneg _) fun h =>
          hx ((Subtype.ext (A17_eq_of_len_sub_eq_zero h.symm) : x = y).symm ▸ hy)
      filter_upwards [inverse_nat_tendsto.eventually (gt_mem_nhds hp)] with l hl
      exact (hzero l x (heq ▸ ENNReal.ofReal_le_ofReal hl.le)).symm

private theorem pairwise_distance_lt {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (K : Fin 4 → Set ↥(P.carrier Ω)) (hK : ∀ i, IsCompact (K i))
    (hKd : Pairwise (Function.onFun Disjoint K))
    {a : ENNReal} (ha : a ≤ separationGap P Ω K hK hKd / 3) :
    Pairwise (Function.onFun Disjoint fun i => {x | pieceDistance (K i) x < a}) := by
  intro i k hik
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  change pieceDistance (K i) x < a at hx
  change pieceDistance (K k) x < a at hy
  simp only [pieceDistance, iInf_lt_iff] at hx hy
  obtain ⟨u, hu, hxu⟩ := hx
  obtain ⟨v, hv, hxv⟩ := hy
  have hG : separationGap P Ω K hK hKd ≤
      ENNReal.ofReal (len ((u : Fin n → ℝ) - (v : Fin n → ℝ))) := by
    unfold separationGap
    exact (iInf_le _ i).trans ((iInf_le _ k).trans ((iInf_le _ hik).trans
      ((iInf₂_le u hu).trans (iInf₂_le v hv))))
  have hlen : ENNReal.ofReal (len ((u : Fin n → ℝ) - (v : Fin n → ℝ))) ≤
      ENNReal.ofReal (len (x - (u : Fin n → ℝ))) + ENNReal.ofReal (len (x - (v : Fin n → ℝ))) := by
    apply (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    rw [A17_len_sub_comm x (u : Fin n → ℝ)]
    exact A17_len_sub_le _ _ _
  have hsum : a + a ≤ separationGap P Ω K hK hKd :=
    (add_le_add ha ha).trans (le_self_add.trans (ENNReal.add_thirds _).le)
  exact lt_irrefl _ (hG.trans_lt (hlen.trans_lt ((ENNReal.add_lt_add hxu hxv).trans_le hsum)))

private noncomputable def positiveDensity {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (g : X → ℝ) (hg : Integrable g μ) : FiniteMeasure X :=
  ⟨μ.withDensity (fun x => ENNReal.ofReal (g x)), isFiniteMeasure_withDensity_ofReal hg.2⟩

private theorem integral_positiveDensity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {g : X → ℝ} (hg : Integrable g μ) (hn : ∀ x, 0 ≤ g x) (ψ : X → ℝ) :
    ∫ x, ψ x ∂(positiveDensity μ g hg : Measure X) = ∫ x, ψ x * g x ∂μ := by
  change (∫ x, ψ x ∂μ.withDensity (fun x => ENNReal.ofReal (g x))) = _
  have hm : AEMeasurable (fun x => ENNReal.ofReal (g x)) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable hg.aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (ENNReal.ofReal (g x)).toReal * ψ x = ψ x * g x
    rw [ENNReal.toReal_ofReal (hn x), mul_comm]

private theorem map_positiveDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {g : X → ℝ} (hg : Integrable g μ) (hn : ∀ x, 0 ≤ g x)
    {f : X → Y} (hf : Measurable f) :
    ((positiveDensity μ g hg : Measure X).map f).toSignedMeasure = (μ.withDensityᵥ g).map f := by
  apply VectorMeasure.ext fun E hE => ?_
  rw [Measure.toSignedMeasure_apply_measurable hE, measureReal_def, Measure.map_apply hf hE,
    VectorMeasure.map_apply _ hf hE, withDensityᵥ_apply hg (hf hE)]
  change ((μ.withDensity (fun x => ENNReal.ofReal (g x))) (f ⁻¹' E)).toReal = _
  rw [withDensity_apply _ (hf hE),
    ← ofReal_integral_eq_lintegral_ofReal hg.integrableOn (Eventually.of_forall hn),
    ENNReal.toReal_ofReal (integral_nonneg hn)]

private theorem cutoff_variation_limit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {K : Set X} (hK : MeasurableSet K) (θ : ℕ → X → ℝ)
    (hθInt : ∀ l, Integrable (θ l) μ) (hθ : ∀ l x, θ l x ∈ Icc (0 : ℝ) 1)
    (hLim : ∀ x, Tendsto (fun l => θ l x) atTop (𝓝 (K.indicator (fun _ => 1) x))) :
    Tendsto (fun l => SignedMeasure.totalVariation
      (μ.withDensityᵥ (θ l) - (μ.restrict K).toSignedMeasure) univ) atTop (𝓝 0) := by
  let I : X → ℝ := K.indicator (fun _ => 1)
  have hI : Integrable I μ := (integrable_const (1 : ℝ)).indicator hK
  have hIn (x : X) : I x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ K <;> simp [I, hx]
  have hRestr : μ.withDensityᵥ I = (μ.restrict K).toSignedMeasure := by
    apply VectorMeasure.ext fun E hE => ?_
    rw [withDensityᵥ_apply hI hE, Measure.toSignedMeasure_apply_measurable hE]
    change (∫ x in E, K.indicator (fun _ => (1 : ℝ)) x ∂μ) = _
    rw [setIntegral_indicator hK, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_restrict_apply hE]
  have hDCT : Tendsto (fun l => ∫ x, |θ l x - I x| ∂μ) atTop (𝓝 0) := by
    have hDom (l : ℕ) (x : X) : ‖|θ l x - I x|‖ ≤ 2 := by
      rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
      exact ⟨by linarith only [(hθ l x).1, (hIn x).2],
        by linarith only [(hθ l x).2, (hIn x).1]⟩
    have hPoint (x : X) : Tendsto (fun l => |θ l x - I x|) atTop (𝓝 0) := by
      have hx : Tendsto (fun l => θ l x) atTop (𝓝 (I x)) := hLim x
      simpa only [Real.norm_eq_abs, sub_self, abs_zero] using
        (hx.sub (tendsto_const_nhds (x := I x))).norm
    have h := tendsto_integral_filter_of_dominated_convergence
      (l := (atTop : Filter ℕ)) (F := fun l x => |θ l x - I x|) (f := fun _ => (0 : ℝ))
      (fun _ => 2) (Eventually.of_forall fun l => ((hθInt l).sub hI).abs.aestronglyMeasurable)
      (Eventually.of_forall fun l => Eventually.of_forall (hDom l))
      (integrable_const (2 : ℝ)) (Eventually.of_forall hPoint)
    simpa only [integral_zero] using h
  have hEq (l : ℕ) : SignedMeasure.totalVariation
      (μ.withDensityᵥ (θ l) - (μ.restrict K).toSignedMeasure) univ =
        ENNReal.ofReal (∫ x, |θ l x - I x| ∂μ) := by
    rw [← hRestr, ← withDensityᵥ_sub (hθInt l) hI, SignedMeasure.totalVariation_eq_variation,
      Measure.variation_withDensityᵥ ((hθInt l).sub hI), withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ]
    have hInt : Integrable (fun x => |θ l x - I x|) μ := ((hθInt l).sub hI).abs
    rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => abs_nonneg _)]
    simp only [← ofReal_norm, Real.norm_eq_abs, Pi.sub_apply]
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hDCT
  simpa only [Function.comp_def, ← hEq, ENNReal.ofReal_zero] using h

private theorem bounded_positive_mass {μs : ℕ → ℝ} {μ : ℝ} (h : Tendsto μs atTop (𝓝 μ)) :
    ∃ B : ℝ, 0 ≤ B ∧ μ ≤ B ∧ ∀ j, μs j ≤ B := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (lt_add_one μ)))
  refine ⟨max (max 0 (μ + 1)) (∑ j ∈ Finset.range N, |μs j|), ?_, ?_, fun j => ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_add_of_nonneg_right zero_le_one).trans ((le_max_right _ _).trans (le_max_left _ _))
  · by_cases hj : N ≤ j
    · exact (hN j hj).le.trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (le_abs_self _).trans ((Finset.single_le_sum (fun k _ => abs_nonneg (μs k))
        (Finset.mem_range.mpr (lt_of_not_ge hj))).trans (le_max_right _ _))

private theorem exists_schedule (B : ℕ → ℕ) :
    ∃ J : ℕ → ℕ, StrictMono J ∧ ∀ l, B l ≤ J l := by
  let J : ℕ → ℕ := fun l => Nat.rec (B 0) (fun k b => max (B (k + 1)) (b + 1)) l
  exact ⟨J, strictMono_nat_of_lt_succ fun l => lt_of_lt_of_le (Nat.lt_succ_self _)
    (le_max_right _ _), fun l => by cases l with | zero => rfl | succ l => exact le_max_left _ _⟩

/-- Simultaneous diagonal selection for finitely many families with iterated metric convergence. -/
private theorem exists_diagonal_schedule {Z : Type*} (dist : Z → Z → ℝ)
    (hdist_nonneg : ∀ x y, 0 ≤ dist x y)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (admissible : ℕ → Prop) (l₀ : ℕ) (hadm : ∀ l, admissible l ↔ l₀ ≤ l)
    (hpos : ∀ l, admissible l → 0 < l)
    (a : Fin 4 → ℕ → ℕ → Z) (b : Fin 4 → ℕ → Z) (c : Fin 4 → Z)
    (hDb : ∀ i l, Tendsto (fun j => dist (a i l j) (b i l)) atTop (𝓝 0))
    (hDc : ∀ i, Tendsto (fun l => dist (b i l) (c i)) atTop (𝓝 0)) :
    ∃ J L : ℕ → ℕ, StrictMono J ∧ Tendsto L atTop atTop ∧
      (∀ j, J l₀ ≤ j → IsGreatest {l | admissible l ∧ J l ≤ j} (L j)) ∧
      (∀ i, Tendsto (fun j => dist (a i (L j) j) (c i)) atTop (𝓝 0)) ∧
      (∀ l j, J l ≤ j → ∀ i, admissible l → dist (a i l j) (b i l) ≤ 1 / (l : ℝ)) := by
  classical
  have hthreshold (l : ℕ) : ∃ T : ℕ, ∀ j, T ≤ j → ∀ i : Fin 4, admissible l →
      dist (a i l j) (b i l) ≤ 1 / (l : ℝ) := by
    by_cases hl : admissible l
    · have hAll : ∀ᶠ j in atTop, ∀ i : Fin 4,
          dist (a i l j) (b i l) ≤ 1 / (l : ℝ) := by
        rw [Filter.eventually_all]
        intro i
        have hpositive : 0 < (l : ℝ) := Nat.cast_pos.mpr (hpos l hl)
        exact ((hDb i l).eventually (gt_mem_nhds (one_div_pos.mpr hpositive))).mono
          fun _ hj => hj.le
      obtain ⟨T, hT⟩ := eventually_atTop.mp hAll
      exact ⟨T, fun j hj i _ => hT j hj i⟩
    · exact ⟨0, fun _ _ _ h => (hl h).elim⟩
  choose threshold hthreshold using hthreshold
  obtain ⟨J, hJ, hJT⟩ := exists_schedule threshold
  let L (j : ℕ) := Nat.findGreatest (fun l => J l ≤ j) j
  have hJJ (l : ℕ) : l ≤ J l := hJ.le_apply
  have hLg (j : ℕ) (hj : J l₀ ≤ j) : IsGreatest {l | admissible l ∧ J l ≤ j} (L j) := by
    have h₀j : l₀ ≤ j := (hJJ _).trans hj
    have hgood : J (L j) ≤ j := Nat.findGreatest_spec (P := fun l => J l ≤ j) h₀j hj
    have hL₀ : l₀ ≤ L j := Nat.le_findGreatest (P := fun l => J l ≤ j) h₀j hj
    exact ⟨⟨(hadm _).mpr hL₀, hgood⟩, fun l hl => Nat.le_findGreatest (P := fun l => J l ≤ j)
        ((hJJ _).trans hl.2) hl.2⟩
  have hLt : Tendsto L atTop atTop := by
    refine tendsto_atTop.mpr fun l => eventually_atTop.mpr ⟨J l, fun j hj => ?_⟩
    exact Nat.le_findGreatest (P := fun l => J l ≤ j) ((hJJ _).trans hj) hj
  have hLimD (i : Fin 4) : Tendsto (fun j => dist (a i (L j) j) (c i)) atTop (𝓝 0) := by
    have ht := (inverse_nat_tendsto.comp hLt).add ((hDc i).comp hLt)
    rw [zero_add] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun j => hdist_nonneg _ _) ?_
    filter_upwards [eventually_ge_atTop (J l₀)] with j hj
    have hjL := (hLg j hj).1
    exact (htri _ (b i (L j)) _).trans (add_le_add
      (hthreshold (L j) j ((hJT _).trans hjL.2) i hjL.1) le_rfl)
  exact ⟨J, L, hJ, hLt, hLg, hLimD,
    fun l j hj i hl => hthreshold l j ((hJT l).trans hj) i hl⟩

/-- Multiplying an integrable test by bounded cutoffs converging to an indicator yields the
integral on the restricted measurable set. -/
private theorem integral_mul_cutoff_limit {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ψ : X → ℝ) (hψ : Integrable ψ μ)
    (θ : ℕ → X → ℝ) (hθm : ∀ l, AEStronglyMeasurable (θ l) μ)
    (hθ : ∀ l x, 0 ≤ θ l x ∧ θ l x ≤ 1) {K : Set X} (hK : MeasurableSet K)
    (htend : ∀ x, Tendsto (fun l => θ l x) atTop (𝓝 (K.indicator (fun _ => (1 : ℝ)) x))) :
    Tendsto (fun l => ∫ x, ψ x * θ l x ∂μ) atTop (𝓝 (∫ x in K, ψ x ∂μ)) := by
  rw [← integral_indicator hK]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖ψ x‖)
    (Eventually.of_forall fun l => hψ.aestronglyMeasurable.mul (hθm l))
    (Eventually.of_forall fun l => Eventually.of_forall fun x => ?_) hψ.norm
    (Eventually.of_forall fun x => ?_)
  · rw [norm_mul, Real.norm_of_nonneg (hθ l x).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (hθ l x).2
  · have h := (tendsto_const_nhds (x := ψ x)).mul (htend x)
    by_cases hx : x ∈ K <;> simpa [hx] using h

/-- Integration against the signed pushforward of a finite positive measure is ordinary
integration of the pullback. -/
private theorem integral_push_finiteMeasure {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (incl : X → Y) (hincl : Measurable incl) (ρ : FiniteMeasure X) (φ : C(Y, ℝ)) :
    (∫ᵛ x, φ x ∂<•(((ρ : Measure X).map incl).toSignedMeasure)) =
      ∫ x, φ (incl x) ∂(ρ : Measure X) := by
  rw [VectorMeasure.integral_toSignedMeasure,
    integral_map hincl.aemeasurable φ.continuous.measurable.aestronglyMeasurable]

/-- The total variation of a pushed forward finite positive measure is its full mass. -/
private theorem totalVariation_push_finiteMeasure {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (incl : X → Y) (hincl : Measurable incl) (ρ : FiniteMeasure X) :
    ((ρ : Measure X).map incl).toSignedMeasure.totalVariation univ = (ρ : Measure X) univ := by
  rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure,
    Measure.map_apply hincl MeasurableSet.univ, preimage_univ]

/-- The indices whose reciprocal is below a positive gap are exactly those from some index on. -/
private theorem exists_admissible_threshold {g : ENNReal} (hg : 0 < g) :
    ∃ l₀ : ℕ, ∀ l : ℕ, (0 < l ∧ ENNReal.ofReal (1 / (l : ℝ)) < g) ↔ l₀ ≤ l := by
  classical
  have hpinv : Tendsto (fun l : ℕ => ENNReal.ofReal (1 / (l : ℝ))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      inverse_nat_tendsto
  obtain ⟨l₁, hl₁⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℕ)).and
    (hpinv.eventually (gt_mem_nhds hg)))
  have hExists : ∃ l : ℕ, 0 < l ∧ ENNReal.ofReal (1 / (l : ℝ)) < g := ⟨l₁, hl₁ l₁ le_rfl⟩
  refine ⟨Nat.find hExists, fun l => ⟨Nat.find_min' hExists, fun hl => ?_⟩⟩
  have h₀ := Nat.find_spec hExists
  exact ⟨h₀.1.trans_le hl, (ENNReal.ofReal_le_ofReal
    (one_div_le_one_div_of_le (Nat.cast_pos.mpr h₀.1) (Nat.cast_le.mpr hl))).trans_lt h₀.2⟩

private theorem integrable_cutoff_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {θ g : X → ℝ} (hθm : Measurable θ) (hθ : ∀ x, θ x ∈ Icc (0 : ℝ) 1) (hg : Integrable g μ)
    (hg0 : ∀ x, 0 ≤ g x) : Integrable (fun x => θ x * g x) μ := by
  refine hg.mono' (hθm.aestronglyMeasurable.mul hg.1) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hθ x).1 (hg0 x))]
  exact mul_le_of_le_one_left (hg0 x) (hθ x).2

private theorem integrable_cutoff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {θ : X → ℝ} (hθm : Measurable θ) (hθ : ∀ x, θ x ∈ Icc (0 : ℝ) 1) :
    Integrable θ μ :=
  (integrable_const (1 : ℝ)).mono' hθm.aestronglyMeasurable <| Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hθ x).1]
    exact (hθ x).2

private theorem positiveDensity_univ_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {g : X → ℝ} (hg : Integrable g μ) (hn : ∀ x, 0 ≤ g x) {U : NNReal}
    (hU : (∫ x, g x ∂μ) ≤ U) : (positiveDensity μ g hg : Measure X) univ ≤ (U : ENNReal) := by
  change (μ.withDensity (fun x => ENNReal.ofReal (g x))) univ ≤ _
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hn),
    ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hU

/-- Tests against cutoffs shrinking to a compact set converge to the test on that set. -/
private theorem integral_closureTest_cutoff_limit {n : ℕ} {P : Problem}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} [CompactSpace ↥(closure (Ω : Set (Fin n → ℝ)))]
    (μ : Measure ↥(P.carrier Ω)) [IsFiniteMeasure μ] {K : Set ↥(P.carrier Ω)}
    (hK : IsCompact K) {θ : ℕ → (Fin n → ℝ) → ℝ} (hθc : ∀ l, Continuous (θ l))
    (hθ : ∀ l x, θ l x ∈ Icc (0 : ℝ) 1)
    (hlim : ∀ x : ↥(P.carrier Ω),
      Tendsto (fun l => θ l x) atTop (𝓝 (K.indicator (fun _ => (1 : ℝ)) x)))
    (φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ)) :
    Tendsto (fun l => ∫ x : ↥(P.carrier Ω), closureTest P Ω φ x * θ l x ∂μ) atTop
      (𝓝 (∫ x in K, closureTest P Ω φ x ∂μ)) := by
  let ψ := closureTest P Ω φ
  have hψI : Integrable ψ μ := (integrable_const ‖φ‖).mono'
    ψ.continuous.measurable.aestronglyMeasurable
    (Eventually.of_forall fun x => φ.norm_coe_le_norm _)
  exact integral_mul_cutoff_limit μ ψ hψI (fun l x => θ l x)
    (fun l => ((hθc l).measurable.comp measurable_subtypeVal).aestronglyMeasurable)
    (fun l x => hθ l x) hK.isClosed.measurableSet hlim

open Classical in
/-- `lem:separation#diagonal`: from weak convergence of both Jordan parts
choose smooth cutoffs and one increasing schedule for all four pieces. On its tail the retained
densities are dominated, supported in disjoint shrinking neighborhoods, and have the four weak
limits against continuous tests on `Ω‾`. -/
theorem diagonal {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (K : Fin 4 → Set ↥(P.carrier Ω)) (hK : ∀ i, IsCompact (K i))
    (hKd : Pairwise (Function.onFun Disjoint K))
    (lam : SignedMeasure ↥(P.carrier Ω)) (pieces : Fin 4 → FiniteMeasure ↥(P.carrier Ω))
    (f : ℕ → (Fin n → ℝ) → ℝ) :
    let X := ↥(P.carrier Ω)
    let Y := ↥(closure (Ω : Set (Fin n → ℝ)))
    let m : Measure X := volume.comap (Subtype.val : X → Fin n → ℝ)
    let jp (i : Fin 4) := if i = 0 ∨ i = 2 then lam.toJordanDecomposition.posPart
      else lam.toJordanDecomposition.negPart
    let pos (i : Fin 4) (j : ℕ) (x : Fin n → ℝ) := max (separationSign i * f j x) 0
    (∀ i, (jp i).restrict (K i) = (pieces i : Measure X).restrict (K i)) →
    (∀ j, Integrable (fun x : X => f j x) m) →
    (∀ i (φ : C(Y, ℝ)), Tendsto (fun j => ∫ x : X, closureTest P Ω φ x * pos i j x ∂m)
      atTop (𝓝 (∫ x, closureTest P Ω φ x ∂jp i))) →
    let gap := separationGap P Ω K hK hKd
    let admissible (l : ℕ) := 0 < l ∧ ENNReal.ofReal (1 / (l : ℝ)) < gap / 3
    ∃ (l₀ : ℕ) (θ : Fin 4 → ℕ → (Fin n → ℝ) → ℝ)
      (J L : ℕ → ℕ) (r : ℕ → Fin 4 → (Fin n → ℝ) → ℝ),
      (∀ l, admissible l ↔ l₀ ≤ l) ∧
      (∀ i l, admissible l →
        ContDiff ℝ ∞ (θ i l) ∧ HasCompactSupport (θ i l) ∧
        (∀ x, θ i l x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x, pieceDistance (K i) x ≤ ENNReal.ofReal (1 / (2 * l : ℝ)) → θ i l x = 1) ∧
        (∀ x, ENNReal.ofReal (1 / (l : ℝ)) ≤ pieceDistance (K i) x → θ i l x = 0) ∧
        (K i = ∅ → θ i l = 0)) ∧
      StrictMono J ∧ Tendsto L atTop atTop ∧
      (∀ j, J l₀ ≤ j →
        IsGreatest {l | admissible l ∧ J l ≤ j} (L j) ∧
        (∀ i x, r j i x = θ i (L j) x * pos i j x) ∧
        (∀ i x, 0 ≤ r j i x ∧ r j i x ≤ pos i j x) ∧
        (∀ i x, ENNReal.ofReal (1 / (L j : ℝ)) ≤ pieceDistance (K i) x → r j i x = 0) ∧
        Pairwise (Function.onFun Disjoint fun i => Function.support (r j i))) ∧
      (∀ i (φ : C(Y, ℝ)), Tendsto (fun j => ∫ x : X, closureTest P Ω φ x * r j i x ∂m)
        atTop (𝓝 (∫ x, closureTest P Ω φ x ∂(pieces i : Measure X).restrict (K i)))) ∧
      (∀ i l (φ : C(Y, ℝ)), admissible l →
        Tendsto (fun j => ∫ x : X, closureTest P Ω φ x * (θ i l x * pos i j x) ∂m) atTop
          (𝓝 (∫ x, closureTest P Ω φ x * θ i l x ∂jp i))) ∧
      (∀ i, Tendsto (fun l => SignedMeasure.totalVariation
        ((jp i).withDensityᵥ (fun x : X => θ i l x) -
          ((pieces i : Measure X).restrict (K i)).toSignedMeasure) univ) atTop (𝓝 0)) ∧
      ∃ dist : SignedMeasure Y → SignedMeasure Y → ℝ,
        (∀ α, dist α α = 0) ∧ (∀ α β, dist α β = dist β α) ∧
        (∀ α β γ, dist α γ ≤ dist α β + dist β γ) ∧
        (∀ α β, dist α β = 0 → α = β) ∧
        (∀ α β, |α univ - β univ| ≤ dist α β) ∧
        let incl (x : X) : Y := ⟨x, carrier_subset_closure P Ω x.property⟩
        ∀ l, admissible l → ∀ j, J l ≤ j → ∀ i,
          dist ((m.withDensityᵥ (fun x : X => θ i l x * pos i j x)).map incl)
            (((jp i).withDensityᵥ (fun x : X => θ i l x)).map incl) ≤ 1 / (l : ℝ) := by
  classical
  dsimp only
  intro hrest hf hweak
  let X := ↥(P.carrier Ω)
  let Y := ↥(closure (Ω : Set (Fin n → ℝ)))
  let m : Measure X := volume.comap (Subtype.val : X → Fin n → ℝ)
  let jp (i : Fin 4) := if i = 0 ∨ i = 2 then lam.toJordanDecomposition.posPart
    else lam.toJordanDecomposition.negPart
  let pos (i : Fin 4) (j : ℕ) (x : Fin n → ℝ) := max (separationSign i * f j x) 0
  let gap := separationGap P Ω K hK hKd
  let admissible (l : ℕ) := 0 < l ∧ ENNReal.ofReal (1 / (l : ℝ)) < gap / 3
  have hgap : 0 < gap / 3 :=
    ENNReal.div_pos_iff.mpr ⟨(separationNbhd_spec P Ω K hK hKd).1.ne', by norm_num⟩
  obtain ⟨l₀, hadm⟩ : ∃ l₀, ∀ l, admissible l ↔ l₀ ≤ l := exists_admissible_threshold hgap
  choose θ hsmooth hcompact hθ hθone hθzero using
    fun i l => exists_smooth_cutoff (hK i) l
  let incl : X → Y := fun x => ⟨x, carrier_subset_closure P Ω x.property⟩
  have hincl : Continuous incl := continuous_subtypeVal.subtype_mk _
  let : CompactSpace Y := isCompact_iff_compactSpace.mp
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure)
  have hposInt (i : Fin 4) (j : ℕ) : Integrable (fun x : X => pos i j x) m :=
    ((hf j).const_mul _).sup (by exact integrable_zero _ _ _)
  have hretInt (i : Fin 4) (l j : ℕ) :
      Integrable (fun x : X => θ i l x * pos i j x) m :=
    integrable_cutoff_mul ((hsmooth i l).continuous.measurable.comp measurable_subtypeVal)
      (fun x => hθ i l x) (hposInt i j) (fun _ => le_max_right _ _)
  let A (i : Fin 4) (l j : ℕ) : FiniteMeasure X :=
    positiveDensity m (fun x : X => θ i l x * pos i j x) (hretInt i l j)
  have hjp (i : Fin 4) : IsFiniteMeasure (jp i) := by
    by_cases h : i = 0 ∨ i = 2 <;> simp only [jp, h, ite_true, ite_false] <;> infer_instance
  have hθInt (i : Fin 4) (l : ℕ) : Integrable (fun x : X => θ i l x) (jp i) := by
    exact integrable_cutoff ((hsmooth i l).continuous.measurable.comp measurable_subtypeVal)
      (fun x => hθ i l x)
  let B (i : Fin 4) (l : ℕ) : FiniteMeasure X :=
    positiveDensity (jp i) (fun x : X => θ i l x) (hθInt i l)
  let C (i : Fin 4) : FiniteMeasure X := ⟨(pieces i : Measure X).restrict (K i), inferInstance⟩
  have hAint (i : Fin 4) (l j : ℕ) (φ : C(Y, ℝ)) :
      ∫ x, closureTest P Ω φ x ∂(A i l j : Measure X) =
        ∫ x : X, closureTest P Ω φ x * (θ i l x * pos i j x) ∂m :=
    integral_positiveDensity m (hretInt i l j)
      (fun x => mul_nonneg (hθ i l x).1 (le_max_right _ _)) _
  have hBint (i : Fin 4) (l : ℕ) (φ : C(Y, ℝ)) :
      ∫ x, closureTest P Ω φ x ∂(B i l : Measure X) =
        ∫ x, closureTest P Ω φ x * θ i l x ∂jp i :=
    integral_positiveDensity (jp i) (hθInt i l) (fun x => (hθ i l x).1) _
  have hFixed (i : Fin 4) (l : ℕ) (φ : C(Y, ℝ)) :
      Tendsto (fun j => ∫ x, closureTest P Ω φ x ∂(A i l j : Measure X)) atTop
        (𝓝 (∫ x, closureTest P Ω φ x ∂(B i l : Measure X))) := by
    let ψ : C(Y, ℝ) := φ * ⟨fun x => θ i l x, (hsmooth i l).continuous.comp continuous_subtypeVal⟩
    simp_rw [hAint]
    rw [hBint]
    simpa only [ψ, closureTest, ContinuousMap.comp_apply, mul_apply,
      ContinuousMap.coe_mk, mul_assoc] using hweak i ψ
  have hLimit (i : Fin 4) (φ : C(Y, ℝ)) :
      Tendsto (fun l => ∫ x, closureTest P Ω φ x ∂(B i l : Measure X)) atTop
        (𝓝 (∫ x, closureTest P Ω φ x ∂(C i : Measure X))) := by
    simp_rw [hBint]
    rw [show (C i : Measure X) = (jp i).restrict (K i) from (hrest i).symm]
    exact integral_closureTest_cutoff_limit (jp i) (hK i) (fun l => (hsmooth i l).continuous)
      (hθ i) (cutoff_tendsto (hK i) (θ i) (hθone i) (hθzero i)) φ
  let push (ρ : FiniteMeasure X) : SignedMeasure Y :=
    ((ρ : Measure X).map incl).toSignedMeasure
  have hPush (ρ : FiniteMeasure X) (φ : C(Y, ℝ)) :
      (∫ᵛ x, φ x ∂<•(push ρ)) = ∫ x, closureTest P Ω φ x ∂(ρ : Measure X) :=
    integral_push_finiteMeasure incl hincl.measurable ρ φ
  have hPushMass (ρ : FiniteMeasure X) :
      (push ρ).totalVariation univ = (ρ : Measure X) univ :=
    totalVariation_push_finiteMeasure incl hincl.measurable ρ
  have hBasis (i : Fin 4) :
      ∃ U : ℝ, 0 ≤ U ∧ (jp i).real univ ≤ U ∧ ∀ j, (∫ x : X, pos i j x ∂m) ≤ U :=
    bounded_positive_mass (by simpa [closureTest] using hweak i (1 : C(Y, ℝ)))
  choose U hU hU₀ hUj using hBasis
  let bound : NNReal := ⟨∑ i, U i, Finset.sum_nonneg fun i _ => hU i⟩
  have hbound (i : Fin 4) : U i ≤ (bound : ℝ) :=
    Finset.single_le_sum (fun k _ => hU k) (Finset.mem_univ i)
  have hMa (i : Fin 4) (l j : ℕ) : (push (A i l j)).totalVariation univ ≤ (bound : ENNReal) := by
    rw [hPushMass]
    refine positiveDensity_univ_le m (hretInt i l j)
      (fun x => mul_nonneg (hθ i l x).1 (le_max_right _ _)) ?_
    exact (integral_mono (hretInt i l j) (hposInt i j) fun x =>
      mul_le_of_le_one_left (le_max_right _ _) (hθ i l x).2).trans ((hUj i j).trans (hbound i))
  have hMb (i : Fin 4) (l : ℕ) : (push (B i l)).totalVariation univ ≤ (bound : ENNReal) := by
    rw [hPushMass]
    refine positiveDensity_univ_le (jp i) (hθInt i l) (fun x => (hθ i l x).1) ?_
    refine (integral_mono (hθInt i l) (integrable_const (1 : ℝ)) fun x => (hθ i l x).2).trans ?_
    simpa using (hU₀ i).trans (hbound i)
  have hMc (i : Fin 4) : (push (C i)).totalVariation univ ≤ (bound : ENNReal) := by
    rw [hPushMass, show (C i : Measure X) = (jp i).restrict (K i) from (hrest i).symm]
    refine (Measure.restrict_le_self _).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((hU₀ i).trans (hbound i))
  obtain ⟨dist, hself, hsym, htri, hseparates, hmetric, hmassMetric⟩ := weak_metric Ω hΩb
  let Ball := {s : SignedMeasure Y // s.totalVariation univ ≤ (bound : ENNReal)}
  have hcompare (ν : ℕ → Ball) (ν₀ : Ball) :
      Tendsto (fun j => dist (ν j).val ν₀.val) atTop (𝓝 0) ↔
        ∀ φ : C(Y, ℝ), Tendsto (fun j => ∫ᵛ x, φ x ∂<•(ν j).val) atTop
          (𝓝 (∫ᵛ x, φ x ∂<•ν₀.val)) := hmetric bound ν₀ (map ν atTop)
  let a (i : Fin 4) (l j : ℕ) : Ball := ⟨push (A i l j), hMa i l j⟩
  let b (i : Fin 4) (l : ℕ) : Ball := ⟨push (B i l), hMb i l⟩
  let c (i : Fin 4) : Ball := ⟨push (C i), hMc i⟩
  have hDb (i : Fin 4) (l : ℕ) :
      Tendsto (fun j => dist (a i l j).val (b i l).val) atTop (𝓝 0) :=
    (hcompare _ _).mpr fun φ => by simpa only [a, b, hPush] using hFixed i l φ
  have hDc (i : Fin 4) : Tendsto (fun l => dist (b i l).val (c i).val) atTop (𝓝 0) :=
    (hcompare _ _).mpr fun φ => by simpa only [b, c, hPush] using hLimit i φ
  obtain ⟨J, L, hJ, hLt, hLg, hLimD, hthreshold⟩ :=
    exists_diagonal_schedule dist (fun _ _ => (abs_nonneg _).trans (hmassMetric _ _)) htri
      admissible l₀ hadm (fun _ hl => hl.1)
      (fun i l j => (a i l j).val) (fun i l => (b i l).val) (fun i => (c i).val) hDb hDc
  let r (j : ℕ) (i : Fin 4) (x : Fin n → ℝ) := θ i (L j) x * pos i j x
  refine ⟨l₀, θ, J, L, r, hadm, ?_, hJ, hLt, ?_, ?_, ?_, ?_, ?_⟩
  · intro i l hl
    exact ⟨hsmooth i l, hcompact i l, hθ i l, fun x => hθone i l x hl.1, hθzero i l,
      fun he => funext fun x => hθzero i l x (by simp [pieceDistance, he])⟩
  · intro j hj
    refine ⟨hLg j hj, fun _ _ => rfl, fun i x => ⟨mul_nonneg (hθ i _ x).1 (le_max_right _ _),
      mul_le_of_le_one_left (le_max_right _ _) (hθ i _ x).2⟩,
      fun i x hx => by dsimp [r]; rw [hθzero i _ x hx, zero_mul], ?_⟩
    intro i k hik
    have hR := pairwise_distance_lt P Ω K hK hKd (hLg j hj).1.1.2.le hik
    apply hR.mono
    all_goals
      intro x hx
      exact lt_of_not_ge fun h => hx (by dsimp [r]; rw [hθzero _ _ x h, zero_mul])
  · intro i φ
    have h := (hcompare (fun j => a i (L j) j) (c i)).mp (hLimD i) φ
    simp only [a, c, hPush, hAint] at h
    exact h
  · intro i l φ _
    have h := hFixed i l φ
    simp only [hAint, hBint] at h
    exact h
  · intro i
    have h := cutoff_variation_limit (jp i) (hK i).isClosed.measurableSet
      (fun l (x : X) => θ i l x) (hθInt i) (fun l x => hθ i l x)
      (cutoff_tendsto (hK i) (θ i) (hθone i) (hθzero i))
    exact h.congr fun l => by
      congr 1
      rw [Measure.toSignedMeasure_congr (hrest i)]
  · refine ⟨dist, hself, hsym, htri, hseparates, hmassMetric, fun l hl j hj i => ?_⟩
    have hLeft : push (A i l j) = (m.withDensityᵥ (fun x : X => θ i l x * pos i j x)).map incl :=
      map_positiveDensity m (hretInt i l j)
        (fun x => mul_nonneg (hθ i l x).1 (le_max_right _ _)) hincl.measurable
    have hRight : push (B i l) = ((jp i).withDensityᵥ (fun x : X => θ i l x)).map incl :=
      map_positiveDensity (jp i) (hθInt i l) (fun x : X => (hθ i l x).1) hincl.measurable
    exact (congrArg₂ dist hLeft.symm hRight.symm).trans_le
      (hthreshold l j hj i hl)

end PLaplace.Paper.lemSeparation

end
