/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.Separation.Step3
import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! # Separation: Step4 -/

public section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported

namespace PLaplace.Paper.lemSeparation

private theorem factors_nonneg (a b : ℝ) :
    0 ≤ (balanceFactors a b).1 ∧ 0 ≤ (balanceFactors a b).2 := by
  unfold balanceFactors
  split_ifs with h h'
  · exact ⟨div_nonneg h.2.le (h.2.le.trans h.1), zero_le_one⟩
  · exact ⟨zero_le_one, div_nonneg h'.2.le (h'.2.trans h'.1).le⟩
  · exact ⟨le_rfl, le_rfl⟩

private theorem factor_nonneg (P : Problem) (a b : ℝ) (i : Fin 4) :
    0 ≤ pieceFactor P a b i := by
  unfold pieceFactor
  split_ifs
  · exact (factors_nonneg a b).1
  · exact (factors_nonneg a b).2
  · exact zero_le_one

private theorem factors_positive {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (balanceFactors a b).1 = min 1 (b / a) ∧ (balanceFactors a b).2 = min 1 (a / b) := by
  by_cases hab : b ≤ a
  · have hh : b ≤ a ∧ 0 < b := ⟨hab, hb⟩
    rw [balanceFactors, ite_eq_left hh, min_eq_right ((div_le_one ha).mpr hab),
      min_eq_left ((one_le_div hb).mpr hab)]
    exact ⟨rfl, rfl⟩
  · have hab' := lt_of_not_ge hab
    have hn : ¬ (b ≤ a ∧ 0 < b) := fun h => hab h.1
    have hp : a < b ∧ 0 < a := ⟨hab', ha⟩
    rw [balanceFactors, ite_eq_right hn, ite_eq_left hp, min_eq_left ((one_le_div ha).mpr hab'.le),
      min_eq_right ((div_le_one hb).mpr hab'.le)]
    exact ⟨rfl, rfl⟩

private theorem factors_mass {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (balanceFactors a b).1 * a = min a b ∧ (balanceFactors a b).2 * b = min a b := by
  by_cases hab : b ≤ a ∧ 0 < b
  · rw [balanceFactors, ite_eq_left hab, min_eq_right hab.1]
    exact ⟨div_mul_cancel₀ _ (hab.2.trans_le hab.1).ne', one_mul _⟩
  by_cases hba : a < b ∧ 0 < a
  · rw [balanceFactors, ite_eq_right hab, ite_eq_left hba, min_eq_left hba.1.le]
    exact ⟨one_mul _, div_mul_cancel₀ _ (hba.2.trans hba.1).ne'⟩
  · have hz : min a b = 0 := by
      rcases le_total b a with h | h
      · exact (min_eq_right h).trans (le_antisymm (le_of_not_gt fun hh => hab ⟨h, hh⟩) hb)
      · rcases h.eq_or_lt with he | he
        · have hb0 := le_antisymm (le_of_not_gt fun hh => hab ⟨he.ge, hh⟩) hb
          exact (min_eq_left h).trans (he.trans hb0)
        · exact (min_eq_left h).trans (le_antisymm (le_of_not_gt fun hh => hba ⟨he, hh⟩) ha)
    rw [balanceFactors, ite_eq_right hab, ite_eq_right hba, hz]
    exact ⟨zero_mul _, zero_mul _⟩

private theorem balanced_test_limit {a b test : ℕ → ℝ} {a₀ b₀ test₀ C : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (haN : ∀ j, 0 ≤ a j) (hbN : ∀ j, 0 ≤ b j) (ht : Tendsto test atTop (𝓝 test₀))
    (i : Fin 4) (hbound : ∀ j, |test j| ≤ C * (if i = 0 ∨ i = 2 then a j else b j)) :
    Tendsto (fun j => pieceFactor .neumann (a j) (b j) i * test j) atTop
      (𝓝 (pieceFactor .neumann a₀ b₀ i * test₀)) := by
  classical
  by_cases h : 0 < min a₀ b₀
  · obtain ⟨ha₀, hb₀⟩ := lt_min_iff.mp h
    have hpos : ∀ᶠ j in atTop, 0 < a j ∧ 0 < b j :=
      (ha.eventually (lt_mem_nhds ha₀)).and (hb.eventually (lt_mem_nhds hb₀))
    by_cases hi : i = 0 ∨ i = 2
    · have hlim := (tendsto_const_nhds (x := (1 : ℝ))).min (hb.div ha ha₀.ne')
      have ht' := hlim.mul ht
      rw [← (factors_positive ha₀ hb₀).1] at ht'
      rw [show pieceFactor .neumann a₀ b₀ i = (balanceFactors a₀ b₀).1 by simp [pieceFactor, hi]]
      refine ht'.congr' ?_
      filter_upwards [hpos] with j hj
      change min 1 (b j / a j) * test j = _
      simp [pieceFactor, hi, (factors_positive hj.1 hj.2).1]
    · have hlim := (tendsto_const_nhds (x := (1 : ℝ))).min (ha.div hb hb₀.ne')
      have ht' := hlim.mul ht
      rw [← (factors_positive ha₀ hb₀).2] at ht'
      rw [show pieceFactor .neumann a₀ b₀ i = (balanceFactors a₀ b₀).2 by simp [pieceFactor, hi]]
      refine ht'.congr' ?_
      filter_upwards [hpos] with j hj
      change min 1 (a j / b j) * test j = _
      simp [pieceFactor, hi, (factors_positive hj.1 hj.2).2]
  · have ha₀ : 0 ≤ a₀ := le_of_tendsto_of_tendsto' tendsto_const_nhds ha haN
    have hb₀ : 0 ≤ b₀ := le_of_tendsto_of_tendsto' tendsto_const_nhds hb hbN
    have h₀ : min a₀ b₀ = 0 := le_antisymm (le_of_not_gt h) (le_min ha₀ hb₀)
    have hzero : balanceFactors a₀ b₀ = (0, 0) := by
      rcases min_choice a₀ b₀ with he | he
      · simp [balanceFactors, he.symm.trans h₀]
      · simp [balanceFactors, he.symm.trans h₀, not_lt.mpr ha₀]
    have h_w : pieceFactor .neumann a₀ b₀ i = 0 := by simp [pieceFactor, hzero]
    rw [h_w, zero_mul, tendsto_zero_iff_abs_tendsto_zero]
    have hdom (j : ℕ) :
        |pieceFactor .neumann (a j) (b j) i * test j| ≤ C * min (a j) (b j) := by
      rw [abs_mul, abs_of_nonneg (factor_nonneg _ _ _ _)]
      have hh := mul_le_mul_of_nonneg_left (hbound j) (factor_nonneg .neumann (a j) (b j) i)
      refine hh.trans_eq ?_
      rw [mul_left_comm]
      congr 1
      by_cases hi : i = 0 ∨ i = 2
      · simpa [pieceFactor, hi] using (factors_mass (haN j) (hbN j)).1
      · simpa [pieceFactor, hi] using (factors_mass (haN j) (hbN j)).2
    have hmin := tendsto_const_nhds (x := C) |>.mul (ha.min hb)
    rw [h₀, mul_zero] at hmin
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmin
      (fun _ => abs_nonneg _) hdom

open scoped BoundedContinuousFunction in
private theorem integrate_density {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) {g : X → ℝ} (hg : Integrable g μ) (ψ : X →ᵇ ℝ) :
    (∫ᵛ x, ψ x ∂<•(μ.withDensityᵥ g)) = ∫ x, ψ x * g x ∂μ := by
  let μp := μ.withDensity (fun x => ENNReal.ofReal (g x))
  let μm := μ.withDensity (fun x => ENNReal.ofReal (-g x))
  have : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal hg.2
  have : IsFiniteMeasure μm := isFiniteMeasure_withDensity_ofReal hg.neg.2
  have hμ : μ.withDensityᵥ g = μp.toSignedMeasure - μm.toSignedMeasure :=
    withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hg
  have hp : μp.toSignedMeasure.Integrable (fun x => ψ x) := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact ψ.integrable _
  have hm : μm.toSignedMeasure.Integrable (fun x => ψ x) := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact ψ.integrable _
  rw [hμ, VectorMeasure.integral_sub_vectorMeasure hp hm, VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]
  have hpart (g : X → ℝ) (h : Integrable g μ) : Integrable (fun x => ψ x * max (g x) 0) μ := by
    have H := h.sup (integrable_zero _ _ _)
    have : Integrable (fun x => ‖ψ‖ * max (g x) 0) μ := H.const_mul _
    exact this.mono' (ψ.continuous.measurable.aestronglyMeasurable.mul H.1)
      (Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
        exact mul_le_mul_of_nonneg_right (ψ.norm_coe_le_norm _) (le_max_right _ _))
  change (∫ x, ψ x ∂μ.withDensity (fun x => ENNReal.ofReal (g x))) -
    (∫ x, ψ x ∂μ.withDensity (fun x => ENNReal.ofReal (-g x))) = _
  have hgNeg : Integrable (fun x => -g x) μ := hg.neg
  rw [integral_via_part μ hg, integral_via_part μ hgNeg,
    ← integral_sub (hpart g hg) (hpart (fun x => -g x) hgNeg)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change ψ x * max (g x) 0 - ψ x * max (-g x) 0 = _
    rw [← mul_sub]
    congr 1
    exact posPart_sub_negPart (g x)

private theorem variation_real_of_density {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {g : X → ℝ} (hg : Integrable g μ) :
    (SignedMeasure.totalVariation (μ.withDensityᵥ g)).real univ = ∫ x, |g x| ∂μ := by
  rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ hg,
    measureReal_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  simp_rw [← ofReal_norm, Real.norm_eq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hg.abs (Eventually.of_forall fun _ => abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)]

private theorem target_variation {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    {K : Fin 4 → Set ↥(P.carrier Ω)} (hK : ∀ i, IsCompact (K i))
    (hKd : Pairwise (Function.onFun Disjoint K)) (A : Fin 4 → FiniteMeasure ↥(P.carrier Ω))
    (hA : ∀ i, (A i : Measure ↥(P.carrier Ω)) (K i)ᶜ = 0) :
    (separatedCombination P Ω A).totalVariation.real univ =
      ∑ i, (A i : Measure ↥(P.carrier Ω)).real univ := by
  let X := ↥(P.carrier Ω)
  let μp : Measure X := (A 0 : Measure X) + (A 2 : Measure X)
  let μm : Measure X := (A 1 : Measure X) + (A 3 : Measure X)
  have hs : μp ⟂ₘ μm := by
    let B := K 1 ∪ K 3
    have hdis (i : Fin 4) (h₁ : i ≠ 1) (h₃ : i ≠ 3) : B ⊆ (K i)ᶜ := by
      intro x hx hxi
      exact hx.elim (fun h => disjoint_left.mp (hKd h₁) hxi h)
        (fun h => disjoint_left.mp (hKd h₃) hxi h)
    refine ⟨B, (hK 1).isClosed.measurableSet.union (hK 3).isClosed.measurableSet, ?_, ?_⟩
    · change ((A 0 : Measure X) + (A 2 : Measure X)) B = 0
      rw [add_apply, measure_mono_null (hdis 0 (by decide) (by decide)) (hA 0),
        measure_mono_null (hdis 2 (by decide) (by decide)) (hA 2), add_zero]
    · change ((A 1 : Measure X) + (A 3 : Measure X)) Bᶜ = 0
      rw [add_apply, measure_mono_null (compl_subset_compl.mpr subset_union_left) (hA 1),
        measure_mono_null (compl_subset_compl.mpr subset_union_right) (hA 3), add_zero]
  let J : JordanDecomposition X := ⟨μp, μm, hs⟩
  have hJ : separatedCombination P Ω A = J.toSignedMeasure := by
    rw [separatedCombination, Fin.sum_univ_four]
    change (1 : ℝ) • (A 0 : Measure X).toSignedMeasure +
      (-1 : ℝ) • (A 1 : Measure X).toSignedMeasure +
      (1 : ℝ) • (A 2 : Measure X).toSignedMeasure +
      (-1 : ℝ) • (A 3 : Measure X).toSignedMeasure =
      ((A 0 : Measure X) + (A 2 : Measure X)).toSignedMeasure -
        ((A 1 : Measure X) + (A 3 : Measure X)).toSignedMeasure
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    apply VectorMeasure.ext fun E _ => ?_
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    ring
  rw [hJ, SignedMeasure.totalVariation, JordanDecomposition.toJordanDecomposition_toSignedMeasure,
    Fin.sum_univ_four]
  change ((A 0 : Measure X) + (A 2 : Measure X) + ((A 1 : Measure X) + (A 3 : Measure X))).real
      univ = _
  rw [measureReal_add_apply, measureReal_add_apply, measureReal_add_apply]
  ac_rfl

private theorem integral_sum_test {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (A : Fin 4 → FiniteMeasure X) (ψ : BoundedContinuousFunction X ℝ) :
    (∫ᵛ x, ψ x ∂<•(∑ i, separationSign i • (A i : Measure X).toSignedMeasure : SignedMeasure X)) =
      ∑ i, separationSign i * (∫ x, ψ x ∂(A i : Measure X)) := by
  rw [VectorMeasure.integral_finsetSum_vectorMeasure]
  · simp only [VectorMeasure.integral_smul_vectorMeasure,
      VectorMeasure.integral_toSignedMeasure, smul_eq_mul]
  · intro i _
    apply VectorMeasure.Integrable.smul_vectorMeasure
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact ψ.integrable _

private theorem retained_mass {X : Type*} [MeasurableSpace X] (μ α β : Measure X)
    [IsFiniteMeasure μ]
    {A B : Set X} (hB : MeasurableSet B) (hd : Disjoint A B)
    (ha : μ.restrict A = α.restrict A) (hb : μ.restrict B = β.restrict B) :
    μ.real (A ∪ B) = (α.restrict A).real univ + (β.restrict B).real univ := by
  rw [measureReal_union hd hB, ← ha, ← hb, measureReal_restrict_apply_univ,
      measureReal_restrict_apply_univ]

private theorem abs_signed_sum {X : Type*} (r : Fin 4 → X → ℝ) (w : Fin 4 → ℝ)
    (hr : ∀ i x, 0 ≤ r i x) (hw : ∀ i, 0 ≤ w i)
    (hd : Pairwise (Function.onFun Disjoint fun i => Function.support (r i))) (x : X) :
    |∑ i, separationSign i * (w i * r i x)| = ∑ i, w i * r i x := by
  classical
  by_cases hx : ∃ i, r i x ≠ 0
  · obtain ⟨i, hi⟩ := hx
    have hz (k : Fin 4) (hki : k ≠ i) : r k x = 0 := by
      by_contra hn
      exact disjoint_left.mp (hd hki) hn hi
    have hL : (∑ k, separationSign k * (w k * r k x)) = separationSign i * (w i * r i x) :=
      Finset.sum_eq_single i (fun k _ hk => by rw [hz k hk, mul_zero, mul_zero]) (by simp)
    have hR : (∑ k, w k * r k x) = w i * r i x :=
      Finset.sum_eq_single i (fun k _ hk => by rw [hz k hk, mul_zero]) (by simp)
    rw [hL, hR, abs_mul, abs_of_nonneg (mul_nonneg (hw i) (hr i x))]
    simp [separationSign, apply_ite (abs : ℝ → ℝ)]
  · have hh (i : Fin 4) : r i x = 0 := not_not.mp (not_exists.mp hx i)
    simp [hh]

open Classical in
private theorem neighborhood_integral {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    {m : Measure ↥(P.carrier Ω)} {N : Set ↥(P.carrier Ω)}
    (hIntMap : ∀ g : (Fin n → ℝ) → ℝ,
      (∫ x, g x ∂volume.restrict (Ω : Set (Fin n → ℝ))) = ∫ x : ↥(P.carrier Ω), g x ∂m)
    (hNm : MeasurableSet (Subtype.val '' N))
    (φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ))
    {f r : (Fin n → ℝ) → ℝ} {sign w : ℝ}
    (hOn : ∀ x ∈ Subtype.val '' N, sign * f x = w * r x)
    (hSupp : ∀ x : ↥(P.carrier Ω), x ∉ N → r x = 0) :
    (∫ x in (Ω : Set (Fin n → ℝ)) ∩ Subtype.val '' N,
      (if hx : x ∈ closure (Ω : Set (Fin n → ℝ)) then φ ⟨x, hx⟩ else 0) * (sign * f x)) =
      w * ∫ x : ↥(P.carrier Ω), closureTest P Ω φ x * r x ∂m := by
  classical
  let ψ (x : Fin n → ℝ) := (if hx : x ∈ closure (Ω : Set (Fin n → ℝ)) then φ ⟨x, hx⟩ else 0) *
    (sign * f x)
  change (∫ x in (Ω : Set (Fin n → ℝ)) ∩ Subtype.val '' N, ψ x) = _
  rw [inter_comm, ← Measure.restrict_restrict hNm, ← integral_indicator hNm, hIntMap,
    ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x : ↥(P.carrier Ω) => by
    change (Subtype.val '' N).indicator ψ (x : Fin n → ℝ) =
      w * (closureTest P Ω φ x * r x)
    have hx : (x : Fin n → ℝ) ∈ closure (Ω : Set (Fin n → ℝ)) :=
        carrier_subset_closure P Ω x.property
    by_cases hi : x ∈ N
    · have hy := mem_image_of_mem Subtype.val hi
      rw [indicator_of_mem hy]
      dsimp only [ψ, closureTest, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [dite_eq_left hx, hOn x hy, mul_left_comm]
    · have hy : (x : Fin n → ℝ) ∉ Subtype.val '' N := fun ⟨y, hy, he⟩ =>
        hi ((Subtype.ext he : y = x) ▸ hy)
      rw [indicator_of_notMem hy, hSupp x hi, mul_zero, mul_zero]

private theorem integral_abs_signed_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {r : Fin 4 → α → ℝ} {w : Fin 4 → ℝ}
    (hsum : ∀ x, f x = ∑ i, separationSign i * (w i * r i x))
    (hr : ∀ i x, 0 ≤ r i x) (hw : ∀ i, 0 ≤ w i)
    (hdisj : Pairwise (Function.onFun Disjoint fun i => Function.support (r i)))
    (hrInt : ∀ i, Integrable (r i) μ) :
    (∫ x, |f x| ∂μ) = ∑ i, w i * ∫ x, r i x ∂μ := by
  have hEq : (fun x => |f x|) = fun x => ∑ i, w i * r i x := by
    funext x
    rw [hsum x]
    exact abs_signed_sum r w hr hw hdisj x
  rw [hEq, integral_finsetSum _ (fun i _ => (hrInt i).const_mul _)]
  simp only [integral_const_mul]

private theorem norm_mul_integral_bound {n : ℕ} {P : Problem}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {m : Measure ↥(P.carrier Ω)}
    [CompactSpace (closure (Ω : Set (Fin n → ℝ)))]
    (φ : C(closure (Ω : Set (Fin n → ℝ)), ℝ)) {r : ↥(P.carrier Ω) → ℝ}
    (hr : Integrable r m) (hr0 : ∀ x, 0 ≤ r x) :
    |∫ x, closureTest P Ω φ x * r x ∂m| ≤ ‖φ‖ * ∫ x, r x ∂m := by
  rw [← integral_const_mul]
  change ‖∫ x, closureTest P Ω φ x * r x ∂m‖ ≤ _
  refine norm_integral_le_of_norm_le (hr.const_mul ‖φ‖) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hr0 x)]
  exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm _) (hr0 x)

/-- One of the four nonnegative pieces has integral at most the sum over its sign. -/
private theorem integral_le_pair_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r : Fin 4 → α → ℝ} (hr : ∀ i x, 0 ≤ r i x) (hrInt : ∀ i, Integrable (r i) μ) (i : Fin 4) :
    (∫ x, r i x ∂μ) ≤
      if i = 0 ∨ i = 2 then ∫ x, r 0 x + r 2 x ∂μ else ∫ x, r 1 x + r 3 x ∂μ := by
  rw [integral_add (hrInt 0) (hrInt 2), integral_add (hrInt 1) (hrInt 3)]
  fin_cases i
  · exact le_add_of_nonneg_right (integral_nonneg fun x => hr 2 x)
  · exact le_add_of_nonneg_right (integral_nonneg fun x => hr 3 x)
  · exact le_add_of_nonneg_left (integral_nonneg fun x => hr 0 x)
  · exact le_add_of_nonneg_left (integral_nonneg fun x => hr 1 x)

/-- A test integral against the density of a signed sum of the four pieces. -/
private theorem integral_signed_sum_density {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (m : Measure X) {g : X → ℝ} {r : Fin 4 → X → ℝ} {w : Fin 4 → ℝ}
    (hg : Integrable g m) (hr : ∀ i, Integrable (r i) m)
    (hsum : ∀ x, g x = ∑ i, separationSign i * (w i * r i x)) (ψ : BoundedContinuousFunction X ℝ) :
    (∫ᵛ x, ψ x ∂<•(m.withDensityᵥ g)) =
      ∑ i, separationSign i * (w i * ∫ x, ψ x * r i x ∂m) := by
  rw [integrate_density m hg ψ]
  have hEq : (fun x : X => ψ x * g x) =
      fun x => ∑ i, (separationSign i * w i) * (ψ x * r i x) := by
    funext x
    rw [hsum x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hEq, integral_finsetSum _]
  · simp only [integral_const_mul, mul_assoc]
  · intro i _
    exact ((hr i).bdd_mul ψ.continuous.measurable.aestronglyMeasurable
      (Eventually.of_forall fun x => ψ.norm_coe_le_norm x)).const_mul _

/-- Convergence of the masses and against restrictions of functions on the closure is strict
convergence, for both problems. -/
private theorem strictlyConvergent_of_closureTest {n : ℕ} {P : Problem}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {F : ℕ → SignedMeasure ↥(P.carrier Ω)} {lam : SignedMeasure ↥(P.carrier Ω)}
    (hWeak : ∀ φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ),
      Tendsto (fun j => ∫ᵛ x, closureTest P Ω φ x ∂<•(F j)) atTop
        (𝓝 (∫ᵛ x, closureTest P Ω φ x ∂<•lam)))
    (hMass : Tendsto (fun j => (F j).totalVariation univ) atTop (𝓝 (lam.totalVariation univ))) :
    IsStrictlyConvergent P Ω hΩb F lam := by
  cases P with
  | dirichlet =>
    refine ⟨fun φ => ?_, hMass⟩
    let F : C(Fin n → ℝ, ℝ) := ⟨Subtype.val.extend φ (fun _ => 0),
      HasCompactSupport.continuous_extend_zero Ω.isOpen φ.continuous φ.hasCompactSupport⟩
    let Φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ) := F.comp ⟨Subtype.val, continuous_subtypeVal⟩
    have heq : (fun x : Ω => closureTest .dirichlet Ω Φ x) = fun x => φ x := by
      funext x
      exact Subtype.val_injective.extend_apply φ (fun _ => 0) x
    simpa only [heq] using hWeak Φ
  | neumann =>
    refine ⟨fun φ => ?_, hMass⟩
    have heq : (fun x : ↥(Problem.neumann.carrier Ω) => closureTest .neumann Ω φ x) =
        fun x => φ x := rfl
    simpa only [heq] using hWeak φ

private theorem tendsto_eLpNorm_one_sub {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {f g : ℕ → (Fin n → ℝ) → ℝ} (hf : ∀ j, Integrable (f j) μ) (hg : ∀ j, Integrable (g j) μ)
    {c : ENNReal} (hc : c ≠ ⊤)
    (h : Tendsto (fun j => ∫ x, |f j x - g j x| ∂μ) atTop (𝓝 c.toReal)) :
    Tendsto (fun j => eLpNorm (f j - g j) 1 μ) atTop (𝓝 c) := by
  have hEq (j : ℕ) : eLpNorm (f j - g j) 1 μ = ENNReal.ofReal (∫ x, |f j x - g j x| ∂μ) := by
    have hDiff : Integrable (fun x => |f j x - g j x|) μ := ((hf j).sub (hg j)).abs
    rw [eLpNorm_one_eq_lintegral_eNorm ((hf j).sub (hg j)).1,
      ofReal_integral_eq_lintegral_ofReal hDiff (Eventually.of_forall fun _ => abs_nonneg _)]
    simp only [← ofReal_norm, Real.norm_eq_abs, Pi.sub_apply]
  have h' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  simpa only [Function.comp_def, ← hEq, ENNReal.ofReal_toReal hc] using h'

open Classical in
/-- `lem:separation#step4`: the four neighborhood limits, strict
convergence of the balanced data, and convergence of the loss to the variation removed. -/
theorem step4 {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) (hp : 2 < p)
    (K : Fin 4 → Set ↥(P.carrier Ω)) (pieces A : Fin 4 → FiniteMeasure ↥(P.carrier Ω))
    (hsep : IsSeparatedMeasure p hp P Ω hΩb K A)
    (lam lamD : SignedMeasure ↥(P.carrier Ω)) (ε : ℝ) (hε : 0 < ε)
    (f fHat : ℕ → (Fin n → ℝ) → ℝ) (r : ℕ → Fin 4 → (Fin n → ℝ) → ℝ) :
    let X := ↥(P.carrier Ω)
    let Y := ↥(closure (Ω : Set (Fin n → ℝ)))
    let m : Measure X := volume.comap (Subtype.val : X → Fin n → ℝ)
    let μΩ := volume.restrict (Ω : Set (Fin n → ℝ))
    let dens (g : (Fin n → ℝ) → ℝ) : SignedMeasure X := m.withDensityᵥ (fun x => g x)
    let jp := lam.toJordanDecomposition.posPart
    let jm := lam.toJordanDecomposition.negPart
    let N := separationNbhd P Ω K hsep.compact hsep.disjoint
    let a (j : ℕ) := ∫ x, r j 0 x + r j 2 x ∂μΩ
    let b (j : ℕ) := ∫ x, r j 1 x + r j 3 x ∂μΩ
    let a₀ := jp.real (K 0 ∪ K 2)
    let b₀ := jm.real (K 1 ∪ K 3)
    let w (j : ℕ) := pieceFactor P (a j) (b j)
    (∀ i, (if i = 0 ∨ i = 2 then jp else jm).restrict (K i) =
      (pieces i : Measure X).restrict (K i)) →
    (∀ i, (A i : Measure X) = ENNReal.ofReal (pieceFactor P a₀ b₀ i) •
      (pieces i : Measure X).restrict (K i)) →
    separatedCombination P Ω A = lamD →
    lam.totalVariation = lamD.totalVariation + SignedMeasure.totalVariation (lam - lamD) →
    (SignedMeasure.totalVariation (lam - lamD)) univ ≤ ENNReal.ofReal ε →
    (∀ j, MemLp (f j) ⊤ μΩ) → (∀ j, MemLp (fHat j) ⊤ μΩ) →
    IsStrictlyConvergent P Ω hΩb (fun j => dens (f j)) lam →
    (∀ j i, MemLp (r j i) ⊤ μΩ) →
    (∀ j i x, 0 ≤ r j i x) →
    (∀ j, Pairwise (Function.onFun Disjoint fun i => Function.support (r j i))) →
    (∀ i (φ : C(Y, ℝ)), Tendsto (fun j => ∫ x : X, closureTest P Ω φ x * r j i x ∂m)
      atTop (𝓝 (∫ x, closureTest P Ω φ x ∂(pieces i : Measure X).restrict (K i)))) →
    (∀ j x, fHat j x = ∑ i, separationSign i * (w j i * r j i x)) →
    (∀ j i x, x ∈ Subtype.val '' N i → separationSign i * fHat j x = w j i * r j i x) →
    (∀ j i (x : X), x ∉ N i → r j i x = 0) →
    (∀ j, (∫ x, |f j x - fHat j x| ∂μΩ) = (∫ x, |f j x| ∂μΩ) - (∫ x, |fHat j x| ∂μΩ)) →
    (∀ (φ : C(Y, ℝ)) (i : Fin 4), Tendsto (fun j =>
        ∫ x in (Ω : Set (Fin n → ℝ)) ∩ Subtype.val '' N i,
          (if hx : x ∈ closure (Ω : Set (Fin n → ℝ)) then φ ⟨x, hx⟩ else 0) *
            (separationSign i * fHat j x))
      atTop (𝓝 (∫ x, closureTest P Ω φ x ∂(A i : Measure X)))) ∧
    IsStrictlyConvergent P Ω hΩb (fun j => dens (fHat j)) lamD ∧
    Tendsto (fun j => eLpNorm (f j - fHat j) 1 μΩ) atTop
      (𝓝 ((SignedMeasure.totalVariation (lam - lamD)) univ)) ∧
    (SignedMeasure.totalVariation (lam - lamD)) univ ≤ ENNReal.ofReal (2 * ε) := by
  classical
  dsimp only
  intro hrest hA hcomb hTV hTVle hf hfHat hfStrict hrLp hr hdisj hlim hsum hOn hSupp hLoss
  let X := ↥(P.carrier Ω)
  let Y := ↥(closure (Ω : Set (Fin n → ℝ)))
  let m : Measure X := volume.comap (Subtype.val : X → Fin n → ℝ)
  let μΩ := volume.restrict (Ω : Set (Fin n → ℝ))
  let dens (g : (Fin n → ℝ) → ℝ) : SignedMeasure X := m.withDensityᵥ (fun x => g x)
  let jp := lam.toJordanDecomposition.posPart
  let jm := lam.toJordanDecomposition.negPart
  let N := separationNbhd P Ω K hsep.compact hsep.disjoint
  let a (j : ℕ) := ∫ x, r j 0 x + r j 2 x ∂μΩ
  let b (j : ℕ) := ∫ x, r j 1 x + r j 3 x ∂μΩ
  let a₀ := jp.real (K 0 ∪ K 2)
  let b₀ := jm.real (K 1 ∪ K 3)
  let w (j : ℕ) := pieceFactor P (a j) (b j)
  let test (j : ℕ) (i : Fin 4) (φ : C(Y, ℝ)) := ∫ x : X, closureTest P Ω φ x * r j i x ∂m
  let limit (i : Fin 4) (φ : C(Y, ℝ)) :=
    ∫ x, closureTest P Ω φ x ∂(pieces i : Measure X).restrict (K i)
  have : CompactSpace Y := isCompact_iff_compactSpace.mp
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure)
  have hem : MeasurableEmbedding (Subtype.val : X → Fin n → ℝ) := by
    cases P
    · exact MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet
    · exact MeasurableEmbedding.subtypeVal isClosed_closure.measurableSet
  have hmap : m.map (Subtype.val : X → Fin n → ℝ) = μΩ := map_carrier_volume P Ω hΩb hΩL
  have hIntMap (g : (Fin n → ℝ) → ℝ) : (∫ x, g x ∂μΩ) = ∫ x : X, g x ∂m := by
    rw [← hmap]
    exact hem.integral_map g
  have : IsFiniteMeasure μΩ := ⟨by
    change (volume.restrict (Ω : Set (Fin n → ℝ))) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hΩb.measure_lt_top⟩
  have hfInt (j : ℕ) : Integrable (f j) μΩ := (hf j).integrable (by simp)
  have hgInt (j : ℕ) : Integrable (fHat j) μΩ := (hfHat j).integrable (by simp)
  have hrInt (j : ℕ) (i : Fin 4) : Integrable (r j i) μΩ := (hrLp j i).integrable (by simp)
  have hIntX (g : (Fin n → ℝ) → ℝ) (hg : Integrable g μΩ) : Integrable (fun x : X => g x) m :=
    hem.integrable_map_iff.mp (by rwa [hmap])
  have hrIntX (j : ℕ) (i : Fin 4) : Integrable (fun x : X => r j i x) m := hIntX _ (hrInt j i)
  have hTestOne (j : ℕ) (i : Fin 4) : test j i 1 = ∫ x, r j i x ∂μΩ := by
    rw [hIntMap]
    simp [test, closureTest]
  have hLimOne (i : Fin 4) :
      limit i 1 = ((pieces i : Measure X).restrict (K i)).real univ := by
    simp [limit, closureTest]
  have hMPos : a₀ = limit 0 1 + limit 2 1 := by
    rw [hLimOne, hLimOne]
    exact retained_mass jp _ _ (hsep.compact 2).isClosed.measurableSet
      (hsep.disjoint (by decide : (0 : Fin 4) ≠ 2)) (hrest 0) (hrest 2)
  have hMNeg : b₀ = limit 1 1 + limit 3 1 := by
    rw [hLimOne, hLimOne]
    exact retained_mass jm _ _ (hsep.compact 3).isClosed.measurableSet
      (hsep.disjoint (by decide : (1 : Fin 4) ≠ 3)) (hrest 1) (hrest 3)
  have ha : Tendsto a atTop (𝓝 a₀) := by
    rw [hMPos]
    have h := (hlim 0 1).add (hlim 2 1)
    change Tendsto (fun j => test j 0 1 + test j 2 1) _ _ at h
    simpa only [a, hTestOne, integral_add (hrInt _ 0) (hrInt _ 2)] using h
  have hb : Tendsto b atTop (𝓝 b₀) := by
    rw [hMNeg]
    have h := (hlim 1 1).add (hlim 3 1)
    change Tendsto (fun j => test j 1 1 + test j 3 1) _ _ at h
    simpa only [b, hTestOne, integral_add (hrInt _ 1) (hrInt _ 3)] using h
  have hTest (i : Fin 4) (φ : C(Y, ℝ)) :
      Tendsto (fun j => w j i * test j i φ) atTop
        (𝓝 (∫ x, closureTest P Ω φ x ∂(A i : Measure X))) := by
    rw [hA, integral_smul_measure, ENNReal.toReal_ofReal (factor_nonneg _ _ _ _), smul_eq_mul]
    by_cases hP : P = .neumann
    · have hAbs (j : ℕ) : |test j i φ| ≤ ‖φ‖ * (if i = 0 ∨ i = 2 then a j else b j) := by
        have hle : |test j i φ| ≤ ‖φ‖ * (∫ x, r j i x ∂μΩ) := by
          rw [hIntMap]
          exact norm_mul_integral_bound φ (hrIntX j i) (fun x => hr j i x)
        refine hle.trans ?_
        exact mul_le_mul_of_nonneg_left (integral_le_pair_sum (hr j) (hrInt j) i) (norm_nonneg _)
      have ht := balanced_test_limit ha hb
        (fun j => integral_nonneg fun x => add_nonneg (hr j 0 x) (hr j 2 x))
        (fun j => integral_nonneg fun x => add_nonneg (hr j 1 x) (hr j 3 x))
        (hlim i φ) i hAbs
      simpa only [w, hP] using ht
    · simpa only [w, pieceFactor, ite_eq_right hP, one_mul] using hlim i φ
  have hNbhd (i : Fin 4) (φ : C(Y, ℝ)) (j : ℕ) :
      (∫ x in (Ω : Set (Fin n → ℝ)) ∩ Subtype.val '' N i,
        (if hx : x ∈ closure (Ω : Set (Fin n → ℝ)) then φ ⟨x, hx⟩ else 0) *
          (separationSign i * fHat j x)) = w j i * test j i φ := by
    exact neighborhood_integral P Ω hIntMap
      (hem.measurableSet_image.mpr
        ((separationNbhd_spec P Ω K hsep.compact hsep.disjoint).2.1 i).measurableSet)
      φ (hOn j i) (hSupp j i)
  have hNeighborhood (φ : C(Y, ℝ)) (i : Fin 4) := (hTest i φ).congr fun j => (hNbhd i φ j).symm
  have hVol (j : ℕ) : (∫ x, |fHat j x| ∂μΩ) = ∑ i, w j i * test j i 1 := by
    simpa only [hTestOne, w, a, b] using
      integral_abs_signed_sum (hsum j) (hr j) (factor_nonneg P _ _) (hdisj j) (hrInt j)
  have hVolLim : Tendsto (fun j => ∫ x, |fHat j x| ∂μΩ) atTop (𝓝 (lamD.totalVariation.real
      univ)) := by
    have heq : lamD.totalVariation.real univ = ∑ i, (A i : Measure X).real univ := by
      rw [← hcomb]
      exact target_variation P Ω hsep.compact hsep.disjoint A hsep.carried
    rw [heq]
    simp_rw [hVol]
    refine tendsto_finsetSum _ fun i _ => ?_
    simpa [closureTest] using hTest i (1 : C(Y, ℝ))
  have hWeak (φ : C(Y, ℝ)) :
      Tendsto (fun j => ∫ᵛ x, closureTest P Ω φ x ∂<•(dens (fHat j))) atTop
        (𝓝 (∫ᵛ x, closureTest P Ω φ x ∂<•lamD)) := by
    let incl : C(X, Y) := ⟨fun x => ⟨x, carrier_subset_closure P Ω x.property⟩,
      continuous_subtypeVal.subtype_mk _⟩
    let ψ := (BoundedContinuousFunction.mkOfCompact φ).compContinuous incl
    have hFun (j : ℕ) : (∫ᵛ x, ψ x ∂<•(dens (fHat j))) =
        ∑ i, separationSign i * (w j i * test j i φ) :=
      integral_signed_sum_density m (hIntX _ (hgInt j)) (hrIntX j) (fun x => hsum j x) ψ
    change Tendsto (fun j => ∫ᵛ x, ψ x ∂<•(dens (fHat j))) atTop (𝓝 (∫ᵛ x, ψ x ∂<•lamD))
    simp_rw [hFun]
    rw [← hcomb, separatedCombination, integral_sum_test A ψ]
    refine tendsto_finsetSum _ fun i _ => ?_
    exact tendsto_const_nhds.mul (hTest i φ)
  have hTVmass (g : (Fin n → ℝ) → ℝ) (hg : Integrable g μΩ) :
      (dens g).totalVariation.real univ = ∫ x, |g x| ∂μΩ := by
    rw [hIntMap]
    exact variation_real_of_density m (hIntX g hg)
  have hStrictMass :
      Tendsto (fun j => (dens (fHat j)).totalVariation univ) atTop (𝓝 (lamD.totalVariation
          univ)) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hVolLim
    have hSource (j : ℕ) : ENNReal.ofReal (∫ x, |fHat j x| ∂μΩ) =
        (dens (fHat j)).totalVariation univ := by
      rw [← hTVmass _ (hgInt j), measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simpa only [Function.comp_def, hSource, measureReal_def, ENNReal.ofReal_toReal
        (measure_ne_top _ _)] using h
  have hStrict : IsStrictlyConvergent P Ω hΩb (fun j => dens (fHat j)) lamD :=
    strictlyConvergent_of_closureTest hWeak hStrictMass
  have hOrigMass : Tendsto (fun j => (dens (f j)).totalVariation univ) atTop (𝓝
      (lam.totalVariation univ)) := by
    cases P <;> exact hfStrict.2
  have hOrigVol : Tendsto (fun j => ∫ x, |f j x| ∂μΩ) atTop (𝓝 (lam.totalVariation.real univ)) := by
    have ht := (ENNReal.tendsto_toReal (measure_ne_top lam.totalVariation univ)).comp hOrigMass
    change Tendsto (fun j => (dens (f j)).totalVariation.real univ) atTop _ at ht
    simp_rw [hTVmass _ (hfInt _)] at ht
    exact ht
  have hRemoved : lam.totalVariation.real univ - lamD.totalVariation.real univ =
      (SignedMeasure.totalVariation (lam - lamD)).real univ := by
    have hh := congrArg (fun m' : Measure X => m'.real univ) hTV
    rw [measureReal_add_apply] at hh
    exact sub_eq_of_eq_add' hh
  have hLossLim : Tendsto (fun j => ∫ x, |f j x - fHat j x| ∂μΩ) atTop
      (𝓝 ((SignedMeasure.totalVariation (lam - lamD)).real univ)) := by
    rw [← hRemoved]
    exact (hOrigVol.sub hVolLim).congr (fun j => (hLoss j).symm)
  have hLossEN : Tendsto (fun j => eLpNorm (f j - fHat j) 1 μΩ) atTop
      (𝓝 ((SignedMeasure.totalVariation (lam - lamD)) univ)) := by
    exact tendsto_eLpNorm_one_sub hfInt hgInt (measure_ne_top _ _) hLossLim
  exact ⟨hNeighborhood, hStrict, hLossEN, hTVle.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

end PLaplace.Paper.lemSeparation

end
