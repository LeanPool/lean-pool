/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgeLaw

/-! # Separation of bridge blocks -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace PathLaws.DL

/-- Two finite blocks of continuous paths become uniformly separated when the
upper block is shifted to infinity. This is the compactness step for the
row-removal limit used in Dauvergne–Virág, Lemma 3.2 and equation (17). -/
theorem eventually_upper_bridge_block_separated {k m : ℕ} (T : ℝ≥0)
    (X : Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (Y : Fin m → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ i j u, X i u < Y j u + n := by
  -- There are finitely many pairs of rows.
  simp only [Filter.eventually_all]
  intro i j
  -- Supremum norms bound each pair uniformly over the compact interval.
  obtain ⟨N, hN⟩ := exists_nat_gt (‖X i‖ + ‖Y j‖)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  intro u
  have hx := (X i).apply_le_norm u
  have hy := (Y j).neg_norm_le_apply u
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- After a sufficiently large common shift, full strict order is exactly
internal strict order in both blocks. This is the event step for the row
removal in Dauvergne–Virág, Lemma 3.2 and equation (17). -/
theorem eventually_upper_bridge_block_order_iff {k m : ℕ} (T : ℝ≥0)
    (X : Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (Y : Fin m → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      (∀ u, StrictMono (fun i => (Fin.append X (fun j => Y j + ContinuousMap.const _ (n : ℝ)) i) u))
        ↔
      (∀ u, StrictMono (fun i => X i u)) ∧ (∀ u, StrictMono (fun j => Y j u)) := by
  filter_upwards [eventually_upper_bridge_block_separated T X Y] with n hn
  constructor
  · intro h
    constructor
    · intro u i j hij
      have h' := h u (show (Fin.castAdd m i : Fin (k+m)) < Fin.castAdd m j by
        simpa only [Fin.lt_def, Fin.val_castAdd] using hij)
      simpa only [Fin.append_left] using h'
    · intro u i j hij
      have h' := h u (show (Fin.natAdd k i : Fin (k+m)) < Fin.natAdd k j by
        simpa only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left] using hij)
      simpa only [Fin.append_right, ContinuousMap.add_apply, ContinuousMap.const_apply,
        add_lt_add_iff_right] using h'
  · rintro ⟨hx, hy⟩ u i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left]
        exact hx u (by simpa only [Fin.lt_def, Fin.val_castAdd] using hij)
      | right j =>
        simp only [Fin.append_left, Fin.append_right, ContinuousMap.add_apply,
          ContinuousMap.const_apply]
        exact hn i j u
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        have : False := by
          simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij
          omega
        exact this.elim
      | right j =>
        simp only [Fin.append_right, ContinuousMap.add_apply, ContinuousMap.const_apply,
          add_lt_add_iff_right]
        exact hy u (by simpa only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left] using hij)

/-- Bounded projected tests converge under the unshifted product by
`eventually_upper_bridge_block_order_iff` and dominated convergence. -/
theorem tendsto_upper_bridge_block_test {k m : ℕ} (T : ℝ≥0)
    (P : Measure (Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ))) [IsProbabilityMeasure P]
    (Q : Measure (Fin m → C(Icc (0 : ℝ) (T : ℝ), ℝ))) [IsProbabilityMeasure Q]
    (F : BoundedContinuousFunction (Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ)) ℝ) :
    let A := fun n : ℕ => {p : (Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ)) ×
        (Fin m → C(Icc (0 : ℝ) (T : ℝ), ℝ)) |
      ∀ u, StrictMono (fun i => (Fin.append p.1
        (fun j => p.2 j + ContinuousMap.const _ (n : ℝ)) i) u)}
    let E := {p : (Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ)) ×
        (Fin m → C(Icc (0 : ℝ) (T : ℝ), ℝ)) |
      (∀ u, StrictMono (fun i => p.1 i u)) ∧ ∀ u, StrictMono (fun j => p.2 j u)}
    (∀ n, Integrable (fun p => F p.1) ((P.prod Q).restrict (A n))) ∧
    Integrable (fun p => F p.1) ((P.prod Q).restrict E) ∧
    Tendsto (fun n => ∫ p in A n, F p.1 ∂(P.prod Q)) atTop
      (𝓝 (∫ p in E, F p.1 ∂(P.prod Q))) := by
  intro A E
  -- The full-order event is measurable after the continuous coordinatewise shift.
  have hA (n : ℕ) : MeasurableSet (A n) := by
    apply measurableSet_ordered_paths.preimage
    apply Measurable.of_eval
    intro i
    induction i using Fin.addCases with
    | left i =>
      simpa only [Fin.append_left, Function.comp_def] using (measurable_pi_apply i).comp
        measurable_fst
    | right i =>
      simp only [Fin.append_right]
      exact ((measurable_pi_apply i).comp measurable_snd).add measurable_const
  have hE : MeasurableSet E := by
    exact (measurableSet_ordered_paths.preimage measurable_fst).inter
      (measurableSet_ordered_paths.preimage measurable_snd)
  -- Boundedness supplies integrability on each restricted product.
  have hF : Integrable (fun p => F p.1) (P.prod Q) :=
    Integrable.of_bound (F.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      ‖F‖ (Eventually.of_forall fun p => F.norm_coe_le_norm p.1)
  refine ⟨fun _ => hF.integrableOn, hF.integrableOn, ?_⟩
  -- Apply dominated convergence to the eventually constant indicators.
  simp only [← integral_indicator (hA _), ← integral_indicator hE]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
  · exact fun n => ((F.continuous.measurable.comp measurable_fst).indicator (hA
    n)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => Eventually.of_forall fun p =>
      (norm_indicator_le_norm_self _ _).trans (F.norm_coe_le_norm p.1)
  · apply Eventually.of_forall
    intro p
    apply tendsto_const_nhds.congr'
    filter_upwards [PathLaws.DL.eventually_upper_bridge_block_order_iff T p.1 p.2] with n hn
    by_cases he : p ∈ E
    · have ha : p ∈ A n := hn.mpr he
      simp only [indicator_of_mem he, indicator_of_mem ha]
    · have ha : p ∉ A n := fun h => he (hn.mp h)
      simp only [indicator_of_notMem he, indicator_of_notMem ha]

/-- Independent block restrictions factor the limiting projected integral,
by `integral_prod_mul` and `measurableSet_ordered_paths`. -/
theorem upper_bridge_block_test_factor {k m : ℕ} (T : ℝ≥0)
    (P : Measure (Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ))) [IsProbabilityMeasure P]
    (Q : Measure (Fin m → C(Icc (0 : ℝ) (T : ℝ), ℝ))) [IsProbabilityMeasure Q]
    (F : BoundedContinuousFunction (Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ)) ℝ) :
    let E := {p : (Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ)) ×
        (Fin m → C(Icc (0 : ℝ) (T : ℝ), ℝ)) |
      (∀ u, StrictMono (fun i => p.1 i u)) ∧ ∀ u, StrictMono (fun j => p.2 j u)}
    let L := {p : Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ) | ∀ u, StrictMono (fun i => p i u)}
    let U := {p : Fin m → C(Icc (0 : ℝ) (T : ℝ), ℝ) | ∀ u, StrictMono (fun i => p i u)}
    Integrable (fun p => F p.1) ((P.prod Q).restrict E) ∧
    Integrable F (P.restrict L) ∧ Integrable (fun _ => (1 : ℝ)) (Q.restrict U) ∧
    (∫ p in E, F p.1 ∂(P.prod Q)) = (∫ p in L, F p ∂P) * (∫ _ in U, (1 : ℝ) ∂Q) := by
  intro E L U
  have hL : MeasurableSet L := measurableSet_ordered_paths
  have hU : MeasurableSet U := measurableSet_ordered_paths
  have hE : MeasurableSet E := (hL.preimage measurable_fst).inter (hU.preimage measurable_snd)
  -- Boundedness supplies integrability on each restricted product.
  have hF : Integrable (fun p => F p.1) (P.prod Q) :=
    Integrable.of_bound (F.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      ‖F‖ (Eventually.of_forall fun p => F.norm_coe_le_norm p.1)
  refine ⟨hF.integrableOn, (F.integrable (μ := P)).integrableOn, (integrable_const (μ := Q) (1 :
    ℝ)).integrableOn, ?_⟩
  -- Independence separates the two indicator factors.
  rw [← integral_indicator hE, ← integral_indicator hL, ← integral_indicator hU,
    ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with p
  have he : p ∈ E ↔ p.1 ∈ L ∧ p.2 ∈ U := Iff.rfl
  by_cases hl : p.1 ∈ L <;> by_cases hu : p.2 ∈ U <;>
    simp [Set.indicator, he, hl, hu]

/-- A constant path shift adds the same constant to both bridge endpoints,
by the affine construction `brownianBridgePath` and `brownianBridgeLaw`. -/
theorem map_brownianBridge_add_const {a b : ℝ} (h : a < b) (x y c : ℝ) :
    (brownianBridgeLaw h x y standardWienerPathLaw : Measure C(Icc a b, ℝ)).map
      (fun p => p + ContinuousMap.const _ c) =
    (brownianBridgeLaw h (x+c) (y+c) standardWienerPathLaw : Measure C(Icc a b, ℝ)) := by
  have hm : Measurable (fun p : C(Icc a b, ℝ) => p + ContinuousMap.const _ c) :=
    measurable_id.add measurable_const
  -- Both laws are generated from the same Wiener path.
  change ((standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map (brownianBridgePath h x y)).map _ =
    (standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map (brownianBridgePath h (x+c) (y+c))
  rw [Measure.map_map hm (measurable_brownianBridgePath h x y)]
  apply Measure.map_congr
  filter_upwards with w
  ext u
  change (w ⟨u.1-a, sub_nonneg.mpr u.2.1⟩ - (u.1-a)/(b-a)*w ⟨b-a, sub_nonneg.mpr h.le⟩ + x +
    (u.1-a)/(b-a)*(y-x)) + c =
    w ⟨u.1-a, sub_nonneg.mpr u.2.1⟩ - (u.1-a)/(b-a)*w ⟨b-a, sub_nonneg.mpr h.le⟩ + (x+c) +
      (u.1-a)/(b-a)*((y+c)-(x+c))
  ring

/-- Coordinatewise constant shifts transport the free bridge product to the
product with shifted endpoints, by `map_brownianBridge_add_const` and
`Measure.pi_map_pi`. -/
theorem map_brownianBridge_product_add_const {n : ℕ} {a b : ℝ} (h : a < b)
    (x y : Fin n → ℝ) (c : Fin n → ℝ) :
    (Measure.pi fun i => (brownianBridgeLaw h (x i) (y i) standardWienerPathLaw :
      Measure C(Icc a b, ℝ))).map (fun p i => p i + ContinuousMap.const _ (c i)) =
    Measure.pi (fun i => (brownianBridgeLaw h (x i + c i) (y i + c i)
      standardWienerPathLaw : Measure C(Icc a b, ℝ))) := by
  rw [Measure.pi_map_pi (f := fun i (p : C(Icc a b, ℝ)) => p + ContinuousMap.const _ (c i)) (fun i
    => (measurable_id.add
    (measurable_const : Measurable (fun _ : C(Icc a b, ℝ) =>
      ContinuousMap.const _ (c i)))).aemeasurable)]
  congr 1
  funext i
  exact map_brownianBridge_add_const h (x i) (y i) (c i)

/-- If both independent blocks have positive order mass, normalized bounded
projected tests converge to the normalized lower-block test. This combines
`tendsto_upper_bridge_block_test` and `upper_bridge_block_test_factor`. -/
theorem tendsto_upper_bridge_block_normalized_test {k m : ℕ} (T : ℝ≥0)
    (P : Measure (Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ))) [IsProbabilityMeasure P]
    (Q : Measure (Fin m → C(Icc (0 : ℝ) (T : ℝ), ℝ))) [IsProbabilityMeasure Q]
    (hP : 0 < P {p | ∀ u, StrictMono (fun i => p i u)})
    (hQ : 0 < Q {p | ∀ u, StrictMono (fun i => p i u)})
    (F : BoundedContinuousFunction (Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ)) ℝ) :
    let A := fun n : ℕ => {p : (Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ)) ×
        (Fin m → C(Icc (0 : ℝ) (T : ℝ), ℝ)) |
      ∀ u, StrictMono (fun i => (Fin.append p.1
        (fun j => p.2 j + ContinuousMap.const _ (n : ℝ)) i) u)}
    let L := {p : Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ) | ∀ u, StrictMono (fun i => p i u)}
    (∀ n, Integrable (fun p => F p.1) ((P.prod Q).restrict (A n)) ∧
      Integrable (fun _ => (1 : ℝ)) ((P.prod Q).restrict (A n))) ∧
    Integrable F (P.restrict L) ∧ Integrable (fun _ => (1 : ℝ)) (P.restrict L) ∧
    Tendsto (fun n => (∫ p in A n, F p.1 ∂(P.prod Q)) /
      (∫ _ in A n, (1 : ℝ) ∂(P.prod Q))) atTop
      (𝓝 ((∫ p in L, F p ∂P) / (∫ _ in L, (1 : ℝ) ∂P))) := by
  intro A L
  refine ⟨fun n => ⟨(tendsto_upper_bridge_block_test T P Q F).1 n,
    (integrable_const (μ := P.prod Q) (1 : ℝ)).integrableOn⟩,
    (F.integrable (μ := P)).integrableOn,
    (integrable_const (μ := P) (1 : ℝ)).integrableOn, ?_⟩
  let U := {p : Fin m → C(Icc (0 : ℝ) (T : ℝ), ℝ) | ∀ u, StrictMono (fun i => p i u)}
  -- Apply the bounded-test limit also to the constant-one test.
  have hnum := (tendsto_upper_bridge_block_test T P Q F).2.2
  have hden := (tendsto_upper_bridge_block_test T P Q (1 : BoundedContinuousFunction _ ℝ)).2.2
  have hfactor := (upper_bridge_block_test_factor T P Q F).2.2.2
  have hfactor1 := (upper_bridge_block_test_factor T P Q (1 : BoundedContinuousFunction _ ℝ)).2.2.2
  dsimp only at hnum hfactor
  simp only [BoundedContinuousFunction.coe_one, Pi.one_apply] at hden hfactor1
  rw [hfactor] at hnum
  rw [hfactor1] at hden
  -- Positive finite masses give nonzero real normalizers.
  have hP' : (∫ _ in L, (1 : ℝ) ∂P) ≠ 0 := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    exact (ENNReal.toReal_pos hP.ne' (measure_ne_top _ _)).ne'
  have hQ' : (∫ _ in U, (1 : ℝ) ∂Q) ≠ 0 := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    exact (ENNReal.toReal_pos hQ.ne' (measure_ne_top _ _)).ne'
  -- Divide the limits and cancel the upper-block mass.
  have h := hnum.div hden (mul_ne_zero hP' hQ')
  have heq : ((∫ p in L, F p ∂P) * (∫ _ in U, (1 : ℝ) ∂Q)) /
      ((∫ _ in L, (1 : ℝ) ∂P) * (∫ _ in U, (1 : ℝ) ∂Q)) =
      (∫ p in L, F p ∂P) / (∫ _ in L, (1 : ℝ) ∂P) := by
    exact mul_div_mul_right _ _ hQ'
  rw [heq] at h
  exact h

/-- Appending independent finite products gives the product indexed by the
combined ranks, by `measurePreserving_sumPiEquivProdPi_symm` and
`measurePreserving_piCongrLeft`. -/
theorem map_append_pi_product {k m : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Fin (k + m) → Measure α) [∀ i, SigmaFinite (μ i)] :
    ((Measure.pi fun i : Fin k => μ (Fin.castAdd m i)).prod
      (Measure.pi fun j : Fin m => μ (Fin.natAdd k j))).map
      (fun p => Fin.append p.1 p.2) = Measure.pi μ := by
  -- Split the sum-index product and reindex it by the combined ranks.
  let e : Fin k ⊕ Fin m ≃ Fin (k+m) := finSumFinEquiv
  have h₁ := measurePreserving_sumPiEquivProdPi_symm (fun i => μ (e i))
  have h₂ := measurePreserving_piCongrLeft μ e
  have h : MeasurePreserving (fun p : (Fin k → α) × (Fin m → α) => Fin.append p.1 p.2)
      ((Measure.pi fun i : Fin k => μ (Fin.castAdd m i)).prod
      (Measure.pi fun j : Fin m => μ (Fin.natAdd k j))) (Measure.pi μ) := by
    convert h₂.comp h₁ using 1
    funext p i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp only [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    cases j <;> simp [e, MeasurableEquiv.coe_sumPiEquivProdPi_symm, Fin.append_left,
      Fin.append_right]
    · rfl
  exact h.map_eq

/-- The normalized projected tests converge for two bridge products with
strictly ordered endpoints, by `ordered_bridge_paths_pos` and
`tendsto_upper_bridge_block_normalized_test`. -/
theorem tendsto_upper_brownian_bridge_block_normalized_test {k m : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : Fin k → ℝ) (v w : Fin m → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (hv : StrictMono v) (hw : StrictMono w)
    (F : BoundedContinuousFunction (Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ)) ℝ) :
    let P := Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
    let Q := Measure.pi fun i => (brownianBridgeLaw hT (v i) (w i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
    let A := fun n : ℕ => {p : (Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ)) ×
        (Fin m → C(Icc (0 : ℝ) (T : ℝ), ℝ)) |
      ∀ u, StrictMono (fun i => (Fin.append p.1
        (fun j => p.2 j + ContinuousMap.const _ (n : ℝ)) i) u)}
    let L := {p : Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ) | ∀ u, StrictMono (fun i => p i u)}
    (∀ n, Integrable (fun p => F p.1) ((P.prod Q).restrict (A n)) ∧
      Integrable (fun _ => (1 : ℝ)) ((P.prod Q).restrict (A n))) ∧
    Integrable F (P.restrict L) ∧ Integrable (fun _ => (1 : ℝ)) (P.restrict L) ∧
    Tendsto (fun n => (∫ p in A n, F p.1 ∂(P.prod Q)) /
      (∫ _ in A n, (1 : ℝ) ∂(P.prod Q))) atTop
      (𝓝 ((∫ p in L, F p ∂P) / (∫ _ in L, (1 : ℝ) ∂P))) := by
  intro P Q A L
  have hP : 0 < P L := ordered_bridge_paths_pos T hT x y hx hy
  have hQ : 0 < Q {p | ∀ u, StrictMono (fun i => p i u)} :=
    ordered_bridge_paths_pos T hT v w hv hw
  exact tendsto_upper_bridge_block_normalized_test T P Q hP hQ F

/-- The appended shifted sample has the independent bridge product with
shifted upper endpoints, by `map_append_pi_product` and
`map_brownianBridge_product_add_const`. -/
theorem map_append_shifted_brownianBridge_product {k m : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : Fin k → ℝ) (v w : Fin m → ℝ) (c : ℝ) :
    let P := Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
    let Q := Measure.pi fun i => (brownianBridgeLaw hT (v i) (w i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (P.prod Q).map (fun p => Fin.append p.1 (fun j => p.2 j + ContinuousMap.const _ c)) =
    Measure.pi (fun i => (brownianBridgeLaw hT
      (Fin.append x (fun j => v j + c) i) (Fin.append y (fun j => w j + c) i)
      standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))) := by
  intro P Q
  let S := fun p : Fin m → C(Icc (0 : ℝ) (T : ℝ), ℝ) => fun j => p j + ContinuousMap.const _ c
  let B := fun p : (Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ)) ×
      (Fin m → C(Icc (0 : ℝ) (T : ℝ), ℝ)) => Fin.append p.1 p.2
  -- Shift the upper product and append it to the unchanged lower product.
  have hS : Measurable S := by
    apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply j).add measurable_const
  have hB : Measurable B := by
    apply Measurable.of_eval
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [B, Fin.append_left, Function.comp_def] using
        (measurable_pi_apply i).comp measurable_fst
    | right i => simpa only [B, Fin.append_right, Function.comp_def] using
        (measurable_pi_apply i).comp measurable_snd
  have hQ : Q.map S = Measure.pi (fun i => (brownianBridgeLaw hT (v i + c) (w i + c)
      standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))) := by
    exact map_brownianBridge_product_add_const hT v w (fun _ => c)
  have hp := map_append_pi_product (fun i : Fin (k+m) => (brownianBridgeLaw hT
      (Fin.append x (fun j => v j + c) i) (Fin.append y (fun j => w j + c) i)
      standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))
  simp only [Fin.append_left, Fin.append_right] at hp
  change (P.prod Q).map (B ∘ Prod.map id S) = _
  rw [← Measure.map_map hB (measurable_id.prodMap hS), ← Measure.map_prod_map P Q measurable_id hS,
    Measure.map_id, hQ]
  exact hp

/-- Restricting the common sample to full strict order and mapping it gives
`orderedBridgeRestricted`, by `map_append_shifted_brownianBridge_product`
and `Measure.restrict_map`. -/
theorem map_restricted_shifted_bridge_blocks {k m : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : Fin k → ℝ) (v w : Fin m → ℝ) (c : ℝ) :
    let P := Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
    let Q := Measure.pi fun i => (brownianBridgeLaw hT (v i) (w i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
    let G := fun p : (Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ)) ×
        (Fin m → C(Icc (0 : ℝ) (T : ℝ), ℝ)) =>
      Fin.append p.1 (fun j => p.2 j + ContinuousMap.const _ c)
    let E := {p : Fin (k+m) → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
      ∀ u, StrictMono (fun i => p i u)}
    ((P.prod Q).restrict (G ⁻¹' E)).map G =
      orderedBridgeRestricted T hT (Fin.append x (fun j => v j + c))
        (Fin.append y (fun j => w j + c)) := by
  intro P Q G E
  have hG : Measurable G := by
    apply Measurable.of_eval
    intro i
    induction i using Fin.addCases with
    | left i =>
      simpa only [G, Fin.append_left, Function.comp_def] using
        (measurable_pi_apply i).comp measurable_fst
    | right i =>
      simp only [G, Fin.append_right]
      exact ((measurable_pi_apply i).comp measurable_snd).add measurable_const
  -- Restriction commutes with mapping through the shifted sample.
  have hE : MeasurableSet E := measurableSet_ordered_paths
  rw [← Measure.restrict_map hG hE]
  change ((P.prod Q).map G).restrict E = _
  rw [map_append_shifted_brownianBridge_product T hT x y v w c]
  rfl

/-- Shifting all upper endpoints by a nonnegative constant preserves order,
as in the endpoint shift used in Dauvergne–Virág, Lemma 3.2. -/
theorem strictMono_append_shift {k m : ℕ} (x : Fin k → ℝ) (v : Fin m → ℝ)
    (h : StrictMono (Fin.append x v)) (c : ℝ) (hc : 0 ≤ c) :
    StrictMono (Fin.append x (fun j => v j + c)) := by
  intro i j hij
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simpa only [Fin.append_left] using h hij
    | right j =>
      have hh := h hij
      simp only [Fin.append_left, Fin.append_right] at hh ⊢
      linarith
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      have : False := by
        simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij
        omega
      exact this.elim
    | right j =>
      have hh := h hij
      simp only [Fin.append_right, add_lt_add_iff_right] at hh ⊢
      exact hh

/-- The lower projection of the actual ordered bridge kernel is the normalized
restriction of the common two-block sample, by
`map_restricted_shifted_bridge_blocks` and `orderedBrownianBridgeKernel`. -/
theorem map_orderedBridgeKernel_lower_block {k m : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : Fin k → ℝ) (v w : Fin m → ℝ) (c : ℝ)
    (hy : StrictMono (Fin.append y (fun j => w j + c))) :
    let P := Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
    let Q := Measure.pi fun i => (brownianBridgeLaw hT (v i) (w i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
    let G := fun p : (Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ)) ×
        (Fin m → C(Icc (0 : ℝ) (T : ℝ), ℝ)) =>
      Fin.append p.1 (fun j => p.2 j + ContinuousMap.const _ c)
    let E := {p : Fin (k+m) → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
      ∀ u, StrictMono (fun i => p i u)}
    let A := G ⁻¹' E
    (orderedBrownianBridgeKernel T hT (Fin.append x (fun j => v j + c))
      ⟨Fin.append y (fun j => w j + c), hy⟩).map (fun p i => p (Fin.castAdd m i)) =
    ((P.prod Q) A)⁻¹ • ((P.prod Q).restrict A).map Prod.fst := by
  intro P Q G E A
  have hG : Measurable G := by
    apply Measurable.of_eval
    intro i
    induction i using Fin.addCases with
    | left i =>
      simpa only [G, Fin.append_left, Function.comp_def] using
        (measurable_pi_apply i).comp measurable_fst
    | right i =>
      simp only [G, Fin.append_right]
      exact ((measurable_pi_apply i).comp measurable_snd).add measurable_const
  let R := fun p : Fin (k+m) → C(Icc (0 : ℝ) (T : ℝ), ℝ) => fun i : Fin k => p (Fin.castAdd m i)
  have hR : Measurable R := by
    apply Measurable.of_eval
    intro i
    exact measurable_pi_apply _
  -- Transfer both the restricted law and its total mass.
  have ht := map_restricted_shifted_bridge_blocks T hT x y v w c
  change ((P.prod Q).restrict A).map G = _ at ht
  have hm : orderedBridgeRestricted T hT (Fin.append x (fun j => v j+c))
      (Fin.append y (fun j => w j+c)) univ = (P.prod Q) A := by
    rw [← ht, Measure.map_apply hG MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  change (((orderedBridgeRestricted T hT (Fin.append x (fun j => v j+c))
      (Fin.append y (fun j => w j+c))) univ)⁻¹ •
      orderedBridgeRestricted T hT (Fin.append x (fun j => v j+c))
      (Fin.append y (fun j => w j+c))).map R = _
  rw [hm, ← ht, Measure.map_smul (hf := hR.aemeasurable), Measure.map_map hR hG]
  have hRG : R ∘ G = Prod.fst := by
    funext p i
    simp only [Function.comp_apply, R, G, Fin.append_left]
  rw [hRG]

private theorem integral_normalized_map_restrict {α β : Type*} [MeasurableSpace α] [MeasurableSpace
  β] [TopologicalSpace β]
    [BorelSpace β] (μ : Measure α) (A : Set α) (f : α → β) (hf : Measurable f)
    (F : BoundedContinuousFunction β ℝ) :
    Integrable F ((μ A)⁻¹ • (μ.restrict A).map f) →
    Integrable (fun z => F (f z)) (μ.restrict A) →
    Integrable (fun _ => (1 : ℝ)) (μ.restrict A) →
    (∫ z, F z ∂((μ A)⁻¹ • (μ.restrict A).map f)) =
      (∫ z in A, F (f z) ∂μ) / (∫ _ in A, (1 : ℝ) ∂μ) := by
  intro _ _ _
  rw [integral_smul_measure, integral_map hf.aemeasurable F.continuous.aestronglyMeasurable]
  simp only [setIntegral_const, smul_eq_mul, mul_one, ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

/-- Sending the upper endpoints of an ordered Brownian bridge product to
infinity removes those rows weakly, leaving the literal lower ordered bridge
law. This supplies the row-removal step in Dauvergne–Virág, Lemma 3.2 and
equation (17), using `map_orderedBridgeKernel_lower_block` and
`tendsto_upper_brownian_bridge_block_normalized_test`. -/
theorem tendsto_orderedBrownianBridgeKernel_upper_rows {k m : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : Fin k → ℝ) (v w : Fin m → ℝ)
    (hx : StrictMono (Fin.append x v)) (hy : StrictMono (Fin.append y w)) :
    ∃ (hy₀ : StrictMono y) (hyₙ : ∀ n : ℕ, StrictMono (Fin.append y (fun j => w j + n)))
      (K : ℕ → ProbabilityMeasure (Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ)))
      (L : ProbabilityMeasure (Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ))),
      (∀ n, (K n : Measure _) = (orderedBrownianBridgeKernel T hT
        (Fin.append x (fun j => v j + n)) ⟨_, hyₙ n⟩).map
          (fun p i => p (Fin.castAdd m i))) ∧
      (L : Measure _) = orderedBrownianBridgeKernel T hT x ⟨y, hy₀⟩ ∧
      Tendsto K atTop (𝓝 L) := by
  -- Restrict the original ordered endpoint vectors to their two blocks.
  have hx₀ : StrictMono x := by
    intro i j hij
    have hh := hx (show (Fin.castAdd m i : Fin (k+m)) < Fin.castAdd m j by
      simpa only [Fin.lt_def, Fin.val_castAdd] using hij)
    simpa only [Fin.append_left] using hh
  have hy₀ : StrictMono y := by
    intro i j hij
    have hh := hy (show (Fin.castAdd m i : Fin (k+m)) < Fin.castAdd m j by
      simpa only [Fin.lt_def, Fin.val_castAdd] using hij)
    simpa only [Fin.append_left] using hh
  have hv : StrictMono v := by
    intro i j hij
    have hh := hx (show (Fin.natAdd k i : Fin (k+m)) < Fin.natAdd k j by
      simpa only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left] using hij)
    simpa only [Fin.append_right] using hh
  have hw : StrictMono w := by
    intro i j hij
    have hh := hy (show (Fin.natAdd k i : Fin (k+m)) < Fin.natAdd k j by
      simpa only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left] using hij)
    simpa only [Fin.append_right] using hh
  -- Each shifted full endpoint vector remains strictly ordered.
  let hxₙ (n : ℕ) := strictMono_append_shift x v hx n (Nat.cast_nonneg n)
  let hyₙ (n : ℕ) := strictMono_append_shift y w hy n (Nat.cast_nonneg n)
  let R := fun p : Fin (k+m) → C(Icc (0 : ℝ) (T : ℝ), ℝ) => fun i : Fin k => p (Fin.castAdd m i)
  let K (n : ℕ) : ProbabilityMeasure _ :=
    ProbabilityMeasure.map (⟨orderedBrownianBridgeKernel T hT (Fin.append x (fun j => v j + n)) ⟨_,
      hyₙ n⟩,
      (orderedBrownianBridgeKernel_isMarkov T hT _ (hxₙ n)).isProbabilityMeasure _⟩ :
      ProbabilityMeasure (Fin (k+m) → C(Icc (0 : ℝ) (T : ℝ), ℝ))) R
  let L : ProbabilityMeasure _ := ⟨orderedBrownianBridgeKernel T hT x ⟨y, hy₀⟩,
    (orderedBrownianBridgeKernel_isMarkov T hT x hx₀).isProbabilityMeasure _⟩
  refine ⟨hy₀, hyₙ, K, L, fun _ => rfl, rfl, ?_⟩
  -- Test weak convergence with arbitrary bounded continuous lower-block functions.
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  let P := Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
    Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
  let Q := Measure.pi fun i => (brownianBridgeLaw hT (v i) (w i) standardWienerPathLaw :
    Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
  let A := fun n : ℕ => {p : (Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ)) ×
      (Fin m → C(Icc (0 : ℝ) (T : ℝ), ℝ)) |
      ∀ u, StrictMono (fun i => (Fin.append p.1
        (fun j => p.2 j + ContinuousMap.const _ (n : ℝ)) i) u)}
  let E := {p : Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ) | ∀ u, StrictMono (fun i => p i u)}
  have htest := (tendsto_upper_brownian_bridge_block_normalized_test T hT x y v w hx₀ hy₀ hv hw
    F).2.2.2
  change Tendsto (fun n => (∫ p in A n, F p.1 ∂(P.prod Q)) /
      (∫ _ in A n, (1 : ℝ) ∂(P.prod Q))) atTop
      (𝓝 ((∫ p in E, F p ∂P) / (∫ _ in E, (1 : ℝ) ∂P))) at htest
  -- Identify the actual kernels with normalized restrictions of the common sample.
  have hK (n : ℕ) : (K n : Measure _) = ((P.prod Q) (A n))⁻¹ •
      ((P.prod Q).restrict (A n)).map Prod.fst := by
    exact map_orderedBridgeKernel_lower_block T hT x y v w n (hyₙ n)
  have hL : (L : Measure _) = (P E)⁻¹ • P.restrict E := by
    change (((P.restrict E) univ)⁻¹ • P.restrict E) = _
    rw [Measure.restrict_apply_univ]
  -- Convert both kernel integrals into the checked normalized quotients.
  have hKi (n : ℕ) : (∫ z, F z ∂(K n : Measure _)) =
      (∫ p in A n, F p.1 ∂(P.prod Q)) / (∫ _ in A n, (1 : ℝ) ∂(P.prod Q)) := by
    have hi : Integrable F (((P.prod Q) (A n))⁻¹ •
        ((P.prod Q).restrict (A n)).map Prod.fst) := by
      rw [← hK]
      exact F.integrable (μ := (K n : Measure _))
    rw [hK]
    exact integral_normalized_map_restrict (P.prod Q) (A n) Prod.fst measurable_fst F hi
      ((tendsto_upper_brownian_bridge_block_normalized_test T hT x y v w hx₀ hy₀ hv hw F).1 n).1
      ((tendsto_upper_brownian_bridge_block_normalized_test T hT x y v w hx₀ hy₀ hv hw F).1 n).2
  have hLi : (∫ z, F z ∂(L : Measure _)) =
      (∫ p in E, F p ∂P) / (∫ _ in E, (1 : ℝ) ∂P) := by
    have hi : Integrable F ((P E)⁻¹ • P.restrict E) := by
      rw [← hL]
      exact F.integrable (μ := (L : Measure _))
    rw [hL]
    simpa only [Measure.map_id, id_eq] using integral_normalized_map_restrict P E id measurable_id F
      (by simpa only [Measure.map_id] using hi)
      (tendsto_upper_brownian_bridge_block_normalized_test T hT x y v w hx₀ hy₀ hv hw F).2.1
      (tendsto_upper_brownian_bridge_block_normalized_test T hT x y v w hx₀ hy₀ hv hw F).2.2.1
  simp only [hKi, hLi]
  exact htest

end PathLaws.DL
