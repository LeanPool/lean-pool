/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeSpatialScale
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledBrownianMelonSubwindowGibbs
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonStrongGibbs
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.LineEnsembleExterior

/-! Bridge transport for the finite padded-melon Gibbs tests. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

namespace PathLaws.DL

/-- The compact normalized window of the padded law is the finite melon
window law. This is a Lean derivation from the exact zero-padding identity in
`ordered_melon_path_limit_of_tightness`; the rescaling itself is DOV
`T:airy-line`. -/
theorem padded_melon_normalized_window_law
    (Q : ℕ → ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (hQ : ∀ n, (Q n : Measure (ℕ → C(ℝ, ℝ))) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
    (n : ℕ) (A B : ℝ) :
    (Q n : Measure (ℕ → C(ℝ, ℝ))).map
      (fun L : ℕ → C(ℝ, ℝ) => rescaledMelonNormalizedWindow A B
        (fun i : Fin (n + 1) => L i.val)) =
    (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
      (rescaledMelonNormalizedWindow A B) := by
  classical
  let p := fun (f : Fin (n + 1) → C(ℝ, ℝ)) (i : ℕ) =>
    if h : i < n + 1 then f ⟨i, h⟩ else 0
  let r := fun L : ℕ → C(ℝ, ℝ) => rescaledMelonNormalizedWindow A B
    (fun i : Fin (n + 1) => L i.val)
  have hp : Measurable p := .of_eval fun i => by
    dsimp only [p]
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  have hr : Measurable r := (measurable_rescaledMelonNormalizedWindow A B).comp
    (.of_eval fun i => measurable_pi_apply i.val)
  -- Every finite row survives the padding and restriction.
  rw [hQ n]
  change (Measure.map p _).map r = _
  erw [Measure.map_map hr hp]
  congr 1
  funext f
  funext i
  simp [p, r, rescaledMelonNormalizedWindow, Nat.le_of_lt_succ i.isLt]

/-- All finitely many exterior ranks and the lower neighbor are eventually
present, and the DOV `T:airy-line` clock is positive at the window start. -/
theorem padded_melon_eventual_rows_clock (m : ℕ) (F : Finset (ℕ × ℝ)) (A : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (m + 1 < n + 1) ∧ (∀ p ∈ F, p.1 < n + 1) ∧
        0 < rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ A := by
  have hc := rescaledMelonTime_pos_on_compact {A} isCompact_singleton
  have hn : ∀ᶠ n : ℕ in Filter.atTop, max (m + 1) (F.sup Prod.fst) ≤ n :=
    Filter.eventually_ge_atTop _
  filter_upwards [hc, hn] with n hc hn
  refine ⟨by omega, ?_, hc A (Set.mem_singleton A)⟩
  intro p hp
  have h := Finset.le_sup (f := Prod.fst) hp
  omega

/-- A selected row evaluation outside the open subwindow factors through
`rescaledMelonSubwindowObserve`. This finite-observation factorization is a
Lean derivation for the padded application of DOV `T:airy-line`. -/
theorem selected_evaluation_factors_subwindow_observe
    {N : ℕ} (I : Finset (Fin (N + 1))) (A B a b : ℝ)
    (i : Fin (N + 1)) (hi : i ∈ I) (t : ℝ)
    (ht : t ∈ (Set.Iic a ∪ Set.Ici b) ∩ Set.Icc A B) :
    ∃ g : RescaledMelonSubwindowObservation I A B a b → ℝ,
      Measurable g ∧ ∀ X, g (rescaledMelonSubwindowObserve I A B a b X) =
        X i ⟨t, ht.2⟩ := by
  let g : RescaledMelonSubwindowObservation I A B a b → ℝ :=
    fun o => o.1 ⟨i, hi⟩ ⟨t, ht⟩
  have hg : Measurable g := (ContinuousMap.measurable_eval
    (⟨t, ht⟩ : ↥((Set.Iic a ∪ Set.Ici b) ∩ Set.Icc A B))).comp
    ((measurable_pi_apply (⟨i, hi⟩ : {i // i ∈ I})).comp measurable_fst)
  exact ⟨g, hg, fun _ => rfl⟩

/-- Every complementary row evaluation on the outer window factors through
`rescaledMelonSubwindowObserve`, by the same Lean finite-observation
factorization used in the padded application of DOV `T:airy-line`. -/
theorem complementary_evaluation_factors_subwindow_observe
    {N : ℕ} (I : Finset (Fin (N + 1))) (A B a b : ℝ)
    (i : Fin (N + 1)) (hi : i ∉ I) (t : ℝ) (ht : t ∈ Set.Icc A B) :
    ∃ g : RescaledMelonSubwindowObservation I A B a b → ℝ,
      Measurable g ∧ ∀ X, g (rescaledMelonSubwindowObserve I A B a b X) =
        X i ⟨t, ht⟩ := by
  let g : RescaledMelonSubwindowObservation I A B a b → ℝ :=
    fun o => o.2 ⟨i, hi⟩ ⟨t, ht⟩
  have hg : Measurable g := (ContinuousMap.measurable_eval (⟨t, ht⟩ : Set.Icc A B)).comp
    ((measurable_pi_apply (⟨i, hi⟩ : {i // i ∉ I})).comp measurable_snd)
  exact ⟨g, hg, fun _ => rfl⟩

/-- A family of selected-exterior and complementary-row evaluations factors
measurably through `rescaledMelonSubwindowObserve`. This factorization is a
Lean derivation for the padded application of DOV `T:airy-line`. -/
theorem evaluations_factor_subwindow_observe
    {N : ℕ} {ι : Type*} (I : Finset (Fin (N + 1))) (A B a b : ℝ)
    (i : ι → Fin (N + 1)) (t : ι → Set.Icc A B)
    (hex : ∀ j, i j ∈ I → t j ≤ a ∨ b ≤ t j) :
    ∃ g : RescaledMelonSubwindowObservation I A B a b → ι → ℝ,
      Measurable g ∧ ∀ X j, g (rescaledMelonSubwindowObserve I A B a b X) j =
        X (i j) (t j) := by
  classical
  have h (j : ι) : ∃ g : RescaledMelonSubwindowObservation I A B a b → ℝ,
      Measurable g ∧ ∀ X, g (rescaledMelonSubwindowObserve I A B a b X) =
        X (i j) (t j) := by
    by_cases hj : i j ∈ I
    · exact selected_evaluation_factors_subwindow_observe I A B a b (i j) hj
        (t j).val ⟨hex j hj, (t j).property⟩
    · exact complementary_evaluation_factors_subwindow_observe I A B a b (i j) hj
        (t j).val (t j).property
  choose g hg he using h
  refine ⟨fun o j => g j o, Measurable.of_eval hg, ?_⟩
  intro X j
  exact he j X

/-- The exterior evaluations of the actual padded ensemble factor through
the normalized finite-window observation for the top block. This
finite-observation factorization is a Lean derivation for Gate 1, using the
rescaling from DOV `T:airy-line`. -/
theorem padded_exterior_evaluations_factor
    {n m : ℕ} {A B a b : ℝ}
    (F : Finset (BrownianBridgeGibbs.ExteriorIndex 0 m a b))
    (hrank : ∀ p ∈ F, p.val.1 < n + 1)
    (htime : ∀ p ∈ F, p.val.2 ∈ Set.Icc A B) :
    let I : Finset (Fin (n + 1)) := Finset.univ.filter fun i => i.val < m + 1
    ∃ g : RescaledMelonSubwindowObservation I A B a b → F → ℝ,
      Measurable g ∧ ∀ L : ℕ → C(ℝ, ℝ), ∀ p : F,
        g (rescaledMelonSubwindowObserve I A B a b
          (rescaledMelonNormalizedWindow A B (fun i : Fin (n + 1) => L i.val))) p =
            L p.val.val.1 p.val.val.2 := by
  classical
  intro I
  let i : F → Fin (n + 1) := fun p => ⟨p.val.val.1, hrank p.val p.property⟩
  let t : F → Set.Icc A B := fun p => ⟨p.val.val.2, htime p.val p.property⟩
  have hex (p : F) (hp : i p ∈ I) : t p ≤ a ∨ b ≤ t p := by
    have hi : p.val.val.1 ∈ Set.Icc 0 (0 + m) := by
      have h := (Finset.mem_filter.mp hp).2
      change p.val.val.1 < m + 1 at h
      simp only [Set.mem_Icc, zero_le, true_and, zero_add]
      omega
    have hn : ¬ p.val.val.2 ∈ Set.Ioo a b := fun ht => p.val.property ⟨hi, ht⟩
    simpa only [Set.mem_Ioo, not_and_or, not_lt] using hn
  obtain ⟨g, hg, he⟩ := evaluations_factor_subwindow_observe I A B a b i t hex
  refine ⟨fun o p => Real.sqrt 2 * g o p, ?_, ?_⟩
  · exact Measurable.of_eval fun p => ((measurable_pi_apply p).comp hg).const_mul _
  · intro L p
    dsimp only
    erw [he]
    change Real.sqrt 2 * (L p.val.val.1 p.val.val.2 / Real.sqrt 2) = _
    field_simp [ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]

/-- Spatial scaling of a bridge on its physical interval, extending
`map_smul_brownianBridgeLaw_spatial_scale`. This physical-interval transport
is a Lean derivation used to apply the finite Gibbs law. -/
theorem map_smul_physical_brownianBridgeLaw_variance_two
    {a b x y : ℝ} (hab : a < b) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    (brownianBridgeLaw hab (x / Real.sqrt 2) (y / Real.sqrt 2) W :
      Measure C(Set.Icc a b, ℝ)).map (fun p => Real.sqrt 2 • p) =
    (brownianBridgeLaw hab x y (scaledPathLaw 2 W) : Measure C(Set.Icc a b, ℝ)) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hpath (w : C(ℝ≥0, ℝ)) :
      Real.sqrt 2 • brownianBridgePath hab (x / Real.sqrt 2) (y / Real.sqrt 2) w =
        brownianBridgePath hab x y (Real.sqrt 2 • w) := by
    ext u
    change Real.sqrt 2 * (w ⟨u.val - a, sub_nonneg.mpr u.property.1⟩ -
      (u.val - a) / (b - a) * w ⟨b - a, sub_nonneg.mpr hab.le⟩ +
      x / Real.sqrt 2 + (u.val - a) / (b - a) * (y / Real.sqrt 2 - x / Real.sqrt 2)) =
      (Real.sqrt 2 * w ⟨u.val - a, sub_nonneg.mpr u.property.1⟩) -
      (u.val - a) / (b - a) * (Real.sqrt 2 * w ⟨b - a, sub_nonneg.mpr hab.le⟩) +
      x + (u.val - a) / (b - a) * (y - x)
    field_simp [hs.ne']
  -- Expand both bridge laws and identify their pathwise transformations.
  change ((W : Measure C(ℝ≥0, ℝ)).map
    (brownianBridgePath hab (x / Real.sqrt 2) (y / Real.sqrt 2))).map
      (fun p => Real.sqrt 2 • p) =
    ((W : Measure C(ℝ≥0, ℝ)).map (fun w => Real.sqrt 2 • w)).map
      (brownianBridgePath hab x y)
  rw [Measure.map_map (by fun_prop) (measurable_brownianBridgePath hab _ _),
    Measure.map_map (measurable_brownianBridgePath hab x y) (by fun_prop)]
  congr 1
  funext w
  exact hpath w

/-- The independent bridge product on a physical interval has variance two
after scaling, by `map_smul_physical_brownianBridgeLaw_variance_two`. This
physical bridge-product scaling is a Lean derivation for the finite Gibbs
application. -/
theorem map_smul_physical_bridge_product_variance_two
    {a b : ℝ} (hab : a < b) (m : ℕ) (x y : Fin (m + 1) → ℝ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    (Measure.pi (fun i => (brownianBridgeLaw hab (x i / Real.sqrt 2)
      (y i / Real.sqrt 2) W : Measure C(Set.Icc a b, ℝ)))).map
      (fun z i => Real.sqrt 2 • z i) =
    Measure.pi (fun i => (brownianBridgeLaw hab (x i) (y i)
      (scaledPathLaw 2 W) : Measure C(Set.Icc a b, ℝ))) := by
  -- Scale each independent bridge and then identify its variance.
  rw [Measure.pi_map_pi (fun _ => (measurable_const_smul (Real.sqrt 2)).aemeasurable)]
  congr 1
  funext i
  exact map_smul_physical_brownianBridgeLaw_variance_two hab W

/-- Restricting a physical variance-two bridge product to a measurable event
commutes with spatial scaling, by `map_smul_physical_bridge_product_variance_two`.
This restriction transport is a Lean derivation for the finite Gibbs
application. -/
theorem map_smul_physical_bridge_product_restrict
    {a b : ℝ} (hab : a < b) (m : ℕ) (x y : Fin (m + 1) → ℝ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (E : Set (Fin (m + 1) → C(Set.Icc a b, ℝ))) (hE : MeasurableSet E) :
    ((Measure.pi (fun i => (brownianBridgeLaw hab (x i / Real.sqrt 2)
      (y i / Real.sqrt 2) W : Measure C(Set.Icc a b, ℝ)))).restrict
        ((fun z i => Real.sqrt 2 • z i) ⁻¹' E)).map
          (fun z i => Real.sqrt 2 • z i) =
    (Measure.pi (fun i => (brownianBridgeLaw hab (x i) (y i)
      (scaledPathLaw 2 W) : Measure C(Set.Icc a b, ℝ)))).restrict E := by
  have hs : Measurable (fun z : Fin (m + 1) → C(Set.Icc a b, ℝ) =>
      fun i => Real.sqrt 2 • z i) :=
    .of_eval fun i => (measurable_const_smul (Real.sqrt 2)).comp (measurable_pi_apply i)
  rw [← Measure.restrict_map hs hE, map_smul_physical_bridge_product_variance_two]

/-- Normalized restrictions of the physical bridge products commute with
spatial scaling, by `map_smul_physical_bridge_product_restrict`. This
conditioning transport is a Lean derivation for the finite Gibbs application. -/
theorem map_smul_physical_bridge_product_conditioned
    {a b : ℝ} (hab : a < b) (m : ℕ) (x y : Fin (m + 1) → ℝ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (E : Set (Fin (m + 1) → C(Set.Icc a b, ℝ))) (hE : MeasurableSet E) :
    let S := fun z : Fin (m + 1) → C(Set.Icc a b, ℝ) => fun i => Real.sqrt 2 • z i
    let M := Measure.pi (fun i => (brownianBridgeLaw hab (x i / Real.sqrt 2)
      (y i / Real.sqrt 2) W : Measure C(Set.Icc a b, ℝ)))
    let V := Measure.pi (fun i => (brownianBridgeLaw hab (x i) (y i)
      (scaledPathLaw 2 W) : Measure C(Set.Icc a b, ℝ)))
    ((M (S ⁻¹' E))⁻¹ • M.restrict (S ⁻¹' E)).map S =
      (V E)⁻¹ • V.restrict E := by
  intro S M V
  have hs : Measurable S := .of_eval fun i =>
    (measurable_const_smul (Real.sqrt 2)).comp (measurable_pi_apply i)
  have hr : (M.restrict (S ⁻¹' E)).map S = V.restrict E :=
    map_smul_physical_bridge_product_restrict hab m x y W E hE
  have hm : M (S ⁻¹' E) = V E := by
    have h := congrArg (fun μ : Measure (Fin (m + 1) → C(Set.Icc a b, ℝ)) => μ Set.univ) hr
    rw [Measure.map_apply hs MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h
    exact h
  rw [Measure.map_smul _ hs.aemeasurable, hm, hr]

private theorem measurableSet_padded_avoidance {m : ℕ} {a b : ℝ} (w : C(Set.Icc a b, ℝ)) :
    MeasurableSet {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
      (∀ t, StrictAnti (fun i => z i t)) ∧ ∀ i t, w t < z i t} := by
  have hord := (PathLaws.measurableSet_ordered_paths (n := m + 1) (a := a) (b := b)).preimage
    (show Measurable (fun (z : Fin (m + 1) → C(Set.Icc a b, ℝ)) i => z i.rev) from
      Measurable.of_eval fun i => measurable_pi_apply i.rev)
  have hclosed (i : Fin (m + 1)) : IsClosed
      {p : (Fin (m + 1) → C(Set.Icc a b, ℝ)) × Set.Icc a b | p.1 i p.2 ≤ w p.2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hwall (i : Fin (m + 1)) : MeasurableSet
      {z : Fin (m + 1) → C(Set.Icc a b, ℝ) | ∀ t, w t < z i t} := by
    convert (isClosedMap_fst_of_compactSpace _ (hclosed i)).measurableSet.compl using 1
    ext z
    constructor
    · intro hz ⟨⟨y, t⟩, h, heq⟩
      change y = z at heq
      subst y
      exact (hz t).not_ge h
    · intro hz t
      exact lt_of_not_ge (fun h => hz ⟨(z, t), h, rfl⟩)
  rw [show {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
      (∀ t, StrictAnti (fun i => z i t)) ∧ ∀ i t, w t < z i t} =
      ((fun z (i : Fin (m + 1)) => z i.rev) ⁻¹'
        {z | ∀ t : Set.Icc a b, StrictMono (fun i => z i t)}) ∩
        ⋂ i, {z | ∀ t, w t < z i t} by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [and_congr_left_iff]
    intro _
    constructor
    · intro h t i j hij
      exact h t (Fin.rev_lt_rev.mpr hij)
    · intro h t i j hij
      simpa only [Fin.rev_rev] using h t (Fin.rev_lt_rev.mpr hij)]
  exact hord.inter (MeasurableSet.iInter hwall)

private def paddedTopRowEquiv {n k : ℕ} (hk : k ≤ n + 1) :
    Fin k ≃ {i // i ∈ rescaledMelonTopBlock n k} where
  toFun i := ⟨⟨i, i.isLt.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
  invFun i := ⟨i.val.val, (Finset.mem_filter.mp i.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem padded_top_order {n m : ℕ} (hk : m + 1 < n + 1)
    {A B a b : ℝ} (ha : A ≤ a) (hab : a < b) (hb : b ≤ B)
    (L : ℕ → C(ℝ, ℝ))
    (hord : ∀ t : Set.Icc A B, StrictAnti
      (fun i : Fin (n + 1) => L i.val t.val / Real.sqrt 2))
    (z : {i // i ∈ rescaledMelonTopBlock n (m + 1)} → C(Set.Icc a b, ℝ)) :
    let X := rescaledMelonNormalizedWindow A B (fun i : Fin (n + 1) => L i.val)
    let e := paddedTopRowEquiv hk.le
    let s := fun i => Real.sqrt 2 • z (e i)
    rescaledMelonSubwindowBoundaryOrder ha hb (rescaledMelonSubwindowObserve
      (rescaledMelonTopBlock n (m + 1)) A B a b X) z ↔
      (∀ t, StrictAnti (fun i => s i t)) ∧ ∀ i (t : Set.Icc a b), L (m + 1) t.val < s i t := by
  intro X e s
  have he := rescaledMelonSubwindowBoundaryOrder_iff_topBlock hk.le ha hab hb X hord z
  dsimp only at he
  rw [he]
  -- The affine time covers the closed physical interval.
  let t : Set.Icc (0 : ℝ) 1 → Set.Icc a b := fun u =>
    ⟨a + (b - a) * u.val, by constructor <;> nlinarith [u.property.1, u.property.2]⟩
  have ht : Function.Surjective t := by
    intro y
    have hd := sub_pos.mpr hab
    refine ⟨⟨(y.val - a) / (b - a), div_nonneg (sub_nonneg.mpr y.property.1) hd.le,
      (div_le_one₀ hd).2 (sub_le_sub_right y.property.2 _)⟩, ?_⟩
    apply Subtype.ext
    change a + (b - a) * ((y.val - a) / (b - a)) = y.val
    field_simp [hd.ne']
    ring
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  -- The accepted characterization enumerates from bottom to top.
  change ((∀ u, StrictMono (fun i : Fin (m + 1) => z (e i.rev) (t u))) ∧
    (∀ (_ : m + 1 < n + 1) (i : Fin (m + 1)) u, L (m + 1) (t u).val / Real.sqrt 2 <
      z (e i.rev) (t u))) ↔ _
  constructor
  · rintro ⟨ho, hw⟩
    constructor
    · intro y i j hij
      obtain ⟨u, rfl⟩ := ht y
      have h := ho u (Fin.rev_lt_rev.mpr hij)
      simp only [Fin.rev_rev] at h
      exact mul_lt_mul_of_pos_left h hs
    · intro i y
      obtain ⟨u, rfl⟩ := ht y
      have h := hw hk i.rev u
      simp only [Fin.rev_rev] at h
      simpa only [s, smul_apply, smul_eq_mul, mul_comm] using (div_lt_iff₀ hs).mp h
  · rintro ⟨ho, hw⟩
    constructor
    · intro u i j hij
      exact (mul_lt_mul_iff_of_pos_left hs).mp (ho (t u) (Fin.rev_lt_rev.mpr hij))
    · intro _ i u
      apply (div_lt_iff₀ hs).mpr
      simpa only [s, smul_apply, smul_eq_mul, mul_comm] using hw i.rev (t u)

/-- For the actual padded DOV `T:airy-line` laws, the finite exterior tests of
Corwin–Hammond Definition 2.2 satisfy the top-block identity in Proposition
3.7, equation (17). The finite Gibbs input is
`rescaledBrownianMelon_subwindow_block_gibbs`; the padded-law identification,
finite-observation factorization, and bridge transport are Lean derivations
applying it. The bridge product uses physical time and the actual lower
neighboring row. -/
theorem padded_top_block_gibbs_tests
    (Q : ℕ → ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (hQ : ∀ n, (Q n : Measure (ℕ → C(ℝ, ℝ))) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
    (m : ℕ) {a b : ℝ} (hab : a < b)
    (F : Finset (BrownianBridgeGibbs.ExteriorIndex 0 m a b))
    (φ : (F → ℝ) →ᵇ ℝ) (f : (Fin (m + 1) → C(Set.Icc a b, ℝ)) →ᵇ ℝ) :
    let V := fun L : ℕ → C(ℝ, ℝ) => Measure.pi fun i : Fin (m + 1) =>
      (brownianBridgeLaw hab (L i.val a) (L i.val b)
        (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
    let E := fun L : ℕ → C(ℝ, ℝ) => {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
      (∀ t, StrictAnti (fun i => z i t)) ∧ ∀ i t, L (m + 1) t.val < z i t}
    let D := fun L => (V L (E L))⁻¹ • (V L).restrict (E L)
    let H := fun L : ℕ → C(ℝ, ℝ) => φ (fun p : F => L p.val.val.1 p.val.val.2)
    let Y := BrownianBridgeGibbs.interiorRestriction 0 m a b
    ∀ᶠ n : ℕ in Filter.atTop,
      (∀ᵐ L ∂(Q n).toMeasure, 0 < V L (E L) ∧ Integrable f (D L)) ∧
      Integrable (fun L => H L * f (Y L)) (Q n).toMeasure ∧
      Integrable (fun L => H L * (∫ z, f z ∂D L)) (Q n).toMeasure ∧
      (∫ L, H L * f (Y L) ∂(Q n).toMeasure) =
        ∫ L, H L * (∫ z, f z ∂D L) ∂(Q n).toMeasure := by
  classical
  intro V E D H Y
  -- Enclose all observation times and both endpoints in one deterministic window.
  let R := |a| + |b| + ∑ p ∈ F, |p.val.2|
  let A := -R
  let B := R
  have ha : A ≤ a := by
    dsimp [A, R]
    linarith [neg_abs_le a, abs_nonneg b,
        Finset.sum_nonneg (s := F) (fun p _ => abs_nonneg p.val.2)]
  have hb : b ≤ B := by
    dsimp [B, R]
    linarith [le_abs_self b, abs_nonneg a,
        Finset.sum_nonneg (s := F) (fun p _ => abs_nonneg p.val.2)]
  have ht (p) (hp : p ∈ F) : p.val.2 ∈ Set.Icc A B := by
    have h := Finset.single_le_sum (f := fun p : BrownianBridgeGibbs.ExteriorIndex 0 m a b =>
      |p.val.2|) (fun p _ => abs_nonneg p.val.2) hp
    dsimp [A, B, R]
    exact ⟨by linarith [neg_abs_le p.val.2, abs_nonneg a, abs_nonneg b],
      by linarith [le_abs_self p.val.2, abs_nonneg a, abs_nonneg b]⟩
  filter_upwards [padded_melon_eventual_rows_clock m (F.image Subtype.val) A] with n hn
  obtain ⟨hk, hr, hc⟩ := hn
  let I := rescaledMelonTopBlock n (m + 1)
  let X := fun L : ℕ → C(ℝ, ℝ) =>
    rescaledMelonNormalizedWindow A B (fun i : Fin (n + 1) => L i.val)
  let P := (Q n).toMeasure.map X
  let O := rescaledMelonSubwindowObserve I A B a b
  let U := rescaledMelonSubwindowSegment I ha hb
  have hX : Measurable X := (measurable_rescaledMelonNormalizedWindow A B).comp
    (.of_eval fun i => measurable_pi_apply i.val)
  have hO := measurable_rescaledMelonSubwindowObserve I A B a b
  have hU := measurable_rescaledMelonSubwindowSegment I ha hb
  have hP := padded_melon_normalized_window_law Q hQ n A B
  change P = _ at hP
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2
    inferInstance
  let : IsProbabilityMeasure (P.map O) := (Measure.isProbabilityMeasure_map_iff hO.aemeasurable).2
    inferInstance
  -- Use the accepted subwindow Gibbs law under the normalized compact pushforward.
  obtain ⟨K, hK, hκ, hjoint, _⟩ := rescaledBrownianMelon_subwindow_block_gibbs n I ha hab hb hc
  let := hK
  erw [← hP] at hjoint hκ
  obtain ⟨g, hg, hfactor⟩ := padded_exterior_evaluations_factor F
    (fun p hp => hr p.val (Finset.mem_image_of_mem _ hp)) ht
  let e := paddedTopRowEquiv hk.le
  let r : ({i // i ∈ I} → C(Set.Icc a b, ℝ)) ≃ᵐ (Fin (m + 1) → C(Set.Icc a b, ℝ)) :=
    MeasurableEquiv.piCongrLeft (fun _ => C(Set.Icc a b, ℝ)) e.symm
  let S := fun z : Fin (m + 1) → C(Set.Icc a b, ℝ) => fun i => Real.sqrt 2 • z i
  have hS : Measurable S := .of_eval fun i =>
    (measurable_const_smul (Real.sqrt 2)).comp (measurable_pi_apply i)
  have hY (L) : S (r (U (X L))) = Y L := by
    ext i t
    change Real.sqrt 2 * (L i.val t.val / Real.sqrt 2) = L (0 + i.val) t.val
    rw [zero_add, mul_comm, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have hH (L) : φ (g (O (X L))) = H L := congrArg φ (funext (hfactor L))
  have horder : ∀ᵐ L ∂(Q n).toMeasure, ∀ t : Set.Icc A B, StrictAnti (fun i => X L i t) := by
    have ho := rescaledMelonNormalizedWindow_ordered ⟨n + 1, Nat.succ_pos n⟩ hc (B := B)
    erw [← hP] at ho
    filter_upwards [ae_of_ae_map hX.aemeasurable ho] with L hL t i j hij
    have h := hL t (Fin.rev_lt_rev.mpr hij)
    change X L j.rev.rev t < X L i.rev.rev t at h
    simpa only [Fin.rev_rev] using h
  -- Reindex the bridge product, identify the lower wall, and undo normalization.
  have hbridge : ∀ᵐ L ∂(Q n).toMeasure,
      0 < V L (E L) ∧ ((K (O (X L))).map r).map S = D L := by
    rw [Measure.map_map hO hX] at hκ
    filter_upwards [ae_of_ae_map (hO.comp hX).aemeasurable hκ, horder] with L hL ho
    let M := Measure.pi fun i : Fin (m + 1) =>
      (brownianBridgeLaw hab (L i.val a / Real.sqrt 2) (L i.val b / Real.sqrt 2)
        standardWienerPathLaw : Measure C(Set.Icc a b, ℝ))
    let G := Measure.pi fun i : {i // i ∈ I} =>
      (brownianBridgeLaw hab (L i.val.val a / Real.sqrt 2) (L i.val.val b / Real.sqrt 2)
        standardWienerPathLaw : Measure C(Set.Icc a b, ℝ))
    let T := {z | rescaledMelonSubwindowBoundaryOrder ha hb (O (X L)) z}
    change 0 < G T ∧ K (O (X L)) = (G T)⁻¹ • G.restrict T at hL
    have hE : MeasurableSet (E L) :=
      measurableSet_padded_avoidance ((L (m + 1)).restrict _)
    have hT : r ⁻¹' (S ⁻¹' E L) = T := by
      ext z
      exact (padded_top_order hk ha hab hb L ho z).symm
    have hG : G.map r = M := by
      exact Measure.pi_map_piCongrLeft e.symm (fun i : Fin (m + 1) =>
        (brownianBridgeLaw hab (L i.val a / Real.sqrt 2) (L i.val b / Real.sqrt 2)
          standardWienerPathLaw : Measure C(Set.Icc a b, ℝ)))
    have hm : M (S ⁻¹' E L) = G T := by
      rw [← hG, Measure.map_apply r.measurable (hE.preimage hS), hT]
    have hscale := map_smul_physical_bridge_product_restrict hab m
      (fun i => L i.val a) (fun i => L i.val b) standardWienerPathLaw (E L) hE
    change (M.restrict (S ⁻¹' E L)).map S = (V L).restrict (E L) at hscale
    have hmass : M (S ⁻¹' E L) = V L (E L) := by
      have h := congrArg (fun μ : Measure (Fin (m + 1) → C(Set.Icc a b, ℝ)) => μ Set.univ) hscale
      rwa [Measure.map_apply hS MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h
    refine ⟨by rw [← hmass, hm]; exact hL.1, ?_⟩
    rw [hL.2, Measure.map_smul _ r.measurable.aemeasurable, ← hm, ← hT,
      ← Measure.restrict_map r.measurable (hE.preimage hS), hG]
    exact map_smul_physical_bridge_product_conditioned hab m
      (fun i => L i.val a) (fun i => L i.val b) standardWienerPathLaw (E L) hE
  -- The bounded product test is integrable under the joint law.
  let J := fun p : RescaledMelonSubwindowObservation I A B a b ×
      ({i // i ∈ I} → C(Set.Icc a b, ℝ)) => φ (g p.1) * f (S (r p.2))
  have hJ : Measurable J := (φ.continuous.measurable.comp (hg.comp measurable_fst)).mul
    (f.continuous.measurable.comp (hS.comp (r.measurable.comp measurable_snd)))
  have hJi : Integrable J ((P.map O) ⊗ₘ K) := by
    apply Integrable.of_bound hJ.aestronglyMeasurable (‖φ‖ * ‖f‖)
    exact ae_of_all _ fun p => (norm_mul _ _).le.trans
      (mul_le_mul (φ.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  let j := fun o => ∫ z, J (o, z) ∂K o
  have hji : Integrable j (P.map O) := hJi.integral_compProd
  have hj : Measurable j := hJ.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hleft : (fun L => J (O (X L), U (X L))) = fun L => H L * f (Y L) := by
    funext L
    exact congrArg₂ (· * ·) (hH L) (congrArg f (hY L))
  have hright : (fun L => j (O (X L))) =ᵐ[(Q n).toMeasure]
      fun L => H L * (∫ z, f z ∂D L) := by
    filter_upwards [hbridge] with L hL
    change (∫ z, φ (g (O (X L))) * f (S (r z)) ∂K (O (X L))) = _
    rw [integral_const_mul, hH L, ← hL.2,
      integral_map hS.aemeasurable f.continuous.aestronglyMeasurable]
    refine congrArg (H L * ·) ?_
    exact (integral_map r.measurable.aemeasurable
      (f.continuous.measurable.comp hS).aestronglyMeasurable).symm
  have hOX : Measurable (O ∘ X) := hO.comp hX
  have hOUX : Measurable (fun L => (O (X L), U (X L))) := (hO.prodMk hU).comp hX
  have hpush : (Q n).toMeasure.map (fun L => (O (X L), U (X L))) = (P.map O) ⊗ₘ K := by
    rw [← hjoint, Measure.map_map (hO.prodMk hU) hX]
    rfl
  have hpushO : (Q n).toMeasure.map (O ∘ X) = P.map O := (Measure.map_map hO hX).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hbridge] with L hL
    have : IsProbabilityMeasure (((K (O (X L))).map r).map S) :=
      (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2
        ((Measure.isProbabilityMeasure_map_iff r.measurable.aemeasurable).2 inferInstance)
    exact ⟨hL.1, hL.2 ▸ f.integrable _⟩
  · rw [← hleft]
    exact (integrable_map_measure hJ.aestronglyMeasurable hOUX.aemeasurable).mp (by
      rw [hpush]
      exact hJi)
  · exact ((integrable_map_measure hj.aestronglyMeasurable hOX.aemeasurable).mp
      (by rw [hpushO]; exact hji)).congr hright
  · rw [← hleft]
    calc
      _ = ∫ p, J p ∂((Q n).toMeasure.map (fun L => (O (X L), U (X L)))) :=
        (integral_map hOUX.aemeasurable hJ.aestronglyMeasurable).symm
      _ = ∫ o, j o ∂P.map O := by rw [hpush]; exact Measure.integral_compProd hJi
      _ = ∫ L, j (O (X L)) ∂(Q n).toMeasure := by
        rw [← hpushO]
        exact integral_map hOX.aemeasurable hj.aestronglyMeasurable
      _ = _ := integral_congr_ae hright

end PathLaws.DL
