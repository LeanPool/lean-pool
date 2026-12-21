/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHScalarFirstHitSurvival
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgeReversal

/-! # Two-bridge first-hit near contact -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- Subtracting the common endpoint chord and taking the normalized difference
transfers a pinned pair to the scalar bridge law. This combines
`ch_bridge_sub_endpoint_chord` with `ch_bridge_pair_difference_law`. -/
theorem ch_pinned_bridge_pair_difference_law (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y a b : ℝ) :
    (Measure.pi fun i : Fin 2 => (brownianBridgeLaw hT (![x,x+a] i) (![y,y+b] i)
      standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))).map
      (fun X => (1 / Real.sqrt 2 : ℝ) • (X 1 - X 0)) =
    (brownianBridgeLaw hT (a / Real.sqrt 2) (b / Real.sqrt 2) standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) := by
  let P : Fin 2 → Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) := fun i =>
    brownianBridgeLaw hT (![x,x+a] i) (![y,y+b] i) standardWienerPathLaw
  let C := brownianBridgePath hT x y (ContinuousMap.const _ 0)
  let F := fun (X : Fin 2 → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) i => X i - C
  let D := fun (X : Fin 2 → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) =>
    (1 / Real.sqrt 2 : ℝ) • (X 1 - X 0)
  -- Translate each bridge by the common lower chord.
  have hmap : (Measure.pi P).map F = Measure.pi (fun i : Fin 2 =>
      (brownianBridgeLaw hT (![0,a] i) (![0,b] i) standardWienerPathLaw :
        Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) := by
    rw [show F = (fun X i => (fun p => p - C) (X i)) from rfl,
      Measure.pi_map_pi (f := fun _ p => p - C)]
    · congr 1
      funext i
      change (brownianBridgeLaw hT (![x,x+a] i) (![y,y+b] i) standardWienerPathLaw :
        Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).map
          (fun p => p - brownianBridgePath hT x y (ContinuousMap.const _ 0)) = _
      rw [ch_bridge_sub_endpoint_chord]
      fin_cases i <;> simp
    · intro i
      exact (show Measurable (fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) => p - C) by
        fun_prop).aemeasurable
  -- The common chord cancels in the difference; apply the scalar law.
  have hc : D ∘ F = D := by
    funext X
    ext t
    simp [D, F]
  have h := ch_bridge_pair_difference_law T hT a b
  rw [← hmap, Measure.map_map (by fun_prop : Measurable D)
    (by fun_prop : Measurable F), hc] at h
  exact h

private theorem early_contact_measurable (T A : ℝ≥0) (δ : ℝ) :
    MeasurableSet {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) |
      (∀ t, 0 < p t) ∧ ∃ t : Set.Icc (0 : ℝ) (T : ℝ), (t : ℝ) ≤ A ∧ p t ≤ δ} := by
  have hp : IsOpen {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) | ∀ t, 0 < p t} := by
    simpa [Set.range_subset_iff] using
      (ContinuousMap.isOpen_setOfPred_range_subset (X := Set.Icc (0 : ℝ) (T : ℝ))
        (show IsOpen (Set.Ioi (0 : ℝ)) from isOpen_Ioi))
  have hc : IsClosed {q : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) × Set.Icc (0 : ℝ) (T : ℝ) |
      (q.2 : ℝ) ≤ A ∧ q.1 q.2 ≤ δ} := by
    exact (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).inter
      (isClosed_le continuous_eval (continuous_const : Continuous (fun _ : C(Set.Icc (0 : ℝ) (T :
        ℝ), ℝ) × Set.Icc (0 : ℝ) (T : ℝ) => δ)))
  have he : IsClosed {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) |
      ∃ t : Set.Icc (0 : ℝ) (T : ℝ), (t : ℝ) ≤ A ∧ p t ≤ δ} := by
    convert isClosedMap_fst_of_compactSpace _ hc using 1
    ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨t, ht, hv⟩
      exact ⟨p, t, ⟨ht, hv⟩, rfl⟩
    · rintro ⟨q, t, ⟨ht, hv⟩, rfl⟩
      exact ⟨t, ht, hv⟩
  exact hp.measurableSet.inter he.measurableSet

private theorem scalar_near_contact_first_hit (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a b δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) :
    (brownianBridgeLaw hT a b standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).real
      {p | (∀ t, 0 < p t) ∧ ∃ t, p t ≤ δ} ≤ 4 * δ * (a+b) / T := by
  let A : ℝ≥0 := T / 2
  let E : Set C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
    {p | (∀ t, 0 < p t) ∧ ∃ t : Set.Icc (0 : ℝ) (T : ℝ), (t : ℝ) ≤ A ∧ p t ≤ δ}
  let R := reverseIntervalPath 0 (T : ℝ)
  let μ : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
    brownianBridgeLaw hT a b standardWienerPathLaw
  -- The midpoint is within the positive-duration interval.
  have hhalf : (A : ℝ) ≤ (T : ℝ) / 2 := by simp [A]
  have hA : (A : ℝ) = (T : ℝ) / 2 := by simp [A]
  have hR : Measurable R := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact ContinuousMap.measurable_eval _
  -- Physical reversal exchanges the bridge endpoints.
  have hlaw : μ.map R = (brownianBridgeLaw hT b a standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) := by
    simpa only [μ, R, BridgeOccupationAux.scaledPathLaw_one] using
      map_reverseIntervalPath_brownianBridgeLaw_provider standardWienerPathLaw
        standardWienerPathLaw_isBrownian 1 T hT a b
  -- A contact is in the first half, or its reversal is.
  have hcover : {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) |
      (∀ t, 0 < p t) ∧ ∃ t, p t ≤ δ} ⊆ E ∪ R ⁻¹' E := by
    rintro p ⟨hp, t, ht⟩
    by_cases htA : (t : ℝ) ≤ A
    · exact Or.inl ⟨hp, t, htA, ht⟩
    · right
      constructor
      · intro u
        exact hp _
      · let u : Set.Icc (0 : ℝ) (T : ℝ) := ⟨T - t, by
          constructor <;> linarith [t.2.1, t.2.2]⟩
        refine ⟨u, ?_, ?_⟩
        · dsimp [u]; rw [hA]; push Not at htA; rw [hA] at htA; linarith
        · simpa [R, reverseIntervalPath, u] using ht
  -- Apply the first-hit estimate to each half and take the union bound.
  have hearly := ch_scalar_bridge_early_near_contact_first_hit T A hT hhalf a b δ ha hb hδ
  have hlate := ch_scalar_bridge_early_near_contact_first_hit T A hT hhalf b a δ hb ha hδ
  have hlate' : μ.real (R ⁻¹' E) ≤ 4 * δ * a / T := by
    have hm := Measure.map_apply (μ := μ) hR (early_contact_measurable T A δ)
    change (μ (R ⁻¹' E)).toReal ≤ _
    rw [← hm, hlaw]
    exact hlate
  calc
    _ ≤ μ.real (E ∪ R ⁻¹' E) := measureReal_mono hcover
    _ ≤ μ.real E + μ.real (R ⁻¹' E) := measureReal_union_le _ _
    _ ≤ 4 * δ * b / T + 4 * δ * a / T := add_le_add hearly hlate'
    _ = _ := by ring

/-- The physical two-bridge first-hit near-contact estimate, obtained from
`ch_scalar_bridge_early_near_contact_first_hit`, physical bridge reversal,
and `ch_pinned_bridge_pair_difference_law` (Corwin–Hammond Proposition 5.6,
first-hit auxiliary step). -/
theorem ch_central_pair_near_contact_first_hit (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y a b δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) :
    (Measure.pi fun i : Fin 2 => (brownianBridgeLaw hT (![x,x+a] i) (![y,y+b] i)
      standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))).real
      {X | (∀ t, X 0 t < X 1 t) ∧ ∃ t, X 1 t - X 0 t ≤ δ} ≤
      2 * δ * (a+b) / T := by
  let D := fun X : Fin 2 → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
    (1 / Real.sqrt 2 : ℝ) • (X 1 - X 0)
  let E : Set C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
    {p | (∀ t, 0 < p t) ∧ ∃ t, p t ≤ δ / Real.sqrt 2}
  have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  -- The whole-interval contact event is measurable by the early-event lemma.
  have hm : MeasurableSet E := by
    convert early_contact_measurable T T (δ / Real.sqrt 2) using 1
    ext p
    simp only [E, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp, t, ht⟩
      exact ⟨hp, t, t.2.2, ht⟩
    · rintro ⟨hp, t, _, ht⟩
      exact ⟨hp, t, ht⟩
  -- Positive scaling preserves strict order and the contact threshold.
  have hpre : D ⁻¹' E = {X | (∀ t, X 0 t < X 1 t) ∧
      ∃ t, X 1 t - X 0 t ≤ δ} := by
    ext X
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, D, ContinuousMap.smul_apply,
      ContinuousMap.sub_apply, smul_eq_mul, one_div]
    constructor
    · rintro ⟨hp, t, ht⟩
      refine ⟨?_, t, ?_⟩
      · intro u
        have := (mul_pos_iff_of_pos_left (inv_pos.mpr hr)).mp (hp u)
        linarith
      · have ht' : (X 1 t - X 0 t) / Real.sqrt 2 ≤ δ / Real.sqrt 2 := by
          simpa [div_eq_mul_inv, mul_comm] using ht
        exact (div_le_div_iff_of_pos_right hr).mp ht'
    · rintro ⟨hp, t, ht⟩
      refine ⟨?_, t, ?_⟩
      · intro u
        exact mul_pos (inv_pos.mpr hr) (sub_pos.mpr (hp u))
      · simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hr.le)
  -- Transfer the scalar estimate through the pinned difference law.
  have h := scalar_near_contact_first_hit T hT (a / Real.sqrt 2) (b / Real.sqrt 2)
    (δ / Real.sqrt 2) (div_pos ha hr) (div_pos hb hr) (div_pos hδ hr)
  have hlaw := ch_pinned_bridge_pair_difference_law T hT x y a b
  rw [← hlaw, Measure.real, Measure.map_apply (by fun_prop : Measurable D) hm, hpre] at h
  have heq : 4 * (δ / Real.sqrt 2) * (a / Real.sqrt 2 + b / Real.sqrt 2) / T =
      2 * δ * (a+b) / T := by
    field_simp
    nlinarith [hs]
  rw [heq] at h
  exact h

end PathLaws.DL
