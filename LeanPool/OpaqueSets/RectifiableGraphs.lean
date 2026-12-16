/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.RectifiableCritical
public import Mathlib.Analysis.Calculus.Rademacher

/-! Countably rectifiable sets are covered, modulo Hausdorff-null sets, by
closed pieces that are Lipschitz graphs of arbitrarily small prescribed
slope over planes of the correct dimension. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set Function
open scoped NNReal ENNReal Topology BigOperators Function

/-- The normal component of each chord is controlled by its horizontal
component. This intrinsic description makes sense even on a nonopen patch. -/
def SmallSlopeOn {n : ℕ} (V : Submodule ℝ (Space n)) (ε : ℝ≥0) (C : Set (Space n)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ‖Vᗮ.starProjection (x - y)‖ ≤ ε * ‖V.starProjection (x - y)‖

theorem SmallSlopeOn.mono {n : ℕ} {V : Submodule ℝ (Space n)} {ε : ℝ≥0}
    {C D : Set (Space n)} (h : SmallSlopeOn V ε C) (hd : D ⊆ C) : SmallSlopeOn V ε D :=
  fun x hx y hy => h x (hd hx) y (hd hy)

/-- Taking closures preserves the slope bound, so the ambient pieces may
always be chosen Borel. -/
theorem SmallSlopeOn.closure {n : ℕ} {V : Submodule ℝ (Space n)} {ε : ℝ≥0}
    {C : Set (Space n)} (h : SmallSlopeOn V ε C) : SmallSlopeOn V ε (closure C) := by
  let normal (p : Space n × Space n) := ‖Vᗮ.starProjection (p.1 - p.2)‖
  let tangent (p : Space n × Space n) := ‖V.starProjection (p.1 - p.2)‖
  have hdiff : Continuous (fun p : Space n × Space n => p.1 - p.2) :=
    continuous_fst.sub continuous_snd
  have hnormal : Continuous normal :=
    (Vᗮ.starProjection.continuous.comp hdiff).norm
  have htangent : Continuous tangent :=
    (V.starProjection.continuous.comp hdiff).norm
  let W : Set (Space n × Space n) := {p | normal p ≤ (ε : ℝ) * tangent p}
  have hc : IsClosed W := isClosed_le hnormal (continuous_const.mul htangent)
  have hs : C ×ˢ C ⊆ W := fun p hp => h p.1 hp.1 p.2 hp.2
  have hv : _root_.closure (C ×ˢ C) ⊆ W := closure_minimal hs hc
  rw [closure_prod_eq] at hv
  intro x hx y hy
  change normal (x, y) ≤ (ε : ℝ) * tangent (x, y)
  exact hv (show (x, y) ∈ _root_.closure C ×ˢ _root_.closure C from ⟨hx, hy⟩)

theorem SmallSlopeOn.projection_injOn {n : ℕ} {V : Submodule ℝ (Space n)} {ε : ℝ≥0}
    {C : Set (Space n)} (h : SmallSlopeOn V ε C) : InjOn V.orthogonalProjectionOnto C := by
  intro x hx y hy hp
  have hh : V.starProjection (x - y) = 0 := by
    rw [map_sub, Submodule.starProjection_apply, Submodule.starProjection_apply, hp, sub_self]
  have hn := h x hx y hy
  rw [hh, norm_zero, mul_zero, norm_le_zero_iff] at hn
  have hsum := V.starProjection_add_starProjection_orthogonal (x - y)
  rw [hh, hn, add_zero] at hsum
  exact sub_eq_zero.mp hsum.symm

/-- On the projected set the inverse of the horizontal projection has a
well-defined Lipschitz normal coordinate. -/
theorem SmallSlopeOn.exists_height {n : ℕ} {V : Submodule ℝ (Space n)} {ε : ℝ≥0}
    {C : Set (Space n)} (h : SmallSlopeOn V ε C) :
    ∃ g : V → Vᗮ, LipschitzOnWith ε g (V.orthogonalProjectionOnto '' C) ∧
      ∀ x ∈ C, g (V.orthogonalProjectionOnto x) = Vᗮ.orthogonalProjectionOnto x := by
  classical
  let p := V.orthogonalProjectionOnto
  let g (v : V) := Vᗮ.orthogonalProjectionOnto (invFunOn p C v)
  have hg (x) (hx : x ∈ C) : g (p x) = Vᗮ.orthogonalProjectionOnto x :=
    congrArg Vᗮ.orthogonalProjectionOnto (h.projection_injOn.leftInvOn_invFunOn hx)
  refine ⟨g, LipschitzOnWith.of_dist_le_mul ?_, hg⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [hg x hx, hg y hy]
  simpa only [p, dist_eq_norm, ← map_sub, Submodule.starProjection_apply, Submodule.norm_coe]
    using h x hx y hy

private theorem regular_piece_slope {k n : ℕ} (A : Space k →L[ℝ] Space n)
    (ha : Injective A) (ε : ℝ≥0) (he : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (f : Space k → Space n) T, ApproximatesLinearOn f A T δ →
      SmallSlopeOn A.range ε (f '' T) := by
  obtain ⟨K, hK, hanti⟩ := A.toLinearMap.injective_iff_antilipschitz.mp ha
  let δ : ℝ≥0 := ε / ((1 + ε) * K)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hscale : (1 + (ε : ℝ)) * (δ : ℝ) * (K : ℝ) = ε := by
    dsimp [δ]
    field_simp [show 1 + (ε : ℝ) ≠ 0 by positivity, show (K : ℝ) ≠ 0 from ne_of_gt hK]
  refine ⟨δ, hδ,?_⟩
  intro f T happ
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  let V := A.range
  let w := f x - f y
  let v := A (x - y)
  have hv : v ∈ V := ⟨x - y, rfl⟩
  have hNv : Vᗮ.starProjection v = 0 := Submodule.starProjection_orthogonal_apply_eq_zero hv
  have hPv : V.starProjection v = v := Submodule.starProjection_eq_self_iff.mpr hv
  have herr : (1 + (ε : ℝ)) * ‖w - v‖ ≤ (ε : ℝ) * ‖v‖ := by
    calc
      _ ≤ (1 + (ε : ℝ)) * ((δ : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (happ x hx y hy) (by positivity)
      _ ≤ (1 + (ε : ℝ)) * ((δ : ℝ) * ((K : ℝ) * ‖v‖)) := by
        gcongr
        exact A.bound_of_antilipschitz hanti (x - y)
      _ = _ := by rw [← mul_assoc, ← mul_assoc, hscale]
  have hn : ‖Vᗮ.starProjection w‖ ≤ ‖w - v‖ := by
    simpa only [map_sub, hNv, sub_zero] using Vᗮ.norm_starProjection_apply_le (w - v)
  have hp : ‖V.starProjection w - v‖ ≤ ‖w - v‖ := by
    simpa only [map_sub, hPv] using V.norm_starProjection_apply_le (w - v)
  have hvle := (norm_le_norm_add_norm_sub (V.starProjection w) v).trans
    (add_le_add le_rfl hp)
  have hmul := mul_le_mul_of_nonneg_left hvle ε.coe_nonneg
  change ‖Vᗮ.starProjection w‖ ≤ (ε : ℝ) * ‖V.starProjection w‖
  linarith only [hn, herr, hmul]

private theorem regular_closed_cover {k n : ℕ} (f : Space k → Space n) (S : Set (Space k))
    (A : Space k → Space k →L[ℝ] Space n) (hf : ∀ x ∈ S, HasFDerivWithinAt f (A x) S x)
    (hr : ∀ x ∈ S, Injective (A x)) (ε : ℝ≥0) (he : 0 < ε) :
    ∃ (C : ℕ → Set (Space n)) (V : ℕ → Submodule ℝ (Space n)),
      (f '' S ⊆ ⋃ i, C i) ∧ ∀ i, IsClosed (C i) ∧ SmallSlopeOn (V i) ε (C i) ∧
        ((C i).Nonempty → Module.finrank ℝ (V i) = k) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => ∅, fun _ => ⊥, by simp, ?_⟩
    intro i
    exact ⟨isClosed_empty, fun _ hx => hx.elim, by simp⟩
  have hv (L : Space k →L[ℝ] Space n) : ∃ δ : ℝ≥0, 0 < δ ∧
      (Injective L → ∀ T, ApproximatesLinearOn f L T δ → SmallSlopeOn L.range ε (f '' T)) := by
    by_cases h : Injective L
    · obtain ⟨δ, hd, hp⟩ := regular_piece_slope L h ε he
      exact ⟨δ, hd, fun _ => hp f⟩
    · exact ⟨1, zero_lt_one, fun hi => (h hi).elim⟩
  choose δ hd hp using hv
  obtain ⟨T, L, _, _, hcov, happ, hder⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt
    f S A hf δ (fun B => (hd B).ne')
  refine ⟨fun i => closure (f '' (S ∩ T i)), fun i => (L i).range, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
    exact mem_iUnion.mpr ⟨i, subset_closure ⟨x, ⟨hx, hi⟩, rfl⟩⟩
  · intro i
    obtain ⟨x, hx, hL⟩ := hder hne i
    have hi : Injective (L i) := by rw [hL]; exact hr x hx
    refine ⟨isClosed_closure, (hp _ hi _ (happ i)).closure, fun _ => ?_⟩
    simpa only [finrank_euclideanSpace_fin] using LinearMap.finrank_range_of_inj
      (f := (L i).toLinearMap) hi

/-- Arbitrary Lipschitz images, including images of nonmeasurable parameter
domains, have countable closed small-slope coverings up to a null remainder. -/
theorem lipschitzOn_smallSlope_cover {k n : ℕ} (f : Space k → Space n)
    (D : Set (Space k)) {K : ℝ≥0} (h : LipschitzOnWith K f D) (ε : ℝ≥0) (he : 0 < ε) :
    ∃ (C : ℕ → Set (Space n)) (V : ℕ → Submodule ℝ (Space n)),
      (∀ i, IsClosed (C i) ∧ SmallSlopeOn (V i) ε (C i) ∧
         ((C i).Nonempty → Module.finrank ℝ (V i) = k)) ∧
      hmeasure k ((f '' D) \ ⋃ i, C i) = 0 := by
  let A := fderivWithin ℝ f D
  let N := {x | x ∈ D ∧ ¬DifferentiableWithinAt ℝ f D x}
  let Z := {x | x ∈ D ∧ DifferentiableWithinAt ℝ f D x ∧ ¬Injective (A x)}
  let R := {x | x ∈ D ∧ DifferentiableWithinAt ℝ f D x ∧ Injective (A x)}
  have hN : volume N = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h.ae_differentiableWithinAt_of_mem (μ := volume)] with x hx
    exact fun hh => hh.2 (hx hh.1)
  have hN' : hmeasure k N = 0 := by
    rw [hmeasure, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    exact hN
  have himN : hmeasure k (f '' N) = 0 := by
    have hv := hmeasure_image_le_of_dist_le k f (id : Space k → Space k) (C := K) (T := N)
      (fun x hx y hy => h.dist_le_mul x hx.1 y hy.1)
    rw [Set.image_id, hN', mul_zero] at hv
    exact nonpos_iff_eq_zero.mp hv
  have himZ := critical_image_hmeasure_zero f Z A
    (fun x hx => hx.2.1.hasFDerivWithinAt.mono (show Z ⊆ D from fun _ hy => hy.1))
    (fun _ hx => hx.2.2)
  obtain ⟨C, V, hcov, hC⟩ := regular_closed_cover f R A
    (fun x hx => hx.2.1.hasFDerivWithinAt.mono (show R ⊆ D from fun _ hy => hy.1))
    (fun _ hx => hx.2.2) ε he
  refine ⟨C, V, hC, measure_mono_null ?_ (measure_union_null himN himZ)⟩
  rintro z ⟨⟨x, hx, rfl⟩, hout⟩
  by_cases hd : DifferentiableWithinAt ℝ f D x
  · by_cases hi : Injective (A x)
    · exact (hout (hcov ⟨x, ⟨hx, hd, hi⟩, rfl⟩)).elim
    · exact Or.inr ⟨x, ⟨hx, hd, hi⟩, rfl⟩
  · exact Or.inl ⟨x, ⟨hx, hd⟩, rfl⟩

/-- The small-slope decomposition for the precise rectifiability predicate
used for barriers, with countably many Borel ambient patches. -/
theorem Rectifiable.smallSlope_cover {k n : ℕ} {B : Set (Space n)} (h : Rectifiable k B)
    (ε : ℝ≥0) (he : 0 < ε) :
    ∃ (C : ℕ → Set (Space n)) (V : ℕ → Submodule ℝ (Space n)),
      (∀ i, IsClosed (C i) ∧ SmallSlopeOn (V i) ε (C i) ∧
         ((C i).Nonempty → Module.finrank ℝ (V i) = k)) ∧
      hmeasure k (B \ ⋃ i, C i) = 0 := by
  classical
  obtain ⟨_, D, f, hL, hrest⟩ := h
  choose K hK using hL
  choose C V hC hN using fun i => lipschitzOn_smallSlope_cover (f i) (D i) (hK i) ε he
  let W (i : ℕ) := C i.unpair.1 i.unpair.2
  refine ⟨W, fun i => V i.unpair.1 i.unpair.2, fun i => hC _ _,?_⟩
  apply measure_mono_null _ (measure_union_null hrest (measure_iUnion_null_iff.mpr hN))
  rintro z ⟨hz, hn⟩
  by_cases him : z ∈ ⋃ i, f i '' D i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp him
    apply Or.inr
    refine mem_iUnion.mpr ⟨i, hi,?_⟩
    intro hzc
    obtain ⟨j, hj⟩ := mem_iUnion.mp hzc
    exact hn (mem_iUnion.mpr ⟨Nat.pair i j, by simpa only [W, Nat.unpair_pair] using hj⟩)
  · exact Or.inl ⟨hz, him⟩

/-- Disjoint Borel graph patches contained in the original rectifiable
set. Their coordinate domains are Borel, and the sum of their Lebesgue
volumes is bounded by the original Hausdorff measure with constant one. -/
theorem Rectifiable.disjoint_smallSlope_cover {k n : ℕ} {B : Set (Space n)}
    (h : Rectifiable k B) (ε : ℝ≥0) (he : 0 < ε) :
    ∃ (C : ℕ → Set (Space n)) (V : ℕ → Submodule ℝ (Space n)),
      (∀ i, MeasurableSet (C i) ∧ C i ⊆ B ∧ SmallSlopeOn (V i) ε (C i) ∧
        ((C i).Nonempty → Module.finrank ℝ (V i) = k) ∧
        MeasurableSet ((V i).orthogonalProjectionOnto '' C i)) ∧
      Pairwise (Disjoint on C) ∧ hmeasure k (B \ ⋃ i, C i) = 0 ∧
      (∑' i, volume ((V i).orthogonalProjectionOnto '' C i)) ≤ hmeasure k B := by
  classical
  obtain ⟨U, V, hU, hN⟩ := h.smallSlope_cover ε he
  obtain ⟨B₀, hsub, hB₀, hae⟩ := h.1.exists_measurable_subset_ae_eq
  let C i := B₀ ∩ disjointed U i
  have hC (i) : MeasurableSet (C i) :=
    hB₀.inter (MeasurableSet.disjointed (fun j => (hU j).1.measurableSet) i)
  have hCU (i) : C i ⊆ U i := inter_subset_right.trans (disjointed_subset U i)
  have hCB (i) : C i ⊆ B := inter_subset_left.trans hsub
  have hS (i) := (hU i).2.1.mono (hCU i)
  have hdim (i) (hn : (C i).Nonempty) : Module.finrank ℝ (V i) = k :=
    (hU i).2.2 (hn.mono (hCU i))
  have hdis : Pairwise (Disjoint on C) :=
    pairwise_disjoint_mono (disjoint_disjointed U) fun _ => inter_subset_right
  refine ⟨C, V, fun i => ⟨hC i, hCB i, hS i, hdim i, (hC i).image_of_continuousOn_injOn
    (V i).orthogonalProjectionOnto.continuous.continuousOn (hS i).projection_injOn⟩, hdis,?_,?_⟩
  · change hmeasure k (B \ ⋃ i, B₀ ∩ disjointed U i) = 0
    rw [← inter_iUnion, iUnion_disjointed]
    apply measure_mono_null _ (measure_union_null (ae_eq_set.mp hae).2 hN)
    exact fun z hz => by
      by_cases hm : z ∈ B₀
      · exact Or.inr ⟨hz.1, fun hu => hz.2 ⟨hm, hu⟩⟩
      · exact Or.inl ⟨hz.1, hm⟩
  · have hproj (i) : volume ((V i).orthogonalProjectionOnto '' C i) ≤ hmeasure k (C i) := by
      rcases (C i).eq_empty_or_nonempty with hi | hi
      · simp [hi]
      have hm : (Measure.euclideanHausdorffMeasure k : Measure (V i)) = volume := by
        rw [← hdim i hi, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
      rw [← hm]
      simp only [hmeasure, Measure.euclideanHausdorffMeasure_def, smul_apply,
        ENNReal.smul_def, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hausdorffMeasure_orthogonalProjectionOnto_le
        (V i) k (C i) (Nat.cast_nonneg _)) bot_le
    exact (tsum_le_tsum hproj).trans <| (measure_iUnion hdis hC).ge.trans
      (measure_mono (iUnion_subset hCB))

end OpaqueSets
