/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryIntervalLabels
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryLinePointObservables
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CloseGapFactorialMoment
import Mathlib.Tactic

/-! The Airy interval restriction in Dauvergne–Virág Corollary 5.6
supplies the determinantal correlation law used by Proposition 5.4. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal
open PathLaws.BrownianBridgeGibbs

namespace PathLaws.LastPassage

noncomputable section

/-- Ensembles whose labels at time `t` are strictly decreasing and tend to `-∞`,
as required for the interval block in `exists_interval_label_block`. -/
abbrev AiryIntervalSource (t : ℝ) :=
  {L : LineEnsemble // StrictAnti (fun j => L j t) ∧ Tendsto (fun j => L j t) atTop atBot}

/-- The upper threshold is attained, by `exists_interval_label_block`. -/
theorem threshold_exists (t b : ℝ) (L : AiryIntervalSource t) :
    ∃ j, L.val j t ≤ b := by
  -- The block lemma supplies a label below the upper threshold.
  obtain ⟨p, _, _, hp, _, _⟩ :=
    exists_interval_label_block L.property.1.antitone L.property.2 (a := b) (b := b) le_rfl
  exact ⟨p, (hp p).2 le_rfl⟩

/-- The strict lower threshold is attained, by `exists_interval_label_block`. -/
theorem strict_threshold_exists (t a : ℝ) (L : AiryIntervalSource t) :
    ∃ j, L.val j t < a := by
  -- The same block lemma supplies a label below the lower threshold.
  obtain ⟨_, q, _, _, hq, _⟩ :=
    exists_interval_label_block L.property.1.antitone L.property.2 (a := a) (b := a) le_rfl
  exact ⟨q, (hq q).2 le_rfl⟩

/-- First label at or below `b`, as in `exists_interval_label_block`. -/
def intervalUpperIndex (t b : ℝ) (L : AiryIntervalSource t) : ℕ :=
  Nat.find (threshold_exists t b L)

/-- First label strictly below `a`, as in `exists_interval_label_block`. -/
def intervalLowerIndex (t a : ℝ) (L : AiryIntervalSource t) : ℕ :=
  Nat.find (strict_threshold_exists t a L)

/-- The upper threshold index is measurable by evaluation, supporting the
interval restriction in `exists_interval_label_block`. -/
theorem measurable_intervalUpperIndex (t b : ℝ) : Measurable (intervalUpperIndex t b) := by
  classical
  -- Each threshold event is a measurable evaluation test.
  apply measurable_find (threshold_exists t b)
  intro k
  exact measurableSet_le ((ContinuousMap.measurable_eval t).comp
    ((measurable_pi_apply k).comp measurable_subtypeVal)) measurable_const

/-- The lower threshold index is measurable by evaluation, supporting the
interval restriction in `exists_interval_label_block`. -/
theorem measurable_intervalLowerIndex (t a : ℝ) : Measurable (intervalLowerIndex t a) := by
  classical
  -- Each strict threshold event is a measurable evaluation test.
  apply measurable_find (strict_threshold_exists t a)
  intro k
  exact measurableSet_lt ((ContinuousMap.measurable_eval t).comp
    ((measurable_pi_apply k).comp measurable_subtypeVal)) measurable_const

/-- The least upper and lower threshold indices give the interval block of
`exists_interval_label_block`. -/
theorem interval_indices_block (t a b : ℝ) (hab : a ≤ b) (L : AiryIntervalSource t) :
    intervalUpperIndex t b L ≤ intervalLowerIndex t a L ∧
    ∀ j, L.val j t ∈ Icc a b ↔
      intervalUpperIndex t b L ≤ j ∧ j < intervalLowerIndex t a L := by
  -- Compare the least indices with the block lemma's characterized indices.
  obtain ⟨p, q, hpq, hp, hq, hblock⟩ :=
    exists_interval_label_block L.property.1.antitone L.property.2 hab
  have hp' : intervalUpperIndex t b L = p := by
    apply Nat.le_antisymm
    · exact Nat.find_min' (threshold_exists t b L) ((hp p).2 le_rfl)
    · exact (hp _).1 (Nat.find_spec (threshold_exists t b L))
  have hq' : intervalLowerIndex t a L = q := by
    apply Nat.le_antisymm
    · exact Nat.find_min' (strict_threshold_exists t a L) ((hq q).2 le_rfl)
    · exact (hq _).1 (Nat.find_spec (strict_threshold_exists t a L))
  rw [hp', hq']
  exact ⟨hpq, hblock⟩

/-- The increasing enumeration of the interval label block from
`exists_interval_label_block`. -/
def intervalConfiguration (t a b : ℝ) (hab : a ≤ b) (L : AiryIntervalSource t) :
    PathLaws.DL.IntervalConfiguration a b := by
  let p := intervalUpperIndex t b L
  let q := intervalLowerIndex t a L
  have hb := interval_indices_block t a b hab L
  refine ⟨q - p, ⟨fun i => L.val (q - 1 - i.val) t, ?_, ?_⟩⟩
  · -- Reverse the strictly decreasing label sequence.
    intro i j hij
    apply L.property.1
    have hi := i.isLt
    have hj := j.isLt
    have hij' : i.val < j.val := hij
    dsimp [p, q] at *
    omega
  · -- Every reversed label belongs to the interval block.
    intro i
    apply (hb.2 _).2
    have hi := i.isLt
    dsimp [p, q] at *
    omega

/-- Reversing the block in `exists_interval_label_block` identifies its ranks
with exactly the labels whose heights belong to the interval. -/
def intervalRankEquiv (t a b : ℝ) (hab : a ≤ b) (L : AiryIntervalSource t) :
    Fin (intervalLowerIndex t a L - intervalUpperIndex t b L) ≃
      {j : ℕ // L.val j t ∈ Icc a b} := by
  let p := intervalUpperIndex t b L
  let q := intervalLowerIndex t a L
  have hb := interval_indices_block t a b hab L
  refine Equiv.ofBijective (fun i => ⟨q - 1 - i.val, ?_⟩) ?_
  · -- The reversed rank lies in the contiguous block.
    apply (hb.2 _).2
    have hi := i.isLt
    dsimp [p, q] at *
    omega
  · constructor
    · -- Distinct ranks give distinct labels.
      intro i j hij
      have h := congrArg Subtype.val hij
      have hi := i.isLt
      have hj := j.isLt
      apply Fin.ext
      dsimp [p, q] at *
      omega
    · -- Each label in the block has a reversed rank.
      rintro ⟨j, hj⟩
      have hj' := (hb.2 j).1 hj
      refine ⟨⟨q - 1 - j, ?_⟩, ?_⟩
      · dsimp [p, q] at *
        omega
      · apply Subtype.ext
        dsimp [p, q] at *
        omega

/-- Reindex the distinct-label tuples through the reversed enumeration
from `exists_interval_label_block` for the interval restriction in
Dauvergne–Virág Corollary 5.6. -/
def intervalTupleEquiv (t a b : ℝ) (hab : a ≤ b) (L : AiryIntervalSource t) (n : ℕ) :
    ((Fin 2 × Fin n) ↪ Fin (intervalLowerIndex t a L - intervalUpperIndex t b L)) ≃
      ((Fin 2 × Fin n) ↪ {j : ℕ // L.val j t ∈ Icc a b}) :=
  Equiv.embeddingCongr (Equiv.refl _) (intervalRankEquiv t a b hab L)

/-- The tuple bijection preserves the heights in the reversed enumeration from
`exists_interval_label_block`. -/
theorem intervalTupleEquiv_height (t a b : ℝ) (hab : a ≤ b) (L : AiryIntervalSource t)
    (n : ℕ) (e : (Fin 2 × Fin n) ↪
      Fin (intervalLowerIndex t a L - intervalUpperIndex t b L)) (i : Fin 2 × Fin n) :
    L.val ((intervalTupleEquiv t a b hab L n e i).val) t =
      (intervalConfiguration t a b hab L).2.val (e i) := by
  -- Both sides evaluate the same label in the reversed interval block.
  rfl

/-- The finite sum over interval labels equals the coordinate factorial sum,
using the tuple bijection for Dauvergne–Virág Proposition 5.4. -/
theorem interval_label_sum_eq_coordinate (t a b : ℝ) (hab : a ≤ b)
    (L : AiryIntervalSource t) (n : ℕ) (f : (Fin 2 × Fin n → ℝ) → ℝ≥0∞) :
    letI : Fintype {j : ℕ // L.val j t ∈ Icc a b} :=
      Fintype.ofEquiv _ (intervalRankEquiv t a b hab L)
    (∑ e : (Fin 2 × Fin n) ↪ {j : ℕ // L.val j t ∈ Icc a b},
      f (fun i => L.val (e i).val t)) =
      PathLaws.DL.coordinateFactorialSum (intervalConfiguration t a b hab L).2.val f := by
  classical
  -- Reindex the finite sum by the reversed-rank tuple bijection.
  let : Fintype {j : ℕ // L.val j t ∈ Icc a b} :=
    Fintype.ofEquiv _ (intervalRankEquiv t a b hab L)
  unfold PathLaws.DL.coordinateFactorialSum
  rw [← (intervalTupleEquiv t a b hab L n).sum_comp]
  apply Finset.sum_congr rfl
  intro e _
  exact congrArg f (funext (intervalTupleEquiv_height t a b hab L n e))

/-- The interval-label embeddings correspond to injective tuples of labels
in the interval, with the order of `sumDistinctPoints` reindexed by
`finProdFinEquiv` (Dauvergne–Virág Proposition 5.4). -/
def intervalLabelTupleEquiv (t a b : ℝ) (L : AiryIntervalSource t) (n : ℕ) :
    ((Fin 2 × Fin n) ↪ {j : ℕ // L.val j t ∈ Icc a b}) ≃
      {z : Fin (2 * n) → ℕ // Function.Injective z ∧
        ∀ i, L.val (z i) t ∈ Icc a b} where
  toFun e := ⟨fun i => (e (finProdFinEquiv.symm i)).val, by
    constructor
    · intro i j h
      apply finProdFinEquiv.symm.injective
      exact e.injective (Subtype.ext h)
    · intro i
      exact (e (finProdFinEquiv.symm i)).property⟩
  invFun z := ⟨fun i => ⟨z.val (finProdFinEquiv i), z.property.2 _⟩, by
    intro i j h
    apply finProdFinEquiv.injective
    exact z.property.1 (congrArg Subtype.val h)⟩
  left_inv e := by
    apply DFunLike.ext
    intro i
    apply Subtype.ext
    change (e (finProdFinEquiv.symm (finProdFinEquiv i))).val = (e i).val
    simp only [Equiv.symm_apply_apply]
  right_inv z := by
    apply Subtype.ext
    funext i
    change z.val (finProdFinEquiv (finProdFinEquiv.symm i)) = z.val i
    simp only [Equiv.apply_symm_apply]

/-- The injective interval-label tuples, ordered as in
`AiryLinePointObservables.sumDistinctPoints`, give the factorial coordinate
sum of Dauvergne–Virág Proposition 5.4. -/
theorem interval_tuple_sum_eq_coordinate (t a b : ℝ) (hab : a ≤ b)
    (L : AiryIntervalSource t) (n : ℕ) (f : (Fin 2 × Fin n → ℝ) → ℝ≥0∞) :
    letI : Fintype {j : ℕ // L.val j t ∈ Icc a b} :=
      Fintype.ofEquiv _ (intervalRankEquiv t a b hab L)
    letI : Fintype {z : Fin (2 * n) → ℕ // Function.Injective z ∧
        ∀ i, L.val (z i) t ∈ Icc a b} :=
      Fintype.ofEquiv _ (intervalLabelTupleEquiv t a b L n)
    (∑ z : {z : Fin (2 * n) → ℕ // Function.Injective z ∧
        ∀ i, L.val (z i) t ∈ Icc a b},
      f (fun i => L.val (z.val (finProdFinEquiv i)) t)) =
      PathLaws.DL.coordinateFactorialSum (intervalConfiguration t a b hab L).2.val f := by
  classical
  -- Reindex the finite supported tuples by the interval-label embeddings.
  let : Fintype {j : ℕ // L.val j t ∈ Icc a b} :=
    Fintype.ofEquiv _ (intervalRankEquiv t a b hab L)
  let : Fintype {z : Fin (2 * n) → ℕ // Function.Injective z ∧
      ∀ i, L.val (z i) t ∈ Icc a b} :=
    Fintype.ofEquiv _ (intervalLabelTupleEquiv t a b L n)
  rw [← (intervalLabelTupleEquiv t a b L n).sum_comp]
  convert interval_label_sum_eq_coordinate t a b hab L n f using 1
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  funext i
  change L.val (e (finProdFinEquiv.symm (finProdFinEquiv i))).val t = L.val (e i).val t
  rw [Equiv.symm_apply_apply]

/-- The interval restriction in Dauvergne–Virág Corollary 5.6 is measurable
using the fixed-size strata of the Lean sigma type `IntervalConfiguration`. -/
theorem measurable_intervalConfiguration (t a b : ℝ) (hab : a ≤ b) :
    Measurable (intervalConfiguration t a b hab) := by
  classical
  intro s hs
  -- The two first-index events define measurable block strata.
  have hstrata (p q : ℕ) : MeasurableSet
      {L : AiryIntervalSource t | intervalUpperIndex t b L = p ∧
        intervalLowerIndex t a L = q} :=
    (measurableSet_singleton p).preimage (measurable_intervalUpperIndex t b) |>.inter
      ((measurableSet_singleton q).preimage (measurable_intervalLowerIndex t a))
  have hpiece (p q : ℕ) : MeasurableSet
      ({L : AiryIntervalSource t | intervalUpperIndex t b L = p ∧
        intervalLowerIndex t a L = q} ∩ intervalConfiguration t a b hab ⁻¹' s) := by
    let S : Set (AiryIntervalSource t) := {L | intervalUpperIndex t b L = p ∧
      intervalLowerIndex t a L = q}
    let v : S → (Fin (q - p) → ℝ) := fun L i => L.val.val (q - 1 - i.val) t
    -- On a fixed stratum the coordinates are fixed measurable evaluations.
    have hv : Measurable v := by
      apply Measurable.of_eval
      intro i
      exact (ContinuousMap.measurable_eval t).comp
        ((measurable_pi_apply (q - 1 - i.val)).comp
          (measurable_subtypeVal.comp measurable_subtypeVal))
    have hvalid (L : S) : StrictMono (v L) ∧ ∀ i, v L i ∈ Icc a b := by
      have h := (intervalConfiguration t a b hab L.val).2.property
      change StrictMono (fun i : Fin (intervalLowerIndex t a L.val - intervalUpperIndex t b L.val)
        => L.val.val (intervalLowerIndex t a L.val - 1 - i.val) t) ∧
        ∀ i : Fin (intervalLowerIndex t a L.val - intervalUpperIndex t b L.val),
          L.val.val (intervalLowerIndex t a L.val - 1 - i.val) t ∈ Icc a b at h
      rw [L.property.1, L.property.2] at h
      exact h
    let g : S → {x : Fin (q - p) → ℝ // StrictMono x ∧ ∀ i, x i ∈ Icc a b} :=
      fun L => ⟨v L, hvalid L⟩
    have hg : Measurable g := hv.subtype_mk
    let mk : {x : Fin (q - p) → ℝ // StrictMono x ∧ ∀ i, x i ∈ Icc a b} →
        PathLaws.DL.IntervalConfiguration a b := fun x => ⟨q - p, x⟩
    have hs' : MeasurableSet (mk ⁻¹' s) := by
      -- A measurable sigma event pulls back along each fixed constructor.
      have hs'' := hs
      change MeasurableSet[⨅ m, MeasurableSpace.map (Sigma.mk m) _] s at hs''
      exact (MeasurableSpace.measurableSet_iInf.mp hs'') (q - p)
    have heq (L : S) : Sigma.mk (q - p) (g L) = intervalConfiguration t a b hab L.val := by
      cases L with
      | mk L hL =>
        dsimp [S] at hL
        rcases hL with ⟨hp, hq⟩
        subst p
        subst q
        rfl
    have hm := hg hs'
    -- The stratum subtype has measurable image in the source.
    have him := (hstrata p q).subtype_image hm
    convert him using 1
    ext L
    change (L ∈ S ∧ intervalConfiguration t a b hab L ∈ s) ↔
      ∃ x : S, x ∈ g ⁻¹' (mk ⁻¹' s) ∧ x.val = L
    constructor
    · rintro ⟨hL, hsL⟩
      refine ⟨⟨L, hL⟩, ?_, rfl⟩
      change Sigma.mk (q - p) (g ⟨L, hL⟩) ∈ s
      rw [heq]
      exact hsL
    · rintro ⟨⟨L', hL'⟩, hsL', rfl⟩
      refine ⟨hL', ?_⟩
      change Sigma.mk (q - p) (g ⟨L', hL'⟩) ∈ s at hsL'
      rw [heq] at hsL'
      exact hsL'
  have heq : intervalConfiguration t a b hab ⁻¹' s =
      ⋃ p : ℕ, ⋃ q : ℕ, ({L : AiryIntervalSource t |
        intervalUpperIndex t b L = p ∧ intervalLowerIndex t a L = q} ∩
        intervalConfiguration t a b hab ⁻¹' s) := by
    ext L
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, _, h⟩ => h⟩
  -- Every source ensemble belongs to its own pair of index strata.
  rw [heq]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => hpiece p q

/-- The singleton-time restriction of Liao's `sumDistinctPoints` for
Aggarwal–Huang (2.1) equals the coordinate factorial sum in Dauvergne–Virág
Proposition 5.4 when the test vanishes outside the interval. -/
theorem sumDistinctPoints_eq_coordinate (t a b : ℝ) (hab : a ≤ b)
    (L : AiryIntervalSource t) (n : ℕ) (f : (Fin 2 × Fin n → ℝ) → ℝ≥0∞)
    (hf : ∀ x, (¬ ∀ i, x i ∈ Icc a b) → f x = 0) :
    AiryLinePointObservables.sumDistinctPoints ({t} : Finset ℝ) (2 * n) L.val
      (fun x => f (fun i => (x (finProdFinEquiv i)).2)) =
      PathLaws.DL.coordinateFactorialSum (intervalConfiguration t a b hab L).2.val f := by
  classical
  let T : Finset ℝ := {t}
  let τ : T := ⟨t, Finset.mem_singleton_self t⟩
  have ht (s : T) : s = τ := Subtype.ext (Finset.mem_singleton.mp s.property)
  let S : Set (Fin (2 * n) → T × ℕ) :=
    {z | Function.Injective z ∧ ∀ i, L.val (z i).2 t ∈ Icc a b}
  let g : (Fin (2 * n) → T × ℕ) → ℝ≥0∞ := fun z =>
    if Function.Injective z then
      f (fun i => L.val (z (finProdFinEquiv i)).2 t) else 0
  -- All physical time coordinates are the singleton time.
  have hsum : AiryLinePointObservables.sumDistinctPoints T (2 * n) L.val
      (fun x => f (fun i => (x (finProdFinEquiv i)).2)) = ∑' z, g z := by
    unfold AiryLinePointObservables.sumDistinctPoints
    apply tsum_congr
    intro z
    change (if Function.Injective z then
      f (fun i => L.val (z (finProdFinEquiv i)).2 (z (finProdFinEquiv i)).1.val)
        else 0) = g z
    simp only [g, ht, τ]
  -- Outside the supported distinct tuples, either the original summand is
  -- zero by its injectivity guard or the test vanishes.
  have hsupp : Function.support g ⊆ S := by
    intro z hz
    have hne : g z ≠ 0 := hz
    have hinj : Function.Injective z := by
      by_contra h
      exact hne (ite_eq_right h)
    refine ⟨hinj, ?_⟩
    intro i
    by_contra hi
    apply hne
    rw [show g z = f (fun j => L.val (z (finProdFinEquiv j)).2 t) from ite_eq_left hinj]
    apply hf
    intro h
    have hm := h (finProdFinEquiv.symm i)
    rw [Equiv.apply_symm_apply] at hm
    exact hi hm
  let U : Set (Fin (2 * n) → ℕ) :=
    {z | Function.Injective z ∧ ∀ i, L.val (z i) t ∈ Icc a b}
  -- Erase the constant time coordinate on the remaining tuples.
  let e : S ≃ U :=
    { toFun := fun z => ⟨fun i => (z.val i).2, fun i j h =>
        z.property.1 (Prod.ext ((ht _).trans (ht _).symm) h), z.property.2⟩
      invFun := fun z => ⟨fun i => (τ, z.val i), fun i j h =>
        z.property.1 (congrArg Prod.snd h), z.property.2⟩
      left_inv := fun z => Subtype.ext (funext fun i => Prod.ext (ht _).symm rfl)
      right_inv := fun _ => rfl }
  let : Fintype {j : ℕ // L.val j t ∈ Icc a b} :=
    Fintype.ofEquiv _ (intervalRankEquiv t a b hab L)
  let : Fintype U := Fintype.ofEquiv _ (intervalLabelTupleEquiv t a b L n)
  rw [hsum, ← tsum_subtype_eq_of_support_subset hsupp]
  -- Turn the reindexed series into the checked finite interval tuple sum.
  calc
    (∑' z : S, g z.val) = ∑' z : U, f (fun i => L.val (z.val (finProdFinEquiv i)) t) := by
      rw [← e.tsum_eq]
      exact tsum_congr fun z => ite_eq_left z.property.1
    _ = ∑ z : U, f (fun i => L.val (z.val (finProdFinEquiv i)) t) := tsum_fintype _
    _ = _ := interval_tuple_sum_eq_coordinate t a b hab L n f

/-- Transport the singleton-time Liao observable of Aggarwal–Huang (2.1)
to the measurable interval configuration law in Dauvergne–Virág Proposition 5.4 for a test that
vanishes outside the interval. -/
theorem lintegral_sumDistinctPoints_eq_coordinate (t a b : ℝ) (hab : a ≤ b)
    (μ : Measure (AiryIntervalSource t)) (n : ℕ)
    (f : (Fin 2 × Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f)
    (hsupp : ∀ x, (¬ ∀ i, x i ∈ Icc a b) → f x = 0) :
    (∫⁻ L, AiryLinePointObservables.sumDistinctPoints ({t} : Finset ℝ) (2 * n) L.val
      (fun x => f (fun i => (x (finProdFinEquiv i)).2)) ∂μ) =
      ∫⁻ s, PathLaws.DL.coordinateFactorialSum s.2.val f
        ∂(μ.map (intervalConfiguration t a b hab)) := by
  -- Pull the measurable coordinate observable back along the interval map.
  rw [lintegral_map (PathLaws.DL.measurable_coordinateFactorialSum hf)
    (measurable_intervalConfiguration t a b hab)]
  -- Identify its pullback pointwise with the literal Liao observable.
  exact lintegral_congr fun L => sumDistinctPoints_eq_coordinate t a b hab L n f hsupp

/-- The singleton-time factorial correlation formula of Aggarwal–Huang (2.1),
when supplied for the ensemble law, transports to the interval configuration
law of Dauvergne–Virág Proposition 5.4. -/
theorem hasDeterminantalFactorialCorrelation_interval (t a b : ℝ) (hab : a ≤ b)
    (μ : Measure (AiryIntervalSource t)) (K : ℝ → ℝ → ℝ)
    (hdensity : ∀ n : ℕ,
      let ν := PathLaws.DL.intervalPairVolume n a b
      let D := fun p : Fin n → ℝ × ℝ =>
        (pairedKernelMatrix (fun j => (p j).1) (fun j => (p j).2) K).det
      AEMeasurable D ν ∧ 0 ≤ᵐ[ν] D)
    (hsource : ∀ (n : ℕ) (f : (Fin 2 × Fin n → ℝ) → ℝ≥0∞), Measurable f →
      (∫⁻ L, AiryLinePointObservables.sumDistinctPoints ({t} : Finset ℝ) (2 * n) L.val
        (fun x => f (fun i => (x (finProdFinEquiv i)).2)) ∂μ) =
      ∫⁻ p : Fin n → ℝ × ℝ,
        f (fun i => if i.1 = 0 then (p i.2).1 else (p i.2).2) *
        ENNReal.ofReal ((pairedKernelMatrix
          (fun j => (p j).1) (fun j => (p j).2) K).det)
        ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ).prod volume)) :
    PathLaws.DL.HasDeterminantalFactorialCorrelation
      (μ.map (intervalConfiguration t a b hab)) K := by
  classical
  intro n
  refine ⟨(hdensity n).1, (hdensity n).2, ?_⟩
  intro f hf
  let S : Set (Fin 2 × Fin n → ℝ) := {x | ∀ i, x i ∈ Icc a b}
  let I : Set (Fin n → ℝ × ℝ) := {p | ∀ j, (p j).1 ∈ Icc a b ∧ (p j).2 ∈ Icc a b}
  let q : (Fin n → ℝ × ℝ) → (Fin 2 × Fin n → ℝ) :=
    fun p i => if i.1 = 0 then (p i.2).1 else (p i.2).2
  have hS : MeasurableSet S := by
    simp only [S, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (measurable_pi_apply i)
  have hI : MeasurableSet I := by
    simp only [I, Set.ofPred_forall, Set.ofPred_and]
    exact MeasurableSet.iInter fun j =>
      (measurableSet_Icc.preimage ((measurable_pi_apply j).fst)).inter
        (measurableSet_Icc.preimage ((measurable_pi_apply j).snd))
  have hq (p : Fin n → ℝ × ℝ) : q p ∈ S ↔ p ∈ I := by
    simp only [S, I, Set.mem_ofPred_eq, q]
    constructor
    · intro h j
      exact ⟨h (0, j), h (1, j)⟩
    · intro h ⟨i, j⟩
      fin_cases i
      · simpa using (h j).1
      · simpa using (h j).2
  let g := S.indicator f
  have hg : Measurable g := hf.indicator hS
  have hgs : ∀ x, (¬ ∀ i, x i ∈ Icc a b) → g x = 0 := by
    intro x hx
    exact Set.indicator_of_notMem (show x ∉ S from hx) _
  -- The cutoff is invisible on every tuple of configuration points.
  have hcoord (s : PathLaws.DL.IntervalConfiguration a b) :
      PathLaws.DL.coordinateFactorialSum s.2.val g =
        PathLaws.DL.coordinateFactorialSum s.2.val f := by
    unfold PathLaws.DL.coordinateFactorialSum
    apply Finset.sum_congr rfl
    intro e _
    exact Set.indicator_of_mem (show (fun i => s.2.val (e i)) ∈ S from
      fun i => s.2.property.2 (e i)) _
  -- The source formula for the cutoff restricts its ambient integral to I.
  have hright : (fun p => g (q p) * ENNReal.ofReal
      ((pairedKernelMatrix (fun j => (p j).1) (fun j => (p j).2) K).det)) =
      I.indicator (fun p => f (q p) * ENNReal.ofReal
        ((pairedKernelMatrix (fun j => (p j).1) (fun j => (p j).2) K).det)) := by
    funext p
    by_cases hp : p ∈ I <;> simp [g, hq, hp]
  have h := (lintegral_sumDistinctPoints_eq_coordinate t a b hab μ n g hg hgs).symm.trans
    (hsource n g hg)
  rw [hright, lintegral_indicator hI] at h
  simpa only [hcoord, PathLaws.DL.intervalPairVolume] using h


end
end PathLaws.LastPassage
