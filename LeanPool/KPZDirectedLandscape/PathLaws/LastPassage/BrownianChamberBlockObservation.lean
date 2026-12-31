/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.OCY.TodaDoobInteriorBlockLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobPathConsistency

/-! # Compact chamber block observations -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

open Polymer.OCY
local instance exteriorCompact (T a b : ℝ≥0) :
    LocallyCompactSpace (InteriorBlockExterior T a b) :=
  ((isClosed_Iic.union isClosed_Ici).inter isClosed_Iic).locallyCompactSpace

/-- The literal exterior and complementary paths of a compact chamber path,
using the observation carrier of `free_toda_interior_block_joint`. -/
def chamberBlockObserve {N : ℕ} (I : Finset (Fin (N + 1))) (T a b : ℝ≥0)
    (X : Fin (N + 1) → C(Icc (0 : ℝ) T, ℝ)) : InteriorBlockObservation I T a b :=
  (fun i => ⟨fun v => X i ⟨v.val, v.val.coe_nonneg, v.property.2⟩, by fun_prop⟩,
   fun i => X i)

/-- The selected compact segments, in the carrier of
`free_toda_interior_block_joint`. -/
def chamberBlockSegment {N : ℕ} (I : Finset (Fin (N + 1))) {T a b : ℝ≥0}
    (hbt : b ≤ T) (X : Fin (N + 1) → C(Icc (0 : ℝ) T, ℝ)) :
    {i // i ∈ I} → InteriorBlockWindow a b :=
  fun i => ⟨fun u => X i ⟨u.val, a.coe_nonneg.trans u.property.1, u.property.2.trans hbt⟩,
      by fun_prop⟩

/-- The compact exterior observation is measurable by coordinate evaluation,
using the observation carrier of `free_toda_interior_block_joint`. -/
theorem measurable_chamberBlockObserve {N : ℕ} (I : Finset (Fin (N + 1)))
    (T a b : ℝ≥0) : Measurable (chamberBlockObserve I T a b) := by
  -- Evaluate each selected exterior path and each complementary full path.
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro v
    change Measurable (fun X : Fin (N + 1) → C(Icc (0 : ℝ) T, ℝ) => X i.val ⟨v.val,
        v.val.coe_nonneg,
      v.property.2⟩)
    exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i.val)
  · exact Measurable.of_eval fun i => measurable_pi_apply i.val

/-- The selected compact segment is measurable by coordinate evaluation,
as in `free_toda_interior_block_joint`. -/
theorem measurable_chamberBlockSegment {N : ℕ} (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hbt : b ≤ T) : Measurable (chamberBlockSegment (a := a) I hbt) := by
  -- Restriction is measurable at each coordinate and time.
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  change Measurable (fun X : Fin (N + 1) → C(Icc (0 : ℝ) T, ℝ) => X i.val ⟨u.val, a.coe_nonneg.trans
    u.property.1, u.property.2.trans hbt⟩)
  exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i.val)

/-- Compact observation agrees with the Wiener input observation in
`free_toda_interior_block_joint`. -/
theorem chamberBlockObserve_paths {N : ℕ} (I : Finset (Fin (N + 1)))
    (T a b : ℝ≥0) (x : TodaState N) (w : InputPaths N) :
    chamberBlockObserve I T a b (fun i => brownianChamberPath T (x i) (w i)) =
      observeInteriorBlock I T a b x w := by
  -- Both observation components evaluate the same shifted Wiener paths.
  apply Prod.ext
  · funext i
    ext v
    rfl
  · funext i
    ext v
    rfl

/-- Compact segments agree with the Wiener input segments in
`free_toda_interior_block_joint`. -/
theorem chamberBlockSegment_paths {N : ℕ} (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hbt : b ≤ T) (x : TodaState N) (w : InputPaths N) :
    chamberBlockSegment I hbt (fun i => brownianChamberPath T (x i) (w i)) =
      interiorBlockSegment I a b x w := by
  -- Restrict each shifted Wiener coordinate to the same interval.
  funext i
  ext u
  rfl

/-- The full row at an exterior time, using the observation in
`free_toda_interior_block_joint`. -/
def chamberBlockExteriorRow {N : ℕ} {I : Finset (Fin (N + 1))} {T a b : ℝ≥0}
    (o : InteriorBlockObservation I T a b) (v : InteriorBlockExterior T a b) :
    Fin (N + 1) → ℝ :=
  fun i => if hi : i ∈ I then o.1 ⟨i, hi⟩ v
    else o.2 ⟨i, hi⟩ ⟨v.val, v.val.coe_nonneg, v.property.2⟩

/-- Strict order on the literal exterior, as in `brownianChamberSurvival`. -/
def chamberBlockExteriorOrder {N : ℕ} {I : Finset (Fin (N + 1))} {T a b : ℝ≥0}
    (o : InteriorBlockObservation I T a b) : Prop :=
  ∀ v, StrictMono (chamberBlockExteriorRow o v)

/-- Strict order of selected segments glued to the complementary paths on the
window, as in `brownianChamberSurvival`. -/
def chamberBlockInteriorOrder {N : ℕ} {I : Finset (Fin (N + 1))} {T a b : ℝ≥0}
    (hbt : b ≤ T) (o : InteriorBlockObservation I T a b)
    (z : {i // i ∈ I} → InteriorBlockWindow a b) : Prop :=
  ∀ u, StrictMono (fun i => interiorBlockWindowPaths hbt o z i u)

/-- The assembled exterior row equals the original compact row, by the
literal observations in `free_toda_interior_block_joint`. -/
theorem chamberBlockExteriorRow_observe {N : ℕ} (I : Finset (Fin (N + 1)))
    (T a b : ℝ≥0) (X : Fin (N + 1) → C(Icc (0 : ℝ) T, ℝ))
    (v : InteriorBlockExterior T a b) :
    chamberBlockExteriorRow (chamberBlockObserve I T a b X) v =
      fun i => X i ⟨v.val, v.val.coe_nonneg, v.property.2⟩ := by
  -- Both coordinate branches are the original path evaluated at v.
  classical
  funext i
  by_cases hi : i ∈ I
  · simp only [chamberBlockExteriorRow, chamberBlockObserve, dite_eq_left hi, ContinuousMap.coe_mk]
  · simp only [chamberBlockExteriorRow, chamberBlockObserve, dite_eq_right hi]; congr 1

/-- The assembled window row equals the original compact row, by the literal
segment and observation maps in `free_toda_interior_block_joint`. -/
theorem chamberBlockWindowPaths_observe {N : ℕ} (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hbt : b ≤ T) (X : Fin (N + 1) → C(Icc (0 : ℝ) T, ℝ))
    (u : Icc (a : ℝ) b) :
    (fun i => interiorBlockWindowPaths hbt (chamberBlockObserve I T a b X)
      (chamberBlockSegment I hbt X) i u) =
      fun i => X i ⟨u.val, a.coe_nonneg.trans u.property.1, u.property.2.trans hbt⟩ := by
  -- The selected and complementary branches agree on the window.
  classical
  funext i
  by_cases hi : i ∈ I
  · simp [interiorBlockWindowPaths, chamberBlockSegment, hi]
  · simp only [interiorBlockWindowPaths, chamberBlockObserve, dite_eq_right hi,
    ContinuousMap.coe_mk]; congr 1

/-- Compact chamber survival factors into exterior order and order on the
glued interval, including the endpoints; source `brownianChamberSurvival`. -/
theorem brownianChamberSurvival_block_factor {N : ℕ} (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hbt : b ≤ T)
    (X : Fin (N + 1) → C(Icc (0 : ℝ) T, ℝ)) :
    X ∈ brownianChamberSurvival T ↔
      chamberBlockExteriorOrder (chamberBlockObserve I T a b X) ∧
      chamberBlockInteriorOrder hbt (chamberBlockObserve I T a b X)
        (chamberBlockSegment I hbt X) := by
  -- Restrict survival to the exterior and the middle interval.
  constructor
  · intro h
    constructor
    · intro v
      rw [chamberBlockExteriorRow_observe]
      exact h ⟨v.val, v.val.coe_nonneg, v.property.2⟩
    · intro u
      rw [chamberBlockWindowPaths_observe]
      exact h ⟨u.val, a.coe_nonneg.trans u.property.1, u.property.2.trans hbt⟩
  · rintro ⟨he, hm⟩ u
    -- Every compact time lies in the exterior or in the middle interval.
    by_cases hleft : u.val ≤ a
    · let v : InteriorBlockExterior T a b :=
        ⟨⟨u.val, u.property.1⟩, Or.inl hleft, u.property.2⟩
      have h := he v
      rw [chamberBlockExteriorRow_observe] at h
      exact h
    · by_cases hright : (b : ℝ) ≤ u.val
      · let v : InteriorBlockExterior T a b :=
          ⟨⟨u.val, u.property.1⟩, Or.inr hright, u.property.2⟩
        have h := he v
        rw [chamberBlockExteriorRow_observe] at h
        exact h
      · let v : Icc (a : ℝ) b := ⟨u.val, le_of_not_ge hleft, le_of_not_ge hright⟩
        have h := hm v
        rw [chamberBlockWindowPaths_observe] at h
        exact h

/-- The terminal vector is read from the literal exterior even when `b = T`,
by `interiorBlockTerminal` and `brownianChamberEndpoint`. -/
theorem chamberBlockTerminal_observe {N : ℕ} (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hbt : b ≤ T)
    (X : Fin (N + 1) → C(Icc (0 : ℝ) T, ℝ)) :
    interiorBlockTerminal hbt (chamberBlockObserve I T a b X) =
      brownianChamberEndpoint T X := by
  -- The terminal time belongs to the right exterior, including b = T.
  classical
  funext i
  by_cases hi : i ∈ I
  · simp only [interiorBlockTerminal, chamberBlockObserve, brownianChamberEndpoint, dite_eq_left hi,
    ContinuousMap.coe_mk]
  · simp only [interiorBlockTerminal, chamberBlockObserve, brownianChamberEndpoint, dite_eq_right
    hi]; congr 1

/-- The glued interval paths are jointly measurable, using
`interiorBlockWindowPaths`. -/
theorem measurable_chamberBlockWindowPaths {N : ℕ} (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hbt : b ≤ T) :
    Measurable (Function.uncurry (interiorBlockWindowPaths (I := I) (a := a) hbt)) := by
  classical
  -- Each coordinate comes either from the proposed segment or the complement.
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ I
  · simpa only [Function.comp_def, Function.uncurry, interiorBlockWindowPaths, dite_eq_left hi]
    using
      (measurable_pi_apply (X := fun _ : {i // i ∈ I} => InteriorBlockWindow a b)
        ⟨i, hi⟩).comp (measurable_snd (α := InteriorBlockObservation I T a b))
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    simp only [Function.uncurry, interiorBlockWindowPaths, dite_eq_right hi, ContinuousMap.coe_mk]
    exact (ContinuousMap.measurable_eval _).comp
      ((measurable_pi_apply (⟨i, hi⟩ : {i // i ∉ I})).comp (measurable_snd.comp measurable_fst))

/-- Strict order of the glued window is measurable, by
`measurableSet_ordered_paths`. -/
theorem measurableSet_chamberBlockInteriorOrder {N : ℕ} (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hbt : b ≤ T) :
    MeasurableSet {p : InteriorBlockObservation I T a b ×
        ({i // i ∈ I} → InteriorBlockWindow a b) | chamberBlockInteriorOrder hbt p.1 p.2} := by
  -- Pull back the ordered compact-path event by the glued path map.
  exact measurableSet_ordered_paths.preimage (measurable_chamberBlockWindowPaths I hbt)

/-- The terminal Vandermonde density is measurable from the exterior, using
`measurable_interiorBlockTerminal` and the density in `brownianChamberDoobPathLaw`. -/
theorem measurable_chamberBlockTerminalDensity {N : ℕ} (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hbt : b ≤ T) (x : BrownianChamber (N + 1)) :
    Measurable (fun o : InteriorBlockObservation I T a b => ENNReal.ofReal
      ((Matrix.vandermonde (interiorBlockTerminal hbt o)).det /
        (Matrix.vandermonde x.val).det)) := by
  -- The determinant is polynomial in the observable terminal row.
  have hv : Continuous (fun y : Fin (N + 1) → ℝ => (Matrix.vandermonde y).det) := by
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun y : Fin (N + 1) → ℝ => y i ^ (j : ℕ))
    fun_prop
  exact ((hv.measurable.comp (measurable_interiorBlockTerminal hbt)).div_const _).ennreal_ofReal

/-- The Vandermonde factor in `brownianChamberDoobPathLaw` is the measurable
exterior terminal factor, including the case `b = T`. -/
theorem chamberBlockTerminalDensity_observe {N : ℕ} (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hbt : b ≤ T) (x : BrownianChamber (N + 1))
    (X : Fin (N + 1) → C(Icc (0 : ℝ) T, ℝ)) :
    ENNReal.ofReal ((Matrix.vandermonde
      (interiorBlockTerminal hbt (chamberBlockObserve I T a b X))).det /
      (Matrix.vandermonde x.val).det) =
    ENNReal.ofReal ((Matrix.vandermonde (brownianChamberEndpoint T X)).det /
      (Matrix.vandermonde x.val).det) := by
  -- Replace the observed terminal row by the actual terminal row.
  rw [chamberBlockTerminal_observe]

/-- Exterior strict order is Borel, by compact-time projection as in
`measurableSet_ordered_paths`. -/
theorem measurableSet_chamberBlockExteriorOrder {N : ℕ} (I : Finset (Fin (N + 1)))
    (T a b : ℝ≥0) : MeasurableSet {o : InteriorBlockObservation I T a b |
      chamberBlockExteriorOrder o} := by
  classical
  -- The exterior is a closed subset of the compact interval from zero to T.
  have hcompact : IsCompact ((Iic a ∪ Ici b) ∩ Iic T : Set ℝ≥0) := by
    apply IsCompact.of_isClosed_subset (s := Icc (0 : ℝ≥0) T) isCompact_Icc
      ((isClosed_Iic.union isClosed_Ici).inter isClosed_Iic)
    intro v hv
    exact ⟨zero_le, hv.2⟩
  let : CompactSpace (InteriorBlockExterior T a b) := isCompact_iff_compactSpace.mp hcompact
  have hrow (i : Fin (N + 1)) : Continuous (fun p : InteriorBlockObservation I T a b ×
      InteriorBlockExterior T a b => chamberBlockExteriorRow p.1 p.2 i) := by
    by_cases hi : i ∈ I
    · simp only [chamberBlockExteriorRow, dite_eq_left hi]
      fun_prop
    · simp only [chamberBlockExteriorRow, dite_eq_right hi]
      fun_prop
  -- Failure of order is a closed set in observation and compact time.
  have hclosed : IsClosed {p : InteriorBlockObservation I T a b ×
      InteriorBlockExterior T a b | ∃ i j : Fin (N + 1), i < j ∧
        chamberBlockExteriorRow p.1 p.2 j ≤ chamberBlockExteriorRow p.1 p.2 i} := by
    simp only [ofPred_exists]
    refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => ?_
    by_cases hij : i < j
    · simp only [hij, true_and]
      exact isClosed_le (hrow j) (hrow i)
    · simp only [hij, false_and, ofPred_false]
      exact isClosed_empty
  have hp := isClosedMap_fst_of_compactSpace _ hclosed
  have heq : {o : InteriorBlockObservation I T a b | chamberBlockExteriorOrder o} =
      (Prod.fst '' {p : InteriorBlockObservation I T a b × InteriorBlockExterior T a b |
        ∃ i j : Fin (N + 1), i < j ∧
          chamberBlockExteriorRow p.1 p.2 j ≤ chamberBlockExteriorRow p.1 p.2 i})ᶜ := by
    ext o
    constructor
    · intro ho ⟨⟨o', v⟩, ⟨i, j, hij, hle⟩, he⟩
      change o' = o at he
      subst o'
      exact (ho v hij).not_ge hle
    · intro ho v i j hij
      by_contra hnot
      exact ho ⟨(o, v), ⟨i, j, hij, le_of_not_gt hnot⟩, rfl⟩
  rw [heq]
  exact hp.measurableSet.compl

end PathLaws
