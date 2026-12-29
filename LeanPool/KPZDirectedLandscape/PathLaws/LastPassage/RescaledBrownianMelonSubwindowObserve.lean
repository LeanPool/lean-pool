/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledBrownianMelonGibbsLaw

/-! # Exterior observation on a spatial subwindow -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace PathLaws.DL

/-- The selected exterior and the full complementary rows on an outer spatial
window, corresponding to `chamberBlockObserve` in DOV `T:airy-line`. -/
abbrev RescaledMelonSubwindowObservation {N : ℕ} (I : Finset (Fin (N + 1)))
    (A B L R : ℝ) :=
  ({i // i ∈ I} → C(↥((Set.Iic L ∪ Set.Ici R) ∩ Set.Icc A B), ℝ)) ×
    ({i // i ∉ I} → C(Set.Icc A B, ℝ))

/-- Restrict selected rows to the full exterior and retain every complementary
row on the outer window, as in `chamberBlockObserve`. -/
def rescaledMelonSubwindowObserve {N : ℕ} (I : Finset (Fin (N + 1)))
    (A B L R : ℝ) (X : Fin (N + 1) → C(Set.Icc A B, ℝ)) :
    RescaledMelonSubwindowObservation I A B L R :=
  (fun i => ⟨fun y => X i ⟨y.val, y.property.2⟩, by fun_prop⟩, fun i => X i)

/-- The full spatial exterior observation is measurable, by coordinate
and path evaluation as in `measurable_chamberBlockObserve`. -/
theorem measurable_rescaledMelonSubwindowObserve {N : ℕ}
    (I : Finset (Fin (N + 1))) (A B L R : ℝ) :
    Measurable (rescaledMelonSubwindowObserve I A B L R) := by
  let S := ↥((Set.Iic L ∪ Set.Ici R) ∩ Set.Icc A B)
  let : LocallyCompactSpace S :=
    ((isClosed_Iic.union isClosed_Ici).inter isClosed_Icc).locallyCompactSpace
  -- Evaluate selected exterior coordinates and complementary full paths.
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro y
    change Measurable (fun X : Fin (N + 1) → C(Set.Icc A B, ℝ) => X i.val ⟨y.val, y.property.2⟩)
    exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i.val)
  · exact Measurable.of_eval fun i => measurable_pi_apply i.val

/-- Positive affine relative time identifies the entire spatial exterior with
`InteriorBlockExterior`, including either outer endpoint boundary case. -/
noncomputable def rescaledMelonSubwindowExteriorTime (A B L R c : ℝ)
    (hAL : A ≤ L) (hLR : L < R) (hRB : R ≤ B) (hc : 0 < c) :
    let T : ℝ≥0 := ⟨c * (B - A), mul_nonneg hc.le (sub_nonneg.mpr (hAL.trans (hLR.le.trans hRB)))⟩
    let a : ℝ≥0 := ⟨c * (L - A), mul_nonneg hc.le (sub_nonneg.mpr hAL)⟩
    let b : ℝ≥0 := ⟨c * (R - A), mul_nonneg hc.le (sub_nonneg.mpr (hAL.trans hLR.le))⟩
    ↥((Set.Iic L ∪ Set.Ici R) ∩ Set.Icc A B) ≃ₜ
      PathLaws.Polymer.OCY.InteriorBlockExterior T a b := by
  intro T a b
  -- The increasing clock carries both exterior components to their counterparts.
  refine {
    toFun := fun y => ⟨⟨c * (y.val - A), mul_nonneg hc.le (sub_nonneg.mpr y.property.2.1)⟩, ?_, ?_⟩
    invFun := fun t => ⟨A + (t.val : ℝ) / c, ?_, ?_⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · rcases y.property.1 with hy | hy
    · left
      exact NNReal.coe_le_coe.mp (mul_le_mul_of_nonneg_left (sub_le_sub_right hy A) hc.le)
    · right
      exact NNReal.coe_le_coe.mp (mul_le_mul_of_nonneg_left (sub_le_sub_right hy A) hc.le)
  · exact NNReal.coe_le_coe.mp (mul_le_mul_of_nonneg_left (sub_le_sub_right y.property.2.2 A) hc.le)
  · rcases t.property.1 with ht | ht
    · left
      have ht' : (t.val : ℝ) ≤ c * (L - A) := by exact_mod_cast ht
      have hh : (t.val : ℝ) / c ≤ L - A := (div_le_iff₀ hc).2 (by nlinarith)
      change A + (t.val : ℝ) / c ≤ L
      linarith
    · right
      have ht' : c * (R - A) ≤ (t.val : ℝ) := by exact_mod_cast ht
      have hh : R - A ≤ (t.val : ℝ) / c := (le_div_iff₀ hc).2 (by nlinarith)
      change R ≤ A + (t.val : ℝ) / c
      linarith
  · constructor
    · exact le_add_of_nonneg_right (div_nonneg t.val.val_nonneg hc.le)
    · have ht' : (t.val : ℝ) ≤ c * (B - A) := by exact_mod_cast t.property.2
      have hh : (t.val : ℝ) / c ≤ B - A := (div_le_iff₀ hc).2 (by nlinarith)
      linarith
  · intro y
    apply Subtype.ext
    change A + (c * (y.val - A)) / c = y.val
    field_simp
    ring
  · intro t
    apply Subtype.ext
    apply NNReal.eq
    change c * (A + (t.val : ℝ) / c - A) = (t.val : ℝ)
    field_simp
    ring
  · fun_prop
  · fun_prop

/-- The affine clock and height transformations carry the physical block
observation to the full spatial exterior observation, as in DOV `T:airy-line`. -/
noncomputable def rescaledMelonSubwindowObservationEquiv (N : ℕ)
    (I : Finset (Fin (N + 1))) (n : ℕ+) {A B L R : ℝ}
    (hAL : A ≤ L) (hLR : L < R) (hRB : R ≤ B) (u v : ℝ) :
    let c := 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))
    let T : ℝ≥0 := ⟨c * (B - A), mul_nonneg (by positivity) (sub_nonneg.mpr (hAL.trans (hLR.le.trans
      hRB)))⟩
    let a : ℝ≥0 := ⟨c * (L - A), mul_nonneg (by positivity) (sub_nonneg.mpr hAL)⟩
    let b : ℝ≥0 := ⟨c * (R - A), mul_nonneg (by positivity) (sub_nonneg.mpr (hAL.trans hLR.le))⟩
    Polymer.OCY.InteriorBlockObservation I T a b ≃ᵐ
      RescaledMelonSubwindowObservation I A B L R := by
  classical
  intro c T a b
  let S := ↥((Set.Iic L ∪ Set.Ici R) ∩ Set.Icc A B)
  let V := Polymer.OCY.InteriorBlockExterior T a b
  let U := ↥(Set.Icc A B)
  let W := ↥(Set.Icc (0 : ℝ) (T : ℝ))
  letI : LocallyCompactSpace S :=
    ((isClosed_Iic.union isClosed_Ici).inter isClosed_Icc).locallyCompactSpace
  letI : LocallyCompactSpace V :=
    ((isClosed_Iic.union isClosed_Ici).inter isClosed_Iic).locallyCompactSpace
  have hc : 0 < c := by dsimp [c]; positivity
  have hk : rescaledMelonScale n / Real.sqrt 2 ≠ 0 := by
    rw [rescaledMelon_normalized_scale n]
    positivity
  let e : S ≃ₜ V := rescaledMelonSubwindowExteriorTime A B L R c hAL hLR hRB hc
  let f : U ≃ₜ W := rescaledMelonWindowTime A B c hc
  let g : C(S, ℝ) := ⟨fun y => u + v * y.val,
    continuous_const.add (continuous_const.mul continuous_subtypeVal)⟩
  let h : C(U, ℝ) := ⟨fun y => u + v * y.val,
    continuous_const.add (continuous_const.mul continuous_subtypeVal)⟩
  exact rescaledMelonObservationEquiv S V U W e f
    (rescaledMelonScale n / Real.sqrt 2) hk g h

/-- Affine rescaling commutes with the complete exterior observation, by
`chamberBlockObserve` and `rescaledMelonWindowEquiv`. -/
theorem rescaledMelonSubwindowObservationEquiv_observe (N : ℕ)
    (I : Finset (Fin (N + 1))) (n : ℕ+) {A B L R : ℝ}
    (hAL : A ≤ L) (hLR : L < R) (hRB : R ≤ B) (u v : ℝ) :
    let c := 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))
    let T : ℝ≥0 := ⟨c * (B - A), mul_nonneg (by positivity) (sub_nonneg.mpr (hAL.trans (hLR.le.trans
      hRB)))⟩
    let a : ℝ≥0 := ⟨c * (L - A), mul_nonneg (by positivity) (sub_nonneg.mpr hAL)⟩
    let b : ℝ≥0 := ⟨c * (R - A), mul_nonneg (by positivity) (sub_nonneg.mpr (hAL.trans hLR.le))⟩
    ∀ X : Fin (N + 1) → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ),
      rescaledMelonSubwindowObservationEquiv N I n hAL hLR hRB u v
        (chamberBlockObserve I T a b X) =
      rescaledMelonSubwindowObserve I A B L R
        (fun i => rescaledMelonWindowEquiv n A B u v (X i)) := by
  intro c T a b X
  -- Both components evaluate the same row at the same relative clock.
  apply Prod.ext
  · funext i
    ext y
    rfl
  · funext i
    ext y
    rfl

/-- Relative time maps the spatial interior to its physical clock interval,
using the same outer origin as `rescaledMelonSubwindowExteriorTime`. -/
noncomputable def rescaledMelonSubwindowTime (A L R c : ℝ)
    (hc : 0 < c) :
    Set.Icc L R ≃ₜ Set.Icc (c * (L - A)) (c * (R - A)) where
  toFun y := ⟨c * (y.val - A),
    mul_le_mul_of_nonneg_left (sub_le_sub_right y.property.1 A) hc.le,
    mul_le_mul_of_nonneg_left (sub_le_sub_right y.property.2 A) hc.le⟩
  invFun t := ⟨A + t.val / c, by
    have hh : L - A ≤ t.val / c := (le_div_iff₀ hc).2 (by nlinarith [t.property.1])
    linarith, by
    have hh : t.val / c ≤ R - A := (div_le_iff₀ hc).2 (by nlinarith [t.property.2])
    linarith⟩
  left_inv y := by
    apply Subtype.ext
    dsimp
    field_simp
    ring
  right_inv t := by
    apply Subtype.ext
    dsimp
    field_simp
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The selected rows restricted to the interior, corresponding to
`chamberBlockSegment`. -/
def rescaledMelonSubwindowSegment {N : ℕ} (I : Finset (Fin (N + 1)))
    {A B L R : ℝ} (hAL : A ≤ L) (hRB : R ≤ B)
    (X : Fin (N + 1) → C(Set.Icc A B, ℝ)) : {i // i ∈ I} → C(Set.Icc L R, ℝ) :=
  fun i => ⟨fun y => X i ⟨y.val, hAL.trans y.property.1, y.property.2.trans hRB⟩, by fun_prop⟩

/-- Restriction of selected spatial rows is measurable, by the coordinate
argument of `measurable_chamberBlockSegment`. -/
theorem measurable_rescaledMelonSubwindowSegment {N : ℕ} (I : Finset (Fin (N + 1)))
    {A B L R : ℝ} (hAL : A ≤ L) (hRB : R ≤ B) :
    Measurable (rescaledMelonSubwindowSegment I hAL hRB) := by
  -- Evaluate each restricted continuous path at each interior point.
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro y
  change Measurable (fun X : Fin (N + 1) → C(Set.Icc A B, ℝ) => X i.val ⟨y.val,
      hAL.trans y.property.1,
    y.property.2.trans hRB⟩)
  exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i.val)

/-- The common affine height and relative-clock map on the selected interior,
using `rescaledMelonPathEquiv` and the clock in DOV `T:airy-line`. -/
noncomputable def rescaledMelonSubwindowSelectedEquiv (N : ℕ)
    (I : Finset (Fin (N + 1))) (n : ℕ+) {A L R : ℝ} (hAL : A ≤ L)
    (hLR : L < R) (u v : ℝ) :
    let c := 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))
    let a : ℝ≥0 := ⟨c * (L - A), mul_nonneg (by positivity) (sub_nonneg.mpr hAL)⟩
    let b : ℝ≥0 := ⟨c * (R - A), mul_nonneg (by positivity) (sub_nonneg.mpr (hAL.trans hLR.le))⟩
    ({i // i ∈ I} → Polymer.OCY.InteriorBlockWindow a b) ≃ᵐ
      ({i // i ∈ I} → C(Set.Icc L R, ℝ)) := by
  intro c a b
  have hc : 0 < c := by dsimp [c]; positivity
  have hk : rescaledMelonScale n / Real.sqrt 2 ≠ 0 := by
    rw [rescaledMelon_normalized_scale n]
    positivity
  exact rescaledMelonSelectedEquiv _ _ (rescaledMelonSubwindowTime A L R c hc)
    (rescaledMelonScale n / Real.sqrt 2) hk ⟨fun y => u + v * y.val, by fun_prop⟩

/-- The interior affine map commutes with restriction of selected rows, by
`chamberBlockSegment` and `rescaledMelonSubwindowSegment`. -/
theorem rescaledMelonSubwindowSelectedEquiv_segment (N : ℕ)
    (I : Finset (Fin (N + 1))) (n : ℕ+) {A B L R : ℝ}
    (hAL : A ≤ L) (hLR : L < R) (hRB : R ≤ B) (u v : ℝ) :
    let c := 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))
    let T : ℝ≥0 := ⟨c * (B - A), mul_nonneg (by positivity) (sub_nonneg.mpr (hAL.trans (hLR.le.trans
      hRB)))⟩
    let a : ℝ≥0 := ⟨c * (L - A), mul_nonneg (by positivity) (sub_nonneg.mpr hAL)⟩
    let b : ℝ≥0 := ⟨c * (R - A), mul_nonneg (by positivity) (sub_nonneg.mpr (hAL.trans hLR.le))⟩
    let hbt : b ≤ T := NNReal.coe_le_coe.mp (mul_le_mul_of_nonneg_left (sub_le_sub_right hRB A) (by
      positivity))
    ∀ X : Fin (N + 1) → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ),
      rescaledMelonSubwindowSelectedEquiv N I n hAL hLR u v
        (chamberBlockSegment (a := a) I hbt X) =
      rescaledMelonSubwindowSegment I hAL hRB
        (fun i => rescaledMelonWindowEquiv n A B u v (X i)) := by
  intro c T a b hbt X
  -- The two restrictions use the same selected coordinate and clock.
  funext i
  ext y
  rfl

/-- Descending order on the assembled spatial interior, using the selected
and complementary rows of `chamberBlockInteriorOrder`. -/
def rescaledMelonSubwindowOrder {N : ℕ} {I : Finset (Fin (N + 1))}
    {A B L R : ℝ} (hAL : A ≤ L) (hRB : R ≤ B)
    (o : RescaledMelonSubwindowObservation I A B L R)
    (z : {i // i ∈ I} → C(Set.Icc L R, ℝ)) : Prop :=
  ∀ y : Set.Icc L R, StrictAnti fun i : Fin (N + 1) =>
    if hi : i ∈ I then z ⟨i, hi⟩ y
    else o.2 ⟨i, hi⟩ ⟨y.val, hAL.trans y.property.1, y.property.2.trans hRB⟩

/-- Adjacent comparisons involving a selected row, as in Corwin–Hammond
Definition 2.2. Complementary rows enter only at the selected boundary. -/
def rescaledMelonSubwindowBoundaryOrder {N : ℕ} {I : Finset (Fin (N + 1))}
    {A B L R : ℝ} (hAL : A ≤ L) (hRB : R ≤ B)
    (o : RescaledMelonSubwindowObservation I A B L R)
    (z : {i // i ∈ I} → C(Set.Icc L R, ℝ)) : Prop :=
  ∀ y : Set.Icc L R, ∀ i : Fin N,
    i.castSucc ∈ I ∨ i.succ ∈ I →
    (if hi : i.succ ∈ I then z ⟨i.succ, hi⟩ y
      else o.2 ⟨i.succ, hi⟩ ⟨y.val, hAL.trans y.property.1, y.property.2.trans hRB⟩) <
    (if hi : i.castSucc ∈ I then z ⟨i.castSucc, hi⟩ y
      else o.2 ⟨i.castSucc, hi⟩ ⟨y.val, hAL.trans y.property.1, y.property.2.trans hRB⟩)

/-- Once one assembled ensemble is ordered, complementary comparisons are
fixed by the observation; `Fin.strictAnti_iff_succ_lt` gives the local test. -/
theorem rescaledMelonSubwindowOrder_iff_boundary {N : ℕ}
    {I : Finset (Fin (N + 1))} {A B L R : ℝ} (hAL : A ≤ L) (hRB : R ≤ B)
    (o : RescaledMelonSubwindowObservation I A B L R)
    (w z : {i // i ∈ I} → C(Set.Icc L R, ℝ))
    (hw : rescaledMelonSubwindowOrder hAL hRB o w) :
    rescaledMelonSubwindowOrder hAL hRB o z ↔
      rescaledMelonSubwindowBoundaryOrder hAL hRB o z := by
  classical
  constructor
  · -- Full order implies each selected adjacent comparison.
    intro hz y i _
    exact Fin.strictAnti_iff_succ_lt.mp (hz y) i
  · -- Use the local test for selected pairs and the witness for the others.
    intro hz y
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro i
    by_cases hi : i.castSucc ∈ I ∨ i.succ ∈ I
    · exact hz y i hi
    · have hleft : i.castSucc ∉ I := fun h => hi (Or.inl h)
      have hright : i.succ ∉ I := fun h => hi (Or.inr h)
      have hh := Fin.strictAnti_iff_succ_lt.mp (hw y) i
      simpa only [dite_eq_right hleft, dite_eq_right hright] using hh

/-- The positive common affine height change preserves descending interior
order, by `melonBlockInteriorOrder` and `rescaledMelonSubwindowTime`. -/
theorem rescaledMelonSubwindowOrder_iff (N : ℕ) (I : Finset (Fin (N + 1)))
    (n : ℕ+) {A B L R : ℝ} (hAL : A ≤ L) (hLR : L < R) (hRB : R ≤ B) (u v : ℝ) :
    let c := 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))
    let T : ℝ≥0 := ⟨c * (B - A), mul_nonneg (by positivity) (sub_nonneg.mpr (hAL.trans (hLR.le.trans
      hRB)))⟩
    let a : ℝ≥0 := ⟨c * (L - A), mul_nonneg (by positivity) (sub_nonneg.mpr hAL)⟩
    let b : ℝ≥0 := ⟨c * (R - A), mul_nonneg (by positivity) (sub_nonneg.mpr (hAL.trans hLR.le))⟩
    let hbt : b ≤ T := NNReal.coe_le_coe.mp (mul_le_mul_of_nonneg_left (sub_le_sub_right hRB A) (by
      positivity))
    ∀ (o : Polymer.OCY.InteriorBlockObservation I T a b)
      (z : {i // i ∈ I} → Polymer.OCY.InteriorBlockWindow a b),
      rescaledMelonSubwindowOrder hAL hRB
        (rescaledMelonSubwindowObservationEquiv N I n hAL hLR hRB u v o)
        (rescaledMelonSubwindowSelectedEquiv N I n hAL hLR u v z) ↔
      melonBlockInteriorOrder hbt o z := by
  classical
  intro c T a b hbt o z
  let e := rescaledMelonSubwindowTime A L R c (by dsimp [c]; positivity)
  let k := rescaledMelonScale n / Real.sqrt 2
  have hk : 0 < k := by rw [show k = _ from rescaledMelon_normalized_scale n]; positivity
  -- Selected and complementary rows undergo the same affine height change.
  have hrow (i : Fin (N + 1)) (y : Set.Icc L R) :
      (if hi : i ∈ I then rescaledMelonSubwindowSelectedEquiv N I n hAL hLR u v z ⟨i, hi⟩ y
       else (rescaledMelonSubwindowObservationEquiv N I n hAL hLR hRB u v o).2 ⟨i, hi⟩
         ⟨y.val, hAL.trans y.property.1, y.property.2.trans hRB⟩) =
      k * Polymer.OCY.interiorBlockWindowPaths hbt o z i (e y) + (u + v * y.val) := by
    by_cases hi : i ∈ I
    · unfold Polymer.OCY.interiorBlockWindowPaths
      rw [dite_eq_left hi]
      erw [dite_eq_left hi]
      rfl
    · unfold Polymer.OCY.interiorBlockWindowPaths
      rw [dite_eq_right hi]
      erw [dite_eq_right hi]
      rfl
  -- Cancel the common height change and use surjectivity of the clock.
  simp only [rescaledMelonSubwindowOrder, melonBlockInteriorOrder, StrictAnti, hrow,
    add_lt_add_iff_right, mul_lt_mul_iff_right₀ hk]
  exact (e.surjective.forall (p := fun t => StrictAnti fun i =>
    Polymer.OCY.interiorBlockWindowPaths hbt o z i t)).symm

end PathLaws.DL
