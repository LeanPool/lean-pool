/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberEntranceWindows
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobContinuousLaw

/-! # Positive-time Brownian chamber entrance paths -/

@[expose] public section

namespace PathLaws

open MeasureTheory
open scoped NNReal

/-- Restriction of a positive-time path to a relative-clock entrance window,
as in `brownianChamberEntranceWindow`. -/
def brownianChamberEntranceGlobalRestrict {n : ℕ} (a q : ℝ≥0) (ha : 0 < a)
    (X : Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)) :
    Fin n → C(Set.Icc (0 : ℝ) (q : ℝ), ℝ) :=
  fun i => (X i).comp ⟨fun t =>
    ⟨⟨(a : ℝ) + t.val, add_nonneg a.val_nonneg t.property.1⟩,
      by exact_mod_cast (add_pos_of_pos_of_nonneg (show (0 : ℝ) <
           a by exact_mod_cast ha) t.property.1)⟩,
    by fun_prop⟩

/-- The relative-clock restriction is measurable, by
`ContinuousMap.measurable_iff_eval` and `brownianChamberEntranceWindow`. -/
theorem measurable_brownianChamberEntranceGlobalRestrict {n : ℕ}
    (a q : ℝ≥0) (ha : 0 < a) :
    Measurable (brownianChamberEntranceGlobalRestrict (n := n) a q ha) := by
  -- Each translated evaluation is an evaluation of the original row.
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun X : Fin n → C({t : ℝ≥0 // 0 < t}, ℝ) =>
    X i ⟨⟨(a : ℝ) + t.val, add_nonneg a.val_nonneg t.property.1⟩,
      by exact_mod_cast (add_pos_of_pos_of_nonneg (show (0 : ℝ) <
           a by exact_mod_cast ha) t.property.1)⟩)
  exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)

/-- Restriction of an entrance window after a lower cut and an upper cut,
with relative times as in `brownianChamberEntranceWindow_nested`. -/
def brownianChamberEntranceWindowCut {n : ℕ} (s q r : ℝ≥0)
    (X : Fin n → C(Set.Icc (0 : ℝ) (↑(s + (q + r)) : ℝ), ℝ)) :
    Fin n → C(Set.Icc (0 : ℝ) (q : ℝ), ℝ) :=
  brownianChamberPathRestrict q r (brownianChamberPathSuffix s (q + r) X)

/-- The lower and upper window cut is measurable, by
`measurable_brownianChamberPathSuffix` and `measurable_brownianChamberPathRestrict`. -/
theorem measurable_brownianChamberEntranceWindowCut {n : ℕ} (s q r : ℝ≥0) :
    Measurable (brownianChamberEntranceWindowCut (n := n) s q r) := by
  -- Both relative-clock cuts are measurable.
  exact (measurable_brownianChamberPathRestrict q r).comp
    (measurable_brownianChamberPathSuffix s (q + r))

/-- The entrance law is preserved by a lower and upper cut, by
`brownianChamberEntranceWindow_nested`, including zero-length pieces. -/
theorem brownianChamberEntranceWindow_cut (n : ℕ) (a s q r : ℝ≥0) (ha : 0 < a) :
    (brownianChamberEntranceWindow n a (s + (q + r))).map
      (brownianChamberEntranceWindowCut s q r) =
        brownianChamberEntranceWindow n (a + s) q := by
  -- The composite pushforward is precisely the accepted nested restriction.
  change (brownianChamberEntranceWindow n a (s + (q + r))).map
    (brownianChamberPathRestrict q r ∘ brownianChamberPathSuffix s (q + r)) = _
  rw [← Measure.map_map
    (measurable_brownianChamberPathRestrict q r)
    (measurable_brownianChamberPathSuffix s (q + r))]
  exact brownianChamberEntranceWindow_nested n a s q r ha

/-- A cut of a global restriction agrees with restricting at the shifted start,
by `brownianChamberEntranceGlobalRestrict` and `brownianChamberEntranceWindowCut`. -/
theorem brownianChamberEntranceGlobalRestrict_cut {n : ℕ} (a s q r : ℝ≥0)
    (ha : 0 < a) (X : Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)) :
    brownianChamberEntranceWindowCut s q r
      (brownianChamberEntranceGlobalRestrict a (s + (q + r)) ha X) =
    brownianChamberEntranceGlobalRestrict (a + s) q (by positivity) X := by
  -- The two relative clocks identify the same positive absolute time.
  funext i
  ext t
  dsimp only [brownianChamberEntranceWindowCut, brownianChamberPathRestrict,
    brownianChamberPathSuffix, brownianChamberEntranceGlobalRestrict,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  apply congrArg (X i)
  apply Subtype.ext
  exact NNReal.eq (add_assoc (a : ℝ) (s : ℝ) t.val).symm

/-- The compact-cover windows for the positive-time gluing construction
in DOV SS:brownian. -/
def brownianChamberEntranceCover (k : ℕ) : Set {t : ℝ≥0 // 0 < t} :=
  {t | (1 : ℝ) / (k + 1) ≤ (t.val : ℝ) ∧ (t.val : ℝ) ≤ (k + 1 : ℝ)}

/-- The relative interiors of the windows `brownianChamberEntranceCover` cover
all positive times, as required by `PathLaws.glue` (DOV SS:brownian). -/
theorem brownianChamberEntranceCover_interior_cover :
    ∀ t : {t : ℝ≥0 // 0 < t}, ∃ k, t ∈ interior (brownianChamberEntranceCover k) := by
  intro t
  have ht : (0 : ℝ) < t.val := by exact_mod_cast t.property
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t.val : ℝ)
  let k := max m n
  have hmk : (m : ℝ) + 1 ≤ (k : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (le_max_left m n) 1
  have hnk : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right m n
  have hlower : (1 : ℝ) / (k + 1) < (t.val : ℝ) := by
    have hdenom : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    exact lt_of_le_of_lt (one_div_le_one_div_of_le hdenom hmk) hm
  have hupper : (t.val : ℝ) < (k + 1 : ℝ) := by
    linarith
  -- The preimage of this open real interval is an open relative neighborhood.
  let f : {t : ℝ≥0 // 0 < t} → ℝ := fun t => t.val
  have hf : Continuous f := NNReal.continuous_coe.comp continuous_subtypeVal
  let U := f ⁻¹' Set.Ioo ((1 : ℝ) / (k + 1)) (k + 1 : ℝ)
  have hU : IsOpen U := isOpen_Ioo.preimage hf
  refine ⟨k, mem_interior_iff_mem_nhds.mpr ?_⟩
  apply Filter.mem_of_superset (hU.mem_nhds ⟨hlower, hupper⟩)
  intro x hx
  exact ⟨le_of_lt hx.1, le_of_lt hx.2⟩

/-- Each window `brownianChamberEntranceCover` is compact, by its homeomorphic
image as a compact real interval (DOV SS:brownian). -/
theorem isCompact_brownianChamberEntranceCover (k : ℕ) :
    IsCompact (brownianChamberEntranceCover k) := by
  let f : {t : ℝ≥0 // 0 < t} → ℝ := fun t => t.val
  have hf : Topology.IsEmbedding f := NNReal.isEmbedding_coe.comp Topology.IsEmbedding.subtypeVal
  apply hf.isCompact_iff.mpr
  have hpos : (0 : ℝ) < 1 / (k + 1) := by positivity
  have himage : f '' brownianChamberEntranceCover k =
      Set.Icc ((1 : ℝ) / (k + 1)) (k + 1 : ℝ) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hx
      have hxpos : 0 < x := lt_of_lt_of_le hpos hx.1
      let t : {t : ℝ≥0 // 0 < t} := ⟨⟨x, le_of_lt hxpos⟩, by exact_mod_cast hxpos⟩
      exact ⟨t, hx, rfl⟩
  rw [himage]
  exact isCompact_Icc

/-- The windows `brownianChamberEntranceCover` are nested in their indices
(DOV SS:brownian). -/
theorem brownianChamberEntranceCover_mono {k l : ℕ} (hkl : k ≤ l) :
    brownianChamberEntranceCover k ⊆ brownianChamberEntranceCover l := by
  intro t ht
  have hdenom : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkl 1
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  -- The lower endpoints decrease while the upper endpoints increase.
  exact ⟨(one_div_le_one_div_of_le hpos hdenom).trans ht.1, ht.2.trans hdenom⟩

/-- Restriction between the nested sets `brownianChamberEntranceCover`, as in
`brownianChamberWindowRestrict`. -/
def brownianChamberEntranceCoverRestrict {n : ℕ} (k l : ℕ) (hkl : k ≤ l)
    (X : Fin n → C(brownianChamberEntranceCover l, ℝ)) :
    Fin n → C(brownianChamberEntranceCover k, ℝ) :=
  fun i => (X i).comp ⟨fun t => ⟨t.val, brownianChamberEntranceCover_mono hkl t.property⟩,
    continuous_subtypeVal.subtype_mk _⟩

/-- Restriction between cover windows is measurable, by
`ContinuousMap.measurable_iff_eval`. -/
theorem measurable_brownianChamberEntranceCoverRestrict {n : ℕ} (k l : ℕ) (hkl : k ≤ l) :
    Measurable (brownianChamberEntranceCoverRestrict (n := n) k l hkl) := by
  -- Each evaluation after restriction is an evaluation before restriction.
  let : CompactSpace (brownianChamberEntranceCover k) :=
    isCompact_iff_compactSpace.mp (isCompact_brownianChamberEntranceCover k)
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun X : Fin n → C(brownianChamberEntranceCover l, ℝ) =>
    X i ⟨t.val, brownianChamberEntranceCover_mono hkl t.property⟩)
  exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)

/-- Nested cover restrictions compose, by `brownianChamberEntranceCoverRestrict`. -/
theorem brownianChamberEntranceCoverRestrict_comp {n : ℕ} (j k l : ℕ)
    (hjk : j ≤ k) (hkl : k ≤ l) (X : Fin n → C(brownianChamberEntranceCover l, ℝ)) :
    brownianChamberEntranceCoverRestrict j k hjk
      (brownianChamberEntranceCoverRestrict k l hkl X) =
    brownianChamberEntranceCoverRestrict j l (hjk.trans hkl) X := by
  -- Both maps evaluate the same row at the same positive time.
  funext i
  ext t
  rfl

/-- Compatibility of the nested compact paths in the construction using
`brownianChamberEntranceCoverRestrict`. -/
def brownianChamberEntranceCompatible {n : ℕ}
    (ω : ∀ k : ℕ, Fin n → C(brownianChamberEntranceCover k, ℝ)) : Prop :=
  ∀ k l : ℕ, ∀ h : k ≤ l, brownianChamberEntranceCoverRestrict k l h (ω l) = ω k

/-- The compatibility event is measurable, by
`measurable_brownianChamberEntranceCoverRestrict`. -/
theorem measurableSet_brownianChamberEntranceCompatible {n : ℕ} :
    MeasurableSet {ω : ∀ k : ℕ, Fin n → C(brownianChamberEntranceCover k, ℝ) |
      brownianChamberEntranceCompatible ω} := by
  -- Compatibility is a countable intersection of equality events.
  simp only [brownianChamberEntranceCompatible, Set.ofPred_forall]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun l => MeasurableSet.iInter fun h
    => ?_
  let : CompactSpace (brownianChamberEntranceCover k) :=
    isCompact_iff_compactSpace.mp (isCompact_brownianChamberEntranceCover k)
  exact measurableSet_eq_fun
    ((measurable_brownianChamberEntranceCoverRestrict _ _ _).comp (measurable_pi_apply l))
    (measurable_pi_apply k)

/-- Compatible cover windows glue measurably row by row and retain their
restrictions, by `PathLaws.glue_restrict` (DOV SS:brownian). -/
theorem exists_brownianChamberEntranceCoverGlue {n : ℕ} :
    ∃ H : {ω : ∀ k : ℕ, Fin n → C(brownianChamberEntranceCover k, ℝ) //
        brownianChamberEntranceCompatible ω} →
        (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)),
      Measurable H ∧ ∀ ω k i (t : brownianChamberEntranceCover k),
        H ω i t.val = ω.val k i t := by
  classical
  let Ω := {ω : ∀ k : ℕ, Fin n → C(brownianChamberEntranceCover k, ℝ) //
    brownianChamberEntranceCompatible ω}
  let K := brownianChamberEntranceCover
  let : ∀ k, CompactSpace (K k) := fun k =>
    isCompact_iff_compactSpace.mp (isCompact_brownianChamberEntranceCover k)
  have hcompat (ω : Ω) (i : Fin n) : Compatible K (fun k => ω.val k i) := by
    -- The larger of two windows gives both values on their overlap.
    intro a b t ha hb
    rcases le_total a b with hab | hba
    · have h := ω.property a b hab
      have hv := congrArg (fun z : Fin n → C(K a, ℝ) => z i ⟨t, ha⟩) h
      exact hv.symm
    · have h := ω.property b a hba
      have hv := congrArg (fun z : Fin n → C(K b, ℝ) => z i ⟨t, hb⟩) h
      exact hv
  let rows : Ω → Fin n → {f : ∀ k, C(K k, ℝ) // Compatible K f} :=
    fun ω i => ⟨fun k => ω.val k i, hcompat ω i⟩
  let H : Ω → Fin n → C({t : ℝ≥0 // 0 < t}, ℝ) :=
    fun ω i => glue K brownianChamberEntranceCover_interior_cover (rows ω i)
  refine ⟨H, ?_, ?_⟩
  · -- Coordinate evaluations make the compatible row family measurable.
    apply Measurable.of_eval
    intro i
    have hrows : Measurable (fun ω : Ω => rows ω i) := by
      apply Measurable.subtype_mk
      apply Measurable.of_eval
      intro k
      exact (measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_subtypeVal)
    have hg : Measurable (glue K brownianChamberEntranceCover_interior_cover) := by
      convert measurable_glue K brownianChamberEntranceCover_interior_cover
        isCompact_brownianChamberEntranceCover using 1
      exact BorelSpace.measurable_eq
    exact hg.comp hrows
  · -- The deterministic gluing theorem recovers every compact restriction.
    intro ω k i t
    exact congrArg (fun f : C(K k, ℝ) => f t)
      (glue_restrict K brownianChamberEntranceCover_interior_cover (rows ω i) k)

/-- The lower endpoint of `brownianChamberEntranceCover` (DOV SS:brownian). -/
noncomputable def brownianChamberEntranceCoverStart (k : ℕ) : ℝ≥0 :=
  1 / ((k : ℝ≥0) + 1)

/-- The upper endpoint of `brownianChamberEntranceCover` (DOV SS:brownian). -/
def brownianChamberEntranceCoverEnd (k : ℕ) : ℝ≥0 := (k : ℝ≥0) + 1

/-- The lower endpoint is positive, by `brownianChamberEntranceCoverStart`. -/
theorem brownianChamberEntranceCoverStart_pos (k : ℕ) :
    0 < brownianChamberEntranceCoverStart k := by
  -- The reciprocal has a strictly positive natural denominator.
  unfold brownianChamberEntranceCoverStart
  positivity

/-- The lower endpoint does not exceed the upper endpoint, by
`brownianChamberEntranceCoverStart` and `brownianChamberEntranceCoverEnd`. -/
theorem brownianChamberEntranceCoverStart_le_end (k : ℕ) :
    brownianChamberEntranceCoverStart k ≤ brownianChamberEntranceCoverEnd k := by
  unfold brownianChamberEntranceCoverStart brownianChamberEntranceCoverEnd
  have h : (1 : ℝ≥0) ≤ (k : ℝ≥0) + 1 := by simp
  exact (div_le_one₀ (by positivity)).2 h |>.trans h

/-- Translate a relative entrance path to a path on a cover window, as in
`brownianChamberEntranceGlobalRestrict`. -/
noncomputable def brownianChamberEntranceCoverTranslate {n : ℕ} (k : ℕ)
    (X : Fin n → C(Set.Icc (0 : ℝ)
      ((brownianChamberEntranceCoverEnd k - brownianChamberEntranceCoverStart k : ℝ≥0) : ℝ), ℝ)) :
    Fin n → C(brownianChamberEntranceCover k, ℝ) :=
  fun i => (X i).comp ⟨fun t => ⟨(t.val.val : ℝ) - brownianChamberEntranceCoverStart k,
    by
      apply sub_nonneg.mpr
      simpa [brownianChamberEntranceCoverStart] using t.property.1,
    by
      rw [NNReal.coe_sub (brownianChamberEntranceCoverStart_le_end k)]
      apply sub_le_sub_right
      simpa [brownianChamberEntranceCoverEnd] using t.property.2⟩,
    by fun_prop⟩

/-- The relative-to-cover translation is measurable, by
`ContinuousMap.measurable_iff_eval`. -/
theorem measurable_brownianChamberEntranceCoverTranslate {n : ℕ} (k : ℕ) :
    Measurable (brownianChamberEntranceCoverTranslate (n := n) k) := by
  let : CompactSpace (brownianChamberEntranceCover k) :=
    isCompact_iff_compactSpace.mp (isCompact_brownianChamberEntranceCover k)
  -- Each cover evaluation is a relative-time evaluation.
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun X : Fin n → C(Set.Icc (0 : ℝ)
      ((brownianChamberEntranceCoverEnd k - brownianChamberEntranceCoverStart k : ℝ≥0) : ℝ), ℝ) =>
    X i ⟨(t.val.val : ℝ) - brownianChamberEntranceCoverStart k,
      by apply sub_nonneg.mpr; simpa [brownianChamberEntranceCoverStart] using t.property.1,
      by rw [NNReal.coe_sub (brownianChamberEntranceCoverStart_le_end k)];
         apply sub_le_sub_right; simpa [brownianChamberEntranceCoverEnd] using t.property.2⟩)
  exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)

/-- The law on a cover window is the translated accepted entrance law
`brownianChamberEntranceWindow` (DOV SS:brownian). -/
noncomputable def brownianChamberEntranceCoverLaw (n k : ℕ) :
    Measure (Fin n → C(brownianChamberEntranceCover k, ℝ)) :=
  (brownianChamberEntranceWindow n (brownianChamberEntranceCoverStart k)
    (brownianChamberEntranceCoverEnd k - brownianChamberEntranceCoverStart k)).map
      (brownianChamberEntranceCoverTranslate k)

/-- The translated cover-window law is a probability measure, by
`brownianChamberEntranceWindow_isProbabilityMeasure`. -/
theorem brownianChamberEntranceCoverLaw_probability (n k : ℕ) :
    IsProbabilityMeasure (brownianChamberEntranceCoverLaw n k) := by
  -- The positive entrance law has mass one, and translation preserves it.
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_brownianChamberEntranceCoverTranslate k).aemeasurable).2
      (brownianChamberEntranceWindow_isProbabilityMeasure n _ _
        (brownianChamberEntranceCoverStart_pos k))

/-- Lower endpoints decrease with the cover index, by
`brownianChamberEntranceCoverStart`. -/
theorem brownianChamberEntranceCoverStart_antitone {k l : ℕ} (hkl : k ≤ l) :
    brownianChamberEntranceCoverStart l ≤ brownianChamberEntranceCoverStart k := by
  -- Inversion reverses the ordering of the positive denominators.
  apply NNReal.coe_le_coe.mp
  simp only [brownianChamberEntranceCoverStart, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_add, NNReal.coe_natCast]
  apply one_div_le_one_div_of_le
  · positivity
  · exact_mod_cast Nat.add_le_add_right hkl 1

/-- Upper endpoints increase with the cover index, by
`brownianChamberEntranceCoverEnd`. -/
theorem brownianChamberEntranceCoverEnd_mono {k l : ℕ} (hkl : k ≤ l) :
    brownianChamberEntranceCoverEnd k ≤ brownianChamberEntranceCoverEnd l := by
  -- The endpoint is the index plus one.
  unfold brownianChamberEntranceCoverEnd
  exact_mod_cast Nat.add_le_add_right hkl 1

/-- Restricting to an arbitrary shorter relative horizon preserves the entrance
law, by `brownianChamberEntranceWindow_restrict`. -/
theorem brownianChamberEntranceWindow_windowRestrict (n : ℕ) (a q T : ℝ≥0)
    (hqT : q ≤ T) :
    (brownianChamberEntranceWindow n a T).map
      (brownianChamberWindowRestrict q T hqT) = brownianChamberEntranceWindow n a q := by
  -- Express the longer duration as the shorter one plus its nonnegative excess.
  obtain ⟨r, rfl⟩ := exists_add_of_le hqT
  exact brownianChamberEntranceWindow_restrict n a q r

/-- Restricting a translated cover law to a smaller cover gives its translated
entrance law, by `brownianChamberEntranceWindow_nested`. Degenerate windows
and rank zero are included. -/
theorem brownianChamberEntranceCoverLaw_restrict (n k l : ℕ) (hkl : k ≤ l) :
    (brownianChamberEntranceCoverLaw n l).map
      (brownianChamberEntranceCoverRestrict k l hkl) =
    brownianChamberEntranceCoverLaw n k := by
  let a := brownianChamberEntranceCoverStart l
  let b := brownianChamberEntranceCoverStart k
  let c := brownianChamberEntranceCoverEnd k
  let d := brownianChamberEntranceCoverEnd l
  have hab : a ≤ b := brownianChamberEntranceCoverStart_antitone hkl
  have hbc : b ≤ c := brownianChamberEntranceCoverStart_le_end k
  have hcd : c ≤ d := brownianChamberEntranceCoverEnd_mono hkl
  let s := b - a
  let q := c - b
  let r := d - c
  -- Establish the start and duration equalities in the nonnegative carrier.
  have hs : a + s = b := add_tsub_cancel_of_le hab
  have hd : s + (q + r) = d - a := by
    calc
      s + (q + r) = r + (q + s) := by ac_rfl
      _ = (d - c) + (c - a) := by rw [show q + s = c - a from tsub_add_tsub_cancel hbc hab]
      _ = d - a := tsub_add_tsub_cancel hcd (hab.trans hbc)
  -- Transport the larger relative path through an identity time inclusion.
  let R := brownianChamberWindowRestrict (n := n) (s + (q + r)) (d - a) hd.le
  have hR : Measurable R := measurable_brownianChamberWindowRestrict _ _ _
  have htransport : (brownianChamberEntranceWindow n a (d - a)).map R =
      brownianChamberEntranceWindow n a (s + (q + r)) :=
    brownianChamberEntranceWindow_windowRestrict n a _ _ hd.le
  have hcut : ((brownianChamberEntranceWindow n a (d - a)).map R).map
      (brownianChamberEntranceWindowCut s q r) = brownianChamberEntranceWindow n b q := by
    rw [htransport, brownianChamberEntranceWindow_cut n a s q r
      (brownianChamberEntranceCoverStart_pos l), hs]
  -- The transported cut and physical restriction evaluate at the same time.
  have hmaps : brownianChamberEntranceCoverRestrict (n := n) k l hkl ∘
      brownianChamberEntranceCoverTranslate l =
      (brownianChamberEntranceCoverTranslate k ∘ brownianChamberEntranceWindowCut s q r) ∘ R := by
    funext X i
    ext t
    dsimp only [Function.comp_apply, R, brownianChamberWindowRestrict,
      brownianChamberEntranceCoverRestrict, brownianChamberEntranceCoverTranslate,
      brownianChamberEntranceWindowCut, brownianChamberPathRestrict,
      brownianChamberPathSuffix, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    apply congrArg (X i)
    apply Subtype.ext
    change (t.val.val : ℝ) - (a : ℝ) = (s : ℝ) + ((t.val.val : ℝ) - (b : ℝ))
    rw [show (s : ℝ) = (b : ℝ) - (a : ℝ) from NNReal.coe_sub hab]
    ring
  -- Push the accepted nested-window identity through translation to the cover.
  unfold brownianChamberEntranceCoverLaw
  rw [Measure.map_map (measurable_brownianChamberEntranceCoverRestrict k l hkl)
    (measurable_brownianChamberEntranceCoverTranslate l), hmaps,
    ← Measure.map_map ((measurable_brownianChamberEntranceCoverTranslate k).comp
      (measurable_brownianChamberEntranceWindowCut s q r)) hR,
    ← Measure.map_map (measurable_brownianChamberEntranceCoverTranslate k)
      (measurable_brownianChamberEntranceWindowCut s q r), hcut]

/-- Restrict the largest cover window to a finite family, as in
`brownianChamberEntranceCoverRestrict`. -/
def brownianChamberEntranceFiniteCovers {n : ℕ} (F : Finset ℕ)
    (X : Fin n → C(brownianChamberEntranceCover (F.sup id), ℝ)) :
    ∀ k : F, Fin n → C(brownianChamberEntranceCover k.val, ℝ) :=
  fun k => brownianChamberEntranceCoverRestrict k.val (F.sup id)
    (Finset.le_sup (f := id) k.property) X

/-- Finite cover restriction is measurable, by
`measurable_brownianChamberEntranceCoverRestrict`. -/
theorem measurable_brownianChamberEntranceFiniteCovers {n : ℕ} (F : Finset ℕ) :
    Measurable (brownianChamberEntranceFiniteCovers (n := n) F) := by
  -- Each coordinate is a measurable restriction of the largest window.
  exact Measurable.of_eval fun k => measurable_brownianChamberEntranceCoverRestrict
    k.val (F.sup id) (Finset.le_sup (f := id) k.property)

/-- The joint law of finitely many covers is the image of the largest cover
law, by `brownianChamberEntranceCoverLaw`. The empty family has its canonical
probability law on the singleton empty product. -/
noncomputable def brownianChamberEntranceFiniteCoverLaw (n : ℕ) (F : Finset ℕ) :
    Measure (∀ k : F, Fin n → C(brownianChamberEntranceCover k.val, ℝ)) :=
  (brownianChamberEntranceCoverLaw n (F.sup id)).map (brownianChamberEntranceFiniteCovers F)

/-- The finite cover law is a probability measure, by
`brownianChamberEntranceCoverLaw_probability`. -/
theorem brownianChamberEntranceFiniteCoverLaw_probability (n : ℕ) (F : Finset ℕ) :
    IsProbabilityMeasure (brownianChamberEntranceFiniteCoverLaw n F) := by
  -- Restricting a probability law preserves mass, also for the empty product.
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_brownianChamberEntranceFiniteCovers F).aemeasurable).2
      (brownianChamberEntranceCoverLaw_probability n (F.sup id))

/-- The finite cover laws are projective, by
`brownianChamberEntranceCoverLaw_restrict` and
`brownianChamberEntranceCoverRestrict_comp`. -/
theorem brownianChamberEntranceFiniteCoverLaw_restrict (n : ℕ) (F G : Finset ℕ)
    (hGF : G ⊆ F) :
    brownianChamberEntranceFiniteCoverLaw n G =
      (brownianChamberEntranceFiniteCoverLaw n F).map
        (Finset.restrict₂ (π := fun k => Fin n → C(brownianChamberEntranceCover k, ℝ)) hGF) := by
  have hmax : G.sup id ≤ F.sup id := Finset.sup_mono hGF
  -- Restrict first to the smaller maximum, then to each requested coordinate.
  have hmaps : Finset.restrict₂ (π := fun k => Fin n → C(brownianChamberEntranceCover k, ℝ)) hGF ∘
      brownianChamberEntranceFiniteCovers F = brownianChamberEntranceFiniteCovers G ∘
        brownianChamberEntranceCoverRestrict (G.sup id) (F.sup id) hmax := by
    funext X k
    exact (brownianChamberEntranceCoverRestrict_comp k.val (G.sup id) (F.sup id)
      (Finset.le_sup (f := id) k.property) hmax X).symm
  unfold brownianChamberEntranceFiniteCoverLaw
  rw [Measure.map_map (Finset.measurable_restrict₂
      (X := fun k => Fin n → C(brownianChamberEntranceCover k, ℝ)) hGF)
      (measurable_brownianChamberEntranceFiniteCovers F), hmaps,
    ← Measure.map_map (measurable_brownianChamberEntranceFiniteCovers G)
      (measurable_brownianChamberEntranceCoverRestrict _ _ hmax),
    brownianChamberEntranceCoverLaw_restrict]

/-- The concrete finite cover laws extend uniquely to a probability law on all
cover coordinates, by `existsUnique_projective_limit_probability_measure_provider`. -/
theorem existsUnique_brownianChamberEntranceCoverFamilyLaw (n : ℕ) :
    ∃! μ : Measure (∀ k : ℕ, Fin n → C(brownianChamberEntranceCover k, ℝ)),
      IsProbabilityMeasure μ ∧
        IsProjectiveLimit μ (brownianChamberEntranceFiniteCoverLaw n) := by
  -- Compact cover carriers give standard Borel path spaces for the extension.
  let : ∀ k, CompactSpace (brownianChamberEntranceCover k) := fun k =>
    isCompact_iff_compactSpace.mp (isCompact_brownianChamberEntranceCover k)
  let : ∀ F, IsProbabilityMeasure (brownianChamberEntranceFiniteCoverLaw n F) :=
    brownianChamberEntranceFiniteCoverLaw_probability n
  exact existsUnique_projective_limit_probability_measure_provider ℕ
    (fun k => Fin n → C(brownianChamberEntranceCover k, ℝ))
    (brownianChamberEntranceFiniteCoverLaw n)
    (brownianChamberEntranceFiniteCoverLaw_restrict n)

/-- A projective limit of the concrete cover laws is almost surely compatible,
by `brownianChamberEntranceFiniteCoverLaw` and
`brownianChamberEntranceCoverRestrict_comp`. -/
theorem brownianChamberEntranceCoverFamilyLaw_compatible_ae (n : ℕ)
    (μ : Measure (∀ k : ℕ, Fin n → C(brownianChamberEntranceCover k, ℝ)))
    (hμ : IsProjectiveLimit μ (brownianChamberEntranceFiniteCoverLaw n)) :
    ∀ᵐ ω ∂μ, brownianChamberEntranceCompatible ω := by
  classical
  let : ∀ k, CompactSpace (brownianChamberEntranceCover k) := fun k =>
    isCompact_iff_compactSpace.mp (isCompact_brownianChamberEntranceCover k)
  -- A pair of cover coordinates is restricted from one common largest window.
  have hp (k l : ℕ) (h : k ≤ l) : ∀ᵐ ω ∂μ,
      brownianChamberEntranceCoverRestrict k l h (ω l) = ω k := by
    let F : Finset ℕ := {k, l}
    let ik : F := ⟨k, by simp [F]⟩
    let il : F := ⟨l, by simp [F]⟩
    let R := brownianChamberEntranceCoverRestrict (n := n) k l h
    have hm : MeasurableSet {z : ∀ j : F, Fin n → C(brownianChamberEntranceCover j.val, ℝ) |
        R (z il) = z ik} := measurableSet_eq_fun
      ((measurable_brownianChamberEntranceCoverRestrict _ _ _).comp (measurable_pi_apply il))
      (measurable_pi_apply ik)
    have ha : ∀ᵐ z ∂(μ.map F.restrict), R (z il) = z ik := by
      rw [hμ F]
      change ∀ᵐ z ∂((brownianChamberEntranceCoverLaw n (F.sup id)).map
        (brownianChamberEntranceFiniteCovers F)), R (z il) = z ik
      apply (ae_map_iff (measurable_brownianChamberEntranceFiniteCovers F).aemeasurable hm).2
      filter_upwards with X
      exact brownianChamberEntranceCoverRestrict_comp k l (F.sup id) h
        (Finset.le_sup (f := id) il.property) X
    exact (ae_map_iff (Finset.measurable_restrict F).aemeasurable hm).1 ha
  -- Countably many pairwise agreements hold simultaneously.
  exact ae_all_iff.2 fun k => ae_all_iff.2 fun l => ae_all_iff.2 fun h => hp k l h

end PathLaws
