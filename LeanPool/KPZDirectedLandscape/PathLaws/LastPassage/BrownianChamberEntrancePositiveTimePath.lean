/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberEntrancePositiveTimePathAux

/-! # Positive-time Brownian chamber entrance paths -/

@[expose] public section

namespace PathLaws

open MeasureTheory
open scoped NNReal

/-- The singleton marginal of the projective family is the corresponding cover
law, by `brownianChamberEntranceFiniteCoverLaw` and `IsProjectiveLimit`. -/
theorem brownianChamberEntranceCoverFamilyLaw_marginal (n : ℕ)
    (μ : Measure (∀ k : ℕ, Fin n → C(brownianChamberEntranceCover k, ℝ)))
    (hμ : IsProjectiveLimit μ (brownianChamberEntranceFiniteCoverLaw n)) (k : ℕ) :
    μ.map (fun ω => ω k) = brownianChamberEntranceCoverLaw n k := by
  classical
  let : ∀ k, CompactSpace (brownianChamberEntranceCover k) := fun k =>
    isCompact_iff_compactSpace.mp (isCompact_brownianChamberEntranceCover k)
  -- Project the singleton and identify its restriction from the largest window.
  let F : Finset ℕ := {k}
  let ik : F := ⟨k, by simp [F]⟩
  let e := fun z : ∀ j : F, Fin n → C(brownianChamberEntranceCover j.val, ℝ) => z ik
  have he : Measurable e := measurable_pi_apply ik
  have h := congrArg (Measure.map e) (hμ F)
  rw [Measure.map_map he (Finset.measurable_restrict F)] at h
  change μ.map (fun ω => ω k) = (brownianChamberEntranceFiniteCoverLaw n F).map e at h
  unfold brownianChamberEntranceFiniteCoverLaw at h
  rw [Measure.map_map he (measurable_brownianChamberEntranceFiniteCovers F)] at h
  have hk : k ≤ F.sup id := Finset.le_sup (f := id) ik.property
  have hmap : e ∘ brownianChamberEntranceFiniteCovers (n := n) F =
      brownianChamberEntranceCoverRestrict k (F.sup id) hk := by
    funext X
    rfl
  rw [hmap, brownianChamberEntranceCoverLaw_restrict] at h
  exact h

/-- The projective family glues to a continuous positive-time law with its
cover marginals, by `exists_brownianChamberEntranceCoverGlue` (DOV SS:brownian). -/
theorem exists_brownianChamberEntranceCoverContinuousLaw (n : ℕ) :
    ∃ P : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)),
      ∀ k, (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
        (fun (X : Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)) i => (X i).comp ⟨Subtype.val,
          continuous_subtypeVal⟩) =
          brownianChamberEntranceCoverLaw n k := by
  classical
  let : ∀ k, CompactSpace (brownianChamberEntranceCover k) := fun k =>
    isCompact_iff_compactSpace.mp (isCompact_brownianChamberEntranceCover k)
  -- Restrict the projective law to its full-measure compatibility event.
  obtain ⟨μ, ⟨hμprob, hμ⟩, _⟩ := existsUnique_brownianChamberEntranceCoverFamilyLaw n
  let : IsProbabilityMeasure μ := hμprob
  let E := {ω | brownianChamberEntranceCompatible (n := n) ω}
  have hEm : MeasurableSet E := measurableSet_brownianChamberEntranceCompatible
  have hEae : ∀ᵐ ω ∂μ, ω ∈ E := brownianChamberEntranceCoverFamilyLaw_compatible_ae n μ hμ
  let μE := μ.comap (Subtype.val : E → _)
  have hraw : μE.map (Subtype.val : E → _) = μ := by
    exact (map_comap_subtypeVal hEm μ).trans (Measure.restrict_eq_self_of_ae_mem hEae)
  have hEprob : IsProbabilityMeasure μE :=
    (MeasurableEmbedding.subtypeVal hEm).isProbabilityMeasure_comap
      (by simpa only [Subtype.range_coe] using hEae)
  -- Push the compatible family forward by the rowwise gluing map.
  obtain ⟨H, hHm, hH⟩ := exists_brownianChamberEntranceCoverGlue (n := n)
  let P : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)) := ⟨μE.map H,
    (Measure.isProbabilityMeasure_map_iff hHm.aemeasurable).2 hEprob⟩
  refine ⟨P, fun k => ?_⟩
  let R : (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)) →
      Fin n → C(brownianChamberEntranceCover k, ℝ) :=
    fun X i => (X i).comp ⟨Subtype.val, continuous_subtypeVal⟩
  have hRm : Measurable R := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (ContinuousMap.measurable_eval t.val).comp (measurable_pi_apply i)
  change (μE.map H).map R = _
  rw [Measure.map_map hRm hHm]
  -- Gluing recovers each original cover coordinate.
  have he : R ∘ H = (fun ω : E => ω.val k) := by
    funext ω i
    ext t
    exact hH ω k i t
  rw [he]
  have he' : (fun ω : E => ω.val k) = (fun ω => ω k) ∘ Subtype.val := rfl
  rw [he', ← Measure.map_map (measurable_pi_apply k) measurable_subtypeVal,
    hraw, brownianChamberEntranceCoverFamilyLaw_marginal n μ hμ]

/-- The cover restrictions determine the positive-time continuous path law,
by `eq_of_finset_eval_map_eq_on_dense` (DOV SS:brownian). -/
theorem brownianChamberEntranceCoverContinuousLaw_unique {n : ℕ}
    (P Q : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)))
    (h : ∀ k, (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
      (fun X i => (X i).comp ⟨Subtype.val, continuous_subtypeVal⟩ :
        (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)) →
          Fin n → C(brownianChamberEntranceCover k, ℝ)) =
      (Q : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
      (fun X i => (X i).comp ⟨Subtype.val, continuous_subtypeVal⟩)) : P = Q := by
  classical
  let I := {t : ℝ≥0 // 0 < t}
  let : LocallyCompactSpace I := isOpen_Ioi.locallyCompactSpace
  let pack : (Fin n → C(I, ℝ)) → C(I, Fin n → ℝ) := fun X =>
    ⟨fun t i => X i t, continuous_pi fun i => (X i).continuous⟩
  let unpack : C(I, Fin n → ℝ) → (Fin n → C(I, ℝ)) := fun X i =>
    ⟨fun t => X t i, (continuous_apply i).comp X.continuous⟩
  have hp : Measurable pack := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
  have hu : Measurable unpack := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t)
  -- A finite set of times lies in one nested cover window.
  have hpack : (P : Measure _).map pack = (Q : Measure _).map pack := by
    apply eq_of_finset_eval_map_eq_on_dense _ _ (Set.univ : Set I) dense_univ
    intro F
    choose k hk using fun u : F => brownianChamberEntranceCover_interior_cover u.val.val
    let K := F.attach.sup k
    have ht (u : F) : u.val.val ∈ brownianChamberEntranceCover K :=
      brownianChamberEntranceCover_mono (Finset.le_sup (f := k) (Finset.mem_attach F u))
        (interior_subset (hk u))
    let : CompactSpace (brownianChamberEntranceCover K) :=
      isCompact_iff_compactSpace.mp (isCompact_brownianChamberEntranceCover K)
    let e := fun X : Fin n → C(brownianChamberEntranceCover K, ℝ) =>
      fun u : F => fun i => X i ⟨u.val.val, ht u⟩
    have he : Measurable e := Measurable.of_eval fun u => Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
    have hR : Measurable (fun X : Fin n → C(I, ℝ) =>
        fun i => (X i).comp ⟨Subtype.val, continuous_subtypeVal⟩ :
          (Fin n → C(I, ℝ)) → Fin n → C(brownianChamberEntranceCover K, ℝ)) := by
      apply Measurable.of_eval
      intro i
      apply ContinuousMap.measurable_iff_eval.mpr
      intro t
      exact (ContinuousMap.measurable_eval t.val).comp (measurable_pi_apply i)
    have hl := congrArg (Measure.map e) (h K)
    rw [Measure.map_map he hR, Measure.map_map he hR] at hl
    have heval : Measurable (fun f : C(I, Fin n → ℝ) => fun u : F => f u.val.val) :=
      Measurable.of_eval fun u => ContinuousMap.measurable_eval u.val.val
    rw [Measure.map_map heval hp, Measure.map_map heval hp]
    exact hl
  -- Unpacking is a measurable left inverse of the path transposition.
  apply ProbabilityMeasure.toMeasure_injective
  have hm := congrArg (Measure.map unpack) hpack
  rw [Measure.map_map hu hp, Measure.map_map hu hp] at hm
  have hid : unpack ∘ pack = id := by
    funext X i
    ext t
    rfl
  simpa only [hid, Measure.map_id] using hm

/-- A law with the cover marginals has every positive relative-clock window,
by `brownianChamberEntranceWindow_nested` (DOV SS:brownian). -/
theorem brownianChamberEntranceCoverContinuousLaw_window (n : ℕ)
    (P : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)))
    (hP : ∀ k, (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
      (fun X i => (X i).comp ⟨Subtype.val, continuous_subtypeVal⟩ :
        (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)) →
          Fin n → C(brownianChamberEntranceCover k, ℝ)) =
      brownianChamberEntranceCoverLaw n k)
    (a q : ℝ≥0) (ha : 0 < a) :
    (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
      (brownianChamberEntranceGlobalRestrict a q ha) =
        brownianChamberEntranceWindow n a q := by
  classical
  -- A cover containing both endpoints contains the entire requested window.
  obtain ⟨j, hj⟩ := brownianChamberEntranceCover_interior_cover ⟨a, ha⟩
  obtain ⟨l, hl⟩ := brownianChamberEntranceCover_interior_cover ⟨a + q, by positivity⟩
  let k := max j l
  have hj' := brownianChamberEntranceCover_mono (le_max_left j l) (interior_subset hj)
  have hl' := brownianChamberEntranceCover_mono (le_max_right j l) (interior_subset hl)
  let b := brownianChamberEntranceCoverStart k
  let d := brownianChamberEntranceCoverEnd k
  have hba : b ≤ a := by
    apply NNReal.coe_le_coe.mp
    simpa [b, k, brownianChamberEntranceCoverStart] using hj'.1
  have had : a + q ≤ d := by
    apply NNReal.coe_le_coe.mp
    simpa [d, k, brownianChamberEntranceCoverEnd] using hl'.2
  let s := a - b
  let r := d - (a + q)
  have hs : b + s = a := add_tsub_cancel_of_le hba
  have hd : s + (q + r) = d - b := by
    have hab : a ≤ a + q := le_self_add
    calc
      s + (q + r) = r + (q + s) := by ac_rfl
      _ = (d - (a + q)) + ((a + q) - b) := by
        rw [show q + s = (a + q) - b from by
          rw [add_comm a q, add_tsub_assoc_of_le hba]]
      _ = d - b := tsub_add_tsub_cancel had (hba.trans hab)
  let R : (Fin n → C(brownianChamberEntranceCover k, ℝ)) →
      Fin n → C(Set.Icc (0 : ℝ) (q : ℝ), ℝ) := fun X i =>
    (X i).comp ⟨fun t => ⟨⟨⟨(a : ℝ) + t.val, add_nonneg a.val_nonneg t.property.1⟩,
        by exact_mod_cast (add_pos_of_pos_of_nonneg (show (0 : ℝ) <
             a by exact_mod_cast ha) t.property.1)⟩,
      ⟨by
        change (1 : ℝ) / (k + 1) ≤ (a : ℝ) + t.val
        have hb : (1 : ℝ) / (k + 1) ≤ (a : ℝ) := by
          simpa [b, brownianChamberEntranceCoverStart] using (show (b : ℝ) ≤ a by exact_mod_cast
            hba)
        linarith [t.property.1],
       by
        change (a : ℝ) + t.val ≤ (k + 1 : ℝ)
        have hd' : (a : ℝ) + (q : ℝ) ≤ (k + 1 : ℝ) := by
          simpa [d, brownianChamberEntranceCoverEnd] using (show ((a + q : ℝ≥0) : ℝ) ≤ d by
            exact_mod_cast had)
        linarith [t.property.2]⟩⟩, by fun_prop⟩
  let : CompactSpace (brownianChamberEntranceCover k) :=
    isCompact_iff_compactSpace.mp (isCompact_brownianChamberEntranceCover k)
  have hR : Measurable R := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    change Measurable (fun X : Fin n → C(brownianChamberEntranceCover k, ℝ) => X i _)
    exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  let G : (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)) →
      Fin n → C(brownianChamberEntranceCover k, ℝ) :=
    fun X i => (X i).comp ⟨Subtype.val, continuous_subtypeVal⟩
  have hG : Measurable G := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (ContinuousMap.measurable_eval t.val).comp (measurable_pi_apply i)
  have hRG : R ∘ G = brownianChamberEntranceGlobalRestrict a q ha := by
    funext X i
    ext t
    rfl
  -- Cutting the relative cover law gives the desired entrance window.
  let W := brownianChamberWindowRestrict (n := n) (s + (q + r)) (d - b) hd.le
  have hW : Measurable W := measurable_brownianChamberWindowRestrict _ _ _
  have hmaps : R ∘ brownianChamberEntranceCoverTranslate k =
      brownianChamberEntranceWindowCut s q r ∘ W := by
    funext X i
    ext t
    dsimp only [Function.comp_apply, R, W, brownianChamberWindowRestrict,
      brownianChamberEntranceCoverTranslate, brownianChamberEntranceWindowCut,
      brownianChamberPathRestrict, brownianChamberPathSuffix,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    apply congrArg (X i)
    apply Subtype.ext
    change (a : ℝ) + t.val - (b : ℝ) = (s : ℝ) + t.val
    rw [show (s : ℝ) = (a : ℝ) - (b : ℝ) from NNReal.coe_sub hba]
    ring
  rw [← hRG, ← Measure.map_map hR hG, hP k]
  unfold brownianChamberEntranceCoverLaw
  rw [Measure.map_map hR (measurable_brownianChamberEntranceCoverTranslate k), hmaps,
    ← Measure.map_map (measurable_brownianChamberEntranceWindowCut s q r) hW,
    brownianChamberEntranceWindow_windowRestrict n b _ _ hd.le,
    brownianChamberEntranceWindow_cut n b s q r (brownianChamberEntranceCoverStart_pos k), hs]

/-- Positive relative-clock window laws determine the whole continuous path
law, by `brownianChamberEntranceCoverContinuousLaw_unique` (DOV SS:brownian). -/
theorem brownianChamberEntranceContinuousLaw_unique {n : ℕ}
    (P Q : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)))
    (h : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha) =
      (Q : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha)) : P = Q := by
  apply brownianChamberEntranceCoverContinuousLaw_unique
  intro k
  let a := brownianChamberEntranceCoverStart k
  let q := brownianChamberEntranceCoverEnd k - a
  have ha : 0 < a := brownianChamberEntranceCoverStart_pos k
  -- Translating a relative cover window recovers its literal restriction.
  have hmaps : brownianChamberEntranceCoverTranslate (n := n) k ∘
      brownianChamberEntranceGlobalRestrict a q ha =
      (fun X i => (X i).comp ⟨Subtype.val, continuous_subtypeVal⟩ :
        (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)) →
          Fin n → C(brownianChamberEntranceCover k, ℝ)) := by
    funext X i
    ext t
    dsimp only [Function.comp_apply, brownianChamberEntranceCoverTranslate,
      brownianChamberEntranceGlobalRestrict, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    apply congrArg (X i)
    apply Subtype.ext
    apply NNReal.eq
    change (a : ℝ) + ((t.val.val : ℝ) - (a : ℝ)) = (t.val.val : ℝ)
    ring
  have hm := congrArg (Measure.map (brownianChamberEntranceCoverTranslate (n := n) k)) (h a q ha)
  rw [Measure.map_map (measurable_brownianChamberEntranceCoverTranslate k)
      (measurable_brownianChamberEntranceGlobalRestrict a q ha),
    Measure.map_map (measurable_brownianChamberEntranceCoverTranslate k)
      (measurable_brownianChamberEntranceGlobalRestrict a q ha), hmaps] at hm
  exact hm

/-- The positive-time coalesced entrance law exists uniquely with all relative
compact window laws, by `brownianChamberEntranceCoverContinuousLaw_window`
and `brownianChamberEntranceContinuousLaw_unique` (DOV SS:brownian). -/
theorem existsUnique_brownianChamberEntranceContinuousLaw (n : ℕ) :
    ∃! P : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)),
      ∀ (a q : ℝ≥0) (ha : 0 < a),
        (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
          (brownianChamberEntranceGlobalRestrict a q ha) =
            brownianChamberEntranceWindow n a q := by
  -- The glued cover law gives all windows, and finite evaluations give uniqueness.
  obtain ⟨P, hP⟩ := exists_brownianChamberEntranceCoverContinuousLaw n
  refine ⟨P, brownianChamberEntranceCoverContinuousLaw_window n P hP, ?_⟩
  intro Q hQ
  apply brownianChamberEntranceContinuousLaw_unique
  intro a q ha
  exact (hQ a q ha).trans ((brownianChamberEntranceCoverContinuousLaw_window n P hP a q ha).symm)

/-- Every row is strictly ordered at all positive times simultaneously, by
`brownianChamberDoobPathKernel_apply` and the countable cover (DOV SS:brownian). -/
theorem brownianChamberEntranceContinuousLaw_ordered {n : ℕ}
    (P : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)))
    (hP : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha) =
          brownianChamberEntranceWindow n a q) :
    ∀ᵐ X ∂(P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))),
      ∀ t, StrictMono (fun i => X i t) := by
  -- Each entrance window is a mixture of ordered compact Doob paths.
  have hwindow (k : ℕ) : ∀ᵐ X ∂(P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))),
      brownianChamberEntranceGlobalRestrict (brownianChamberEntranceCoverStart k)
        (brownianChamberEntranceCoverEnd k - brownianChamberEntranceCoverStart k)
        (brownianChamberEntranceCoverStart_pos k) X ∈
      brownianChamberSurvival (brownianChamberEntranceCoverEnd k -
        brownianChamberEntranceCoverStart k) := by
    have hS : MeasurableSet (brownianChamberSurvival (n := n)
        (brownianChamberEntranceCoverEnd k - brownianChamberEntranceCoverStart k)) :=
      measurableSet_ordered_paths
    apply (ae_map_iff (measurable_brownianChamberEntranceGlobalRestrict _ _ _).aemeasurable hS).1
    rw [hP]
    unfold brownianChamberEntranceWindow
    apply Measure.ae_comp_of_ae_ae hS
    filter_upwards with x
    rw [brownianChamberDoobPathKernel_apply]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hS)
  have hall := ae_all_iff.2 hwindow
  filter_upwards [hall] with X hX t
  -- Choose one covering interval and express the time in its relative clock.
  obtain ⟨k, hk⟩ := brownianChamberEntranceCover_interior_cover t
  have hkt := interior_subset hk
  let a := brownianChamberEntranceCoverStart k
  let d := brownianChamberEntranceCoverEnd k
  have hat : (a : ℝ) ≤ (t.val : ℝ) := by
    simpa [a, brownianChamberEntranceCoverStart] using hkt.1
  have htd : (t.val : ℝ) ≤ d := by
    simpa [d, brownianChamberEntranceCoverEnd] using hkt.2
  let u : Set.Icc (0 : ℝ) ((d - a : ℝ≥0) : ℝ) :=
    ⟨(t.val : ℝ) - a, sub_nonneg.mpr hat, by
      rw [NNReal.coe_sub (brownianChamberEntranceCoverStart_le_end k)]
      linarith⟩
  have h := hX k u
  have he (i : Fin n) :
      brownianChamberEntranceGlobalRestrict a (d - a)
        (brownianChamberEntranceCoverStart_pos k) X i u = X i t := by
    change X i _ = X i t
    apply congrArg (X i)
    apply Subtype.ext
    apply NNReal.eq
    change (a : ℝ) + ((t.val : ℝ) - a) = (t.val : ℝ)
    ring
  change StrictMono (fun i => brownianChamberEntranceGlobalRestrict a (d - a)
    (brownianChamberEntranceCoverStart_pos k) X i u) at h
  simpa only [he] using h

end PathLaws
