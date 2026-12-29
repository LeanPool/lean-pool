/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobPathConsistency
public import LeanPool.KPZDirectedLandscape.PathLaws.Extension.Provider.KolmogorovExtension
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteEvaluationExt
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.CompactBoxPathGluing

/-! # Consistent Brownian chamber windows -/

@[expose] public section

namespace PathLaws

open MeasureTheory Filter
open scoped NNReal

/-- Restriction between nested compact windows, as in
`brownianChamberPathRestrict`. -/
def brownianChamberWindowRestrict {n : ℕ} (s t : ℝ≥0) (hst : s ≤ t)
    (X : Fin n → C(Set.Icc (0 : ℝ) (t : ℝ), ℝ)) :
    Fin n → C(Set.Icc (0 : ℝ) (s : ℝ), ℝ) :=
  fun i => (X i).comp ⟨fun u => ⟨u.val, u.property.1, u.property.2.trans (by exact_mod_cast hst)⟩,
    continuous_subtypeVal.subtype_mk _⟩

/-- Window restriction is measurable, by `ContinuousMap.measurable_iff_eval`. -/
theorem measurable_brownianChamberWindowRestrict {n : ℕ} (s t : ℝ≥0) (hst : s ≤ t) :
    Measurable (brownianChamberWindowRestrict (n := n) s t hst) := by
  -- Every evaluation of a restricted row is an evaluation of the original row.
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  change Measurable (fun X : Fin n → C(Set.Icc (0 : ℝ) (t : ℝ), ℝ) =>
    X i ⟨u.val, u.property.1, u.property.2.trans (by exact_mod_cast hst)⟩)
  exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)

/-- Nested restrictions compose, by the definition of `brownianChamberWindowRestrict`. -/
theorem brownianChamberWindowRestrict_comp {n : ℕ} (r s t : ℝ≥0)
    (hrs : r ≤ s) (hst : s ≤ t)
    (X : Fin n → C(Set.Icc (0 : ℝ) (t : ℝ), ℝ)) :
    brownianChamberWindowRestrict r s hrs (brownianChamberWindowRestrict s t hst X) =
      brownianChamberWindowRestrict r t (hrs.trans hst) X := by
  -- Both restrictions evaluate the same original path at the same time.
  funext i
  ext u
  rfl

/-- The exact compact Doob laws are consistent for arbitrary nested horizons,
by `brownianChamberDoobPathLaw_restrict`. -/
theorem brownianChamberDoobPathLaw_windowRestrict {n : ℕ} (s t : ℝ≥0)
    (hst : s ≤ t) (x : BrownianChamber n) :
    (brownianChamberDoobPathLaw t x).map (brownianChamberWindowRestrict s t hst) =
      brownianChamberDoobPathLaw s x := by
  -- Write the larger horizon as the smaller horizon plus its nonnegative excess.
  obtain ⟨q, rfl⟩ := exists_add_of_le hst
  exact brownianChamberDoobPathLaw_restrict s q x

/-- The joint windows obtained by restricting the largest window, as in
`brownianChamberDoobPathLaw_windowRestrict`. -/
def brownianChamberFiniteWindows {n : ℕ} (F : Finset ℕ)
    (X : Fin n → C(Set.Icc (0 : ℝ) (((F.sup id : ℕ) : ℝ≥0) : ℝ), ℝ)) :
    ∀ k : F, Fin n → C(Set.Icc (0 : ℝ) (((k.val : ℕ) : ℝ≥0) : ℝ), ℝ) :=
  fun k => brownianChamberWindowRestrict (k.val : ℝ≥0) ((F.sup id : ℕ) : ℝ≥0)
    (by exact_mod_cast (Finset.le_sup (f := id) k.property : k.val ≤ F.sup id)) X

/-- The finite-window restriction map is measurable, by
`measurable_brownianChamberWindowRestrict`. -/
theorem measurable_brownianChamberFiniteWindows {n : ℕ} (F : Finset ℕ) :
    Measurable (brownianChamberFiniteWindows (n := n) F) := by
  -- Each coordinate is a measurable restriction of the largest window.
  apply Measurable.of_eval
  intro k
  simpa only [brownianChamberFiniteWindows] using
    (measurable_brownianChamberWindowRestrict (n := n) (k.val : ℝ≥0)
      ((F.sup id : ℕ) : ℝ≥0) (by exact_mod_cast (Finset.le_sup (f := id) k.property : k.val ≤
                                   F.sup id)))

/-- The joint law of finitely many windows is the image of the literal compact
Doob law at their maximum, as in `brownianChamberDoobPathLaw_mass`. -/
noncomputable def brownianChamberFiniteWindowLaw {n : ℕ} (F : Finset ℕ)
    (x : BrownianChamber n) :
    Measure (∀ k : F, Fin n → C(Set.Icc (0 : ℝ) (((k.val : ℕ) : ℝ≥0) : ℝ), ℝ)) :=
  (brownianChamberDoobPathLaw ((F.sup id : ℕ) : ℝ≥0) x).map (brownianChamberFiniteWindows F)

/-- Each finite-window law is a probability measure, by
`brownianChamberDoobPathLaw_mass`. -/
theorem brownianChamberFiniteWindowLaw_probability {n : ℕ} (F : Finset ℕ)
    (x : BrownianChamber n) : IsProbabilityMeasure (brownianChamberFiniteWindowLaw F x) := by
  -- The maximal-window law has mass one, and its image preserves mass.
  have hp : IsProbabilityMeasure (brownianChamberDoobPathLaw ((F.sup id : ℕ) : ℝ≥0) x) :=
    ⟨brownianChamberDoobPathLaw_mass _ x⟩
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_brownianChamberFiniteWindows F).aemeasurable).2 hp

/-- Finite-window laws are projective, by
`brownianChamberDoobPathLaw_windowRestrict` and
`brownianChamberWindowRestrict_comp`. -/
theorem brownianChamberFiniteWindowLaw_restrict {n : ℕ} (F G : Finset ℕ)
    (hGF : G ⊆ F) (x : BrownianChamber n) :
    brownianChamberFiniteWindowLaw G x =
      (brownianChamberFiniteWindowLaw F x).map (Finset.restrict₂ (π := fun k : ℕ => Fin n
        → C(Set.Icc (0 : ℝ) (((k : ℝ≥0) : ℝ)), ℝ)) hGF) := by
  -- Restrict the maximal window of F to that of G, then to each member of G.
  have hmax : ((G.sup id : ℕ) : ℝ≥0) ≤ ((F.sup id : ℕ) : ℝ≥0) := by
    exact_mod_cast (Finset.sup_mono hGF : G.sup id ≤ F.sup id)
  have hmaps : Finset.restrict₂ (π := fun k : ℕ => Fin n → C(Set.Icc (0 : ℝ) (((k : ℝ≥0) : ℝ)),
    ℝ)) hGF ∘ brownianChamberFiniteWindows (n := n) F =
      brownianChamberFiniteWindows G ∘ brownianChamberWindowRestrict _ _ hmax := by
    funext X k i
    ext u
    rfl
  unfold brownianChamberFiniteWindowLaw
  rw [Measure.map_map (Finset.measurable_restrict₂ (X := fun k : ℕ => Fin n → C(Set.Icc (0 : ℝ) (((k
    : ℝ≥0) : ℝ)), ℝ)) hGF)
    (measurable_brownianChamberFiniteWindows F), hmaps,
    ← Measure.map_map (measurable_brownianChamberFiniteWindows G)
      (measurable_brownianChamberWindowRestrict _ _ hmax),
    brownianChamberDoobPathLaw_windowRestrict]

/-- The finite-window laws extend to one probability law on all integer
windows, by `existsUnique_projective_limit_probability_measure_provider`. -/
theorem existsUnique_brownianChamberWindowLaw {n : ℕ} (x : BrownianChamber n) :
    ∃! μ : Measure (∀ k : ℕ, Fin n → C(Set.Icc (0 : ℝ) (((k : ℝ≥0) : ℝ)), ℝ)),
      IsProbabilityMeasure μ ∧ IsProjectiveLimit μ (fun F => brownianChamberFiniteWindowLaw F x)
        := by
  -- The compact laws are probability measures and are consistent under projection.
  let : ∀ F : Finset ℕ, IsProbabilityMeasure (brownianChamberFiniteWindowLaw F x) :=
    fun F => brownianChamberFiniteWindowLaw_probability F x
  exact existsUnique_projective_limit_probability_measure_provider ℕ
    (fun k => Fin n → C(Set.Icc (0 : ℝ) (((k : ℝ≥0) : ℝ)), ℝ))
    (fun F => brownianChamberFiniteWindowLaw F x)
    (fun F G h => brownianChamberFiniteWindowLaw_restrict F G h x)

/-- A projective limit of the compact laws has mutually consistent windows
almost surely, by `brownianChamberFiniteWindowLaw_restrict`. -/
theorem brownianChamberWindowLaw_compatible_ae {n : ℕ} (x : BrownianChamber n)
    (μ : Measure (∀ k : ℕ, Fin n → C(Set.Icc (0 : ℝ) (((k : ℝ≥0) : ℝ)), ℝ)))
    (hμ : IsProjectiveLimit μ (fun F => brownianChamberFiniteWindowLaw F x)) :
    ∀ᵐ ω ∂μ, ∀ k l : ℕ, ∀ h : k ≤ l,
      brownianChamberWindowRestrict (k : ℝ≥0) (l : ℝ≥0) (by exact_mod_cast h) (ω l) = ω k := by
  classical
  -- Each pair of windows is the restriction of one common maximal window.
  have hp (k l : ℕ) (h : k ≤ l) : ∀ᵐ ω ∂μ,
      brownianChamberWindowRestrict (k : ℝ≥0) (l : ℝ≥0) (by exact_mod_cast h) (ω l) = ω k := by
    let F : Finset ℕ := {k, l}
    let ik : F := ⟨k, by simp [F]⟩
    let il : F := ⟨l, by simp [F]⟩
    let R := brownianChamberWindowRestrict (n := n) (k : ℝ≥0) (l : ℝ≥0) (by exact_mod_cast h)
    have hm : MeasurableSet {z : ∀ j : F, Fin n → C(Set.Icc (0 : ℝ) (((j.val : ℕ) : ℝ≥0) : ℝ), ℝ) |
        R (z il) = z ik} :=
      measurableSet_eq_fun ((measurable_brownianChamberWindowRestrict _ _ _).comp
        (measurable_pi_apply il)) (measurable_pi_apply ik)
    have ha : ∀ᵐ z ∂(μ.map F.restrict), R (z il) = z ik := by
      rw [hμ F]
      change ∀ᵐ z ∂((brownianChamberDoobPathLaw ((F.sup id : ℕ) : ℝ≥0) x).map
        (brownianChamberFiniteWindows F)), R (z il) = z ik
      apply (ae_map_iff (measurable_brownianChamberFiniteWindows F).aemeasurable hm).2
      filter_upwards with X
      funext i
      ext u
      rfl
    exact (ae_map_iff (Finset.measurable_restrict F).aemeasurable hm).1 ha
  -- Countability makes the pairwise statements simultaneous.
  refine ae_all_iff.2 fun k => ae_all_iff.2 fun l => ?_
  by_cases h : k ≤ l
  · filter_upwards [hp k l h] with ω hω h'
    exact hω
  · exact Filter.Eventually.of_forall (fun _ h' => (h h').elim)

/-- The compatible families of compact windows in the construction of
`brownianChamberWindowLaw_compatible_ae`. -/
def brownianChamberCompatibleWindows {n : ℕ}
    (ω : ∀ k : ℕ, Fin n → C(Set.Icc (0 : ℝ) (((k : ℝ≥0) : ℝ)), ℝ)) : Prop :=
  ∀ k l : ℕ, ∀ h : k ≤ l,
    brownianChamberWindowRestrict (k : ℝ≥0) (l : ℝ≥0) (by exact_mod_cast h) (ω l) = ω k

/-- The compatibility event is measurable, by
`measurable_brownianChamberWindowRestrict`. -/
theorem measurableSet_brownianChamberCompatibleWindows {n : ℕ} :
    MeasurableSet {ω : ∀ k : ℕ, Fin n → C(Set.Icc (0 : ℝ) (((k : ℝ≥0) : ℝ)), ℝ) |
      brownianChamberCompatibleWindows ω} := by
  -- The event is a countable intersection of equality events.
  simp only [brownianChamberCompatibleWindows, Set.ofPred_forall]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun l => MeasurableSet.iInter fun h
    => ?_
  exact measurableSet_eq_fun
    ((measurable_brownianChamberWindowRestrict _ _ _).comp (measurable_pi_apply l))
    (measurable_pi_apply k)

/-- Compatible compact windows glue measurably to continuous rows and retain
all their values, by `PathLaws.glue_restrict`. -/
theorem exists_brownianChamberWindowGlue {n : ℕ} :
    ∃ H : {ω : ∀ k : ℕ, Fin n → C(Set.Icc (0 : ℝ) (((k : ℝ≥0) : ℝ)), ℝ) //
        brownianChamberCompatibleWindows ω} → (Fin n → C(ℝ≥0, ℝ)),
      Measurable H ∧ ∀ ω (k : ℕ) i (t : Set.Icc (0 : ℝ) (((k : ℝ≥0) : ℝ))),
        H ω i ⟨t.val, t.property.1⟩ = ω.val k i t := by
  classical
  let Ω := {ω : ∀ k : ℕ, Fin n → C(Set.Icc (0 : ℝ) (((k : ℝ≥0) : ℝ)), ℝ) //
    brownianChamberCompatibleWindows ω}
  let K : ℕ → Set ℝ≥0 := fun k => Set.Icc 0 (k : ℝ≥0)
  let Y : Ω → ∀ k, Fin n → C(K k, ℝ) := fun ω k i =>
    (ω.val k i).comp ⟨fun t => ⟨(t.val : ℝ), t.val.val_nonneg, by exact_mod_cast t.property.2⟩,
      (NNReal.continuous_coe.comp continuous_subtypeVal).subtype_mk _⟩
  -- Nested restrictions imply agreement on every overlap of two windows.
  have hcompat (ω : Ω) (i : Fin n) : ∀ a b (t : ℝ≥0) (ha : t ∈ K a) (hb : t ∈ K b),
      Y ω a i ⟨t, ha⟩ = Y ω b i ⟨t, hb⟩ := by
    intro a b t ha hb
    rcases le_total a b with hab | hba
    · have he := ω.property a b hab
      have hv := congrArg (fun z : Fin n → C(Set.Icc (0 : ℝ) (((a : ℝ≥0) : ℝ)), ℝ) =>
        z i ⟨t.val, t.val_nonneg, by exact_mod_cast ha.2⟩) he
      exact hv.symm
    · have he := ω.property b a hba
      have hv := congrArg (fun z : Fin n → C(Set.Icc (0 : ℝ) (((b : ℝ≥0) : ℝ)), ℝ) =>
        z i ⟨t.val, t.val_nonneg, by exact_mod_cast hb.2⟩) he
      exact hv
  -- A strictly larger natural bound gives a relative interior cover, including zero.
  have hcover : ∀ t : ℝ≥0, ∃ k, t ∈ interior (K k) := by
    intro t
    obtain ⟨k, hk⟩ := exists_nat_gt (t : ℝ)
    have hk' : t < (k : ℝ≥0) := by exact_mod_cast hk
    refine ⟨k, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact Filter.mem_of_superset (isOpen_Iio.mem_nhds hk') (fun u hu => ⟨bot_le, le_of_lt hu⟩)
  have hcompact : ∀ k, IsCompact (K k) := fun k => isCompact_Icc
  let rows : Ω → Fin n → {f : ∀ k, C(K k, ℝ) // Compatible K f} :=
    fun ω i => ⟨fun k => Y ω k i, hcompat ω i⟩
  let H : Ω → Fin n → C(ℝ≥0, ℝ) := fun ω i => glue K hcover (rows ω i)
  have hH (ω : Ω) (k : ℕ) (i : Fin n) (t : K k) : H ω i t.val = Y ω k i t := by
    have h := congrArg (fun f : C(K k, ℝ) => f t) (glue_restrict K hcover (rows ω i) k)
    exact h
  refine ⟨H, ?_, ?_⟩
  · -- Each row map into the compatible scalar windows is measurable.
    apply Measurable.of_eval
    intro i
    have hrows : Measurable (fun ω : Ω => rows ω i) := by
      apply Measurable.subtype_mk
      apply Measurable.of_eval
      intro k
      apply ContinuousMap.measurable_iff_eval.mpr
      intro t
      change Measurable (fun ω : Ω => ω.val k i ⟨(t.val : ℝ), t.val.val_nonneg,
          by exact_mod_cast t.property.2⟩)
      exact (ContinuousMap.measurable_eval _).comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_subtypeVal))
    have hg : Measurable (glue K hcover) := by
      convert measurable_glue K hcover hcompact using 1; exact BorelSpace.measurable_eq
    exact hg.comp hrows
  · -- Full restrictions recover the original compact paths, including zero.
    intro ω k i t
    have ht : (⟨t.val, t.property.1⟩ : ℝ≥0) ∈ K k := by
      exact ⟨bot_le, by exact_mod_cast t.property.2⟩
    exact hH ω k i ⟨⟨t.val, t.property.1⟩, ht⟩

/-- Restrict global continuous rows to a compact time interval, as in
`brownianChamberWindowRestrict`. -/
def brownianChamberGlobalRestrict {n : ℕ} (T : ℝ≥0) (X : Fin n → C(ℝ≥0, ℝ)) :
    Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
  fun i => (X i).comp ⟨fun t => ⟨t.val, t.property.1⟩, continuous_subtypeVal.nnRealMk _⟩

/-- Global restriction is measurable, by `ContinuousMap.measurable_iff_eval`. -/
theorem measurable_brownianChamberGlobalRestrict {n : ℕ} (T : ℝ≥0) :
    Measurable (brownianChamberGlobalRestrict (n := n) T) := by
  -- Each restricted evaluation is a global evaluation.
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun X : Fin n → C(ℝ≥0, ℝ) => X i ⟨t.val, t.property.1⟩)
  exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)

/-- The integer window marginals are the literal compact laws, by
`brownianChamberFiniteWindowLaw` and `IsProjectiveLimit`. -/
theorem brownianChamberWindowLaw_marginal {n : ℕ} (x : BrownianChamber n)
    (μ : Measure (∀ k : ℕ, Fin n → C(Set.Icc (0 : ℝ) (((k : ℝ≥0) : ℝ)), ℝ)))
    (hμ : IsProjectiveLimit μ (fun F => brownianChamberFiniteWindowLaw F x)) (k : ℕ) :
    μ.map (fun ω => ω k) = brownianChamberDoobPathLaw (k : ℝ≥0) x := by
  classical
  -- Project the singleton family and undo its identity restriction.
  let F : Finset ℕ := {k}
  let ik : F := ⟨k, by simp [F]⟩
  let e := fun z : ∀ j : F, Fin n → C(Set.Icc (0 : ℝ) (((j.val : ℕ) : ℝ≥0) : ℝ), ℝ) => z ik
  have he : Measurable e := measurable_pi_apply ik
  have h := congrArg (Measure.map e) (hμ F)
  rw [Measure.map_map he (Finset.measurable_restrict F)] at h
  change μ.map (fun ω => ω k) = _ at h
  change μ.map (fun ω => ω k) = (brownianChamberFiniteWindowLaw F x).map e at h
  unfold brownianChamberFiniteWindowLaw at h
  rw [Measure.map_map he
    (measurable_brownianChamberFiniteWindows F)] at h
  have hk : (k : ℝ≥0) ≤ ((F.sup id : ℕ) : ℝ≥0) := by
    exact_mod_cast (Finset.le_sup (f := id) ik.property : k ≤ F.sup id)
  have hmap : e ∘ brownianChamberFiniteWindows (n := n) F =
      brownianChamberWindowRestrict (k : ℝ≥0) ((F.sup id : ℕ) : ℝ≥0) hk := by
    funext X
    rfl
  rw [hmap, brownianChamberDoobPathLaw_windowRestrict] at h
  exact h

/-- A continuous path law with every literal compact Doob law as its
restriction exists, by `existsUnique_brownianChamberWindowLaw` and
`exists_brownianChamberWindowGlue` (DOV SS:brownian). -/
theorem exists_brownianChamberDoobContinuousLaw {n : ℕ} (x : BrownianChamber n) :
    ∃ P : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)), ∀ T : ℝ≥0,
      (P : Measure (Fin n → C(ℝ≥0, ℝ))).map (brownianChamberGlobalRestrict T) =
        brownianChamberDoobPathLaw T x := by
  classical
  -- Extend the finite windows and retain their full-measure compatibility event.
  obtain ⟨μ, ⟨hμprob, hμ⟩, _⟩ := existsUnique_brownianChamberWindowLaw x
  let : IsProbabilityMeasure μ := hμprob
  let E := {ω | brownianChamberCompatibleWindows (n := n) ω}
  have hEm : MeasurableSet E := measurableSet_brownianChamberCompatibleWindows
  have hEae : ∀ᵐ ω ∂μ, ω ∈ E := brownianChamberWindowLaw_compatible_ae x μ hμ
  let μE := μ.comap (Subtype.val : E → _)
  have hraw : μE.map (Subtype.val : E → _) = μ := by
    exact (map_comap_subtypeVal hEm μ).trans (Measure.restrict_eq_self_of_ae_mem hEae)
  have hEprob : IsProbabilityMeasure μE :=
    (MeasurableEmbedding.subtypeVal hEm).isProbabilityMeasure_comap
      (by simpa only [Subtype.range_coe] using hEae)
  -- Glue the compatible family and push its probability law forward.
  obtain ⟨H, hHm, hH⟩ := exists_brownianChamberWindowGlue (n := n)
  let P : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)) := ⟨μE.map H,
    (Measure.isProbabilityMeasure_map_iff hHm.aemeasurable).2 hEprob⟩
  have hint (k : ℕ) : (P : Measure (Fin n → C(ℝ≥0, ℝ))).map
      (brownianChamberGlobalRestrict (k : ℝ≥0)) = brownianChamberDoobPathLaw (k : ℝ≥0) x := by
    -- The glued restriction is exactly the original integer-window coordinate.
    change (μE.map H).map _ = _
    rw [Measure.map_map (measurable_brownianChamberGlobalRestrict _) hHm]
    have he : brownianChamberGlobalRestrict (k : ℝ≥0) ∘ H =
        (fun ω : E => ω.val k) := by
      funext ω i
      ext t
      exact hH ω k i t
    rw [he]
    have he' : (fun ω : E => ω.val k) = (fun ω => ω k) ∘ Subtype.val := rfl
    rw [he', ← Measure.map_map (measurable_pi_apply k) measurable_subtypeVal,
      hraw, brownianChamberWindowLaw_marginal x μ hμ]
  refine ⟨P, fun T => ?_⟩
  -- Every real horizon is contained in an integer window and inherits its law.
  obtain ⟨k, hk⟩ := exists_nat_gt (T : ℝ)
  have hTk : T ≤ (k : ℝ≥0) := le_of_lt (by exact_mod_cast hk)
  have he : brownianChamberWindowRestrict (n := n) T (k : ℝ≥0) hTk ∘
      brownianChamberGlobalRestrict (k : ℝ≥0) = brownianChamberGlobalRestrict T := by
    funext X i
    ext t
    rfl
  rw [← he, ← Measure.map_map (measurable_brownianChamberWindowRestrict _ _ _)
    (measurable_brownianChamberGlobalRestrict _), hint,
    brownianChamberDoobPathLaw_windowRestrict]

/-- The global compact restrictions determine the continuous row law, by
`eq_of_finset_eval_map_eq_on_dense` (DOV SS:brownian). -/
theorem brownianChamberContinuousLaw_unique {n : ℕ}
    (P Q : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)))
    (h : ∀ T : ℝ≥0, (P : Measure (Fin n → C(ℝ≥0, ℝ))).map
      (brownianChamberGlobalRestrict T) = (Q : Measure (Fin n → C(ℝ≥0, ℝ))).map
      (brownianChamberGlobalRestrict T)) : P = Q := by
  classical
  -- Transpose continuous rows into one continuous vector-valued path.
  let pack : (Fin n → C(ℝ≥0, ℝ)) → C(ℝ≥0, Fin n → ℝ) := fun X =>
    ⟨fun t i => X i t, continuous_pi fun i => (X i).continuous⟩
  let unpack : C(ℝ≥0, Fin n → ℝ) → (Fin n → C(ℝ≥0, ℝ)) := fun X i =>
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
  have hpack : (P : Measure _).map pack = (Q : Measure _).map pack := by
    apply eq_of_finset_eval_map_eq_on_dense _ _ (Set.univ : Set ℝ≥0) dense_univ
    intro F
    -- One finite set of times fits into its maximum compact horizon.
    let T : ℝ≥0 := F.sup (fun u => u.val)
    have ht (u : F) : u.val.val ≤ T := Finset.le_sup (f := fun u => u.val) u.property
    let e := fun X : Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
      fun u : F => fun i => X i ⟨(u.val.val : ℝ), u.val.val.val_nonneg, by exact_mod_cast ht u⟩
    have he : Measurable e := Measurable.of_eval fun u => Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
    have hl := congrArg (Measure.map e) (h T)
    rw [Measure.map_map he (measurable_brownianChamberGlobalRestrict T),
      Measure.map_map he (measurable_brownianChamberGlobalRestrict T)] at hl
    have heval : Measurable (fun f : C(ℝ≥0, Fin n → ℝ) => fun u : F => f u.val.val) :=
      Measurable.of_eval fun u => ContinuousMap.measurable_eval u.val.val
    rw [Measure.map_map heval hp, Measure.map_map heval hp]
    exact hl
  -- Unpacking is a measurable left inverse of the transposition.
  apply ProbabilityMeasure.toMeasure_injective
  have hm := congrArg (Measure.map unpack) hpack
  rw [Measure.map_map hu hp, Measure.map_map hu hp] at hm
  have hid : unpack ∘ pack = id := by
    funext X i
    ext t
    rfl
  simpa only [hid, Measure.map_id] using hm

/-- The continuous positive-start Doob law exists uniquely with all its compact
restrictions, by `exists_brownianChamberDoobContinuousLaw` and
`brownianChamberContinuousLaw_unique` (DOV SS:brownian). -/
theorem existsUnique_brownianChamberDoobContinuousLaw {n : ℕ} (x : BrownianChamber n) :
    ∃! P : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)), ∀ T : ℝ≥0,
      (P : Measure (Fin n → C(ℝ≥0, ℝ))).map (brownianChamberGlobalRestrict T) =
        brownianChamberDoobPathLaw T x := by
  -- Existence comes from the window law; finite evaluations yield uniqueness.
  obtain ⟨P, hP⟩ := exists_brownianChamberDoobContinuousLaw x
  refine ⟨P, hP, fun Q hQ => ?_⟩
  exact brownianChamberContinuousLaw_unique Q P (fun T => (hQ T).trans (hP T).symm)

/-- A law with the literal compact Doob restrictions starts at the prescribed
vector and stays in the strict chamber simultaneously, by
`brownianChamberDoobPathLaw_zero` and the survival restriction
in `brownianChamberDoobPathLaw` (DOV SS:brownian). -/
theorem brownianChamberDoobContinuousLaw_support {n : ℕ} (x : BrownianChamber n)
    (P : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)))
    (hP : ∀ T : ℝ≥0, (P : Measure (Fin n → C(ℝ≥0, ℝ))).map
      (brownianChamberGlobalRestrict T) = brownianChamberDoobPathLaw T x) :
    ∀ᵐ X ∂(P : Measure (Fin n → C(ℝ≥0, ℝ))),
      (∀ i, X i 0 = x.val i) ∧ ∀ t : ℝ≥0, StrictMono (fun i => X i t) := by
  classical
  -- The zero-window law is the Dirac measure at the initial vector.
  have hzero : ∀ᵐ X ∂(P : Measure (Fin n → C(ℝ≥0, ℝ))), ∀ i, X i 0 = x.val i := by
    let c : Fin n → C(Set.Icc (0 : ℝ) (0 : ℝ≥0), ℝ) :=
      fun i => ContinuousMap.const _ (x.val i)
    have hc : ∀ᵐ Y ∂((P : Measure (Fin n → C(ℝ≥0, ℝ))).map
        (brownianChamberGlobalRestrict 0)), Y = c := by
      rw [hP 0, brownianChamberDoobPathLaw_zero]
      exact (ae_dirac_iff (measurableSet_singleton c)).2 rfl
    have hc' := (ae_map_iff (measurable_brownianChamberGlobalRestrict 0).aemeasurable
      (measurableSet_singleton c)).1 hc
    filter_upwards [hc'] with X hX i
    have hi := congrArg (fun Y => Y i ⟨0, le_rfl, le_rfl⟩) hX
    exact hi
  -- Each compact Doob law is concentrated on its ordered-path event.
  have hwindow (k : ℕ) : ∀ᵐ X ∂(P : Measure (Fin n → C(ℝ≥0, ℝ))),
      brownianChamberGlobalRestrict (k : ℝ≥0) X ∈ brownianChamberSurvival (k : ℝ≥0) := by
    have hS : MeasurableSet (brownianChamberSurvival (n := n) (k : ℝ≥0)) :=
      measurableSet_ordered_paths
    apply (ae_map_iff (measurable_brownianChamberGlobalRestrict _).aemeasurable hS).1
    rw [hP]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hS)
  have hall := ae_all_iff.2 hwindow
  filter_upwards [hzero, hall] with X hX horder
  refine ⟨hX, fun t => ?_⟩
  -- A single integer window contains the requested time, including zero.
  obtain ⟨k, hk⟩ := exists_nat_gt (t : ℝ)
  have htk : (t : ℝ) ≤ (((k : ℕ) : ℝ≥0) : ℝ) := by exact_mod_cast (le_of_lt hk)
  exact horder k ⟨t.val, t.val_nonneg, htk⟩

end PathLaws
