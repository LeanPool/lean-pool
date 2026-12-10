/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.UniformSmallPaths
public import LeanPool.TopologyByExample.Theorems.IntervalGaps
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Extending a closed-subset map across interval gaps

The values on each complementary interval are supplied by a joining path.
Uniform control of the path images will give continuity where gaps accumulate.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology Metric Filter

namespace TopologyByExample.Peano.IntervalClosedSet

variable (C : IntervalClosedSet) {X : Type*} [MetricSpace X]
variable (f : C.carrier → X) (p : ∀ a b : C.carrier, Path (f a) (f b))

/-- Interpolate across each gap using its chosen joining path. -/
def interpolate (t : unitInterval) : X :=
  (p (C.left t) (C.right t)).extend
    (((t : ℝ) - (C.left t : ℝ)) / ((C.right t : ℝ) - (C.left t : ℝ)))

/-- On the closed subset interpolation agrees with the original function. -/
theorem interpolate_eq {t : unitInterval} (ht : (t : ℝ) ∈ C.carrier) :
    C.interpolate f p t = f ⟨t, ht⟩ := by
  have hl : C.left t = ⟨t, ht⟩ := Subtype.ext (C.left_eq ht)
  have hr : C.right t = ⟨t, ht⟩ := Subtype.ext (C.right_eq ht)
  simp [interpolate, hl, hr]

/-- Inside a complementary interval interpolation is continuous. -/
theorem continuousAt_interpolate_of_notMem {t : unitInterval}
    (ht : (t : ℝ) ∉ C.carrier) : ContinuousAt (C.interpolate f p) t := by
  let q : unitInterval → X := fun s ↦ (p (C.left t) (C.right t)).extend
    (((s : ℝ) - (C.left t : ℝ)) / ((C.right t : ℝ) - (C.left t : ℝ)))
  have hq : Continuous q := by fun_prop
  have hU : {s : unitInterval | (s : ℝ) ∈ Ioo (C.left t : ℝ) (C.right t : ℝ)} ∈ 𝓝 t :=
    (isOpen_Ioo.preimage continuous_subtype_val).mem_nhds ⟨C.left_lt ht, C.lt_right ht⟩
  have he : C.interpolate f p =ᶠ[𝓝 t] q := by
    filter_upwards [hU] with s hs
    exact congrArg₂ (fun a b : C.carrier ↦
      (p a b).extend (((s : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))))
      (C.left_eq_of_between hs) (C.right_eq_of_between hs)
  exact hq.continuousAt.congr_of_eventuallyEq he

/-- The affine gap parameter always lies in the unit interval outside the carrier. -/
theorem gap_parameter_mem {t : unitInterval} (ht : (t : ℝ) ∉ C.carrier) :
    ((t : ℝ) - (C.left t : ℝ)) / ((C.right t : ℝ) - (C.left t : ℝ)) ∈ unitInterval := by
  have hlt := (C.left_lt ht).trans (C.lt_right ht)
  constructor
  · exact div_nonneg (sub_nonneg.mpr (C.left_le t)) (sub_nonneg.mpr hlt.le)
  · apply (div_le_iff₀ (sub_pos.mpr hlt)).mpr
    have h := C.le_right t
    linarith

/-- Bounds on all points of the joining path also bound the interpolated point. -/
theorem dist_interpolate_left_lt {t : unitInterval} {ε : ℝ} (hε : 0 < ε)
    (hp : ∀ u, dist (p (C.left t) (C.right t) u) (f (C.left t)) < ε) :
    dist (C.interpolate f p t) (f (C.left t)) < ε := by
  by_cases ht : (t : ℝ) ∈ C.carrier
  · have hl : C.left t = ⟨t, ht⟩ := Subtype.ext (C.left_eq ht)
    simpa only [C.interpolate_eq f p ht, hl, dist_self] using hε
  · unfold interpolate
    rw [Path.extend_apply _ (C.gap_parameter_mem ht)]
    exact hp _

/-- Small gaps near a carrier point have uniformly small image displacement. -/
theorem exists_small_gap_bound (hf : Continuous f)
    (hp : ∀ ε > 0, ∃ δ > 0, ∀ a b : C.carrier,
      dist (f a) (f b) < δ → ∀ u, dist (p a b u) (f a) < ε)
    {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ c : C.carrier, ∀ t : unitInterval,
      dist (t : ℝ) (c : ℝ) < η → (C.right t : ℝ) - (C.left t : ℝ) < η →
      dist (C.interpolate f p t) (f c) < ε := by
  obtain ⟨δ, hδ, hpaths⟩ := hp (ε / 2) (by positivity)
  obtain ⟨r, hr, hfsmall⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf)
    (min δ (ε / 2)) (lt_min hδ (by positivity))
  refine ⟨r / 3, by positivity, ?_⟩
  intro c t htc hgap
  have hleft : dist (C.left t : ℝ) (t : ℝ) ≤ (C.right t : ℝ) - (C.left t : ℝ) := by
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (C.left_le t))]
    exact sub_le_sub_right (C.le_right t) _
  have hlc : dist (C.left t) c < r := by
    change dist (C.left t : ℝ) (c : ℝ) < r
    exact (dist_triangle _ (t : ℝ) _).trans_lt
      ((add_lt_add (hleft.trans_lt hgap) htc).trans (by linarith))
  have hlr : dist (C.left t) (C.right t) < r := by
    change dist (C.left t : ℝ) (C.right t : ℝ) < r
    rw [dist_comm, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr ((C.left_le t).trans (C.le_right t)))]
    exact hgap.trans (by linarith)
  have himage := C.dist_interpolate_left_lt f p (by positivity : 0 < ε / 2)
    (hpaths _ _ ((hfsmall hlr).trans_le (min_le_left _ _)))
  have hbase := (hfsmall hlc).trans_le (min_le_right _ _)
  exact (dist_triangle _ (f (C.left t)) _).trans_lt (by linarith)

/-- Near a carrier point, the left side is controlled by small gaps or one fixed gap. -/
theorem exists_left_control (c : C.carrier) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hsmall : ∀ t : unitInterval, dist (t : ℝ) (c : ℝ) < η →
      (C.right t : ℝ) - (C.left t : ℝ) < η → dist (C.interpolate f p t) (f c) < ε) :
    ∃ δ > 0, ∀ t : unitInterval, dist (t : ℝ) (c : ℝ) < δ →
      (t : ℝ) ≤ c → dist (C.interpolate f p t) (f c) < ε := by
  classical
  let ci : unitInterval := ⟨c, C.subset_unitInterval c.property⟩
  have hself {t : unitInterval} (ht : (t : ℝ) = c) :
      dist (C.interpolate f p t) (f c) < ε := by
    have htC : (t : ℝ) ∈ C.carrier := ht ▸ c.property
    rw [C.interpolate_eq f p htC]
    have he : (⟨t, htC⟩ : C.carrier) = c := Subtype.ext ht
    simpa only [he, dist_self] using hε
  by_cases hnear : ∃ a ∈ C.carrier, (c : ℝ) - η < a ∧ a < c
  · obtain ⟨a, ha, hca, hac⟩ := hnear
    refine ⟨min η ((c : ℝ) - a), lt_min hη (sub_pos.mpr hac), ?_⟩
    intro t ht htc
    have hta : a < (t : ℝ) := by
      have hd := ht.trans_le (min_le_right _ _)
      rw [Real.dist_eq] at hd
      have := (abs_lt.mp hd).1
      linarith
    apply hsmall t (ht.trans_le (min_le_left _ _))
    have hl := C.le_left ha hta.le
    have hr := C.right_le c.property htc
    linarith
  have hnear (a : ℝ) (ha : a ∈ C.carrier) (hca : (c : ℝ) - η < a) : ¬a < c :=
    fun hac ↦ hnear ⟨a, ha, hca, hac⟩
  by_cases hex : ∃ u : unitInterval, (c : ℝ) - η < u ∧ (u : ℝ) < c
  · obtain ⟨u, hcu, huc⟩ := hex
    have hru : C.right u = c := by
      apply Subtype.ext
      apply le_antisymm (C.right_le c.property huc.le)
      exact le_of_not_gt (hnear _ (C.right u).property (hcu.trans_le (C.le_right u)))
    have hlu : (C.left u : ℝ) ≤ (c : ℝ) - η := by
      by_contra h
      exact (hnear _ (C.left u).property (not_le.mp h)) ((C.left_le u).trans_lt huc)
    have hden : (c : ℝ) - (C.left u : ℝ) ≠ 0 := by linarith
    let q : unitInterval → X := fun t ↦ (p (C.left u) c).extend
      (((t : ℝ) - (C.left u : ℝ)) / ((c : ℝ) - (C.left u : ℝ)))
    have hq : Continuous q := by fun_prop
    have hqc : q ci = f c := by simp only [q, ci, div_self hden, Path.extend_one]
    obtain ⟨r, hr, hqr⟩ := Metric.continuousAt_iff.mp (hq.continuousAt (x := ci)) ε hε
    refine ⟨min η r, lt_min hη hr, ?_⟩
    intro t ht htc
    rcases lt_or_eq_of_le htc with htc | htc
    · have hlow : (c : ℝ) - η < t := by
        have hd := ht.trans_le (min_le_left _ _)
        rw [Real.dist_eq] at hd
        have := (abs_lt.mp hd).1
        linarith
      have hinside : (t : ℝ) ∈ Ioo (C.left u : ℝ) (C.right u : ℝ) :=
        ⟨hlu.trans_lt hlow, by simpa only [hru] using htc⟩
      have he : C.interpolate f p t = q t :=
        congrArg₂ (fun a b : C.carrier ↦
          (p a b).extend (((t : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))))
          (C.left_eq_of_between hinside) ((C.right_eq_of_between hinside).trans hru)
      rw [he]
      simpa only [hqc] using hqr (ht.trans_le (min_le_right _ _))
    · exact hself htc
  · refine ⟨η, hη, ?_⟩
    intro t ht htc
    rcases lt_or_eq_of_le htc with htc | htc
    · exfalso
      apply hex
      refine ⟨t, ?_, htc⟩
      rw [Real.dist_eq] at ht
      have := (abs_lt.mp ht).1
      linarith
    · exact hself htc

/-- Near a carrier point, the right side is controlled by small gaps or one fixed gap. -/
theorem exists_right_control (c : C.carrier) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hsmall : ∀ t : unitInterval, dist (t : ℝ) (c : ℝ) < η →
      (C.right t : ℝ) - (C.left t : ℝ) < η → dist (C.interpolate f p t) (f c) < ε) :
    ∃ δ > 0, ∀ t : unitInterval, dist (t : ℝ) (c : ℝ) < δ →
      (c : ℝ) ≤ t → dist (C.interpolate f p t) (f c) < ε := by
  classical
  let ci : unitInterval := ⟨c, C.subset_unitInterval c.property⟩
  have hself {t : unitInterval} (ht : (t : ℝ) = c) :
      dist (C.interpolate f p t) (f c) < ε := by
    have htC : (t : ℝ) ∈ C.carrier := ht ▸ c.property
    rw [C.interpolate_eq f p htC]
    have he : (⟨t, htC⟩ : C.carrier) = c := Subtype.ext ht
    simpa only [he, dist_self] using hε
  by_cases hnear : ∃ b ∈ C.carrier, (c : ℝ) < b ∧ b < (c : ℝ) + η
  · obtain ⟨b, hb, hcb, hbc⟩ := hnear
    refine ⟨min η (b - (c : ℝ)), lt_min hη (sub_pos.mpr hcb), ?_⟩
    intro t ht hct
    have htb : (t : ℝ) < b := by
      have hd := ht.trans_le (min_le_right _ _)
      rw [Real.dist_eq] at hd
      have := (abs_lt.mp hd).2
      linarith
    apply hsmall t (ht.trans_le (min_le_left _ _))
    have hl := C.le_left c.property hct
    have hr := C.right_le hb htb.le
    linarith
  have hnear (b : ℝ) (hb : b ∈ C.carrier) (hcb : (c : ℝ) < b) : ¬b < (c : ℝ) + η :=
    fun hbc ↦ hnear ⟨b, hb, hcb, hbc⟩
  by_cases hex : ∃ u : unitInterval, (c : ℝ) < u ∧ (u : ℝ) < (c : ℝ) + η
  · obtain ⟨u, hcu, huc⟩ := hex
    have hlu : C.left u = c := by
      apply Subtype.ext
      apply le_antisymm _ (C.le_left c.property hcu.le)
      apply le_of_not_gt
      intro h
      exact (hnear _ (C.left u).property h) ((C.left_le u).trans_lt huc)
    have hru : (c : ℝ) + η ≤ C.right u := by
      by_contra h
      exact (hnear _ (C.right u).property (hcu.trans_le (C.le_right u))) (not_le.mp h)
    let q : unitInterval → X := fun t ↦ (p c (C.right u)).extend
      (((t : ℝ) - (c : ℝ)) / ((C.right u : ℝ) - (c : ℝ)))
    have hq : Continuous q := by fun_prop
    have hqc : q ci = f c := by simp only [q, ci, sub_self, zero_div, Path.extend_zero]
    obtain ⟨r, hr, hqr⟩ := Metric.continuousAt_iff.mp (hq.continuousAt (x := ci)) ε hε
    refine ⟨min η r, lt_min hη hr, ?_⟩
    intro t ht hct
    rcases lt_or_eq_of_le hct with hct | hct
    · have hhigh : (t : ℝ) < (c : ℝ) + η := by
        have hd := ht.trans_le (min_le_left _ _)
        rw [Real.dist_eq] at hd
        have := (abs_lt.mp hd).2
        linarith
      have hinside : (t : ℝ) ∈ Ioo (C.left u : ℝ) (C.right u : ℝ) :=
        ⟨by simpa only [hlu] using hct, hhigh.trans_le hru⟩
      have he : C.interpolate f p t = q t :=
        congrArg₂ (fun a b : C.carrier ↦
          (p a b).extend (((t : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))))
          ((C.left_eq_of_between hinside).trans hlu) (C.right_eq_of_between hinside)
      rw [he]
      simpa only [hqc] using hqr (ht.trans_le (min_le_right _ _))
    · exact hself hct.symm
  · refine ⟨η, hη, ?_⟩
    intro t ht hct
    rcases lt_or_eq_of_le hct with hct | hct
    · exfalso
      apply hex
      refine ⟨t, hct, ?_⟩
      rw [Real.dist_eq] at ht
      have := (abs_lt.mp ht).2
      linarith
    · exact hself hct.symm

/-- Uniformly shrinking joining paths give a continuous extension across every gap. -/
theorem continuous_interpolate (hf : Continuous f)
    (hp : ∀ ε > 0, ∃ δ > 0, ∀ a b : C.carrier,
      dist (f a) (f b) < δ → ∀ u, dist (p a b u) (f a) < ε) :
    Continuous (C.interpolate f p) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : (t : ℝ) ∈ C.carrier
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨η, hη, hsmall⟩ := C.exists_small_gap_bound f p hf hp hε
    obtain ⟨a, ha, hleft⟩ := C.exists_left_control f p ⟨t, ht⟩ hε hη (hsmall ⟨t, ht⟩)
    obtain ⟨b, hb, hright⟩ := C.exists_right_control f p ⟨t, ht⟩ hε hη (hsmall ⟨t, ht⟩)
    refine ⟨min a b, lt_min ha hb, ?_⟩
    intro s hs
    rw [C.interpolate_eq f p ht]
    rcases le_total (s : ℝ) (t : ℝ) with hst | hts
    · exact hleft s (hs.trans_le (min_le_left _ _)) hst
    · exact hright s (hs.trans_le (min_le_right _ _)) hts
  · exact C.continuousAt_interpolate_of_notMem f p ht

omit p in
/-- A closed-interval-subset map into a compact locally path connected target extends. -/
theorem exists_continuous_extension [CompactSpace X] [LocallyPathConnectedSpace X]
    [PathConnectedSpace X] (hf : Continuous f) :
    ∃ g : C(unitInterval, X), ∀ (t : unitInterval) (ht : (t : ℝ) ∈ C.carrier),
      g t = f ⟨t, ht⟩ := by
  obtain ⟨p, hp⟩ := exists_uniform_small_path_family (X := X)
  let q : ∀ a b : C.carrier, Path (f a) (f b) := fun a b ↦ p (f a) (f b)
  have hq : ∀ ε > 0, ∃ δ > 0, ∀ a b : C.carrier,
      dist (f a) (f b) < δ → ∀ u, dist (q a b u) (f a) < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hsmall⟩ := hp ε hε
    exact ⟨δ, hδ, fun a b hab ↦ hsmall (f a) (f b) hab⟩
  exact ⟨⟨C.interpolate f q, C.continuous_interpolate f q hf hq⟩,
    fun t ht ↦ C.interpolate_eq f q ht⟩

end TopologyByExample.Peano.IntervalClosedSet
