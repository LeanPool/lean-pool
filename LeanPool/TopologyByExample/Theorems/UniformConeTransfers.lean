/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.UniformCone
public import LeanPool.TopologyByExample.Theorems.UniformConeLocalProperties
public import LeanPool.TopologyByExample.Theorems.UniformConeMetacompact
public import LeanPool.TopologyByExample.Theorems.ArcTransfers
public import LeanPool.TopologyByExample.Theorems.ArcPathTools
public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.SeparationVariants
public import LeanPool.TopologyByExample.Theorems.Metacompactness
public import LeanPool.TopologyByExample.Operators.Product
public import Mathlib.Topology.Separation.CompletelyRegular
import LeanPool.TopologyByExample.Theorems.Separation

/-!
# Additional transfer theorems for the uniform-height cone

This file collects separation, local-connectedness, arc-connectedness, and
closed-base reflection transfers for `TopologyByExample.UniformCone`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample.UniformCone

variable {X : Type*} [TopologicalSpace X]

/-! ### Closed-base reflection transfers -/

/-- T₀ passes from the uniform-height cone to its base. -/
theorem t0Space_of [T0Space (UniformCone X)] : T0Space X :=
  isEmbedding_base.t0Space

/-- T₁ passes from the uniform-height cone to its base. -/
theorem t1Space_of [T1Space (UniformCone X)] : T1Space X :=
  isEmbedding_base.t1Space

/-- Hausdorffness passes from the uniform-height cone to its base. -/
theorem t2Space_of [T2Space (UniformCone X)] : T2Space X :=
  isEmbedding_base.t2Space

/-- The Urysohn property passes from the uniform-height cone to its base. -/
theorem t25Space_of [T25Space (UniformCone X)] : T25Space X :=
  isEmbedding_base.t25Space

/-- Functional Hausdorffness passes from the uniform-height cone to its base. -/
theorem functionallyHausdorffSpace_of [FunctionallyHausdorffSpace (UniformCone X)] :
    FunctionallyHausdorffSpace X :=
  FunctionallyHausdorffSpace.of_injective_continuous isEmbedding_base.injective continuous_base

/-- Regularity passes from the uniform-height cone to its base. -/
theorem regularSpace_of [RegularSpace (UniformCone X)] : RegularSpace X :=
  isEmbedding_base.isInducing.regularSpace

/-- Complete regularity passes from the uniform-height cone to its base. -/
theorem completelyRegularSpace_of [CompletelyRegularSpace (UniformCone X)] :
    CompletelyRegularSpace X :=
  isEmbedding_base.isInducing.completelyRegularSpace

/-- Normality passes from the uniform-height cone to its closed base. -/
theorem normalSpace_of [NormalSpace (UniformCone X)] : NormalSpace X :=
  isClosedEmbedding_base.normalSpace

/-- Complete normality passes from the uniform-height cone to its base. -/
theorem completelyNormalSpace_of [CompletelyNormalSpace (UniformCone X)] :
    CompletelyNormalSpace X :=
  isEmbedding_base.isInducing.completelyNormalSpace

/-- Perfect normality passes from the uniform-height cone to its base. -/
theorem perfectlyNormalSpace_of [PerfectlyNormalSpace (UniformCone X)] :
    PerfectlyNormalSpace X :=
  isEmbedding_base.isInducing.perfectlyNormalSpace

/-- Countable metacompactness passes from the uniform-height cone to its closed base. -/
theorem countablyMetacompactSpace_of [CountablyMetacompactSpace (UniformCone X)] :
    CountablyMetacompactSpace X :=
  isClosedEmbedding_base.countablyMetacompactSpace

/-! ### Forward separation transfers -/

/-- The uniform-height cone preserves T₀. -/
theorem t0Space [T0Space X] : T0Space (UniformCone X) := by
  refine ⟨fun z w hzw ↦ ?_⟩
  have hh : height z = height w := (hzw.map continuous_height).eq
  cases z with
  | none =>
    cases w with
    | none => rfl
    | some q => exact False.elim (ne_of_lt q.2.property.1 hh)
  | some p =>
    cases w with
    | none => exact False.elim (ne_of_gt p.2.property.1 hh)
    | some q =>
      have hinsep : Inseparable p q := by
        rw [inseparable_iff_forall_isOpen]
        intro U hU
        have h := hzw.mem_open_iff (isOpen_image_of hU)
        change of p ∈ of '' U ↔ of q ∈ of '' U at h
        simpa only [of_injective.mem_set_image] using h
      exact congrArg of hinsep.eq

/-- The uniform-height cone preserves T₁. -/
theorem t1Space [T1Space X] : T1Space (UniformCone X) := by
  refine ⟨fun z ↦ ?_⟩
  cases z with
  | none => exact isClosed_singleton_apex
  | some p =>
    have hcl : IsClosed ({p} : Set (X × ConeHeight)) := isClosed_singleton
    have hbd : ∀ q ∈ ({p} : Set (X × ConeHeight)), p.2.val ≤ q.2.val := by
      rintro q rfl; exact le_rfl
    change IsClosed ({of p} : Set (UniformCone X))
    simpa only [image_singleton] using isClosed_image_of hcl p.2.property.1 hbd

/-- Extend a cylinder function that is constantly `1` below height `ε` by `1` at the apex. -/
private def extendOne (f : X × ConeHeight → unitInterval) : UniformCone X → unitInterval
  | none => 1
  | some p => f p

private theorem continuous_extendOne {f : X × ConeHeight → unitInterval} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) (he : ∀ p : X × ConeHeight, p.2.val < ε → f p = 1) :
    Continuous (extendOne f) := by
  rw [continuous_def]
  intro U hU
  apply (isOpen_iff _).mpr
  refine ⟨hU.preimage hf, fun ha ↦ ⟨ε, hε, fun p hp ↦ ?_⟩⟩
  change f p ∈ U
  rw [he p hp]
  exact ha

/-- The uniform-height cone preserves complete regularity. -/
theorem completelyRegularSpace [CompletelyRegularSpace X] :
    CompletelyRegularSpace (UniformCone X) := by
  rw [completelyRegularSpace_iff_isOpen]
  intro z U hU hz
  cases z with
  | none =>
    obtain ⟨ε, hε, hεU⟩ := exists_strip_subset (hU.mem_nhds hz)
    let g : ℝ → unitInterval := fun t ↦
      ⟨max 0 (min 1 (t / ε)), le_max_left _ _,
        max_le zero_le_one (min_le_left _ _)⟩
    have hg : Continuous g :=
      (continuous_const.max (continuous_const.min (continuous_id.div_const ε))).subtype_mk _
    refine ⟨g ∘ height, hg.comp continuous_height, ?_, ?_⟩
    · apply Subtype.ext
      change max (0 : ℝ) (min 1 (0 / ε)) = 0
      simp
    · intro w hwU
      have hge : ε ≤ height w := le_of_not_gt fun h ↦ hwU (hεU h)
      apply Subtype.ext
      change max (0 : ℝ) (min 1 (height w / ε)) = 1
      have h1 : 1 ≤ height w / ε := (one_le_div hε).mpr hge
      rw [min_eq_left h1, max_eq_right zero_le_one]
  | some p =>
    obtain ⟨f, hf, hf0, hf1⟩ := CompletelyRegularSpace.completely_regular_isOpen
      p (of ⁻¹' U) ((isOpen_iff U).mp hU).1 hz
    let a : ℝ := p.2.val / 2
    have ha : 0 < a := half_pos p.2.property.1
    have hap : a < p.2.val := half_lt_self p.2.property.1
    let g : ℝ → unitInterval := fun t ↦
      ⟨max 0 (min 1 ((p.2.val - t) / (p.2.val - a))), le_max_left _ _,
        max_le zero_le_one (min_le_left _ _)⟩
    have hg : Continuous g :=
      (continuous_const.max (continuous_const.min
        ((continuous_const.sub continuous_id).div_const (p.2.val - a)))).subtype_mk _
    have hg0 : g p.2.val = 0 := by
      apply Subtype.ext
      change max (0 : ℝ) (min 1 ((p.2.val - p.2.val) / (p.2.val - a))) = 0
      simp
    have hg1 : ∀ t : ℝ, t ≤ a → g t = 1 := by
      intro t ht
      apply Subtype.ext
      change max (0 : ℝ) (min 1 ((p.2.val - t) / (p.2.val - a))) = 1
      have hpos : 0 < p.2.val - a := sub_pos.mpr hap
      have h1 : 1 ≤ (p.2.val - t) / (p.2.val - a) := (one_le_div hpos).mpr (by linarith)
      rw [min_eq_left h1, max_eq_right zero_le_one]
    let F : X × ConeHeight → unitInterval := fun q ↦ max (f q) (g q.2.val)
    have hF : Continuous F := hf.max (hg.comp (continuous_subtype_val.comp continuous_snd))
    have hF1 : ∀ q : X × ConeHeight, q.2.val < a → F q = 1 := by
      intro q hq
      change max (f q) (g q.2.val) = 1
      rw [hg1 q.2.val hq.le]
      exact max_eq_right (unitInterval.le_one _)
    refine ⟨extendOne F, continuous_extendOne hF ha hF1, ?_, ?_⟩
    · change max (f p) (g p.2.val) = 0
      rw [hf0, hg0, max_self]
    · intro w hwU
      cases w with
      | none => rfl
      | some q =>
        change max (f q) (g q.2.val) = 1
        rw [hf1 hwU]
        exact max_eq_left (unitInterval.le_one _)

/-- The uniform-height cone preserves the Urysohn property. -/
theorem t25Space [T25Space X] : T25Space (UniformCone X) := by
  refine t25Space_of_exists_nhds_disjoint_closure fun z w hzw ↦ ?_
  have sep_apex : ∀ p : X × ConeHeight,
      ∃ U ∈ 𝓝 (apex : UniformCone X), ∃ V ∈ 𝓝 (of p),
        Disjoint (closure U) (closure V) := by
    intro p
    let a := p.2.val / 3
    let b := 2 * p.2.val / 3
    have ha : 0 < a := by dsimp [a]; linarith [p.2.property.1]
    have hab : a < b := by dsimp [a, b]; linarith [p.2.property.1]
    have hbp : b < p.2.val := by dsimp [b]; linarith [p.2.property.1]
    refine ⟨{u | height u < a},
      (isOpen_lt continuous_height continuous_const).mem_nhds ha,
      {u | b < height u},
      (isOpen_lt continuous_const continuous_height).mem_nhds hbp, ?_⟩
    have hclU : closure {u : UniformCone X | height u < a} ⊆ {u | height u ≤ a} :=
      closure_minimal (fun u (hu : height u < a) ↦ le_of_lt hu)
        (isClosed_le continuous_height continuous_const)
    have hclV : closure {u : UniformCone X | b < height u} ⊆ {u | b ≤ height u} :=
      closure_minimal (fun u (hu : b < height u) ↦ le_of_lt hu)
        (isClosed_le continuous_const continuous_height)
    exact disjoint_left.mpr fun u hu hv ↦ by
      have h1 : height u ≤ a := hclU hu
      have h2 : b ≤ height u := hclV hv
      exact not_lt.mpr (h2.trans h1) hab
  cases z with
  | none =>
    cases w with
    | none => exact False.elim (hzw rfl)
    | some q => exact sep_apex q
  | some p =>
    cases w with
    | none =>
      obtain ⟨U, hU, V, hV, hd⟩ := sep_apex p
      exact ⟨V, hV, U, hU, hd.symm⟩
    | some q =>
      have hpq : p ≠ q := fun h ↦ hzw (congrArg of h)
      obtain ⟨U, hU, V, hV, hd⟩ := exists_nhds_disjoint_closure hpq
      let δ := min p.2.val q.2.val / 2
      have hδ : 0 < δ := half_pos (lt_min p.2.property.1 q.2.property.1)
      have hc : Continuous (fun r : X × ConeHeight ↦ r.2.val) :=
        continuous_subtype_val.comp continuous_snd
      let U' := U ∩ {r : X × ConeHeight | δ < r.2.val}
      let V' := V ∩ {r : X × ConeHeight | δ < r.2.val}
      have hU' : U' ∈ 𝓝 p := inter_mem hU
        ((isOpen_lt continuous_const hc).mem_nhds
          (by dsimp [δ]; linarith [min_le_left p.2.val q.2.val, p.2.property.1]))
      have hV' : V' ∈ 𝓝 q := inter_mem hV
        ((isOpen_lt continuous_const hc).mem_nhds
          (by dsimp [δ]; linarith [min_le_right p.2.val q.2.val, q.2.property.1]))
      let KU := closure U ∩ {r : X × ConeHeight | δ ≤ r.2.val}
      let KV := closure V ∩ {r : X × ConeHeight | δ ≤ r.2.val}
      have hKU_cl : IsClosed (of '' KU) :=
        isClosed_image_of (isClosed_closure.inter (isClosed_le continuous_const hc)) hδ
          (fun _ h ↦ h.2)
      have hKV_cl : IsClosed (of '' KV) :=
        isClosed_image_of (isClosed_closure.inter (isClosed_le continuous_const hc)) hδ
          (fun _ h ↦ h.2)
      have hU'_sub : of '' U' ⊆ of '' KU :=
        image_mono fun r hr ↦ ⟨subset_closure hr.1, le_of_lt (show δ < r.2.val from hr.2)⟩
      have hV'_sub : of '' V' ⊆ of '' KV :=
        image_mono fun r hr ↦ ⟨subset_closure hr.1, le_of_lt (show δ < r.2.val from hr.2)⟩
      refine ⟨of '' U', isOpenEmbedding_of.isOpenMap.image_mem_nhds hU',
        of '' V', isOpenEmbedding_of.isOpenMap.image_mem_nhds hV', ?_⟩
      refine Disjoint.mono (closure_minimal hU'_sub hKU_cl) (closure_minimal hV'_sub hKV_cl) ?_
      rw [disjoint_left]
      rintro _ ⟨r, hr, rfl⟩ ⟨s, hs, hsr⟩
      have hrs : r = s := of_injective hsr.symm
      subst hrs
      exact disjoint_left.mp hd hr.1 hs.1

/-- The uniform-height cone preserves functional Hausdorffness. -/
theorem functionallyHausdorffSpace [FunctionallyHausdorffSpace X] :
    FunctionallyHausdorffSpace (UniformCone X) := by
  rw [functionallyHausdorffSpace_iff_real]
  intro z w hzw
  by_cases hh : height z = height w
  · cases z with
    | none =>
      cases w with
      | none => exact False.elim (hzw rfl)
      | some q => exact False.elim (ne_of_lt q.2.property.1 hh)
    | some p =>
      cases w with
      | none => exact False.elim (ne_of_gt p.2.property.1 hh)
      | some q =>
        have hpx : p.1 ≠ q.1 := fun h ↦ hzw (congrArg of (Prod.ext h (Subtype.ext hh)))
        obtain ⟨φ, hφp, hφq⟩ := FunctionallyHausdorffSpace.exists_continuousMap p.1 q.1 hpx
        let a : ℝ := p.2.val / 2
        have ha : 0 < a := half_pos p.2.property.1
        have hap : a < p.2.val := half_lt_self p.2.property.1
        let g : ℝ → unitInterval := fun t ↦
          ⟨max 0 (min 1 ((p.2.val - t) / (p.2.val - a))), le_max_left _ _,
            max_le zero_le_one (min_le_left _ _)⟩
        have hg : Continuous g :=
          (continuous_const.max (continuous_const.min
            ((continuous_const.sub continuous_id).div_const (p.2.val - a)))).subtype_mk _
        have hg0 : g p.2.val = 0 := by
          apply Subtype.ext
          change max (0 : ℝ) (min 1 ((p.2.val - p.2.val) / (p.2.val - a))) = 0
          simp
        have hg1 : ∀ t : ℝ, t ≤ a → g t = 1 := by
          intro t ht
          apply Subtype.ext
          change max (0 : ℝ) (min 1 ((p.2.val - t) / (p.2.val - a))) = 1
          have hpos : 0 < p.2.val - a := sub_pos.mpr hap
          have h1 : 1 ≤ (p.2.val - t) / (p.2.val - a) := (one_le_div hpos).mpr (by linarith)
          rw [min_eq_left h1, max_eq_right zero_le_one]
        let F : X × ConeHeight → unitInterval := fun r ↦ max (φ r.1) (g r.2.val)
        have hF : Continuous F := (φ.continuous.comp continuous_fst).max
          (hg.comp (continuous_subtype_val.comp continuous_snd))
        have hF1 : ∀ r : X × ConeHeight, r.2.val < a → F r = 1 := by
          intro r hr
          change max (φ r.1) (g r.2.val) = 1
          rw [hg1 r.2.val hr.le]
          exact max_eq_right (unitInterval.le_one _)
        refine ⟨⟨fun u ↦ (extendOne F u : ℝ),
          continuous_subtype_val.comp (continuous_extendOne hF ha hF1)⟩, ?_⟩
        change (max (φ p.1) (g p.2.val) : unitInterval).val ≠
          (max (φ q.1) (g q.2.val) : unitInterval).val
        have hqp_h : q.2.val = p.2.val := hh.symm
        rw [hqp_h, hg0, hφp, hφq, max_self, max_eq_left zero_le_one]
        norm_num
  · exact ⟨⟨height, continuous_height⟩, hh⟩

/-! ### Unconditional arc connectedness and local path/arc connectedness -/

/-- Rescaled radial segment from `apex` to `of p`. -/
private def radialTo (p : X × ConeHeight) : Path apex (of p) where
  toFun t := radial p.1 ⟨t.val * p.2.val, mul_nonneg t.property.1 p.2.property.1.le,
    (mul_le_mul_of_nonneg_right t.property.2 p.2.property.1.le).trans
      ((one_mul _).le.trans p.2.property.2)⟩
  continuous_toFun := (continuous_radial p.1).comp
    ((continuous_subtype_val.mul continuous_const).subtype_mk _)
  source' := by simp [radial]
  target' := by simp [radial, p.2.property.1]

private theorem radialTo_injective (p : X × ConeHeight) :
    Function.Injective (radialTo p) := by
  intro s t h
  have hh := congrArg height h
  simp only [radialTo, Path.coe_mk_mk, height_radial] at hh
  exact Subtype.ext (mul_right_cancel₀ (ne_of_gt p.2.property.1) hh)

private theorem height_radialTo (p : X × ConeHeight) (t : unitInterval) :
    height (radialTo p t) = t.val * p.2.val := by
  simp [radialTo]

/-- Any two distinct points of a uniform-height cone are joined by an injective path whose
height never exceeds the maximum of their heights. -/
theorem exists_injective_path_height_le (z w : UniformCone X) (hzw : z ≠ w) :
    ∃ γ : Path z w, Function.Injective γ ∧ ∀ t, height (γ t) ≤ max (height z) (height w) := by
  cases z with
  | none =>
    cases w with
    | none => exact False.elim (hzw rfl)
    | some q =>
      refine ⟨radialTo q, radialTo_injective q, fun t ↦ ?_⟩
      change height (radialTo q t) ≤ max (height (apex : UniformCone X)) (height (of q))
      rw [height_radialTo]
      calc t.val * q.2.val ≤ 1 * q.2.val :=
            mul_le_mul_of_nonneg_right t.property.2 q.2.property.1.le
        _ = q.2.val := one_mul _
        _ ≤ max (height (apex : UniformCone X)) (height (of q)) := le_max_right _ _
  | some p =>
    cases w with
    | none =>
      refine ⟨(radialTo p).symm, (radialTo_injective p).comp unitInterval.symm_bijective.injective,
        fun t ↦ ?_⟩
      change height (radialTo p (unitInterval.symm t)) ≤
        max (height (of p)) (height (apex : UniformCone X))
      rw [height_radialTo]
      calc (unitInterval.symm t).val * p.2.val ≤ 1 * p.2.val :=
            mul_le_mul_of_nonneg_right (unitInterval.symm t).property.2 p.2.property.1.le
        _ = p.2.val := one_mul _
        _ ≤ max (height (of p)) (height (apex : UniformCone X)) := le_max_left _ _
    | some q =>
      by_cases hpx : p.1 = q.1
      · have hne_h : p.2.val ≠ q.2.val := fun hh ↦
          hzw (congrArg of (Prod.ext hpx (Subtype.ext hh)))
        let γ : Path (of p) (of q) :=
          { toFun := fun t ↦ radial p.1
              ⟨(1 - t.val) * p.2.val + t.val * q.2.val,
                add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) p.2.property.1.le)
                  (mul_nonneg t.property.1 q.2.property.1.le),
                by nlinarith [t.property.1, t.property.2, p.2.property.2, q.2.property.2]⟩
            continuous_toFun := (continuous_radial p.1).comp
              ((((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                (continuous_subtype_val.mul continuous_const)).subtype_mk _)
            source' := by simp [radial, p.2.property.1]
            target' := by simp [radial, q.2.property.1, hpx] }
        refine ⟨γ, ?_, ?_⟩
        · intro s t hst
          have hh : (1 - s.val) * p.2.val + s.val * q.2.val =
              (1 - t.val) * p.2.val + t.val * q.2.val := by
            have h := congrArg height hst
            change height (radial p.1 _) = height (radial p.1 _) at h
            simpa only [height_radial] using h
          have hlin : (t.val - s.val) * (q.2.val - p.2.val) = 0 := by linarith
          have hts : t.val - s.val = 0 :=
            (mul_eq_zero.mp hlin).resolve_right (sub_ne_zero.mpr (Ne.symm hne_h))
          exact Subtype.ext (sub_eq_zero.mp hts).symm
        · intro t
          change height (radial p.1 _) ≤ max (height (of p)) (height (of q))
          rw [height_radial, height_of, height_of]
          have h1 : (1 - t.val) * p.2.val + t.val * q.2.val ≤
              (1 - t.val) * max p.2.val q.2.val + t.val * max p.2.val q.2.val := by
            gcongr
            · exact sub_nonneg.mpr t.property.2
            · exact le_max_left _ _
            · exact t.property.1
            · exact le_max_right _ _
          linarith
      · let a := (radialTo p).symm
        let b := radialTo q
        have ha : Function.Injective a :=
          (radialTo_injective p).comp unitInterval.symm_bijective.injective
        have hb : Function.Injective b := radialTo_injective q
        refine ⟨a.trans b, injective_path_trans a b ha hb ?_, ?_⟩
        · intro s t hst
          by_cases hs : s = 1
          · subst hs
            have hbt : b t = apex := hst.symm.trans a.target
            exact ⟨rfl, hb (hbt.trans b.source.symm)⟩
          · by_cases ht : t = 0
            · subst ht
              have has : a s = apex := hst.trans b.source
              exact ⟨ha (has.trans a.target.symm), rfl⟩
            · have hspos : 0 < (unitInterval.symm s).val * p.2.val := by
                have h1 : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (fun h ↦ hs (Subtype.ext h))
                exact mul_pos (sub_pos.mpr h1) p.2.property.1
              have htpos : 0 < t.val * q.2.val :=
                mul_pos (lt_of_le_of_ne t.property.1 (fun h ↦ ht (Subtype.ext h.symm)))
                  q.2.property.1
              change radial p.1 _ = radial q.1 _ at hst
              simp only [radial, dite_eq_left hspos, dite_eq_left htpos] at hst
              exact False.elim (hpx (Prod.mk.inj (of_injective hst)).1)
        · intro t
          change height (a.trans b t) ≤ max (height (of p)) (height (of q))
          rw [Path.trans_apply]
          split_ifs with h
          · change height (radialTo p _) ≤ _
            rw [height_radialTo]
            calc _ ≤ 1 * p.2.val := mul_le_mul_of_nonneg_right
                    (unitInterval.le_one _) p.2.property.1.le
              _ = p.2.val := one_mul _
              _ ≤ max (height (of p)) (height (of q)) := le_max_left _ _
          · change height (radialTo q _) ≤ _
            rw [height_radialTo]
            calc _ ≤ 1 * q.2.val := mul_le_mul_of_nonneg_right
                    (unitInterval.le_one _) q.2.property.1.le
              _ = q.2.val := one_mul _
              _ ≤ max (height (of p)) (height (of q)) := le_max_right _ _

/-- The uniform-height cone over any space is arc connected. -/
theorem arcConnectedSpace_any : ArcConnectedSpace (UniformCone X) :=
  ⟨fun z w hzw ↦ let ⟨γ, hγ, _⟩ := exists_injective_path_height_le z w hzw; ⟨γ, hγ⟩⟩

/-- Every open strip `{z | height z < ε}` is arc connected. -/
theorem arcConnectedSpace_strip {ε : ℝ} :
    ArcConnectedSpace {z : UniformCone X | height z < ε} := by
  refine ⟨fun ⟨z, hz⟩ ⟨w, hw⟩ hzw ↦ ?_⟩
  have hne : z ≠ w := fun h ↦ hzw (Subtype.ext h)
  obtain ⟨γ, hγ, hle⟩ := exists_injective_path_height_le z w hne
  refine ⟨⟨⟨fun t ↦ ⟨γ t, lt_of_le_of_lt (hle t) (max_lt hz hw)⟩,
      γ.continuous.subtype_mk _⟩, Subtype.ext γ.source, Subtype.ext γ.target⟩, ?_⟩
  intro s t hst
  exact hγ (congrArg Subtype.val hst)

/-- Local path connectedness passes to the uniform-height cone. -/
theorem locallyPathConnectedSpace [LocallyPathConnectedSpace X] :
    LocallyPathConnectedSpace (UniformCone X) := by
  have : LocallyPathConnectedSpace ConeHeight :=
    (convex_Ioc (0 : ℝ) 1).locallyPathConnectedSpace
  constructor
  intro z
  rw [hasBasis_self]
  intro U hU
  obtain ⟨W, hWU, hWo, hzW⟩ := mem_nhds_iff.mp hU
  cases z with
  | none =>
    obtain ⟨ε, hε, hstrip⟩ := exists_strip_subset (hWo.mem_nhds hzW)
    have hArc : ArcConnectedSpace {u : UniformCone X | height u < ε} := arcConnectedSpace_strip
    have : PathConnectedSpace {u : UniformCone X | height u < ε} := by
      have : Nonempty {u : UniformCone X | height u < ε} := ⟨⟨apex, hε⟩⟩
      exact PathPreconnectedSpace.pathConnectedSpace
    exact ⟨{u | height u < ε}, strip_mem_nhds hε,
      isPathConnected_iff_pathConnectedSpace.mpr this, hstrip.trans hWU⟩
  | some p =>
    have hp : of ⁻¹' W ∈ 𝓝 p := ((isOpen_iff W).mp hWo).1.mem_nhds hzW
    obtain ⟨V, hVn, hVpc, hVW⟩ :=
      (hasBasis_self.mp (LocallyPathConnectedSpace.path_connected_basis p)) (of ⁻¹' W) hp
    exact ⟨of '' V, isOpenEmbedding_of.isOpenMap.image_mem_nhds hVn,
      hVpc.image continuous_of, (image_subset_iff.mpr hVW).trans hWU⟩

/-- Local arc connectedness passes to the uniform-height cone. -/
theorem locallyArcConnectedSpace [LocallyArcConnectedSpace X] :
    LocallyArcConnectedSpace (UniformCone X) := by
  have : LocallyArcConnectedSpace ConeHeight := by
    refine ⟨fun t U hU ht ↦ ?_⟩
    obtain ⟨W, hWo, hWU⟩ := isOpen_induced_iff.mp hU
    have htW : t.val ∈ W := by rwa [← hWU] at ht
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hWo t.val htW
    let V : Set ConeHeight := {s | s.val ∈ Ioo (t.val - δ) (t.val + δ)}
    have hVo : IsOpen V := isOpen_Ioo.preimage continuous_subtype_val
    have htV : t ∈ V := ⟨by linarith, by linarith⟩
    have hVU : V ⊆ U := by
      intro s hs
      rw [← hWU]
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hVarc : ArcConnectedSpace V := by
      have : PathPreconnectedSpace V := by
        refine ⟨fun a b ↦ ?_⟩
        have hpos : ∀ u : unitInterval, 0 < (1 - u.val) * a.val.val + u.val * b.val.val := by
          intro u
          by_cases hu : u.val = 0
          · simpa [hu] using a.val.property.1
          · have hu_pos : 0 < u.val := lt_of_le_of_ne u.property.1 (Ne.symm hu)
            exact add_pos_of_nonneg_of_pos
              (mul_nonneg (sub_nonneg.mpr u.property.2) a.val.property.1.le)
              (mul_pos hu_pos b.val.property.1)
        have hle1 : ∀ u : unitInterval, (1 - u.val) * a.val.val + u.val * b.val.val ≤ 1 := by
          intro u
          nlinarith [u.property.1, u.property.2, a.val.property.2, b.val.property.2]
        have hlo : ∀ u : unitInterval, t.val - δ < (1 - u.val) * a.val.val + u.val * b.val.val := by
          intro u
          have ha : t.val - δ < a.val.val := a.property.1
          have hb : t.val - δ < b.val.val := b.property.1
          have hmin : t.val - δ < min a.val.val b.val.val := lt_min ha hb
          have hge : min a.val.val b.val.val ≤ (1 - u.val) * a.val.val + u.val * b.val.val := by
            have := mul_le_mul_of_nonneg_left (min_le_left a.val.val b.val.val)
              (sub_nonneg.mpr u.property.2)
            have := mul_le_mul_of_nonneg_left (min_le_right a.val.val b.val.val) u.property.1
            linarith
          exact lt_of_lt_of_le hmin hge
        have hhi : ∀ u : unitInterval, (1 - u.val) * a.val.val + u.val * b.val.val < t.val + δ := by
          intro u
          have ha : a.val.val < t.val + δ := a.property.2
          have hb : b.val.val < t.val + δ := b.property.2
          have hmax : max a.val.val b.val.val < t.val + δ := max_lt ha hb
          have hle : (1 - u.val) * a.val.val + u.val * b.val.val ≤ max a.val.val b.val.val := by
            have := mul_le_mul_of_nonneg_left (le_max_left a.val.val b.val.val)
              (sub_nonneg.mpr u.property.2)
            have := mul_le_mul_of_nonneg_left (le_max_right a.val.val b.val.val) u.property.1
            linarith
          exact lt_of_le_of_lt hle hmax
        refine ⟨⟨⟨fun u ↦ ⟨⟨(1 - u.val) * a.val.val + u.val * b.val.val,
            ⟨hpos u, hle1 u⟩⟩, ⟨hlo u, hhi u⟩⟩,
          ((((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)).subtype_mk _).subtype_mk _⟩,
          by ext; simp, by ext; simp⟩⟩
      exact arcConnectedSpace_of_t2_pathPreconnected
    exact ⟨V, hVo, htV, hVU, hVarc⟩
  refine ⟨fun z U hU hz ↦ ?_⟩
  cases z with
  | none =>
    obtain ⟨ε, hε, hstrip⟩ := exists_strip_subset (hU.mem_nhds hz)
    exact ⟨{u | height u < ε}, isOpen_lt continuous_height continuous_const, hε, hstrip,
      arcConnectedSpace_strip⟩
  | some p =>
    obtain ⟨V, hVo, hpV, hVU, hVarc⟩ :=
      LocallyArcConnectedSpace.exists_open p (of ⁻¹' U) ((isOpen_iff U).mp hU).1 hz
    refine ⟨of '' V, isOpen_image_of hVo, mem_image_of_mem of hpV,
      image_subset_iff.mpr hVU, ?_⟩
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ ?_⟩
    obtain ⟨pa, hpa, rfl⟩ := ha
    obtain ⟨pb, hpb, rfl⟩ := hb
    have hne : (⟨pa, hpa⟩ : V) ≠ ⟨pb, hpb⟩ := fun h ↦
      hab (Subtype.ext (congrArg (fun x : V ↦ of x.val) h))
    obtain ⟨γ, hγ⟩ := hVarc.exists_injective_path ⟨pa, hpa⟩ ⟨pb, hpb⟩ hne
    refine ⟨⟨⟨fun t ↦ ⟨of (γ t).val, mem_image_of_mem of (γ t).property⟩,
        (continuous_of.comp continuous_subtype_val).comp γ.continuous |>.subtype_mk _⟩,
      Subtype.ext (congrArg (fun x : V ↦ of x.val) γ.source),
      Subtype.ext (congrArg (fun x : V ↦ of x.val) γ.target)⟩, ?_⟩
    intro s t hst
    exact hγ (Subtype.ext (of_injective (congrArg Subtype.val hst)))

/-- The uniform-height cone over a nonempty space is not biconnected. -/
theorem not_biconnectedSpace [Nonempty X] : ¬BiconnectedSpace (UniformCone X) := by
  intro hb
  obtain ⟨x⟩ := ‹Nonempty X›
  let c₁ : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let c₂ : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  let A : Set (UniformCone X) := radial x '' Icc (0 : unitInterval) c₁
  let B : Set (UniformCone X) := radial x '' Icc c₂ (1 : unitInterval)
  have hAc : IsPreconnected A := isPreconnected_Icc.image _ (continuous_radial x).continuousOn
  have hBc : IsPreconnected B := isPreconnected_Icc.image _ (continuous_radial x).continuousOn
  have hdis : Disjoint A B := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    have hh := congrArg height hst
    simp only [height_radial] at hh
    have hs1 : (s : ℝ) ≤ 1 / 3 := hs.2
    have ht1 : (2 / 3 : ℝ) ≤ t := ht.1
    linarith
  rcases BiconnectedSpace.subsingleton_or_subsingleton hAc hBc hdis with hA | hB
  · have h0 : (0 : unitInterval) ≤ c₁ := by change (0 : ℝ) ≤ 1 / 3; norm_num
    have h1 := congrArg height (hA ⟨0, ⟨le_rfl, h0⟩, rfl⟩ ⟨c₁, ⟨h0, le_rfl⟩, rfl⟩)
    simp only [height_radial] at h1
    change (0 : ℝ) = 1 / 3 at h1
    norm_num at h1
  · have h2 : c₂ ≤ (1 : unitInterval) := by change (2 / 3 : ℝ) ≤ 1; norm_num
    have h3 := congrArg height (hB ⟨c₂, ⟨le_rfl, h2⟩, rfl⟩ ⟨1, ⟨h2, le_rfl⟩, rfl⟩)
    simp only [height_radial] at h3
    change (2 / 3 : ℝ) = 1 at h3
    norm_num at h3

end TopologyByExample.UniformCone
