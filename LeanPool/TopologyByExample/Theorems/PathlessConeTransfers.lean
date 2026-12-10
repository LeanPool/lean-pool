/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.PathlessCone
public import LeanPool.TopologyByExample.Theorems.PathlessConeConnected
public import LeanPool.TopologyByExample.Theorems.PathlessConeRegular
public import LeanPool.TopologyByExample.Theorems.SeparationVariants
public import LeanPool.TopologyByExample.Theorems.CountablyMetacompactProducts
public import LeanPool.TopologyByExample.Theorems.Metacompactness
public import LeanPool.TopologyByExample.Theorems.HomeomorphInvariance
public import LeanPool.TopologyByExample.Operators.Product
public import Mathlib.Topology.Order.OrderClosed
import LeanPool.TopologyByExample.Theorems.Separation

/-!
# Additional transfer theorems for the pathless cone

This file collects closed-base reflections, separation transfers, local connectedness,
and countable metacompactness for `TopologyByExample.PathlessCone`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample.PathlessCone

variable {X : Type*} [TopologicalSpace X]

/-! ### Closed-base reflection transfers -/

/-- T₀ passes from the pathless cone to its base. -/
theorem t0Space_of [T0Space (PathlessCone X)] : T0Space X :=
  isEmbedding_base.t0Space

/-- T₁ passes from the pathless cone to its base. -/
theorem t1Space_of [T1Space (PathlessCone X)] : T1Space X :=
  isEmbedding_base.t1Space

/-- Hausdorffness passes from the pathless cone to its base. -/
theorem t2Space_of [T2Space (PathlessCone X)] : T2Space X :=
  isEmbedding_base.t2Space

/-- The Urysohn property passes from the pathless cone to its base. -/
theorem t25Space_of [T25Space (PathlessCone X)] : T25Space X :=
  isEmbedding_base.t25Space

/-- Functional Hausdorffness passes from the pathless cone to its base. -/
theorem functionallyHausdorffSpace_of [FunctionallyHausdorffSpace (PathlessCone X)] :
    FunctionallyHausdorffSpace X :=
  FunctionallyHausdorffSpace.of_injective_continuous isEmbedding_base.injective continuous_base

/-- Regularity passes from the pathless cone to its base. -/
theorem regularSpace_of [RegularSpace (PathlessCone X)] : RegularSpace X :=
  isEmbedding_base.isInducing.regularSpace

/-- Complete regularity passes from the pathless cone to its base. -/
theorem completelyRegularSpace_of [CompletelyRegularSpace (PathlessCone X)] :
    CompletelyRegularSpace X :=
  isEmbedding_base.isInducing.completelyRegularSpace

/-- Complete normality passes from the pathless cone to its base. -/
theorem completelyNormalSpace_of [CompletelyNormalSpace (PathlessCone X)] :
    CompletelyNormalSpace X :=
  isEmbedding_base.isInducing.completelyNormalSpace

/-- Perfect normality passes from the pathless cone to its base. -/
theorem perfectlyNormalSpace_of [PerfectlyNormalSpace (PathlessCone X)] :
    PerfectlyNormalSpace X :=
  isEmbedding_base.isInducing.perfectlyNormalSpace

/-! ### Forward separation transfers -/

/-- The apex is closed in the pathless cone regardless of the base's separation axioms. -/
theorem isClosed_singleton_apex : IsClosed ({apex} : Set (PathlessCone X)) := by
  have he : ({apex} : Set (PathlessCone X)) = height ⁻¹' {⊥} := by
    ext z
    cases z with
    | none =>
      change (none : PathlessCone X) = apex ↔ (⊥ : LexicographicHilbertCube) = ⊥
      simp [apex]
    | some p =>
      change (some p : PathlessCone X) = apex ↔ p.2.val = ⊥
      have hne : p.2.val ≠ ⊥ :=
        ne_of_gt (show (⊥ : LexicographicHilbertCube) < p.2.val from p.2.property)
      simp [apex, hne]
  rw [he]
  exact isClosed_singleton.preimage continuous_height

/-- The pathless cone preserves T₀. -/
theorem t0Space [T0Space X] : T0Space (PathlessCone X) := by
  refine ⟨fun z w hzw ↦ ?_⟩
  have hh : height z = height w := (hzw.map continuous_height).eq
  cases z with
  | none =>
    cases w with
    | none => rfl
    | some q =>
      have hq : (⊥ : LexicographicHilbertCube) < q.2.val := q.2.property
      exact False.elim (ne_of_lt hq hh)
  | some p =>
    cases w with
    | none =>
      have hp : (⊥ : LexicographicHilbertCube) < p.2.val := p.2.property
      exact False.elim (ne_of_gt hp hh)
    | some q =>
      have hinsep : Inseparable p q := by
        rw [inseparable_iff_forall_isOpen]
        intro U hU
        have h := hzw.mem_open_iff (isOpen_image_of hU)
        change of p ∈ of '' U ↔ of q ∈ of '' U at h
        simpa only [of_injective.mem_set_image] using h
      exact congrArg of hinsep.eq

/-- The pathless cone preserves T₁. -/
theorem t1Space [T1Space X] : T1Space (PathlessCone X) := by
  refine ⟨fun z ↦ ?_⟩
  cases z with
  | none => exact isClosed_singleton_apex
  | some p =>
    have hcl : IsClosed ({p} : Set (X × PathlessConeHeight)) := isClosed_singleton
    have hbd : ∀ q ∈ ({p} : Set (X × PathlessConeHeight)), p.2.val ≤ q.2.val := by
      rintro q rfl; exact le_rfl
    change IsClosed ({of p} : Set (PathlessCone X))
    simpa only [image_singleton] using
      isClosed_image_of hcl (show (⊥ : LexicographicHilbertCube) < p.2.val from p.2.property) hbd

/-- The pathless cone preserves regularity. -/
theorem regularSpace [RegularSpace X] : RegularSpace (PathlessCone X) := by
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro z U hU
  cases z with
  | none =>
    obtain ⟨ε, hε, hεU⟩ := exists_strip_subset hU
    obtain ⟨δ, hδ0, hδε⟩ := exists_between hε
    refine ⟨{u | height u ≤ δ}, ?_, isClosed_le continuous_height continuous_const, ?_⟩
    · exact mem_of_superset (strip_mem_nhds (X := X) hδ0) fun u (hu : height u < δ) ↦ le_of_lt hu
    · exact fun u hu ↦ hεU (lt_of_le_of_lt hu hδε)
  | some p =>
    have hpre : of ⁻¹' U ∈ 𝓝 p := (continuous_of.tendsto p).eventually hU
    obtain ⟨K, hKn, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset hpre
    have hp_pos : (⊥ : LexicographicHilbertCube) < p.2.val := p.2.property
    obtain ⟨δ, hδ0, hδp⟩ := exists_between hp_pos
    have hc : Continuous (fun q : X × PathlessConeHeight ↦ q.2.val) :=
      continuous_subtype_val.comp continuous_snd
    let H := K ∩ {q : X × PathlessConeHeight | δ ≤ q.2.val}
    have hHn : H ∈ 𝓝 p := inter_mem hKn
      (mem_of_superset ((isOpen_lt continuous_const hc).mem_nhds hδp)
        fun _ (hx : δ < _) ↦ le_of_lt hx)
    have hHc : IsClosed H := hKc.inter (isClosed_le continuous_const hc)
    refine ⟨of '' H, ?_, isClosed_image_of hHc hδ0 (fun _ h ↦ h.2), ?_⟩
    · change of '' H ∈ 𝓝 (of p)
      rw [← isOpenEmbedding_of.map_nhds_eq p]
      exact Filter.image_mem_map hHn
    · rintro _ ⟨q, hq, rfl⟩
      exact hKU hq.1

/-- The pathless cone preserves the Urysohn property. -/
theorem t25Space [T25Space X] : T25Space (PathlessCone X) := by
  refine t25Space_of_exists_nhds_disjoint_closure fun z w hzw ↦ ?_
  have sep_apex : ∀ p : X × PathlessConeHeight,
      ∃ U ∈ 𝓝 (apex : PathlessCone X), ∃ V ∈ 𝓝 (of p),
        Disjoint (closure U) (closure V) := by
    intro p
    have hp_pos : (⊥ : LexicographicHilbertCube) < p.2.val := p.2.property
    obtain ⟨a, ha0, hap⟩ := exists_between hp_pos
    obtain ⟨b, hab, hbp⟩ := exists_between hap
    refine ⟨{u | height u < a},
      (isOpen_lt continuous_height continuous_const).mem_nhds ha0,
      {u | b < height u},
      (isOpen_lt continuous_const continuous_height).mem_nhds hbp, ?_⟩
    have hclU : closure {u : PathlessCone X | height u < a} ⊆ {u | height u ≤ a} :=
      closure_minimal (fun u (hu : height u < a) ↦ le_of_lt hu)
        (isClosed_le continuous_height continuous_const)
    have hclV : closure {u : PathlessCone X | b < height u} ⊆ {u | b ≤ height u} :=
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
      have hmin : (⊥ : LexicographicHilbertCube) < min p.2.val q.2.val :=
        lt_min (show (⊥ : LexicographicHilbertCube) < p.2.val from p.2.property)
          (show (⊥ : LexicographicHilbertCube) < q.2.val from q.2.property)
      obtain ⟨δ, hδ0, hδmin⟩ := exists_between hmin
      have hc : Continuous (fun r : X × PathlessConeHeight ↦ r.2.val) :=
        continuous_subtype_val.comp continuous_snd
      let U' := U ∩ {r : X × PathlessConeHeight | δ < r.2.val}
      let V' := V ∩ {r : X × PathlessConeHeight | δ < r.2.val}
      have hU' : U' ∈ 𝓝 p := inter_mem hU
        ((isOpen_lt continuous_const hc).mem_nhds (lt_of_lt_of_le hδmin (min_le_left _ _)))
      have hV' : V' ∈ 𝓝 q := inter_mem hV
        ((isOpen_lt continuous_const hc).mem_nhds (lt_of_lt_of_le hδmin (min_le_right _ _)))
      let KU := closure U ∩ {r : X × PathlessConeHeight | δ ≤ r.2.val}
      let KV := closure V ∩ {r : X × PathlessConeHeight | δ ≤ r.2.val}
      have hKU_cl : IsClosed (of '' KU) :=
        isClosed_image_of (isClosed_closure.inter (isClosed_le continuous_const hc)) hδ0
          (fun _ h ↦ h.2)
      have hKV_cl : IsClosed (of '' KV) :=
        isClosed_image_of (isClosed_closure.inter (isClosed_le continuous_const hc)) hδ0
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

/-- The pathless cone preserves functional Hausdorffness. -/
theorem functionallyHausdorffSpace [FunctionallyHausdorffSpace X] :
    FunctionallyHausdorffSpace (PathlessCone X) := by
  rw [functionallyHausdorffSpace_iff_real]
  intro z w hzw
  by_cases hh : height z = height w
  · cases z with
    | none =>
      cases w with
      | none => exact False.elim (hzw rfl)
      | some q =>
        have hlt : (⊥ : LexicographicHilbertCube) < q.2.val := q.2.property
        exact False.elim (ne_of_lt hlt hh)
    | some p =>
      cases w with
      | none =>
        have hlt : (⊥ : LexicographicHilbertCube) < p.2.val := p.2.property
        exact False.elim (ne_of_gt hlt hh)
      | some q =>
        have hpx : p.1 ≠ q.1 := fun h ↦ hzw (congrArg of (Prod.ext h (Subtype.ext hh)))
        obtain ⟨φ, hφp, hφq⟩ := FunctionallyHausdorffSpace.exists_continuousMap p.1 q.1 hpx
        obtain ⟨a, ha, hap⟩ := exists_between
          (show (⊥ : LexicographicHilbertCube) < p.2.val from p.2.property)
        obtain ⟨g, hg, hg0, hg1⟩ := CompletelyRegularSpace.completely_regular
          p.2.val (Iic a) isClosed_Iic (not_le.mpr hap)
        let F : X × PathlessConeHeight → unitInterval := fun r ↦ max (φ r.1) (g r.2.val)
        have hF : Continuous F := (φ.continuous.comp continuous_fst).max
          (hg.comp (continuous_subtype_val.comp continuous_snd))
        have hF1 : ∀ r : X × PathlessConeHeight, r.2.val < a → F r = 1 := by
          intro r hr
          change max (φ r.1) (g r.2.val) = 1
          rw [hg1 hr.le]
          exact max_eq_right (unitInterval.le_one _)
        refine ⟨⟨fun u ↦ (extendOne F u : ℝ),
          continuous_subtype_val.comp (continuous_extendOne hF ha hF1)⟩, ?_⟩
        change (max (φ p.1) (g p.2.val) : unitInterval).val ≠
          (max (φ q.1) (g q.2.val) : unitInterval).val
        have hqp_h : q.2.val = p.2.val := hh.symm
        rw [hqp_h, hg0, hφp, hφq, max_self, max_eq_left zero_le_one]
        norm_num
  · obtain ⟨f, hf⟩ := functionallyHausdorffSpace_iff_real.mp
      (inferInstance : FunctionallyHausdorffSpace LexicographicHilbertCube) _ _ hh
    exact ⟨⟨f ∘ height, f.continuous.comp continuous_height⟩, hf⟩

/-! ### Local connectedness and countable metacompactness -/

/-- Every open strip `{z | height z < ε}` in the pathless cone is preconnected. -/
theorem isPreconnected_strip {ε : LexicographicHilbertCube} (hε : ⊥ < ε) :
    IsPreconnected {z : PathlessCone X | height z < ε} := by
  apply isPreconnected_of_forall apex
  intro z hz
  cases z with
  | none =>
    exact ⟨{apex}, singleton_subset_iff.mpr hε, mem_singleton _, mem_singleton _,
      isPreconnected_singleton⟩
  | some p =>
    refine ⟨radial p.1 '' Icc (⊥ : LexicographicHilbertCube) p.2.val, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      change height (radial p.1 s) < ε
      rw [height_radial]
      exact lt_of_le_of_lt hs.2 hz
    · exact ⟨⊥, ⟨le_rfl, bot_le⟩, radial_bot _⟩
    · exact ⟨p.2.val, ⟨bot_le, le_rfl⟩, dite_eq_left p.2.property⟩
    · exact isPreconnected_Icc.image _ (continuous_radial _).continuousOn

/-- Local connectedness passes to the pathless cone. -/
theorem locallyConnectedSpace [LocallyConnectedSpace X] :
    LocallyConnectedSpace (PathlessCone X) := by
  have : LocallyConnectedSpace PathlessConeHeight :=
    (isOpen_Ioi (a := (⊥ : LexicographicHilbertCube))).locallyConnectedSpace
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro z U hU
  cases z with
  | none =>
    obtain ⟨ε, hε, hs⟩ := exists_strip_subset hU
    exact ⟨{u | height u < ε}, strip_mem_nhds hε, isPreconnected_strip hε, hs⟩
  | some p =>
    have hp : of ⁻¹' U ∈ 𝓝 p := (continuous_of.tendsto p).eventually hU
    obtain ⟨V, hV, hc, hs⟩ :=
      locallyConnectedSpace_iff_connected_subsets.mp
        (inferInstance : LocallyConnectedSpace (X × PathlessConeHeight)) p _ hp
    refine ⟨of '' V, ?_, hc.image _ continuous_of.continuousOn, image_subset_iff.mpr hs⟩
    change of '' V ∈ 𝓝 (of p)
    rw [← isOpenEmbedding_of.map_nhds_eq p]
    exact Filter.image_mem_map hV

/-- Coinitial countable sequence in `LexicographicHilbertCube` converging to `⊥`. -/
private def coinitialSeq (n : ℕ) : LexicographicHilbertCube :=
  toLex fun k : ℕ ↦ if k = n then (1 : unitInterval) else 0

private theorem ofLex_bot_apply (k : ℕ) :
    (ofLex (⊥ : LexicographicHilbertCube)) k = 0 := rfl

private theorem bot_lt_coinitialSeq (n : ℕ) :
    (⊥ : LexicographicHilbertCube) < coinitialSeq n := by
  refine ⟨n, fun j hj ↦ ?_, ?_⟩
  · change (ofLex (⊥ : LexicographicHilbertCube)) j = (ofLex (coinitialSeq n)) j
    simp [ofLex_bot_apply, coinitialSeq, ne_of_lt hj]
  · change (ofLex (⊥ : LexicographicHilbertCube)) n < (ofLex (coinitialSeq n)) n
    simp only [ofLex_bot_apply, coinitialSeq, ofLex_toLex, ↓reduceIte]
    exact zero_lt_one

private theorem exists_coinitialSeq_lt {t : LexicographicHilbertCube} (ht : ⊥ < t) :
    ∃ n : ℕ, coinitialSeq n < t := by
  obtain ⟨k, hlt, hk⟩ := ht
  refine ⟨k + 1, k, fun j hj ↦ ?_, ?_⟩
  · change (ofLex (coinitialSeq (k + 1))) j = (ofLex t) j
    have h1 : (ofLex (⊥ : LexicographicHilbertCube)) j = (ofLex t) j := hlt j hj
    have h2 : j ≠ k + 1 := by omega
    simpa [coinitialSeq, ofLex_bot_apply, h2] using h1
  · change (ofLex (coinitialSeq (k + 1))) k < (ofLex t) k
    have hk1 : k ≠ k + 1 := by omega
    have hval : (ofLex (coinitialSeq (k + 1))) k = (ofLex (⊥ : LexicographicHilbertCube)) k := by
      simp [coinitialSeq, ofLex_bot_apply]
    rw [hval]
    exact hk

/-- Closed positive-height slab `X × [δ, ⊤]` embedded in the pathless cone. -/
private def slabMap (δ : LexicographicHilbertCube) (hδ : ⊥ < δ)
    (p : X × Ici δ) : PathlessCone X :=
  of (p.1, ⟨p.2.val, lt_of_lt_of_le hδ p.2.property⟩)

private theorem isEmbedding_slabMap (δ : LexicographicHilbertCube) (hδ : ⊥ < δ) :
    IsEmbedding (slabMap (X := X) δ hδ) := by
  have hsub : Ici δ ⊆ Ioi (⊥ : LexicographicHilbertCube) := fun _ ht ↦ lt_of_lt_of_le hδ ht
  exact isOpenEmbedding_of.isEmbedding.comp
    (IsEmbedding.id.prodMap (IsEmbedding.inclusion hsub))

omit [TopologicalSpace X] in
private theorem range_slabMap (δ : LexicographicHilbertCube) (hδ : ⊥ < δ) :
    range (slabMap (X := X) δ hδ) = {z | δ ≤ height z} := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩; exact p.2.property
  · intro hz
    cases z with
    | none => exact False.elim (hδ.not_ge hz)
    | some p => exact ⟨(p.1, ⟨p.2.val, hz⟩), rfl⟩

/-- Countable metacompactness passes to the pathless cone. -/
theorem countablyMetacompactSpace [CountablyMetacompactSpace X] :
    CountablyMetacompactSpace (PathlessCone X) := by
  let C : ℕ → Set (PathlessCone X)
    | 0 => {apex}
    | n + 1 => range (slabMap (X := X) (coinitialSeq n) (bot_lt_coinitialSeq n))
  apply countablyMetacompactSpace_of_countable_closed_cover C
  · intro n
    cases n with
    | zero => exact isClosed_singleton_apex
    | succ n =>
      dsimp only [C]
      rw [range_slabMap]
      exact isClosed_le continuous_const continuous_height
  · apply eq_univ_of_forall
    intro z
    cases z with
    | none => exact mem_iUnion.mpr ⟨0, rfl⟩
    | some p =>
      obtain ⟨n, hn⟩ := exists_coinitialSeq_lt
        (show (⊥ : LexicographicHilbertCube) < p.2.val from p.2.property)
      refine mem_iUnion.mpr ⟨n + 1, ?_⟩
      change of p ∈ range (slabMap (X := X) (coinitialSeq n) (bot_lt_coinitialSeq n))
      rw [range_slabMap]
      exact le_of_lt hn
  · intro n
    cases n with
    | zero =>
      change CountablyMetacompactSpace ({apex} : Set (PathlessCone X))
      infer_instance
    | succ n =>
      have : CompactSpace (Ici (coinitialSeq n)) :=
        isCompact_iff_compactSpace.mp isClosed_Ici.isCompact
      have : CountablyMetacompactSpace (X × Ici (coinitialSeq n)) :=
        countablyMetacompactSpace_prod_compact
      exact (TopologyByExample.Homeomorph.countablyMetacompactSpace_iff
        (isEmbedding_slabMap (X := X) (coinitialSeq n) (bot_lt_coinitialSeq n)).toHomeomorph).mp
        this

end TopologyByExample.PathlessCone
