/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Connected.LocallyPathConnected
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.HomeomorphInvariance
public import LeanPool.TopologyByExample.Theorems.CollapseQuotient

/-!
# The radial interval topology

The plane, here the complex numbers, in which a set is open when it meets every line through the
origin in a set open in that line (with its usual topology). Equivalently, the topology generated
by the open intervals of lines through the origin that miss the origin, together with the unions
over all lines through the origin of an open interval of each line about the origin.

We show that it is the *wedge of `𝔠` lines*: the space obtained from `ℝ × D`, where `D` is the
set of lines through the origin with the discrete topology, by collapsing `{0} × D` to a point.
The values of the space then follow from the theorems on collapsing a closed set
(`TopologyByExample.Theorems.CollapseQuotient`).

## Main definitions

* `TopologyByExample.RadialInterval`: the space.
* `TopologyByExample.RadialInterval.lineMap u`: the map `t ↦ t u` onto the line through the origin
  in direction `u`.
* `TopologyByExample.RadialInterval.Slope`: the lines through the origin, as a discrete space
  (named by their slopes, and the vertical line).
* `TopologyByExample.RadialInterval.Wedge`: the wedge of these lines.

## Main statements

* `TopologyByExample.RadialInterval.homeomorphWedge`: the space is homeomorphic to the wedge.
* Instances: `T1Space`, `PerfectlyNormalSpace`, `ParacompactSpace`, `BaireSpace`,
  `LocallyPathConnectedSpace`, `PathPreconnectedSpace`.
* `TopologyByExample.RadialInterval.not_firstCountableTopology`: the origin has no countable
  neighbourhood base.
* `TopologyByExample.RadialInterval.exists_closed_discrete_continuum_le`: the vertical line through
  `1` is closed and discrete.

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal Complex

namespace TopologyByExample

/-- The **radial interval topology** on the plane `ℂ`. -/
def RadialInterval : Type := ℂ

namespace RadialInterval

/-- The identification of the plane with the space. -/
def toRI : ℂ ≃ RadialInterval := Equiv.refl ℂ

/-- The space is nonempty. -/
instance : Nonempty RadialInterval := ⟨toRI 0⟩

@[simp] theorem toRI_symm_toRI (z : ℂ) : toRI.symm (toRI z) = z := rfl

/-- The map `t ↦ t u` from the real line onto the line through the origin in direction `u`. -/
def lineMap (u : ℂ) (t : ℝ) : RadialInterval := toRI (t * u)

/-- The radial interval topology: the finest topology making each map `t ↦ t u`, `u ≠ 0`,
continuous. A set is open exactly when it meets every line through the origin in an open set of
the line. -/
instance : TopologicalSpace RadialInterval :=
  ⨆ u : {u : ℂ // u ≠ 0}, coinduced (lineMap u) inferInstance

theorem isOpen_iff {s : Set RadialInterval} :
    IsOpen s ↔ ∀ u : ℂ, u ≠ 0 → IsOpen (lineMap u ⁻¹' s) := by
  change IsOpen[⨆ u : {u : ℂ // u ≠ 0}, coinduced (lineMap u) inferInstance] s ↔ _
  rw [isOpen_iSup_iff]
  simp only [isOpen_coinduced, Subtype.forall]

theorem continuous_lineMap {u : ℂ} (hu : u ≠ 0) : Continuous (lineMap u) :=
  continuous_iff_coinduced_le.2 (le_iSup (fun u : {u : ℂ // u ≠ 0} ↦
    coinduced (lineMap u) inferInstance) ⟨u, hu⟩)

/-- A map out of the space is continuous when its composite with each `t ↦ t u` is. -/
theorem continuous_of_lineMap {Y : Type*} [TopologicalSpace Y] {g : RadialInterval → Y}
    (h : ∀ u : ℂ, u ≠ 0 → Continuous (g ∘ lineMap u)) : Continuous g :=
  continuous_iSup_dom.2 fun u ↦ continuous_coinduced_dom.2 (h u u.property)

/-! ### Lines through the origin -/

/-- The lines through the origin: the line of slope `s`, and the vertical line. -/
inductive Slope : Type
  /-- The vertical line. -/
  | vertical : Slope
  /-- The line of slope `s`. -/
  | slope (s : ℝ) : Slope

/-- The lines through the origin form a discrete space. -/
instance : TopologicalSpace Slope := ⊥

instance : DiscreteTopology Slope := ⟨rfl⟩

theorem injective_slope : Function.Injective Slope.slope := fun _ _ h ↦ Slope.slope.inj h

/-- A discrete space is locally path connected. -/
instance : LocallyPathConnectedSpace Slope :=
  LocallyPathConnectedSpace.of_bases (fun x ↦ (nhds_discrete Slope).symm ▸ hasBasis_pure x)
    fun _ _ _ ↦ isPathConnected_singleton _

instance : Infinite Slope := Infinite.of_injective _ injective_slope

/-- A direction vector of each line through the origin. -/
def dir : Slope → ℂ
  | .vertical => I
  | .slope s => 1 + s * I

theorem dir_ne_zero : ∀ d : Slope, dir d ≠ 0
  | .vertical => I_ne_zero
  | .slope s => fun h ↦ by
    have := congrArg Complex.re h
    simp [dir] at this

/-- The set `{0} × D` of `ℝ × D` collapsed in the wedge. -/
def zeroSet : Set (ℝ × Slope) := {p | p.1 = 0}

@[simp] theorem mem_zeroSet {p : ℝ × Slope} : p ∈ zeroSet ↔ p.1 = 0 := Iff.rfl

theorem zeroSet_eq : zeroSet = {0} ×ˢ (Set.univ : Set Slope) := by
  ext p
  simp

theorem isClosed_zeroSet : IsClosed zeroSet := by
  rw [zeroSet_eq]
  exact isClosed_singleton.prod isClosed_univ

theorem interior_zeroSet : interior zeroSet = ∅ := by
  rw [zeroSet_eq, interior_prod_eq, interior_singleton, Set.empty_prod]

theorem infinite_zeroSet : zeroSet.Infinite := by
  have : Function.Injective fun d : Slope ↦ ((0 : ℝ), d) := fun _ _ h ↦ (Prod.mk.inj h).2
  refine (infinite_range_of_injective this).mono ?_
  rintro _ ⟨d, rfl⟩
  rfl

theorem isDiscrete_zeroSet : IsDiscrete zeroSet := by
  rw [isDiscrete_iff_discreteTopology, discreteTopology_iff_isOpen_singleton]
  rintro ⟨⟨t, d⟩, ht⟩
  rw [mem_zeroSet] at ht
  refine isOpen_induced_iff.2 ⟨Set.univ ×ˢ {d}, isOpen_univ.prod (isOpen_discrete _), ?_⟩
  ext ⟨⟨t', d'⟩, ht'⟩
  rw [mem_zeroSet] at ht'
  simp only [mem_preimage, mem_prod, mem_univ, mem_singleton_iff, true_and, Subtype.mk.injEq,
    Prod.mk.injEq]
  dsimp only at ht ht'
  rw [ht, ht']
  simp

/-- The **wedge of `𝔠` lines**: `ℝ × D`, `D` the discrete space of lines through the origin, with
`{0} × D` collapsed to a point. -/
abbrev Wedge : Type := Collapse zeroSet

/-- The map `ℝ × D → ℂ`, `(t, d) ↦ t · dir d`. -/
def toPlane (p : ℝ × Slope) : RadialInterval := lineMap (dir p.2) p.1

theorem continuous_toPlane : Continuous toPlane :=
  continuous_prod_of_discrete_right.2 fun d ↦ continuous_lineMap (dir_ne_zero d)

/-- The map from the wedge to the plane. -/
def fromWedge : Wedge → RadialInterval :=
  Quotient.lift toPlane fun p q h ↦ by
    rcases h with rfl | ⟨hp, hq⟩
    · rfl
    · rw [mem_zeroSet] at hp hq
      simp [toPlane, lineMap, hp, hq]

/-- The map from the plane to the wedge. -/
noncomputable def toWedge (z : RadialInterval) : Wedge := by
  classical
  exact if (toRI.symm z).re = 0 then Collapse.mk zeroSet ((toRI.symm z).im, .vertical)
    else Collapse.mk zeroSet ((toRI.symm z).re, .slope ((toRI.symm z).im / (toRI.symm z).re))

theorem fromWedge_mk (p : ℝ × Slope) : fromWedge (Collapse.mk zeroSet p) = toPlane p := rfl

theorem toWedge_toRI (z : ℂ) : toWedge (toRI z) = if z.re = 0 then
    Collapse.mk zeroSet (z.im, .vertical) else Collapse.mk zeroSet (z.re, .slope (z.im / z.re)) :=
  rfl

theorem toWedge_lineMap {u : ℂ} (t : ℝ) :
    toWedge (lineMap u t) = if u.re = 0 then Collapse.mk zeroSet (t * u.im, .vertical)
      else Collapse.mk zeroSet (t * u.re, .slope (u.im / u.re)) := by
  have h0 : ∀ d, Collapse.mk zeroSet ((0 : ℝ), Slope.vertical) = Collapse.mk zeroSet (0, d) :=
    fun d ↦ Collapse.mk_eq_mk_of_mem rfl rfl
  rw [lineMap, toWedge_toRI, re_ofReal_mul, im_ofReal_mul]
  by_cases hre : u.re = 0
  · simp [hre]
  · simp only [hre, ite_false]
    by_cases ht : t = 0
    · subst ht
      simpa using h0 _
    · simp only [mul_eq_zero, ht, hre, or_self, ite_false]
      congr 3
      field_simp

/-- The radial interval topology is homeomorphic to the wedge of `𝔠` lines. -/
noncomputable def homeomorphWedge : RadialInterval ≃ₜ Wedge where
  toFun := toWedge
  invFun := fromWedge
  left_inv z := by
    obtain ⟨z, rfl⟩ := toRI.surjective z
    rw [toWedge_toRI]
    split_ifs with h
    · rw [fromWedge_mk, toPlane, lineMap]
      congr 1
      apply Complex.ext <;> simp [dir, h]
    · rw [fromWedge_mk, toPlane, lineMap]
      congr 1
      apply Complex.ext <;> simp [dir]
      field_simp
  right_inv q := by
    obtain ⟨⟨t, d⟩, rfl⟩ := Collapse.surjective_mk q
    rw [fromWedge_mk, toPlane, toWedge_lineMap]
    cases d with
    | vertical => simp [dir]
    | slope s => simp [dir]
  continuous_toFun := by
    refine continuous_of_lineMap fun u hu ↦ ?_
    have : toWedge ∘ lineMap u = fun t ↦ if u.re = 0 then
        Collapse.mk zeroSet (t * u.im, .vertical)
        else Collapse.mk zeroSet (t * u.re, .slope (u.im / u.re)) :=
      funext toWedge_lineMap
    rw [this]
    split_ifs
    · exact Collapse.continuous_mk.comp (by fun_prop)
    · exact Collapse.continuous_mk.comp (by fun_prop)
  continuous_invFun := Collapse.isQuotientMap_mk.continuous_iff.2 continuous_toPlane

/-- The radial interval topology is homeomorphic to the wedge of the lines through the origin. -/
theorem nonempty_homeomorph_wedge : Nonempty (RadialInterval ≃ₜ Wedge) := ⟨homeomorphWedge⟩

/-! ### The wedge -/

instance : MetrizableSpace (ℝ × Slope) := inferInstance

theorem wedge_props :
    T1Space Wedge ∧ PerfectlyNormalSpace Wedge ∧ ParacompactSpace Wedge :=
  Collapse.metrizable_collapse isClosed_zeroSet

/-! ### Values -/

/-- The space is T₁. -/
instance : T1Space RadialInterval :=
  (Homeomorph.t1Space_iff homeomorphWedge).2 wedge_props.1

/-- The space is perfectly normal. -/
instance : PerfectlyNormalSpace RadialInterval :=
  (Homeomorph.perfectlyNormalSpace_iff homeomorphWedge).2 wedge_props.2.1

/-- The space is paracompact. -/
instance : ParacompactSpace RadialInterval :=
  (Homeomorph.paracompactSpace_iff homeomorphWedge).2 wedge_props.2.2

/-- The space is a Baire space. -/
instance : BaireSpace RadialInterval :=
  (Homeomorph.baireSpace_iff homeomorphWedge).2
    (Collapse.baireSpace isClosed_zeroSet interior_zeroSet)

/-- The space is locally path connected. -/
instance : LocallyPathConnectedSpace RadialInterval :=
  have : LocallyPathConnectedSpace ℝ :=
    LocallyPathConnectedSpace.of_bases (fun _ ↦ Metric.nhds_basis_ball)
      fun x _ hr ↦ (convex_ball x _).isPathConnected (Metric.nonempty_ball.2 hr)
  (Homeomorph.locallyPathConnectedSpace_iff homeomorphWedge).2
    (inferInstanceAs (LocallyPathConnectedSpace (Quotient (collapseSetoid zeroSet))))

/-- The space is path connected: each point is joined to the origin along its line. -/
instance : PathPreconnectedSpace RadialInterval := by
  have h : ∀ z : RadialInterval, Joined z (toRI 0) := fun z ↦ by
    obtain ⟨z, rfl⟩ := toRI.surjective z
    by_cases hz : z = 0
    · rw [hz]
    · let γ : Path (toRI 0) (toRI z) :=
        { toFun := fun t ↦ lineMap z t
          continuous_toFun := (continuous_lineMap hz).comp continuous_subtype_val
          source' := by simp [lineMap]
          target' := by simp [lineMap] }
      exact ⟨γ.symm⟩
  exact ⟨fun x y ↦ (h x).trans (h y).symm⟩

/-- The origin has no countable neighbourhood base. -/
theorem not_firstCountableTopology : ¬FirstCountableTopology RadialInterval := fun h ↦
  Collapse.not_firstCountableTopology isClosed_zeroSet subset_rfl infinite_zeroSet
    isClosed_zeroSet isDiscrete_zeroSet (by rw [interior_zeroSet]; exact disjoint_empty _)
    ((Homeomorph.firstCountableTopology_iff homeomorphWedge).1 h)

/-- A set meeting every line through the origin in at most one point is closed. -/
theorem isClosed_of_subsingleton {s : Set RadialInterval}
    (hs : ∀ u : ℂ, u ≠ 0 → (lineMap u ⁻¹' s).Subsingleton) : IsClosed s := by
  rw [← isOpen_compl_iff, isOpen_iff]
  intro u hu
  rw [preimage_compl, isOpen_compl_iff]
  exact (hs u hu).isClosed

/-- The vertical line through `1` meets every line through the origin in at most one point. -/
theorem subsingleton_preimage_line {u : ℂ} (hu : u ≠ 0) :
    (lineMap u ⁻¹' range fun t : ℝ ↦ toRI (1 + t * I)).Subsingleton := by
  have := hu
  rintro s ⟨a, ha⟩ t ⟨b, hb⟩
  have ha' := congrArg Complex.re (toRI.injective ha)
  have hb' := congrArg Complex.re (toRI.injective hb)
  simp only [add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero] at ha' hb'
  have hre : u.re ≠ 0 := by
    intro h
    rw [h] at hb'
    linarith
  exact mul_right_cancel₀ hre (by linarith)

/-- The vertical line through `1` is a closed discrete set of cardinality `𝔠`. -/
theorem exists_closed_discrete_continuum_le :
    ∃ s : Set RadialInterval, IsClosed s ∧ IsDiscrete s ∧ 𝔠 ≤ #s := by
  set s := range fun t : ℝ ↦ toRI (1 + t * I)
  have hsub : ∀ t ⊆ s, IsClosed t := fun t hts ↦
    isClosed_of_subsingleton fun u hu ↦ (subsingleton_preimage_line hu).anti
      (preimage_mono hts)
  refine ⟨s, hsub s subset_rfl, ?_, ?_⟩
  · rw [isDiscrete_iff_discreteTopology, discreteTopology_iff_isOpen_singleton]
    intro p
    refine isOpen_induced_iff.2 ⟨(s \ {p.val})ᶜ, (hsub _ sdiff_subset).isOpen_compl, ?_⟩
    ext q
    simp [Subtype.ext_iff]
  · have hinj : Function.Injective fun t : ℝ ↦ toRI (1 + t * I) := fun a b h ↦ by
      simpa using congrArg Complex.im (toRI.injective h)
    rw [mk_range_eq _ hinj, mk_real]

end RadialInterval

end TopologyByExample
