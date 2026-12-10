/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import LeanPool.TopologyByExample.Spaces.RudinPart01
public import LeanPool.TopologyByExample.Spaces.RudinPart02
public import LeanPool.TopologyByExample.Theorems.Category
public import LeanPool.TopologyByExample.Theorems.CollectionwiseNormal
public import LeanPool.TopologyByExample.Theorems.FullNormalCountableParacompact
public import LeanPool.TopologyByExample.Theorems.OrdinalOpenRefinement
public import LeanPool.TopologyByExample.Theorems.RealUltrafilters

/-!
# Rudin's Dowker and related spaces (part 3)

Consolidated module combining the following components:
- `RudinProfileBasic`: Basic additional properties of Rudin's space
- `RudinCollectionwiseExample`: Collectionwise normality does not imply full T4
- `RudinNonScattered`: A dense-in-itself subset of Rudin's space
- `RudinRealExtension`: Extension of real functions to the unrestricted Rudin space
- `RudinRealcompactClosed`: Realcompactness of the unrestricted Rudin space
- `RudinRealcompactCardinality`: Properness and cardinality of Rudin's realcompactification
- `RudinRealcompactCoverBounds`: Cell suprema and clopen coordinate patterns in the unrestricted
  space
- `RudinRealcompactCoverRefinement`: Local refinements of open covers in the unrestricted Rudin
  space
- `RudinRealcompactParacompact`: Disjoint open refinements in Rudin's realcompactification
- `RudinStationary`: The stationary cofinality-`ω₁` part of `ω₂`
- `RudinTwoCoordinates`: The two-coordinate subspaces of Rudin's space
- `RudinNonExtremal`: Rudin's space is not extremally disconnected

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## Basic additional properties of Rudin's space -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- The first uncountable ordinal bounds every coordinate from below. -/
theorem omegaOne_le_ordinal (x : Space) (n : ℕ) : ω₁ ≤ ordinal (x.coord n) := by
  simpa only [Cardinal.ord_aleph] using
    (Cardinal.ord_le.2 (Cardinal.aleph_one_le_iff.2
      ((uncountable_cofinality x n).trans_le (Ordinal.cof_le_card _))))

/-- The constant `ω₁` point is isolated. -/
theorem isOpen_singleton_constantOmegaOne : IsOpen ({constantOmegaOne} : Set Space) := by
  have he : box zero constantOmegaOne.coord = {constantOmegaOne} := by
    apply Subset.antisymm
    · intro x hx
      apply mem_singleton_iff.2
      apply Space.ext
      funext n
      apply ordinal_injective
      apply le_antisymm
      · exact ordinal_le_ordinal.2 ((hx n).2)
      · simpa only [constantOmegaOne, ordinal_coordinate] using omegaOne_le_ordinal x n
    · exact singleton_subset_iff.2 (mem_box_zero_self constantOmegaOne)
  exact he ▸ isOpen_box zero constantOmegaOne.coord

instance : HasIsolatedPoint Space := ⟨⟨constantOmegaOne, isOpen_singleton_constantOmegaOne⟩⟩

instance : Infinite Space := by
  apply Cardinal.aleph0_le_mk_iff.1
  exact Cardinal.aleph0_le_continuum.trans continuum_le_cardinal

instance : Nontrivial Space := inferInstance

/-- Rudin's space is not fully T₄. -/
theorem not_fullyT4Space : ¬FullyT4Space Space := by
  intro h
  let := h
  exact not_countablyParacompactSpace FullyT4Space.countablyParacompactSpace

/-- Its cardinality is never less than the continuum. -/
theorem not_cardinality_less_than_continuum : ¬Cardinal.mk Space < Cardinal.continuum :=
  continuum_le_cardinal.not_gt

/-- An ordinal below `ω₁` determines a disjoint nonempty coordinate interval. -/
def chainInterval (a : Index 0) : Set Space :=
  {x | ω₁ * a.toOrd < ordinal (x.coord 1) ∧ ordinal (x.coord 1) ≤ inflate a.toOrd}

/-- The interval endpoints lie below the second coordinate bound. -/
theorem inflate_index_lt (a : Index 0) : inflate a.toOrd < Ordinal.omega 2 := by
  apply Ordinal.isPrincipal_mul_omega
  · exact Ordinal.omega_strictMono (by norm_num)
  · exact (Cardinal.isSuccLimit_omega 2).add_one_lt
      (a.toOrd.property.trans (Ordinal.omega_strictMono (by norm_num)))

/-- Each interval is open. -/
theorem isOpen_chainInterval (a : Index 0) : IsOpen (chainInterval a) := by
  let l : Coordinate 1 := coordinate 1 (ω₁ * a.toOrd)
    ((mul_le_mul_right le_self_add ω₁).trans (inflate_index_lt a).le)
  let u : Coordinate 1 := coordinate 1 (inflate a.toOrd) (inflate_index_lt a).le
  have hl : ordinal l = ω₁ * a.toOrd := ordinal_coordinate _ _ _
  have hu : ordinal u = inflate a.toOrd := ordinal_coordinate _ _ _
  convert (isClopen_coordinate_le 1 l).isClosed.isOpen_compl.inter
    (isClopen_coordinate_le 1 u).isOpen using 1
  ext x
  simp only [chainInterval, mem_inter_iff, mem_compl_iff, mem_ofPred_eq,
    ← ordinal_le_ordinal, hl, hu, not_le]

/-- Every interval contains a point of uniform cofinality `ω₁`. -/
theorem chainInterval_nonempty (a : Index 0) : (chainInterval a).Nonempty := by
  let u : Coordinate 1 := coordinate 1 (inflate a.toOrd) (inflate_index_lt a).le
  have hu : ℵ₀ < (ordinal u).cof := by
    rw [show ordinal u = inflate a.toOrd from ordinal_coordinate _ _ _, cof_inflate]
    exact Cardinal.aleph0_lt_aleph_one
  refine ⟨replaceCoordinate constantOmegaOne 1 u hu, ?_⟩
  change ω₁ * a.toOrd < ordinal u ∧ ordinal u ≤ inflate a.toOrd
  rw [show ordinal u = inflate a.toOrd from ordinal_coordinate _ _ _]
  exact ⟨mul_lt_mul_of_pos_left (lt_add_one _) (Ordinal.omega_pos _), le_rfl⟩

/-- The coordinate intervals indexed by distinct countable ordinals are disjoint. -/
theorem pairwiseDisjoint_chainInterval :
    Pairwise (fun a b ↦ Disjoint (chainInterval a) (chainInterval b)) := by
  intro a b hab
  rw [disjoint_left]
  intro x hxa hxb
  have contradiction_of_lt {a b : Index 0} (hab : a < b)
      (ha : x ∈ chainInterval a) (hb : x ∈ chainInterval b) : False := by
    have hle : inflate a.toOrd ≤ ω₁ * b.toOrd :=
      mul_le_mul_right (by
        exact Order.succ_le_of_lt (Ordinal.ToType.mk.symm.strictMono hab)) ω₁
    exact (hb.1.trans_le (ha.2.trans hle)).false
  rcases lt_or_gt_of_ne hab with h | h
  · exact contradiction_of_lt h hxa hxb
  · exact contradiction_of_lt h hxb hxa

/-- Rudin's space fails the countable chain condition. -/
theorem not_countableChainCondition :
    ¬∀ S : Set (Set Space), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable := by
  intro h
  have hinj : Function.Injective chainInterval := by
    intro a b he
    by_contra hab
    obtain ⟨x, hx⟩ := chainInterval_nonempty a
    exact disjoint_left.1 (pairwiseDisjoint_chainInterval hab) hx (he ▸ hx)
  have hc := h (range chainInterval) (by
    rintro _ ⟨a, rfl⟩; exact ⟨isOpen_chainInterval a, chainInterval_nonempty a⟩) (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    exact pairwiseDisjoint_chainInterval (fun he ↦ hab (he ▸ rfl)))
  have hc' : (univ : Set (Index 0)).Countable :=
    countable_of_injective_of_countable_image hinj.injOn (by simpa using hc)
  have : Countable (Index 0) := countable_univ_iff.1 hc'
  have hle := Cardinal.mk_le_aleph0 (α := Index 0)
  have : Cardinal.aleph 1 ≤ ℵ₀ := by simpa only [cardinal_index, Nat.cast_zero, zero_add] using hle
  exact Cardinal.aleph0_lt_aleph_one.not_ge this

end TopologyByExample.RudinDowker
end

/-! ## Collectionwise normality does not imply full T4 -/

section
namespace TopologyByExample.RudinDowker

instance : CollectionwiseNormalSpace Space where
  expand S _ hS := collectionwise_normal (fun s : S ↦ s.val) hS

/-- Collectionwise normality need not imply the full T4 covering property. -/
theorem collectionwiseNormal_not_fullyT4 :
    CollectionwiseNormalSpace Space ∧ ¬FullyT4Space Space :=
  ⟨inferInstance, not_fullyT4Space⟩

end TopologyByExample.RudinDowker
end

/-! ## A dense-in-itself subset of Rudin's space -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- A convenient limit of ordinals of cofinality `ω₁`. -/
def squareOmegaOne : Ordinal.{0} := ω₁ * ω₁

/-- This ordinal has cofinality `ℵ₁`. -/
theorem cof_squareOmegaOne : squareOmegaOne.cof = ℵ₁ := by
  rw [squareOmegaOne, Ordinal.cof_mul (Ordinal.omega_pos _).ne'
    (Cardinal.isSuccLimit_omega 1).isSuccPrelimit, Cardinal.cof_omega_one]

/-- It fits strictly below the second initial ordinal. -/
theorem squareOmegaOne_lt_omegaTwo : squareOmegaOne < Ordinal.omega 2 :=
  Ordinal.isPrincipal_mul_omega 2
    (Ordinal.omega_strictMono (by norm_num)) (Ordinal.omega_strictMono (by norm_num))

/-- Values of cofinality `ℵ₁` approach this ordinal from below. -/
theorem exists_cofinality_one_below_square {a : Ordinal.{0}} (ha : a < squareOmegaOne) :
    ∃ b : Ordinal.{0}, a < b ∧ b < squareOmegaOne ∧ b.cof = ℵ₁ := by
  obtain ⟨c, hc, hac⟩ :=
    ((Ordinal.isNormal_mul_right (Ordinal.omega_pos 1)).lt_iff_exists_lt
      (Cardinal.isSuccLimit_omega 1)).1 ha
  refine ⟨inflate c, hac.trans_le (mul_le_mul_right le_self_add ω₁), ?_, cof_inflate c⟩
  exact mul_lt_mul_of_pos_left ((Cardinal.isSuccLimit_omega 1).add_one_lt hc)
    (Ordinal.omega_pos _)

/-- A point taking the distinguished value at every coordinate except the first. -/
def squareTailPoint : Space where
  coord
    | 0 => constantOmegaOne.coord 0
    | n + 1 => coordinate (n + 1) squareOmegaOne
        (squareOmegaOne_lt_omegaTwo.le.trans (Ordinal.omega.monotone (by norm_cast; omega)))
  cofinalities := by
    refine ⟨2, fun n ↦ ?_⟩
    cases n <;> simp only [constantOmegaOne, ordinal_coordinate, Cardinal.cof_omega_one,
      cof_squareOmegaOne]
    all_goals exact ⟨Cardinal.aleph0_lt_aleph_one, Cardinal.aleph.strictMono (by norm_num)⟩

/-- Points with infinitely many distinguished coordinates. -/
def infiniteSquareCoordinates : Set Space :=
  {x | {n : ℕ | 0 < n ∧ ordinal (x.coord n) = squareOmegaOne}.Infinite}

/-- The subset has a point. -/
theorem infiniteSquareCoordinates_nonempty : infiniteSquareCoordinates.Nonempty := by
  refine ⟨squareTailPoint, ?_⟩
  have he : {n : ℕ | 0 < n ∧ ordinal (squareTailPoint.coord n) = squareOmegaOne} = Ioi 0 := by
    ext n
    cases n <;> simp [squareTailPoint]
  change {n : ℕ | 0 < n ∧ ordinal (squareTailPoint.coord n) = squareOmegaOne}.Infinite
  rw [he]
  apply (infinite_range_of_injective Nat.succ_injective).mono
  rintro _ ⟨n, rfl⟩
  exact Nat.succ_pos n

/-- Every neighbourhood of a point in this subset contains a different point of it. -/
theorem preperfect_infiniteSquareCoordinates : Preperfect infiniteSquareCoordinates := by
  rw [preperfect_iff_nhds]
  intro x hx U hU
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
  obtain ⟨lower, hxl, hbox⟩ := exists_box_self_subset hVo hxV
  obtain ⟨n, hn, hxn⟩ := hx.nonempty
  have hln : ordinal (lower n) < squareOmegaOne := by
    rw [← hxn]
    exact ordinal_lt_ordinal.2 ((hxl n).1)
  obtain ⟨b, hlb, hbq, hbc⟩ := exists_cofinality_one_below_square hln
  let c : Coordinate n := coordinate n b ((hbq.le.trans hxn.ge).trans (ordinal_le _))
  have hc : ℵ₀ < (ordinal c).cof := by
    rw [show ordinal c = b from ordinal_coordinate _ _ _, hbc]
    exact Cardinal.aleph0_lt_aleph_one
  let y := replaceCoordinate x n c hc
  have hyn : ordinal (y.coord n) = b := by
    simp only [y, replaceCoordinate, Function.update_self]
    exact ordinal_coordinate _ _ _
  have hybox : y ∈ box lower x.coord := by
    intro k
    by_cases hkn : k = n
    · subst k
      constructor
      · exact ordinal_lt_ordinal.1 (hyn ▸ hlb)
      · exact ordinal_le_ordinal.1 (hyn ▸ hbq.le.trans hxn.ge)
    · simpa only [y, replaceCoordinate, Function.update_of_ne hkn] using hxl k
  refine ⟨y, ⟨hVU (hbox hybox), ?_⟩, ?_⟩
  · apply (hx.sdiff (finite_singleton n)).mono
    intro k hk
    have hkn : k ≠ n := by simpa using hk.2
    exact ⟨hk.1.1, by simpa only [y, replaceCoordinate, Function.update_of_ne hkn] using hk.1.2⟩
  · intro he
    have hb : b = squareOmegaOne := by rw [← hyn, he, hxn]
    exact hbq.ne hb

/-- Rudin's space is not scattered. -/
theorem not_scatteredSpace : ¬ScatteredSpace Space := by
  intro h
  let := h
  have he := ScatteredSpace.eq_empty_of_preperfect infiniteSquareCoordinates
    preperfect_infiniteSquareCoordinates
  exact infiniteSquareCoordinates_nonempty.ne_empty he

end TopologyByExample.RudinDowker
end

/-! ## Extension of real functions to the unrestricted Rudin space -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal
open TopologyByExample.RudinDowker

namespace TopologyByExample.RudinRealcompactification

/-- A real-valued continuous function is constant on a cone below each new endpoint. -/
theorem exists_constant_cone (f : C(RudinDowker.Space, ℝ)) (x : Space) :
    ∃ lower : Ambient, ∃ c : ℝ, (∀ n, lower n < x.coord n) ∧
      ∀ y ∈ RudinDowker.box lower x.coord, f y = c := by
  have hlocal (y : RudinDowker.Space) :
      ∃ U : Set RudinDowker.Space, IsOpen U ∧ y ∈ U ∧
        ∀ a ∈ U, ∀ b ∈ U, ¬(f a ≠ f b) := by
    refine ⟨f ⁻¹' {f y}, PSpace.isOpen_fiber f.continuous (f y), rfl, ?_⟩
    intro a ha b hb
    exact not_not.2 (ha.trans hb.symm)
  obtain ⟨l, hl, hfree⟩ := RudinDowker.exists_pair_free_cone x.coord x.cofinalities
    (fun a b ↦ f a ≠ f b) hlocal
  obtain ⟨y, hy⟩ := exists_original_in_box x l hl
  refine ⟨l, f y, hl, ?_⟩
  intro z hz
  exact not_not.1 (hfree z y (fun n ↦ (hz n).2) (fun n ↦ (hy n).2)
    (fun n ↦ (hz n).1) (fun n ↦ (hy n).1))

/-- A chosen lower bound on a constant cone. -/
def extensionLower (f : C(RudinDowker.Space, ℝ)) (x : Space) : Ambient :=
  (exists_constant_cone f x).choose

/-- The value forced by the original function near an unrestricted endpoint. -/
def extensionValue (f : C(RudinDowker.Space, ℝ)) (x : Space) : ℝ :=
  (exists_constant_cone f x).choose_spec.choose

/-- The chosen cone has a strict lower bound and the stated constant value. -/
theorem extension_spec (f : C(RudinDowker.Space, ℝ)) (x : Space) :
    (∀ n, extensionLower f x n < x.coord n) ∧
      ∀ y ∈ RudinDowker.box (extensionLower f x) x.coord, f y = extensionValue f x :=
  (exists_constant_cone f x).choose_spec.choose_spec

/-- The extended value is locally constant on its chosen unrestricted box. -/
theorem extensionValue_eq_of_mem_box (f : C(RudinDowker.Space, ℝ)) {x y : Space}
    (hy : y ∈ box (extensionLower f x) x.coord) : extensionValue f y = extensionValue f x := by
  let l : Ambient := fun n ↦ max (extensionLower f x n) (extensionLower f y n)
  obtain ⟨z, hz⟩ := exists_original_in_box y l
    (fun n ↦ max_lt (hy n).1 ((extension_spec f y).1 n))
  have hzy : z ∈ RudinDowker.box (extensionLower f y) y.coord :=
    fun n ↦ ⟨(le_max_right _ _).trans_lt (hz n).1, (hz n).2⟩
  have hzx : z ∈ RudinDowker.box (extensionLower f x) x.coord :=
    fun n ↦ ⟨(le_max_left _ _).trans_lt (hz n).1, ((hz n).2).trans (hy n).2⟩
  exact ((extension_spec f y).2 z hzy).symm.trans ((extension_spec f x).2 z hzx)

/-- The forced real-valued extension is continuous. -/
theorem continuous_extensionValue (f : C(RudinDowker.Space, ℝ)) :
    Continuous (extensionValue f) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hnb : box (extensionLower f x) x.coord ∈ 𝓝 x :=
    (isOpen_box _ _).mem_nhds (fun n ↦ ⟨(extension_spec f x).1 n, le_rfl⟩)
  have he : extensionValue f =ᶠ[𝓝 x] fun _ ↦ extensionValue f x :=
    mem_of_superset hnb fun _ hy ↦ extensionValue_eq_of_mem_box f hy
  exact tendsto_const_nhds.congr' he.symm

/-- The continuous extension as a bundled map. -/
def realExtension (f : C(RudinDowker.Space, ℝ)) : C(Space, ℝ) :=
  ⟨extensionValue f, continuous_extensionValue f⟩

/-- Restriction of the extension is the given function. -/
theorem realExtension_inclusion (f : C(RudinDowker.Space, ℝ)) (x : RudinDowker.Space) :
    realExtension f (inclusion x) = f x := by
  exact ((extension_spec f (inclusion x)).2 x
    (fun n ↦ ⟨(extension_spec f (inclusion x)).1 n, le_rfl⟩)).symm

/-- The original space is C-embedded in the unrestricted space. -/
theorem exists_real_extension (f : C(RudinDowker.Space, ℝ)) :
    ∃ g : C(Space, ℝ), ∀ x, g (inclusion x) = f x :=
  ⟨realExtension f, realExtension_inclusion f⟩

/-- Density makes each real-valued continuous extension unique. -/
theorem real_extension_unique (f : C(RudinDowker.Space, ℝ)) (g : C(Space, ℝ))
    (hg : ∀ x, g (inclusion x) = f x) : g = realExtension f := by
  apply ContinuousMap.coe_injective
  exact denseRange_inclusion.equalizer g.continuous (realExtension f).continuous
    (funext fun x ↦ (hg x).trans (realExtension_inclusion f x).symm)

end TopologyByExample.RudinRealcompactification
end

/-! ## Realcompactness of the unrestricted Rudin space -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal
open TopologyByExample.RudinDowker

namespace TopologyByExample.RudinRealcompactification

/-- Every coordinate has a least upper cut belonging to an ultrafilter. -/
theorem exists_least_cut (F : Ultrafilter Space) (k : ℕ) :
    ∃ a : Coordinate k, {x : Space | x.coord k ≤ a} ∈ F ∧
      ∀ b < a, {x : Space | x.coord k ≤ b} ∉ F := by
  have htop : {x : Space | x.coord k ≤ top k} = univ := by
    ext x
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    rw [← ordinal_le_ordinal, top, ordinal_coordinate]
    exact ordinal_le _
  have hne : {a : Coordinate k | {x : Space | x.coord k ≤ a} ∈ F}.Nonempty :=
    ⟨top k, by change {x : Space | x.coord k ≤ top k} ∈ F; rw [htop]; exact univ_mem⟩
  obtain ⟨a, ha, hmin⟩ := wellFounded_lt.has_min _ hne
  exact ⟨a, ha, fun b hba hb ↦ hmin b hb hba⟩

/-- The coordinatewise least accepted upper cuts. -/
def endpoint (F : Ultrafilter Space) : Ambient := fun k ↦ (exists_least_cut F k).choose

/-- Each endpoint upper cut belongs to the ultrafilter. -/
theorem endpoint_cut_mem (F : Ultrafilter Space) (k : ℕ) :
    {x : Space | x.coord k ≤ endpoint F k} ∈ F :=
  (exists_least_cut F k).choose_spec.1

/-- Every strict lower cut is excluded by minimality. -/
theorem below_endpoint_not_mem (F : Ultrafilter Space) (k : ℕ) {b : Coordinate k}
    (hb : b < endpoint F k) : {x : Space | x.coord k ≤ b} ∉ F :=
  (exists_least_cut F k).choose_spec.2 b hb

/-- A least accepted cut is a nonzero limit ordinal. -/
theorem endpoint_isSuccLimit (F : Ultrafilter Space) (k : ℕ) :
    Order.IsSuccLimit (ordinal (endpoint F k)) := by
  rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
  constructor
  · obtain ⟨x, hx⟩ := Filter.nonempty_of_mem (endpoint_cut_mem F k)
    have hp := ordinal_lt_ordinal.2 (zero_lt_coord x k)
    simp only [zero, ordinal_coordinate] at hp
    exact (hp.trans_le (ordinal_le_ordinal.2 hx)).ne'
  · intro a ha
    let b := coordinate k a (ha.le.trans (ordinal_le _))
    have hb : b < endpoint F k := ordinal_lt_ordinal.1 (by simpa [b] using ha)
    have hl : {x : Space | x.coord k ≤ b}ᶜ ∈ F :=
      Ultrafilter.compl_mem_iff_notMem.2 (below_endpoint_not_mem F k hb)
    obtain ⟨x, hxu, hxl⟩ := Filter.nonempty_of_mem (Filter.inter_mem (endpoint_cut_mem F k) hl)
    have hax : a < ordinal (x.coord k) := by
      have := ordinal_lt_ordinal.2 (lt_of_not_ge hxl)
      simpa only [b, ordinal_coordinate] using this
    have hxlim : Order.IsSuccLimit (ordinal (x.coord k)) :=
      Ordinal.one_lt_cof_iff.1 (Cardinal.one_lt_aleph0.trans (x.cofinalities k))
    exact (hxlim.succ_lt hax).trans_le (ordinal_le_ordinal.2 hxu)

/-- Real convergence excludes countable cofinality at a least accepted endpoint. -/
theorem endpoint_uncountable_cofinality (F : Ultrafilter Space)
    (hF : RealConvergent (F : Filter Space)) (k : ℕ) :
    ℵ₀ < (ordinal (endpoint F k)).cof := by
  classical
  by_contra! hcount
  have heq : (ordinal (endpoint F k)).cof = ℵ₀ := hcount.antisymm
    (Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 (endpoint_isSuccLimit F k)))
  obtain ⟨a, ha, hcofinal⟩ := RudinDowker.exists_nat_cofinal_of_cof_eq_aleph0 heq
  let b : ℕ → Coordinate k := fun n ↦ coordinate k (a n) ((ha n).le.trans (ordinal_le _))
  have hb (n : ℕ) : b n < endpoint F k :=
    ordinal_lt_ordinal.1 (by simpa only [b, ordinal_coordinate] using ha n)
  have hlow : (⋂ n, {x : Space | x.coord k ≤ b n}ᶜ) ∈ F := hF.iInter_mem _
    (fun n ↦ (isClopen_coordinate_le k (b n)).compl)
    (fun n ↦ Ultrafilter.compl_mem_iff_notMem.2 (below_endpoint_not_mem F k (hb n)))
  obtain ⟨x, hxu, hxl⟩ := Filter.nonempty_of_mem (Filter.inter_mem (endpoint_cut_mem F k) hlow)
  have he : ordinal (x.coord k) = ordinal (endpoint F k) := by
    apply le_antisymm (ordinal_le_ordinal.2 hxu)
    by_contra! hlt
    obtain ⟨n, hn⟩ := hcofinal _ hlt
    apply mem_iInter.1 hxl n
    apply ordinal_le_ordinal.1
    simpa only [b, ordinal_coordinate] using hn
  have hc := x.cofinalities k
  rw [he, heq] at hc
  exact hc.false

/-- The coordinate endpoints of a real-convergent ultrafilter define an actual point. -/
def ultrafilterLimit (F : Ultrafilter Space) (hF : RealConvergent (F : Filter Space)) : Space :=
  ⟨endpoint F, endpoint_uncountable_cofinality F hF⟩

/-- The ultrafilter converges to its coordinatewise endpoint. -/
theorem le_nhds_ultrafilterLimit (F : Ultrafilter Space)
    (hF : RealConvergent (F : Filter Space)) :
    (F : Filter Space) ≤ 𝓝 (ultrafilterLimit F hF) := by
  rw [le_nhds_iff]
  intro U hxU hU
  obtain ⟨lower, hxlower, hlowerU⟩ := exists_box_self_subset hU hxU
  have hbox : box lower (ultrafilterLimit F hF).coord ∈ F := by
    have he : box lower (ultrafilterLimit F hF).coord =
        ⋂ k, ({x : Space | x.coord k ≤ endpoint F k} ∩
          {x : Space | x.coord k ≤ lower k}ᶜ) := by
      ext x
      simp only [box, mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_compl_iff,
        not_le, ultrafilterLimit, and_comm]
    rw [he]
    apply hF.iInter_mem
    · intro k
      exact (isClopen_coordinate_le k (endpoint F k)).inter
        (isClopen_coordinate_le k (lower k)).compl
    · intro k
      exact Filter.inter_mem (endpoint_cut_mem F k) (Ultrafilter.compl_mem_iff_notMem.2
        (below_endpoint_not_mem F k (hxlower k).1))
  exact mem_of_superset hbox hlowerU

instance : RealcompactSpace Space :=
  RealcompactSpace.of_real_ultrafilters (fun F hF ↦
    ⟨ultrafilterLimit F hF, le_nhds_ultrafilterLimit F hF⟩)

/-- The unrestricted carrier is the actual Hewitt realcompactification of the
original Rudin space. -/
def hewittHomeomorph : Space ≃ₜ HewittRealcompactification RudinDowker.Space :=
  HewittRealcompactification.homeomorph inclusion isEmbedding_inclusion.continuous
    denseRange_inclusion realExtension realExtension_inclusion

/-- The identification sends each original point to its canonical evaluation point. -/
theorem hewittHomeomorph_inclusion (x : RudinDowker.Space) :
    hewittHomeomorph (inclusion x) = HewittRealcompactification.unit x :=
  HewittRealcompactification.homeomorph_apply_inclusion inclusion isEmbedding_inclusion.continuous
    denseRange_inclusion realExtension realExtension_inclusion x

end TopologyByExample.RudinRealcompactification
end

/-! ## Properness and cardinality of Rudin's realcompactification -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal
open TopologyByExample.RudinDowker

namespace TopologyByExample.RudinRealcompactification

/-- The all-top endpoint belongs to the unrestricted space. -/
def topPoint : Space := ⟨top, fun n ↦ by
  rw [RudinDowker.cof_top]
  exact Cardinal.aleph0_lt_aleph.2 (by positivity)⟩

/-- The all-top endpoint violates every finite uniform cofinality bound. -/
theorem topPoint_not_mem_range : topPoint ∉ range inclusion := by
  rintro ⟨x, hx⟩
  obtain ⟨i, hi⟩ := x.cofinalities
  have he : x.coord i = top i := congrFun (congrArg Space.coord hx) i
  have hc : Cardinal.aleph (i + 1) < Cardinal.aleph i := by
    simpa only [he, RudinDowker.cof_top] using (hi i).2
  exact (Cardinal.aleph.monotone le_self_add).not_gt hc

/-- The original Rudin space is not realcompact. -/
theorem not_realcompactSpace_original : ¬RealcompactSpace RudinDowker.Space := by
  intro h
  let := h
  let e : Space → C(RudinDowker.Space, ℝ) → ℝ :=
    HewittRealcompactification.comparison realExtension
  have he : Continuous e := HewittRealcompactification.continuous_comparison realExtension
  have hcomp : e ∘ inclusion = realEvaluation := by
    funext x f
    exact realExtension_inclusion f x
  have hclosed : IsClosedEmbedding (e ∘ inclusion) :=
    hcomp ▸ RealcompactSpace.isClosedEmbedding_realEvaluation
  have hp := isProperMap_of_comp_of_t2 isEmbedding_inclusion.continuous he hclosed.isProperMap
  have hrange : range inclusion = univ :=
    (hp.isClosedMap.isClosed_range.closure_eq).symm.trans denseRange_inclusion.closure_eq
  exact topPoint_not_mem_range (hrange.symm ▸ mem_univ topPoint)

/-- The unrestricted space has the same cardinality as the original Rudin space. -/
theorem cardinality_eq_original : Cardinal.mk Space = Cardinal.mk RudinDowker.Space := by
  apply le_antisymm
  · rw [RudinDowker.cardinality]
    exact (Cardinal.mk_le_of_injective (fun x y h ↦ Space.ext h)).trans cardinal_ambient_le
  · exact Cardinal.mk_le_of_injective inclusion_injective

/-- The exact cardinality of the realcompactification is `ℵ_ω ^ ℵ₀`. -/
theorem cardinality : Cardinal.mk Space = Cardinal.aleph.{0} ω ^ ℵ₀ :=
  cardinality_eq_original.trans RudinDowker.cardinality

/-- The realcompactification is not smaller than the continuum. -/
theorem not_cardinality_less_than_continuum : ¬Cardinal.mk Space < Cardinal.continuum := by
  rw [cardinality_eq_original]
  exact RudinDowker.continuum_le_cardinal.not_gt

/-- Equality to the continuum is precisely the large-continuum comparison. -/
theorem cardinal_eq_continuum_iff :
    Cardinal.mk Space = Cardinal.continuum.{0} ↔ Cardinal.aleph.{0} ω ≤ Cardinal.continuum := by
  rw [cardinality_eq_original]
  exact RudinDowker.cardinal_eq_continuum_iff

/-- The bound by the continuum's power set is precisely its corresponding comparison. -/
theorem cardinal_le_two_power_continuum_iff :
    Cardinal.mk Space ≤ 2 ^ Cardinal.continuum.{0} ↔
      Cardinal.aleph.{0} ω ≤ 2 ^ Cardinal.continuum := by
  rw [cardinality_eq_original]
  exact RudinDowker.cardinal_le_two_power_continuum_iff

/-- The positive continuum case. -/
theorem cardinalityContinuum_of_alephOmega_le
    (h : Cardinal.aleph.{0} ω ≤ Cardinal.continuum) : Cardinal.mk Space = Cardinal.continuum :=
  cardinal_eq_continuum_iff.2 h

/-- The negative continuum case. -/
theorem not_cardinalityContinuum_of_not_alephOmega_le
    (h : ¬Cardinal.aleph.{0} ω ≤ Cardinal.continuum) : ¬Cardinal.mk Space = Cardinal.continuum :=
  fun he ↦ h (cardinal_eq_continuum_iff.1 he)

/-- The positive power-set case. -/
theorem cardinalityAtMostPowerContinuum_of_alephOmega_le
    (h : Cardinal.aleph.{0} ω ≤ 2 ^ Cardinal.continuum) :
    Cardinal.mk Space ≤ 2 ^ Cardinal.continuum := cardinal_le_two_power_continuum_iff.2 h

/-- The negative power-set case. -/
theorem not_cardinalityAtMostPowerContinuum_of_not_alephOmega_le
    (h : ¬Cardinal.aleph.{0} ω ≤ 2 ^ Cardinal.continuum) :
    ¬Cardinal.mk Space ≤ 2 ^ Cardinal.continuum :=
  fun he ↦ h (cardinal_le_two_power_continuum_iff.1 he)

end TopologyByExample.RudinRealcompactification
end

/-! ## Cell suprema and clopen coordinate patterns in the unrestricted space -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal
open TopologyByExample.RudinDowker

namespace TopologyByExample.RudinRealcompactification

/-- The coordinatewise ordinal supremum of a subset. -/
def upperOrdinal (U : Set Space) (k : ℕ) : Ordinal.{0} := ⨆ x : U, ordinal (x.val.coord k)

/-- The supremum stays below the prescribed coordinate bound. -/
theorem upperOrdinal_le (U : Set Space) (k : ℕ) : upperOrdinal U k ≤ Ordinal.omega (k + 1) :=
  Ordinal.iSup_le fun _ ↦ ordinal_le _

/-- The ambient coordinate function of suprema. -/
def upper (U : Set Space) : Ambient :=
  fun k ↦ coordinate k (upperOrdinal U k) (upperOrdinal_le U k)

@[simp]
theorem ordinal_upper (U : Set Space) (k : ℕ) : ordinal (upper U k) = upperOrdinal U k :=
  ordinal_coordinate k (upperOrdinal U k) (upperOrdinal_le U k)

/-- Every point of a subset lies below its coordinatewise supremum. -/
theorem coord_le_upper {U : Set Space} {x : Space} (hx : x ∈ U) (k : ℕ) :
    x.coord k ≤ upper U k := by
  apply ordinal_le_ordinal.1
  rw [ordinal_upper]
  exact Ordinal.le_iSup (fun x : U ↦ ordinal (x.val.coord k)) ⟨x, hx⟩

/-- Coordinatewise suprema respect inclusion. -/
theorem upper_mono {U V : Set Space} (hUV : U ⊆ V) (k : ℕ) : upper U k ≤ upper V k := by
  apply ordinal_le_ordinal.1
  simp only [ordinal_upper, upperOrdinal]
  apply Ordinal.iSup_le
  intro x
  exact Ordinal.le_iSup (fun y : V ↦ ordinal (y.val.coord k)) ⟨x.val, hUV x.property⟩

/-- Any coordinate bound for every point bounds the coordinate supremum. -/
theorem upper_le_of_forall {U : Set Space} {k : ℕ} {a : Coordinate k}
    (h : ∀ x ∈ U, x.coord k ≤ a) : upper U k ≤ a := by
  apply ordinal_le_ordinal.1
  rw [ordinal_upper]
  exact Ordinal.iSup_le fun x ↦ ordinal_le_ordinal.2 (h x.val x.property)

/-- Every coordinate supremum of a nonempty subset is a limit ordinal. -/
theorem isSuccLimit_upperOrdinal {U : Set Space} (hU : U.Nonempty) (k : ℕ) :
    Order.IsSuccLimit (upperOrdinal U k) := by
  rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
  constructor
  · obtain ⟨x, hx⟩ := hU
    have hp : 0 < ordinal (x.coord k) := by
      simpa only [zero, ordinal_coordinate] using ordinal_lt_ordinal.2 (zero_lt_coord x k)
    exact (hp.trans_le (Ordinal.le_iSup (fun x : U ↦ ordinal (x.val.coord k)) ⟨x, hx⟩)).ne'
  · intro a ha
    obtain ⟨x, hx⟩ := Ordinal.lt_iSup_iff.1 ha
    have hl : Order.IsSuccLimit (ordinal (x.val.coord k)) :=
      Ordinal.one_lt_cof_iff.1 (Cardinal.one_lt_aleph0.trans (x.val.cofinalities k))
    exact (hl.succ_lt hx).trans_le (Ordinal.le_iSup (fun x : U ↦ ordinal (x.val.coord k)) x)

/-- A coordinate supremum of a nonempty subset has at least countable cofinality. -/
theorem aleph0_le_cof_upper {U : Set Space} (hU : U.Nonempty) (k : ℕ) :
    ℵ₀ ≤ (ordinal (upper U k)).cof := by
  rw [ordinal_upper, Ordinal.aleph0_le_cof_iff, Ordinal.one_lt_cof_iff]
  exact isSuccLimit_upperOrdinal hU k

/-- Points with the same weak-coordinate-cut pattern as a given point. -/
def coordinatePattern (f : Ambient) (x : Space) : Set Space :=
  {y | ∀ k, y.coord k ≤ f k ↔ x.coord k ≤ f k}

/-- Coordinate-cut pattern cells are open, using the P-space property. -/
theorem isOpen_coordinatePattern (f : Ambient) (x : Space) : IsOpen (coordinatePattern f x) := by
  classical
  have he : coordinatePattern f x = ⋂ k,
      if x.coord k ≤ f k then {y : Space | y.coord k ≤ f k}
        else {y : Space | y.coord k ≤ f k}ᶜ := by
    ext y
    simp only [coordinatePattern, mem_ofPred_eq, mem_iInter]
    apply forall_congr'
    intro k
    by_cases hk : x.coord k ≤ f k <;> simp [hk]
  rw [he]
  apply PSpace.isOpen_iInter
  intro k
  split_ifs
  · exact (isClopen_coordinate_le _ _).isOpen
  · exact (isClopen_coordinate_le _ _).isClosed.isOpen_compl

/-- Each point belongs to its own pattern cell. -/
theorem mem_coordinatePattern (f : Ambient) (x : Space) : x ∈ coordinatePattern f x :=
  fun _ ↦ Iff.rfl

/-- Coordinate pattern cells are equal or disjoint. -/
theorem coordinatePattern_eq_or_disjoint (f : Ambient) (x y : Space) :
    coordinatePattern f x = coordinatePattern f y ∨
      Disjoint (coordinatePattern f x) (coordinatePattern f y) := by
  by_cases h : (coordinatePattern f x ∩ coordinatePattern f y).Nonempty
  · obtain ⟨z, hz, hz'⟩ := h
    left
    ext w
    constructor
    · intro hw k
      exact (hw k).trans ((hz k).symm.trans (hz' k))
    · intro hw k
      exact (hw k).trans ((hz' k).symm.trans (hz k))
  · right
    exact disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h)

end TopologyByExample.RudinRealcompactification
end

/-! ## Local refinements of open covers in the unrestricted Rudin space -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal
open TopologyByExample.RudinDowker

namespace TopologyByExample.RudinRealcompactification

variable {ι : Type*} (cover : ι → Set Space)

/-- A cell is good when it is contained in a member of the given cover. -/
def CoverGood (U : Set Space) : Prop := ∃ i, U ⊆ cover i

/-- The local refinement structure with coordinate-supremum ranks. -/
abbrev CoverRefinement (U : Set Space) :=
  OrdinalOpenRefinement.LocalRefinement (CoverGood cover) upperOrdinal U

/-- Countable-cofinality suprema give disjoint strips of strictly smaller rank. -/
theorem nonempty_coverRefinement_of_countable {U : Set Space} (hU : IsOpen U)
    (hne : U.Nonempty) (k : ℕ) (hcof : (ordinal (upper U k)).cof ≤ ℵ₀) :
    Nonempty (CoverRefinement cover U) := by
  classical
  have heq : (ordinal (upper U k)).cof = ℵ₀ :=
    hcof.antisymm (aleph0_le_cof_upper hne k)
  obtain ⟨a, ha, hcofinal⟩ := RudinDowker.exists_nat_cofinal_of_cof_eq_aleph0 heq
  let b : ℕ → Coordinate k := fun n ↦ coordinate k (a n) ((ha n).le.trans (ordinal_le _))
  have hb (n : ℕ) : b n < upper U k := by
    apply ordinal_lt_ordinal.1
    simpa only [b, ordinal_coordinate] using ha n
  have hcover (x : U) : ∃ n, x.val.coord k ≤ b n := by
    have hxlt : ordinal (x.val.coord k) < ordinal (upper U k) := by
      apply lt_of_le_of_ne (ordinal_le_ordinal.2 (coord_le_upper x.property k))
      intro hxeq
      have hc := x.val.cofinalities k
      rw [hxeq, heq] at hc
      exact hc.false
    obtain ⟨n, hn⟩ := hcofinal _ hxlt
    exact ⟨n, ordinal_le_ordinal.1 (by simpa only [b, ordinal_coordinate] using hn)⟩
  let index (x : U) : ℕ := Nat.find (hcover x)
  let strip (n : ℕ) : Set Space :=
    {x | x.coord k ≤ b n} ∩ ⋂ m : {m : ℕ // m < n}, {x | x.coord k ≤ b m.val}ᶜ
  have hstripOpen (n : ℕ) : IsOpen (strip n) :=
    (isClopen_coordinate_le k (b n)).isOpen.inter (PSpace.isOpen_iInter _
      (fun m ↦ (isClopen_coordinate_le k (b m.val)).isClosed.isOpen_compl))
  have hxstrip (x : U) : x.val ∈ strip (index x) := by
    refine ⟨Nat.find_spec (hcover x), mem_iInter.2 ?_⟩
    intro m
    exact Nat.find_min (hcover x) m.property
  have hdisj {n m : ℕ} (hnm : n ≠ m) : Disjoint (strip n) (strip m) := by
    rw [disjoint_left]
    intro x hx hy
    rcases lt_or_gt_of_ne hnm with h | h
    · exact (mem_iInter.1 hy.2 ⟨n, h⟩) hx.1
    · exact (mem_iInter.1 hx.2 ⟨m, h⟩) hy.1
  let V : U → Set Space := fun x ↦ U ∩ strip (index x)
  refine ⟨{
    cell := V
    isOpen := fun x ↦ hU.inter (hstripOpen _)
    mem := fun x ↦ ⟨x.property, hxstrip x⟩
    subset := fun _ ↦ inter_subset_left
    eq_or_disjoint := ?_
    progress := ?_ }⟩
  · intro x y
    by_cases he : index x = index y
    · exact Or.inl (congrArg (fun n ↦ U ∩ strip n) he)
    · exact Or.inr ((hdisj he).mono inter_subset_right inter_subset_right)
  · intro x _
    have hbound : upper (V x) k ≤ b (index x) := upper_le_of_forall (fun _ hy ↦ hy.2.1)
    refine ⟨k, ?_⟩
    simpa only [ordinal_upper] using ordinal_lt_ordinal.2 (hbound.trans_lt (hb _))

/-- Uncountable-cofinality suprema define a covered endpoint; its cone is good,
and every other pattern has a smaller coordinate rank. -/
theorem nonempty_coverRefinement_of_uncountable
    (hcover : ∀ x : Space, ∃ i, x ∈ cover i) (hopen : ∀ i, IsOpen (cover i))
    {U : Set Space} (hU : IsOpen U) (ht : ∀ k, ℵ₀ < (ordinal (upper U k)).cof) :
    Nonempty (CoverRefinement cover U) := by
  classical
  let t : Space := ⟨upper U, ht⟩
  obtain ⟨i, hi⟩ := hcover t
  obtain ⟨f, htf, hcone⟩ := exists_box_self_subset (hopen i) hi
  let V : U → Set Space := fun x ↦ U ∩ coordinatePattern f x.val
  refine ⟨{
    cell := V
    isOpen := fun x ↦ hU.inter (isOpen_coordinatePattern f x.val)
    mem := fun x ↦ ⟨x.property, mem_coordinatePattern f x.val⟩
    subset := fun _ ↦ inter_subset_left
    eq_or_disjoint := ?_
    progress := ?_ }⟩
  · intro x y
    rcases coordinatePattern_eq_or_disjoint f x.val y.val with he | hd
    · exact Or.inl (congrArg (U ∩ ·) he)
    · exact Or.inr (hd.mono inter_subset_right inter_subset_right)
  · intro x hbad
    have hsome : ∃ k, x.val.coord k ≤ f k := by
      by_contra! hnone
      apply hbad
      refine ⟨i, fun y hy ↦ hcone ?_⟩
      intro k
      refine ⟨?_, coord_le_upper hy.1 k⟩
      exact lt_of_not_ge (fun h ↦ (hnone k).not_ge ((hy.2 k).1 h))
    obtain ⟨k, hk⟩ := hsome
    have hbound : upper (V x) k ≤ f k := upper_le_of_forall (fun _ hy ↦ (hy.2 k).2 hk)
    refine ⟨k, ?_⟩
    simpa only [t, ordinal_upper] using ordinal_lt_ordinal.2 (hbound.trans_lt (htf k).1)

/-- Every open cell has a local cover refinement with progress on each bad piece. -/
theorem nonempty_coverRefinement
    (hcover : ∀ x : Space, ∃ i, x ∈ cover i) (hopen : ∀ i, IsOpen (cover i))
    {U : Set Space} (hU : IsOpen U) : Nonempty (CoverRefinement cover U) := by
  classical
  by_cases hne : U.Nonempty
  · by_cases hcount : ∃ k, (ordinal (upper U k)).cof ≤ ℵ₀
    · obtain ⟨k, hk⟩ := hcount
      exact nonempty_coverRefinement_of_countable cover hU hne k hk
    · push Not at hcount
      exact nonempty_coverRefinement_of_uncountable cover hcover hopen hU hcount
  · refine ⟨{
      cell := fun _ ↦ ∅
      isOpen := fun _ ↦ isOpen_empty
      mem := fun x ↦ False.elim (hne ⟨x.val, x.property⟩)
      subset := fun _ ↦ empty_subset _
      eq_or_disjoint := fun _ _ ↦ Or.inl rfl
      progress := fun x _ ↦ False.elim (hne ⟨x.val, x.property⟩) }⟩

/-- The ordinal-refinement data attached to an arbitrary open cover. -/
def coverData (hcover : ∀ x : Space, ∃ i, x ∈ cover i) (hopen : ∀ i, IsOpen (cover i)) :
    OrdinalOpenRefinement.Data Space where
  Good := CoverGood cover
  rank := upperOrdinal
  rank_mono h k := by simpa only [ordinal_upper] using ordinal_le_ordinal.2 (upper_mono h k)
  refine U hU := Classical.choice (nonempty_coverRefinement cover hcover hopen hU)

end TopologyByExample.RudinRealcompactification
end

/-! ## Disjoint open refinements in Rudin's realcompactification -/

noncomputable section
open Set Topology
open scoped Cardinal Ordinal
open TopologyByExample.RudinDowker

namespace TopologyByExample.RudinRealcompactification

/-- Every countable collection of countable ordinal stages has a strict upper bound. -/
theorem countable_stages_bounded (a : ℕ → Index 0) : ∃ b, ∀ n, a n < b :=
  exists_index_above (n := 0) (by simp) a

/-- Every open cover admits an open partition subordinate to it. -/
theorem exists_open_partition_refinement {ι : Type*} (cover : ι → Set Space)
    (hcover : ∀ x : Space, ∃ i, x ∈ cover i) (hopen : ∀ i, IsOpen (cover i)) :
    ∃ p : OrdinalOpenRefinement.OpenPartition Space, ∀ x, ∃ i, p.cell x ⊆ cover i := by
  let D := coverData cover hcover hopen
  let p := OrdinalOpenRefinement.goodPartition D countable_stages_bounded
  exact ⟨p, OrdinalOpenRefinement.goodPartition_good D countable_stages_bounded⟩

instance : ParacompactSpace Space where
  locallyFinite_refinement ι cover hopen hcover := by
    obtain ⟨p, hp⟩ := exists_open_partition_refinement cover
      (iUnion_eq_univ_iff.1 hcover) hopen
    refine ⟨range p.cell, (fun U ↦ U.val), ?_, p.iUnion_cells, p.locallyFinite_cells, ?_⟩
    · rintro ⟨U, x, rfl⟩
      exact p.isOpen x
    · rintro ⟨U, x, rfl⟩
      exact hp x

end TopologyByExample.RudinRealcompactification
end

/-! ## The stationary cofinality-`ω₁` part of `ω₂` -/

noncomputable section
open Set Order
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

instance (n : ℕ) : IsRegularCardinalOrder (Index n) where
  type_lt_le_ord_cof := by
    simp only [Index, Ordinal.type_toType, Ordinal.cof_toType,
      Cardinal.cof_omega_add_one, Cardinal.ord_aleph, le_refl]

/-- The natural inclusion of the first uncountable initial segment into the second. -/
def liftIndex (a : Index 0) : Index 1 := Ordinal.ToType.mk
  ⟨a.toOrd, a.toOrd.property.trans (Ordinal.omega_strictMono (by norm_num))⟩

/-- This inclusion preserves strict order. -/
theorem liftIndex_strictMono : StrictMono liftIndex := by
  intro a b hab
  apply Ordinal.ToType.mk.strictMono
  exact Ordinal.ToType.mk.symm.strictMono hab

/-- Ordinals of cofinality `ℵ₁` below `ω₂`. -/
def cofinalityOne : Set (Index 1) := {a | (a.toOrd : Ordinal.{0}).cof = ℵ₁}

/-- The cofinality-`ℵ₁` ordinals are stationary in `ω₂`. -/
theorem isStationary_cofinalityOne : IsStationary cofinalityOne := by
  intro C hC
  let d : Index 0 → Index 1 := fun a ↦ (Order.enum C hC.isCofinal (liftIndex a)).val
  have hd : StrictMono d :=
    (Subtype.strictMono_coe _).comp
      ((Order.enum C hC.isCofinal).strictMono.comp liftIndex_strictMono)
  let o : Ordinal.{0} := ⨆ a, (d a).toOrd.val
  have ho : o < Ordinal.omega 2 := by
    apply Ordinal.iSup_lt_of_lt_cof (f := fun a : Index 0 ↦ (d a).toOrd.val)
    · have hcof : (Ordinal.omega 2).cof = Cardinal.aleph 2 := by
        simpa only [one_add_one_eq_two] using Cardinal.cof_omega_add_one (1 : Ordinal.{0})
      rw [hcof, cardinal_index]
      exact Cardinal.aleph.strictMono (by norm_num)
    · intro a
      exact (d a).toOrd.property
  let p : Index 1 := Ordinal.ToType.mk ⟨o, ho⟩
  have hp : (p.toOrd : Ordinal.{0}) = o := by simp only [p, Ordinal.ToType.toOrd,
    OrderIso.symm_apply_apply]
  refine ⟨p, ?_, ?_⟩
  · change (p.toOrd : Ordinal.{0}).cof = ℵ₁
    rw [hp]
    have hdo : StrictMono (fun a : Index 0 ↦ (d a).toOrd.val) :=
      fun _ _ hab ↦ Ordinal.ToType.mk.symm.strictMono (hd hab)
    simpa only [Nat.cast_zero, zero_add] using cof_iSup_index hdo
  · apply hC.isLUB_mem (t := range d)
    · rintro _ ⟨a, rfl⟩
      exact (Order.enum C hC.isCofinal (liftIndex a)).property
    · exact range_nonempty _
    · constructor
      · rintro _ ⟨a, rfl⟩
        apply Ordinal.ToType.mk.symm.le_iff_le.1
        change (d a).toOrd.val ≤ p.toOrd.val
        rw [hp]
        exact Ordinal.le_iSup _ a
      · intro q hq
        apply Ordinal.ToType.mk.symm.le_iff_le.1
        change p.toOrd.val ≤ q.toOrd.val
        rw [hp]
        exact Ordinal.iSup_le fun a ↦ Ordinal.ToType.mk.symm.monotone (hq (mem_range_self a))

end TopologyByExample.RudinDowker
end

/-! ## The two-coordinate subspaces of Rudin's space -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- Change the second and third coordinates, keeping all the others equal to `ω₁`. -/
def pairPoint (a b : Ordinal.{0}) (ha : a ≤ Ordinal.omega 2) (hb : b ≤ Ordinal.omega 2)
    (hca : ℵ₀ < a.cof) (hcb : ℵ₀ < b.cof) : Space :=
  replaceCoordinate (replaceCoordinate constantOmegaOne 1 (coordinate 1 a ha)
    ((ordinal_coordinate 1 a ha).symm ▸ hca)) 2
    (coordinate 2 b (hb.trans (Ordinal.omega.monotone le_self_add)))
    ((ordinal_coordinate 2 b _).symm ▸ hcb)

@[simp]
theorem ordinal_pairPoint_one (a b : Ordinal.{0}) (ha hb hca hcb) :
    ordinal ((pairPoint a b ha hb hca hcb).coord 1) = a := by
  simp only [pairPoint, replaceCoordinate, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2),
    Function.update_self]
  exact ordinal_coordinate _ _ _

@[simp]
theorem ordinal_pairPoint_two (a b : Ordinal.{0}) (ha hb hca hcb) :
    ordinal ((pairPoint a b ha hb hca hcb).coord 2) = b := by
  simp only [pairPoint, replaceCoordinate, Function.update_self]
  exact ordinal_coordinate _ _ _

/-- All untouched coordinates remain at the first uncountable ordinal. -/
theorem pairPoint_coord_of_ne (a b : Ordinal.{0}) (ha hb hca hcb) {n : ℕ}
    (hn1 : n ≠ 1) (hn2 : n ≠ 2) :
    (pairPoint a b ha hb hca hcb).coord n = constantOmegaOne.coord n := by
  simp only [pairPoint, replaceCoordinate, Function.update_of_ne hn1,
    Function.update_of_ne hn2]

/-- Membership of a two-coordinate point in a self-bounded box. -/
theorem pairPoint_mem_box {p : Space} {lower : Ambient} (hp : p ∈ box lower p.coord)
    (hother : ∀ n, n ≠ 1 → n ≠ 2 → p.coord n = constantOmegaOne.coord n)
    (a b : Ordinal.{0}) (ha hb hca hcb)
    (haL : ordinal (lower 1) < a) (haU : a ≤ ordinal (p.coord 1))
    (hbL : ordinal (lower 2) < b) (hbU : b ≤ ordinal (p.coord 2)) :
    pairPoint a b ha hb hca hcb ∈ box lower p.coord := by
  intro n
  by_cases hn1 : n = 1
  · subst n
    constructor <;> first | apply ordinal_lt_ordinal.1 | apply ordinal_le_ordinal.1
    · simpa only [ordinal_pairPoint_one] using haL
    · simpa only [ordinal_pairPoint_one] using haU
  · by_cases hn2 : n = 2
    · subst n
      constructor <;> first | apply ordinal_lt_ordinal.1 | apply ordinal_le_ordinal.1
      · simpa only [ordinal_pairPoint_two] using hbL
      · simpa only [ordinal_pairPoint_two] using hbU
    · rw [pairPoint_coord_of_ne _ _ _ _ _ _ hn1 hn2, ← hother n hn1 hn2]
      exact hp n

/-- Strict comparison of two coordinates is open. -/
theorem isOpen_ordinal_lt (m n : ℕ) :
    IsOpen {x : Space | ordinal (x.coord m) < ordinal (x.coord n)} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change ordinal (x.coord m) < ordinal (x.coord n) at hx
  let c : Coordinate n := coordinate n (ordinal (x.coord m)) (hx.le.trans (ordinal_le _))
  let lower : Ambient := Function.update zero n c
  have hxl : x ∈ box lower x.coord := by
    intro k
    by_cases hkn : k = n
    · subst k
      refine ⟨?_, le_rfl⟩
      apply ordinal_lt_ordinal.1
      simpa only [lower, Function.update_self, c, ordinal_coordinate] using hx
    · simpa only [lower, Function.update_of_ne hkn] using mem_box_zero_self x k
  apply mem_of_superset ((isOpen_box lower x.coord).mem_nhds hxl)
  intro y hy
  have hlo : ordinal (x.coord m) < ordinal (y.coord n) := by
    have h := ordinal_lt_ordinal.2 ((hy n).1)
    simpa only [lower, Function.update_self, c, ordinal_coordinate] using h
  exact (ordinal_le_ordinal.2 ((hy m).2)).trans_lt hlo

/-- A specified coordinate value is a closed condition. -/
theorem isClosed_coordinate_eq (n : ℕ) (a : Coordinate n) :
    IsClosed {x : Space | x.coord n = a} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  change x.coord n ≠ a at hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · apply mem_of_superset ((isClopen_coordinate_le n (x.coord n)).isOpen.mem_nhds
      (show x.coord n ≤ x.coord n from le_rfl))
    intro y hy hyeq
    change y.coord n ≤ x.coord n at hy
    change y.coord n = a at hyeq
    exact hlt.not_ge (hyeq ▸ hy)
  · apply mem_of_superset ((isClopen_coordinate_le n a).isClosed.isOpen_compl.mem_nhds
      (not_le.2 hgt))
    intro y hy hyeq
    change ¬y.coord n ≤ a at hy
    change y.coord n = a at hyeq
    exact hy (hyeq ▸ le_rfl)

/-- Uncountable-cofinality ordinals are cofinal below `ω₂`. -/
theorem exists_cofinality_one_below_omegaTwo {a : Ordinal.{0}} (ha : a < Ordinal.omega 2) :
    ∃ b : Ordinal.{0}, a < b ∧ b < Ordinal.omega 2 ∧ b.cof = ℵ₁ := by
  refine ⟨a + ω₁, lt_add_of_pos_right _ (Ordinal.omega_pos _),
    Ordinal.isPrincipal_add_omega 2 ha (Ordinal.omega_strictMono (by norm_num)), ?_⟩
  rw [Ordinal.cof_add _ (Ordinal.omega_pos _).ne', Cardinal.cof_omega_one]

end TopologyByExample.RudinDowker
end

/-! ## Rudin's space is not extremally disconnected -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- The second initial ordinal has uncountable cofinality. -/
theorem uncountable_cofinality_omegaTwo : ℵ₀ < (Ordinal.omega.{0} 2).cof := by
  have he : (Ordinal.omega 2).cof = Cardinal.aleph 2 := by
    simpa only [one_add_one_eq_two] using Cardinal.cof_omega_add_one (1 : Ordinal.{0})
  rw [he]
  exact Cardinal.aleph0_lt_aleph.2 (by norm_num)

/-- The point at the top of the two selected `ω₂` coordinates. -/
def pairTop : Space := pairPoint (Ordinal.omega 2) (Ordinal.omega 2) le_rfl le_rfl
  uncountable_cofinality_omegaTwo uncountable_cofinality_omegaTwo

/-- Both strict coordinate inequalities occur in every neighbourhood of the two-coordinate top. -/
theorem pairTop_mem_closure_comparisons :
    pairTop ∈ closure {x : Space | ordinal (x.coord 1) < ordinal (x.coord 2)} ∧
      pairTop ∈ closure {x : Space | ordinal (x.coord 2) < ordinal (x.coord 1)} := by
  have hmeet (U : Set Space) (hU : IsOpen U) (hpU : pairTop ∈ U) :
      (U ∩ {x : Space | ordinal (x.coord 1) < ordinal (x.coord 2)}).Nonempty ∧
      (U ∩ {x : Space | ordinal (x.coord 2) < ordinal (x.coord 1)}).Nonempty := by
    obtain ⟨lower, hp, hbox⟩ := exists_box_self_subset hU hpU
    have h1 : ordinal (lower 1) < Ordinal.omega 2 := by
      simpa only [pairTop, ordinal_pairPoint_one] using ordinal_lt_ordinal.2 ((hp 1).1)
    have h2 : ordinal (lower 2) < Ordinal.omega 2 := by
      simpa only [pairTop, ordinal_pairPoint_two] using ordinal_lt_ordinal.2 ((hp 2).1)
    obtain ⟨a, haL, haU, hca⟩ := exists_cofinality_one_below_omegaTwo (max_lt h1 h2)
    obtain ⟨b, hab, hbU, hcb⟩ := exists_cofinality_one_below_omegaTwo haU
    have ha : ℵ₀ < a.cof := hca ▸ Cardinal.aleph0_lt_aleph_one
    have hb : ℵ₀ < b.cof := hcb ▸ Cardinal.aleph0_lt_aleph_one
    have hother : ∀ n, n ≠ 1 → n ≠ 2 → pairTop.coord n = constantOmegaOne.coord n :=
      fun _ hn1 hn2 ↦ pairPoint_coord_of_ne _ _ _ _ _ _ hn1 hn2
    have hxy : pairPoint a b haU.le hbU.le ha hb ∈ U := by
      apply hbox
      apply pairPoint_mem_box hp hother
      · exact (le_max_left _ _).trans_lt haL
      · simpa only [pairTop, ordinal_pairPoint_one] using haU.le
      · exact ((le_max_right _ _).trans_lt haL).trans hab
      · simpa only [pairTop, ordinal_pairPoint_two] using hbU.le
    have hyx : pairPoint b a hbU.le haU.le hb ha ∈ U := by
      apply hbox
      apply pairPoint_mem_box hp hother
      · exact ((le_max_left _ _).trans_lt haL).trans hab
      · simpa only [pairTop, ordinal_pairPoint_one] using hbU.le
      · exact (le_max_right _ _).trans_lt haL
      · simpa only [pairTop, ordinal_pairPoint_two] using haU.le
    constructor
    · refine ⟨_, hxy, ?_⟩
      change ordinal ((pairPoint a b haU.le hbU.le ha hb).coord 1) <
        ordinal ((pairPoint a b haU.le hbU.le ha hb).coord 2)
      simpa only [ordinal_pairPoint_one, ordinal_pairPoint_two] using hab
    · refine ⟨_, hyx, ?_⟩
      change ordinal ((pairPoint b a hbU.le haU.le hb ha).coord 2) <
        ordinal ((pairPoint b a hbU.le haU.le hb ha).coord 1)
      simpa only [ordinal_pairPoint_one, ordinal_pairPoint_two] using hab
  constructor <;> rw [mem_closure_iff]
  · intro U hU hpU
    exact (hmeet U hU hpU).1
  · intro U hU hpU
    exact (hmeet U hU hpU).2

/-- Rudin's space is not extremally disconnected. -/
theorem not_extremallyDisconnected : ¬ExtremallyDisconnected Space := by
  intro h
  let := h
  have hd : Disjoint {x : Space | ordinal (x.coord 1) < ordinal (x.coord 2)}
      {x : Space | ordinal (x.coord 2) < ordinal (x.coord 1)} := by
    rw [disjoint_left]
    intro x hx hy
    change ordinal (x.coord 1) < ordinal (x.coord 2) at hx
    change ordinal (x.coord 2) < ordinal (x.coord 1) at hy
    exact hx.not_gt hy
  have hdc := ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen hd
    (isOpen_ordinal_lt 1 2) (isOpen_ordinal_lt 2 1)
  exact disjoint_left.1 hdc pairTop_mem_closure_comparisons.1 pairTop_mem_closure_comparisons.2

end TopologyByExample.RudinDowker
end
