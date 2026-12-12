/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerStageCurves
public import LeanPool.TopologyByExample.Theorems.MillerGlobalSeparator
public import LeanPool.TopologyByExample.Theorems.OrdinalCardinalities

/-!
# The CH transfinite recursion for Miller's biconnected set

Under the continuum hypothesis, we enumerate both the closed connected planar
separators of `MillerPlane.carrier` disjoint from a fixed countable dense seed
and the locally dense trace subsets of that seed along `OmegaOne`. A simultaneous
transfinite recursion using `MillerPlane.exists_stage_extension` selects a fresh
point in each separator (in pairwise distinct composants and avoiding all earlier
curves) together with a local curve whose trace in the final set is contained in
the corresponding trace subset.

The resulting planar subspace is dense in `carrier`, meets every composant
countably, is connected by the global connected-separator criterion, has a
non-two-colourable family of separating curves (hence is biconnected), has no
dispersion point, and is not completely metrizable.

This file was written by Gemini (Google's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace Cardinal

namespace TopologyByExample.MillerCH

open MillerPlane

/-- A fixed countable dense seed in the planar Miller continuum. -/
def seed : Set carrier :=
  (TopologicalSpace.exists_countable_dense carrier).choose

/-- The fixed seed is countable. -/
theorem seed_countable : seed.Countable :=
  (TopologicalSpace.exists_countable_dense carrier).choose_spec.1

/-- The fixed seed is dense in the planar continuum. -/
theorem seed_dense : Dense seed :=
  (TopologicalSpace.exists_countable_dense carrier).choose_spec.2

/-- The image of the fixed seed in the ambient plane. -/
def seedPlane : Set (ℝ × ℝ) :=
  (Subtype.val : carrier → ℝ × ℝ) '' seed

/-- The ambient plane image of the seed is countable. -/
theorem seedPlane_countable : seedPlane.Countable :=
  seed_countable.image Subtype.val

/-- Closed connected planar sets whose trace separates the carrier and that miss the seed. -/
def GoodSeparator : Type :=
  {B : Set (ℝ × ℝ) // IsClosed B ∧ IsPreconnected B ∧
    MillerTheory.SeparatingSet ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' B) ∧
    Disjoint B seedPlane}

/-- A horizontal line missing the countable seed provides a good separator. -/
theorem nonempty_goodSeparator : Nonempty GoodSeparator := by
  have hcnt : (Prod.snd '' seedPlane).Countable := seedPlane_countable.image Prod.snd
  obtain ⟨y₀, hy₀_not, hy₀_mem⟩ := (hcnt.dense_compl (𝕜 := ℝ)).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (by norm_num : (-1 : ℝ) < 1))
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 = y₀}
  have hBc : IsClosed B := isClosed_eq continuous_snd continuous_const
  have hBp : IsPreconnected B := by
    have hrange : range (fun x : ℝ ↦ (x, y₀)) = B := by
      ext ⟨x, y⟩
      simp [B, eq_comm]
    rw [← hrange, ← image_univ]
    exact isPreconnected_univ.image _ (continuous_id.prodMk continuous_const).continuousOn
  have hBs : MillerTheory.SeparatingSet ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' B) := by
    refine ⟨{p : carrier | p.val.2 < y₀}, {p : carrier | y₀ < p.val.2},
      isOpen_Iio.preimage (continuous_snd.comp continuous_subtype_val),
      isOpen_Ioi.preimage (continuous_snd.comp continuous_subtype_val),
      disjoint_left.mpr (fun p (h1 : p.val.2 < y₀) (h2 : y₀ < p.val.2) ↦ not_lt_of_gt h1 h2),
      ⟨verticalPoint ⟨0, zero_mem_cantorSet⟩ ⟨-1, by norm_num⟩, hy₀_mem.1⟩,
      ⟨verticalPoint ⟨0, zero_mem_cantorSet⟩ ⟨1, by norm_num⟩, hy₀_mem.2⟩, ?_⟩
    ext p
    simp only [mem_union, mem_ofPred_eq, mem_compl_iff, mem_preimage, B]
    exact ne_iff_lt_or_gt.symm
  have hBdis : Disjoint B seedPlane := by
    rw [disjoint_left]
    intro p hpB hpS
    exact hy₀_not ⟨p, hpS, hpB⟩
  exact ⟨⟨B, hBc, hBp, hBs, hBdis⟩⟩

/-- There are at most continuum many closed planar sets, hence at most continuum many
good separators. -/
theorem cardinal_goodSeparator : #GoodSeparator ≤ 𝔠 := by
  obtain ⟨B, hBc, _, hB⟩ := exists_countable_basis (ℝ × ℝ)
  have : Countable B := hBc.to_subtype
  let code : GoodSeparator → Set B := fun F ↦ {b | (b : Set (ℝ × ℝ)) ⊆ F.valᶜ}
  have hi : Function.Injective code := by
    intro F G he
    apply Subtype.ext
    apply compl_injective
    apply hB.eq_of_forall_subset_iff F.property.1.isOpen_compl G.property.1.isOpen_compl
    intro U hU
    exact Set.ext_iff.mp he ⟨U, hU⟩
  calc
    #GoodSeparator ≤ #(Set B) := Cardinal.mk_le_of_injective hi
    _ = 2 ^ #B := Cardinal.mk_set
    _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left two_ne_zero Cardinal.mk_le_aleph0
    _ = 𝔠 := Cardinal.two_power_aleph0

/-- Under CH, the good separators admit an `OmegaOne`-indexed enumeration. -/
theorem exists_separator_enumeration (hCH : continuum.{0} = aleph 1) :
    ∃ enumSep : OmegaOne → GoodSeparator, Function.Surjective enumSep := by
  have := nonempty_goodSeparator
  have hc : #GoodSeparator ≤ #OmegaOne := by
    rw [OrdinalCardinalities.omegaOne, ← hCH]
    exact cardinal_goodSeparator
  obtain ⟨e⟩ := hc
  exact ⟨Function.invFun e, (Function.leftInverse_invFun e.injective).surjective⟩

/-- A subset of the carrier is locally dense in some strip rectangle meeting a Cantor fibre. -/
def IsLocallyDenseInStrip (δ : Set carrier) : Prop :=
  ∃ (x : cantorSet) (l r c d : ℝ), l < (x : ℝ) ∧ (x : ℝ) < r ∧
    -1 ≤ c ∧ c < d ∧ d ≤ 1 ∧
    ∀ p : carrier, p.val ∈ Ioo l r ×ˢ Ioo c d → p ∈ closure δ

/-- Trace subsets of the fixed seed that are locally dense in some strip rectangle. -/
def GoodTrace : Type :=
  {δ : Set carrier // δ ⊆ seed ∧ IsLocallyDenseInStrip δ}

/-- The whole seed is a good trace. -/
theorem nonempty_goodTrace : Nonempty GoodTrace := by
  refine ⟨⟨seed, Subset.rfl, ⟨0, zero_mem_cantorSet⟩, -1, 1, -1, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro p _
    exact seed_dense p

/-- There are at most continuum many good trace subsets of the countable seed. -/
theorem cardinal_goodTrace : #GoodTrace ≤ 𝔠 := by
  have : Countable seed := seed_countable.to_subtype
  let code : GoodTrace → Set seed := fun δ ↦ (Subtype.val : seed → carrier) ⁻¹' δ.val
  have hi : Function.Injective code := by
    intro δ₁ δ₂ he
    apply Subtype.ext
    ext p
    constructor
    · intro hp
      have hmem : (⟨p, δ₁.property.1 hp⟩ : seed) ∈ code δ₁ := hp
      rw [he] at hmem
      exact hmem
    · intro hp
      have hmem : (⟨p, δ₂.property.1 hp⟩ : seed) ∈ code δ₂ := hp
      rw [← he] at hmem
      exact hmem
  calc
    #GoodTrace ≤ #(Set seed) := Cardinal.mk_le_of_injective hi
    _ = 2 ^ #seed := Cardinal.mk_set
    _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left two_ne_zero Cardinal.mk_le_aleph0
    _ = 𝔠 := Cardinal.two_power_aleph0

/-- Under CH, the good trace subsets admit an `OmegaOne`-indexed enumeration. -/
theorem exists_trace_enumeration (hCH : continuum.{0} = aleph 1) :
    ∃ enumTrace : OmegaOne → GoodTrace, Function.Surjective enumTrace := by
  have := nonempty_goodTrace
  have hc : #GoodTrace ≤ #OmegaOne := by
    rw [OrdinalCardinalities.omegaOne, ← hCH]
    exact cardinal_goodTrace
  obtain ⟨e⟩ := hc
  exact ⟨Function.invFun e, (Function.leftInverse_invFun e.injective).surjective⟩

/-- Output of one stage of the simultaneous CH recursion. -/
structure StagePair where
  /-- The fresh point chosen in the stage's separator. -/
  point : carrier
  /-- The local curve chosen for the stage's trace subset, promoted to `seedPlane`. -/
  curve : LocalCurve seedPlane
  /-- The chosen point lies outside the fixed seed. -/
  point_notMem_seed : point ∉ seed

/-- One transfinite stage selects a fresh point and a curve avoiding all earlier
points and the complement of the stage's trace subset inside the seed. -/
theorem exists_stage_step (enumSep : OmegaOne → GoodSeparator)
    (enumTrace : OmegaOne → GoodTrace) (a : OmegaOne)
    (old : ∀ b, b < a → StagePair) :
    ∃ out : StagePair,
      out.point.val ∈ (enumSep a).val ∧
      (∀ b (hb : b < a), out.point.val ∉ (old b hb).curve.curve) ∧
      (∀ b (hb : b < a), out.point ∉ composant (old b hb).point) ∧
      Disjoint out.curve.curve (insert out.point.val
        ((Subtype.val : carrier → ℝ × ℝ) '' (seed \ (enumTrace a).val) ∪
          range (fun b : Iio a ↦ (old b.val b.property).point.val))) := by
  have : Countable (Iio a) := (OmegaOne.countable_Iio a).to_subtype
  let B := enumSep a
  let δ := enumTrace a
  let history : Iio a → LocalCurve seedPlane := fun b ↦ (old b.val b.property).curve
  let D : Set carrier := range (fun b : Iio a ↦ (old b.val b.property).point)
  have hD : D.Countable := countable_range _
  have hδc : δ.val.Countable := seed_countable.mono δ.property.1
  have hδΔ : (Subtype.val : carrier → ℝ × ℝ) '' δ.val ⊆ seedPlane := image_mono δ.property.1
  let H : Set (ℝ × ℝ) :=
    (Subtype.val : carrier → ℝ × ℝ) '' (seed \ δ.val) ∪
      range (fun b : Iio a ↦ (old b.val b.property).point.val)
  have hH : H.Countable :=
    ((seed_countable.mono sdiff_subset).image _).union (countable_range _)
  have hδH : Disjoint ((Subtype.val : carrier → ℝ × ℝ) '' δ.val) H := by
    rw [disjoint_left]
    rintro _ ⟨q, hqδ, rfl⟩ (⟨r, ⟨_, hrnot⟩, hreq⟩ | ⟨b, hbeq⟩)
    · exact hrnot (Subtype.val_injective hreq ▸ hqδ)
    · exact (old b.val b.property).point_notMem_seed
        (Subtype.val_injective hbeq ▸ δ.property.1 hqδ)
  obtain ⟨x, l, r, c, d, hl, hr, hc, hcd, hd, hδdense⟩ := δ.property.2
  obtain ⟨p, J, hpB, hpJ, hpD, hJH, _⟩ :=
    exists_stage_extension B.property.1 B.property.2.1 B.property.2.2.1 B.property.2.2.2
      history hD hδc hδΔ hH hδH x hl hr hc hcd hd hδdense
  have hp_notMem_seed : p ∉ seed := by
    intro hpS
    exact B.property.2.2.2.notMem_of_mem_left hpB (mem_image_of_mem _ hpS)
  refine ⟨⟨p, J.mono hδΔ, hp_notMem_seed⟩, hpB, ?_, ?_, ?_⟩
  · intro b hb
    exact hpJ ⟨b, hb⟩
  · intro b hb
    exact hpD (old b hb).point ⟨⟨b, hb⟩, rfl⟩
  · simpa only [LocalCurve.curve_mono] using hJH

/-- The transfinite sequence of selected points and local curves. -/
def stages (enumSep : OmegaOne → GoodSeparator) (enumTrace : OmegaOne → GoodTrace) :
    OmegaOne → StagePair :=
  wellFounded_lt.fix fun a old ↦ (exists_stage_step enumSep enumTrace a old).choose

/-- Specification of the transfinite sequence at every countable ordinal stage. -/
theorem stages_spec (enumSep : OmegaOne → GoodSeparator) (enumTrace : OmegaOne → GoodTrace)
    (a : OmegaOne) :
    (stages enumSep enumTrace a).point.val ∈ (enumSep a).val ∧
      (∀ b < a, (stages enumSep enumTrace a).point.val ∉
        (stages enumSep enumTrace b).curve.curve) ∧
      (∀ b < a, (stages enumSep enumTrace a).point ∉
        composant (stages enumSep enumTrace b).point) ∧
      Disjoint (stages enumSep enumTrace a).curve.curve
        (insert (stages enumSep enumTrace a).point.val
          ((Subtype.val : carrier → ℝ × ℝ) '' (seed \ (enumTrace a).val) ∪
            range (fun b : Iio a ↦ (stages enumSep enumTrace b.val).point.val))) := by
  rw [stages, WellFounded.fix_eq]
  exact (exists_stage_step enumSep enumTrace a (fun b _ ↦ stages enumSep enumTrace b)).choose_spec

/-- The Miller subset built from fixed enumerations of separators and trace subsets. -/
def millerSetOf (enumSep : OmegaOne → GoodSeparator) (enumTrace : OmegaOne → GoodTrace) :
    Set carrier :=
  seed ∪ range (fun a ↦ (stages enumSep enumTrace a).point)

/-- The selected stage points are pairwise distinct. -/
theorem stages_point_injective (enumSep : OmegaOne → GoodSeparator)
    (enumTrace : OmegaOne → GoodTrace) :
    Function.Injective (fun a ↦ (stages enumSep enumTrace a).point) := by
  intro a b he
  dsimp only at he
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim ((stages_spec enumSep enumTrace b).2.2.1 a h
      (he ▸ mem_composant_self _))
  · exact h
  · exact False.elim ((stages_spec enumSep enumTrace a).2.2.1 b h
      (he.symm ▸ mem_composant_self _))

/-- The constructed subset is dense in the planar continuum. -/
theorem dense_millerSetOf (enumSep : OmegaOne → GoodSeparator)
    (enumTrace : OmegaOne → GoodTrace) :
    Dense (millerSetOf enumSep enumTrace) :=
  seed_dense.mono subset_union_left

/-- The constructed subset is nontrivial (in fact uncountable). -/
theorem nontrivial_millerSetOf (enumSep : OmegaOne → GoodSeparator)
    (enumTrace : OmegaOne → GoodTrace) :
    Nontrivial (millerSetOf enumSep enumTrace) := by
  have hunc : ¬Countable (millerSetOf enumSep enumTrace) := by
    intro hcnt
    let f : OmegaOne → millerSetOf enumSep enumTrace :=
      fun a ↦ ⟨(stages enumSep enumTrace a).point, Or.inr (mem_range_self a)⟩
    have hf : Function.Injective f := fun a b h ↦
      stages_point_injective enumSep enumTrace (congrArg Subtype.val h)
    have hO : Countable OmegaOne := Function.Injective.countable hf
    have hlt : aleph0 < #OmegaOne := by
      rw [OrdinalCardinalities.omegaOne]
      exact aleph0_lt_aleph_one
    exact hlt.not_ge (Cardinal.mk_le_aleph0_iff.mpr hO)
  by_contra h
  have : Subsingleton (millerSetOf enumSep enumTrace) := not_nontrivial_iff_subsingleton.mp h
  exact hunc inferInstance

/-- The constructed subset meets every composant of the planar continuum in a countable set. -/
theorem countable_composant_inter_millerSetOf (enumSep : OmegaOne → GoodSeparator)
    (enumTrace : OmegaOne → GoodTrace) (q : carrier) :
    (millerSetOf enumSep enumTrace ∩ composant q).Countable := by
  rw [millerSetOf, union_inter_distrib_right]
  refine (seed_countable.mono inter_subset_left).union ?_
  apply Set.Subsingleton.countable
  rintro p₁ ⟨⟨a, rfl⟩, hp₁⟩ p₂ ⟨⟨b, rfl⟩, hp₂⟩
  rcases lt_trichotomy a b with h | rfl | h
  · exact False.elim ((stages_spec enumSep enumTrace b).2.2.1 a h
      (indecomposable_carrier.mem_composant_trans (mem_composant_symm hp₁) hp₂))
  · rfl
  · exact False.elim ((stages_spec enumSep enumTrace a).2.2.1 b h
      (indecomposable_carrier.mem_composant_trans (mem_composant_symm hp₂) hp₁))

/-- Surjectivity of the separator enumeration makes the constructed subset connected. -/
theorem isPreconnected_millerSetOf (enumSep : OmegaOne → GoodSeparator)
    (enumTrace : OmegaOne → GoodTrace) (hSep : Function.Surjective enumSep) :
    IsPreconnected (millerSetOf enumSep enumTrace) := by
  apply isPreconnected_of_inter_closed_connected_separators isCompact_carrier
  intro B hBc hBp hBs
  by_cases hdis : Disjoint B seedPlane
  · obtain ⟨a, ha⟩ := hSep ⟨B, hBc, hBp, hBs, hdis⟩
    have hpB : (stages enumSep enumTrace a).point.val ∈ B := by
      have h := (stages_spec enumSep enumTrace a).1
      rwa [ha] at h
    exact ⟨(stages enumSep enumTrace a).point, Or.inr (mem_range_self a), hpB⟩
  · rw [not_disjoint_iff] at hdis
    obtain ⟨_, hpB, p, hpS, rfl⟩ := hdis
    exact ⟨p, Or.inl hpS, hpB⟩

/-- Every point of the constructed set lying on the `a`-th curve belongs to the `a`-th trace. -/
theorem mem_trace_of_mem_curve (enumSep : OmegaOne → GoodSeparator)
    (enumTrace : OmegaOne → GoodTrace) (a : OmegaOne) {p : carrier}
    (hpM : p ∈ millerSetOf enumSep enumTrace)
    (hpJ : p.val ∈ (stages enumSep enumTrace a).curve.curve) :
    p ∈ (enumTrace a).val := by
  have hdis := (stages_spec enumSep enumTrace a).2.2.2
  rcases hpM with hpS | ⟨b, rfl⟩
  · by_contra hpnot
    exact hdis.notMem_of_mem_left hpJ (Or.inr (Or.inl (mem_image_of_mem _ ⟨hpS, hpnot⟩)))
  · rcases lt_trichotomy b a with hlt | rfl | hgt
    · exact False.elim (hdis.notMem_of_mem_left hpJ (Or.inr (Or.inr ⟨⟨b, hlt⟩, rfl⟩)))
    · exact False.elim (hdis.notMem_of_mem_left hpJ (Or.inl rfl))
    · exact False.elim ((stages_spec enumSep enumTrace b).2.1 a hgt hpJ)

/-- Any two-colouring of the seed has at least one colour locally dense in a strip rectangle. -/
theorem exists_locallyDense_of_seed_partition (D₁ : Set carrier) (hD₁ : D₁ ⊆ seed) :
    IsLocallyDenseInStrip D₁ ∨ IsLocallyDenseInStrip (seed \ D₁) := by
  have hunion : closure D₁ ∪ closure (seed \ D₁) = Set.univ := by
    rw [← closure_union, union_sdiff_cancel hD₁, seed_dense.closure_eq]
  let W : Set carrier := {p : carrier | p.val.2 ∈ Ioo (-1 : ℝ) 1}
  have hWopen : IsOpen W :=
    isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val)
  by_cases hW : W ⊆ closure D₁
  · left
    refine ⟨⟨0, zero_mem_cantorSet⟩, -1, 1, -1, 1, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, fun p hp ↦ hW hp.2⟩
  · right
    obtain ⟨q, hqW, hqnot⟩ := not_subset.mp hW
    have hVopen : IsOpen (W \ closure D₁) := hWopen.sdiff isClosed_closure
    obtain ⟨O, hOopen, hOeq⟩ := isOpen_induced_iff.mp hVopen
    have hqO : q.val ∈ O := by
      have : q ∈ Subtype.val ⁻¹' O := hOeq.symm ▸ ⟨hqW, hqnot⟩
      exact this
    obtain ⟨ε₀, hε₀, hε₀O⟩ := Metric.isOpen_iff.mp hOopen q.val hqO
    set ε : ℝ := min ε₀ (min (q.val.2 - (-1)) (1 - q.val.2)) / 2
    have hq1 : -1 < q.val.2 := hqW.1
    have hq2 : q.val.2 < 1 := hqW.2
    have hε_pos : 0 < ε := by
      have : 0 < min ε₀ (min (q.val.2 - (-1)) (1 - q.val.2)) :=
        lt_min hε₀ (lt_min (by linarith) (by linarith))
      dsimp [ε]
      linarith
    have hε_lt : ε < ε₀ := by
      have h1 : min ε₀ (min (q.val.2 - (-1)) (1 - q.val.2)) ≤ ε₀ := min_le_left _ _
      dsimp [ε]
      linarith
    have hε_lo : -1 ≤ q.val.2 - ε := by
      have h1 : min ε₀ (min (q.val.2 - (-1)) (1 - q.val.2)) ≤ q.val.2 - (-1) :=
        (min_le_right _ _).trans (min_le_left _ _)
      dsimp [ε]
      linarith
    have hε_hi : q.val.2 + ε ≤ 1 := by
      have h1 : min ε₀ (min (q.val.2 - (-1)) (1 - q.val.2)) ≤ 1 - q.val.2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      dsimp [ε]
      linarith
    let x : cantorSet := ⟨q.val.1, fst_mem_cantorSet q.property ⟨hq1.le, hq2.le⟩⟩
    refine ⟨x, q.val.1 - ε, q.val.1 + ε, q.val.2 - ε, q.val.2 + ε,
      by dsimp [x]; linarith, by dsimp [x]; linarith, hε_lo, by linarith, hε_hi, ?_⟩
    intro p hp
    have hpball : p.val ∈ Metric.ball q.val ε₀ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor
      · rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hp.1.1, hp.1.2]
      · rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hp.2.1, hp.2.2]
    have hpV : p ∈ W \ closure D₁ := hOeq ▸ hε₀O hpball
    have hmem : p ∈ closure D₁ ∪ closure (seed \ D₁) := hunion ▸ mem_univ p
    exact hmem.resolve_left hpV.2

/-- The family of constructed curve traces in the final set is separating and lacks property B. -/
theorem biconnected_millerSetOf (enumSep : OmegaOne → GoodSeparator)
    (enumTrace : OmegaOne → GoodTrace)
    (hSep : Function.Surjective enumSep)
    (hTrace : Function.Surjective enumTrace) :
    BiconnectedSpace (millerSetOf enumSep enumTrace) ∧
      ¬HasDispersionPoint (millerSetOf enumSep enumTrace) := by
  let M := millerSetOf enumSep enumTrace
  have hMd : Dense M := dense_millerSetOf enumSep enumTrace
  have hMc : IsPreconnected M := isPreconnected_millerSetOf enumSep enumTrace hSep
  have hMcomp : ∀ q : carrier, (M ∩ composant q).Countable :=
    countable_composant_inter_millerSetOf enumSep enumTrace
  have : WidelyConnectedSpace M :=
    widelyConnectedSpace_of_countable_composant_intersections hMc hMcomp
  have : Nontrivial M := nontrivial_millerSetOf enumSep enumTrace
  let sepFamily : Set (Set M) :=
    range fun a : OmegaOne ↦
      (Subtype.val : M → carrier) ⁻¹'
        ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' (stages enumSep enumTrace a).curve.curve)
  have hsep : ∀ S ∈ sepFamily, MillerTheory.SeparatingSet S := by
    rintro _ ⟨a, rfl⟩
    exact (stages enumSep enumTrace a).curve.separating_carrier.preimage_subtype hMd
  have hnotB : ¬MillerTheory.HasPropertyB sepFamily := by
    rintro ⟨Q, hQ⟩
    let D₁ : Set carrier := {p : carrier | ∃ hp : p ∈ seed, (⟨p, Or.inl hp⟩ : M) ∈ Q}
    have hD₁ : D₁ ⊆ seed := fun _ ⟨hp, _⟩ ↦ hp
    rcases exists_locallyDense_of_seed_partition D₁ hD₁ with hloc₁ | hloc₂
    · obtain ⟨a, ha⟩ := hTrace ⟨D₁, hD₁, hloc₁⟩
      let S : Set M := (Subtype.val : M → carrier) ⁻¹'
        ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' (stages enumSep enumTrace a).curve.curve)
      obtain ⟨z, hzS, hzQ⟩ := (hQ S ⟨a, rfl⟩).2
      have hzD₁ : z.val ∈ D₁ := by
        have h := mem_trace_of_mem_curve enumSep enumTrace a z.property hzS
        rwa [ha] at h
      obtain ⟨hpS, hpQ⟩ := hzD₁
      have heq : (⟨z.val, Or.inl hpS⟩ : M) = z := Subtype.ext rfl
      exact hzQ (heq ▸ hpQ)
    · obtain ⟨a, ha⟩ := hTrace ⟨seed \ D₁, sdiff_subset, hloc₂⟩
      let S : Set M := (Subtype.val : M → carrier) ⁻¹'
        ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' (stages enumSep enumTrace a).curve.curve)
      obtain ⟨z, hzS, hzQ⟩ := (hQ S ⟨a, rfl⟩).1
      have hzD₂ : z.val ∈ seed \ D₁ := by
        have h := mem_trace_of_mem_curve enumSep enumTrace a z.property hzS
        rwa [ha] at h
      exact hzD₂.2 ⟨hzD₂.1, by simpa using hzQ⟩
  exact MillerTheory.biconnected_no_dispersion sepFamily hsep hnotB

/-- The CH-constructed Miller biconnected subset of `MillerPlane.carrier`. -/
def constructedSet (hCH : continuum.{0} = aleph 1) : Set carrier :=
  millerSetOf (exists_separator_enumeration hCH).choose (exists_trace_enumeration hCH).choose

/-- The CH-constructed Miller subset is dense in `carrier`. -/
theorem dense_constructedSet (hCH : continuum.{0} = aleph 1) : Dense (constructedSet hCH) :=
  dense_millerSetOf _ _

/-- The CH-constructed Miller subset meets every composant in a countable set. -/
theorem countable_composant_inter_constructedSet (hCH : continuum.{0} = aleph 1) (q : carrier) :
    (constructedSet hCH ∩ composant q).Countable :=
  countable_composant_inter_millerSetOf _ _ q

/-- The CH-constructed Miller subset is nontrivial. -/
theorem nontrivial_constructedSet (hCH : continuum.{0} = aleph 1) :
    Nontrivial (constructedSet hCH) :=
  nontrivial_millerSetOf _ _

/-- The CH-constructed Miller subset is connected. -/
theorem isPreconnected_constructedSet (hCH : continuum.{0} = aleph 1) :
    IsPreconnected (constructedSet hCH) :=
  isPreconnected_millerSetOf _ _ (exists_separator_enumeration hCH).choose_spec

/-- The CH-constructed Miller subset is widely connected. -/
theorem widelyConnectedSpace_constructedSet (hCH : continuum.{0} = aleph 1) :
    WidelyConnectedSpace (constructedSet hCH) :=
  widelyConnectedSpace_of_countable_composant_intersections
    (isPreconnected_constructedSet hCH) (countable_composant_inter_constructedSet hCH)

/-- The CH-constructed Miller subset is biconnected and has no dispersion point. -/
theorem biconnected_no_dispersion_constructedSet (hCH : continuum.{0} = aleph 1) :
    BiconnectedSpace (constructedSet hCH) ∧ ¬HasDispersionPoint (constructedSet hCH) :=
  biconnected_millerSetOf _ _ (exists_separator_enumeration hCH).choose_spec
    (exists_trace_enumeration hCH).choose_spec

/-- The CH-constructed Miller subset is not completely metrizable. -/
theorem not_isCompletelyMetrizableSpace_constructedSet (hCH : continuum.{0} = aleph 1) :
    ¬IsCompletelyMetrizableSpace (constructedSet hCH) :=
  not_isCompletelyMetrizableSpace_of_dense_countable_composant_intersections
    (dense_constructedSet hCH) (countable_composant_inter_constructedSet hCH)

end TopologyByExample.MillerCH
