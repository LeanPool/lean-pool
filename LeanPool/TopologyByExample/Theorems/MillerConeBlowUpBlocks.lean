/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.NonUrysohn
public import LeanPool.TopologyByExample.Spaces.NyikosPart03
public import LeanPool.TopologyByExample.Spaces.SorgenfreyPlane
public import LeanPool.TopologyByExample.Theorems.BernsteinMeagreReservoir
public import LeanPool.TopologyByExample.Theorems.BernsteinRecursion
public import LeanPool.TopologyByExample.Theorems.DoubleJones
public import LeanPool.TopologyByExample.Theorems.SeparationVariants

/-!
# Separable totally disconnected building blocks for `MillerConeBlowUp`

This file constructs the separable, totally disconnected spaces used as fibres in
`MillerConeBlowUp` to realise all eight non-countably-metacompact rows in the
Hausdorff dispersion-free biconnected cluster:

* `TopologyByExample.CantorContinuumCube`: the Cantor cube `ℝ → Bool`, which is compact Hausdorff
  (hence normal), zero-dimensional (hence totally disconnected), separable, and not completely
  normal (embedding the Sorgenfrey plane).
* `TopologyByExample.RationalKSpace`: the rational `K`-topology (modifying neighbourhoods of `0`
  by deleting `{1 / (n + 1) | n : ℕ}`), which is countable (hence separable), totally disconnected,
  functionally Hausdorff, and not regular.
* `TopologyByExample.SorgenfreyCorkscrew hCH`: under CH, the double Jones corkscrew over the
  Sorgenfrey plane glued along a non-meagre-in-every-interval partition of the anti-diagonal; it is
  separable, regular, `T₁`, totally disconnected, and not functionally Hausdorff.
* `TopologyByExample.DeletedSorgenfreyCorkscrew hCH`: removing the lower ideal end `.neg` yields
  a separable, regular, functionally Hausdorff, totally disconnected space that is not completely
  regular.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Cardinal

namespace TopologyByExample

/-! ### 1. The Cantor cube `ℝ → Bool` -/

/-- The Cantor cube `ℝ → Bool`, equipped with the product topology. -/
abbrev CantorContinuumCube : Type := ℝ → Bool

namespace CantorContinuumCube

/-- Indicator function of a finite union of rational half-open intervals `[q.1, q.2)`. -/
def ratStep (s : Finset (ℚ × ℚ)) : CantorContinuumCube :=
  fun x ↦ decide (∃ q ∈ s, (q.1 : ℝ) ≤ x ∧ x < (q.2 : ℝ))

/-- The finite unions of rational half-open intervals form a dense family in `ℝ → Bool`. -/
theorem denseRange_ratStep : DenseRange ratStep := by
  rw [denseRange_iff_closure_range]
  ext f
  simp only [mem_univ, iff_true, mem_closure_iff]
  intro U hUo hfU
  obtain ⟨I, V, hprod, hsub⟩ := isOpen_pi_iff.mp hUo f hfU
  classical
  have hsep : ∀ a ∈ I, ∃ q : ℚ × ℚ, (q.1 : ℝ) ≤ a ∧ a < (q.2 : ℝ) ∧
      ∀ b ∈ I, (q.1 : ℝ) ≤ b ∧ b < (q.2 : ℝ) → b = a := by
    intro a haI
    let J := I.erase a
    have hex_lo : ∃ q₁ : ℚ, (q₁ : ℝ) < a ∧ ∀ b ∈ J, b < a → (b : ℝ) < (q₁ : ℝ) := by
      let below := J.filter (fun b ↦ b < a)
      by_cases hne : below.Nonempty
      · let m := below.max' hne
        have hma : m < a := (Finset.mem_filter.mp (Finset.max'_mem below hne)).2
        obtain ⟨q₁, hmq₁, hq₁a⟩ := exists_rat_btwn hma
        refine ⟨q₁, hq₁a, fun b hbJ hba ↦ ?_⟩
        have hbm : b ≤ m := Finset.le_max' below b (Finset.mem_filter.mpr ⟨hbJ, hba⟩)
        exact lt_of_le_of_lt hbm hmq₁
      · obtain ⟨q₁, hq₁a⟩ := exists_rat_lt a
        refine ⟨q₁, hq₁a, fun b hbJ hba ↦ ?_⟩
        exact False.elim (hne ⟨b, Finset.mem_filter.mpr ⟨hbJ, hba⟩⟩)
    have hex_hi : ∃ q₂ : ℚ, a < (q₂ : ℝ) ∧ ∀ b ∈ J, a < b → (q₂ : ℝ) < b := by
      let above := J.filter (fun b ↦ a < b)
      by_cases hne : above.Nonempty
      · let m := above.min' hne
        have ham : a < m := (Finset.mem_filter.mp (Finset.min'_mem above hne)).2
        obtain ⟨q₂, haq₂, hq₂m⟩ := exists_rat_btwn ham
        refine ⟨q₂, haq₂, fun b hbJ hab ↦ ?_⟩
        have hmb : m ≤ b := Finset.min'_le above b (Finset.mem_filter.mpr ⟨hbJ, hab⟩)
        exact lt_of_lt_of_le hq₂m hmb
      · obtain ⟨q₂, haq₂⟩ := exists_rat_gt a
        refine ⟨q₂, haq₂, fun b hbJ hab ↦ ?_⟩
        exact False.elim (hne ⟨b, Finset.mem_filter.mpr ⟨hbJ, hab⟩⟩)
    obtain ⟨q₁, hq₁a, hlo⟩ := hex_lo
    obtain ⟨q₂, haq₂, hhi⟩ := hex_hi
    refine ⟨(q₁, q₂), hq₁a.le, haq₂, fun b hbI ⟨hb1, hb2⟩ ↦ ?_⟩
    by_contra hba
    have hbJ : b ∈ J := Finset.mem_erase.mpr ⟨hba, hbI⟩
    rcases lt_or_gt_of_ne hba with hlt | hgt
    · exact not_lt_of_ge hb1 (hlo b hbJ hlt)
    · exact not_lt_of_ge hb2.le (hhi b hbJ hgt)
  choose q hq using fun (a : I) ↦ hsep a.val a.property
  let s : Finset (ℚ × ℚ) := (I.attach.filter (fun a ↦ f a.val = true)).image q
  refine ⟨ratStep s, hsub ?_, mem_range_self s⟩
  intro a haI
  have hagree : ratStep s a = f a := by
    cases hfa : f a
    · simp only [ratStep, decide_eq_false_iff_not, not_exists, not_and]
      intro r hr hr1 hr2
      obtain ⟨b, hb_filt, rfl⟩ := Finset.mem_image.mp hr
      have hb_true : f b.val = true := (Finset.mem_filter.mp hb_filt).2
      have hab : a = b.val := (hq b).2.2 a haI ⟨hr1, hr2⟩
      rw [hab, hb_true] at hfa
      exact Bool.noConfusion hfa
    · simp only [ratStep, decide_eq_true_eq]
      refine ⟨q ⟨a, haI⟩, ?_, (hq ⟨a, haI⟩).1, (hq ⟨a, haI⟩).2.1⟩
      exact Finset.mem_image.mpr ⟨⟨a, haI⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach I ⟨a, haI⟩, hfa⟩, rfl⟩
  rw [hagree]
  exact (hprod a haI).2

/-- `CantorContinuumCube` is separable. -/
instance instSeparableSpace : SeparableSpace CantorContinuumCube :=
  ⟨⟨range ratStep, countable_range ratStep, denseRange_ratStep⟩⟩

/-- Half-line Boolean indicators embedding `SorgenfreyLine` into `SorgenfreyLine → Bool`. -/
def sorgenfreyBoolCoords (x : SorgenfreyLine) : SorgenfreyLine → Bool :=
  fun a ↦ decide (a ≤ x)

theorem continuous_sorgenfreyBoolCoords : Continuous sorgenfreyBoolCoords := by
  classical
  apply continuous_pi
  intro a
  rw [continuous_discrete_rng]
  intro b
  cases b
  · have hpre : (fun x : SorgenfreyLine ↦ sorgenfreyBoolCoords x a) ⁻¹' {false} = Iio a := by
      ext x; simp [sorgenfreyBoolCoords, not_le]
    rw [hpre]
    exact (SorgenfreyLine.isClopen_Iio a).isOpen
  · have hpre : (fun x : SorgenfreyLine ↦ sorgenfreyBoolCoords x a) ⁻¹' {true} = Ici a := by
      ext x; simp [sorgenfreyBoolCoords]
    rw [hpre]
    exact (SorgenfreyLine.isClopen_Ici a).isOpen

theorem isEmbedding_sorgenfreyBoolCoords : IsEmbedding sorgenfreyBoolCoords := by
  classical
  apply IsEmbedding.mk'
  · intro x y h
    have hx := congrFun h x
    have hy := congrFun h y
    simp only [sorgenfreyBoolCoords, le_refl, decide_true] at hx hy
    exact le_antisymm (of_decide_eq_true hx.symm) (of_decide_eq_true hy)
  · intro x
    apply le_antisymm
    · apply (SorgenfreyLine.nhds_basis_Ico x).ge_iff.2
      intro b hb
      let U : Set (SorgenfreyLine → Bool) :=
        ((fun g : SorgenfreyLine → Bool ↦ g x) ⁻¹' {true}) ∩
        ((fun g : SorgenfreyLine → Bool ↦ g b) ⁻¹' {false})
      have hU : IsOpen U :=
        ((isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply x)).inter
          ((isOpen_discrete ({false} : Set Bool)).preimage (continuous_apply b))
      have hxU : sorgenfreyBoolCoords x ∈ U := by
        simp [U, sorgenfreyBoolCoords, not_le.mpr hb]
      refine Filter.mem_of_superset
        (preimage_mem_comap (m := sorgenfreyBoolCoords) (hU.mem_nhds hxU)) ?_
      intro y hy
      change decide (x ≤ y) = true ∧ decide (b ≤ y) = false at hy
      exact ⟨of_decide_eq_true hy.1, not_le.mp (of_decide_eq_false hy.2)⟩
    · exact map_le_iff_le_comap.mp continuous_sorgenfreyBoolCoords.continuousAt

/-- `SorgenfreyLine × SorgenfreyLine` embeds into `CantorContinuumCube`. -/
theorem exists_isEmbedding_sorgenfreyPlane :
    ∃ f : SorgenfreyLine × SorgenfreyLine → CantorContinuumCube, IsEmbedding f := by
  have hcard : #(SorgenfreyLine ⊕ SorgenfreyLine) = #ℝ := by
    change #(ℝ ⊕ ℝ) = #ℝ
    simp only [mk_sum, lift_uzero, mk_real, continuum_add_self]
  let e : (SorgenfreyLine ⊕ SorgenfreyLine) ≃ ℝ := Classical.choice (Cardinal.eq.mp hcard)
  let H : ((SorgenfreyLine → Bool) × (SorgenfreyLine → Bool)) ≃ₜ CantorContinuumCube :=
    Homeomorph.sumArrowHomeomorphProdArrow.symm.trans
      (Homeomorph.piCongrLeft (Y := fun _ : ℝ ↦ Bool) e)
  exact ⟨H ∘ Prod.map sorgenfreyBoolCoords sorgenfreyBoolCoords,
    H.isEmbedding.comp
      (isEmbedding_sorgenfreyBoolCoords.prodMap isEmbedding_sorgenfreyBoolCoords)⟩

/-- `CantorContinuumCube` is not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace CantorContinuumCube := by
  intro h
  obtain ⟨f, hf⟩ := exists_isEmbedding_sorgenfreyPlane
  exact SorgenfreyLine.not_normalSpace_prod hf.isInducing.completelyNormalSpace.toNormalSpace

end CantorContinuumCube

/-! ### 2. The rational `K`-topology `RationalKSpace` -/

/-- The rational numbers equipped with the `K`-topology at `0` (deleting `{1 / (n + 1) | n : ℕ}`
from neighbourhoods of `0`). -/
@[ext] structure RationalKSpace : Type where
  /-- The underlying rational number. -/
  val : ℚ

namespace RationalKSpace

/-- The deleted sequence `{1 / (n + 1) | n : ℕ} ⊆ ℚ`. -/
def KSet : Set ℚ := range (fun n : ℕ ↦ (1 : ℚ) / ((n : ℚ) + 1))

theorem zero_notMem_KSet : (0 : ℚ) ∉ KSet := by
  rintro ⟨n, hn⟩
  have hpos : (0 : ℚ) < (1 : ℚ) / ((n : ℚ) + 1) := by positivity
  linarith

theorem val_injective : Function.Injective val := fun _ _ h ↦ RationalKSpace.ext h

instance : Countable RationalKSpace := val_injective.countable
instance : Nonempty RationalKSpace := ⟨⟨0⟩⟩
instance : Nontrivial RationalKSpace := ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ by cases h⟩⟩

instance instTopologicalSpace : TopologicalSpace RationalKSpace where
  IsOpen U :=
    (∀ x ∈ U, x.val ≠ 0 → ∃ ε : ℝ, 0 < ε ∧ ∀ y : ℚ, |(y : ℝ) - (x.val : ℝ)| < ε → ⟨y⟩ ∈ U) ∧
    (⟨0⟩ ∈ U → ∃ ε : ℝ, 0 < ε ∧ ∀ y : ℚ, |(y : ℝ)| < ε → y ∉ KSet → ⟨y⟩ ∈ U)
  isOpen_univ := ⟨fun _ _ _ ↦ ⟨1, one_pos, fun _ _ ↦ trivial⟩,
    fun _ ↦ ⟨1, one_pos, fun _ _ _ ↦ trivial⟩⟩
  isOpen_inter U V hU hV := by
    refine ⟨fun x hx hx0 ↦ ?_, fun h0 ↦ ?_⟩
    · obtain ⟨ε₁, hε₁, h1⟩ := hU.1 x hx.1 hx0
      obtain ⟨ε₂, hε₂, h2⟩ := hV.1 x hx.2 hx0
      exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y hy ↦
        ⟨h1 y (hy.trans_le (min_le_left _ _)), h2 y (hy.trans_le (min_le_right _ _))⟩⟩
    · obtain ⟨ε₁, hε₁, h1⟩ := hU.2 h0.1
      obtain ⟨ε₂, hε₂, h2⟩ := hV.2 h0.2
      exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y hy hyK ↦
        ⟨h1 y (hy.trans_le (min_le_left _ _)) hyK, h2 y (hy.trans_le (min_le_right _ _)) hyK⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨fun x hx hx0 ↦ ?_, fun h0 ↦ ?_⟩
    · obtain ⟨U, hUS, hxU⟩ := mem_sUnion.mp hx
      obtain ⟨ε, hε, hUε⟩ := (hS U hUS).1 x hxU hx0
      exact ⟨ε, hε, fun y hy ↦ mem_sUnion_of_mem (hUε y hy) hUS⟩
    · obtain ⟨U, hUS, h0U⟩ := mem_sUnion.mp h0
      obtain ⟨ε, hε, hUε⟩ := (hS U hUS).2 h0U
      exact ⟨ε, hε, fun y hy hyK ↦ mem_sUnion_of_mem (hUε y hy hyK) hUS⟩

theorem continuous_val : Continuous (val : RationalKSpace → ℚ) := by
  rw [continuous_def]
  intro U hUo
  refine ⟨fun x hx _ ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x.val hx
    refine ⟨ε, hε, fun y hy ↦ hball ?_⟩
    change dist y x.val < ε
    rwa [Rat.dist_eq]
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo (0 : ℚ) h0
    refine ⟨ε, hε, fun y hy _ ↦ hball ?_⟩
    change dist y (0 : ℚ) < ε
    simpa only [Rat.dist_eq, Rat.cast_zero, sub_zero] using hy

instance instSeparableSpace : SeparableSpace RationalKSpace :=
  ⟨⟨univ, countable_univ, dense_univ⟩⟩

instance instFunctionallyHausdorffSpace : FunctionallyHausdorffSpace RationalKSpace :=
  FunctionallyHausdorffSpace.of_injective_continuous val_injective continuous_val

instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace RationalKSpace :=
  totallyDisconnectedSpace_of_injective continuous_val val_injective

/-- `val ⁻¹' KSet` is closed in `RationalKSpace`. -/
theorem isClosed_KSet : IsClosed (val ⁻¹' KSet) := by
  rw [← isOpen_compl_iff]
  refine ⟨fun x hx hx0 ↦ ?_, fun _ ↦ ⟨1, one_pos, fun _ _ hyK ↦ hyK⟩⟩
  by_cases hxpos : (0 : ℚ) < x.val
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (x.val : ℝ) / 2 by positivity)
    let F : Finset ℕ := Finset.range (N + 1)
    have hne : ∀ n ∈ F, (x.val : ℝ) ≠ 1 / ((n : ℝ) + 1) := by
      intro n _ heq
      apply hx
      refine ⟨n, ?_⟩
      change (1 : ℚ) / ((n : ℚ) + 1) = x.val
      have hcast : (((1 : ℚ) / ((n : ℚ) + 1) : ℚ) : ℝ) = (x.val : ℝ) := by
        push_cast; exact heq.symm
      exact Rat.cast_injective hcast
    let dists : Finset ℝ := F.image (fun n : ℕ ↦ |(x.val : ℝ) - 1 / ((n : ℝ) + 1)|)
    let δ := min ((x.val : ℝ) / 2)
      (if hneF : dists.Nonempty then dists.min' hneF else 1)
    have hδ_pos : 0 < δ := by
      refine lt_min (by positivity) ?_
      split_ifs with hneF
      · obtain ⟨n, hnF, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem dists hneF)
        rw [← hmin]
        exact abs_pos.mpr (sub_ne_zero.mpr (hne n hnF))
      · exact one_pos
    refine ⟨δ, hδ_pos, fun y hy ⟨n, hyn⟩ ↦ ?_⟩
    have hyr : (y : ℝ) = 1 / ((n : ℝ) + 1) := by
      have h1 : (1 : ℚ) / ((n : ℚ) + 1) = y := hyn
      rw [← h1]; push_cast; rfl
    by_cases hnN : n ≤ N
    · have hnF : n ∈ F := Finset.mem_range.mpr (Nat.lt_succ_of_le hnN)
      have hmem : |(x.val : ℝ) - 1 / ((n : ℝ) + 1)| ∈ dists :=
        Finset.mem_image.mpr ⟨n, hnF, rfl⟩
      have hneF : dists.Nonempty := ⟨_, hmem⟩
      have hle : δ ≤ |(x.val : ℝ) - 1 / ((n : ℝ) + 1)| := by
        calc δ ≤ if h : dists.Nonempty then dists.min' h else 1 := min_le_right _ _
          _ = dists.min' hneF := dite_eq_left hneF
          _ ≤ |(x.val : ℝ) - 1 / ((n : ℝ) + 1)| := Finset.min'_le dists _ hmem
      rw [hyr, abs_sub_comm] at hy
      linarith
    · push Not at hnN
      have hlt : 1 / ((n : ℝ) + 1) < (x.val : ℝ) / 2 := by
        have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnN.le 1)
        exact hle.trans_lt hN
      have hδx : δ ≤ (x.val : ℝ) / 2 := min_le_left _ _
      rw [hyr, abs_lt] at hy
      linarith
  · have hxneg : (x.val : ℝ) < 0 := by
      have : x.val < 0 := lt_of_le_of_ne (le_of_not_gt hxpos) hx0
      exact_mod_cast this
    refine ⟨-(x.val : ℝ), by linarith, fun y hy ⟨n, hyn⟩ ↦ ?_⟩
    have hypos : (0 : ℝ) < (y : ℝ) := by
      have h1 : (1 : ℚ) / ((n : ℚ) + 1) = y := hyn
      rw [← h1]; positivity
    rw [abs_lt] at hy
    linarith

/-- `RationalKSpace` is not regular: `⟨0⟩` cannot be separated from the closed set `KSet`. -/
theorem not_regularSpace : ¬RegularSpace RationalKSpace := by
  intro _
  have hmem : (val ⁻¹' KSet)ᶜ ∈ 𝓝 (⟨0⟩ : RationalKSpace) :=
    isClosed_KSet.isOpen_compl.mem_nhds zero_notMem_KSet
  obtain ⟨F, hF_nhds, hFc, hFsub⟩ := exists_mem_nhds_isClosed_subset hmem
  obtain ⟨U, hUF, hUo, h0U⟩ := mem_nhds_iff.mp hF_nhds
  obtain ⟨ε, hε, hUε⟩ := hUo.2 h0U
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  let kn : RationalKSpace := ⟨(1 : ℚ) / ((n : ℚ) + 1)⟩
  have hkn_notF : kn ∈ Fᶜ := fun hF ↦ hFsub hF ⟨n, rfl⟩
  have hkn_ne0 : kn.val ≠ 0 := by dsimp [kn]; positivity
  obtain ⟨δ, hδ, hVδ⟩ := hFc.isOpen_compl.1 kn hkn_notF hkn_ne0
  let gap : ℝ := 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)
  have hgap_pos : 0 < gap := by
    unfold gap
    have hlt : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hδ hgap_pos)
  let y : ℚ := (1 : ℚ) / ((n : ℚ) + 1) - (1 : ℚ) / ((m : ℚ) + 1)
  have hy_cast : (y : ℝ) = 1 / ((n : ℝ) + 1) - 1 / ((m : ℝ) + 1) := by
    dsimp [y]; push_cast; rfl
  have hy_lt : (y : ℝ) < 1 / ((n : ℝ) + 1) := by
    rw [hy_cast]
    have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  have hy_gt : 1 / ((n : ℝ) + 2) < (y : ℝ) := by
    rw [hy_cast]
    have hlt_gap : 1 / ((m : ℝ) + 1) < gap := lt_of_lt_of_le hm (min_le_right _ _)
    unfold gap at hlt_gap
    linarith
  have hy_notK : y ∉ KSet := by
    rintro ⟨j, hj⟩
    have hjr : (y : ℝ) = 1 / ((j : ℝ) + 1) := by rw [← hj]; push_cast; rfl
    rw [hjr] at hy_lt hy_gt
    have hj1 : (n : ℝ) + 1 < (j : ℝ) + 1 := by
      by_contra hle
      push Not at hle
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hle
      linarith
    have hj2 : (j : ℝ) + 1 < (n : ℝ) + 2 := by
      by_contra hle
      push Not at hle
      have : 1 / ((j : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) hle
      linarith
    have hjn1 : n < j := by exact_mod_cast (show (n : ℝ) < (j : ℝ) by linarith)
    have hjn2 : j < n + 1 := by
      exact_mod_cast (show (j : ℝ) < ((n + 1 : ℕ) : ℝ) by push_cast; linarith)
    omega
  have hy_abs : |(y : ℝ)| < ε := by
    have hypos : (0 : ℝ) < (y : ℝ) :=
      (show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity).trans hy_gt
    rw [abs_of_pos hypos]
    linarith
  have hyU : (⟨y⟩ : RationalKSpace) ∈ U := hUε y hy_abs hy_notK
  have hy_dist : |(y : ℝ) - (kn.val : ℝ)| < δ := by
    have hkn_cast : (kn.val : ℝ) = 1 / ((n : ℝ) + 1) := by
      dsimp [kn]; push_cast; rfl
    have hsub : (y : ℝ) - (kn.val : ℝ) = -(1 / ((m : ℝ) + 1)) := by
      rw [hy_cast, hkn_cast]
      ring
    rw [hsub, abs_neg, abs_of_pos (by positivity)]
    exact lt_of_lt_of_le hm (min_le_left _ _)
  exact hVδ y hy_dist (hUF hyU)

end RationalKSpace

/-! ### 3. CH-Bernstein non-meagre partition of `ℝ` and Sorgenfrey corkscrews -/

namespace SorgenfreyCorkscrew

/-- Closed nowhere-dense subsets of `ℝ`. -/
abbrev ClosedNWD : Type := { F : Set ℝ // IsClosed F ∧ IsNowhereDense F }

/-- Pairs of a rational open interval and a countable sequence of closed nowhere-dense sets. -/
abbrev MeagreTarget : Type := BernsteinMeagreReservoir.IntervalIndex × (ℕ → ClosedNWD)

/-- The residual subset `Ioo q₁ q₂ \ ⋃ n, F n` associated to a target. -/
def targetSet (t : MeagreTarget) : Set ℝ :=
  Ioo (t.1.val.1 : ℝ) (t.1.val.2 : ℝ) \ ⋃ n, (t.2 n).val

/-- Every countable subset of `ℝ` is meagre. -/
private theorem isMeagre_of_countable_real {S : Set ℝ} (hS : S.Countable) : IsMeagre S := by
  have hsing : ∀ x : ℝ, IsNowhereDense ({x} : Set ℝ) := fun x ↦
    BernsteinMeagreReservoir.nowhereDense_of_closed_totallyDisconnected
      isClosed_singleton (fun _ hs _ _ ha _ hb ↦ (hs ha).trans (hs hb).symm)
  have heq : S = ⋃ x ∈ S, ({x} : Set ℝ) := by ext y; simp
  rw [heq]
  exact isMeagre_biUnion hS fun x _ ↦ (hsing x).isMeagre

/-- Under CH, every residual target set has cardinality continuum. -/
theorem cardinal_targetSet (hCH : continuum.{0} = aleph 1) (t : MeagreTarget) :
    #(targetSet t) = continuum := by
  apply le_antisymm
  · calc #(targetSet t) ≤ #ℝ := mk_subtype_le _
      _ = continuum := mk_real
  · by_contra hlt
    push Not at hlt
    have hlt1 : #(targetSet t) < aleph 1 := hCH ▸ hlt
    have hle0 : #(targetSet t) ≤ ℵ₀ := by
      rw [← Cardinal.succ_aleph0] at hlt1
      exact Order.le_of_lt_succ hlt1
    have hcnt : (targetSet t).Countable := Cardinal.mk_le_aleph0_iff.mp hle0
    have hM1 : IsMeagre (targetSet t) := isMeagre_of_countable_real hcnt
    have hM2 : IsMeagre (⋃ n, (t.2 n).val) :=
      isMeagre_iUnion fun n ↦ (t.2 n).property.2.isMeagre
    have hM : IsMeagre (targetSet t ∪ ⋃ n, (t.2 n).val) := hM1.union hM2
    have hdense : Dense (targetSet t ∪ ⋃ n, (t.2 n).val)ᶜ := dense_of_mem_residual hM
    have hne : (Ioo (t.1.val.1 : ℝ) (t.1.val.2 : ℝ)).Nonempty :=
      nonempty_Ioo.mpr (by exact_mod_cast t.1.property)
    obtain ⟨x, hxnot, hxI⟩ := hdense.exists_mem_open isOpen_Ioo hne
    by_cases hxU : x ∈ ⋃ n, (t.2 n).val
    · exact hxnot (Or.inr hxU)
    · exact hxnot (Or.inl ⟨hxI, hxU⟩)

/-- There are at most continuum many closed nowhere-dense subsets of `ℝ`. -/
private theorem cardinal_closedNWD_le : #ClosedNWD ≤ continuum := by
  obtain ⟨B, hBc, _, hB⟩ := exists_countable_basis ℝ
  let _ : Countable B := hBc.to_subtype
  let code : ClosedNWD → Set B := fun F ↦ {b | (b : Set ℝ) ⊆ F.valᶜ}
  have hi : Function.Injective code := by
    intro F G he
    apply Subtype.ext
    apply compl_injective
    apply hB.eq_of_forall_subset_iff F.property.1.isOpen_compl G.property.1.isOpen_compl
    intro U hU
    exact Set.ext_iff.mp he ⟨U, hU⟩
  calc #ClosedNWD ≤ #(Set B) := mk_le_of_injective hi
    _ = 2 ^ #B := mk_set
    _ ≤ 2 ^ ℵ₀ := power_le_power_left two_ne_zero mk_le_aleph0
    _ = continuum := two_power_aleph0

/-- There are at most continuum many meagre targets. -/
theorem cardinal_meagreTarget_le : #MeagreTarget ≤ continuum := by
  have hI : #BernsteinMeagreReservoir.IntervalIndex ≤ ℵ₀ := mk_le_aleph0
  have hseq : #(ℕ → ClosedNWD) ≤ continuum := by
    calc #(ℕ → ClosedNWD) = (#ClosedNWD) ^ ℵ₀ := by
          simp only [mk_arrow, mk_nat, lift_uzero]
      _ ≤ continuum ^ ℵ₀ := power_le_power_right cardinal_closedNWD_le
      _ = continuum := continuum_power_aleph0
  calc #MeagreTarget = #BernsteinMeagreReservoir.IntervalIndex * #(ℕ → ClosedNWD) := by
        simp [MeagreTarget, mk_prod]
    _ ≤ ℵ₀ * continuum := mul_le_mul' hI hseq
    _ ≤ continuum * continuum := mul_le_mul' aleph0_lt_continuum.le le_rfl
    _ = continuum := mul_eq_self aleph0_lt_continuum.le

theorem nonempty_meagreTarget : Nonempty MeagreTarget :=
  ⟨⟨⟨(0, 1), by norm_num⟩, fun _ ↦ ⟨∅, isClosed_empty, isNowhereDense_empty⟩⟩⟩

/-- There exists a surjective enumeration of meagre targets along `BernsteinRecursion.Index`. -/
theorem exists_target_enumeration :
    ∃ f : BernsteinRecursion.Index → MeagreTarget, Function.Surjective f := by
  let _ := nonempty_meagreTarget
  have hc : #MeagreTarget ≤ #BernsteinRecursion.Index := by
    rw [BernsteinRecursion.cardinal_index]
    exact cardinal_meagreTarget_le
  obtain ⟨e⟩ := hc
  exact ⟨Function.invFun e, (Function.leftInverse_invFun e.injective).surjective⟩

/-- Surjective enumeration of meagre targets along `BernsteinRecursion.Index`. -/
def enumTarget : BernsteinRecursion.Index → MeagreTarget :=
  exists_target_enumeration.choose

theorem surjective_enumTarget : Function.Surjective enumTarget :=
  exists_target_enumeration.choose_spec

/-- First half of the CH-Bernstein partition of `ℝ`. -/
def bernA (hCH : continuum.{0} = aleph 1) : Set ℝ :=
  range fun a ↦ (BernsteinRecursion.pairs (fun i ↦ targetSet (enumTarget i))
    (fun i ↦ cardinal_targetSet hCH (enumTarget i)) a).1

/-- Second half of the CH-Bernstein partition of `ℝ`. -/
def bernB (hCH : continuum.{0} = aleph 1) : Set ℝ :=
  range fun a ↦ (BernsteinRecursion.pairs (fun i ↦ targetSet (enumTarget i))
    (fun i ↦ cardinal_targetSet hCH (enumTarget i)) a).2

theorem disjoint_bernA_bernB (hCH : continuum.{0} = aleph 1) :
    Disjoint (bernA hCH) (bernB hCH) :=
  BernsteinRecursion.disjoint_ranges _ _

/-- Neither `bernA hCH ∩ Ioo a b` nor `bernB hCH ∩ Ioo a b` can be covered by countably many
closed nowhere-dense sets. -/
theorem exists_mem_bern_notMem_iUnion (hCH : continuum.{0} = aleph 1)
    {C : Set ℝ} (hC : C = bernA hCH ∨ C = bernB hCH)
    {a b : ℝ} (hab : a < b)
    (F : ℕ → Set ℝ) (hFc : ∀ n, IsClosed (F n)) (hFnwd : ∀ n, IsNowhereDense (F n)) :
    ∃ x ∈ C ∩ Ioo a b, x ∉ ⋃ n, F n := by
  obtain ⟨q₁, haq₁, hq₁b⟩ := exists_rat_btwn hab
  obtain ⟨q₂, hq₁q₂, hq₂b⟩ := exists_rat_btwn hq₁b
  let t : MeagreTarget :=
    (⟨(q₁, q₂), by exact_mod_cast hq₁q₂⟩, fun n ↦ ⟨F n, hFc n, hFnwd n⟩)
  obtain ⟨i, hi⟩ := surjective_enumTarget t
  have hspec := BernsteinRecursion.pairs_spec (fun j ↦ targetSet (enumTarget j))
    (fun j ↦ cardinal_targetSet hCH (enumTarget j)) i
  rcases hC with rfl | rfl
  · have hmem : (BernsteinRecursion.pairs _ _ i).1 ∈ targetSet t := hi ▸ hspec.1
    refine ⟨_, ⟨mem_range_self i, haq₁.trans hmem.1.1, hmem.1.2.trans hq₂b⟩, hmem.2⟩
  · have hmem : (BernsteinRecursion.pairs _ _ i).2 ∈ targetSet t := hi ▸ hspec.2.1
    refine ⟨_, ⟨mem_range_self i, haq₁.trans hmem.1.1, hmem.1.2.trans hq₂b⟩, hmem.2⟩

/-- Point on the anti-diagonal `(x, -x)` in the Sorgenfrey plane. -/
def antiPt (x : ℝ) : SorgenfreyLine × SorgenfreyLine :=
  (SorgenfreyLine.toReal.symm x, SorgenfreyLine.toReal.symm (-x))

/-- Every subset of the anti-diagonal in the Sorgenfrey plane is closed. -/
theorem isClosed_antidiag_subset (S : Set ℝ) :
    IsClosed ({ p : SorgenfreyLine × SorgenfreyLine |
      SorgenfreyLine.toReal p.1 + SorgenfreyLine.toReal p.2 = 0 ∧
      SorgenfreyLine.toReal p.1 ∈ S }) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ hxy
  by_cases hsum : SorgenfreyLine.toReal x + SorgenfreyLine.toReal y = 0
  · let bx : Set SorgenfreyLine :=
      Ico x (SorgenfreyLine.toReal.symm (SorgenfreyLine.toReal x + 1))
    let by_ : Set SorgenfreyLine :=
      Ico y (SorgenfreyLine.toReal.symm (SorgenfreyLine.toReal y + 1))
    have hbx : bx ∈ 𝓝 x := (SorgenfreyLine.isOpen_Ico _ _).mem_nhds
      ⟨le_rfl, by rw [← SorgenfreyLine.toReal_lt_toReal]; simp⟩
    have hby : by_ ∈ 𝓝 y := (SorgenfreyLine.isOpen_Ico _ _).mem_nhds
      ⟨le_rfl, by rw [← SorgenfreyLine.toReal_lt_toReal]; simp⟩
    refine Filter.mem_of_superset (prod_mem_nhds hbx hby) fun ⟨u, v⟩ ⟨hu, hv⟩ ⟨huv, huS⟩ ↦ ?_
    have hux : SorgenfreyLine.toReal x ≤ SorgenfreyLine.toReal u :=
      SorgenfreyLine.toReal_le_toReal.mpr hu.1
    have hvy : SorgenfreyLine.toReal y ≤ SorgenfreyLine.toReal v :=
      SorgenfreyLine.toReal_le_toReal.mpr hv.1
    have hux_eq : SorgenfreyLine.toReal u = SorgenfreyLine.toReal x := by linarith
    exact hxy ⟨hsum, hux_eq ▸ huS⟩
  · have hopen : IsOpen { p : SorgenfreyLine × SorgenfreyLine |
        SorgenfreyLine.toReal p.1 + SorgenfreyLine.toReal p.2 ≠ 0 } :=
      isClosed_singleton.isOpen_compl.preimage
        ((SorgenfreyLine.continuous_toReal.comp continuous_fst).add
          (SorgenfreyLine.continuous_toReal.comp continuous_snd))
    exact Filter.mem_of_superset (hopen.mem_nhds hsum) fun p hp hmem ↦ hp hmem.1

/-- The `DoubleJones.Data` on the Sorgenfrey plane glued along `bernA hCH` and `bernB hCH`
on the anti-diagonal. -/
def gluing (hCH : continuum.{0} = aleph 1) :
    DoubleJones.Data (SorgenfreyLine × SorgenfreyLine) where
  H := { p | SorgenfreyLine.toReal p.1 + SorgenfreyLine.toReal p.2 = 0 ∧
             SorgenfreyLine.toReal p.1 ∈ bernA hCH }
  K := { p | SorgenfreyLine.toReal p.1 + SorgenfreyLine.toReal p.2 = 0 ∧
             SorgenfreyLine.toReal p.1 ∈ bernB hCH }
  closedH := isClosed_antidiag_subset (bernA hCH)
  closedK := isClosed_antidiag_subset (bernB hCH)
  disjoint := by
    rw [disjoint_left]
    intro p hpH hpK
    exact disjoint_left.mp (disjoint_bernA_bernB hCH) hpH.2 hpK.2

end SorgenfreyCorkscrew

/-- The separable Bernstein-Sorgenfrey corkscrew under CH. -/
abbrev SorgenfreyCorkscrew (hCH : continuum.{0} = aleph 1) : Type :=
  DoubleJones.Space (SorgenfreyCorkscrew.gluing hCH)

namespace SorgenfreyCorkscrew

variable {hCH : continuum.{0} = aleph 1}

instance instNonempty : Nonempty (SorgenfreyCorkscrew hCH) := ⟨.pos⟩

instance instNontrivial : Nontrivial (SorgenfreyCorkscrew hCH) :=
  ⟨⟨.neg, .pos, by intro h; cases h⟩⟩

instance instT1Space : T1Space (SorgenfreyCorkscrew hCH) := inferInstance
instance instRegularSpace : RegularSpace (SorgenfreyCorkscrew hCH) := inferInstance

/-- `SorgenfreyCorkscrew hCH` is separable: the rational grid across all integer layers is
countable and dense. -/
instance instSeparableSpace : SeparableSpace (SorgenfreyCorkscrew hCH) := by
  let S : Set (SorgenfreyCorkscrew hCH) :=
    ⋃ (n : ℤ), (gluing hCH).chart n ''
      range (fun q : ℚ × ℚ ↦ ((q.1 : SorgenfreyLine), (q.2 : SorgenfreyLine)))
  refine ⟨⟨S, countable_iUnion fun n ↦ (countable_range _).image _, ?_⟩⟩
  rw [dense_iff_inter_open]
  intro U hUo hUne
  have hdense_plane : Dense (range (fun q : ℚ × ℚ ↦
      ((q.1 : SorgenfreyLine), (q.2 : SorgenfreyLine)))) := by
    have heq : range (fun q : ℚ × ℚ ↦ ((q.1 : SorgenfreyLine), (q.2 : SorgenfreyLine))) =
        range ((↑) : ℚ → SorgenfreyLine) ×ˢ range ((↑) : ℚ → SorgenfreyLine) := by
      ext ⟨a, b⟩
      simp [Prod.ext_iff]
    rw [heq]
    exact SorgenfreyLine.denseRange_ratCast.prod SorgenfreyLine.denseRange_ratCast
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨z, rfl⟩ := (gluing hCH).surjective_quotient x
  have hopen := (gluing hCH).isOpen_iff.mp hUo
  cases z with
  | neg =>
    obtain ⟨N, hN⟩ := hopen.2.1 hxU
    exact ⟨(gluing hCH).chart N ((0 : ℚ), (0 : ℚ)), hN N le_rfl _,
      mem_iUnion.mpr ⟨N, _, ⟨(0, 0), rfl⟩, rfl⟩⟩
  | pos =>
    obtain ⟨N, hN⟩ := hopen.2.2 hxU
    exact ⟨(gluing hCH).chart N ((0 : ℚ), (0 : ℚ)), hN N le_rfl _,
      mem_iUnion.mpr ⟨N, _, ⟨(0, 0), rfl⟩, rfl⟩⟩
  | layer n y =>
    obtain ⟨p, hpQ, hpU⟩ := hdense_plane.exists_mem_open (hopen.1 n) ⟨y, hxU⟩
    exact ⟨(gluing hCH).chart n p, hpU, mem_iUnion.mpr ⟨n, p, hpQ, rfl⟩⟩

/-- Helper: shrinking an open neighbourhood of `y` in `ℝₗ × ℝₗ` to a square Sorgenfrey box. -/
private theorem exists_sqBox_subset {y : SorgenfreyLine × SorgenfreyLine}
    {O : Set (SorgenfreyLine × SorgenfreyLine)} (hOo : IsOpen O) (hyO : y ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧
      Ico y.1 (SorgenfreyLine.toReal.symm (SorgenfreyLine.toReal y.1 + ε)) ×ˢ
      Ico y.2 (SorgenfreyLine.toReal.symm (SorgenfreyLine.toReal y.2 + ε)) ⊆ O := by
  obtain ⟨U₁, U₂, hU₁o, hU₂o, hy₁, hy₂, hprod⟩ := isOpen_prod_iff.mp hOo y.1 y.2 hyO
  obtain ⟨b₁, hb₁, hI₁⟩ := (SorgenfreyLine.nhds_basis_Ico y.1).mem_iff.mp (hU₁o.mem_nhds hy₁)
  obtain ⟨b₂, hb₂, hI₂⟩ := (SorgenfreyLine.nhds_basis_Ico y.2).mem_iff.mp (hU₂o.mem_nhds hy₂)
  let ε := min (SorgenfreyLine.toReal b₁ - SorgenfreyLine.toReal y.1)
               (SorgenfreyLine.toReal b₂ - SorgenfreyLine.toReal y.2)
  have hε : 0 < ε := lt_min
    (sub_pos.mpr (SorgenfreyLine.toReal_lt_toReal.mpr hb₁))
    (sub_pos.mpr (SorgenfreyLine.toReal_lt_toReal.mpr hb₂))
  refine ⟨ε, hε, fun p hp ↦ hprod ⟨hI₁ ⟨hp.1.1, ?_⟩, hI₂ ⟨hp.2.1, ?_⟩⟩⟩
  · rw [← SorgenfreyLine.toReal_lt_toReal]
    have hlt := SorgenfreyLine.toReal_lt_toReal.mpr hp.1.2
    rw [RingEquiv.apply_symm_apply] at hlt
    linarith [min_le_left (SorgenfreyLine.toReal b₁ - SorgenfreyLine.toReal y.1)
      (SorgenfreyLine.toReal b₂ - SorgenfreyLine.toReal y.2)]
  · rw [← SorgenfreyLine.toReal_lt_toReal]
    have hlt := SorgenfreyLine.toReal_lt_toReal.mpr hp.2.2
    rw [RingEquiv.apply_symm_apply] at hlt
    linarith [min_le_right (SorgenfreyLine.toReal b₁ - SorgenfreyLine.toReal y.1)
      (SorgenfreyLine.toReal b₂ - SorgenfreyLine.toReal y.2)]

/-- Every ordinary point `chart n y` has a clopen neighbourhood inside `SorgenfreyCorkscrew hCH`
avoiding both ideal ends and any other specified point `w`. -/
theorem exists_clopen_avoiding (n : ℤ) (y : SorgenfreyLine × SorgenfreyLine)
    (w : SorgenfreyCorkscrew hCH) (hw : w ≠ (gluing hCH).chart n y) :
    ∃ U : Set (SorgenfreyCorkscrew hCH), IsClopen U ∧ (gluing hCH).chart n y ∈ U ∧
      w ∉ U ∧ DoubleJones.Space.neg ∉ U ∧ DoubleJones.Space.pos ∉ U := by
  have hex1 : ∃ ε₁ : ℝ, 0 < ε₁ ∧
      ∀ p ∈ Ico y.1 (SorgenfreyLine.toReal.symm (SorgenfreyLine.toReal y.1 + ε₁)) ×ˢ
            Ico y.2 (SorgenfreyLine.toReal.symm (SorgenfreyLine.toReal y.2 + ε₁)),
        p ≠ y → p ∉ (gluing hCH).H ∧ p ∉ (gluing hCH).K := by
    by_cases hsum : SorgenfreyLine.toReal y.1 + SorgenfreyLine.toReal y.2 = 0
    · refine ⟨1, one_pos, fun ⟨u, v⟩ ⟨hu, hv⟩ hne ↦ ?_⟩
      have hux := SorgenfreyLine.toReal_le_toReal.mpr hu.1
      have hvy := SorgenfreyLine.toReal_le_toReal.mpr hv.1
      have hsum_ne : SorgenfreyLine.toReal u + SorgenfreyLine.toReal v ≠ 0 := by
        intro h0
        apply hne
        ext
        · exact SorgenfreyLine.toReal.injective (by linarith)
        · exact SorgenfreyLine.toReal.injective (by linarith)
      exact ⟨fun hH ↦ hsum_ne hH.1, fun hK ↦ hsum_ne hK.1⟩
    · have hopen : IsOpen { p : SorgenfreyLine × SorgenfreyLine |
          SorgenfreyLine.toReal p.1 + SorgenfreyLine.toReal p.2 ≠ 0 } :=
        isClosed_singleton.isOpen_compl.preimage
          ((SorgenfreyLine.continuous_toReal.comp continuous_fst).add
            (SorgenfreyLine.continuous_toReal.comp continuous_snd))
      obtain ⟨ε₁, hε₁, hsub⟩ := exists_sqBox_subset hopen hsum
      exact ⟨ε₁, hε₁, fun p hp _ ↦ ⟨fun hH ↦ hsub hp hH.1, fun hK ↦ hsub hp hK.1⟩⟩
  have hex_m : ∀ m : ℤ, ∃ εm : ℝ, 0 < εm ∧
      ((gluing hCH).chart m y = (gluing hCH).chart n y →
        ∀ p ∈ Ico y.1 (SorgenfreyLine.toReal.symm (SorgenfreyLine.toReal y.1 + εm)) ×ˢ
              Ico y.2 (SorgenfreyLine.toReal.symm (SorgenfreyLine.toReal y.2 + εm)),
          (gluing hCH).chart m p ≠ w) := by
    intro m
    by_cases hm : (gluing hCH).chart m y = (gluing hCH).chart n y
    · have hopen : IsOpen ((gluing hCH).chart m ⁻¹' {w}ᶜ) :=
        isClosed_singleton.isOpen_compl.preimage ((gluing hCH).continuous_chart m)
      have hy_mem : y ∈ (gluing hCH).chart m ⁻¹' {w}ᶜ := by
        change (gluing hCH).chart m y ≠ w
        rw [hm]
        exact hw.symm
      obtain ⟨εm, hεm, hsub⟩ := exists_sqBox_subset hopen hy_mem
      exact ⟨εm, hεm, fun _ p hp ↦ hsub hp⟩
    · exact ⟨1, one_pos, fun h ↦ (hm h).elim⟩
  obtain ⟨ε₁, hε₁, h1⟩ := hex1
  obtain ⟨εL, hεL, hL⟩ := hex_m (n - 1)
  obtain ⟨εC, hεC, hC⟩ := hex_m n
  obtain ⟨εR, hεR, hR⟩ := hex_m (n + 1)
  let ε := min (min ε₁ εL) (min εC εR)
  have hε : 0 < ε := lt_min (lt_min hε₁ hεL) (lt_min hεC hεR)
  let B : Set (SorgenfreyLine × SorgenfreyLine) :=
    Ico y.1 (SorgenfreyLine.toReal.symm (SorgenfreyLine.toReal y.1 + ε)) ×ˢ
    Ico y.2 (SorgenfreyLine.toReal.symm (SorgenfreyLine.toReal y.2 + ε))
  have hB_clop : IsClopen B :=
    (SorgenfreyLine.isClopen_Ico _ _).prod (SorgenfreyLine.isClopen_Ico _ _)
  have hyB : y ∈ B :=
    ⟨⟨le_rfl, by rw [← SorgenfreyLine.toReal_lt_toReal, RingEquiv.apply_symm_apply]; linarith⟩,
     ⟨le_rfl, by rw [← SorgenfreyLine.toReal_lt_toReal, RingEquiv.apply_symm_apply]; linarith⟩⟩
  have hsub_box : ∀ r : ℝ, ε ≤ r →
      B ⊆ Ico y.1 (SorgenfreyLine.toReal.symm (SorgenfreyLine.toReal y.1 + r)) ×ˢ
          Ico y.2 (SorgenfreyLine.toReal.symm (SorgenfreyLine.toReal y.2 + r)) := by
    intro r hr p ⟨hp1, hp2⟩
    refine ⟨⟨hp1.1, ?_⟩, ⟨hp2.1, ?_⟩⟩
    · rw [← SorgenfreyLine.toReal_lt_toReal, RingEquiv.apply_symm_apply]
      have hlt := SorgenfreyLine.toReal_lt_toReal.mpr hp1.2
      rw [RingEquiv.apply_symm_apply] at hlt
      linarith
    · rw [← SorgenfreyLine.toReal_lt_toReal, RingEquiv.apply_symm_apply]
      have hlt := SorgenfreyLine.toReal_lt_toReal.mpr hp2.2
      rw [RingEquiv.apply_symm_apply] at hlt
      linarith
  have hB_avoid_HK : ∀ p ∈ B, p ≠ y → p ∉ (gluing hCH).H ∧ p ∉ (gluing hCH).K :=
    fun p hp hne ↦ h1 p (hsub_box ε₁ ((min_le_left _ _).trans (min_le_left _ _)) hp) hne
  classical
  let M : Finset ℤ := (Finset.Icc (n - 1) (n + 1)).filter
    (fun m ↦ (gluing hCH).chart m y = (gluing hCH).chart n y)
  have hM_iff : ∀ m : ℤ, m ∈ M ↔ (gluing hCH).chart m y = (gluing hCH).chart n y := by
    intro m
    simp only [M, Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
    intro hm
    exact (gluing hCH).nearby (DoubleJones.Space.point.inj hm).1.symm
  let U : Set (SorgenfreyCorkscrew hCH) := ⋃ m ∈ M, (gluing hCH).chart m '' B
  refine ⟨U, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact isClosed_biUnion_finset fun m _ ↦
      ((gluing hCH).closedEmbedding_chart m).isClosedMap B hB_clop.isClosed
  · rw [(gluing hCH).isOpen_iff]
    refine ⟨fun k ↦ ?_, ?_, ?_⟩
    · by_cases hk : k ∈ M
      · have hpre : (gluing hCH).chart k ⁻¹' U = B := by
          ext p
          constructor
          · intro hp
            obtain ⟨m, _, q, hqB, heq⟩ := mem_iUnion₂.mp hp
            have hpq : q = p := (DoubleJones.Space.point.inj heq).2
            exact hpq ▸ hqB
          · intro hpB
            exact mem_iUnion₂.mpr ⟨k, hk, p, hpB, rfl⟩
        rw [hpre]
        exact hB_clop.isOpen
      · have hpre : (gluing hCH).chart k ⁻¹' U = ∅ := by
          ext p
          simp only [mem_preimage, mem_empty_iff_false, iff_false]
          intro hp
          obtain ⟨m, hm, q, hqB, heq⟩ := mem_iUnion₂.mp hp
          obtain ⟨hslot, rfl⟩ := DoubleJones.Space.point.inj heq
          by_cases hqy : q = y
          · subst hqy
            apply hk
            rw [hM_iff]
            exact heq.symm.trans ((hM_iff m).mp hm)
          · have hnot := hB_avoid_HK q hqB hqy
            simp only [DoubleJones.Data.slot, hnot.1, hnot.2, ↓reduceIte] at hslot
            subst hslot
            exact hk hm
        rw [hpre]
        exact isOpen_empty
    · intro hneg
      obtain ⟨_, _, _, _, h⟩ := mem_iUnion₂.mp hneg
      cases h
    · intro hpos
      obtain ⟨_, _, _, _, h⟩ := mem_iUnion₂.mp hpos
      cases h
  · exact mem_iUnion₂.mpr ⟨n, (hM_iff n).mpr rfl, y, hyB, rfl⟩
  · intro hwU
    obtain ⟨m, hm, p, hpB, hpw⟩ := mem_iUnion₂.mp hwU
    have hm_eq := (hM_iff m).mp hm
    have hm_Icc : n - 1 ≤ m ∧ m ≤ n + 1 :=
      (gluing hCH).nearby (DoubleJones.Space.point.inj hm_eq).1.symm
    have hcases : m = n - 1 ∨ m = n ∨ m = n + 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact hL hm_eq p (hsub_box εL ((min_le_left _ _).trans (min_le_right _ _)) hpB) hpw
    · exact hC hm_eq p (hsub_box εC ((min_le_right _ _).trans (min_le_left _ _)) hpB) hpw
    · exact hR hm_eq p (hsub_box εR ((min_le_right _ _).trans (min_le_right _ _)) hpB) hpw
  · intro hneg
    obtain ⟨_, _, _, _, h⟩ := mem_iUnion₂.mp hneg
    cases h
  · intro hpos
    obtain ⟨_, _, _, _, h⟩ := mem_iUnion₂.mp hpos
    cases h

/-- `SorgenfreyCorkscrew hCH` is totally disconnected. -/
instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace (SorgenfreyCorkscrew hCH) := by
  refine ⟨fun S _ hSc x hx y hy ↦ ?_⟩
  by_contra hxy
  have hnot_ordinary : ∀ (n : ℤ) (p : SorgenfreyLine × SorgenfreyLine),
      (gluing hCH).chart n p ∉ S := by
    intro n p hpS
    obtain ⟨w, hwS, hne⟩ : ∃ w ∈ S, w ≠ (gluing hCH).chart n p := by
      by_cases hxe : x = (gluing hCH).chart n p
      · exact ⟨y, hy, fun h ↦ hxy (hxe.trans h.symm)⟩
      · exact ⟨x, hx, hxe⟩
    obtain ⟨U, hUclop, hpU, hwU, _, _⟩ := exists_clopen_avoiding n p w hne
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hSc U Uᶜ hUclop.isClosed
        hUclop.compl.isClosed (by simp) (by simp) with hSU | hSUc
    · exact hwU (hSU hwS)
    · exact hSUc hpS hpU
  have hS_sub : S ⊆
      ({DoubleJones.Space.neg, DoubleJones.Space.pos} : Set (SorgenfreyCorkscrew hCH)) := by
    intro z hzS
    obtain ⟨raw, rfl⟩ := (gluing hCH).surjective_quotient z
    cases raw with
    | neg => exact Or.inl rfl
    | pos => exact Or.inr rfl
    | layer n p => exact (hnot_ordinary n p hzS).elim
  have hfin : S.Finite := (Set.toFinite _).subset hS_sub
  exact hxy (hSc.isDiscrete_iff_subsingleton.mp hfin.isDiscrete hx hy)

/-- Baire propagation across a single Sorgenfrey plane copy: if `f (antiPt x) ≤ c` on
`C ∩ Ioo a b` where `C ∈ {bernA hCH, bernB hCH}`, then for every `ε > 0` there is a nonempty
open subinterval `Ioo a' b' ⊆ Ioo a b` where `f (antiPt y) ≤ c + ε` for all `y ∈ Ioo a' b'`. -/
theorem baire_step {f : C(SorgenfreyLine × SorgenfreyLine, ℝ)}
    {C : Set ℝ} (hC : C = bernA hCH ∨ C = bernB hCH)
    {a b c ε : ℝ} (hab : a < b) (hε : 0 < ε)
    (hbound : ∀ x ∈ C ∩ Ioo a b, f (antiPt x) ≤ c) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ∀ y ∈ Ioo a' b', f (antiPt y) ≤ c + ε := by
  let E : ℕ → Set ℝ := fun n ↦
    { x ∈ C ∩ Ioo a b |
      ∀ u v : ℝ, x ≤ u → u < x + 1 / ((n : ℝ) + 1) →
        -x ≤ v → v < -x + 1 / ((n : ℝ) + 1) →
        f (SorgenfreyLine.toReal.symm u, SorgenfreyLine.toReal.symm v) < c + ε }
  have hcov : C ∩ Ioo a b ⊆ ⋃ n, E n := by
    intro x hx
    have hlt : f (antiPt x) < c + ε := lt_of_le_of_lt (hbound x hx) (by linarith)
    have hopen : IsOpen (f ⁻¹' Iio (c + ε)) := isOpen_Iio.preimage f.continuous
    obtain ⟨δ, hδ, hbox⟩ := exists_sqBox_subset hopen hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine mem_iUnion.mpr ⟨n, hx, fun u v hu1 hu2 hv1 hv2 ↦ ?_⟩
    apply hbox
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [← SorgenfreyLine.toReal_le_toReal]; simpa [antiPt] using hu1
    · rw [← SorgenfreyLine.toReal_lt_toReal]
      simp only [antiPt, RingEquiv.apply_symm_apply]
      linarith
    · rw [← SorgenfreyLine.toReal_le_toReal]; simpa [antiPt] using hv1
    · rw [← SorgenfreyLine.toReal_lt_toReal]
      simp only [antiPt, RingEquiv.apply_symm_apply]
      linarith
  have hex_n : ∃ n : ℕ, ¬IsNowhereDense (closure (E n)) := by
    by_contra hall
    push Not at hall
    obtain ⟨x, hx, hxnot⟩ := exists_mem_bern_notMem_iUnion hCH hC hab
      (fun n ↦ closure (E n)) (fun _ ↦ isClosed_closure) hall
    obtain ⟨n, hxn⟩ := mem_iUnion.mp (hcov hx)
    exact hxnot (mem_iUnion.mpr ⟨n, subset_closure hxn⟩)
  obtain ⟨n, hn⟩ := hex_n
  rw [IsNowhereDense, closure_closure] at hn
  obtain ⟨z, hzint⟩ := Set.nonempty_iff_ne_empty.mpr hn
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hzint
  have hball_sub : Metric.ball z r ⊆ closure (E n) := hball.trans interior_subset
  obtain ⟨w, hwball, hwE⟩ := mem_closure_iff.mp (hball_sub (Metric.mem_ball_self hr))
    (Metric.ball z r) Metric.isOpen_ball (Metric.mem_ball_self hr)
  have hw_inter : w ∈ Metric.ball z r ∩ Ioo a b := ⟨hwball, hwE.1.2⟩
  obtain ⟨s, hs, hsball⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.inter isOpen_Ioo) w hw_inter
  refine ⟨w - s / 2, w + s / 2, ?_, by linarith, ?_, fun y hy ↦ ?_⟩
  · have hmem : w - s / 2 ∈ Metric.ball w s := by
      rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hs)]; linarith
    exact (hsball hmem).2.1.le
  · have hmem : w + s / 2 ∈ Metric.ball w s := by
      rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hs)]; linarith
    exact (hsball hmem).2.2.le
  · by_contra hgt
    push Not at hgt
    have hopen : IsOpen (f ⁻¹' Ioi (c + ε)) := isOpen_Ioi.preimage f.continuous
    obtain ⟨δ, hδ, hbox⟩ := exists_sqBox_subset hopen hgt
    let step := min (min (y - (w - s / 2)) (1 / ((n : ℝ) + 1))) δ
    have hstep : 0 < step := lt_min (lt_min (sub_pos.mpr hy.1) (by positivity)) hδ
    let y' := y - step / 2
    have hy'_mem : y' ∈ Metric.ball w s := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hle1 : step ≤ y - (w - s / 2) := (min_le_left _ _).trans (min_le_left _ _)
      dsimp [y']
      constructor <;> linarith [hy.1, hy.2]
    have hy'_cl : y' ∈ closure (E n) := hball_sub (hsball hy'_mem).1
    have hy'_in : y' ∈ Ioo (y - step) y := ⟨by dsimp [y']; linarith, by dsimp [y']; linarith⟩
    obtain ⟨x, hxI, hxE⟩ := mem_closure_iff.mp hy'_cl (Ioo (y - step) y) isOpen_Ioo hy'_in
    have hle_n : step ≤ 1 / ((n : ℝ) + 1) := (min_le_left _ _).trans (min_le_right _ _)
    have hle_δ : step ≤ δ := min_le_right _ _
    have hlt1 : f (SorgenfreyLine.toReal.symm y, SorgenfreyLine.toReal.symm (-x)) < c + ε :=
      hxE.2 y (-x) hxI.2.le (by linarith [hxI.1]) le_rfl (by linarith [hxI.1])
    have hgt1 : c + ε < f (SorgenfreyLine.toReal.symm y, SorgenfreyLine.toReal.symm (-x)) := by
      apply hbox
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [← SorgenfreyLine.toReal_le_toReal]; simp [antiPt]
      · rw [← SorgenfreyLine.toReal_lt_toReal]
        simp only [antiPt, RingEquiv.apply_symm_apply]
        linarith
      · rw [← SorgenfreyLine.toReal_le_toReal]
        simp only [antiPt, RingEquiv.apply_symm_apply]
        linarith [hxI.2]
      · rw [← SorgenfreyLine.toReal_lt_toReal]
        simp only [antiPt, RingEquiv.apply_symm_apply]
        linarith [hxI.1]
    linarith

/-- Induction stepping down `k` layers from `N` to `N - k` in `SorgenfreyCorkscrew hCH`. -/
theorem baire_descent {X : Type*} [TopologicalSpace X]
    (chart_fn : ℤ → SorgenfreyLine × SorgenfreyLine → X)
    (hcont : ∀ n, Continuous (chart_fn n))
    (hglueH : ∀ n : ℤ, ∀ x ∈ bernA hCH,
      chart_fn (2 * n) (antiPt x) = chart_fn (2 * n + 1) (antiPt x))
    (hglueK : ∀ n : ℤ, ∀ x ∈ bernB hCH,
      chart_fn (2 * n - 1) (antiPt x) = chart_fn (2 * n) (antiPt x))
    (f : C(X, ℝ)) (N : ℤ) (k : ℕ) {c ε : ℝ} (hε : 0 < ε)
    (hstart : ∀ x ∈ Ioo (0 : ℝ) 1, f (chart_fn N (antiPt x)) ≤ c) :
    ∃ a b : ℝ, a < b ∧ ∀ x ∈ Ioo a b, f (chart_fn (N - k) (antiPt x)) ≤ c + (k : ℝ) * ε := by
  induction k with
  | zero =>
    exact ⟨0, 1, zero_lt_one, by simpa using hstart⟩
  | succ k ih =>
    obtain ⟨a, b, hab, hbound⟩ := ih
    let m : ℤ := N - k
    have hstep_sub : N - ((k + 1 : ℕ) : ℤ) = m - 1 := by omega
    rw [hstep_sub]
    let fm : C(SorgenfreyLine × SorgenfreyLine, ℝ) :=
      ⟨f ∘ chart_fn (m - 1), f.continuous.comp (hcont (m - 1))⟩
    rcases Int.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hm_eq : m = 2 * r := by omega
      have hm1_eq : m - 1 = 2 * r - 1 := by omega
      have hB : ∀ x ∈ bernB hCH ∩ Ioo a b, fm (antiPt x) ≤ c + (k : ℝ) * ε := by
        intro x ⟨hxB, hxI⟩
        change f (chart_fn (m - 1) (antiPt x)) ≤ c + (k : ℝ) * ε
        rw [hm1_eq, hglueK r x hxB, ← hm_eq]
        exact hbound x hxI
      obtain ⟨a', b', _, ha'b', _, hres⟩ := baire_step (hCH := hCH) (f := fm)
        (Or.inr rfl) hab hε hB
      refine ⟨a', b', ha'b', fun x hx ↦ ?_⟩
      have h : f (chart_fn (m - 1) (antiPt x)) ≤ c + (k : ℝ) * ε + ε := hres x hx
      push_cast
      linarith
    · have hm_eq : m = 2 * r + 1 := by omega
      have hm1_eq : m - 1 = 2 * r := by omega
      have hA : ∀ x ∈ bernA hCH ∩ Ioo a b, fm (antiPt x) ≤ c + (k : ℝ) * ε := by
        intro x ⟨hxA, hxI⟩
        change f (chart_fn (m - 1) (antiPt x)) ≤ c + (k : ℝ) * ε
        rw [hm1_eq, hglueH r x hxA, ← hm_eq]
        exact hbound x hxI
      obtain ⟨a', b', _, ha'b', _, hres⟩ := baire_step (hCH := hCH) (f := fm)
        (Or.inl rfl) hab hε hA
      refine ⟨a', b', ha'b', fun x hx ↦ ?_⟩
      have h : f (chart_fn (m - 1) (antiPt x)) ≤ c + (k : ℝ) * ε + ε := hres x hx
      push_cast
      linarith

theorem chart_glueH (n : ℤ) (x : ℝ) (hx : x ∈ bernA hCH) :
    (gluing hCH).chart (2 * n) (antiPt x) = (gluing hCH).chart (2 * n + 1) (antiPt x) := by
  have hH : antiPt x ∈ (gluing hCH).H := by
    refine ⟨?_, ?_⟩
    · simp [antiPt]
    · simpa [antiPt] using hx
  simp only [DoubleJones.Data.chart, DoubleJones.Data.slot, hH, ↓reduceIte]
  congr 1
  omega

theorem chart_glueK (n : ℤ) (x : ℝ) (hx : x ∈ bernB hCH) :
    (gluing hCH).chart (2 * n - 1) (antiPt x) = (gluing hCH).chart (2 * n) (antiPt x) := by
  have hK : antiPt x ∈ (gluing hCH).K := by
    refine ⟨?_, ?_⟩
    · simp [antiPt]
    · simpa [antiPt] using hx
  have hnotH : antiPt x ∉ (gluing hCH).H := disjoint_right.mp (gluing hCH).disjoint hK
  simp only [DoubleJones.Data.chart, DoubleJones.Data.slot, hnotH, hK, ↓reduceIte]
  congr 1
  omega

/-- Every continuous real function on `SorgenfreyCorkscrew hCH` takes the same value at `.neg`
and `.pos`. -/
theorem eq_at_ends (f : C(SorgenfreyCorkscrew hCH, ℝ)) :
    f DoubleJones.Space.neg = f DoubleJones.Space.pos := by
  by_contra hne
  wlog hlt : f DoubleJones.Space.pos < f DoubleJones.Space.neg generalizing f
  · have hlt' : (-f) DoubleJones.Space.pos < (-f) DoubleJones.Space.neg := by
      have hgt : f DoubleJones.Space.neg < f DoubleJones.Space.pos :=
        lt_of_le_of_ne (le_of_not_gt hlt) hne
      simp [hgt]
    exact this (-f) (by simp [hne]) hlt'
  let d := f DoubleJones.Space.neg - f DoubleJones.Space.pos
  have hd : 0 < d := sub_pos.mpr hlt
  have hopen_pos : IsOpen (f ⁻¹' Iio (f DoubleJones.Space.pos + d / 4)) :=
    isOpen_Iio.preimage f.continuous
  have hopen_neg : IsOpen (f ⁻¹' Ioi (f DoubleJones.Space.neg - d / 4)) :=
    isOpen_Ioi.preimage f.continuous
  obtain ⟨N₂, hN₂⟩ := ((gluing hCH).isOpen_iff.mp hopen_pos).2.2 (by change f .pos < _; linarith)
  obtain ⟨N₁, hN₁⟩ := ((gluing hCH).isOpen_iff.mp hopen_neg).2.1 (by change _ < f .neg; linarith)
  let hi : ℤ := max N₂ (N₁ + 1)
  let k : ℕ := (hi - N₁).toNat
  have hk_eq : hi - (k : ℤ) = N₁ := by
    have hge : 0 ≤ hi - N₁ := by omega
    dsimp [k]
    omega
  let ε : ℝ := d / (4 * ((k : ℝ) + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨a, b, hab, hbound⟩ := baire_descent (hCH := hCH) (gluing hCH).chart
    (gluing hCH).continuous_chart (chart_glueH (hCH := hCH)) (chart_glueK (hCH := hCH))
    f hi k hε (fun x _ ↦ (hN₂ hi (le_max_left _ _) (antiPt x)).le)
  obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hab
  have h1 := hbound x hx
  rw [hk_eq] at h1
  have h2 : f DoubleJones.Space.neg - d / 4 < f ((gluing hCH).chart N₁ (antiPt x)) :=
    hN₁ N₁ le_rfl (antiPt x)
  have hkε : (k : ℝ) * ε < d / 4 := by
    dsimp [ε]
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlt1 : (k : ℝ) / ((k : ℝ) + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
    calc (k : ℝ) * (d / (4 * ((k : ℝ) + 1))) = (d / 4) * ((k : ℝ) / ((k : ℝ) + 1)) := by
          field_simp
      _ < (d / 4) * 1 := mul_lt_mul_of_pos_left hlt1 (by positivity)
      _ = d / 4 := mul_one _
  linarith

/-- `SorgenfreyCorkscrew hCH` is not functionally Hausdorff. -/
theorem not_functionallyHausdorffSpace : ¬FunctionallyHausdorffSpace (SorgenfreyCorkscrew hCH) := by
  intro hfh
  obtain ⟨f, hfne⟩ :=
    (functionallyHausdorffSpace_iff_real.mp hfh) DoubleJones.Space.neg DoubleJones.Space.pos
      (by intro h; cases h)
  exact hfne (eq_at_ends f)

end SorgenfreyCorkscrew

/-! ### 4. The deleted Bernstein-Sorgenfrey corkscrew `DeletedSorgenfreyCorkscrew` -/

/-- The open complement of `.neg` in `SorgenfreyCorkscrew hCH`. -/
abbrev DeletedSorgenfreyCorkscrew (hCH : continuum.{0} = aleph 1) : Type :=
  ↥({(DoubleJones.Space.neg : SorgenfreyCorkscrew hCH)}ᶜ : Set _)

namespace DeletedSorgenfreyCorkscrew

variable {hCH : continuum.{0} = aleph 1}

/-- The upper ideal end `.pos`. -/
def pos : DeletedSorgenfreyCorkscrew hCH := ⟨.pos, by intro h; cases h⟩

/-- Inclusion of an integer level into `DeletedSorgenfreyCorkscrew hCH`. -/
def chart (n : ℤ) (y : SorgenfreyLine × SorgenfreyLine) : DeletedSorgenfreyCorkscrew hCH :=
  ⟨(SorgenfreyCorkscrew.gluing hCH).chart n y, by simp [DoubleJones.Data.chart]⟩

instance instNonempty : Nonempty (DeletedSorgenfreyCorkscrew hCH) := ⟨pos⟩

instance instNontrivial : Nontrivial (DeletedSorgenfreyCorkscrew hCH) :=
  ⟨⟨pos, chart 0 ((0 : ℚ), (0 : ℚ)), fun h ↦ by cases congrArg Subtype.val h⟩⟩

instance instT1Space : T1Space (DeletedSorgenfreyCorkscrew hCH) := inferInstance
instance instRegularSpace : RegularSpace (DeletedSorgenfreyCorkscrew hCH) := inferInstance
instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace (DeletedSorgenfreyCorkscrew hCH) :=
  inferInstance

/-- `DeletedSorgenfreyCorkscrew hCH` is separable. -/
instance instSeparableSpace : SeparableSpace (DeletedSorgenfreyCorkscrew hCH) := by
  let S : Set (DeletedSorgenfreyCorkscrew hCH) :=
    ⋃ (n : ℤ), chart (hCH := hCH) n ''
      range (fun q : ℚ × ℚ ↦ ((q.1 : SorgenfreyLine), (q.2 : SorgenfreyLine)))
  refine ⟨⟨S, countable_iUnion fun n ↦ (countable_range _).image _, ?_⟩⟩
  rw [dense_iff_inter_open]
  intro U hUo hUne
  have hdense_plane : Dense (range (fun q : ℚ × ℚ ↦
      ((q.1 : SorgenfreyLine), (q.2 : SorgenfreyLine)))) := by
    have heq : range (fun q : ℚ × ℚ ↦ ((q.1 : SorgenfreyLine), (q.2 : SorgenfreyLine))) =
        range ((↑) : ℚ → SorgenfreyLine) ×ˢ range ((↑) : ℚ → SorgenfreyLine) := by
      ext ⟨a, b⟩
      simp [Prod.ext_iff]
    rw [heq]
    exact SorgenfreyLine.denseRange_ratCast.prod SorgenfreyLine.denseRange_ratCast
  have hW_open : IsOpen (Subtype.val '' U) :=
    isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap U hUo
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨z, hz⟩ := (SorgenfreyCorkscrew.gluing hCH).surjective_quotient x.val
  have hopen := (SorgenfreyCorkscrew.gluing hCH).isOpen_iff.mp hW_open
  cases z with
  | neg => exact (x.property hz.symm).elim
  | pos =>
    have hpos_mem : (DoubleJones.Space.pos : SorgenfreyCorkscrew hCH) ∈ Subtype.val '' U :=
      ⟨x, hxU, hz.symm⟩
    obtain ⟨N, hN⟩ := hopen.2.2 hpos_mem
    obtain ⟨w, hwU, hweq⟩ := hN N le_rfl ((0 : ℚ), (0 : ℚ))
    have hwc : w = chart N ((0 : ℚ), (0 : ℚ)) := Subtype.ext hweq
    exact ⟨w, hwU, hwc ▸ mem_iUnion.mpr ⟨N, _, ⟨(0, 0), rfl⟩, rfl⟩⟩
  | layer n y =>
    have hy_mem : y ∈ (SorgenfreyCorkscrew.gluing hCH).chart n ⁻¹' (Subtype.val '' U) :=
      ⟨x, hxU, hz.symm⟩
    obtain ⟨p, hpQ, hpW⟩ := hdense_plane.exists_mem_open (hopen.1 n) ⟨y, hy_mem⟩
    obtain ⟨w, hwU, hweq⟩ := hpW
    have hwc : w = chart n p := Subtype.ext hweq
    exact ⟨w, hwU, hwc ▸ mem_iUnion.mpr ⟨n, p, hpQ, rfl⟩⟩

/-- `DeletedSorgenfreyCorkscrew hCH` is functionally Hausdorff: every ordinary point has a clopen
neighbourhood avoiding any other point. -/
instance instFunctionallyHausdorffSpace :
    FunctionallyHausdorffSpace (DeletedSorgenfreyCorkscrew hCH) := by
  rw [functionallyHausdorffSpace_iff_real]
  intro x y hxy
  have aux : ∀ a b : DeletedSorgenfreyCorkscrew hCH, a ≠ b → a ≠ pos →
      ∃ f : C(DeletedSorgenfreyCorkscrew hCH, ℝ), f a ≠ f b := by
    intro a b hab ha_pos
    obtain ⟨raw, hraw⟩ := (SorgenfreyCorkscrew.gluing hCH).surjective_quotient a.val
    cases raw with
    | neg => exact (a.property hraw.symm).elim
    | pos => exact (ha_pos (Subtype.ext hraw.symm)).elim
    | layer n p =>
      have ha_eq : (SorgenfreyCorkscrew.gluing hCH).chart n p = a.val := hraw
      have hba : b.val ≠ (SorgenfreyCorkscrew.gluing hCH).chart n p := by
        rw [ha_eq]
        exact fun h ↦ hab (Subtype.ext h.symm)
      obtain ⟨U, hUclop, haU, hbU, _, _⟩ :=
        SorgenfreyCorkscrew.exists_clopen_avoiding n p b.val hba
      let V : Set (DeletedSorgenfreyCorkscrew hCH) := Subtype.val ⁻¹' U
      have hVclop : IsClopen V := hUclop.preimage continuous_subtype_val
      classical
      let f : C(DeletedSorgenfreyCorkscrew hCH, ℝ) :=
        ⟨V.indicator (fun _ ↦ (1 : ℝ)), hVclop.continuous_indicator continuous_const⟩
      refine ⟨f, ?_⟩
      have haV : a ∈ V := by change a.val ∈ U; rwa [← ha_eq]
      have hfa : f a = 1 := by
        change V.indicator (fun _ ↦ (1 : ℝ)) a = 1
        exact Set.indicator_of_mem haV _
      have hfb : f b = 0 := by
        change V.indicator (fun _ ↦ (1 : ℝ)) b = 0
        exact Set.indicator_of_notMem hbU (fun _ ↦ (1 : ℝ))
      rw [hfa, hfb]
      norm_num
  by_cases hx : x = pos
  · have hy : y ≠ pos := fun h ↦ hxy (hx.trans h.symm)
    obtain ⟨f, hf⟩ := aux y x hxy.symm hy
    exact ⟨f, hf.symm⟩
  · exact aux x y hxy hx

/-- `DeletedSorgenfreyCorkscrew hCH` is not completely regular. -/
theorem not_completelyRegularSpace :
    ¬CompletelyRegularSpace (DeletedSorgenfreyCorkscrew hCH) := by
  classical
  intro hcr
  obtain ⟨U, V, hUo, hVo, hnegU, hposV, hUV⟩ := t2_separation
    (show (DoubleJones.Space.neg : SorgenfreyCorkscrew hCH) ≠ .pos by intro h; cases h)
  obtain ⟨f, hfcont, hfpos, hfout⟩ := hcr.completely_regular_isOpen pos
    (Subtype.val ⁻¹' V) (hVo.preimage continuous_subtype_val) hposV
  let F : SorgenfreyCorkscrew hCH → ℝ := fun z ↦
    if hz : z = .neg then 1 else (f ⟨z, hz⟩ : ℝ)
  have hFcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = .neg
    · subst hz
      have hev : F =ᶠ[𝓝 DoubleJones.Space.neg] fun _ ↦ (1 : ℝ) := by
        refine Filter.mem_of_superset (hUo.mem_nhds hnegU) fun w hwU ↦ ?_
        dsimp [F]
        split_ifs with hwn
        · rfl
        · have hwV : (⟨w, hwn⟩ : DeletedSorgenfreyCorkscrew hCH) ∉ Subtype.val ⁻¹' V :=
            fun h ↦ disjoint_left.mp hUV hwU h
          simp [hfout hwV]
      exact continuousAt_const.congr hev.symm
    · have hopen_compl : IsOpen ({(DoubleJones.Space.neg : SorgenfreyCorkscrew hCH)}ᶜ : Set _) :=
        isClosed_singleton.isOpen_compl
      have hcontOn :
          ContinuousOn F ({(DoubleJones.Space.neg : SorgenfreyCorkscrew hCH)}ᶜ : Set _) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : ({(DoubleJones.Space.neg : SorgenfreyCorkscrew hCH)}ᶜ : Set _).domRestrict F =
            fun w : DeletedSorgenfreyCorkscrew hCH ↦ (f w : ℝ) := by
          funext w
          change F w.val = (f w : ℝ)
          have hwne : w.val ≠ DoubleJones.Space.neg := w.property
          dsimp [F]
          rw [dite_eq_right hwne]
        rw [heq]
        exact continuous_subtype_val.comp hfcont
      exact hcontOn.continuousAt (hopen_compl.mem_nhds hz)
  have heq := SorgenfreyCorkscrew.eq_at_ends ⟨F, hFcont⟩
  have hFneg : F DoubleJones.Space.neg = 1 := by simp [F]
  have hFpos : F DoubleJones.Space.pos = 0 := by
    have hne : (DoubleJones.Space.pos : SorgenfreyCorkscrew hCH) ≠ .neg := by intro h; cases h
    dsimp [F]
    rw [dite_eq_right hne]
    change (f pos : ℝ) = 0
    simp [hfpos]
  change F DoubleJones.Space.neg = F DoubleJones.Space.pos at heq
  rw [hFneg, hFpos] at heq
  norm_num at heq

end DeletedSorgenfreyCorkscrew

end TopologyByExample
