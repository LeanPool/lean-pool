/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.CantorBendixson
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffCore

/-!
# Classical theorems in the theory of Compact Hausdorff spaces

This file proves three classical theorems in general topology (and re-exports
`TopologyByExample.CompactHausdorff.radial_countablyTight_frechetUrysohn` from
`TopologyByExample.Theorems.CompactHausdorffCore`, where it is already established):

* `TopologyByExample.CompactHausdorff.scattered_ccc_separable`: every scattered space satisfying
  the countable chain condition is separable.
* `TopologyByExample.CompactHausdorff.arhangelskii_firstCountable_compact_t2`: **Arhangel'skii's
  theorem** (1969) — every first-countable compact Hausdorff space has cardinality at most `𝔠`.
* `TopologyByExample.CompactHausdorff.mazurkiewicz_sierpinski_countable_compact_t2`:
  **Mazurkiewicz–Sierpiński theorem** (1920) — every countable compact Hausdorff space is linearly
  orderable.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology Cardinal TopologicalSpace Function
open scoped Ordinal

namespace TopologyByExample.CompactHausdorff

universe u

/-! ### Scattered spaces with the countable chain condition -/

/-- Every scattered space satisfying the countable chain condition is separable: the isolated
points form a countable dense subset. -/
theorem scattered_ccc_separable {X : Type u} [TopologicalSpace X] [ScatteredSpace X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable) :
    SeparableSpace X := by
  let D : Set X := {x : X | IsOpen ({x} : Set X)}
  have hDd : Dense D := by
    rw [dense_iff_inter_open]
    intro U hUo hUne
    obtain ⟨x, hxU, V, hVnhds, hVU⟩ := ScatteredSpace.exists_isolated (s := U) hUne
    obtain ⟨O, hOV, hOo, hxO⟩ := mem_nhds_iff.1 hVnhds
    have hEq : O ∩ U = {x} :=
      Subset.antisymm (fun y ⟨hyO, hyU⟩ ↦ hVU ⟨hOV hyO, hyU⟩)
        (singleton_subset_iff.2 ⟨hxO, hxU⟩)
    exact ⟨x, hxU, show IsOpen ({x} : Set X) from hEq ▸ hOo.inter hUo⟩
  have hDc : D.Countable := by
    let S : Set (Set X) := (fun x : X ↦ ({x} : Set X)) '' D
    have hSc : S.Countable := by
      refine hccc S ?_ ?_
      · rintro _ ⟨x, hxD, rfl⟩
        exact ⟨hxD, singleton_nonempty x⟩
      · rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ hne
        exact disjoint_singleton.2 fun h ↦ hne (congrArg _ h)
    exact MapsTo.countable_of_injOn (mapsTo_image _ D) singleton_injective.injOn hSc
  exact ⟨⟨D, hDc, hDd⟩⟩

/-! ### Arhangel'skii's cardinality theorem -/

section Arhangelskii

variable {X : Type u} [TopologicalSpace X]

/-- Cardinality bound for a union indexed by a type in `Type 0`. -/
private theorem mk_iUnion_le_lift_mul_zero {ι : Type} {α : Type u} (f : ι → Set α)
    {c : Cardinal.{u}} (hc : ∀ i, #(f i) ≤ c) :
    #(⋃ i, f i) ≤ Cardinal.lift.{u, 0} #ι * c := by
  let g : (Σ i : ULift.{u, 0} ι, f i.down) → ⋃ i, f i :=
    fun p ↦ ⟨p.2.val, mem_iUnion.2 ⟨p.1.down, p.2.property⟩⟩
  have hsurj : Surjective g := by
    rintro ⟨a, ha⟩
    rcases mem_iUnion.1 ha with ⟨i, hi⟩
    exact ⟨⟨ULift.up i, ⟨a, hi⟩⟩, rfl⟩
  calc
    #(⋃ i, f i) ≤ #(Σ i : ULift.{u, 0} ι, f i.down) := Cardinal.mk_le_of_surjective hsurj
    _ = Cardinal.sum (fun i : ULift.{u, 0} ι ↦ #(f i.down)) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : ULift.{u, 0} ι ↦ c) := Cardinal.sum_le_sum _ _ fun i ↦ hc i.down
    _ = #(ULift.{u, 0} ι) * c := by rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
    _ = Cardinal.lift.{u, 0} #ι * c := by rw [Cardinal.mk_uLift]

/-- Cardinality bound for a union indexed by a type in the same universe. -/
private theorem mk_iUnion_le_mul {ι : Type u} {α : Type u} (f : ι → Set α)
    {c : Cardinal.{u}} (hc : ∀ i, #(f i) ≤ c) :
    #(⋃ i, f i) ≤ #ι * c := by
  let g : (Σ i : ι, f i) → ⋃ i, f i :=
    fun p ↦ ⟨p.2.val, mem_iUnion.2 ⟨p.1, p.2.property⟩⟩
  have hsurj : Surjective g := by
    rintro ⟨a, ha⟩
    rcases mem_iUnion.1 ha with ⟨i, hi⟩
    exact ⟨⟨i, ⟨a, hi⟩⟩, rfl⟩
  calc
    #(⋃ i, f i) ≤ #(Σ i : ι, f i) := Cardinal.mk_le_of_surjective hsurj
    _ = Cardinal.sum (fun i : ι ↦ #(f i)) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : ι ↦ c) := Cardinal.sum_le_sum _ _ hc
    _ = #ι * c := by rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]

/-- In a first-countable Hausdorff space, the closure of a set of cardinality at most `𝔠` has
cardinality at most `𝔠`. -/
private theorem mk_closure_le_continuum [T2Space X] [FirstCountableTopology X]
    {A : Set X} (hA : #A ≤ 𝔠) : #(closure A) ≤ 𝔠 := by
  classical
  have hseq : ∀ y : closure A, ∃ f : ℕ → A, Tendsto (fun n ↦ (f n).val) atTop (𝓝 y.val) := by
    intro y
    obtain ⟨u, huA, huy⟩ := mem_closure_iff_seq_limit.1 y.property
    exact ⟨fun n ↦ ⟨u n, huA n⟩, huy⟩
  choose f hf using hseq
  let φ : closure A → (ULift.{u} ℕ → A) := fun y n ↦ f y n.down
  have hinj : Injective φ := by
    intro y₁ y₂ h
    apply Subtype.ext
    have hfun : (fun n ↦ (f y₁ n).val) = (fun n ↦ (f y₂ n).val) :=
      funext fun n ↦ congrArg Subtype.val (congrFun h (ULift.up n))
    exact tendsto_nhds_unique (hf y₁) (hfun ▸ hf y₂)
  have hnat : #(ULift.{u} ℕ) = (ℵ₀ : Cardinal.{u}) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  calc
    #(closure A) ≤ #(ULift.{u} ℕ → A) := Cardinal.mk_le_of_injective hinj
    _ = #A ^ #(ULift.{u} ℕ) := by rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
    _ = #A ^ (ℵ₀ : Cardinal.{u}) := by rw [hnat]
    _ ≤ 𝔠 ^ (ℵ₀ : Cardinal.{u}) := Cardinal.power_le_power_right hA
    _ = (2 ^ (ℵ₀ : Cardinal.{u})) ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.two_power_aleph0]
    _ = 2 ^ ((ℵ₀ : Cardinal.{u}) * ℵ₀) := by rw [← Cardinal.power_mul]
    _ = 2 ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.mul_eq_self le_rfl]
    _ = 𝔠 := Cardinal.two_power_aleph0

/-- The finsets of a type of cardinality at most `𝔠` have cardinality at most `𝔠`. -/
private theorem mk_finset_le_continuum {α : Type u} (hα : #α ≤ 𝔠) : #(Finset α) ≤ 𝔠 := by
  by_cases hinf : Infinite α
  · rw [Cardinal.mk_finset_of_infinite]
    exact hα
  · have : Finite α := not_infinite_iff_finite.1 hinf
    have : Countable (Finset α) := inferInstance
    exact Cardinal.mk_le_aleph0.trans Cardinal.aleph0_lt_continuum.le

/-- Cardinality of `OmegaOne` lifted to any universe is at most `𝔠`. -/
private theorem lift_mk_omegaOne_le_continuum :
    Cardinal.lift.{u, 0} #OmegaOne ≤ (𝔠 : Cardinal.{u}) := by
  have h0 : #OmegaOne ≤ (𝔠 : Cardinal.{0}) := by
    have hmk : #OmegaOne = Cardinal.aleph 1 := by
      change #(ω₁ : Ordinal.{0}).ToType = _
      rw [Cardinal.mk_toType, Ordinal.card_omega]
    rw [hmk]
    exact Cardinal.aleph_one_le_continuum
  have h1 := Cardinal.lift_le.{u, 0}.2 h0
  rwa [Cardinal.lift_continuum] at h1

/-- **Arhangel'skii's theorem** (1969): every first-countable compact Hausdorff space has
cardinality at most the continuum `𝔠`. -/
theorem arhangelskii_firstCountable_compact_t2 [CompactSpace X] [T2Space X]
    [FirstCountableTopology X] : #X ≤ 𝔠 := by
  classical
  have hbase : ∀ x : X, ∃ B : ℕ → Set X, (∀ n, IsOpen (B n) ∧ x ∈ B n) ∧
      ∀ V ∈ 𝓝 x, ∃ n, B n ⊆ V := by
    intro x
    obtain ⟨u, hu⟩ := Filter.exists_antitone_basis (𝓝 x)
    choose B hBu hBo hxB using fun n ↦ mem_nhds_iff.1 (hu.mem n)
    refine ⟨B, fun n ↦ ⟨hBo n, hxB n⟩, fun V hV ↦ ?_⟩
    obtain ⟨n, hn⟩ := hu.mem_iff.1 hV
    exact ⟨n, (hBu n).trans hn⟩
  choose B hBopen hBbase using hbase
  let pick : Finset (X × ℕ) → Set X := fun u ↦
    if h : (⋃ p ∈ u, B p.1 p.2) ≠ Set.univ then {Classical.choose (nonempty_compl.2 h)} else ∅
  let step : Set X → Set X := fun S ↦
    closure (S ∪ ⋃ u : Finset (↥S × ULift.{u} ℕ),
      pick (u.image fun p ↦ (p.1.val, p.2.down)))
  let F : OmegaOne → Set X :=
    WellFounded.fix (wellFounded_lt (α := OmegaOne)) fun α rec ↦
      step (closure (⋃ β : Iio α, rec β.val β.property))
  have hF_eq : ∀ α : OmegaOne, F α = step (closure (⋃ β : Iio α, F β.val)) := fun α ↦ by
    dsimp only [F]
    rw [WellFounded.fix_eq]
  have hF_closed : ∀ α : OmegaOne, IsClosed (F α) := fun α ↦ by
    rw [hF_eq α]
    exact isClosed_closure
  have hF_sub : ∀ {β α : OmegaOne}, β < α → F β ⊆ F α := fun {β α} hβα ↦ by
    rw [hF_eq α]
    exact (subset_iUnion (fun γ : Iio α ↦ F γ.val) ⟨β, hβα⟩).trans
      (subset_closure.trans (subset_union_left.trans subset_closure))
  have hF_mono : Monotone F := fun β α hle ↦ by
    rcases hle.lt_or_eq with hlt | rfl
    · exact hF_sub hlt
    · exact Subset.rfl
  have hF_card : ∀ α : OmegaOne, #(F α) ≤ 𝔠 := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      rw [hF_eq α]
      have hIio : Cardinal.lift.{u, 0} #(Iio α) ≤ (ℵ₀ : Cardinal.{u}) := by
        have h0 : #(Iio α) ≤ (ℵ₀ : Cardinal.{0}) :=
          Cardinal.le_aleph0_iff_set_countable.2 (OmegaOne.countable_Iio α)
        simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{u, 0}.2 h0
      have hU : #(⋃ β : Iio α, F β.val) ≤ 𝔠 := by
        calc
          #(⋃ β : Iio α, F β.val) ≤ Cardinal.lift.{u, 0} #(Iio α) * 𝔠 :=
            mk_iUnion_le_lift_mul_zero (fun β : Iio α ↦ F β.val) (fun β ↦ ih β.val β.property)
          _ ≤ (ℵ₀ : Cardinal.{u}) * 𝔠 := mul_le_mul' hIio le_rfl
          _ ≤ 𝔠 * 𝔠 := mul_le_mul' Cardinal.aleph0_lt_continuum.le le_rfl
          _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
      set S : Set X := closure (⋃ β : Iio α, F β.val)
      have hS : #S ≤ 𝔠 := mk_closure_le_continuum hU
      have hprod : #(↥S × ULift.{u} ℕ) ≤ 𝔠 := by
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift,
          Cardinal.mk_nat, Cardinal.lift_aleph0]
        calc
          #S * (ℵ₀ : Cardinal.{u}) ≤ 𝔠 * 𝔠 :=
            mul_le_mul' hS Cardinal.aleph0_lt_continuum.le
          _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
      have hfin : #(Finset (↥S × ULift.{u} ℕ)) ≤ 𝔠 := mk_finset_le_continuum hprod
      have hpick_le : ∀ u : Finset (X × ℕ), #(pick u) ≤ (1 : Cardinal.{u}) := by
        intro u
        dsimp only [pick]
        split_ifs
        · simp
        · simp
      let W : Set X :=
        ⋃ u : Finset (↥S × ULift.{u} ℕ), pick (u.image fun p ↦ (p.1.val, p.2.down))
      have hW : #W ≤ 𝔠 := by
        calc
          #W ≤ #(Finset (↥S × ULift.{u} ℕ)) * 1 := mk_iUnion_le_mul _ (fun u ↦ hpick_le _)
          _ = #(Finset (↥S × ULift.{u} ℕ)) := mul_one _
          _ ≤ 𝔠 := hfin
      have hunion : #((S ∪ W : Set X)) ≤ 𝔠 := by
        calc
          #((S ∪ W : Set X)) ≤ #S + #W := Cardinal.mk_union_le S W
          _ ≤ 𝔠 + 𝔠 := add_le_add hS hW
          _ = 𝔠 := Cardinal.add_eq_self Cardinal.aleph0_lt_continuum.le
      exact mk_closure_le_continuum hunion
  let U : Set X := ⋃ α : OmegaOne, F α
  have hU_closed : IsClosed U := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    obtain ⟨a, haU, hay⟩ := mem_closure_iff_seq_limit.1 hy
    choose α hα using fun n ↦ mem_iUnion.1 (haU n)
    obtain ⟨γ, hγ⟩ := OmegaOne.bddAbove_of_countable (countable_range α)
    have haγ : ∀ n, a n ∈ F γ := fun n ↦ hF_mono (hγ ⟨n, rfl⟩) (hα n)
    exact mem_iUnion.2 ⟨γ, (hF_closed γ).mem_of_tendsto hay (Eventually.of_forall haγ)⟩
  have hU_univ : U = Set.univ := by
    by_contra hne
    obtain ⟨y, hyU⟩ := nonempty_compl.2 hne
    have havoid : ∀ x : U, ∃ n : ℕ, y ∉ B x.val n := by
      intro x
      have hxy : x.val ≠ y := fun h ↦ hyU (h ▸ x.property)
      obtain ⟨n, hn⟩ := hBbase x.val ({y}ᶜ) (isClosed_singleton.isOpen_compl.mem_nhds hxy)
      exact ⟨n, fun hyB ↦ hn hyB rfl⟩
    choose idx hidx using havoid
    have hcov : U ⊆ ⋃ x : U, B x.val (idx x) := fun x hx ↦
      mem_iUnion.2 ⟨⟨x, hx⟩, (hBopen x (idx ⟨x, hx⟩)).2⟩
    obtain ⟨t, ht⟩ := hU_closed.isCompact.elim_finite_subcover (fun x : U ↦ B x.val (idx x))
      (fun x ↦ (hBopen x.val (idx x)).1) hcov
    choose β hβ using fun x : U ↦ mem_iUnion.1 x.property
    obtain ⟨δ, hδ⟩ := OmegaOne.bddAbove_of_countable ((t.countable_toSet).image β)
    let γ : OmegaOne := Order.succ δ
    set Sγ : Set X := closure (⋃ β' : Iio γ, F β'.val)
    have htS : ∀ x : U, x ∈ t → x.val ∈ Sγ := fun x hxt ↦ by
      have hlt : β x < γ := (hδ ⟨x, hxt, rfl⟩).trans_lt (Order.lt_succ δ)
      exact subset_closure (mem_iUnion.2 ⟨⟨β x, hlt⟩, hβ x⟩)
    let u : Finset (↥Sγ × ULift.{u} ℕ) :=
      t.attach.image fun x ↦ (⟨x.val.val, htS x.val x.property⟩, ULift.up (idx x.val))
    let u' : Finset (X × ℕ) := u.image fun p ↦ (p.1.val, p.2.down)
    have hu'_eq : (⋃ p ∈ u', B p.1 p.2) = ⋃ x ∈ t, B x.val (idx x) := by
      ext z
      simp only [u', u, mem_iUnion, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨p, ⟨_, ⟨x, rfl⟩, rfl⟩, hz⟩
        exact ⟨x.val, x.property, hz⟩
      · rintro ⟨x, hxt, hz⟩
        exact ⟨(x.val, idx x), ⟨(⟨x.val, htS x hxt⟩, ULift.up (idx x)),
          ⟨⟨x, hxt⟩, rfl⟩, rfl⟩, hz⟩
    have hnot_univ : (⋃ p ∈ u', B p.1 p.2) ≠ Set.univ := by
      intro huniv
      have hy : y ∈ ⋃ x ∈ t, B x.val (idx x) := by
        rw [← hu'_eq, huniv]
        exact mem_univ y
      rcases mem_iUnion₂.1 hy with ⟨x, _, hyx⟩
      exact hidx x hyx
    let w : X := Classical.choose (nonempty_compl.2 hnot_univ)
    have hw_not : w ∉ ⋃ p ∈ u', B p.1 p.2 := Classical.choose_spec (nonempty_compl.2 hnot_univ)
    have hw_pick : w ∈ pick u' := by
      dsimp only [pick]
      rw [dite_eq_left_of_eq_true (eq_true hnot_univ)]
      rfl
    have hw_Fγ : w ∈ F γ := by
      rw [hF_eq γ]
      exact subset_closure (Or.inr (mem_iUnion.2 ⟨u, hw_pick⟩))
    have hw_U : w ∈ U := mem_iUnion.2 ⟨γ, hw_Fγ⟩
    exact hw_not (hu'_eq ▸ ht hw_U)
  calc
    #X = #(Set.univ : Set X) := (Cardinal.mk_univ (α := X)).symm
    _ = #U := by rw [hU_univ]
    _ ≤ Cardinal.lift.{u, 0} #OmegaOne * 𝔠 := mk_iUnion_le_lift_mul_zero F hF_card
    _ ≤ 𝔠 * 𝔠 := mul_le_mul' lift_mk_omegaOne_le_continuum le_rfl
    _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le

end Arhangelskii

/-! ### Mazurkiewicz–Sierpiński theorem -/

section MazurkiewiczSierpinski

/-! #### Lexicographic sum of two linear orders -/

/-- Disjoint sum of two linear orders with `inl` placed below `inr`. -/
private inductive SumOrder (A B : Type u) : Type u
  | inl : A → SumOrder A B
  | inr : B → SumOrder A B

private def sumOrderLt {A B : Type u} [LinearOrder A] [LinearOrder B] :
    SumOrder A B → SumOrder A B → Prop
  | SumOrder.inl a₁, SumOrder.inl a₂ => a₁ < a₂
  | SumOrder.inl _, SumOrder.inr _ => True
  | SumOrder.inr _, SumOrder.inl _ => False
  | SumOrder.inr b₁, SumOrder.inr b₂ => b₁ < b₂

private theorem sumOrderLt_irrefl {A B : Type u} [LinearOrder A] [LinearOrder B]
    (x : SumOrder A B) : ¬ sumOrderLt x x := by
  cases x with
  | inl a => exact lt_irrefl a
  | inr b => exact lt_irrefl b

private theorem sumOrderLt_trans {A B : Type u} [LinearOrder A] [LinearOrder B]
    {x y z : SumOrder A B} (hxy : sumOrderLt x y) (hyz : sumOrderLt y z) : sumOrderLt x z := by
  cases x <;> cases y <;> cases z <;> simp only [sumOrderLt] at hxy hyz ⊢
  · exact lt_trans hxy hyz
  · exact lt_trans hxy hyz

private theorem sumOrderLt_trichotomy {A B : Type u} [LinearOrder A] [LinearOrder B]
    (x y : SumOrder A B) : sumOrderLt x y ∨ x = y ∨ sumOrderLt y x := by
  cases x with
  | inl a₁ =>
    cases y with
    | inl a₂ =>
      rcases lt_trichotomy a₁ a₂ with h | rfl | h
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
    | inr _ => exact Or.inl trivial
  | inr b₁ =>
    cases y with
    | inl _ => exact Or.inr (Or.inr trivial)
    | inr b₂ =>
      rcases lt_trichotomy b₁ b₂ with h | rfl | h
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)

private instance instLinearOrderSumOrder {A B : Type u} [LinearOrder A] [LinearOrder B] :
    LinearOrder (SumOrder A B) where
  le x y := sumOrderLt x y ∨ x = y
  lt := sumOrderLt
  le_refl _ := Or.inr rfl
  le_trans _ _ _ h₁ h₂ := by
    rcases h₁ with h₁ | rfl
    · rcases h₂ with h₂ | rfl
      · exact Or.inl (sumOrderLt_trans h₁ h₂)
      · exact Or.inl h₁
    · exact h₂
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (hyx | hEq)
      · exact sumOrderLt_irrefl x (sumOrderLt_trans h hyx)
      · subst hEq
        exact sumOrderLt_irrefl y h
    · rintro ⟨h | rfl, hnot⟩
      · exact h
      · exact (hnot (Or.inr rfl)).elim
  le_antisymm x y hxy hyx := by
    rcases hxy with hxy | rfl
    · rcases hyx with hyx | hEq
      · exact (sumOrderLt_irrefl x (sumOrderLt_trans hxy hyx)).elim
      · exact hEq.symm
    · rfl
  le_total x y := by
    rcases sumOrderLt_trichotomy x y with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

private instance instTopologicalSpaceSumOrder {A B : Type u} [LinearOrder A] [LinearOrder B] :
    TopologicalSpace (SumOrder A B) := Preorder.topology (SumOrder A B)

private instance instOrderTopologySumOrder {A B : Type u} [LinearOrder A] [LinearOrder B] :
    OrderTopology (SumOrder A B) := ⟨rfl⟩

/-! #### Lexicographic sum of countably many linear orders with a top point -/

/-- Countable lexicographic sum of linear orders `S n` (`n : ℕ`) adjoined with a top element
`top`. -/
private inductive ShellOrder (S : ℕ → Type u) : Type u
  | top : ShellOrder S
  | elt (n : ℕ) (s : S n) : ShellOrder S

private def shellOrderLt {S : ℕ → Type u} [∀ n, LinearOrder (S n)] :
    ShellOrder S → ShellOrder S → Prop
  | ShellOrder.top, _ => False
  | ShellOrder.elt _ _, ShellOrder.top => True
  | ShellOrder.elt m a, ShellOrder.elt n b => m < n ∨ ∃ h : m = n, h ▸ a < b

private theorem shellOrderLt_irrefl {S : ℕ → Type u} [∀ n, LinearOrder (S n)]
    (x : ShellOrder S) : ¬ shellOrderLt x x := by
  cases x with
  | top => exact id
  | elt m a =>
    rintro (hlt | ⟨_, ha⟩)
    · exact lt_irrefl m hlt
    · exact lt_irrefl a ha

private theorem shellOrderLt_trans {S : ℕ → Type u} [∀ n, LinearOrder (S n)]
    {x y z : ShellOrder S} (hxy : shellOrderLt x y) (hyz : shellOrderLt y z) :
    shellOrderLt x z := by
  cases x with
  | top => exact hxy.elim
  | elt m a =>
    cases y with
    | top => exact hyz.elim
    | elt n b =>
      cases z with
      | top => exact trivial
      | elt k c =>
        rcases hxy with hmn | ⟨rfl, hab⟩
        · rcases hyz with hnk | ⟨rfl, _⟩
          · exact Or.inl (lt_trans hmn hnk)
          · exact Or.inl hmn
        · rcases hyz with hnk | ⟨rfl, hbc⟩
          · exact Or.inl hnk
          · exact Or.inr ⟨rfl, lt_trans hab hbc⟩

private theorem shellOrderLt_trichotomy {S : ℕ → Type u} [∀ n, LinearOrder (S n)]
    (x y : ShellOrder S) : shellOrderLt x y ∨ x = y ∨ shellOrderLt y x := by
  cases x with
  | top =>
    cases y with
    | top => exact Or.inr (Or.inl rfl)
    | elt _ _ => exact Or.inr (Or.inr trivial)
  | elt m a =>
    cases y with
    | top => exact Or.inl trivial
    | elt n b =>
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exact Or.inl (Or.inl hlt)
      · rcases lt_trichotomy a b with hab | rfl | hba
        · exact Or.inl (Or.inr ⟨rfl, hab⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, hba⟩))
      · exact Or.inr (Or.inr (Or.inl hgt))

private instance instLinearOrderShellOrder {S : ℕ → Type u} [∀ n, LinearOrder (S n)] :
    LinearOrder (ShellOrder S) where
  le x y := shellOrderLt x y ∨ x = y
  lt := shellOrderLt
  le_refl _ := Or.inr rfl
  le_trans _ _ _ h₁ h₂ := by
    rcases h₁ with h₁ | rfl
    · rcases h₂ with h₂ | rfl
      · exact Or.inl (shellOrderLt_trans h₁ h₂)
      · exact Or.inl h₁
    · exact h₂
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (hyx | hEq)
      · exact shellOrderLt_irrefl x (shellOrderLt_trans h hyx)
      · subst hEq
        exact shellOrderLt_irrefl y h
    · rintro ⟨h | rfl, hnot⟩
      · exact h
      · exact (hnot (Or.inr rfl)).elim
  le_antisymm x y hxy hyx := by
    rcases hxy with hxy | rfl
    · rcases hyx with hyx | hEq
      · exact (shellOrderLt_irrefl x (shellOrderLt_trans hxy hyx)).elim
      · exact hEq.symm
    · rfl
  le_total x y := by
    rcases shellOrderLt_trichotomy x y with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

private instance instTopologicalSpaceShellOrder {S : ℕ → Type u} [∀ n, LinearOrder (S n)] :
    TopologicalSpace (ShellOrder S) := Preorder.topology (ShellOrder S)

private instance instOrderTopologyShellOrder {S : ℕ → Type u} [∀ n, LinearOrder (S n)] :
    OrderTopology (ShellOrder S) := ⟨rfl⟩

/-! #### Gluing linear orders on compact clopen decompositions -/

variable {X : Type u} [TopologicalSpace X]

/-- If a clopen subset `K` of a compact space `X` is partitioned into two clopen subsets `K₁` and
`K₂` that are each linearly orderable, then `K` is linearly orderable. -/
private theorem linearlyOrderable_of_clopen_union [CompactSpace X]
    {K K₁ K₂ : Set X} (hK : IsClopen K) (hK₁ : IsClopen K₁) (hK₂ : IsClopen K₂)
    (hun : K₁ ∪ K₂ = K) (hdisj : Disjoint K₁ K₂)
    (h₁ : ∃ o : LinearOrder K₁, @OrderTopology K₁ _ o.toPreorder)
    (h₂ : ∃ o : LinearOrder K₂, @OrderTopology K₂ _ o.toPreorder) :
    ∃ o : LinearOrder K, @OrderTopology K _ o.toPreorder := by
  classical
  obtain ⟨o₁, ho₁⟩ := h₁
  obtain ⟨o₂, ho₂⟩ := h₂
  let := o₁
  let := o₂
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isClosed.isCompact
  have hmem₂ : ∀ {y : X}, y ∈ K → y ∉ K₁ → y ∈ K₂ := fun {y} hyK hy1 ↦
    (hun.symm ▸ hyK : y ∈ K₁ ∪ K₂).resolve_left hy1
  let e : K ≃ SumOrder K₁ K₂ :=
    { toFun := fun y ↦
        if h : y.val ∈ K₁ then SumOrder.inl ⟨y.val, h⟩
        else SumOrder.inr ⟨y.val, hmem₂ y.property h⟩
      invFun := fun
        | SumOrder.inl a => ⟨a.val, hun ▸ Or.inl a.property⟩
        | SumOrder.inr b => ⟨b.val, hun ▸ Or.inr b.property⟩
      left_inv := fun y ↦ by
        dsimp only
        split_ifs <;> rfl
      right_inv := fun s ↦ by
        cases s with
        | inl a => simp [a.property]
        | inr b =>
          have hb : b.val ∉ K₁ := disjoint_right.1 hdisj b.property
          simp [hb] }
  have he_cont : Continuous e := by
    rw [OrderTopology.topology_eq_generate_intervals (α := SumOrder K₁ K₂),
      continuous_generateFrom_iff]
    rintro _ ⟨t, rfl | rfl⟩
    · cases t with
      | inl a =>
        have hEq : e ⁻¹' Ioi (SumOrder.inl a : SumOrder K₁ K₂) =
            Subtype.val ⁻¹' ((Subtype.val '' (Ioi a : Set K₁)) ∪ K₂) := by
          ext y
          simp only [mem_preimage, mem_Ioi, mem_union, mem_image, e, Equiv.coe_fn_mk]
          by_cases hy : y.val ∈ K₁
          · rw [dite_eq_left_of_eq_true (eq_true hy)]
            have hy2 : y.val ∉ K₂ := disjoint_left.1 hdisj hy
            simp only [hy2, or_false]
            constructor
            · intro hlt
              exact ⟨⟨y.val, hy⟩, hlt, rfl⟩
            · rintro ⟨a', ha', ha'y⟩
              have : (⟨y.val, hy⟩ : K₁) = a' := Subtype.ext ha'y.symm
              change a < ⟨y.val, hy⟩
              simpa only [this] using ha'
          · rw [dite_eq_right_of_eq_false (eq_false hy)]
            exact ⟨fun _ ↦ Or.inr (hmem₂ y.property hy), fun _ ↦ trivial⟩
        rw [hEq]
        exact ((hK₁.isOpen.isOpenMap_subtype_val _ isOpen_Ioi).union hK₂.isOpen).preimage
          continuous_subtype_val
      | inr b =>
        have hEq : e ⁻¹' Ioi (SumOrder.inr b : SumOrder K₁ K₂) =
            Subtype.val ⁻¹' (Subtype.val '' (Ioi b : Set K₂)) := by
          ext y
          simp only [mem_preimage, mem_Ioi, mem_image, e, Equiv.coe_fn_mk]
          by_cases hy : y.val ∈ K₁
          · rw [dite_eq_left_of_eq_true (eq_true hy)]
            constructor
            · intro h; exact h.elim
            · rintro ⟨b', _, hb'y⟩
              exact ((disjoint_left.1 hdisj hy) (hb'y ▸ b'.property)).elim
          · rw [dite_eq_right_of_eq_false (eq_false hy)]
            constructor
            · intro hlt
              exact ⟨⟨y.val, hmem₂ y.property hy⟩, hlt, rfl⟩
            · rintro ⟨b', hb', hb'y⟩
              have : (⟨y.val, hmem₂ y.property hy⟩ : K₂) = b' := Subtype.ext hb'y.symm
              change b < ⟨y.val, hmem₂ y.property hy⟩
              simpa only [this] using hb'
        rw [hEq]
        exact (hK₂.isOpen.isOpenMap_subtype_val _ isOpen_Ioi).preimage continuous_subtype_val
    · cases t with
      | inl a =>
        have hEq : e ⁻¹' Iio (SumOrder.inl a : SumOrder K₁ K₂) =
            Subtype.val ⁻¹' (Subtype.val '' (Iio a : Set K₁)) := by
          ext y
          simp only [mem_preimage, mem_Iio, mem_image, e, Equiv.coe_fn_mk]
          by_cases hy : y.val ∈ K₁
          · rw [dite_eq_left_of_eq_true (eq_true hy)]
            constructor
            · intro hlt
              exact ⟨⟨y.val, hy⟩, hlt, rfl⟩
            · rintro ⟨a', ha', ha'y⟩
              have : (⟨y.val, hy⟩ : K₁) = a' := Subtype.ext ha'y.symm
              change (⟨y.val, hy⟩ : K₁) < a
              simpa only [this] using ha'
          · rw [dite_eq_right_of_eq_false (eq_false hy)]
            constructor
            · intro h; exact h.elim
            · rintro ⟨a', _, ha'y⟩
              exact (hy (ha'y ▸ a'.property)).elim
        rw [hEq]
        exact (hK₁.isOpen.isOpenMap_subtype_val _ isOpen_Iio).preimage continuous_subtype_val
      | inr b =>
        have hEq : e ⁻¹' Iio (SumOrder.inr b : SumOrder K₁ K₂) =
            Subtype.val ⁻¹' (K₁ ∪ Subtype.val '' (Iio b : Set K₂)) := by
          ext y
          simp only [mem_preimage, mem_Iio, mem_union, mem_image, e, Equiv.coe_fn_mk]
          by_cases hy : y.val ∈ K₁
          · rw [dite_eq_left_of_eq_true (eq_true hy)]
            exact ⟨fun _ ↦ Or.inl hy, fun _ ↦ trivial⟩
          · rw [dite_eq_right_of_eq_false (eq_false hy)]
            simp only [hy, false_or]
            constructor
            · intro hlt
              exact ⟨⟨y.val, hmem₂ y.property hy⟩, hlt, rfl⟩
            · rintro ⟨b', hb', hb'y⟩
              have : (⟨y.val, hmem₂ y.property hy⟩ : K₂) = b' := Subtype.ext hb'y.symm
              change (⟨y.val, hmem₂ y.property hy⟩ : K₂) < b
              simpa only [this] using hb'
        rw [hEq]
        exact (hK₁.isOpen.union (hK₂.isOpen.isOpenMap_subtype_val _ isOpen_Iio)).preimage
          continuous_subtype_val
  let hhomeo : K ≃ₜ SumOrder K₁ K₂ := Continuous.homeoOfEquivCompactToT2 (f := e) he_cont
  exact (Homeomorph.linearlyOrderable_iff hhomeo).2 ⟨inferInstance, inferInstance⟩

/-- If a clopen subset `K` of a compact Hausdorff space has a decreasing sequence of clopen sets
`V n` starting at `V 0 = K` with `⋂ n, V n = {x}`, and every shell `V n \ V (n + 1)` is linearly
orderable, then `K` is linearly orderable. -/
private theorem linearlyOrderable_of_clopen_shells [CompactSpace X] [T2Space X]
    {K : Set X} {x : X} {V : ℕ → Set X}
    (hV0 : V 0 = K) (hVclop : ∀ n, IsClopen (V n)) (hVanti : Antitone V)
    (hVx : ∀ n, x ∈ V n) (hVinter : ⋂ n, V n = {x})
    (hshell : ∀ n, ∃ o : LinearOrder ↥(V n \ V (n + 1)),
      @OrderTopology ↥(V n \ V (n + 1)) _ o.toPreorder) :
    ∃ o : LinearOrder K, @OrderTopology K _ o.toPreorder := by
  classical
  let S : ℕ → Set X := fun n ↦ V n \ V (n + 1)
  have hSclop : ∀ n, IsClopen (S n) := fun n ↦
    ⟨(hVclop n).isClosed.sdiff (hVclop (n + 1)).isOpen,
      (hVclop n).isOpen.sdiff (hVclop (n + 1)).isClosed⟩
  have hSK : ∀ n, S n ⊆ K := fun n ↦ sdiff_subset.trans (hV0 ▸ hVanti (Nat.zero_le n))
  have hxnotS : ∀ n, x ∉ S n := fun n hx ↦ hx.2 (hVx (n + 1))
  have hSdisj : Pairwise fun m n ↦ Disjoint (S m) (S n) := by
    intro m n hmn
    rw [disjoint_left]
    intro y hym hyn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hym.2 (hVanti hlt hyn.1)
    · exact hyn.2 (hVanti hgt hym.1)
  have huniq : ∀ y ∈ K, y ≠ x → ∃! n : ℕ, y ∈ S n := by
    intro y hyK hyx
    have hnot : ∃ m : ℕ, y ∉ V m := by
      by_contra hall
      push Not at hall
      exact hyx (mem_singleton_iff.1 (hVinter ▸ mem_iInter.2 hall))
    let m := Nat.find hnot
    have hm_not : y ∉ V m := Nat.find_spec hnot
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hm_not (h0 ▸ hV0.symm ▸ hyK)
    let n := m - 1
    have hmn : n + 1 = m := Nat.sub_add_cancel hm_pos
    have hyn : y ∈ V n := by
      by_contra hnotn
      exact Nat.find_min hnot (show n < m by omega) hnotn
    refine ⟨n, ⟨hyn, hmn.symm ▸ hm_not⟩, fun k hyk ↦ ?_⟩
    by_contra hkn
    exact (disjoint_left.1 (hSdisj hkn)) hyk ⟨hyn, hmn.symm ▸ hm_not⟩
  choose oS hoS using hshell
  let : ∀ n, LinearOrder ↥(S n) := oS
  let : ∀ n, OrderTopology ↥(S n) := hoS
  have hKclop : IsClopen K := hV0 ▸ hVclop 0
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKclop.isClosed.isCompact
  let idxOf : ∀ (y : K), y.val ≠ x → ℕ := fun y hy ↦ (huniq y.val y.property hy).exists.choose
  have hidxOf_mem : ∀ (y : K) (hy : y.val ≠ x), y.val ∈ S (idxOf y hy) :=
    fun y hy ↦ (huniq y.val y.property hy).exists.choose_spec
  have hidxOf_eq : ∀ (y : K) (hy : y.val ≠ x) {n : ℕ}, y.val ∈ S n → idxOf y hy = n :=
    fun y hy {n} hyn ↦ by
      by_contra hne
      exact (disjoint_left.1 (hSdisj hne)) (hidxOf_mem y hy) hyn
  let e : K ≃ ShellOrder (fun n ↦ ↥(S n)) :=
    { toFun := fun y ↦
        if h : y.val = x then ShellOrder.top
        else ShellOrder.elt (idxOf y h) ⟨y.val, hidxOf_mem y h⟩
      invFun := fun
        | ShellOrder.top => ⟨x, hV0 ▸ hVx 0⟩
        | ShellOrder.elt n s => ⟨s.val, hSK n s.property⟩
      left_inv := fun y ↦ by
        dsimp only
        split_ifs with h
        · exact Subtype.ext h.symm
        · rfl
      right_inv := fun t ↦ by
        cases t with
        | top => simp
        | elt n s =>
          have hsx : s.val ≠ x := fun h ↦ hxnotS n (h ▸ s.property)
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false hsx)]
          have hidx : idxOf ⟨s.val, hSK n s.property⟩ hsx = n :=
            hidxOf_eq ⟨s.val, hSK n s.property⟩ hsx s.property
          have hEq : ∀ {m k : ℕ} {a : ↥(S m)} {b : ↥(S k)},
              m = k → a.val = b.val →
              (ShellOrder.elt m a : ShellOrder (fun i ↦ ↥(S i))) =
                ShellOrder.elt k b := by
            intro m k a b hm hab
            subst hm
            exact congrArg (ShellOrder.elt (S := fun i ↦ ↥(S i)) m) (Subtype.ext hab)
          exact hEq hidx rfl }
  have he_cont : Continuous e := by
    rw [OrderTopology.topology_eq_generate_intervals (α := ShellOrder (fun n ↦ ↥(S n))),
      continuous_generateFrom_iff]
    rintro _ ⟨t, rfl | rfl⟩
    · cases t with
      | top =>
        have hEq : e ⁻¹' Ioi (ShellOrder.top : ShellOrder (fun n ↦ ↥(S n))) = ∅ := by
          ext y; simp [Ioi, LT.lt, shellOrderLt]
        rw [hEq]; exact isOpen_empty
      | elt n s =>
        have hEq : e ⁻¹' Ioi (ShellOrder.elt n s : ShellOrder (fun n ↦ ↥(S n))) =
            Subtype.val ⁻¹' (V (n + 1) ∪ Subtype.val '' (Ioi s : Set ↥(S n))) := by
          ext y
          simp only [mem_preimage, mem_Ioi, mem_union, mem_image, e, Equiv.coe_fn_mk]
          by_cases hyx : y.val = x
          · rw [dite_eq_left_of_eq_true (eq_true hyx)]
            exact ⟨fun _ ↦ Or.inl (hyx ▸ hVx (n + 1)), fun _ ↦ trivial⟩
          · rw [dite_eq_right_of_eq_false (eq_false hyx)]
            set m := idxOf y hyx
            have hym : y.val ∈ S m := hidxOf_mem y hyx
            constructor
            · rintro (hnm | ⟨rfl, hlt⟩)
              · exact Or.inl (hVanti hnm hym.1)
              · exact Or.inr ⟨⟨y.val, hym⟩, hlt, rfl⟩
            · rintro (hyV | ⟨s', hs', hs'y⟩)
              · left
                by_contra hle
                exact hym.2 (hVanti (Nat.succ_le_succ (le_of_not_gt hle)) hyV)
              · have hmn : m = n := hidxOf_eq y hyx (hs'y ▸ s'.property)
                right
                refine ⟨hmn.symm, ?_⟩
                subst hmn
                have : (⟨y.val, hym⟩ : S m) = s' := Subtype.ext hs'y.symm
                simpa only [this] using hs'
        rw [hEq]
        exact ((hVclop (n + 1)).isOpen.union
          ((hSclop n).isOpen.isOpenMap_subtype_val _ isOpen_Ioi)).preimage continuous_subtype_val
    · cases t with
      | top =>
        have hEq : e ⁻¹' Iio (ShellOrder.top : ShellOrder (fun n ↦ ↥(S n))) =
            Subtype.val ⁻¹' ({x}ᶜ : Set X) := by
          ext y
          simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, e, Equiv.coe_fn_mk]
          by_cases hyx : y.val = x
          · rw [dite_eq_left_of_eq_true (eq_true hyx)]
            exact ⟨fun h ↦ h.elim, fun h ↦ (h hyx).elim⟩
          · rw [dite_eq_right_of_eq_false (eq_false hyx)]
            exact ⟨fun _ ↦ hyx, fun _ ↦ trivial⟩
        rw [hEq]
        exact isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
      | elt n s =>
        have hEq : e ⁻¹' Iio (ShellOrder.elt n s : ShellOrder (fun n ↦ ↥(S n))) =
            Subtype.val ⁻¹' ((⋃ m < n, S m) ∪ Subtype.val '' (Iio s : Set ↥(S n))) := by
          ext y
          simp only [mem_preimage, mem_Iio, mem_union, mem_iUnion, mem_image, e, Equiv.coe_fn_mk]
          by_cases hyx : y.val = x
          · rw [dite_eq_left_of_eq_true (eq_true hyx)]
            constructor
            · intro h; exact h.elim
            · rintro (⟨m, _, hym⟩ | ⟨s', _, hs'y⟩)
              · exact (hxnotS m (hyx ▸ hym)).elim
              · exact (hxnotS n (hyx ▸ hs'y ▸ s'.property)).elim
          · rw [dite_eq_right_of_eq_false (eq_false hyx)]
            set m := idxOf y hyx
            have hym : y.val ∈ S m := hidxOf_mem y hyx
            constructor
            · rintro (hmn | ⟨rfl, hlt⟩)
              · exact Or.inl ⟨m, hmn, hym⟩
              · exact Or.inr ⟨⟨y.val, hym⟩, hlt, rfl⟩
            · rintro (⟨k, hkn, hyk⟩ | ⟨s', hs', hs'y⟩)
              · have hmk : m = k := hidxOf_eq y hyx hyk
                exact Or.inl (by change m < n; rw [hmk]; exact hkn)
              · have hmn : m = n := hidxOf_eq y hyx (hs'y ▸ s'.property)
                right
                refine ⟨hmn, ?_⟩
                subst hmn
                have : (⟨y.val, hym⟩ : S m) = s' := Subtype.ext hs'y.symm
                simpa only [this] using hs'
        rw [hEq]
        exact ((isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦ (hSclop m).isOpen).union
          ((hSclop n).isOpen.isOpenMap_subtype_val _ isOpen_Iio)).preimage continuous_subtype_val
  let hhomeo : K ≃ₜ ShellOrder (fun n ↦ ↥(S n)) :=
    Continuous.homeoOfEquivCompactToT2 (f := e) he_cont
  exact (Homeomorph.linearlyOrderable_iff hhomeo).2 ⟨inferInstance, inferInstance⟩

/-! #### Cantor–Bendixson helpers for countable compact Hausdorff spaces -/

private theorem isClosed_derivedSet_inter {s : Set X} (hs : IsClosed s) :
    IsClosed (derivedSet s ∩ s) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have hxs : x ∈ s := closure_minimal inter_subset_right hs hx
  refine ⟨?_, hxs⟩
  rw [mem_derivedSet, accPt_iff_nhds]
  intro U hU
  obtain ⟨O, hOU, hOo, hxO⟩ := mem_nhds_iff.1 hU
  obtain ⟨y, hyO, hyD, hys⟩ := mem_closure_iff.1 hx O hOo hxO
  by_cases hyx : y = x
  · subst hyx
    exact (accPt_iff_nhds.1 hyD) U hU
  · exact ⟨y, ⟨hOU hyO, hys⟩, hyx⟩

private theorem isClosed_iteratedDerivedSet_univ (α : Ordinal.{u}) :
    IsClosed (iteratedDerivedSet (Set.univ : Set X) α) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [iteratedDerivedSet_zero]
    exact isClosed_univ
  | add_one β ih =>
    rw [iteratedDerivedSet_succ]
    exact isClosed_derivedSet_inter ih
  | limit α hα ih =>
    rw [iteratedDerivedSet_limit hα]
    exact isClosed_iInter fun β ↦ isClosed_iInter fun hβ ↦ ih β hβ

private theorem antitone_iteratedDerivedSet_univ :
    Antitone (iteratedDerivedSet (Set.univ : Set X)) := by
  intro α β hαβ
  induction β using Ordinal.limitRecOn with
  | zero =>
    have hα : α = 0 := nonpos_iff_eq_zero.1 hαβ
    subst hα; exact Subset.rfl
  | add_one γ ih =>
    rcases hαβ.lt_or_eq with hlt | rfl
    · have hle : α ≤ γ := Order.le_of_lt_add_one hlt
      rw [iteratedDerivedSet_succ]
      exact inter_subset_right.trans (ih hle)
    · exact Subset.rfl
  | limit β hβ ih =>
    rcases hαβ.lt_or_eq with hlt | rfl
    · rw [iteratedDerivedSet_limit hβ]
      exact iInter₂_subset α hlt
    · exact Subset.rfl

/-- If `K` is closed in compact Hausdorff `X` and avoids `iteratedDerivedSet univ (β + 1)`, then
`K ∩ iteratedDerivedSet univ β` is finite. -/
private theorem finite_inter_iteratedDerivedSet [CompactSpace X]
    {K : Set X} (hK : IsClosed K) {β : Ordinal.{u}}
    (hdisj : K ∩ iteratedDerivedSet (Set.univ : Set X) (β + 1) = ∅) :
    (K ∩ iteratedDerivedSet (Set.univ : Set X) β).Finite := by
  classical
  set A : Set X := K ∩ iteratedDerivedSet (Set.univ : Set X) β
  have hAc : IsClosed A := hK.inter (isClosed_iteratedDerivedSet_univ β)
  have hiso : ∀ z ∈ A, ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ U ∩ A = {z} := by
    intro z hzA
    have hnot : z ∉ iteratedDerivedSet (Set.univ : Set X) (β + 1) := fun h ↦ by
      have : z ∈ K ∩ iteratedDerivedSet (Set.univ : Set X) (β + 1) := ⟨hzA.1, h⟩
      rw [hdisj] at this
      exact this
    rw [iteratedDerivedSet_succ] at hnot
    have hnotacc : ¬ AccPt z (𝓟 (iteratedDerivedSet (Set.univ : Set X) β)) :=
      fun hacc ↦ hnot ⟨hacc, hzA.2⟩
    rw [accPt_iff_nhds] at hnotacc
    push Not at hnotacc
    rcases hnotacc with ⟨V, hVnhds, hV⟩
    obtain ⟨U, hUV, hUo, hzU⟩ := mem_nhds_iff.1 hVnhds
    refine ⟨U, hUo, hzU, Subset.antisymm (fun y ⟨hyU, hyA⟩ ↦ ?_)
      (singleton_subset_iff.2 ⟨hzU, hzA⟩)⟩
    exact hV y ⟨hUV hyU, hyA.2⟩
  choose U hUo hzU hUeq using hiso
  obtain ⟨t, ht⟩ := hAc.isCompact.elim_finite_subcover (fun z : A ↦ U z.val z.property)
    (fun z ↦ hUo z.val z.property) (fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, hzU z hz⟩)
  have hsub : A ⊆ Subtype.val '' (t : Set A) := by
    intro y hyA
    rcases mem_iUnion₂.1 (ht hyA) with ⟨z, hzt, hyU⟩
    have hyz : y = z.val := mem_singleton_iff.1 ((hUeq z.val z.property) ▸ ⟨hyU, hyA⟩)
    exact ⟨z, hzt, hyz.symm⟩
  exact (t.finite_toSet.image Subtype.val).subset hsub

/-- If `K` is a nonempty closed subset of compact Hausdorff `X` avoiding
`iteratedDerivedSet univ β`, then `K` already avoids `iteratedDerivedSet univ (γ + 1)` for some
`γ < β`. -/
private theorem exists_lt_inter_succ_eq_empty [CompactSpace X]
    {K : Set X} (hK : IsClosed K) (hKne : K.Nonempty) {β : Ordinal.{u}}
    (hdisj : K ∩ iteratedDerivedSet (Set.univ : Set X) β = ∅) :
    ∃ γ < β, K ∩ iteratedDerivedSet (Set.univ : Set X) (γ + 1) = ∅ := by
  let S : Set Ordinal.{u} := {α | K ∩ iteratedDerivedSet (Set.univ : Set X) α = ∅}
  have hSne : S.Nonempty := ⟨β, hdisj⟩
  let α₀ : Ordinal.{u} := wellFounded_lt.min S hSne
  have hα₀_mem : K ∩ iteratedDerivedSet (Set.univ : Set X) α₀ = ∅ :=
    wellFounded_lt.min_mem S hSne
  have hα₀_le : α₀ ≤ β := le_of_not_gt fun h ↦ wellFounded_lt.not_lt_min S hdisj h
  have hα₀_ne : α₀ ≠ 0 := by
    intro h0
    rw [h0, iteratedDerivedSet_zero, inter_univ] at hα₀_mem
    exact hKne.ne_empty hα₀_mem
  have hnot_lim : ¬ Order.IsSuccLimit α₀ := by
    intro hlim
    have hnonempty : ∀ γ : Iio α₀, (K ∩ iteratedDerivedSet (Set.univ : Set X) γ.val).Nonempty := by
      intro γ
      refine Set.nonempty_iff_ne_empty.2 fun hemp ↦ ?_
      exact wellFounded_lt.not_lt_min S hemp γ.property
    have h0lt : (0 : Ordinal.{u}) < α₀ := pos_iff_ne_zero.2 hα₀_ne
    have : Nonempty (Iio α₀) := ⟨⟨0, h0lt⟩⟩
    have hdir : Directed (· ⊇ ·) fun γ : Iio α₀ ↦
        K ∩ iteratedDerivedSet (Set.univ : Set X) γ.val := by
      intro γ₁ γ₂
      refine ⟨⟨max γ₁.val γ₂.val, mem_Iio.2 (max_lt γ₁.property γ₂.property)⟩, ?_, ?_⟩
      · exact inter_subset_inter_right K (antitone_iteratedDerivedSet_univ (le_max_left _ _))
      · exact inter_subset_inter_right K (antitone_iteratedDerivedSet_univ (le_max_right _ _))
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun γ : Iio α₀ ↦ K ∩ iteratedDerivedSet (Set.univ : Set X) γ.val)
      hdir hnonempty
      (fun γ ↦ (hK.inter (isClosed_iteratedDerivedSet_univ γ.val)).isCompact)
      (fun γ ↦ hK.inter (isClosed_iteratedDerivedSet_univ γ.val))
    have hzK : z ∈ K := (mem_iInter.1 hz ⟨0, h0lt⟩).1
    have hzD : z ∈ iteratedDerivedSet (Set.univ : Set X) α₀ := by
      rw [iteratedDerivedSet_limit hlim]
      exact mem_iInter₂.2 fun γ hγ ↦ (mem_iInter.1 hz ⟨γ, hγ⟩).2
    have : z ∈ K ∩ iteratedDerivedSet (Set.univ : Set X) α₀ := ⟨hzK, hzD⟩
    rw [hα₀_mem] at this
    exact this
  have hsucc : ∃ γ, α₀ = γ + 1 := by
    revert hα₀_ne hnot_lim
    induction α₀ using Ordinal.limitRecOn with
    | zero => intro h _; exact (h rfl).elim
    | add_one γ _ => intro _ _; exact ⟨γ, rfl⟩
    | limit _ hlim _ => intro _ h; exact (h hlim).elim
  obtain ⟨γ, hγeq⟩ := hsucc
  rw [hγeq] at hα₀_le hα₀_mem
  have hγlt : γ < γ + 1 := by
    rw [← Order.succ_eq_add_one]
    exact Order.lt_succ γ
  exact ⟨γ, hγlt.trans_le hα₀_le, hα₀_mem⟩

/-- **Mazurkiewicz–Sierpiński theorem** (1920): every countable compact Hausdorff space is
linearly orderable. -/
theorem mazurkiewicz_sierpinski_countable_compact_t2 [CompactSpace X] [T2Space X] [Countable X] :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder := by
  classical
  have : ScatteredSpace X := compact_t2_countable_scattered
  have : TotallyDisconnectedSpace X := inferInstance
  have : ZeroDimensionalSpace X := inferInstance
  have hmain : ∀ (β : Ordinal.{u}) (n : ℕ) (K : Set X),
      IsClopen K →
      K ∩ iteratedDerivedSet (Set.univ : Set X) (β + 1) = ∅ →
      (K ∩ iteratedDerivedSet (Set.univ : Set X) β).ncard = n →
      ∃ o : LinearOrder K, @OrderTopology K _ o.toPreorder := by
    intro β
    induction β using WellFoundedLT.induction with
    | ind β ihβ =>
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ihn =>
        intro K hKclop hKsucc hKcard
        have hKfin : (K ∩ iteratedDerivedSet (Set.univ : Set X) β).Finite :=
          finite_inter_iteratedDerivedSet hKclop.isClosed hKsucc
        match n with
        | 0 =>
          have hKβ_empty : K ∩ iteratedDerivedSet (Set.univ : Set X) β = ∅ :=
            (Set.ncard_eq_zero hKfin).1 hKcard
          rcases K.eq_empty_or_nonempty with rfl | hKne
          · have : IsEmpty (∅ : Set X) := inferInstance
            let o : LinearOrder (∅ : Set X) :=
              { le := fun x _ ↦ x.property.elim
                lt := fun x _ ↦ x.property.elim
                le_refl := fun x ↦ x.property.elim
                le_trans := fun x _ _ _ _ ↦ x.property.elim
                lt_iff_le_not_ge := fun x _ ↦ x.property.elim
                le_antisymm := fun x _ _ _ ↦ x.property.elim
                le_total := fun x _ ↦ x.property.elim
                toDecidableLE := fun x _ ↦ x.property.elim }
            exact ⟨o, ⟨Subsingleton.elim _ _⟩⟩
          · obtain ⟨γ, hγβ, hγsucc⟩ :=
              exists_lt_inter_succ_eq_empty hKclop.isClosed hKne hKβ_empty
            exact ihβ γ hγβ _ K hKclop hγsucc rfl
        | 1 =>
          obtain ⟨x, hx_eq⟩ :=
            (Set.ncard_eq_one (s := K ∩ iteratedDerivedSet (Set.univ : Set X) β)).1 hKcard
          have hxK : x ∈ K := (hx_eq.symm ▸ mem_singleton x).1
          have : Nonempty X := ⟨x⟩
          obtain ⟨enum, henum⟩ := exists_surjective_nat X
          have hclop_sep : ∀ k : ℕ, ∃ C : Set X, IsClopen C ∧ x ∈ C ∧
              (enum k ≠ x → enum k ∉ C) := by
            intro k
            by_cases hk : enum k = x
            · exact ⟨Set.univ, isClopen_univ, mem_univ x, fun h ↦ (h hk).elim⟩
            · have hU : ({enum k}ᶜ : Set X) ∈ 𝓝 x :=
                isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hk)
              obtain ⟨C, hCclop, hxC, hCsub⟩ :=
                (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.1
                  inferInstance).mem_nhds_iff.1 hU
              exact ⟨C, hCclop, hxC, fun _ hmem ↦ hCsub hmem rfl⟩
          choose C hCclop hxC hCsep using hclop_sep
          let V : ℕ → Set X := Nat.rec K fun k prev ↦ prev ∩ C k
          have hV0 : V 0 = K := rfl
          have hVclop : ∀ k, IsClopen (V k) := fun k ↦ by
            induction k with
            | zero => exact hKclop
            | succ k ih => exact ih.inter (hCclop k)
          have hVanti : Antitone V := antitone_nat_of_succ_le fun k ↦ inter_subset_left
          have hVx : ∀ k, x ∈ V k := fun k ↦ by
            induction k with
            | zero => exact hxK
            | succ k ih => exact ⟨ih, hxC k⟩
          have hVinter : ⋂ k, V k = {x} := by
            apply Subset.antisymm
            · intro y hy
              by_contra hyx
              obtain ⟨k, hk⟩ := henum y
              have hyk : y ∈ V (k + 1) := mem_iInter.1 hy (k + 1)
              exact hCsep k (hk.symm ▸ hyx) (hk ▸ hyk.2)
            · exact singleton_subset_iff.2 (mem_iInter.2 hVx)
          refine linearlyOrderable_of_clopen_shells hV0 hVclop hVanti hVx hVinter fun k ↦ ?_
          set Sk : Set X := V k \ V (k + 1)
          have hSkclop : IsClopen Sk :=
            ⟨(hVclop k).isClosed.sdiff (hVclop (k + 1)).isOpen,
              (hVclop k).isOpen.sdiff (hVclop (k + 1)).isClosed⟩
          have hSkK : Sk ⊆ K := sdiff_subset.trans (hV0 ▸ hVanti (Nat.zero_le k))
          have hSk_succ : Sk ∩ iteratedDerivedSet (Set.univ : Set X) (β + 1) = ∅ :=
            eq_empty_of_subset_empty (hKsucc ▸ inter_subset_inter_left _ hSkK)
          have hSk_β : Sk ∩ iteratedDerivedSet (Set.univ : Set X) β = ∅ := by
            apply eq_empty_of_forall_notMem
            intro y ⟨hySk, hyD⟩
            have hyx : y = x := mem_singleton_iff.1 (hx_eq ▸ ⟨hSkK hySk, hyD⟩)
            exact hySk.2 (hyx ▸ hVx (k + 1))
          exact ihn 0 (by omega) Sk hSkclop hSk_succ (by rw [hSk_β, Set.ncard_empty])
        | k + 2 =>
          have hne_inter : (K ∩ iteratedDerivedSet (Set.univ : Set X) β).Nonempty :=
            Set.nonempty_of_ncard_ne_zero (by omega)
          obtain ⟨x, hxA⟩ := hne_inter
          let F : Set X := (K ∩ iteratedDerivedSet (Set.univ : Set X) β) \ {x}
          have hFclosed : IsClosed F := (hKfin.subset sdiff_subset).isClosed
          have hopen : IsOpen (K \ F) := hKclop.isOpen.sdiff hFclosed
          have hxKF : x ∈ K \ F := ⟨hxA.1, fun h ↦ h.2 rfl⟩
          obtain ⟨U, hUclop, hxU, hUKF⟩ :=
            (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.1 inferInstance).mem_nhds_iff.1
              (hopen.mem_nhds hxKF)
          have hUK : U ⊆ K := hUKF.trans sdiff_subset
          let K₁ : Set X := U
          let K₂ : Set X := K \ U
          have hK₁clop : IsClopen K₁ := hUclop
          have hK₂clop : IsClopen K₂ :=
            ⟨hKclop.isClosed.sdiff hUclop.isOpen, hKclop.isOpen.sdiff hUclop.isClosed⟩
          have hK₁_inter : K₁ ∩ iteratedDerivedSet (Set.univ : Set X) β = {x} := by
            apply Subset.antisymm
            · intro y ⟨hyU, hyD⟩
              by_contra hyx
              exact (hUKF hyU).2 ⟨⟨hUK hyU, hyD⟩, hyx⟩
            · exact singleton_subset_iff.2 ⟨hxU, hxA.2⟩
          have hK₂_inter : K₂ ∩ iteratedDerivedSet (Set.univ : Set X) β = F := by
            ext y
            simp only [K₂, F, mem_inter_iff, Set.mem_sdiff, mem_singleton_iff]
            constructor
            · rintro ⟨⟨hyK, hyU⟩, hyD⟩
              exact ⟨⟨hyK, hyD⟩, fun h ↦ hyU (h ▸ hxU)⟩
            · rintro ⟨⟨hyK, hyD⟩, hyx⟩
              refine ⟨⟨hyK, fun hyU ↦ ?_⟩, hyD⟩
              exact (hUKF hyU).2 ⟨⟨hyK, hyD⟩, hyx⟩
          have hK₁_succ : K₁ ∩ iteratedDerivedSet (Set.univ : Set X) (β + 1) = ∅ :=
            eq_empty_of_subset_empty (hKsucc ▸ inter_subset_inter_left _ hUK)
          have hK₂_succ : K₂ ∩ iteratedDerivedSet (Set.univ : Set X) (β + 1) = ∅ :=
            eq_empty_of_subset_empty (hKsucc ▸ inter_subset_inter_left _ sdiff_subset)
          have hK₁_card : (K₁ ∩ iteratedDerivedSet (Set.univ : Set X) β).ncard = 1 := by
            rw [hK₁_inter, Set.ncard_singleton]
          have hK₂_card : (K₂ ∩ iteratedDerivedSet (Set.univ : Set X) β).ncard = k + 1 := by
            rw [hK₂_inter]
            dsimp only [F]
            rw [Set.ncard_sdiff_singleton_of_mem hxA, hKcard]
            omega
          have hord₁ := ihn 1 (by omega) K₁ hK₁clop hK₁_succ hK₁_card
          have hord₂ := ihn (k + 1) (by omega) K₂ hK₂clop hK₂_succ hK₂_card
          exact linearlyOrderable_of_clopen_union hKclop hK₁clop hK₂clop
            (union_sdiff_cancel hUK) disjoint_sdiff_self_right hord₁ hord₂
  obtain ⟨α, hα⟩ := iteratedDerivedSet_mem_fixedPoints (Set.univ : Set X)
  have hp : Preperfect (iteratedDerivedSet (Set.univ : Set X) α) :=
    preperfect_iff_eq_relDerivedSet.2 (Function.mem_fixedPoints_iff.1 hα).symm
  have hempty : iteratedDerivedSet (Set.univ : Set X) α = ∅ :=
    ScatteredSpace.eq_empty_of_preperfect _ hp
  have hsucc_empty : Set.univ ∩ iteratedDerivedSet (Set.univ : Set X) (α + 1) = ∅ := by
    rw [univ_inter]
    have hαle : α ≤ α + 1 := by
      rw [← Order.succ_eq_add_one]
      exact Order.le_succ α
    exact eq_empty_of_subset_empty
      (hempty ▸ antitone_iteratedDerivedSet_univ hαle)
  have hcard : (Set.univ ∩ iteratedDerivedSet (Set.univ : Set X) α).ncard = 0 := by
    rw [hempty, inter_empty, Set.ncard_empty]
  have huniv_ord := hmain α 0 Set.univ isClopen_univ hsucc_empty hcard
  exact (Homeomorph.linearlyOrderable_iff (Homeomorph.Set.univ X)).1 huniv_ord

end MazurkiewiczSierpinski

end TopologyByExample.CompactHausdorff
