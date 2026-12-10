/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.OpenProblems.EncyclopediaAndHandbook

/-!
# The Arhangel'skii–Šapirovskii bound `|X| ≤ 2^{L(X) t(X) ψ(X)}`

We prove `EncyclopediaAndHandbook.ArhangelskiiLindelofTightnessPseudocharBound`: every Hausdorff
space `X` satisfies `|X| ≤ 2 ^ max L(X) (max t(X) ψ(X))`, where `L`, `t`, `ψ` are the Lindelöf
degree, tightness and pseudocharacter of `X` (with no `+ ℵ₀` in their definitions). This is a
published theorem (Juhász, *Cardinal Functions in Topology — Ten Years Later*, 2.27), due to
Arhangel'skii for regular spaces and Šapirovskii for Hausdorff spaces.

## Proof

Finite Hausdorff spaces are discrete, and a finite set `F` of points of a `T₁` space forces
`L(X) ≥ |F|`; so `|X| ≤ L(X)` for finite `X`, and `κ = max L (max t ψ)` is infinite otherwise.
For infinite `κ` we follow the closed-pseudocharacter route:

1. Every point `x` has a family `P x i` (`i` in a fixed index type of size `κ`) of open
   neighbourhoods whose closures meet in `{x}`: separate `x` from the points outside each member
   of a pseudobase at `x`, and use the Lindelöf degree of the complement.
2. If `|B| ≤ κ`, the map `x ↦ (i ↦ B ∩ P x i)` is injective on `closure B`, so
   `|closure B| ≤ (2^κ)^κ = 2^κ`; by tightness, `|closure A| ≤ 2^κ` whenever `|A| ≤ 2^κ`.
3. Closing off along the well-order of type `κ⁺`: each stage is the closure of the previous
   stages together with a point outside `⋃_{(x, i) ∈ T} P x i` for each family `T` of size at most
   `κ` with centres in the previous stages whose union is not everything. Regularity of `κ⁺`
   makes the union `H` of the stages closed, and `|H| ≤ 2^κ`. If some `q ∉ H`, covering `H` by
   neighbourhoods `P x i` avoiding `q` and taking `κ` of them gives a contradiction.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public noncomputable section

open Set Function TopologicalSpace
open Cardinal hiding univ

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0521

universe u

/-! ### Cardinal arithmetic -/

/-- A union of `#ι` sets of size at most `c` has size at most `#ι * c`. -/
theorem mk_iUnion_le_of_le {ι α : Type u} (f : ι → Set α) {c : Cardinal.{u}}
    (hc : ∀ i, #(f i) ≤ c) : #(⋃ i, f i) ≤ #ι * c :=
  mk_iUnion_le_sum_mk.trans <| (sum_le_sum _ _ hc).trans_eq <| by
    rw [sum_const, lift_id, lift_id]

/-- For infinite `κ`, `(2 ^ κ) ^ κ = 2 ^ κ`. -/
theorem two_pow_pow_self {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : ((2 : Cardinal) ^ κ) ^ κ = 2 ^ κ := by
  rw [← power_mul, mul_eq_self hκ]

/-- For infinite `κ`, `2 ^ κ * 2 ^ κ = 2 ^ κ`. -/
theorem two_pow_mul_self {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    (2 : Cardinal) ^ κ * 2 ^ κ = 2 ^ κ :=
  mul_eq_self (hκ.trans (cantor κ).le)

/-- The subsets of size at most `κ` of a set of size at most `2 ^ κ` number at most `2 ^ κ`. -/
theorem mk_smallSubsets_le {α : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {S : Set α}
    (hS : #S ≤ 2 ^ κ) : #{T : Set α // T ⊆ S ∧ #T ≤ κ} ≤ 2 ^ κ := by
  have hpre : ∀ T : {T : Set α // T ⊆ S ∧ #T ≤ κ}, #(((↑) : S → α) ⁻¹' T.val) ≤ κ := fun T ↦ by
    rw [mk_preimage_of_injective_of_subset_range _ _ Subtype.val_injective
      (by rw [Subtype.range_coe]; exact T.property.1)]
    exact T.property.2
  let g : {T : Set α // T ⊆ S ∧ #T ≤ κ} → {t : Set S // #t ≤ κ} := fun T ↦ ⟨_, hpre T⟩
  have hg : Injective g := by
    rintro ⟨T, hT, _⟩ ⟨T', hT', _⟩ h
    have h' := congrArg (fun t : {t : Set S // #t ≤ κ} ↦ ((↑) : S → α) '' t.val) h
    simp only [g, Subtype.image_preimage_coe, inter_eq_right.2 hT, inter_eq_right.2 hT'] at h'
    exact Subtype.ext h'
  calc #{T : Set α // T ⊆ S ∧ #T ≤ κ} ≤ #{t : Set S // #t ≤ κ} := mk_le_of_injective hg
    _ ≤ max #S ℵ₀ ^ κ := mk_bounded_set_le _ _
    _ ≤ (2 ^ κ) ^ κ := power_le_power_right (max_le hS (hκ.trans (cantor κ).le))
    _ = 2 ^ κ := two_pow_pow_self hκ

/-! ### The core argument -/

section Core

variable {X : Type u} [TopologicalSpace X]

/-- A Lindelöf-degree hypothesis for open covers by sets gives subcovers of indexed open covers
of closed sets. -/
theorem exists_subcover_of_isClosed {κ : Cardinal.{u}}
    (hL : ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
      ∃ 𝒱 ⊆ 𝒰, #𝒱 ≤ κ ∧ ⋃₀ 𝒱 = univ)
    {C : Set X} (hC : IsClosed C) {ι : Type u} (f : ι → Set X) (hf : ∀ i, IsOpen (f i))
    (hcov : C ⊆ ⋃ i, f i) : ∃ s : Set ι, #s ≤ κ ∧ C ⊆ ⋃ i ∈ s, f i := by
  classical
  let g : Option ι → Set X := fun o ↦ o.elim Cᶜ f
  have hg : ∀ o, IsOpen (g o) := by
    rintro (_ | i)
    exacts [hC.isOpen_compl, hf i]
  have hU : ⋃₀ range g = univ := by
    rw [sUnion_range, eq_univ_iff_forall]
    intro z
    by_cases hz : z ∈ C
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hz)
      exact mem_iUnion.2 ⟨some i, hi⟩
    · exact mem_iUnion.2 ⟨none, hz⟩
  obtain ⟨𝒱, h𝒱, h𝒱κ, h𝒱U⟩ := hL (range g) (by rintro _ ⟨o, rfl⟩; exact hg o) hU
  choose idx hidx using fun V : 𝒱 ↦ h𝒱 V.property
  refine ⟨some ⁻¹' range idx, ?_, ?_⟩
  · calc #(some ⁻¹' range idx : Set ι) ≤ #(range idx) :=
          mk_preimage_of_injective _ _ (Option.some_injective ι)
      _ ≤ #𝒱 := mk_range_le
      _ ≤ κ := h𝒱κ
  · intro z hz
    obtain ⟨V, hV, hzV⟩ : z ∈ ⋃₀ 𝒱 := h𝒱U ▸ mem_univ z
    replace hzV : z ∈ g (idx ⟨V, hV⟩) := by rw [hidx]; exact hzV
    cases h : idx ⟨V, hV⟩ with
    | none =>
      rw [h] at hzV
      exact absurd hz hzV
    | some i =>
      rw [h] at hzV
      exact mem_iUnion₂.2 ⟨i, ⟨⟨V, hV⟩, h⟩, hzV⟩

/-- Closed pseudocharacter: in a Hausdorff space, every point `x` has a family of at most `κ`
open neighbourhoods, indexed by a fixed type of size `κ`, whose closures meet in `{x}`. -/
theorem exists_closedPseudobase [T2Space X] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hL : ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
      ∃ 𝒱 ⊆ 𝒰, #𝒱 ≤ κ ∧ ⋃₀ 𝒱 = univ)
    (hψ : ∀ x : X, ∃ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧ ⋂₀ 𝒰 = {x} ∧ #𝒰 ≤ κ)
    {I : Type u} (hI : #I = κ) (x : X) :
    ∃ P : I → Set X, (∀ i, IsOpen (P i) ∧ x ∈ P i) ∧ ∀ z, z ≠ x → ∃ i, z ∉ closure (P i) := by
  classical
  obtain ⟨𝒰, h𝒰o, h𝒰x, h𝒰κ⟩ := hψ x
  have hxU : ∀ U ∈ 𝒰, x ∈ U := fun U hU ↦
    (show x ∈ ⋂₀ 𝒰 from h𝒰x.symm ▸ mem_singleton x) U hU
  have hsep : ∀ (U : 𝒰) (y : ((U : Set X)ᶜ : Set X)), ∃ P Q : Set X,
      IsOpen P ∧ IsOpen Q ∧ x ∈ P ∧ (y : X) ∈ Q ∧ Disjoint P Q := fun U y ↦
    t2_separation fun h ↦ y.property (h ▸ hxU U U.property)
  choose P Q hPo hQo hxP hyQ hPQ using hsep
  have hsub : ∀ U : 𝒰, ∃ s : Set ((U : Set X)ᶜ : Set X), #s ≤ κ ∧
      (U : Set X)ᶜ ⊆ ⋃ y ∈ s, Q U y := fun U ↦
    exists_subcover_of_isClosed hL (h𝒰o U U.property).isClosed_compl (Q U) (hQo U)
      fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, hyQ U ⟨z, hz⟩⟩
  choose s hsκ hscov using hsub
  let J := Σ U : 𝒰, s U
  let P' : J → Set X := fun j ↦ P j.1 j.2.val
  have hJ : #J ≤ κ := by
    calc #J = sum fun U : 𝒰 ↦ #(s U) := mk_sigma _
      _ ≤ sum fun _ : 𝒰 ↦ κ := sum_le_sum _ _ hsκ
      _ = #𝒰 * κ := by rw [sum_const, lift_id, lift_id]
      _ ≤ κ * κ := mul_le_mul' h𝒰κ le_rfl
      _ = κ := mul_eq_self hκ
  have hP'sep : ∀ z, z ≠ x → ∃ j, z ∉ closure (P' j) := by
    intro z hz
    have hz' : z ∉ ⋂₀ 𝒰 := by rw [h𝒰x]; exact hz
    obtain ⟨U, hU, hzU⟩ : ∃ U ∈ 𝒰, z ∉ U := by
      by_contra! h
      exact hz' h
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hscov ⟨U, hU⟩ hzU)
    refine ⟨⟨⟨U, hU⟩, ⟨y, hy⟩⟩, fun hcl ↦ ?_⟩
    exact ((hPQ _ _).closure_left (hQo _ _)).ne_of_mem hcl hzy rfl
  rcases isEmpty_or_nonempty J with hJe | hJne
  · refine ⟨fun _ ↦ univ, fun _ ↦ ⟨isOpen_univ, mem_univ x⟩, fun z hz ↦ ?_⟩
    obtain ⟨j, -⟩ := hP'sep z hz
    exact (hJe.false j).elim
  · obtain ⟨e⟩ := (le_def J I).1 (hJ.trans hI.ge)
    have hσ : Surjective (invFun e) := invFun_surjective e.injective
    refine ⟨fun i ↦ P' (invFun e i), fun i ↦ ⟨hPo _ _, hxP _ _⟩, fun z hz ↦ ?_⟩
    obtain ⟨j, hj⟩ := hP'sep z hz
    obtain ⟨i, hi⟩ := hσ j
    exact ⟨i, by simpa only [hi] using hj⟩

variable {κ : Cardinal.{u}} {I : Type u} {P : X → I → Set X}

/-- Closures of sets of size at most `κ` have size at most `2 ^ κ`. -/
theorem mk_closure_le_of_le (hκ : ℵ₀ ≤ κ) (hI : #I = κ) (hPo : ∀ x i, IsOpen (P x i))
    (hPx : ∀ x i, x ∈ P x i) (hPs : ∀ x z, z ≠ x → ∃ i, z ∉ closure (P x i))
    {B : Set X} (hB : #B ≤ κ) : #(closure B) ≤ 2 ^ κ := by
  let φ : closure B → I → Set B := fun x i ↦ {b | (b : X) ∈ P x i}
  have hφ : Injective φ := by
    intro x x' h
    by_contra hne
    obtain ⟨i, hi⟩ := hPs x x' fun h' ↦ hne (Subtype.ext h'.symm)
    apply hi
    have h1 : (x' : X) ∈ closure (P x' i ∩ B) := (hPo x' i).inter_closure ⟨hPx x' i, x'.property⟩
    refine closure_mono ?_ h1
    rintro z ⟨hz, hzB⟩
    have hz' : (⟨z, hzB⟩ : B) ∈ φ x' i := hz
    rw [← h] at hz'
    exact hz'
  calc #(closure B) ≤ #(I → Set B) := mk_le_of_injective hφ
    _ = (2 ^ #B) ^ #I := by rw [mk_arrow, mk_set, lift_id, lift_id]
    _ ≤ (2 ^ κ) ^ κ := by
      rw [hI]
      exact power_le_power_right (power_le_power_left two_ne_zero hB)
    _ = 2 ^ κ := two_pow_pow_self hκ

/-- Closures of sets of size at most `2 ^ κ` have size at most `2 ^ κ`. -/
theorem mk_closure_le (hκ : ℵ₀ ≤ κ) (hI : #I = κ) (hPo : ∀ x i, IsOpen (P x i))
    (hPx : ∀ x i, x ∈ P x i) (hPs : ∀ x z, z ≠ x → ∃ i, z ∉ closure (P x i))
    (hT : ∀ (A : Set X) (x : X), x ∈ closure A → ∃ B ⊆ A, #B ≤ κ ∧ x ∈ closure B)
    {A : Set X} (hA : #A ≤ 2 ^ κ) : #(closure A) ≤ 2 ^ κ := by
  have hsub : closure A ⊆ ⋃ T : {T : Set X // T ⊆ A ∧ #T ≤ κ}, closure T.val := by
    intro x hx
    obtain ⟨B, hBA, hBκ, hxB⟩ := hT A x hx
    exact mem_iUnion.2 ⟨⟨B, hBA, hBκ⟩, hxB⟩
  calc #(closure A) ≤ #(⋃ T : {T : Set X // T ⊆ A ∧ #T ≤ κ}, closure T.val) :=
        mk_le_mk_of_subset hsub
    _ ≤ #{T : Set X // T ⊆ A ∧ #T ≤ κ} * 2 ^ κ :=
        mk_iUnion_le_of_le _ fun T ↦ mk_closure_le_of_le hκ hI hPo hPx hPs T.property.2
    _ ≤ 2 ^ κ * 2 ^ κ := mul_le_mul' (mk_smallSubsets_le hκ hA) le_rfl
    _ = 2 ^ κ := two_pow_mul_self hκ

/-- In the well-order of type `κ⁺`, every subset of size at most `κ` is strictly bounded. -/
theorem exists_strict_bound (hκ : ℵ₀ ≤ κ) (s : Set (Order.succ κ).ord.ToType) (hs : #s ≤ κ) :
    ∃ δ, ∀ b ∈ s, b < δ := by
  by_contra! h
  have hcof : IsCofinal s := fun a ↦ h a
  have h1 := Order.cof_le hcof
  rw [Ordinal.cof_toType, (isRegular_succ hκ).cof_ord] at h1
  exact (Order.lt_succ_iff.2 hs).not_ge h1

/-- Initial segments of the well-order of type `κ⁺` have size at most `κ`. -/
theorem mk_Iio_le (a : (Order.succ κ).ord.ToType) : #(Iio a) ≤ κ := by
  have hW : #(Order.succ κ).ord.ToType = Order.succ κ := by rw [mk_toType, card_ord]
  exact Order.lt_succ_iff.1 ((mk_Iio_lt a (by rw [hW, Ordinal.type_toType])).trans_eq hW)

/-- The core of the Arhangel'skii–Šapirovskii bound, for an infinite cardinal `κ` bounding the
Lindelöf degree, tightness and pseudocharacter of a Hausdorff space. -/
theorem card_le_two_pow_of [T2Space X] (hκ : ℵ₀ ≤ κ)
    (hL : ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
      ∃ 𝒱 ⊆ 𝒰, #𝒱 ≤ κ ∧ ⋃₀ 𝒱 = univ)
    (hT : ∀ (A : Set X) (x : X), x ∈ closure A → ∃ B ⊆ A, #B ≤ κ ∧ x ∈ closure B)
    (hψ : ∀ x : X, ∃ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧ ⋂₀ 𝒰 = {x} ∧ #𝒰 ≤ κ) :
    #X ≤ 2 ^ κ := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : Type u, #I = κ := ⟨κ.out, mk_out κ⟩
  choose P hP hPs using exists_closedPseudobase hκ hL hψ hI
  have hPo : ∀ x i, IsOpen (P x i) := fun x i ↦ (hP x i).1
  have hPx : ∀ x i, x ∈ P x i := fun x i ↦ (hP x i).2
  have hcl : ∀ {A : Set X}, #A ≤ 2 ^ κ → #(closure A) ≤ 2 ^ κ := fun hA ↦
    mk_closure_le hκ hI hPo hPx hPs hT hA
  have hκ2 : κ ≤ 2 ^ κ := (cantor κ).le
  let pick : Set (X × I) → Set X := fun T ↦
    if h : (⋃ p ∈ T, P p.1 p.2) ≠ univ then {Classical.choose (nonempty_compl.2 h)} else ∅
  let step : Set X → Set X := fun S ↦
    closure (S ∪ ⋃ T : {T : Set (X × I) // T ⊆ S ×ˢ univ ∧ #T ≤ κ}, pick T.val)
  let W := (Order.succ κ).ord.ToType
  let F : W → Set X :=
    WellFounded.fix (wellFounded_lt (α := W)) fun α rec ↦ step (⋃ β : Iio α, rec β.val β.property)
  have hF_eq : ∀ α : W, F α = step (⋃ β : Iio α, F β.val) := fun α ↦ by
    dsimp only [F]
    rw [WellFounded.fix_eq]
  have hF_sub : ∀ α : W, (⋃ β : Iio α, F β.val) ⊆ F α := fun α ↦ by
    rw [hF_eq α]
    exact subset_union_left.trans subset_closure
  have hF_card : ∀ α : W, #(F α) ≤ 2 ^ κ := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      rw [hF_eq α]
      set S : Set X := ⋃ β : Iio α, F β.val
      have hS : #S ≤ 2 ^ κ :=
        calc #S ≤ #(Iio α) * 2 ^ κ := mk_iUnion_le_of_le _ fun β ↦ ih β.val β.property
          _ ≤ 2 ^ κ * 2 ^ κ := mul_le_mul' ((mk_Iio_le α).trans hκ2) le_rfl
          _ = 2 ^ κ := two_pow_mul_self hκ
      have hSI : #(S ×ˢ (univ : Set I)) ≤ 2 ^ κ := by
        rw [mk_congr (Equiv.Set.prod S univ), mk_prod, lift_id, lift_id, mk_univ, hI]
        calc #S * κ ≤ 2 ^ κ * 2 ^ κ := mul_le_mul' hS hκ2
          _ = 2 ^ κ := two_pow_mul_self hκ
      have hpick : ∀ T, #(pick T) ≤ 1 := fun T ↦ by
        dsimp only [pick]
        split_ifs <;> simp
      have hW : #(⋃ T : {T : Set (X × I) // T ⊆ S ×ˢ univ ∧ #T ≤ κ}, pick T.val) ≤ 2 ^ κ :=
        calc _ ≤ #{T : Set (X × I) // T ⊆ S ×ˢ univ ∧ #T ≤ κ} * 1 :=
              mk_iUnion_le_of_le _ fun T ↦ hpick T.val
          _ ≤ 2 ^ κ := by rw [mul_one]; exact mk_smallSubsets_le hκ hSI
      exact hcl ((mk_union_le _ _).trans ((add_le_add hS hW).trans_eq
        (add_eq_self (hκ.trans hκ2))))
  let H : Set X := ⋃ α, F α
  have hH_mem : ∀ x ∈ H, ∃ α, x ∈ F α := fun x hx ↦ mem_iUnion.1 hx
  have hH_closed : IsClosed H := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    obtain ⟨B, hBH, hBκ, hxB⟩ := hT H x hx
    choose st hst using fun b : B ↦ hH_mem b.val (hBH b.property)
    obtain ⟨δ, hδ⟩ := exists_strict_bound hκ (range st) (mk_range_le.trans hBκ)
    have hBδ : B ⊆ ⋃ β : Iio δ, F β.val := fun b hb ↦
      mem_iUnion.2 ⟨⟨st ⟨b, hb⟩, hδ _ ⟨⟨b, hb⟩, rfl⟩⟩, hst ⟨b, hb⟩⟩
    refine mem_iUnion.2 ⟨δ, ?_⟩
    rw [hF_eq δ]
    exact closure_mono (hBδ.trans subset_union_left) hxB
  have hH_univ : H = univ := by
    by_contra hne
    obtain ⟨q, hqH⟩ := nonempty_compl.2 hne
    have havoid : ∀ x : H, ∃ i, q ∉ P x i := fun x ↦ by
      obtain ⟨i, hi⟩ := hPs x q fun h ↦ hqH (h ▸ x.property)
      exact ⟨i, fun h ↦ hi (subset_closure h)⟩
    choose idx hidx using havoid
    obtain ⟨s, hsκ, hscov⟩ := exists_subcover_of_isClosed hL hH_closed
      (fun x : H ↦ P x (idx x)) (fun x ↦ hPo _ _)
      fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hPx _ _⟩
    choose st hst using fun x : H ↦ hH_mem x.val x.property
    obtain ⟨δ, hδ⟩ := exists_strict_bound hκ (st '' s) (mk_image_le.trans hsκ)
    set S : Set X := ⋃ β : Iio δ, F β.val
    let T : Set (X × I) := (fun x : H ↦ ((x : X), idx x)) '' s
    have hTS : T ⊆ S ×ˢ univ := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨mem_iUnion.2 ⟨⟨st x, hδ _ ⟨x, hx, rfl⟩⟩, hst x⟩, mem_univ _⟩
    have hTκ : #T ≤ κ := mk_image_le.trans hsκ
    have hnot : (⋃ p ∈ T, P p.1 p.2) ≠ univ := by
      intro huniv
      have hq : q ∈ ⋃ p ∈ T, P p.1 p.2 := huniv ▸ mem_univ q
      obtain ⟨_, ⟨x, -, rfl⟩, hqx⟩ := mem_iUnion₂.1 hq
      exact hidx x hqx
    set w : X := Classical.choose (nonempty_compl.2 hnot)
    have hw_not : w ∉ ⋃ p ∈ T, P p.1 p.2 := Classical.choose_spec (nonempty_compl.2 hnot)
    have hw_pick : w ∈ pick T := by
      dsimp only [pick]
      rw [dite_eq_left_of_eq_true (eq_true hnot)]
      rfl
    have hw_F : w ∈ F δ := by
      rw [hF_eq δ]
      exact subset_closure (Or.inr (mem_iUnion.2 ⟨⟨T, hTS, hTκ⟩, hw_pick⟩))
    obtain ⟨x, hxs, hwx⟩ := mem_iUnion₂.1 (hscov (mem_iUnion.2 ⟨δ, hw_F⟩))
    exact hw_not (mem_iUnion₂.2 ⟨_, ⟨x, hxs, rfl⟩, hwx⟩)
  have hWκ : #W ≤ 2 ^ κ := by
    rw [mk_toType, card_ord]
    exact Order.succ_le_of_lt (cantor κ)
  calc #X = #(univ : Set X) := mk_univ.symm
    _ = #H := by rw [hH_univ]
    _ ≤ #W * 2 ^ κ := mk_iUnion_le_of_le F hF_card
    _ ≤ 2 ^ κ * 2 ^ κ := mul_le_mul' hWκ le_rfl
    _ = 2 ^ κ := two_pow_mul_self hκ

end Core

/-! ### The cardinal functions of the catalogue -/

section Invariants

variable {X : Type u} [TopologicalSpace X]

/-- Every open cover has a subcover of size at most the Lindelöf degree. -/
theorem exists_subcover_le_topLindelofDegree (𝒰 : Set (Set X)) (h𝒰 : ∀ U ∈ 𝒰, IsOpen U)
    (hU : ⋃₀ 𝒰 = univ) : ∃ 𝒱 ⊆ 𝒰, #𝒱 ≤ topLindelofDegree X ∧ ⋃₀ 𝒱 = univ := by
  have hmem := csInf_mem (s := {κ : Cardinal.{u} | ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) →
      ⋃₀ 𝒰 = univ → ∃ 𝒱 ⊆ 𝒰, #𝒱 ≤ κ ∧ ⋃₀ 𝒱 = univ})
    ⟨#(Set X), fun 𝒰 _ h ↦ ⟨𝒰, subset_rfl, mk_set_le 𝒰, h⟩⟩
  exact hmem 𝒰 h𝒰 hU

/-- A point in the closure of `A` is in the closure of a subset of `A` of size at most the
tightness. -/
theorem exists_subset_le_topTightness (A : Set X) (x : X) (hx : x ∈ closure A) :
    ∃ B ⊆ A, #B ≤ topTightness X ∧ x ∈ closure B := by
  have hmem := csInf_mem (s := {κ : Cardinal.{u} | ∀ (A : Set X) (x : X), x ∈ closure A →
      ∃ B ⊆ A, #B ≤ κ ∧ x ∈ closure B})
    ⟨#X, fun A x hx ↦ ⟨A, subset_rfl, mk_set_le A, hx⟩⟩
  exact hmem A x hx

/-- In a `T₁` space, each point is the intersection of at most `ψ(X)` open sets. -/
theorem exists_pseudobase_le_topPseudocharacter [T1Space X] (x : X) :
    ∃ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧ ⋂₀ 𝒰 = {x} ∧ #𝒰 ≤ topPseudocharacter X := by
  set s := {κ : Cardinal.{u} | ∃ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧ ⋂₀ 𝒰 = {x} ∧ #𝒰 = κ}
  have hne : s.Nonempty := by
    refine ⟨_, (fun y ↦ ({y}ᶜ : Set X)) '' {x}ᶜ, ?_, ?_, rfl⟩
    · rintro _ ⟨y, -, rfl⟩
      exact isClosed_singleton.isOpen_compl
    · ext z
      simp only [sInter_image, mem_iInter, mem_compl_iff, mem_singleton_iff]
      exact ⟨fun h ↦ by_contra fun hz ↦ h z hz rfl, fun hz y hy hzy ↦ hy (hzy ▸ hz)⟩
  obtain ⟨𝒰, h𝒰o, h𝒰x, h𝒰s⟩ := csInf_mem hne
  refine ⟨𝒰, h𝒰o, h𝒰x, h𝒰s ▸ ?_⟩
  exact le_ciSup (f := fun x : X ↦ sInf {κ : Cardinal.{u} | ∃ 𝒰 : Set (Set X),
    (∀ U ∈ 𝒰, IsOpen U) ∧ ⋂₀ 𝒰 = {x} ∧ #𝒰 = κ}) Cardinal.bddAbove_of_small x

/-- In a `T₁` space, the Lindelöf degree is at least the size of any finite set of points. -/
theorem finset_card_le_topLindelofDegree [T1Space X] (F : Finset X) :
    (F.card : Cardinal.{u}) ≤ topLindelofDegree X := by
  classical
  apply le_csInf ⟨#(Set X), fun 𝒰 _ h ↦ ⟨𝒰, subset_rfl, mk_set_le 𝒰, h⟩⟩
  intro κ hκ
  let V : X → Set X := fun x ↦ ((F : Set X) \ {x})ᶜ
  have hVo : ∀ x, IsOpen (V x) := fun x ↦
    ((F.finite_toSet.sdiff (t := {x})).isClosed).isOpen_compl
  let 𝒰 : Set (Set X) := insert (F : Set X)ᶜ (V '' F)
  have h𝒰o : ∀ U ∈ 𝒰, IsOpen U := by
    rintro U (rfl | ⟨x, -, rfl⟩)
    exacts [F.finite_toSet.isClosed.isOpen_compl, hVo x]
  have h𝒰U : ⋃₀ 𝒰 = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    by_cases hz : z ∈ (F : Set X)
    · exact ⟨V z, Or.inr ⟨z, hz, rfl⟩, fun h ↦ h.2 rfl⟩
    · exact ⟨_, Or.inl rfl, hz⟩
  obtain ⟨𝒱, h𝒱, h𝒱κ, h𝒱U⟩ := hκ 𝒰 h𝒰o h𝒰U
  have hmemV : ∀ x ∈ (F : Set X), V x ∈ 𝒱 := by
    intro x hx
    obtain ⟨U, hU𝒱, hxU⟩ : x ∈ ⋃₀ 𝒱 := h𝒱U ▸ mem_univ x
    rcases h𝒱 hU𝒱 with rfl | ⟨y, -, rfl⟩
    · exact absurd hx hxU
    · have hxy : x = y := by
        by_contra hne
        exact hxU ⟨hx, hne⟩
      exact hxy ▸ hU𝒱
  let g : ↥(F : Set X) → 𝒱 := fun x ↦ ⟨V x, hmemV x x.property⟩
  have hg : Injective g := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have hV : V x = V y := congrArg Subtype.val h
    have hxV : x ∈ V y := hV ▸ fun h ↦ h.2 rfl
    by_contra hne
    exact hxV ⟨hx, fun h ↦ hne (Subtype.ext h)⟩
  calc (F.card : Cardinal.{u}) = #(F : Set X) := mk_coe_finset.symm
    _ ≤ #𝒱 := mk_le_of_injective hg
    _ ≤ κ := h𝒱κ

end Invariants

/-- **Arhangel'skii–Šapirovskii**: every Hausdorff space `X` has
`|X| ≤ 2 ^ max L(X) (max t(X) ψ(X))`. -/
theorem card_le_two_pow (X : Type u) [TopologicalSpace X] [T2Space X] :
    #X ≤ 2 ^ max (topLindelofDegree X) (max (topTightness X) (topPseudocharacter X)) := by
  set κ := max (topLindelofDegree X) (max (topTightness X) (topPseudocharacter X))
  have hLκ : topLindelofDegree X ≤ κ := le_max_left _ _
  have htκ : topTightness X ≤ κ := (le_max_left _ _).trans (le_max_right _ _)
  have hψκ : topPseudocharacter X ≤ κ := (le_max_right _ _).trans (le_max_right _ _)
  rcases finite_or_infinite X with hfin | hinf
  · have := Fintype.ofFinite X
    calc #X = (Finset.univ : Finset X).card := by rw [mk_fintype, Finset.card_univ]
      _ ≤ topLindelofDegree X := finset_card_le_topLindelofDegree _
      _ ≤ κ := hLκ
      _ ≤ 2 ^ κ := (cantor κ).le
  · have hκ : ℵ₀ ≤ κ := by
      refine hLκ.trans' (aleph0_le.2 fun n ↦ ?_)
      obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq X n
      exact hF ▸ finset_card_le_topLindelofDegree F
    refine card_le_two_pow_of hκ (fun 𝒰 h𝒰 hU ↦ ?_) (fun A x hx ↦ ?_) (fun x ↦ ?_)
    · obtain ⟨𝒱, h𝒱, h𝒱L, h𝒱U⟩ := exists_subcover_le_topLindelofDegree 𝒰 h𝒰 hU
      exact ⟨𝒱, h𝒱, h𝒱L.trans hLκ, h𝒱U⟩
    · obtain ⟨B, hBA, hBt, hxB⟩ := exists_subset_le_topTightness A x hx
      exact ⟨B, hBA, hBt.trans htκ, hxB⟩
    · obtain ⟨𝒰, h𝒰o, h𝒰x, h𝒰ψ⟩ := exists_pseudobase_le_topPseudocharacter x
      exact ⟨𝒰, h𝒰o, h𝒰x, h𝒰ψ.trans hψκ⟩

/-- `TBE-OP-0521` holds: the Arhangel'skii–Šapirovskii bound for Hausdorff spaces. -/
theorem proved : EncyclopediaAndHandbook.ArhangelskiiLindelofTightnessPseudocharBound :=
  fun X _ _ ↦ card_le_two_pow X

end TopologyByExample.OpenProblems.Solutions.TbeOp0521
