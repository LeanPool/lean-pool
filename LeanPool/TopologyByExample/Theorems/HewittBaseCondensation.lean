/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.BernsteinNiemytzkiCorkscrew
public import LeanPool.TopologyByExample.Spaces.HewittBands
public import LeanPool.TopologyByExample.Theorems.CountableClosedMetacompactCover

/-!
# Hewitt base condensation over an arbitrary space

Given any topological space `B`, we attach a family of copies of the Bernstein–Niemytzki corkscrew
`TopologyByExample.BernsteinNiemytzkiCorkscrew.Space`, indexed by `B ⊕ ℝ`, so that every ordered
pair of points in the resulting space `TopologyByExample.HewittBaseCondensation B` is joined by
the two ideal ends of some corkscrew copy. The space carries the final topology for the inclusion
`base : B → HewittBaseCondensation B` together with the corkscrew maps `copy i`.

This construction preserves T₁, regularity (hence Hausdorffness), local connectedness, local path
connectedness, and countable metacompactness, while always producing a nontrivial, strongly
connected, path-connected space (hence arc-connected when `B` is T₁ and regular). Moreover, `B`
embeds as a closed subspace, and every open subset `U ⊆ B` expands to an open set `W` in
`HewittBaseCondensation B` that retracts continuously onto `U`. Consequently, failures of local
connectedness, local path connectedness, and countable metacompactness pass from `B` to
`HewittBaseCondensation B`.

This file was written by Gemini (Google's AI model), adapting the condensation machinery of
`HewittCondensedBernsteinNiemytzki`, working under the direction of David R. MacIver, who reviews
it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Cardinal

namespace TopologyByExample

namespace HewittBaseCondensation

open DoubleJones
open BernsteinNiemytzkiCorkscrew (gluing)

/-- Underlying points of the base condensation over `B`: either a point of `B` or an ordinary
point of one of the `(B ⊕ ℝ)`-indexed Bernstein–Niemytzki corkscrews. -/
inductive RawPoint (B : Type) where
  /-- A point of the base space `B`. -/
  | base (b : B)
  /-- An ordinary point at level `level` and Niemytzki coordinate `coord` in copy `index`. -/
  | cork (index : B ⊕ ℝ) (level : ℤ) (coord : Niemytzki)

/-- The Niemytzki plane has the cardinality of the continuum. -/
private theorem cardinal_niemytzki : #Niemytzki = 𝔠 := by
  apply le_antisymm
  · calc #Niemytzki ≤ #(ℝ × ℝ) := Cardinal.mk_le_of_injective Niemytzki.toPlane_injective
      _ = 𝔠 := by
        rw [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.lift_uzero,
          Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]
  · calc 𝔠 = #ℝ := Cardinal.mk_real.symm
      _ ≤ #Niemytzki := Cardinal.mk_le_of_injective BernsteinNiemytzkiCorkscrew.axisPt_injective

/-- The index type `B ⊕ ℝ` has cardinality at least the continuum. -/
private theorem continuum_le_cardinal_index (B : Type) : 𝔠 ≤ #(B ⊕ ℝ) := by
  calc 𝔠 = #ℝ := Cardinal.mk_real.symm
    _ ≤ #(B ⊕ ℝ) := Cardinal.mk_le_of_injective Sum.inr_injective

/-- The underlying set `RawPoint B` has the same cardinality as `B ⊕ ℝ`. -/
theorem cardinal_rawPoint (B : Type) : #(RawPoint B) = #(B ⊕ ℝ) := by
  let e : RawPoint B ≃ B ⊕ ((B ⊕ ℝ) × ℤ × Niemytzki) :=
    { toFun := fun
        | .base b => .inl b
        | .cork i k y => .inr (i, k, y)
      invFun := fun
        | .inl b => .base b
        | .inr (i, k, y) => .cork i k y
      left_inv := fun
        | .base _ => rfl
        | .cork _ _ _ => rfl
      right_inv := fun
        | .inl _ => rfl
        | .inr (_, _, _) => rfl }
  have hc : 𝔠 ≤ #(B ⊕ ℝ) := continuum_le_cardinal_index B
  have hinf : ℵ₀ ≤ #(B ⊕ ℝ) := Cardinal.aleph0_le_continuum.trans hc
  have hB : #B ≤ #(B ⊕ ℝ) := Cardinal.mk_le_of_injective Sum.inl_injective
  have hzn : #(ℤ × Niemytzki) = 𝔠 := by
    rw [Cardinal.mk_prod, Cardinal.mk_int, cardinal_niemytzki]
    simp only [Cardinal.lift_uzero]
    rw [Cardinal.mul_eq_right Cardinal.aleph0_le_continuum Cardinal.aleph0_le_continuum
      Cardinal.aleph0_ne_zero]
  rw [Cardinal.mk_congr e, Cardinal.mk_sum, Cardinal.mk_prod, hzn]
  simp only [Cardinal.lift_uzero]
  rw [Cardinal.mul_eq_left hinf hc Cardinal.continuum_ne_zero,
    Cardinal.add_eq_right hinf hB]

/-- A fixed bijection enumerating all ordered pairs of `RawPoint B` by `B ⊕ ℝ`. -/
def pairs (B : Type) : (B ⊕ ℝ) ≃ RawPoint B × RawPoint B :=
  Classical.choice (Cardinal.eq.mp (by
    have hinf : ℵ₀ ≤ #(B ⊕ ℝ) :=
      Cardinal.aleph0_le_continuum.trans (continuum_le_cardinal_index B)
    rw [Cardinal.mk_prod, Cardinal.lift_uzero, cardinal_rawPoint,
      Cardinal.mul_eq_self hinf]))

/-- Points of `RawPoint B` equipped with the Hewitt base-condensation topology for an attachment
map `attach : (B ⊕ ℝ) → RawPoint B × RawPoint B`. -/
@[ext]
structure Condensed (B : Type) (attach : (B ⊕ ℝ) → RawPoint B × RawPoint B) where
  /-- The underlying raw point. -/
  toRaw : RawPoint B

section Generic

variable {B : Type} {attach : (B ⊕ ℝ) → RawPoint B × RawPoint B}

/-- The inclusion of the base space `B` into `Condensed B attach`. -/
def base (attach : (B ⊕ ℝ) → RawPoint B × RawPoint B) (b : B) : Condensed B attach :=
  ⟨.base b⟩

/-- The inclusion of `B` is injective. -/
theorem base_injective : Function.Injective (base attach) := by
  intro a b h
  cases h
  rfl

/-- The map from the `i`-th Bernstein–Niemytzki corkscrew into `Condensed B attach`, attaching
its upper end `.pos` to `(attach i).1` and its lower end `.neg` to `(attach i).2`. -/
def copy (attach : (B ⊕ ℝ) → RawPoint B × RawPoint B) (i : B ⊕ ℝ) :
    BernsteinNiemytzkiCorkscrew.Space → Condensed B attach
  | .neg => ⟨(attach i).2⟩
  | .pos => ⟨(attach i).1⟩
  | .point k y => ⟨.cork i k y⟩

/-- One of the two ideal ends of the Bernstein–Niemytzki corkscrew before attachment. -/
def tip : Bool → BernsteinNiemytzkiCorkscrew.Space
  | false => .neg
  | true => .pos

private theorem tip_injective : Function.Injective tip := by
  rintro (_ | _) (_ | _) h <;> first | rfl | cases h

/-- The point to which the indicated end of the `i`-th corkscrew is attached. -/
def anchor (attach : (B ⊕ ℝ) → RawPoint B × RawPoint B) (i : B ⊕ ℝ) (b : Bool) :
    Condensed B attach :=
  copy attach i (tip b)

instance : Nonempty (Condensed B attach) :=
  ⟨⟨.cork (.inr 0) 0 (Niemytzki.axisPt 0)⟩⟩

instance : Nontrivial (Condensed B attach) :=
  ⟨⟨⟨.cork (.inr 0) 0 (Niemytzki.axisPt 0)⟩, ⟨.cork (.inr 0) 1 (Niemytzki.axisPt 0)⟩,
    fun h ↦ by cases h⟩⟩

variable [TopologicalSpace B]

instance : TopologicalSpace (Condensed B attach) where
  IsOpen s := IsOpen (base attach ⁻¹' s) ∧ ∀ i, IsOpen (copy attach i ⁻¹' s)
  isOpen_univ := ⟨isOpen_univ, fun _ ↦ isOpen_univ⟩
  isOpen_inter _ _ h k := ⟨h.1.inter k.1, fun i ↦ (h.2 i).inter (k.2 i)⟩
  isOpen_sUnion S h := by
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun s hs ↦ (h s hs).1
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun s hs ↦ (h s hs).2 i

/-- Open sets in `Condensed B attach` are determined by their preimages in `B` and in each
corkscrew copy. -/
theorem isOpen_iff {s : Set (Condensed B attach)} :
    IsOpen s ↔ IsOpen (base attach ⁻¹' s) ∧ ∀ i, IsOpen (copy attach i ⁻¹' s) :=
  Iff.rfl

/-- Closed sets in `Condensed B attach` are determined by their preimages in `B` and in each
corkscrew copy. -/
theorem isClosed_iff {s : Set (Condensed B attach)} :
    IsClosed s ↔ IsClosed (base attach ⁻¹' s) ∧ ∀ i, IsClosed (copy attach i ⁻¹' s) := by
  simp only [← isOpen_compl_iff, isOpen_iff, preimage_compl]

/-- The base inclusion is continuous. -/
theorem continuous_base : Continuous (base attach) :=
  continuous_def.mpr fun _ hs ↦ (isOpen_iff.mp hs).1

/-- Each corkscrew maps continuously into `Condensed B attach`. -/
theorem continuous_copy (i : B ⊕ ℝ) : Continuous (copy attach i) :=
  continuous_def.mpr fun _ hs ↦ (isOpen_iff.mp hs).2 i

/-- The base inclusion is a closed map. -/
theorem isClosedMap_base : IsClosedMap (base attach) := by
  intro F hF
  refine isClosed_iff.mpr ⟨?_, fun i ↦ ?_⟩
  · simpa only [base_injective.preimage_image] using hF
  · apply Set.Finite.isClosed
    apply (show ({DoubleJones.Space.neg, .pos} :
        Set BernsteinNiemytzkiCorkscrew.Space).Finite by simp).subset
    rintro (_ | _ | ⟨k, y⟩) hx
    · simp
    · simp
    · obtain ⟨b, -, hb⟩ := hx
      cases hb

/-- The base space `B` embeds as a closed subspace of `Condensed B attach`. -/
theorem isClosedEmbedding_base : IsClosedEmbedding (base attach) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_base base_injective
    isClosedMap_base

/-- If `B` is T₁, then `Condensed B attach` is T₁. -/
instance [T1Space B] : T1Space (Condensed B attach) := by
  constructor
  intro x
  refine isClosed_iff.mpr ⟨?_, fun i ↦ ?_⟩
  · cases hx : x.toRaw with
    | base b =>
      have hpre : base attach ⁻¹' {x} = {b} := by
        ext a
        simp [base, Condensed.ext_iff, hx]
      rw [hpre]
      exact isClosed_singleton
    | cork j k y =>
      have hpre : base attach ⁻¹' {x} = ∅ := by
        ext a
        simp [base, Condensed.ext_iff, hx]
      rw [hpre]
      exact isClosed_empty
  · apply Set.Finite.isClosed
    cases hx : x.toRaw with
    | base b =>
      apply (show ({DoubleJones.Space.neg, .pos} :
          Set BernsteinNiemytzkiCorkscrew.Space).Finite by simp).subset
      rintro (_ | _ | ⟨k, y⟩) h
      · simp
      · simp
      · change Condensed.mk (.cork i k y) = x at h
        have := congrArg Condensed.toRaw h
        rw [hx] at this
        cases this
    | cork j k₀ y₀ =>
      apply (show ({DoubleJones.Space.point k₀ y₀, DoubleJones.Space.neg, .pos} :
          Set BernsteinNiemytzkiCorkscrew.Space).Finite by simp).subset
      rintro (_ | _ | ⟨k, y⟩) h
      · simp
      · simp
      · change Condensed.mk (.cork i k y) = x at h
        have heq := congrArg Condensed.toRaw h
        rw [hx] at heq
        cases heq
        exact Or.inl rfl

/-! ### Inductive neighbourhood growth and regularity -/

/-- Points reached from a base seed `S₀ ⊆ B` and corkscrew seeds `S i` by repeatedly adding the
specified end neighbourhoods `T i b` of attached corkscrews. -/
inductive Reached (attach : (B ⊕ ℝ) → RawPoint B × RawPoint B)
    (S₀ : Set B)
    (S : (B ⊕ ℝ) → Set BernsteinNiemytzkiCorkscrew.Space)
    (T : (B ⊕ ℝ) → Bool → Set BernsteinNiemytzkiCorkscrew.Space) :
    Condensed B attach → Prop
  | baseSeed (b : B) (hb : b ∈ S₀) :
      Reached attach S₀ S T (base attach b)
  | corkSeed (i : B ⊕ ℝ) (k : ℤ) (y : Niemytzki)
      (hx : DoubleJones.Space.point k y ∈ S i) :
      Reached attach S₀ S T ⟨.cork i k y⟩
  | child (i : B ⊕ ℝ) (k : ℤ) (y : Niemytzki) (b : Bool)
      (hp : Reached attach S₀ S T (anchor attach i b))
      (ht : DoubleJones.Space.point k y ∈ T i b) :
      Reached attach S₀ S T ⟨.cork i k y⟩

/-- The set of points reached after finitely many attachment steps. -/
def grow (attach : (B ⊕ ℝ) → RawPoint B × RawPoint B)
    (S₀ : Set B)
    (S : (B ⊕ ℝ) → Set BernsteinNiemytzkiCorkscrew.Space)
    (T : (B ⊕ ℝ) → Bool → Set BernsteinNiemytzkiCorkscrew.Space) :
    Set (Condensed B attach) :=
  {x | Reached attach S₀ S T x}

variable {S₀ S₀' : Set B}
variable {S S' : (B ⊕ ℝ) → Set BernsteinNiemytzkiCorkscrew.Space}
variable {T T' : (B ⊕ ℝ) → Bool → Set BernsteinNiemytzkiCorkscrew.Space}

omit [TopologicalSpace B] in
/-- A set containing the base and corkscrew seeds and closed under the attachment steps contains
all reached points. -/
theorem grow_subset {U : Set (Condensed B attach)}
    (hb : ∀ b ∈ S₀, base attach b ∈ U)
    (hs : ∀ (i : B ⊕ ℝ) (k : ℤ) (y : Niemytzki),
      DoubleJones.Space.point k y ∈ S i → (⟨.cork i k y⟩ : Condensed B attach) ∈ U)
    (ht : ∀ (i : B ⊕ ℝ) (k : ℤ) (y : Niemytzki) (c : Bool),
      anchor attach i c ∈ U → DoubleJones.Space.point k y ∈ T i c →
      (⟨.cork i k y⟩ : Condensed B attach) ∈ U) :
    grow attach S₀ S T ⊆ U := by
  intro x hx
  change Reached attach S₀ S T x at hx
  induction hx with
  | baseSeed b h => exact hb b h
  | corkSeed i k y h => exact hs i k y h
  | child i k y c _ h ih => exact ht i k y c ih h

omit [TopologicalSpace B] in
/-- Enlarging the base seed, corkscrew seeds, or end neighbourhoods enlarges `grow`. -/
theorem grow_mono (hb : S₀ ⊆ S₀') (hs : ∀ i, S i ⊆ S' i) (ht : ∀ i c, T i c ⊆ T' i c) :
    grow attach S₀ S T ⊆ grow attach S₀' S' T' :=
  grow_subset (fun b h ↦ .baseSeed b (hb h))
    (fun i k y h ↦ .corkSeed i k y (hs i h))
    (fun i k y c h h' ↦ .child i k y c h (ht i c h'))

omit [TopologicalSpace B] in
/-- The trace of `grow` on the base space `B` is always exactly the base seed `S₀`. -/
theorem preimage_base_grow : base attach ⁻¹' grow attach S₀ S T = S₀ := by
  ext b
  constructor
  · intro h
    cases (show Reached attach S₀ S T (base attach b) from h) with
    | baseSeed _ hb => exact hb
  · exact Reached.baseSeed b

omit [TopologicalSpace B] in
/-- On each corkscrew copy, the preimage of `grow` consists of its seed together with the end
neighbourhoods of those ends whose attached points are reached. -/
theorem preimage_copy_grow (hs : ∀ i c, tip c ∉ S i)
    (ht : ∀ i b c, tip c ∈ T i b ↔ c = b) (i : B ⊕ ℝ) :
    copy attach i ⁻¹' grow attach S₀ S T =
      S i ∪ ⋃ b, ⋃ (_ : anchor attach i b ∈ grow attach S₀ S T), T i b := by
  have htip (b : Bool) : tip b ∈ copy attach i ⁻¹' grow attach S₀ S T ↔
      tip b ∈ S i ∪ ⋃ c, ⋃ (_ : anchor attach i c ∈ grow attach S₀ S T), T i c := by
    constructor
    · intro h
      exact Or.inr (mem_iUnion₂.mpr ⟨b, h, (ht i b b).mpr rfl⟩)
    · rintro (h | h)
      · exact (hs i b h).elim
      · obtain ⟨c, hc, hbc⟩ := mem_iUnion₂.mp h
        exact (ht i c b).mp hbc ▸ hc
  ext t
  cases t with
  | neg => exact htip false
  | pos => exact htip true
  | point k y =>
    constructor
    · intro hx
      cases (show Reached attach S₀ S T ⟨.cork i k y⟩ from hx) with
      | corkSeed _ _ _ h => exact Or.inl h
      | child _ _ _ b h htb => exact Or.inr (mem_iUnion₂.mpr ⟨b, h, htb⟩)
    · rintro (h | h)
      · exact Reached.corkSeed i k y h
      · obtain ⟨b, hb, htb⟩ := mem_iUnion₂.mp h
        exact Reached.child i k y b hb htb

/-- Open seeds and open end neighbourhoods produce an open set in `Condensed B attach`. -/
theorem isOpen_grow (hs : ∀ i c, tip c ∉ S i) (ht : ∀ i b c, tip c ∈ T i b ↔ c = b)
    (h₀ : IsOpen S₀) (ho : ∀ i, IsOpen (S i)) (hTo : ∀ i b, IsOpen (T i b)) :
    IsOpen (grow attach S₀ S T) := by
  refine isOpen_iff.mpr ⟨?_, fun i ↦ ?_⟩
  · rw [preimage_base_grow]
    exact h₀
  · rw [preimage_copy_grow hs ht]
    exact (ho i).union (isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦ hTo i b)

/-- Closed seeds and closed end neighbourhoods produce a closed set in `Condensed B attach`. -/
theorem isClosed_grow (hs : ∀ i c, tip c ∉ S i) (ht : ∀ i b c, tip c ∈ T i b ↔ c = b)
    (h₀ : IsClosed S₀) (hc : ∀ i, IsClosed (S i)) (hTc : ∀ i b, IsClosed (T i b)) :
    IsClosed (grow attach S₀ S T) := by
  refine isClosed_iff.mpr ⟨?_, fun i ↦ ?_⟩
  · rw [preimage_base_grow]
    exact h₀
  · rw [preimage_copy_grow hs ht]
    exact (hc i).union (isClosed_iUnion_of_finite fun b ↦
      isClosed_iUnion_of_finite fun _ ↦ hTc i b)

/-- If `B` is regular, then `Condensed B attach` is regular. -/
instance [RegularSpace B] : RegularSpace (Condensed B attach) := by
  classical
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro x W hW
  obtain ⟨U, hUW, hu, hx⟩ := mem_nhds_iff.mp hW
  let bound (i : B ⊕ ℝ) (b : Bool) := {tip (!b)}ᶜ ∩
    (if anchor attach i b ∈ U then copy attach i ⁻¹' U else univ)
  have hbound (i : B ⊕ ℝ) (b : Bool) : bound i b ∈ 𝓝 (tip b) := by
    have hd : tip b ≠ tip (!b) := fun h ↦ by cases b <;> cases tip_injective h
    refine inter_mem (isOpen_compl_singleton.mem_nhds hd) ?_
    by_cases hb : anchor attach i b ∈ U
    · simpa [hb] using ((isOpen_iff.mp hu).2 i).mem_nhds hb
    · simp [hb]
  choose T hT hTb using fun i b ↦ (hasBasis_opens_closure _).mem_iff.mp (hbound i b)
  have htc (i : B ⊕ ℝ) (b c : Bool) : tip c ∈ closure (T i b) ↔ c = b := by
    constructor
    · intro h
      have hne := (hTb i b h).1
      cases b <;> cases c <;> first | rfl | exact (hne rfl).elim
    · rintro rfl
      exact subset_closure (hT i c).1
  have hto (i : B ⊕ ℝ) (b c : Bool) : tip c ∈ T i b ↔ c = b :=
    ⟨fun h ↦ (htc i b c).mp (subset_closure h), fun h ↦ h ▸ (hT i b).1⟩
  cases x with
  | mk raw =>
    cases raw with
    | base b₀ =>
      have hb₀ : b₀ ∈ base attach ⁻¹' U := hx
      obtain ⟨V₀, ⟨hbV₀, hV₀o⟩, hV₀U⟩ :=
        (hasBasis_opens_closure b₀).mem_iff.mp (((isOpen_iff.mp hu).1).mem_nhds hb₀)
      have hcl : IsClosed (grow attach (closure V₀) (fun _ ↦ ∅) (fun i b ↦ closure (T i b))) :=
        isClosed_grow (fun _ _ h ↦ h) htc isClosed_closure (fun _ ↦ isClosed_empty)
          (fun _ _ ↦ isClosed_closure)
      have hop : IsOpen (grow attach V₀ (fun _ ↦ ∅) T) :=
        isOpen_grow (fun _ _ h ↦ h) hto hV₀o (fun _ ↦ isOpen_empty) (fun i b ↦ (hT i b).2)
      have hxin : base attach b₀ ∈ grow attach V₀ (fun _ ↦ ∅) T :=
        Reached.baseSeed b₀ hbV₀
      refine ⟨_, mem_of_superset (hop.mem_nhds hxin)
        (grow_mono subset_closure (fun _ ↦ Subset.rfl) (fun _ _ ↦ subset_closure)), hcl, ?_⟩
      apply Subset.trans _ hUW
      apply grow_subset (fun b h ↦ hV₀U h) (fun _ _ _ h ↦ False.elim h)
      intro i k y c hc hy
      simpa only [hc, ↓reduceIte, mem_preimage, copy] using (hTb i c hy).2
    | cork i₀ k₀ y₀ =>
      let P := copy attach i₀ ⁻¹' U \ {tip false, tip true}
      have hP : IsOpen P := ((isOpen_iff.mp hu).2 i₀).sdiff
        (show ({tip false, tip true} : Set _).Finite by simp).isClosed
      have hxP : DoubleJones.Space.point k₀ y₀ ∈ P := ⟨hx, by simp [tip]⟩
      obtain ⟨V, ⟨hxV, hv⟩, hVP⟩ := (hasBasis_opens_closure _).mem_iff.mp (hP.mem_nhds hxP)
      let S (i : B ⊕ ℝ) := if i = i₀ then V else ∅
      let C (i : B ⊕ ℝ) := closure (S i)
      have hs i : IsOpen (S i) := by dsimp [S]; split <;> simp [hv]
      have hC i : C i ⊆ copy attach i ⁻¹' U \ {tip false, tip true} := by
        by_cases hi : i = i₀
        · subst i; simpa [C, S] using hVP
        · simp [C, S, hi]
      have htip i c : tip c ∉ C i := fun h ↦ (hC i h).2 (by cases c <;> simp)
      have hcl : IsClosed (grow attach ∅ C (fun i b ↦ closure (T i b))) :=
        isClosed_grow htip htc isClosed_empty (fun _ ↦ isClosed_closure)
          (fun _ _ ↦ isClosed_closure)
      have hop : IsOpen (grow attach ∅ S T) :=
        isOpen_grow (fun i c h ↦ htip i c (subset_closure h)) hto isOpen_empty hs
          (fun i b ↦ (hT i b).2)
      have hxin : (⟨.cork i₀ k₀ y₀⟩ : Condensed B attach) ∈ grow attach ∅ S T :=
        Reached.corkSeed i₀ k₀ y₀ (by simpa [S] using hxV)
      refine ⟨_, mem_of_superset (hop.mem_nhds hxin)
        (grow_mono Subset.rfl (fun _ ↦ subset_closure) (fun _ _ ↦ subset_closure)), hcl, ?_⟩
      apply Subset.trans _ hUW
      apply grow_subset (fun _ h ↦ False.elim h) (fun i k y h ↦ (hC i h).1)
      intro i k y c hc hy
      simpa only [hc, ↓reduceIte, mem_preimage, copy] using (hTb i c hy).2

/-! ### Open retraction onto open subsets of `B` -/

/-- A fixed pair of disjoint open neighbourhoods of the two ideal ends `.neg` and `.pos` of
`BernsteinNiemytzkiCorkscrew.Space`. -/
def endTail (b : Bool) : Set BernsteinNiemytzkiCorkscrew.Space :=
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  if b then h.choose_spec.choose else h.choose

private theorem isOpen_endTail (b : Bool) : IsOpen (endTail b) := by
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  cases b
  · exact h.choose_spec.choose_spec.1
  · exact h.choose_spec.choose_spec.2.1

private theorem disjoint_endTail : Disjoint (endTail false) (endTail true) := by
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  exact h.choose_spec.choose_spec.2.2.2.2

private theorem tip_mem_endTail_iff (b c : Bool) : tip c ∈ endTail b ↔ c = b := by
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  have hneg : tip false ∈ endTail false := h.choose_spec.choose_spec.2.2.1
  have hpos : tip true ∈ endTail true := h.choose_spec.choose_spec.2.2.2.1
  have hdisj := disjoint_endTail
  cases b <;> cases c
  · simp [hneg]
  · simp [disjoint_right.mp hdisj hpos]
  · simp [disjoint_left.mp hdisj hneg]
  · simp [hpos]

/-- The expansion of a subset `V ⊆ B` using the fixed disjoint open end tails. -/
def tailGrow (attach : (B ⊕ ℝ) → RawPoint B × RawPoint B) (V : Set B) :
    Set (Condensed B attach) :=
  grow attach V (fun _ ↦ ∅) (fun _ ↦ endTail)

/-- Open subsets of `B` expand to open subsets of `Condensed B attach` via `tailGrow`. -/
theorem isOpen_tailGrow {V : Set B} (hV : IsOpen V) : IsOpen (tailGrow attach V) :=
  isOpen_grow (fun _ _ h ↦ h) (fun _ b c ↦ tip_mem_endTail_iff b c) hV
    (fun _ ↦ isOpen_empty) (fun _ b ↦ isOpen_endTail b)

omit [TopologicalSpace B] in
private theorem mem_tailGrow_iff {V : Set B} {x : Condensed B attach} :
    x ∈ tailGrow attach V ↔ ∃ b ∈ V, x ∈ tailGrow attach {b} := by
  constructor
  · intro hx
    change Reached attach V (fun _ ↦ ∅) (fun _ ↦ endTail) x at hx
    induction hx with
    | baseSeed b hb => exact ⟨b, hb, Reached.baseSeed b rfl⟩
    | corkSeed _ _ _ h => exact False.elim h
    | child i k y c _ ht ih =>
      obtain ⟨b, hb, hrb⟩ := ih
      exact ⟨b, hb, Reached.child i k y c hrb ht⟩
  · rintro ⟨b, hb, hrb⟩
    exact grow_mono (singleton_subset_iff.mpr hb) (fun _ ↦ Subset.rfl) (fun _ _ ↦ Subset.rfl) hrb

omit [TopologicalSpace B] in
private theorem eq_of_mem_tailGrow_singleton {b₁ b₂ : B} {x : Condensed B attach}
    (h₁ : x ∈ tailGrow attach {b₁}) (h₂ : x ∈ tailGrow attach {b₂}) : b₁ = b₂ := by
  change Reached attach {b₁} (fun _ ↦ ∅) (fun _ ↦ endTail) x at h₁
  induction h₁ with
  | baseSeed b hb =>
    have hb₁ : b = b₁ := hb
    cases (show Reached attach {b₂} (fun _ ↦ ∅) (fun _ ↦ endTail) (base attach b) from h₂) with
    | baseSeed _ hb₂ => exact hb₁.symm.trans hb₂
  | corkSeed _ _ _ h => exact False.elim h
  | child i k y c₁ _ ht₁ ih =>
    cases (show Reached attach {b₂} (fun _ ↦ ∅) (fun _ ↦ endTail) ⟨.cork i k y⟩ from h₂) with
    | corkSeed _ _ _ h => exact False.elim h
    | child _ _ _ c₂ hp₂ ht₂ =>
      have hc : c₁ = c₂ := by
        cases c₁ <;> cases c₂
        · rfl
        · exact False.elim (disjoint_left.mp disjoint_endTail ht₁ ht₂)
        · exact False.elim (disjoint_left.mp disjoint_endTail ht₂ ht₁)
        · rfl
      subst hc
      exact ih hp₂

/-- Every open set `U ⊆ B` expands to an open set `W ⊆ Condensed B attach` with `base ⁻¹' W = U`
that admits a continuous retraction `π : W → U` fixing `base b` for all `b ∈ U`. -/
theorem exists_open_retraction_of_isOpen {U : Set B} (hU : IsOpen U) :
    ∃ (W : Set (Condensed B attach)) (_ : IsOpen W) (hpre : base attach ⁻¹' W = U)
      (π : W → U), Continuous π ∧
        ∀ (b : U), π ⟨base attach b.val, by simpa [← hpre] using b.property⟩ = b := by
  let W := tailGrow attach U
  have hW : IsOpen W := isOpen_tailGrow hU
  have hpre : base attach ⁻¹' W = U := preimage_base_grow
  let π : W → U := fun x ↦
    ⟨(mem_tailGrow_iff.mp x.property).choose, (mem_tailGrow_iff.mp x.property).choose_spec.1⟩
  have hπ_reach : ∀ x : W, x.val ∈ tailGrow attach {(π x).val} := fun x ↦
    (mem_tailGrow_iff.mp x.property).choose_spec.2
  have hπ_base : ∀ (b : U), π ⟨base attach b.val, by simpa [← hpre] using b.property⟩ = b := by
    intro b
    apply Subtype.ext
    have hmem : base attach b.val ∈ W := by simpa [← hpre] using b.property
    exact eq_of_mem_tailGrow_singleton (hπ_reach ⟨base attach b.val, hmem⟩)
      (Reached.baseSeed b.val rfl)
  have hπ_cont : Continuous π := by
    rw [continuous_def]
    intro V hV
    have hV' : IsOpen (Subtype.val '' V) := hU.isOpenMap_subtype_val V hV
    have hEq : π ⁻¹' V = Subtype.val ⁻¹' tailGrow attach (Subtype.val '' V) := by
      ext x
      constructor
      · intro hx
        exact mem_tailGrow_iff.mpr ⟨(π x).val, mem_image_of_mem Subtype.val hx, hπ_reach x⟩
      · intro hx
        obtain ⟨b, ⟨u, hu, rfl⟩, hrb⟩ := mem_tailGrow_iff.mp hx
        have heq : π x = u := Subtype.ext (eq_of_mem_tailGrow_singleton (hπ_reach x) hrb)
        change π x ∈ V
        rw [heq]
        exact hu
    rw [hEq]
    exact (isOpen_tailGrow hV').preimage continuous_subtype_val
  exact ⟨W, hW, hpre, π, hπ_cont, hπ_base⟩

/-! ### Local connectedness and local path connectedness -/

/-- If `B` is locally connected, then `Condensed B attach` is locally connected. -/
instance [LocallyConnectedSpace B] : LocallyConnectedSpace (Condensed B attach) := by
  let _ : LocallyConnectedSpace BernsteinNiemytzkiCorkscrew.Space :=
    BernsteinNiemytzkiCorkscrew.locallyConnectedSpace
  refine locallyConnectedSpace_iff_connected_subsets.mpr fun x U hU ↦ ?_
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.mp hU
  let C := connectedComponentIn O x
  have hC_open : IsOpen C := by
    refine isOpen_iff.mpr ⟨?_, fun i ↦ ?_⟩
    · refine isOpen_iff_mem_nhds.mpr fun b hb ↦ ?_
      have hbO : base attach b ∈ O := connectedComponentIn_subset O x hb
      have hpre : base attach ⁻¹' O ∈ 𝓝 b := (hO.preimage continuous_base).mem_nhds hbO
      obtain ⟨V, hVnhds, hVc, hVO⟩ :=
        locallyConnectedSpace_iff_connected_subsets.mp ‹LocallyConnectedSpace B› b _ hpre
      refine mem_of_superset hVnhds fun b' hb' ↦ ?_
      have hcb : C = connectedComponentIn O (base attach b) :=
        connectedComponentIn_eq (show base attach b ∈ connectedComponentIn O x from hb)
      rw [hcb]
      exact (hVc.image _ continuous_base.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_of_mem_nhds hVnhds)) (image_subset_iff.mpr hVO)
        (mem_image_of_mem _ hb')
    · refine isOpen_iff_mem_nhds.mpr fun w hw ↦ ?_
      have hwO : copy attach i w ∈ O := connectedComponentIn_subset O x hw
      have hpre : copy attach i ⁻¹' O ∈ 𝓝 w := (hO.preimage (continuous_copy i)).mem_nhds hwO
      obtain ⟨V, hVnhds, hVc, hVO⟩ :=
        locallyConnectedSpace_iff_connected_subsets.mp
          BernsteinNiemytzkiCorkscrew.locallyConnectedSpace w _ hpre
      refine mem_of_superset hVnhds fun z hz ↦ ?_
      have hcw : C = connectedComponentIn O (copy attach i w) :=
        connectedComponentIn_eq (show copy attach i w ∈ connectedComponentIn O x from hw)
      rw [hcw]
      exact (hVc.image _ (continuous_copy i).continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_of_mem_nhds hVnhds)) (image_subset_iff.mpr hVO)
        (mem_image_of_mem _ hz)
  exact ⟨C, hC_open.mem_nhds (mem_connectedComponentIn hxO), isPreconnected_connectedComponentIn,
    (connectedComponentIn_subset O x).trans hOU⟩

/-- If `B` is locally path connected, then `Condensed B attach` is locally path connected. -/
instance [LocallyPathConnectedSpace B] : LocallyPathConnectedSpace (Condensed B attach) := by
  let _ : LocallyPathConnectedSpace BernsteinNiemytzkiCorkscrew.Space :=
    BernsteinNiemytzkiCorkscrew.locallyPathConnectedSpace
  refine ⟨fun x ↦ hasBasis_self.mpr fun U hU ↦ ?_⟩
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.mp hU
  let C : Set (Condensed B attach) := {y | JoinedIn O x y}
  have hC_open : IsOpen C := by
    refine isOpen_iff.mpr ⟨?_, fun i ↦ ?_⟩
    · refine isOpen_iff_mem_nhds.mpr fun b hb ↦ ?_
      have hbO : base attach b ∈ O := hb.target_mem
      have hpre : base attach ⁻¹' O ∈ 𝓝 b := (hO.preimage continuous_base).mem_nhds hbO
      obtain ⟨V, ⟨hVnhds, hVpc⟩, hVO⟩ :=
        (LocallyPathConnectedSpace.path_connected_basis b).mem_iff.mp hpre
      refine mem_of_superset hVnhds fun b' hb' ↦ ?_
      have hjoin : JoinedIn V b b' := hVpc.joinedIn b (mem_of_mem_nhds hVnhds) b' hb'
      have hmap : JoinedIn O (base attach b) (base attach b') :=
        (hjoin.map continuous_base.continuousOn).mono (image_subset_iff.mpr hVO)
      exact hb.trans hmap
    · refine isOpen_iff_mem_nhds.mpr fun w hw ↦ ?_
      have hwO : copy attach i w ∈ O := hw.target_mem
      have hpre : copy attach i ⁻¹' O ∈ 𝓝 w := (hO.preimage (continuous_copy i)).mem_nhds hwO
      obtain ⟨V, ⟨hVnhds, hVpc⟩, hVO⟩ :=
        (LocallyPathConnectedSpace.path_connected_basis w).mem_iff.mp hpre
      refine mem_of_superset hVnhds fun z hz ↦ ?_
      have hjoin : JoinedIn V w z := hVpc.joinedIn w (mem_of_mem_nhds hVnhds) z hz
      have hmap : JoinedIn O (copy attach i w) (copy attach i z) :=
        (hjoin.map (continuous_copy i).continuousOn).mono (image_subset_iff.mpr hVO)
      exact hw.trans hmap
  have hxC : x ∈ C := JoinedIn.refl hxO
  have hCpc : IsPathConnected C := by
    refine ⟨x, hxC, fun y hy ↦ ?_⟩
    obtain ⟨γ, hγ⟩ := hy
    refine ⟨γ, fun t ↦ ?_⟩
    let δ : Path x (γ t) :=
      { toFun := fun s ↦ γ ⟨s.val * t.val, mul_nonneg s.property.1 t.property.1,
          (mul_le_of_le_one_left t.property.1 s.property.2).trans t.property.2⟩
        continuous_toFun := γ.continuous.comp
          ((continuous_subtype_val.mul continuous_const).subtype_mk _)
        source' := by simp
        target' := by simp }
    exact ⟨δ, fun s ↦ hγ _⟩
  exact ⟨C, hC_open.mem_nhds hxC, hCpc, fun y hy ↦ hOU hy.target_mem⟩

/-- Failure of local connectedness passes from `B` to `Condensed B attach` via the open
retraction theorem. -/
theorem not_locallyConnectedSpace_of_not (hB : ¬LocallyConnectedSpace B) :
    ¬LocallyConnectedSpace (Condensed B attach) := by
  intro hX
  apply hB
  refine locallyConnectedSpace_iff_connected_subsets.mpr fun b U hU ↦ ?_
  obtain ⟨O, hOU, hO, hbO⟩ := mem_nhds_iff.mp hU
  obtain ⟨W, hW, hpre, π, hπ, hπbase⟩ := exists_open_retraction_of_isOpen (attach := attach) hO
  have hbW : base attach b ∈ W := by simpa [← hpre] using hbO
  obtain ⟨C, hCnhds, hCc, hCW⟩ :=
    locallyConnectedSpace_iff_connected_subsets.mp hX (base attach b) W (hW.mem_nhds hbW)
  let C' : Set W := Subtype.val ⁻¹' C
  have hC'img : Subtype.val '' C' = C := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hCW hx⟩, hx, rfl⟩
  have hC'c : IsPreconnected C' :=
    Topology.IsInducing.subtypeVal.isPreconnected_image.mp (hC'img.symm ▸ hCc)
  let D : Set B := Subtype.val '' (π '' C')
  have hDc : IsPreconnected D :=
    (hC'c.image π hπ.continuousOn).image Subtype.val continuous_subtype_val.continuousOn
  have hDnhds : D ∈ 𝓝 b := by
    have hpreC : base attach ⁻¹' C ∈ 𝓝 b :=
      (continuous_base.tendsto b).eventually hCnhds
    refine mem_of_superset hpreC fun b' hb' ↦ ?_
    have hb'W : base attach b' ∈ W := hCW hb'
    have hb'O : b' ∈ O := hpre ▸ hb'W
    have hpi : (π ⟨base attach b', hb'W⟩).val = b' :=
      congrArg Subtype.val (hπbase ⟨b', hb'O⟩)
    exact ⟨π ⟨base attach b', hb'W⟩, ⟨⟨base attach b', hb'W⟩, hb', rfl⟩, hpi⟩
  have hDU : D ⊆ U := by
    rintro _ ⟨u, -, rfl⟩
    exact hOU u.property
  exact ⟨D, hDnhds, hDc, hDU⟩

/-- Failure of local path connectedness passes from `B` to `Condensed B attach` via the open
retraction theorem. -/
theorem not_locallyPathConnectedSpace_of_not (hB : ¬LocallyPathConnectedSpace B) :
    ¬LocallyPathConnectedSpace (Condensed B attach) := by
  intro hX
  apply hB
  refine ⟨fun b ↦ hasBasis_self.mpr fun U hU ↦ ?_⟩
  obtain ⟨O, hOU, hO, hbO⟩ := mem_nhds_iff.mp hU
  obtain ⟨W, hW, hpre, π, hπ, hπbase⟩ := exists_open_retraction_of_isOpen (attach := attach) hO
  have hbW : base attach b ∈ W := by simpa [← hpre] using hbO
  obtain ⟨C, ⟨hCnhds, hCpc⟩, hCW⟩ :=
    (LocallyPathConnectedSpace.path_connected_basis (base attach b)).mem_iff.mp (hW.mem_nhds hbW)
  let C' : Set W := Subtype.val ⁻¹' C
  let D : Set B := Subtype.val '' (π '' C')
  have hpreC_sub : base attach ⁻¹' C ⊆ D := by
    intro b' hb'
    have hb'W : base attach b' ∈ W := hCW hb'
    have hb'O : b' ∈ O := hpre ▸ hb'W
    have hpi : (π ⟨base attach b', hb'W⟩).val = b' :=
      congrArg Subtype.val (hπbase ⟨b', hb'O⟩)
    exact ⟨π ⟨base attach b', hb'W⟩, ⟨⟨base attach b', hb'W⟩, hb', rfl⟩, hpi⟩
  have hDnhds : D ∈ 𝓝 b :=
    mem_of_superset ((continuous_base.tendsto b).eventually hCnhds) hpreC_sub
  have hbD : b ∈ D := hpreC_sub (show base attach b ∈ C from mem_of_mem_nhds hCnhds)
  have hDpc : IsPathConnected D := by
    refine ⟨b, hbD, ?_⟩
    rintro d ⟨u, ⟨z, hzC, rfl⟩, rfl⟩
    obtain ⟨γ, hγ⟩ := hCpc.joinedIn (base attach b) (mem_of_mem_nhds hCnhds) z.val hzC
    let γW : Path ⟨base attach b, hbW⟩ z :=
      { toFun := fun t ↦ ⟨γ t, hCW (hγ t)⟩
        continuous_toFun := γ.continuous.subtype_mk _
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    let δ : Path b (π z).val :=
      { toFun := fun t ↦ (π (γW t)).val
        continuous_toFun := continuous_subtype_val.comp (hπ.comp γW.continuous)
        source' := by
          rw [γW.source]
          exact congrArg Subtype.val (hπbase ⟨b, hbO⟩)
        target' := by
          rw [γW.target] }
    exact ⟨δ, fun t ↦ ⟨π (γW t), ⟨γW t, hγ t, rfl⟩, rfl⟩⟩
  have hDU : D ⊆ U := by
    rintro _ ⟨u, -, rfl⟩
    exact hOU u.property
  exact ⟨D, hDnhds, hDpc, hDU⟩

/-! ### Closed bands and countable metacompactness -/

/-- The disjoint union of level `n` across all corkscrew copies. -/
def bandMap (attach : (B ⊕ ℝ) → RawPoint B × RawPoint B) (n : ℤ)
    (x : Σ _ : B ⊕ ℝ, Niemytzki) : Condensed B attach :=
  copy attach x.1 (gluing.chart n x.2)

/-- Each band is a closed embedded copy of the topological disjoint sum
`Σ _ : B ⊕ ℝ, Niemytzki`. -/
theorem closedEmbedding_bandMap (n : ℤ) : IsClosedEmbedding (bandMap attach n) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_sigma fun i ↦ (continuous_copy i).comp (gluing.continuous_chart n))
  · rintro ⟨i, y⟩ ⟨j, z⟩ h
    change Condensed.mk (.cork i (gluing.slot n y) y) =
      Condensed.mk (.cork j (gluing.slot n z) z) at h
    obtain ⟨hi, -, hy⟩ := RawPoint.cork.inj (Condensed.mk.inj h)
    exact Sigma.ext hi (heq_of_eq hy)
  · intro C hC
    refine isClosed_iff.mpr ⟨?_, fun i ↦ ?_⟩
    · have hpre : base attach ⁻¹' (bandMap attach n '' C) = ∅ := by
        ext b
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
        rintro ⟨j, z⟩ - h
        change Condensed.mk (.cork j (gluing.slot n z) z) = Condensed.mk (.base b) at h
        cases h
      rw [hpre]
      exact isClosed_empty
    · let K := gluing.chart n '' ((@Sigma.mk (B ⊕ ℝ) (fun _ ↦ Niemytzki) i) ⁻¹' C)
      let F := copy attach i ⁻¹' (bandMap attach n '' C)
      have hb : IsClosed K := (gluing.closedEmbedding_chart n).isClosedMap _
        (hC.preimage continuous_sigmaMk)
      have hbf : K ⊆ F := by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨⟨i, y⟩, hy, rfl⟩
      have hf : (F \ K).Finite := by
        apply (show ({DoubleJones.Space.neg, .pos} :
            Set BernsteinNiemytzkiCorkscrew.Space).Finite by simp).subset
        rintro (_ | _ | ⟨k, y⟩) hx
        · simp
        · simp
        · obtain ⟨⟨j, z⟩, hz, he⟩ := hx.1
          change Condensed.mk (.cork j (gluing.slot n z) z) = Condensed.mk (.cork i k y) at he
          cases he
          exact (hx.2 ⟨_, hz, rfl⟩).elim
      change IsClosed F
      simpa only [union_sdiff_cancel hbf] using hb.union hf.isClosed

omit [TopologicalSpace B] in
/-- The base copy together with the integer bands cover `Condensed B attach`. -/
theorem range_base_union_iUnion_band :
    range (base attach) ∪ ⋃ n : ℤ, range (bandMap attach n) = univ := by
  apply eq_univ_of_forall
  rintro ⟨raw⟩
  cases raw with
  | base b => exact Or.inl ⟨b, rfl⟩
  | cork i k y =>
    obtain ⟨t, ht⟩ := gluing.surjective_quotient (.point k y)
    cases t with
    | neg => contradiction
    | pos => contradiction
    | layer n z =>
      exact Or.inr (mem_iUnion.mpr ⟨n, ⟨i, z⟩, congrArg (copy attach i) ht⟩)

/-- If `B` is countably metacompact, then `Condensed B attach` is countably metacompact. -/
theorem countablyMetacompactSpace_condensed [CountablyMetacompactSpace B] :
    CountablyMetacompactSpace (Condensed B attach) := by
  let e := Equiv.intEquivNat.symm
  let C : ℕ → Set (Condensed B attach)
    | 0 => range (base attach)
    | k + 1 => range (bandMap attach (e k))
  refine countablyMetacompactSpace_of_countable_closed_cover C ?_ ?_ ?_
  · intro k
    cases k with
    | zero => exact isClosedEmbedding_base.isClosed_range
    | succ k => exact (closedEmbedding_bandMap (e k)).isClosed_range
  · apply eq_univ_of_forall
    intro x
    rcases (range_base_union_iUnion_band (attach := attach) ▸ mem_univ x) with hx | hx
    · exact mem_iUnion.mpr ⟨0, hx⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      obtain ⟨k, rfl⟩ := e.surjective n
      exact mem_iUnion.mpr ⟨k + 1, hn⟩
  · intro k
    cases k with
    | zero =>
      exact (Homeomorph.countablyMetacompactSpace_iff
        isClosedEmbedding_base.isEmbedding.toHomeomorph).mp inferInstance
    | succ k =>
      exact (Homeomorph.countablyMetacompactSpace_iff
        (closedEmbedding_bandMap (e k)).isEmbedding.toHomeomorph).mp
          (countablyMetacompactSpace_sigma fun _ ↦ Niemytzki.countablyMetacompactSpace)

/-- Failure of countable metacompactness passes from `B` to `Condensed B attach` via the closed
base embedding. -/
theorem not_countablyMetacompactSpace_of_not (hB : ¬CountablyMetacompactSpace B) :
    ¬CountablyMetacompactSpace (Condensed B attach) := fun _ ↦
  hB (isClosedEmbedding_base (attach := attach)).countablyMetacompactSpace

end Generic

end HewittBaseCondensation

/-- The Hewitt base condensation over a topological space `B`, attaching a `(B ⊕ ℝ)`-indexed
family of Bernstein–Niemytzki corkscrews so that every ordered pair of points is joined by the two
ideal ends of some corkscrew copy. -/
abbrev HewittBaseCondensation (B : Type) : Type :=
  HewittBaseCondensation.Condensed B (HewittBaseCondensation.pairs B)

namespace HewittBaseCondensation

variable {B : Type} [TopologicalSpace B]

omit [TopologicalSpace B] in
/-- `HewittBaseCondensation B` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton (HewittBaseCondensation B) :=
  not_subsingleton_iff_nontrivial.mpr inferInstance

/-- `HewittBaseCondensation B` is T₁ when `B` is T₁. -/
theorem t1Space [T1Space B] : T1Space (HewittBaseCondensation B) := inferInstance

/-- `HewittBaseCondensation B` is regular when `B` is regular. -/
theorem regularSpace [RegularSpace B] : RegularSpace (HewittBaseCondensation B) := inferInstance

/-- `HewittBaseCondensation B` is Hausdorff when `B` is T₁ and regular. -/
theorem t2Space [T1Space B] [RegularSpace B] : T2Space (HewittBaseCondensation B) := inferInstance

/-- Every continuous real-valued function on `HewittBaseCondensation B` is constant: any two
points are the images of the two ideal ends of some corkscrew copy. -/
instance stronglyConnectedSpace : StronglyConnectedSpace (HewittBaseCondensation B) := by
  refine ⟨fun f x y ↦ ?_⟩
  let i := (pairs B).symm (x.toRaw, y.toRaw)
  have h := BernsteinNiemytzkiCorkscrew.ideal_values_eq
    (f.comp ⟨copy (pairs B) i, continuous_copy i⟩)
  change f (copy (pairs B) i .neg) = f (copy (pairs B) i .pos) at h
  simpa [i, copy] using h.symm

/-- `HewittBaseCondensation B` is path connected: any two points are joined by the continuous
image of a path between the two ideal ends of the corresponding corkscrew copy. -/
instance pathConnectedSpace : PathConnectedSpace (HewittBaseCondensation B) where
  nonempty := inferInstance
  joined x y := by
    let i := (pairs B).symm (x.toRaw, y.toRaw)
    have h := (BernsteinNiemytzkiCorkscrew.pathConnectedSpace.joined
      DoubleJones.Space.pos .neg).map (continuous_copy (attach := pairs B) i)
    simpa [i, copy] using h

/-- `HewittBaseCondensation B` is path preconnected. -/
theorem pathPreconnectedSpace : PathPreconnectedSpace (HewittBaseCondensation B) := inferInstance

/-- `HewittBaseCondensation B` is arc connected when `B` is T₁ and regular. -/
theorem arcConnectedSpace [T1Space B] [RegularSpace B] :
    ArcConnectedSpace (HewittBaseCondensation B) :=
  arcConnectedSpace_of_t2_pathPreconnected

/-- `HewittBaseCondensation B` is locally connected when `B` is locally connected. -/
theorem locallyConnectedSpace [LocallyConnectedSpace B] :
    LocallyConnectedSpace (HewittBaseCondensation B) := inferInstance

/-- `HewittBaseCondensation B` is locally path connected when `B` is locally path connected. -/
theorem locallyPathConnectedSpace [LocallyPathConnectedSpace B] :
    LocallyPathConnectedSpace (HewittBaseCondensation B) := inferInstance

/-- `HewittBaseCondensation B` is locally arc connected when `B` is T₁, regular, and locally
path connected. -/
theorem locallyArcConnectedSpace [T1Space B] [RegularSpace B] [LocallyPathConnectedSpace B] :
    LocallyArcConnectedSpace (HewittBaseCondensation B) :=
  locallyArcConnectedSpace_of_t2_locallyPathConnected

/-- `HewittBaseCondensation B` is countably metacompact when `B` is countably metacompact. -/
theorem countablyMetacompactSpace [CountablyMetacompactSpace B] :
    CountablyMetacompactSpace (HewittBaseCondensation B) :=
  countablyMetacompactSpace_condensed

end HewittBaseCondensation

end TopologyByExample
