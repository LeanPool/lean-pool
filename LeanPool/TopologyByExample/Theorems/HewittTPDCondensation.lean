/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.HewittBands
public import LeanPool.TopologyByExample.Theorems.CountableClosedMetacompactCover

/-!
# Hewitt TPD base condensation over an arbitrary space

Given any topological space `B`, we attach a family of copies of the Bernstein TPD corkscrew
`TopologyByExample.BernsteinTPDCorkscrew.Space`, indexed by `B ⊕ ℝ`, so that every ordered pair of
points in the resulting space `TopologyByExample.HewittTPDCondensation B` is joined by the two
ideal ends of some corkscrew copy. The space carries the final topology for the inclusion
`base : B → HewittTPDCondensation B` together with the corkscrew maps `copy i`.

This construction preserves T₁, regularity (hence Hausdorffness), local connectedness, countable
metacompactness, and total path disconnectedness, while always producing a nontrivial, strongly
connected space. Moreover, `B` embeds as a closed subspace, and every open subset `U ⊆ B` expands
to an open set `W` in `HewittTPDCondensation B` that retracts continuously onto `U`. Consequently,
failures of local connectedness and countable metacompactness pass from `B` to
`HewittTPDCondensation B`.

This file was written by Gemini (Google's AI model), adapting the base condensation machinery of
`HewittBaseCondensation` and `HewittBernsteinTPD`, working under the direction of David R. MacIver,
who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Cardinal

namespace TopologyByExample

namespace HewittTPDCondensation

open DoubleJones
open BernsteinTPDCorkscrew (Level axis gluing)

/-- Underlying points of the TPD base condensation over `B`: either a point of `B` or an ordinary
point of one of the `(B ⊕ ℝ)`-indexed Bernstein TPD corkscrews. -/
inductive RawPoint (B : Type) where
  /-- A point of the base space `B`. -/
  | base (b : B)
  /-- An ordinary point at level `level` and coordinate `coord` in copy `index`. -/
  | cork (index : B ⊕ ℝ) (level : ℤ) (coord : Level)

/-- The index type `B ⊕ ℝ` has cardinality at least the continuum. -/
private theorem continuum_le_cardinal_index (B : Type) : 𝔠 ≤ #(B ⊕ ℝ) := by
  calc 𝔠 = #ℝ := Cardinal.mk_real.symm
    _ ≤ #(B ⊕ ℝ) := Cardinal.mk_le_of_injective Sum.inr_injective

/-- The underlying set `RawPoint B` has the same cardinality as `B ⊕ ℝ`. -/
theorem cardinal_rawPoint (B : Type) : #(RawPoint B) = #(B ⊕ ℝ) := by
  let e : RawPoint B ≃ B ⊕ ((B ⊕ ℝ) × ℤ × Level) :=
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
  have hzl : #(ℤ × Level) = 𝔠 := by
    rw [Cardinal.mk_prod, Cardinal.mk_int, BernsteinTPDCorkscrew.cardinal_level]
    simp only [Cardinal.lift_uzero]
    rw [Cardinal.mul_eq_right Cardinal.aleph0_le_continuum Cardinal.aleph0_le_continuum
      Cardinal.aleph0_ne_zero]
  rw [Cardinal.mk_congr e, Cardinal.mk_sum, Cardinal.mk_prod, hzl]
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

/-- Points of `RawPoint B` equipped with the Hewitt TPD base-condensation topology for an
attachment map `attach : (B ⊕ ℝ) → RawPoint B × RawPoint B`. -/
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

/-- The map from the `i`-th Bernstein TPD corkscrew into `Condensed B attach`, attaching its upper
end `.pos` to `(attach i).1` and its lower end `.neg` to `(attach i).2`. -/
def copy (attach : (B ⊕ ℝ) → RawPoint B × RawPoint B) (i : B ⊕ ℝ) :
    BernsteinTPDCorkscrew.Space → Condensed B attach
  | .neg => ⟨(attach i).2⟩
  | .pos => ⟨(attach i).1⟩
  | .point k y => ⟨.cork i k y⟩

/-- The sector of a point: `none` for base points and `some i` for ordinary points of copy `i`. -/
def sector (x : Condensed B attach) : Option (B ⊕ ℝ) :=
  match x.toRaw with
  | .base _ => none
  | .cork i _ _ => some i

/-- One of the two ideal ends of the Bernstein TPD corkscrew before attachment. -/
def tip : Bool → BernsteinTPDCorkscrew.Space
  | false => .neg
  | true => .pos

private theorem tip_injective : Function.Injective tip := by
  rintro (_ | _) (_ | _) h <;> first | rfl | cases h

/-- The point to which the indicated end of the `i`-th corkscrew is attached. -/
def anchor (attach : (B ⊕ ℝ) → RawPoint B × RawPoint B) (i : B ⊕ ℝ) (b : Bool) :
    Condensed B attach :=
  copy attach i (tip b)

instance : Nonempty (Condensed B attach) :=
  ⟨⟨.cork (.inr 0) 0 (axis 0)⟩⟩

instance : Nontrivial (Condensed B attach) :=
  ⟨⟨⟨.cork (.inr 0) 0 (axis 0)⟩, ⟨.cork (.inr 0) 1 (axis 0)⟩, fun h ↦ by cases h⟩⟩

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
        Set BernsteinTPDCorkscrew.Space).Finite by simp).subset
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
          Set BernsteinTPDCorkscrew.Space).Finite by simp).subset
      rintro (_ | _ | ⟨k, y⟩) h
      · simp
      · simp
      · change Condensed.mk (.cork i k y) = x at h
        have := congrArg Condensed.toRaw h
        rw [hx] at this
        cases this
    | cork j k₀ y₀ =>
      apply (show ({DoubleJones.Space.point k₀ y₀, DoubleJones.Space.neg, .pos} :
          Set BernsteinTPDCorkscrew.Space).Finite by simp).subset
      rintro (_ | _ | ⟨k, y⟩) h
      · simp
      · simp
      · change Condensed.mk (.cork i k y) = x at h
        have heq := congrArg Condensed.toRaw h
        rw [hx] at heq
        cases heq
        exact Or.inl rfl

/-- When `B` is T₁, each corkscrew map `copy attach i` is a closed map. -/
theorem isClosedMap_copy [T1Space B] (i : B ⊕ ℝ) : IsClosedMap (copy attach i) := by
  intro C hC
  let F_fin : Set (Condensed B attach) :=
    copy attach i '' (C ∩ ({DoubleJones.Space.neg, .pos} : Set BernsteinTPDCorkscrew.Space))
  have hF_fin_cl : IsClosed F_fin :=
    (((show ({DoubleJones.Space.neg, .pos} : Set BernsteinTPDCorkscrew.Space).Finite by simp)
      |>.subset inter_subset_right).image (copy attach i)).isClosed
  refine isClosed_iff.mpr ⟨?_, fun j ↦ ?_⟩
  · have hfin : (base attach ⁻¹' (copy attach i '' C)).Finite := by
      let S : Set (Condensed B attach) := {copy attach i .neg, copy attach i .pos}
      have hSfin : S.Finite := by simp [S]
      refine (hSfin.preimage (base_injective.injOn)).subset ?_
      rintro b ⟨z, -, hz⟩
      cases z with
      | neg => exact Or.inl hz.symm
      | pos => exact Or.inr hz.symm
      | point k y => cases hz
    exact hfin.isClosed
  · let F := copy attach j ⁻¹' (copy attach i '' C)
    let E_j : Set BernsteinTPDCorkscrew.Space :=
      F ∩ ({DoubleJones.Space.neg, .pos} : Set BernsteinTPDCorkscrew.Space)
    have hEj_cl : IsClosed E_j :=
      ((show ({DoubleJones.Space.neg, .pos} : Set BernsteinTPDCorkscrew.Space).Finite by simp)
        |>.subset inter_subset_right).isClosed
    have hFfin_pre : IsClosed (copy attach j ⁻¹' F_fin) :=
      hF_fin_cl.preimage (continuous_copy j)
    by_cases hij : j = i
    · subst hij
      have hEq : F = C ∪ copy attach j ⁻¹' F_fin ∪ E_j := by
        ext t
        constructor
        · intro ht
          cases t with
          | neg => exact Or.inr ⟨ht, Or.inl rfl⟩
          | pos => exact Or.inr ⟨ht, Or.inr rfl⟩
          | point k y =>
            obtain ⟨z, hzC, hze⟩ := ht
            cases z with
            | neg => exact Or.inl (Or.inr ⟨.neg, ⟨hzC, Or.inl rfl⟩, hze⟩)
            | pos => exact Or.inl (Or.inr ⟨.pos, ⟨hzC, Or.inr rfl⟩, hze⟩)
            | point k' y' =>
              cases hze
              exact Or.inl (Or.inl hzC)
        · rintro ((htC | ⟨z, ⟨hzC, -⟩, hze⟩) | ⟨htF, -⟩)
          · exact ⟨t, htC, rfl⟩
          · exact ⟨z, hzC, hze⟩
          · exact htF
      change IsClosed F
      rw [hEq]
      exact (hC.union hFfin_pre).union hEj_cl
    · have hEq : F = copy attach j ⁻¹' F_fin ∪ E_j := by
        ext t
        constructor
        · intro ht
          cases t with
          | neg => exact Or.inr ⟨ht, Or.inl rfl⟩
          | pos => exact Or.inr ⟨ht, Or.inr rfl⟩
          | point k y =>
            obtain ⟨z, hzC, hze⟩ := ht
            cases z with
            | neg => exact Or.inl ⟨.neg, ⟨hzC, Or.inl rfl⟩, hze⟩
            | pos => exact Or.inl ⟨.pos, ⟨hzC, Or.inr rfl⟩, hze⟩
            | point k' y' =>
              cases hze
              exact (hij rfl).elim
        · rintro (⟨z, ⟨hzC, -⟩, hze⟩ | ⟨htF, -⟩)
          · exact ⟨z, hzC, hze⟩
          · exact htF
      change IsClosed F
      rw [hEq]
      exact hFfin_pre.union hEj_cl

/-! ### Inductive neighbourhood growth and regularity -/

/-- Points reached from a base seed `S₀ ⊆ B` and corkscrew seeds `S i` by repeatedly adding the
specified end neighbourhoods `T i b` of attached corkscrews. -/
inductive Reached (attach : (B ⊕ ℝ) → RawPoint B × RawPoint B)
    (S₀ : Set B)
    (S : (B ⊕ ℝ) → Set BernsteinTPDCorkscrew.Space)
    (T : (B ⊕ ℝ) → Bool → Set BernsteinTPDCorkscrew.Space) :
    Condensed B attach → Prop
  | baseSeed (b : B) (hb : b ∈ S₀) :
      Reached attach S₀ S T (base attach b)
  | corkSeed (i : B ⊕ ℝ) (k : ℤ) (y : Level)
      (hx : DoubleJones.Space.point k y ∈ S i) :
      Reached attach S₀ S T ⟨.cork i k y⟩
  | child (i : B ⊕ ℝ) (k : ℤ) (y : Level) (b : Bool)
      (hp : Reached attach S₀ S T (anchor attach i b))
      (ht : DoubleJones.Space.point k y ∈ T i b) :
      Reached attach S₀ S T ⟨.cork i k y⟩

/-- The set of points reached after finitely many attachment steps. -/
def grow (attach : (B ⊕ ℝ) → RawPoint B × RawPoint B)
    (S₀ : Set B)
    (S : (B ⊕ ℝ) → Set BernsteinTPDCorkscrew.Space)
    (T : (B ⊕ ℝ) → Bool → Set BernsteinTPDCorkscrew.Space) :
    Set (Condensed B attach) :=
  {x | Reached attach S₀ S T x}

variable {S₀ S₀' : Set B}
variable {S S' : (B ⊕ ℝ) → Set BernsteinTPDCorkscrew.Space}
variable {T T' : (B ⊕ ℝ) → Bool → Set BernsteinTPDCorkscrew.Space}

omit [TopologicalSpace B] in
/-- A set containing the base and corkscrew seeds and closed under the attachment steps contains
all reached points. -/
theorem grow_subset {U : Set (Condensed B attach)}
    (hb : ∀ b ∈ S₀, base attach b ∈ U)
    (hs : ∀ (i : B ⊕ ℝ) (k : ℤ) (y : Level),
      DoubleJones.Space.point k y ∈ S i → (⟨.cork i k y⟩ : Condensed B attach) ∈ U)
    (ht : ∀ (i : B ⊕ ℝ) (k : ℤ) (y : Level) (c : Bool),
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
`BernsteinTPDCorkscrew.Space`. -/
def endTail (b : Bool) : Set BernsteinTPDCorkscrew.Space :=
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinTPDCorkscrew.Space) ≠ .pos by intro h; cases h)
  if b then h.choose_spec.choose else h.choose

private theorem isOpen_endTail (b : Bool) : IsOpen (endTail b) := by
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinTPDCorkscrew.Space) ≠ .pos by intro h; cases h)
  cases b
  · exact h.choose_spec.choose_spec.1
  · exact h.choose_spec.choose_spec.2.1

private theorem disjoint_endTail : Disjoint (endTail false) (endTail true) := by
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinTPDCorkscrew.Space) ≠ .pos by intro h; cases h)
  exact h.choose_spec.choose_spec.2.2.2.2

private theorem tip_mem_endTail_iff (b c : Bool) : tip c ∈ endTail b ↔ c = b := by
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinTPDCorkscrew.Space) ≠ .pos by intro h; cases h)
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

/-! ### Local connectedness -/

/-- If `B` is locally connected, then `Condensed B attach` is locally connected. -/
instance [LocallyConnectedSpace B] : LocallyConnectedSpace (Condensed B attach) := by
  let _ : LocallyConnectedSpace BernsteinTPDCorkscrew.Space :=
    BernsteinTPDCorkscrew.locallyConnectedSpace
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
          BernsteinTPDCorkscrew.locallyConnectedSpace w _ hpre
      refine mem_of_superset hVnhds fun z hz ↦ ?_
      have hcw : C = connectedComponentIn O (copy attach i w) :=
        connectedComponentIn_eq (show copy attach i w ∈ connectedComponentIn O x from hw)
      rw [hcw]
      exact (hVc.image _ (continuous_copy i).continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_of_mem_nhds hVnhds)) (image_subset_iff.mpr hVO)
        (mem_image_of_mem _ hz)
  exact ⟨C, hC_open.mem_nhds (mem_connectedComponentIn hxO), isPreconnected_connectedComponentIn,
    (connectedComponentIn_subset O x).trans hOU⟩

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

/-! ### Closed bands and countable metacompactness -/

/-- The disjoint union of level `n` across all corkscrew copies. -/
def bandMap (attach : (B ⊕ ℝ) → RawPoint B × RawPoint B) (n : ℤ)
    (x : Σ _ : B ⊕ ℝ, Level) : Condensed B attach :=
  copy attach x.1 (gluing.chart n x.2)

/-- Each band is a closed embedded copy of the topological disjoint sum
`Σ _ : B ⊕ ℝ, Level`. -/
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
    · let K := gluing.chart n '' ((@Sigma.mk (B ⊕ ℝ) (fun _ ↦ Level) i) ⁻¹' C)
      let F := copy attach i ⁻¹' (bandMap attach n '' C)
      have hb : IsClosed K := (gluing.closedEmbedding_chart n).isClosedMap _
        (hC.preimage continuous_sigmaMk)
      have hbf : K ⊆ F := by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨⟨i, y⟩, hy, rfl⟩
      have hf : (F \ K).Finite := by
        apply (show ({DoubleJones.Space.neg, .pos} :
            Set BernsteinTPDCorkscrew.Space).Finite by simp).subset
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
          (countablyMetacompactSpace_sigma fun _ ↦
            BernsteinTPDCorkscrew.countablyMetacompactSpace_level)

/-- Failure of countable metacompactness passes from `B` to `Condensed B attach` via the closed
base embedding. -/
theorem not_countablyMetacompactSpace_of_not (hB : ¬CountablyMetacompactSpace B) :
    ¬CountablyMetacompactSpace (Condensed B attach) := fun _ ↦
  hB (isClosedEmbedding_base (attach := attach)).countablyMetacompactSpace

/-! ### Total path disconnectedness -/

/-- A set of ordinary corkscrew points containing at most one point per corkscrew copy is closed
in `Condensed B attach`. -/
private theorem isClosed_of_injOn_corkIndex {A : Set (Condensed B attach)}
    (hnoBase : ∀ b : B, base attach b ∉ A)
    (hinj : ∀ x ∈ A, ∀ y ∈ A, sector x = sector y → x = y) :
    IsClosed A := by
  refine isClosed_iff.mpr ⟨?_, fun i ↦ ?_⟩
  · have hpre : base attach ⁻¹' A = ∅ := by
      ext b
      simp [hnoBase b]
    rw [hpre]
    exact isClosed_empty
  · have hfin : (copy attach i ⁻¹' A).Finite := by
      by_cases hex : ∃ x ∈ A, sector x = some i
      · obtain ⟨x₀, hx₀A, hx₀s⟩ := hex
        cases hx₀raw : x₀.toRaw with
        | base b => exact (hnoBase b (by convert hx₀A; exact Condensed.ext hx₀raw.symm)).elim
        | cork i₀ k₀ y₀ =>
          have hi₀ : i₀ = i := by
            have : some i₀ = some i := by simpa [sector, hx₀raw] using hx₀s
            exact Option.some.inj this
          subst hi₀
          apply (show ({DoubleJones.Space.point k₀ y₀, DoubleJones.Space.neg, .pos} :
              Set BernsteinTPDCorkscrew.Space).Finite by simp).subset
          rintro (_ | _ | ⟨k, y⟩) hmem
          · simp
          · simp
          · have heq : (⟨.cork i₀ k y⟩ : Condensed B attach) = x₀ :=
              hinj _ hmem x₀ hx₀A (by simp [sector, copy, hx₀raw])
            have hraw := congrArg Condensed.toRaw heq
            rw [hx₀raw] at hraw
            cases hraw
            exact Or.inl rfl
      · push Not at hex
        apply (show ({DoubleJones.Space.neg, .pos} :
            Set BernsteinTPDCorkscrew.Space).Finite by simp).subset
        rintro (_ | _ | ⟨k, y⟩) hmem
        · simp
        · simp
        · exact (hex ⟨.cork i k y⟩ hmem rfl).elim
    exact hfin.isClosed

/-- Every compact subset of `Condensed B attach` meets only finitely many corkscrew copies. -/
private theorem finite_corkIndices_of_isCompact {K : Set (Condensed B attach)} (hK : IsCompact K) :
    {i : B ⊕ ℝ | ∃ x ∈ K, sector x = some i}.Finite := by
  by_contra hinf
  have hinf' : {i : B ⊕ ℝ | ∃ x ∈ K, sector x = some i}.Infinite := hinf
  let _ : Infinite {i : B ⊕ ℝ // ∃ x ∈ K, sector x = some i} := hinf'.to_subtype
  let emb : ℕ ↪ {i : B ⊕ ℝ // ∃ x ∈ K, sector x = some i} := Infinite.natEmbedding _
  let idx : ℕ → B ⊕ ℝ := fun n ↦ (emb n).val
  have hidx_inj : Function.Injective idx := Subtype.val_injective.comp emb.injective
  have hidx_mem (n : ℕ) : ∃ x ∈ K, sector x = some (idx n) := (emb n).property
  choose z hzK hzs using hidx_mem
  have hz_noBase (n : ℕ) (b : B) : base attach b ≠ z n := by
    intro h
    have hs := congrArg sector h
    rw [hzs n] at hs
    simp [sector, base] at hs
  have hz_inj : Function.Injective z := by
    intro m n h
    have hs := congrArg sector h
    rw [hzs m, hzs n] at hs
    exact hidx_inj (Option.some.inj hs)
  have hclosed_sub (S : Set (Condensed B attach)) (hS : S ⊆ range z) : IsClosed S := by
    refine isClosed_of_injOn_corkIndex ?_ ?_
    · intro b hb
      obtain ⟨n, hn⟩ := hS hb
      exact hz_noBase n b hn.symm
    · intro x hx y hy hsec
      obtain ⟨m, rfl⟩ := hS hx
      obtain ⟨n, rfl⟩ := hS hy
      rw [hzs m, hzs n] at hsec
      exact congrArg z (hidx_inj (Option.some.inj hsec))
  have hrange_comp : IsCompact (range z) :=
    hK.of_isClosed_subset (hclosed_sub _ Subset.rfl) (range_subset_iff.mpr hzK)
  have hcov : range z ⊆ ⋃ n : ℕ, (range z \ {z n})ᶜ := by
    intro w hw
    obtain ⟨n, rfl⟩ := hw
    exact mem_iUnion.mpr ⟨n, fun h ↦ h.2 rfl⟩
  obtain ⟨t, ht⟩ := hrange_comp.elim_finite_subcover (fun n : ℕ ↦ (range z \ {z n})ᶜ)
    (fun n ↦ (hclosed_sub _ sdiff_subset).isOpen_compl) hcov
  have hfin : (range z).Finite := by
    refine (t.finite_toSet.image z).subset ?_
    intro w hw
    obtain ⟨n, hn, hwn⟩ := mem_iUnion₂.mp (ht hw)
    refine ⟨n, hn, ?_⟩
    by_contra hne
    exact hwn ⟨hw, Ne.symm hne⟩
  exact infinite_range_of_injective hz_inj hfin

/-- A continuous path in `Condensed B attach` avoiding all attachment ends of its finitely many
visited corkscrews is constant whenever `B` is T₁ and totally path disconnected. -/
private theorem eq_of_continuous_avoiding_ends [T1Space B] [TotallyPathDisconnectedSpace B]
    {g : unitInterval → Condensed B attach} (hg : Continuous g)
    {F : Set (B ⊕ ℝ)} (hF : F.Finite)
    (hF_cov : ∀ u : unitInterval, ∀ i : B ⊕ ℝ, sector (g u) = some i → i ∈ F)
    (havoid : ∀ u : unitInterval,
      g u ∉ ⋃ j ∈ F, ({copy attach j .neg, copy attach j .pos} : Set (Condensed B attach))) :
    g 1 = g 0 := by
  classical
  cases h0 : (g 0).toRaw with
  | base b₀ =>
    let V : Set unitInterval := g ⁻¹' range (base attach)
    have hV_cl : IsClosed V := isClosedEmbedding_base.isClosed_range.preimage hg
    have hVc_eq : Vᶜ = g ⁻¹' (⋃ j ∈ F, range (copy attach j)) := by
      ext u
      constructor
      · intro hu
        cases huraw : (g u).toRaw with
        | base b => exact (hu ⟨b, Condensed.ext huraw.symm⟩).elim
        | cork j k y =>
          have hjF : j ∈ F := hF_cov u j (by simp [sector, huraw])
          exact mem_iUnion₂.mpr ⟨j, hjF, .point k y, Condensed.ext huraw.symm⟩
      · intro hu hbase
        obtain ⟨j, hjF, z, hz⟩ := mem_iUnion₂.mp hu
        cases z with
        | neg => exact havoid u (mem_iUnion₂.mpr ⟨j, hjF, Or.inl hz.symm⟩)
        | pos => exact havoid u (mem_iUnion₂.mpr ⟨j, hjF, Or.inr hz.symm⟩)
        | point k y =>
          obtain ⟨b, hb⟩ := hbase
          have := hb.trans hz.symm
          cases this
    have hV_op : IsOpen V := by
      rw [← isClosed_compl_iff, hVc_eq]
      exact (hF.isClosed_biUnion fun j _ ↦ (isClosedMap_copy j).isClosed_range).preimage hg
    have h0V : (0 : unitInterval) ∈ V := ⟨b₀, Condensed.ext h0.symm⟩
    have hV_univ : V = univ := IsClopen.eq_univ ⟨hV_cl, hV_op⟩ ⟨0, h0V⟩
    have hall : ∀ u : unitInterval, ∃ b : B, base attach b = g u := fun u ↦ by
      have : u ∈ V := hV_univ ▸ mem_univ u
      exact this
    choose δ hδ using hall
    have hδ_cont : Continuous δ := by
      rw [(isClosedEmbedding_base (attach := attach)).isInducing.continuous_iff]
      simpa only [Function.comp_def, hδ] using hg
    let p : Path (δ 0) (δ 1) :=
      { toFun := δ
        continuous_toFun := hδ_cont
        source' := rfl
        target' := rfl }
    have heq := TotallyPathDisconnectedSpace.eq_of_joined _ _ ⟨p⟩
    rw [← hδ 1, ← hδ 0, heq]
  | cork i₀ k₀ y₀ =>
    have hi₀F : i₀ ∈ F := hF_cov 0 i₀ (by simp [sector, h0])
    let V : Set unitInterval := g ⁻¹' range (copy attach i₀)
    have hV_cl : IsClosed V := (isClosedMap_copy i₀).isClosed_range.preimage hg
    have hVc_eq : Vᶜ = g ⁻¹' (range (base attach) ∪ ⋃ j ∈ F \ {i₀}, range (copy attach j)) := by
      ext u
      constructor
      · intro hu
        cases huraw : (g u).toRaw with
        | base b => exact Or.inl ⟨b, Condensed.ext huraw.symm⟩
        | cork j k y =>
          have hjF : j ∈ F := hF_cov u j (by simp [sector, huraw])
          have hji : j ≠ i₀ := by
            rintro rfl
            exact hu ⟨.point k y, Condensed.ext huraw.symm⟩
          exact Or.inr (mem_iUnion₂.mpr ⟨j, ⟨hjF, hji⟩, .point k y, Condensed.ext huraw.symm⟩)
      · rintro (⟨b, hb⟩ | hu) ⟨z, hz⟩
        · cases z with
          | neg => exact havoid u (mem_iUnion₂.mpr ⟨i₀, hi₀F, Or.inl hz.symm⟩)
          | pos => exact havoid u (mem_iUnion₂.mpr ⟨i₀, hi₀F, Or.inr hz.symm⟩)
          | point k y =>
            have := hb.trans hz.symm
            cases this
        · obtain ⟨j, ⟨hjF, hji⟩, w, hw⟩ := mem_iUnion₂.mp hu
          cases z with
          | neg => exact havoid u (mem_iUnion₂.mpr ⟨i₀, hi₀F, Or.inl hz.symm⟩)
          | pos => exact havoid u (mem_iUnion₂.mpr ⟨i₀, hi₀F, Or.inr hz.symm⟩)
          | point k y =>
            cases w with
            | neg => exact havoid u (mem_iUnion₂.mpr ⟨j, hjF, Or.inl hw.symm⟩)
            | pos => exact havoid u (mem_iUnion₂.mpr ⟨j, hjF, Or.inr hw.symm⟩)
            | point k' y' =>
              have := hw.trans hz.symm
              cases this
              exact hji rfl
    have hV_op : IsOpen V := by
      rw [← isClosed_compl_iff, hVc_eq]
      exact (isClosedEmbedding_base.isClosed_range.union
        (hF.sdiff.isClosed_biUnion fun j _ ↦ (isClosedMap_copy j).isClosed_range)).preimage hg
    have h0V : (0 : unitInterval) ∈ V := ⟨.point k₀ y₀, Condensed.ext h0.symm⟩
    have hV_univ : V = univ := IsClopen.eq_univ ⟨hV_cl, hV_op⟩ ⟨0, h0V⟩
    have hall (u : unitInterval) : ∃ z : BernsteinTPDCorkscrew.Space,
        copy attach i₀ z = g u ∧ z ≠ .neg ∧ z ≠ .pos := by
      have huV : u ∈ V := hV_univ ▸ mem_univ u
      obtain ⟨z, hz⟩ := huV
      refine ⟨z, hz, ?_, ?_⟩
      · rintro rfl; exact havoid u (mem_iUnion₂.mpr ⟨i₀, hi₀F, Or.inl hz.symm⟩)
      · rintro rfl; exact havoid u (mem_iUnion₂.mpr ⟨i₀, hi₀F, Or.inr hz.symm⟩)
    choose δ hδ hδneg hδpos using hall
    have hδ_cont : Continuous δ := by
      refine continuous_iff_isClosed.mpr fun Z hZ ↦ ?_
      have hpre : δ ⁻¹' Z = g ⁻¹' (copy attach i₀ '' Z) := by
        ext u
        constructor
        · intro hu; exact ⟨δ u, hu, hδ u⟩
        · rintro ⟨w, hwZ, hwu⟩
          cases w with
          | neg => exact (havoid u (mem_iUnion₂.mpr ⟨i₀, hi₀F, Or.inl hwu.symm⟩)).elim
          | pos => exact (havoid u (mem_iUnion₂.mpr ⟨i₀, hi₀F, Or.inr hwu.symm⟩)).elim
          | point k y =>
            cases hdu : δ u with
            | neg => exact (hδneg u hdu).elim
            | pos => exact (hδpos u hdu).elim
            | point k' y' =>
              have h1 := hδ u
              rw [hdu] at h1
              have h2 := h1.trans hwu.symm
              cases h2
              change δ u ∈ Z
              rw [hdu]
              exact hwZ
      rw [hpre]
      exact (isClosedMap_copy i₀ Z hZ).preimage hg
    let p : Path (δ 0) (δ 1) :=
      { toFun := δ
        continuous_toFun := hδ_cont
        source' := rfl
        target' := rfl }
    have heq := BernsteinTPDCorkscrew.totallyPathDisconnectedSpace.eq_of_joined _ _ ⟨p⟩
    rw [← hδ 1, ← hδ 0, heq]

/-- If `B` is T₁ and totally path disconnected, then `Condensed B attach` is totally path
disconnected. -/
instance [T1Space B] [TotallyPathDisconnectedSpace B] :
    TotallyPathDisconnectedSpace (Condensed B attach) := by
  classical
  refine ⟨fun x y ⟨γ⟩ ↦ ?_⟩
  let F : Set (B ⊕ ℝ) := {i : B ⊕ ℝ | ∃ z ∈ range γ, sector z = some i}
  have hF : F.Finite := finite_corkIndices_of_isCompact (isCompact_range γ.continuous)
  let E : Set (Condensed B attach) :=
    ⋃ j ∈ F, ({copy attach j .neg, copy attach j .pos} : Set (Condensed B attach))
  have hE_fin : E.Finite := hF.biUnion fun _ _ ↦ by simp
  have hE_cl : IsClosed E := hE_fin.isClosed
  by_cases hout : ∃ t₀ : unitInterval, γ t₀ ∉ E
  · obtain ⟨t₀, ht₀⟩ := hout
    let S : Set unitInterval := {t | γ t = γ t₀}
    have hS_cl : IsClosed S := isClosed_singleton.preimage γ.continuous
    have hS_op : IsOpen S := by
      rw [Metric.isOpen_iff]
      intro t ht
      have htn : γ t ∉ E := ht ▸ ht₀
      obtain ⟨ε, hε, hball⟩ :=
        Metric.isOpen_iff.mp (hE_cl.isOpen_compl.preimage γ.continuous) t htn
      refine ⟨ε, hε, fun s hs ↦ ?_⟩
      let seg (u : unitInterval) : unitInterval :=
        ⟨(1 - (u : ℝ)) * (t : ℝ) + (u : ℝ) * (s : ℝ),
          add_nonneg
            (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one u)) (unitInterval.nonneg t))
            (mul_nonneg (unitInterval.nonneg u) (unitInterval.nonneg s)),
          by nlinarith [unitInterval.nonneg u, unitInterval.le_one u,
            unitInterval.le_one t, unitInterval.le_one s]⟩
      have hseg_in (u : unitInterval) : seg u ∈ Metric.ball t ε := by
        change dist (seg u : ℝ) (t : ℝ) < ε
        have hs' : dist (s : ℝ) (t : ℝ) < ε := hs
        rw [Real.dist_eq] at hs' ⊢
        have hdiff : (seg u : ℝ) - (t : ℝ) = (u : ℝ) * ((s : ℝ) - (t : ℝ)) := by
          dsimp [seg]; ring
        rw [hdiff, abs_mul, abs_of_nonneg (unitInterval.nonneg u)]
        nlinarith [unitInterval.le_one u, abs_nonneg ((s : ℝ) - (t : ℝ))]
      have hseg_cont : Continuous seg :=
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)).subtype_mk _
      have heq := eq_of_continuous_avoiding_ends (γ.continuous.comp hseg_cont) hF
        (fun u i hi ↦ ⟨γ (seg u), mem_range_self (seg u), hi⟩)
        (fun u ↦ hball (hseg_in u))
      have h0 : seg 0 = t := Subtype.ext (by simp [seg])
      have h1 : seg 1 = s := Subtype.ext (by simp [seg])
      change γ s = γ t₀
      rw [← h1]
      exact heq.trans (by change γ (seg 0) = γ t₀; rw [h0]; exact ht)
    have huniv : S = univ := IsClopen.eq_univ ⟨hS_cl, hS_op⟩ ⟨t₀, rfl⟩
    have h0 : γ 0 = γ t₀ := show (0 : unitInterval) ∈ S by rw [huniv]; trivial
    have h1 : γ 1 = γ t₀ := show (1 : unitInterval) ∈ S by rw [huniv]; trivial
    rw [γ.source] at h0
    rw [γ.target] at h1
    exact h0.trans h1.symm
  · push Not at hout
    let S : Set unitInterval := {t | γ t = γ 0}
    have hS_cl : IsClosed S := isClosed_singleton.preimage γ.continuous
    have hSc_eq : Sᶜ = ⋃ e ∈ E \ {γ 0}, {t : unitInterval | γ t = e} := by
      ext t
      constructor
      · intro ht
        exact mem_iUnion₂.mpr ⟨γ t, ⟨hout t, ht⟩, rfl⟩
      · intro ht h0
        obtain ⟨e, ⟨-, hne⟩, he⟩ := mem_iUnion₂.mp ht
        exact hne (he.symm.trans h0)
    have hS_op : IsOpen S := by
      rw [← isClosed_compl_iff, hSc_eq]
      exact hE_fin.sdiff.isClosed_biUnion fun _ _ ↦ isClosed_singleton.preimage γ.continuous
    have huniv : S = univ := IsClopen.eq_univ ⟨hS_cl, hS_op⟩ ⟨0, rfl⟩
    have h1 : γ 1 = γ 0 := show (1 : unitInterval) ∈ S by rw [huniv]; trivial
    rw [γ.source, γ.target] at h1
    exact h1.symm

end Generic

end HewittTPDCondensation

/-- The Hewitt TPD base condensation over a topological space `B`, attaching a `(B ⊕ ℝ)`-indexed
family of Bernstein TPD corkscrews so that every ordered pair of points is joined by the two ideal
ends of some corkscrew copy. -/
abbrev HewittTPDCondensation (B : Type) : Type :=
  HewittTPDCondensation.Condensed B (HewittTPDCondensation.pairs B)

namespace HewittTPDCondensation

variable {B : Type} [TopologicalSpace B]

omit [TopologicalSpace B] in
/-- `HewittTPDCondensation B` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton (HewittTPDCondensation B) :=
  not_subsingleton_iff_nontrivial.mpr inferInstance

/-- `HewittTPDCondensation B` is T₁ when `B` is T₁. -/
theorem t1Space [T1Space B] : T1Space (HewittTPDCondensation B) := inferInstance

/-- `HewittTPDCondensation B` is regular when `B` is regular. -/
theorem regularSpace [RegularSpace B] : RegularSpace (HewittTPDCondensation B) := inferInstance

/-- `HewittTPDCondensation B` is Hausdorff when `B` is T₁ and regular. -/
theorem t2Space [T1Space B] [RegularSpace B] : T2Space (HewittTPDCondensation B) := inferInstance

/-- Every continuous real-valued function on `HewittTPDCondensation B` is constant: any two points
are the images of the two ideal ends of some corkscrew copy. -/
instance stronglyConnectedSpace : StronglyConnectedSpace (HewittTPDCondensation B) := by
  refine ⟨fun f x y ↦ ?_⟩
  let i := (pairs B).symm (x.toRaw, y.toRaw)
  have h := BernsteinTPDCorkscrew.ideal_values_eq
    (f.comp ⟨copy (pairs B) i, continuous_copy i⟩)
  change f (copy (pairs B) i .neg) = f (copy (pairs B) i .pos) at h
  simpa [i, copy] using h.symm

/-- `HewittTPDCondensation B` is locally connected when `B` is locally connected. -/
theorem locallyConnectedSpace [LocallyConnectedSpace B] :
    LocallyConnectedSpace (HewittTPDCondensation B) := inferInstance

/-- `HewittTPDCondensation B` is totally path disconnected when `B` is T₁ and totally path
disconnected. -/
theorem totallyPathDisconnectedSpace [T1Space B] [TotallyPathDisconnectedSpace B] :
    TotallyPathDisconnectedSpace (HewittTPDCondensation B) := inferInstance

/-- `HewittTPDCondensation B` is countably metacompact when `B` is countably metacompact. -/
theorem countablyMetacompactSpace [CountablyMetacompactSpace B] :
    CountablyMetacompactSpace (HewittTPDCondensation B) :=
  countablyMetacompactSpace_condensed

end HewittTPDCondensation

end TopologyByExample
