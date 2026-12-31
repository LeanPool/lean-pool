/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import LeanPool.Dart.RingMetaProperty
public import LeanPool.Dart.Proofs.Framework.RingRelation
public import LeanPool.Dart.Proofs.Matrix.Morita
public import LeanPool.Dart.Proofs.Matrix.CornerMorita
public import LeanPool.Dart.Proofs.Polynomial.PolynomialPowerSeriesOpposite

/-!
# DaRT ring relations versus metaproperties

For each DaRT relation type (`DartLean/Slop/Framework/RingRelation.lean`) that matches a
    metaproperty, this
file proves

* a **forward lemma** `X.left_of_MP_k`: if `P` has `MP_k` and `A X B` then `P.left B → P.left A`;
* **congruence** `X.congr` (the relation is invariant under ring isomorphisms of both sides), hence
  **`X.ulift`**: `X A B → X (ULift.{w} A) (ULift.{w} B)`;
* **opposite** `X.op`: `X A B → X Aᵐᵒᵖ Bᵐᵒᵖ`;
* **universe-polymorphic refutations** `X.not_MP_k` / `X.not_MP_k_right`: from a relation between
  two rings `A B : Type v` (typically `v = 0`) and the witness facts about `ULift.{w} A`,
  `ULift.{w} B`, conclude `¬ MP_k.{max v w} P`; with `v := 0` the conclusion is `¬ MP_k.{w} P`.

Pairs covered: `(MP1, MoritaEqTo)`, `(MP2, MatrixRingOf)`, `(MP3, SubringOf)`, `(MP4, ImageOf)`,
`(MP7, CornerOf)`, `(MP8, FullCornerOf)`, `(MP9, LocalizationOf)`, `(MP12, PolynomialRingOf)`,
`(MP14, PowerSeriesOf)`, `(MP10, CenterOf)`.

`MoritaEqTo.ulift` / `MoritaEqTo.op` go through Morita I
    (`Morita.exists_fullIdempotent_corner_equiv`)
and Morita II (`Corner.corner_isMoritaEquivalent`): `B ≅ e Mₙ(A) e` with `e` full, and full corners
of matrix rings transport along any ring isomorphism.
-/

@[expose] public section

universe u v w

namespace DartLean

open Polynomial PowerSeries

/-! ## Generic helpers -/

namespace RingProperty

/-- At a fixed universe, `ULift.{0}` is invisible to a ring property. -/
theorem left_ulift_zero_iff {P : RingProperty.{v}} {R : Type v} [Ring R] :
    P.left (ULift.{0} R) ↔ P.left R :=
  ⟨P.well_defined ULift.ringEquiv, P.well_defined ULift.ringEquiv.symm⟩

/-- At a fixed universe, `ULift.{0}` is invisible to a ring property (right-handed version). -/
theorem right_ulift_zero_iff {P : RingProperty.{v}} {R : Type v} [Ring R] :
    P.right (ULift.{0} R) ↔ P.right R :=
  ⟨P.well_defined (RingEquiv.op ULift.ringEquiv), P.well_defined (RingEquiv.op
    ULift.ringEquiv).symm⟩

end RingProperty

namespace RingRelationMeta

variable {R S : Type*} [Ring R] [Ring S]

/-- Transport of a corner along a ring isomorphism. -/
def cornerCongr (φ : R ≃+* S) {e : R} (he : IsIdempotentElem e) :
    he.Corner ≃+* (he.map φ).Corner where
  toFun x := ⟨φ x.val, by
    obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff he).mp x.property
    exact (Subsemigroup.mem_corner_iff (he.map φ)).mpr
      ⟨by rw [← map_mul, h1], by rw [← map_mul, h2]⟩⟩
  invFun y := ⟨φ.symm y.val, by
    obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff (he.map φ)).mp y.property
    refine (Subsemigroup.mem_corner_iff he).mpr ⟨?_, ?_⟩
    · apply φ.injective; rw [map_mul, φ.apply_symm_apply, h1]
    · apply φ.injective; rw [map_mul, φ.apply_symm_apply, h2]⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.val)
  right_inv y := Subtype.ext (φ.apply_symm_apply y.val)
  map_mul' x y := Subtype.ext (map_mul φ x.val y.val)
  map_add' x y := Subtype.ext (map_add φ x.val y.val)

theorem idemOp {e : R} (he : IsIdempotentElem e) : IsIdempotentElem (MulOpposite.op e) := by
  change MulOpposite.op e * MulOpposite.op e = MulOpposite.op e
  rw [← MulOpposite.op_mul, he.eq]

/-- The opposite of a corner is the corner of the opposite. -/
def cornerOp {e : R} (he : IsIdempotentElem e) : he.Cornerᵐᵒᵖ ≃+* (idemOp he).Corner where
  toFun x := ⟨MulOpposite.op (MulOpposite.unop x).val, by
    obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff he).mp (MulOpposite.unop x).property
    refine (Subsemigroup.mem_corner_iff (idemOp he)).mpr ⟨?_, ?_⟩
    · apply MulOpposite.unop_injective; simpa using h2
    · apply MulOpposite.unop_injective; simpa using h1⟩
  invFun y := MulOpposite.op ⟨MulOpposite.unop y.val, by
    obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff (idemOp he)).mp y.property
    refine (Subsemigroup.mem_corner_iff he).mpr ⟨?_, ?_⟩
    · simpa using congrArg MulOpposite.unop h2
    · simpa using congrArg MulOpposite.unop h1⟩
  left_inv x := rfl
  right_inv y := rfl
  map_mul' x y := rfl
  map_add' x y := rfl

/-- Fullness of an idempotent transports along a ring isomorphism. -/
theorem span_map_eq_top (φ : R ≃+* S) {e : R}
    (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤) :
    TwoSidedIdeal.span ({φ e} : Set S) = ⊤ := by
  have hle : TwoSidedIdeal.span ({e} : Set R) ≤
      TwoSidedIdeal.comap φ (TwoSidedIdeal.span ({φ e} : Set S)) := by
    rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      TwoSidedIdeal.mem_comap]
    exact TwoSidedIdeal.subset_span rfl
  rw [hfull] at hle
  rw [eq_top_iff]
  intro x _
  have := hle (show φ.symm x ∈ (⊤ : TwoSidedIdeal R) from trivial)
  rwa [TwoSidedIdeal.mem_comap, φ.apply_symm_apply] at this

/-- Fullness of an idempotent passes to the opposite ring. -/
theorem span_op_eq_top {e : R} (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤) :
    TwoSidedIdeal.span ({MulOpposite.op e} : Set Rᵐᵒᵖ) = ⊤ := by
  obtain ⟨n, a, b, hab⟩ := Corner.exists_sum_mul_mul_eq_one hfull
  rw [eq_top_iff]
  intro x _
  have h1 : (1 : Rᵐᵒᵖ) ∈ TwoSidedIdeal.span ({MulOpposite.op e} : Set Rᵐᵒᵖ) := by
    have : (1 : Rᵐᵒᵖ) = ∑ i, MulOpposite.op (b i) * MulOpposite.op e * MulOpposite.op (a i) := by
      apply MulOpposite.unop_injective
      simp [← hab, mul_assoc]
    rw [this]
    refine sum_mem fun i _ => ?_
    exact TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl))
  simpa using TwoSidedIdeal.mul_mem_left _ x _ h1

/-- `PowerSeries.map` along a ring isomorphism, as a ring isomorphism. -/
noncomputable def powerSeriesMapEquiv (φ : R ≃+* S) : R⟦X⟧ ≃+* S⟦X⟧ :=
  { PowerSeries.map φ.toRingHom with
    invFun := PowerSeries.map φ.symm.toRingHom
    left_inv := fun p => by ext n; simp
    right_inv := fun p => by ext n; simp }

/-- Morita II + `Rᵐᵒᵖ`-free matrix step: a full corner of `Mₙ(A)` (`n > 0`) is Morita
equivalent to `A`. -/
theorem moritaEqTo_of_fullCorner {A B : Type u} [Ring A] [Ring B] {n : ℕ} (hn : 0 < n)
    {e : Matrix (Fin n) (Fin n) A} (he : IsIdempotentElem e)
    (hfull : TwoSidedIdeal.span ({e} : Set (Matrix (Fin n) (Fin n) A)) = ⊤)
    (φ : B ≃+* he.Corner) : MoritaEqTo A B := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact IsMoritaEquivalent.trans ℤ (IsMoritaEquivalent.matrix A ℤ (ι := Fin n))
    (IsMoritaEquivalent.trans ℤ (Corner.corner_isMoritaEquivalent he hfull)
      (IsMoritaEquivalent.of_algEquiv ℤ φ.symm.toIntAlgEquiv))

end RingRelationMeta

open RingRelationMeta

/-! ## `SubringOf` / `MP3` -/

namespace SubringOf

theorem congr {A A' : Type*} {B B' : Type*} [Ring A] [Ring A'] [Ring B] [Ring B']
    (h : SubringOf A B) (φA : A ≃+* A') (φB : B ≃+* B') : SubringOf A' B' := by
  obtain ⟨f, hf⟩ := h
  exact ⟨(φB.toRingHom.comp f).comp φA.symm.toRingHom,
    φB.injective.comp (hf.comp φA.symm.injective)⟩

theorem ulift {A B : Type v} [Ring A] [Ring B] (h : SubringOf A B) :
    SubringOf (ULift.{w} A) (ULift.{w} B) :=
  h.congr ULift.ringEquiv.symm ULift.ringEquiv.symm

theorem op {A B : Type*} [Ring A] [Ring B] (h : SubringOf A B) : SubringOf Aᵐᵒᵖ Bᵐᵒᵖ := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.op, MulOpposite.op_injective.comp (hf.comp MulOpposite.unop_injective)⟩

theorem left_of_MP3 {P : RingProperty.{u}} (hP : MP3.{u} P) {A B : Type u} [Ring A] [Ring B]
    (h : SubringOf A B) (hB : P.left B) : P.left A := by
  obtain ⟨f, hf⟩ := h
  exact P.well_defined (RingEquiv.ofBijective f.rangeRestrict
    ⟨fun x y hxy => hf (congrArg Subtype.val hxy), f.rangeRestrict_surjective⟩).symm
    (hP f.range hB)

theorem not_MP3 {P : RingProperty.{max v w}} {A B : Type v} [Ring A] [Ring B]
    (h : SubringOf A B) (hB : P.left (ULift.{w} B)) (hA : ¬ P.left (ULift.{w} A)) :
    ¬ MP3.{max v w} P :=
  fun hP => hA (h.ulift.left_of_MP3 hP hB)

theorem not_MP3_right {P : RingProperty.{max v w}} {A B : Type v} [Ring A] [Ring B]
    (h : SubringOf A B) (hB : P.right (ULift.{w} B)) (hA : ¬ P.right (ULift.{w} A)) :
    ¬ MP3.{max v w} P :=
  fun hP => hA (h.ulift.op.left_of_MP3 hP hB)

end SubringOf

/-! ## `ImageOf` / `MP4` -/

namespace ImageOf

theorem congr {A A' : Type*} {B B' : Type*} [Ring A] [Ring A'] [Ring B] [Ring B']
    (h : ImageOf A B) (φA : A ≃+* A') (φB : B ≃+* B') : ImageOf A' B' := by
  obtain ⟨f, hf⟩ := h
  exact ⟨(φA.toRingHom.comp f).comp φB.symm.toRingHom,
    φA.surjective.comp (hf.comp φB.symm.surjective)⟩

theorem ulift {A B : Type v} [Ring A] [Ring B] (h : ImageOf A B) :
    ImageOf (ULift.{w} A) (ULift.{w} B) :=
  h.congr ULift.ringEquiv.symm ULift.ringEquiv.symm

theorem op {A B : Type*} [Ring A] [Ring B] (h : ImageOf A B) : ImageOf Aᵐᵒᵖ Bᵐᵒᵖ := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.op, fun y => ⟨MulOpposite.op (hf (MulOpposite.unop y)).choose,
    MulOpposite.unop_injective (hf (MulOpposite.unop y)).choose_spec⟩⟩

theorem left_of_MP4 {P : RingProperty.{u}} (hP : MP4.{u} P) {A B : Type u} [Ring A] [Ring B]
    [Nontrivial A] (h : ImageOf A B) (hB : P.left B) : P.left A := by
  obtain ⟨f, hf⟩ := h
  have hI : TwoSidedIdeal.ker f ≠ ⊤ := by
    intro htop
    have : (1 : B) ∈ TwoSidedIdeal.ker f := htop ▸ trivial
    rw [TwoSidedIdeal.mem_ker, map_one] at this
    exact one_ne_zero this
  have key := hP (TwoSidedIdeal.ker f) hI hB
  have hc : (TwoSidedIdeal.ker f).ringCon = RingCon.ker f := by
    ext x y
    rw [TwoSidedIdeal.ker_ringCon, RingCon.ker_apply]
  rw [hc] at key
  exact P.well_defined (RingCon.quotientKerEquivOfSurjective f hf) key

theorem not_MP4 {P : RingProperty.{max v w}} {A B : Type v} [Ring A] [Ring B] [Nontrivial A]
    (h : ImageOf A B) (hB : P.left (ULift.{w} B)) (hA : ¬ P.left (ULift.{w} A)) :
    ¬ MP4.{max v w} P :=
  fun hP => hA (h.ulift.left_of_MP4 hP hB)

theorem not_MP4_right {P : RingProperty.{max v w}} {A B : Type v} [Ring A] [Ring B]
    [Nontrivial A] (h : ImageOf A B) (hB : P.right (ULift.{w} B))
    (hA : ¬ P.right (ULift.{w} A)) : ¬ MP4.{max v w} P :=
  fun hP => hA (h.ulift.op.left_of_MP4 hP hB)

end ImageOf

/-! ## `MoritaEqTo` / `MP1` -/

namespace MoritaEqTo

theorem symm {A B : Type u} [Ring A] [Ring B] (h : MoritaEqTo A B) : MoritaEqTo B A :=
  IsMoritaEquivalent.symm (R := ℤ) h

theorem congr {A A' B B' : Type u} [Ring A] [Ring A'] [Ring B] [Ring B']
    (h : MoritaEqTo A B) (φA : A ≃+* A') (φB : B ≃+* B') : MoritaEqTo A' B' :=
  IsMoritaEquivalent.trans ℤ
    (IsMoritaEquivalent.trans ℤ (IsMoritaEquivalent.of_algEquiv ℤ φA.symm.toIntAlgEquiv) h)
    (IsMoritaEquivalent.of_algEquiv ℤ φB.toIntAlgEquiv)

theorem ulift {A B : Type v} [Ring A] [Ring B] (h : MoritaEqTo A B) :
    MoritaEqTo (ULift.{w} A) (ULift.{w} B) := by
  obtain ⟨n, e, he, hn, hfull, ⟨φ⟩⟩ := Morita.exists_fullIdempotent_corner_equiv h
  let ψ : Matrix (Fin n) (Fin n) A ≃+* Matrix (Fin n) (Fin n) (ULift.{w} A) :=
    (ULift.ringEquiv.symm : A ≃+* ULift.{w} A).mapMatrix
  exact moritaEqTo_of_fullCorner hn (he.map ψ) (span_map_eq_top ψ hfull)
    ((ULift.ringEquiv.trans φ).trans (cornerCongr ψ he))

theorem op {A B : Type u} [Ring A] [Ring B] (h : MoritaEqTo A B) : MoritaEqTo Aᵐᵒᵖ Bᵐᵒᵖ := by
  obtain ⟨n, e, he, hn, hfull, ⟨φ⟩⟩ := Morita.exists_fullIdempotent_corner_equiv h
  let ψ : (Matrix (Fin n) (Fin n) A)ᵐᵒᵖ ≃+* Matrix (Fin n) (Fin n) Aᵐᵒᵖ :=
    RingEquiv.mopMatrix.symm
  exact moritaEqTo_of_fullCorner hn ((idemOp he).map ψ)
    (span_map_eq_top ψ (span_op_eq_top hfull))
    (((RingEquiv.op φ).trans (cornerOp he)).trans (cornerCongr ψ (idemOp he)))

theorem left_of_MP1 {P : RingProperty.{u}} (hP : MP1.{u} P) {A B : Type u} [Ring A] [Ring B]
    (h : MoritaEqTo A B) (hB : P.left B) : P.left A :=
  hP h.symm hB

theorem not_MP1 {P : RingProperty.{max v w}} {A B : Type v} [Ring A] [Ring B]
    (h : MoritaEqTo A B) (hB : P.left (ULift.{w} B)) (hA : ¬ P.left (ULift.{w} A)) :
    ¬ MP1.{max v w} P :=
  fun hP => hA (h.ulift.left_of_MP1 hP hB)

theorem not_MP1_right {P : RingProperty.{max v w}} {A B : Type v} [Ring A] [Ring B]
    (h : MoritaEqTo A B) (hB : P.right (ULift.{w} B)) (hA : ¬ P.right (ULift.{w} A)) :
    ¬ MP1.{max v w} P :=
  fun hP => hA (h.ulift.op.left_of_MP1 hP hB)

end MoritaEqTo

/-! ## `MatrixRingOf` / `MP2` -/

namespace MatrixRingOf

theorem congr {A A' : Type*} {B B' : Type*} [Ring A] [Ring A'] [Ring B] [Ring B']
    (h : MatrixRingOf A B) (φA : A ≃+* A') (φB : B ≃+* B') : MatrixRingOf A' B' := by
  obtain ⟨n, hn, ⟨φ⟩⟩ := h
  exact ⟨n, hn, ⟨(φA.symm.trans φ).trans φB.mapMatrix⟩⟩

theorem ulift {A B : Type v} [Ring A] [Ring B] (h : MatrixRingOf A B) :
    MatrixRingOf (ULift.{w} A) (ULift.{w} B) :=
  h.congr ULift.ringEquiv.symm ULift.ringEquiv.symm

theorem op {A B : Type*} [Ring A] [Ring B] (h : MatrixRingOf A B) :
    MatrixRingOf Aᵐᵒᵖ Bᵐᵒᵖ := by
  obtain ⟨n, hn, ⟨φ⟩⟩ := h
  exact ⟨n, hn, ⟨(RingEquiv.op φ).trans RingEquiv.mopMatrix.symm⟩⟩

theorem left_of_MP2 {P : RingProperty.{u}} (hP : MP2.{u} P) {A B : Type u} [Ring A] [Ring B]
    (h : MatrixRingOf A B) (hB : P.left B) : P.left A := by
  obtain ⟨n, hn, ⟨φ⟩⟩ := h
  exact P.well_defined φ.symm (hP n hn hB)

theorem not_MP2 {P : RingProperty.{max v w}} {A B : Type v} [Ring A] [Ring B]
    (h : MatrixRingOf A B) (hB : P.left (ULift.{w} B)) (hA : ¬ P.left (ULift.{w} A)) :
    ¬ MP2.{max v w} P :=
  fun hP => hA (h.ulift.left_of_MP2 hP hB)

theorem not_MP2_right {P : RingProperty.{max v w}} {A B : Type v} [Ring A] [Ring B]
    (h : MatrixRingOf A B) (hB : P.right (ULift.{w} B)) (hA : ¬ P.right (ULift.{w} A)) :
    ¬ MP2.{max v w} P :=
  fun hP => hA (h.ulift.op.left_of_MP2 hP hB)

end MatrixRingOf

/-! ## `CornerOf` / `MP7` -/

namespace CornerOf

theorem congr {A A' : Type*} {B B' : Type*} [Ring A] [Ring A'] [Ring B] [Ring B']
    (h : CornerOf A B) (φA : A ≃+* A') (φB : B ≃+* B') : CornerOf A' B' := by
  obtain ⟨e, he, ⟨φ⟩⟩ := h
  exact ⟨φB e, he.map φB, ⟨(φA.symm.trans φ).trans (cornerCongr φB he)⟩⟩

theorem ulift {A B : Type v} [Ring A] [Ring B] (h : CornerOf A B) :
    CornerOf (ULift.{w} A) (ULift.{w} B) :=
  h.congr ULift.ringEquiv.symm ULift.ringEquiv.symm

theorem op {A B : Type*} [Ring A] [Ring B] (h : CornerOf A B) : CornerOf Aᵐᵒᵖ Bᵐᵒᵖ := by
  obtain ⟨e, he, ⟨φ⟩⟩ := h
  exact ⟨_, _, ⟨(RingEquiv.op φ).trans (cornerOp he)⟩⟩

theorem left_of_MP7 {P : RingProperty.{u}} (hP : MP7.{u} P) {A B : Type u} [Ring A] [Ring B]
    (h : CornerOf A B) (hB : P.left B) : P.left A := by
  obtain ⟨e, he, ⟨φ⟩⟩ := h
  exact P.well_defined φ.symm (hP he hB)

theorem not_MP7 {P : RingProperty.{max v w}} {A B : Type v} [Ring A] [Ring B]
    (h : CornerOf A B) (hB : P.left (ULift.{w} B)) (hA : ¬ P.left (ULift.{w} A)) :
    ¬ MP7.{max v w} P :=
  fun hP => hA (h.ulift.left_of_MP7 hP hB)

theorem not_MP7_right {P : RingProperty.{max v w}} {A B : Type v} [Ring A] [Ring B]
    (h : CornerOf A B) (hB : P.right (ULift.{w} B)) (hA : ¬ P.right (ULift.{w} A)) :
    ¬ MP7.{max v w} P :=
  fun hP => hA (h.ulift.op.left_of_MP7 hP hB)

end CornerOf

/-! ## `FullCornerOf` / `MP8` -/

namespace FullCornerOf

theorem cornerOf {A B : Type*} [Ring A] [Ring B] (h : FullCornerOf A B) : CornerOf A B := by
  obtain ⟨e, he, -, hφ⟩ := h
  exact ⟨e, he, hφ⟩

theorem congr {A A' : Type*} {B B' : Type*} [Ring A] [Ring A'] [Ring B] [Ring B']
    (h : FullCornerOf A B) (φA : A ≃+* A') (φB : B ≃+* B') : FullCornerOf A' B' := by
  obtain ⟨e, he, hfull, ⟨φ⟩⟩ := h
  exact ⟨φB e, he.map φB, span_map_eq_top φB hfull,
    ⟨(φA.symm.trans φ).trans (cornerCongr φB he)⟩⟩

theorem ulift {A B : Type v} [Ring A] [Ring B] (h : FullCornerOf A B) :
    FullCornerOf (ULift.{w} A) (ULift.{w} B) :=
  h.congr ULift.ringEquiv.symm ULift.ringEquiv.symm

theorem op {A B : Type*} [Ring A] [Ring B] (h : FullCornerOf A B) :
    FullCornerOf Aᵐᵒᵖ Bᵐᵒᵖ := by
  obtain ⟨e, he, hfull, ⟨φ⟩⟩ := h
  exact ⟨_, _, span_op_eq_top hfull, ⟨(RingEquiv.op φ).trans (cornerOp he)⟩⟩

/-- A full corner is Morita equivalent to the ambient ring (Morita II). -/
theorem moritaEqTo {A B : Type u} [Ring A] [Ring B] (h : FullCornerOf A B) : MoritaEqTo A B := by
  obtain ⟨e, he, hfull, ⟨φ⟩⟩ := h
  exact MoritaEqTo.symm (IsMoritaEquivalent.trans ℤ (Corner.corner_isMoritaEquivalent he hfull)
    (IsMoritaEquivalent.of_algEquiv ℤ φ.symm.toIntAlgEquiv))

theorem left_of_MP8 {P : RingProperty.{u}} (hP : MP8.{u} P) {A B : Type u} [Ring A] [Ring B]
    (h : FullCornerOf A B) (hB : P.left B) : P.left A := by
  obtain ⟨e, he, hfull, ⟨φ⟩⟩ := h
  exact P.well_defined φ.symm (hP he hfull hB)

theorem not_MP8 {P : RingProperty.{max v w}} {A B : Type v} [Ring A] [Ring B]
    (h : FullCornerOf A B) (hB : P.left (ULift.{w} B)) (hA : ¬ P.left (ULift.{w} A)) :
    ¬ MP8.{max v w} P :=
  fun hP => hA (h.ulift.left_of_MP8 hP hB)

theorem not_MP8_right {P : RingProperty.{max v w}} {A B : Type v} [Ring A] [Ring B]
    (h : FullCornerOf A B) (hB : P.right (ULift.{w} B)) (hA : ¬ P.right (ULift.{w} A)) :
    ¬ MP8.{max v w} P :=
  fun hP => hA (h.ulift.op.left_of_MP8 hP hB)

end FullCornerOf

/-! ## `LocalizationOf` / `MP9` -/

namespace LocalizationOf

theorem congr {A A' : Type*} {B B' : Type*} [Ring A] [Ring A'] [CommRing B] [CommRing B']
    (h : LocalizationOf A B) (φA : A ≃+* A') (φB : B ≃+* B') : LocalizationOf A' B' := by
  obtain ⟨S, ⟨φ⟩⟩ := h
  exact ⟨S.map φB.toMonoidHom, ⟨(φA.symm.trans φ).trans
    (IsLocalization.ringEquivOfRingEquiv (M := S) (Localization S)
      (Localization (S.map φB.toMonoidHom)) φB rfl)⟩⟩

theorem ulift {A B : Type v} [Ring A] [CommRing B] (h : LocalizationOf A B) :
    LocalizationOf (ULift.{w} A) (ULift.{w} B) :=
  h.congr ULift.ringEquiv.symm ULift.ringEquiv.symm

theorem op {A B : Type*} [Ring A] [CommRing B] (h : LocalizationOf A B) :
    LocalizationOf Aᵐᵒᵖ Bᵐᵒᵖ := by
  obtain ⟨S, ⟨φ⟩⟩ := h
  have : IsMulCommutative A :=
    φ.symm.toMulEquiv.surjective.isMulCommutative
  let : CommRing A := IsMulCommutative.instCommRing
  exact LocalizationOf.congr ⟨S, ⟨φ⟩⟩ (RingEquiv.toOpposite A) (RingEquiv.toOpposite B)

theorem left_of_MP9 {P : RingProperty.{u}} (hP : MP9.{u} P) {A B : Type u} [Ring A]
    [CommRing B] [Nontrivial A] (h : LocalizationOf A B) (hB : P.left B) : P.left A := by
  obtain ⟨S, ⟨φ⟩⟩ := h
  have : Nontrivial (Localization S) := φ.injective.nontrivial
  exact P.well_defined φ.symm (hP S hB)

theorem not_MP9 {P : RingProperty.{max v w}} {A B : Type v} [Ring A] [CommRing B]
    [Nontrivial A] (h : LocalizationOf A B) (hB : P.left (ULift.{w} B))
    (hA : ¬ P.left (ULift.{w} A)) : ¬ MP9.{max v w} P :=
  fun hP => hA (h.ulift.left_of_MP9 hP hB)

theorem not_MP9_right {P : RingProperty.{max v w}} {A B : Type v} [Ring A] [CommRing B]
    [Nontrivial A] (h : LocalizationOf A B) (hB : P.right (ULift.{w} B))
    (hA : ¬ P.right (ULift.{w} A)) : ¬ MP9.{max v w} P :=
  fun hP => hA (h.ulift.op.left_of_MP9 hP hB)

end LocalizationOf

/-! ## `PolynomialRingOf` / `MP12` -/

namespace PolynomialRingOf

theorem congr {A A' : Type*} {B B' : Type*} [Ring A] [Ring A'] [Ring B] [Ring B']
    (h : PolynomialRingOf A B) (φA : A ≃+* A') (φB : B ≃+* B') : PolynomialRingOf A' B' := by
  obtain ⟨φ⟩ := h
  exact ⟨(φA.symm.trans φ).trans (Polynomial.mapEquiv φB)⟩

theorem ulift {A B : Type v} [Ring A] [Ring B] (h : PolynomialRingOf A B) :
    PolynomialRingOf (ULift.{w} A) (ULift.{w} B) :=
  h.congr ULift.ringEquiv.symm ULift.ringEquiv.symm

theorem op {A B : Type*} [Ring A] [Ring B] (h : PolynomialRingOf A B) :
    PolynomialRingOf Aᵐᵒᵖ Bᵐᵒᵖ := by
  obtain ⟨φ⟩ := h
  exact ⟨(RingEquiv.op φ).trans (Polynomial.opRingEquiv B)⟩

theorem left_of_MP12 {P : RingProperty.{u}} (hP : MP12.{u} P) {A B : Type u} [Ring A]
    [Ring B] (h : PolynomialRingOf A B) (hB : P.left B) : P.left A := by
  obtain ⟨φ⟩ := h
  exact P.well_defined φ.symm (hP hB)

theorem not_MP12 {P : RingProperty.{max v w}} {A B : Type v} [Ring A] [Ring B]
    (h : PolynomialRingOf A B) (hB : P.left (ULift.{w} B)) (hA : ¬ P.left (ULift.{w} A)) :
    ¬ MP12.{max v w} P :=
  fun hP => hA (h.ulift.left_of_MP12 hP hB)

theorem not_MP12_right {P : RingProperty.{max v w}} {A B : Type v} [Ring A] [Ring B]
    (h : PolynomialRingOf A B) (hB : P.right (ULift.{w} B)) (hA : ¬ P.right (ULift.{w} A)) :
    ¬ MP12.{max v w} P :=
  fun hP => hA (h.ulift.op.left_of_MP12 hP hB)

end PolynomialRingOf

/-! ## `PowerSeriesOf` / `MP14` -/

namespace PowerSeriesOf

theorem congr {A A' : Type*} {B B' : Type*} [Ring A] [Ring A'] [Ring B] [Ring B']
    (h : PowerSeriesOf A B) (φA : A ≃+* A') (φB : B ≃+* B') : PowerSeriesOf A' B' := by
  obtain ⟨φ⟩ := h
  exact ⟨(φA.symm.trans φ).trans (powerSeriesMapEquiv φB)⟩

theorem ulift {A B : Type v} [Ring A] [Ring B] (h : PowerSeriesOf A B) :
    PowerSeriesOf (ULift.{w} A) (ULift.{w} B) :=
  h.congr ULift.ringEquiv.symm ULift.ringEquiv.symm

theorem op {A B : Type*} [Ring A] [Ring B] (h : PowerSeriesOf A B) :
    PowerSeriesOf Aᵐᵒᵖ Bᵐᵒᵖ := by
  obtain ⟨φ⟩ := h
  exact ⟨(RingEquiv.op φ).trans (powerSeriesOpRingEquiv B)⟩

theorem left_of_MP14 {P : RingProperty.{u}} (hP : MP14.{u} P) {A B : Type u} [Ring A]
    [Ring B] (h : PowerSeriesOf A B) (hB : P.left B) : P.left A := by
  obtain ⟨φ⟩ := h
  exact P.well_defined φ.symm (hP hB)

theorem not_MP14 {P : RingProperty.{max v w}} {A B : Type v} [Ring A] [Ring B]
    (h : PowerSeriesOf A B) (hB : P.left (ULift.{w} B)) (hA : ¬ P.left (ULift.{w} A)) :
    ¬ MP14.{max v w} P :=
  fun hP => hA (h.ulift.left_of_MP14 hP hB)

theorem not_MP14_right {P : RingProperty.{max v w}} {A B : Type v} [Ring A] [Ring B]
    (h : PowerSeriesOf A B) (hB : P.right (ULift.{w} B)) (hA : ¬ P.right (ULift.{w} A)) :
    ¬ MP14.{max v w} P :=
  fun hP => hA (h.ulift.op.left_of_MP14 hP hB)

end PowerSeriesOf

/-! ## `CenterOf` / `MP10` -/

namespace CenterOf

theorem congr {A A' : Type*} {B B' : Type*} [Ring A] [Ring A'] [Ring B] [Ring B']
    (h : CenterOf A B) (φA : A ≃+* A') (φB : B ≃+* B') : CenterOf A' B' := by
  obtain ⟨e⟩ := h
  exact ⟨(φA.symm.trans e).trans (Subring.centerCongr φB)⟩

theorem ulift {A B : Type v} [Ring A] [Ring B] (h : CenterOf A B) :
    CenterOf (ULift.{w} A) (ULift.{w} B) :=
  h.congr ULift.ringEquiv.symm ULift.ringEquiv.symm

/-- The center is commutative, so `Z(B)ᵐᵒᵖ ≅ Z(B) ≅ Z(Bᵐᵒᵖ)`. -/
theorem op {A B : Type*} [Ring A] [Ring B] (h : CenterOf A B) : CenterOf Aᵐᵒᵖ Bᵐᵒᵖ := by
  obtain ⟨e⟩ := h
  exact ⟨(RingEquiv.op e).trans <| (RingEquiv.toOpposite (Subring.center B)).symm.trans
    Subring.centerToMulOpposite⟩

theorem left_of_MP10 {P : RingProperty.{u}} (hP : MP10.{u} P) {A B : Type u} [Ring A] [Ring B]
    (h : CenterOf A B) (hB : P.left B) : P.left A := by
  obtain ⟨e⟩ := h
  exact P.well_defined e.symm (hP hB)

theorem not_MP10 {P : RingProperty.{max v w}} {A B : Type v} [Ring A] [Ring B]
    (h : CenterOf A B) (hB : P.left (ULift.{w} B)) (hA : ¬ P.left (ULift.{w} A)) :
    ¬ MP10.{max v w} P :=
  fun hP => hA (h.ulift.left_of_MP10 hP hB)

theorem not_MP10_right {P : RingProperty.{max v w}} {A B : Type v} [Ring A] [Ring B]
    (h : CenterOf A B) (hB : P.right (ULift.{w} B)) (hA : ¬ P.right (ULift.{w} A)) :
    ¬ MP10.{max v w} P :=
  fun hP => hA (h.ulift.op.left_of_MP10 hP hB)

end CenterOf

/-! ## Intended use

Witness rings are concrete universe-0 types; the refutation is stated at an arbitrary universe
`u` by lifting the witness facts along `ULift.{u}`. -/

example {P : RingProperty.{u}} (h : SubringOf ℤ ℚ) (hB : P.left (ULift.{u} ℚ))
    (hA : ¬ P.left (ULift.{u} ℤ)) : ¬ MP3.{u} P :=
  h.not_MP3 hB hA

/-- At universe 0 the lifted witness facts can be fed from plain ones. -/
example {P : RingProperty.{0}} (h : SubringOf ℤ ℚ) (hB : P.left ℚ) (hA : ¬ P.left ℤ) :
    ¬ MP3.{0} P :=
  h.not_MP3 (RingProperty.left_ulift_zero_iff.mpr hB)
    (fun h' => hA (RingProperty.left_ulift_zero_iff.mp h'))

end DartLean
