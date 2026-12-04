/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.FreeRing
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Morita.Basic
public import Mathlib.RingTheory.Morita.Matrix
public import Mathlib.RingTheory.PowerSeries.Basic
public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.Proofs.NCAdicCompletion.Algebra

/-! # Ring Meta Property -/

@[expose] public section

universe u

namespace DartLean

/-- `RingMetaProperty` encodes a meta-property of a ring property. -/
structure RingMetaProperty where
  /-- The predicate on ring properties represented by this metaproperty. -/
  metaPred : RingProperty → Prop
  /-- We only need to show one direction to establish the bi-implication, see
  `RingMetaProperty.symm` below. -/
  well_defined {P Q : RingProperty} (_ : ∀ {R : Type u} [Ring R], P.left R ↔ Q.left R) (_ :
    metaPred P) : metaPred Q

namespace RingMetaProperty

instance : DFunLike RingMetaProperty RingProperty (fun _ ↦ Prop) where
  coe mp := mp.metaPred
  coe_injective := fun u v h => by
    have := RingMetaProperty.mk.injEq u.metaPred u.well_defined v.metaPred v.well_defined
    simp [this, h]

@[simp]
theorem coe_apply (MP : RingMetaProperty) (P : RingProperty) :
    MP P = MP.metaPred P :=
  rfl

theorem symm (MP : RingMetaProperty) {P Q : RingProperty} (h : ∀ {R : Type u} [Ring R], P.left R ↔
    Q.left R) :
    (MP.metaPred P ↔ MP.metaPred Q) :=
  ⟨MP.well_defined h, @MP.well_defined Q P (by simp_all)⟩

end RingMetaProperty

/-- The property is shared between all rings that are Morita equivalent to this one. -/
def MP1 : RingMetaProperty where
  metaPred P := ∀ {R S : Type u} [Ring R] [Ring S], IsMoritaEquivalent ℤ R S → P.left R → P.left S
  well_defined h h' := fun equiv hl ↦ h.mp <| h' equiv <| h.mpr hl

/-- If $R$ has the property, then $M_n(R)$ has the property for any $n \in \mathbb N^{>0}$ -/
def MP2 : RingMetaProperty where
  metaPred P := ∀ {R : Type u} [Ring R] (n : ℕ), 0 < n → P.left R → P.left (Matrix (Fin n) (Fin n)
    R)
  well_defined h h' := fun n hn hl ↦ h.mp <| h' n hn <| h.mpr hl

/-- If $R$ has the property, then so does any subring (meaning a subring that
shares the nonzero multiplicative identity.) -/
def MP3 : RingMetaProperty where
  metaPred P := ∀ {R : Type u} [Ring R] (S : Subring R), P.left R → P.left S
  well_defined h h' := fun S hl ↦ h.mp <| h' S <| h.mpr hl

/-- If $R$ has the property and $I$ is a proper ideal, then $R/I$ has the property -/
def MP4 : RingMetaProperty where
  metaPred P := ∀ {R : Type u} [Ring R] (I : TwoSidedIdeal R), I ≠ ⊤ → P.left R → P.left
    I.ringCon.Quotient
  well_defined h h' := fun I hI hl ↦ h.mp <| h' I hI <| h.mpr hl

/-- Stable under finite products: if a finite (nonempty) family of rings all share the property,
their product also has the property. -/
def MP5 : RingMetaProperty where
  metaPred P := ∀ {ι : Type u} [Finite ι] [Nonempty ι] (R : ι → Type u) [∀ i, Ring (R i)],
    (∀ i, P.left (R i)) → P.left (∀ i, R i)
  well_defined h h' := fun R _ hi ↦ h.mp <| h' R (fun i ↦ h.mpr (hi i))

/-- Given a nonempty indexed set of rings $R_i$ all sharing the property, the product
$\prod R_i$ also has the proprerty. -/
def MP6 : RingMetaProperty where
  metaPred P := ∀ {ι : Type u} [Nonempty ι] (R : ι → Type u) [∀ i, Ring (R i)],
    (∀ i, P.left (R i)) → P.left (∀ i, R i)
  well_defined h h' := fun R _ hi ↦ h.mp <| h' R (fun i ↦ h.mpr (hi i))

/-- If $R$ has the property and $e$ is an idempotent, $eRe$ also has the property. -/
def MP7 : RingMetaProperty where
  metaPred P := ∀ {R : Type u} [Ring R] {e : R} (idem : IsIdempotentElem e), P.left R → P.left
    idem.Corner
  well_defined h h' := fun idem hl ↦ h.mp <| h' idem <| h.mpr hl

/-- If $e$ is an idempotent such that $ReR=R$ (this is the meaning of a full
idempotent), and $R$ has the property, then $eRe$ has the property. -/
def MP8 : RingMetaProperty where
  metaPred P := ∀ {R : Type u} [Ring R] {e : R} (idem : IsIdempotentElem e),
    TwoSidedIdeal.span {e} = ⊤ → P.left R → P.left idem.Corner
  well_defined h h' := fun idem hfull hl ↦ h.mp <| h' idem hfull <| h.mpr hl

/-- Suppose $R$ is commutative and $M$ is a multiplicative set and $RS^{-1}$
is nonzero. Then if $R$ has this property, then so does the localization $RS^{-1}$ -/
def MP9 : RingMetaProperty where
  metaPred P := ∀ {R : Type u} [CommRing R] (S : Submonoid R) [Nontrivial (Localization S)],
    P.left R → P.left (Localization S)
  well_defined h h' := fun S _ hl ↦ h.mp <| h' S <| h.mpr hl

/-- The center of the ring (the set of elements commuting with all other elements)
shares the same property. -/
def MP10 : RingMetaProperty where
  metaPred P := ∀ {R : Type u} [Ring R], P.left R → P.left (Subring.center R)
  well_defined h h' := fun hl ↦ h.mp <| h' <| h.mpr hl

/-- A property of a ring $R$ is said to be local if all localizations $R_P$
at prime ideals have the property implies that $R$ has the property too.

Stated for nontrivial commutative $R$: localization at a prime ideal is a commutative notion
(compare `MP9`), and the zero ring has no primes, so it would make the hypothesis vacuous. -/
def MP11 : RingMetaProperty where
  metaPred P := ∀ {R : Type u} [CommRing R] [Nontrivial R],
    (∀ (𝔭 : Ideal R) [𝔭.IsPrime], P.left (Localization.AtPrime 𝔭)) → P.left R
  well_defined h h' := fun H ↦ h.mp <| h' (fun 𝔭 ↦ h.mpr (H 𝔭))

open Polynomial in
/-- If $R$ has the property, then so does $R[x]$ -/
def MP12 : RingMetaProperty where
  metaPred P := ∀ {R : Type u} [Ring R], P.left R → P.left R[X]
  well_defined h h' := fun hl ↦ h.mp <| h' <| h.mpr hl

/-- If $R$ has the property and $I$ is a proper ideal of $R$, then the $I$-adic
completion of $R$ has the property. -/
def MP13 : RingMetaProperty where
  metaPred P := ∀ {R : Type u} [Ring R] (I : Ideal R) [I.IsTwoSided], I ≠ ⊤ →
    P.left R → P.left (NCAdicCompletion I R)
  well_defined h h' := fun I _ hI hl ↦ h.mp <| h' I hI <| h.mpr hl

open PowerSeries in
/-- If $R$ has the property, then so does $R[[x]]$ -/
def MP14 : RingMetaProperty where
  metaPred P := ∀ {R : Type u} [Ring R], P.left R → P.left R⟦X⟧
  well_defined h h' := fun hl ↦ h.mp <| h' <| h.mpr hl

/-- (For commutative rings only) any nontrivial finitely generated algebra over this
ring shares the same property. -/
def MP15 : RingMetaProperty where
  metaPred P := ∀ {R : Type u} [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] [Nontrivial A], P.left R → P.left A
  well_defined h h' := fun A _ _ _ _ hl ↦ h.mp <| h' A <| h.mpr hl

/-- An *equation system* in `n` free variables (Higgins–Jackson, *Algebras defined by equations*,
J. Algebra 555 (2020), §3): a prenex block of quantifiers over a finite conjunction of ring
equations. An equation `p = 0` is given by a noncommutative integer polynomial
`p : FreeRing (Fin n)`. -/
inductive EquationSystem : ℕ → Type
  /-- The conjunction of the equations `p = 0` for `p ∈ E`. -/
  | eqs {n : ℕ} (E : Finset (FreeRing (Fin n))) : EquationSystem n
  /-- Universally quantify a new variable, which gets index `n`. -/
  | all {n : ℕ} (φ : EquationSystem (n + 1)) : EquationSystem n
  /-- Existentially quantify a new variable, which gets index `n`. -/
  | ex {n : ℕ} (φ : EquationSystem (n + 1)) : EquationSystem n

/-- The equation system `φ` holds in `R` under the assignment `v` of its free variables. -/
def EquationSystem.Realize {R : Type u} [Ring R] : {n : ℕ} → EquationSystem n → (Fin n → R) → Prop
  | _, eqs E, v => ∀ p ∈ E, FreeRing.lift v p = 0
  | _, all φ, v => ∀ x : R, φ.Realize (Fin.snoc v x)
  | _, ex φ, v => ∃ x : R, φ.Realize (Fin.snoc v x)

/-- The class of rings with the property forms an equational class: among nontrivial rings, it is
the class of models of some family of equation systems.

"Equational class" is read in the sense of Higgins–Jackson (*Algebras defined by equations*,
J. Algebra 555 (2020)), whose equation systems may contain existential quantifiers, rather than
as a variety in the ring signature. By their Theorem 3.1 these are the first-order classes closed
under homomorphic images and products, but not necessarily under subrings. For example,
von Neumann regular rings are defined by `∀x ∃y. xyx - x = 0`. -/
def MP16 : RingMetaProperty where
  metaPred P := ∃ S : Set (EquationSystem 0), ∀ {R : Type u} [Ring R] [Nontrivial R],
    P.left R ↔ ∀ φ ∈ S, φ.Realize (R := R) Fin.elim0
  well_defined h := fun ⟨S, hS⟩ ↦ ⟨S, fun {_} _ _ ↦ h.symm.trans hS⟩

theorem MP2_of_MP1 {P : RingProperty} (h : MP1 P) : MP2 P := by
  dsimp [MP1, MP2] at h ⊢
  intro R _ n hn hP
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact h (IsMoritaEquivalent.matrix R ℤ) hP

theorem MP5_of_MP6 {P : RingProperty} (h : MP6 P) : MP5 P := by
  dsimp [MP5, MP6] at h ⊢
  intro ι _ _ R _ hi
  exact h R hi

theorem MP10_of_MP3 {P : RingProperty} (h : MP3 P) : MP10 P := by
  dsimp [MP3, MP10] at h ⊢
  intro R _ hP
  exact h (Subring.center R) hP

theorem MP8_of_MP7 {P : RingProperty} (h : MP7 P) : MP8 P := by
  dsimp [MP7, MP8] at h ⊢
  intro R _ e idem hfull hP
  exact h idem hP

namespace EquationSystem

theorem lift_comp {α R S : Type*} [Ring R] [Ring S] (f : R →+* S) (v : α → R) (p : FreeRing α) :
    FreeRing.lift (f ∘ v) p = f (FreeRing.lift v p) := by
  have : f ∘ v = (f.comp (FreeRing.lift v)) ∘ FreeRing.of := by
    funext x; simp [FreeRing.lift_of]
  rw [this, FreeRing.lift_comp_of]; rfl

/-- Every equation system holds in a trivial ring. -/
theorem realize_of_subsingleton {R : Type*} [Ring R] [Subsingleton R] {n : ℕ}
    (φ : EquationSystem n) (v : Fin n → R) : φ.Realize v := by
  induction φ with
  | eqs E => exact fun _ _ ↦ Subsingleton.elim _ _
  | all φ ih => exact fun x ↦ ih _
  | ex φ ih => exact ⟨0, ih _⟩

/-- Equation systems pass to surjective images. -/
theorem Realize.map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (hf : Function.Surjective f)
    {n : ℕ} {φ : EquationSystem n} {v : Fin n → R} (h : φ.Realize v) : φ.Realize (f ∘ v) := by
  induction φ with
  | eqs E => exact fun p hp ↦ by rw [lift_comp, h p hp, map_zero]
  | all φ ih =>
    intro y
    obtain ⟨x, rfl⟩ := hf y
    simpa [Fin.comp_snoc] using ih (h x)
  | ex φ ih =>
    obtain ⟨x, hx⟩ := h
    exact ⟨f x, by simpa [Fin.comp_snoc] using ih hx⟩

/-- Equation systems pass to arbitrary products. -/
theorem Realize.pi {ι : Type*} {R : ι → Type*} [∀ i, Ring (R i)] {n : ℕ} {φ : EquationSystem n}
    {v : Fin n → ∀ i, R i} (h : ∀ i, φ.Realize (fun k ↦ v k i)) : φ.Realize v := by
  have snoc_apply : ∀ {m : ℕ} (w : Fin m → ∀ i, R i) (x : ∀ i, R i) (i : ι),
      (fun k ↦ Fin.snoc (α := fun _ ↦ ∀ i, R i) w x k i) = Fin.snoc (fun k ↦ w k i) (x i) := by
    intro m w x i
    funext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp
  induction φ with
  | eqs E =>
    intro p hp
    funext i
    have := lift_comp (Pi.evalRingHom R i) v p
    simp only [Pi.evalRingHom_apply] at this
    rw [Pi.zero_apply, ← this]
    exact h i p hp
  | all φ ih =>
    intro x
    exact ih fun i ↦ by rw [snoc_apply]; exact h i (x i)
  | ex φ ih =>
    choose x hx using h
    exact ⟨x, ih fun i ↦ by rw [snoc_apply]; exact hx i⟩

end EquationSystem

/-- An equational class is closed under quotients by proper ideals. -/
theorem MP4_of_MP16 {P : RingProperty} (h : MP16 P) : MP4 P := by
  obtain ⟨S, hS⟩ := h
  intro R _ I hI hP
  have : Nontrivial I.ringCon.Quotient := by
    refine ⟨I.ringCon.mk' 1, I.ringCon.mk' 0, fun h ↦ hI ?_⟩
    have hrel : I.ringCon 1 0 := (RingCon.eq I.ringCon).mp h
    rw [TwoSidedIdeal.rel_iff, sub_zero] at hrel
    exact (TwoSidedIdeal.one_mem_iff I).mp hrel
  have : Nontrivial R := I.ringCon.mk'_surjective.nontrivial
  refine hS.mpr fun φ hφ ↦ ?_
  convert (hS.mp hP φ hφ).map _ I.ringCon.mk'_surjective using 1

/-- An equational class is closed under arbitrary (nonempty) products. -/
theorem MP6_of_MP16 {P : RingProperty} (h : MP16 P) : MP6 P := by
  obtain ⟨S, hS⟩ := h
  intro ι _ R _ hi
  by_cases hnt : Nontrivial (∀ i, R i)
  · refine hS.mpr fun φ hφ ↦ EquationSystem.Realize.pi fun i ↦ ?_
    rw [Subsingleton.elim (fun k ↦ (Fin.elim0 k : ∀ i, R i) i) Fin.elim0]
    by_cases hi' : Nontrivial (R i)
    · exact hS.mp (hi i) φ hφ
    · have := not_nontrivial_iff_subsingleton.mp hi'
      exact φ.realize_of_subsingleton _
  · have := not_nontrivial_iff_subsingleton.mp hnt
    classical
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine P.well_defined (RingEquiv.ofBijective (Pi.evalRingHom R i₀)
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨Pi.single i₀ y, by simp⟩⟩).symm (hi i₀)

theorem MP5_of_MP16 {P : RingProperty} (h : MP16 P) : MP5 P :=
  MP5_of_MP6 (MP6_of_MP16 h)

end DartLean
