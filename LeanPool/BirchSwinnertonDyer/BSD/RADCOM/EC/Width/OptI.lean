/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Gaussian coefficient data

`RootI A` is a square root of minus one in `A`.
For our width API, `OptI A` is the optional choice: laws over
arbitrary bases, permitting Gaussian coefficients (M-color) when
the root is supplied.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM

/-- A square root of `-1` in a commutative ring `A`. -/
@[ext]
structure RootI (A : Type*) [CommRing A] where
  /-- The element whose square is `-1`. -/
  val : A
  sq : val ^ 2 = -1

/-- Optional square root of minus one. The Prop flag is preserved
definitionally during base change. -/
structure OptI (A : Type*) [CommRing A] where
  /-- The proposition that a square root of `-1` is supplied. -/
  isSome : Prop
  /-- The square root of `-1`, given a proof that one is supplied. -/
  get : isSome → RootI A

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

namespace RootI

instance : Neg (RootI A) := ⟨fun i => ⟨-i.val, (neg_sq _).trans i.sq⟩⟩

@[simp] theorem val_neg (i : RootI A) : (-i).val = -i.val := rfl

instance : InvolutiveNeg (RootI A) where
  neg_neg i := by ext; simp

variable (i : RootI A)

theorem mul_self : i.val * i.val = -1 := (pow_two i.val).symm.trans i.sq

theorem pow_four : i.val ^ 4 = 1 :=
  calc
    _ = (i.val ^ 2)^2 := pow_mul _ 2 2
    _ = 1 := by rw [i.sq, neg_sq, one_pow]

theorem mul_neg_eq : i.val * (-i.val) = 1 := by rw [mul_neg, i.mul_self, neg_neg]

theorem isUnit : IsUnit i.val := IsUnit.of_mul_eq_one _ i.mul_neg_eq

theorem eq_or_eq_neg [NoZeroDivisors A] (j : RootI A) : i = j ∨ i = -j := by
  rw [RootI.ext_iff, RootI.ext_iff (y := -j), val_neg, ← sq_eq_sq_iff_eq_or_eq_neg, i.sq, j.sq]

/-- The image of a square root of `-1` under a ring homomorphism. -/
def map (f : A →+* B) : RootI B :=
  ⟨f i.val, by rw [← map_pow, i.sq, map_neg, map_one]⟩

@[simp] theorem map_val (f : A →+* B) : (i.map f).val = f i.val := rfl

@[simp] theorem neg_map (f : A →+* B) : (-i).map f = -(i.map f) :=
  RootI.ext (map_neg _ _)

@[simp] theorem map_id : i.map (RingHom.id A) = i := rfl

theorem map_map (f : A →+* B) (g : B →+* C) : (i.map f).map g = i.map (g.comp f) := rfl

theorem map_injective {f : A →+* B} (hf : Function.Injective f) :
    Function.Injective (fun i : RootI A => i.map f) :=
  fun _ _ h => RootI.ext (hf (congrArg val h))

end RootI

namespace OptI

/-- The `OptI` with no square root of `-1` supplied. -/
@[reducible] def none : OptI A := ⟨False, False.elim⟩

/-- The `OptI` carrying the given square root `i` of `-1`. -/
@[reducible] def some (i : RootI A) : OptI A := ⟨True, fun _ => i⟩

instance : Inhabited (OptI A) := ⟨none⟩

@[simp] theorem isSome_none : ¬(none : OptI A).isSome := id

@[simp] theorem isSome_some (i : RootI A) : (some i).isSome := trivial

@[simp] theorem get_some (i : RootI A) (h : (some i).isSome) : (some i).get h = i := rfl

variable {I J : OptI A}

@[ext (iff := false)]
theorem ext (h : I.isSome ↔ J.isSome)
    (hget : ∀ hI hJ, I.get hI = J.get hJ) : I = J := by
  cases I with
  | mk u i =>
    cases J with
    | mk v j =>
      obtain rfl : u = v := propext h
      congr
      exact funext fun hu => hget hu hu

theorem eq_some_get (h : I.isSome) : I = some (I.get h) :=
  ext (iff_of_true h trivial) fun _ _ => rfl

theorem eq_none (h : ¬ I.isSome) : I = none :=
  ext (iff_of_false h id) fun _ hj => False.elim hj

theorem some_inj {i j : RootI A} : some i = some j ↔ i = j :=
  ⟨fun h => by
      simpa only [some, OptI.mk.injEq, heq_eq_eq, true_and, funext_iff, forall_true_left]
        using h,
   congrArg some⟩

theorem some_ne_none (i : RootI A) : some i ≠ none :=
  fun h => isSome_none (A := A) (h ▸ isSome_some i)

/-- Case analysis on an `OptI`: it is either `OptI.none` or `OptI.some i`. -/
@[elab_as_elim, cases_eliminator]
noncomputable def cases {motive : OptI A → Sort*} (none : motive none) (some : ∀ i, motive (some i))
    (I : OptI A) : motive I := by
  by_cases h : I.isSome
  · rw [eq_some_get h]; apply some
  · rw [eq_none h]; exact none

instance : Neg (OptI A) := ⟨fun I => ⟨I.isSome, fun h => -(I.get h)⟩⟩

variable (I)

@[simp] theorem isSome_neg : (-I).isSome ↔ I.isSome := Iff.rfl

@[simp] theorem get_neg (h : I.isSome) : (-I).get h = -(I.get h) := rfl

@[simp] theorem neg_some (i : RootI A) : -(some i) = some (-i) := rfl

@[simp] theorem neg_none : -(none : OptI A) = none := eq_none (isSome_none (A := A))

instance : InvolutiveNeg (OptI A) where
  neg_neg _ := ext Iff.rfl (fun _ _ => neg_neg _)

/-- The image of an optional square root of `-1` under a ring homomorphism. -/
@[reducible] def map (f : A →+* B) : OptI B := ⟨I.isSome, fun h => (I.get h).map f⟩

@[simp] theorem map_isSome (f : A →+* B) : (I.map f).isSome ↔ I.isSome := Iff.rfl

@[simp] theorem map_get (f : A →+* B) (h : I.isSome) :
    (I.map f).get h = (I.get h).map f := rfl

@[simp] theorem none_map (f : A →+* B) : (none : OptI A).map f = none :=
  eq_none (isSome_none (A := A))

@[simp] theorem some_map (f : A →+* B) (i : RootI A) : (some i).map f = some (i.map f) := rfl

@[simp] theorem neg_map (f : A →+* B) : (-I).map f = -(I.map f) :=
  ext Iff.rfl (fun _ _ => RootI.neg_map _ _)

@[simp] theorem map_id : I.map (RingHom.id A) = I := rfl

theorem map_map (f : A →+* B) (g : B →+* C) : (I.map f).map g = I.map (g.comp f) := rfl

theorem map_injective {f : A →+* B} (hf : Function.Injective f) :
    Function.Injective (fun I : OptI A => I.map f) := by
  intro I J h
  cases I <;> cases J
  · rfl
  · simp at h
  · simp at h
  · exact some_inj.mpr (RootI.map_injective hf (some_inj.mp h))

end OptI
end OAI.NumberTheory.BSD.RADCOM
