/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem

/-!
# An adjacent cancellable pair in a coefficient-valued outer word

Tag every variable by its integer index. A permutation representation
of the tagged free product records the suffix coefficient of each letter
as a free generator. Free reduction then locates an actual adjacent pair.
This argument needs no normal-form theorem for HNN extensions.
-/

@[expose] public section

namespace IdentitySystem.Pinch
open Monoid Multiplicative

variable {G D : Type*} [Group G] {m : ℕ}

/-- The coefficient group with an extra integer tag. -/
abbrev Tagged (G : Type*) := G × Multiplicative ℤ

/-- The auxiliary free product used to track tagged cancellations. -/
abbrev AuxWord (G : Type*) [Group G] := Coprod (Tagged G) (Multiplicative ℤ)

/-- Encode the variable index as an integer tag. -/
def code (j : Fin m) : Multiplicative ℤ := ofAdd (j.val : ℤ)

lemma code_injective : Function.Injective (code (m := m)) := by
  intro i j h
  exact Fin.ext (Int.ofNat_inj.mp (ofAdd.injective h))

/-- The homomorphism sends the jth generator to its tagged conjugate of t. -/
def tagging : Word G m →* AuxWord G :=
  Coprod.lift (Coprod.inl.comp (MonoidHom.inl G (Multiplicative ℤ)))
    (FreeGroup.lift fun j =>
      Coprod.inl ((1 : G),code j) * Coprod.inr (ofAdd (1 : ℤ)) *
        (Coprod.inl ((1 : G),code j))⁻¹)

@[simp] theorem tagging_inl (g : G) :
    tagging (m := m) (Coprod.inl g) = Coprod.inl (g,1) := by
  simp [tagging]

@[simp] theorem tagging_generator (j : Fin m) :
    tagging (G := G) (Coprod.inr (FreeGroup.of j)) =
      Coprod.inl ((1 : G),code j) * Coprod.inr (ofAdd (1 : ℤ)) *
        (Coprod.inl ((1 : G),code j))⁻¹ := by
  simp [tagging]

section Recorder
variable {A : Type*} [Group A]

/-- Coefficients act by left translation on the first coordinate. -/
def shift : A →* Equiv.Perm (A × FreeGroup A) where
  toFun a :=
    { toFun := fun p => (a * p.1, p.2)
      invFun := fun p => (a⁻¹ * p.1, p.2)
      left_inv := fun p => Prod.ext (inv_mul_cancel_left a p.1) rfl
      right_inv := fun p => Prod.ext (mul_inv_cancel_left a p.1) rfl }
  map_one' := Equiv.Perm.ext fun p => Prod.ext (one_mul p.1) rfl
  map_mul' a b := Equiv.Perm.ext fun p => Prod.ext (mul_assoc a b p.1) rfl

/-- Each application of t records the current coefficient as a free letter. -/
def writeLetter (A : Type*) : Equiv.Perm (A × FreeGroup A) where
  toFun p := (p.1, FreeGroup.of p.1 * p.2)
  invFun p := (p.1, (FreeGroup.of p.1)⁻¹ * p.2)
  left_inv _ := Prod.ext rfl (inv_mul_cancel_left _ _)
  right_inv _ := Prod.ext rfl (mul_inv_cancel_left _ _)

/-- The permutation action on current tags and recorded words used to detect cancellations. -/
def recorder : Coprod A (Multiplicative ℤ) →* Equiv.Perm (A × FreeGroup A) :=
  Coprod.lift shift (zpowersHom _ (writeLetter A))

@[simp] lemma recorder_t :
    recorder (A := A) (Coprod.inr (ofAdd (1 : ℤ))) = writeLetter A := by
  simp [recorder]

@[simp] lemma recorder_coeff (a : A) :
    recorder (Coprod.inl a) = shift a := by
  simp [recorder]

end Recorder

theorem read_generator (j : Fin m) (g : G) (w : FreeGroup (Tagged G)) :
    recorder (A := Tagged G) (tagging (G := G) (Coprod.inr (FreeGroup.of j))) ((g,1),w) =
      ((g,1), FreeGroup.of (g,(code j)⁻¹) * w) := by
  rw [tagging_generator, map_mul, map_mul, map_inv, recorder_coeff, recorder_t]
  simp only [Equiv.Perm.mul_apply]
  change ((1 * ((1 : G)⁻¹ * g),code j * ((code j)⁻¹ * 1)),
    FreeGroup.of ((1 : G)⁻¹ * g,(code j)⁻¹ * 1) * w) = _
  simp

theorem read_generator_inv (j : Fin m) (g : G) (w : FreeGroup (Tagged G)) :
    recorder (A := Tagged G) (tagging (G := G) (Coprod.inr (FreeGroup.of j))⁻¹) ((g,1),w) =
      ((g,1), (FreeGroup.of (g,(code j)⁻¹))⁻¹ * w) := by
  rw [map_inv, map_inv, tagging_generator, map_mul, map_mul, map_inv, recorder_coeff,
      recorder_t, mul_inv_rev, mul_inv_rev, inv_inv]
  simp only [Equiv.Perm.mul_apply]
  change ((1 * ((1 : G)⁻¹ * g),code j * ((code j)⁻¹ * 1)),
    (FreeGroup.of ((1 : G)⁻¹ * g,(code j)⁻¹ * 1))⁻¹ * w) = _
  simp

/-- Evaluate the list as a word in the original coefficient-variable free product. -/
def eval (col : D → Fin m) (s : D → ℤ) (c : D → G) (l : List D) : Word G m :=
  (l.map (fun d => (Coprod.inr (FreeGroup.of (col d)) : Word G m) ^ (s d) *
      Coprod.inl (c d))).prod

/-- Multiply the coefficient labels along the list. -/
def coeff (c : D → G) (l : List D) : G := (l.map c).prod

/-- Evaluate the list in the auxiliary group that records tagged occurrences. -/
def recorded (col : D → Fin m) (s : D → ℤ) (c : D → G) :
    List D → List (Tagged G × Bool)
  | [] => []
  | d :: l => ((c d * coeff c l,(code (col d))⁻¹),decide (s d = 1)) :: recorded col s c l

lemma eval_cons (col : D → Fin m) (s : D → ℤ) (c : D → G) (d : D) (l : List D) :
    eval col s c (d :: l) =
      ((Coprod.inr (FreeGroup.of (col d)) : Word G m) ^ (s d) * Coprod.inl (c d)) *
        eval col s c l := rfl

theorem read_eval (col : D → Fin m) (s : D → ℤ) (c : D → G) (l : List D)
    (hs : ∀ d ∈ l, s d = 1 ∨ s d = -1) :
    recorder (A := Tagged G) (tagging (G := G) (m := m) (eval col s c l)) ((1,1),1) =
      ((coeff c l,1),FreeGroup.mk (recorded col s c l)) := by
  induction l with
  | nil =>
    simp [eval,coeff,recorded,← FreeGroup.one_eq_mk]
  | cons d l ih =>
    have h := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    rw [eval_cons, map_mul, map_mul, map_mul, map_mul, Equiv.Perm.mul_apply, h,
      Equiv.Perm.mul_apply, tagging_inl, recorder_coeff]
    have hsh : shift (c d,(1 : Multiplicative ℤ))
        ((coeff c l,1),FreeGroup.mk (recorded col s c l)) =
        ((c d * coeff c l,1),FreeGroup.mk (recorded col s c l)) := by
      exact Prod.ext (Prod.ext rfl (one_mul _)) rfl
    rw [hsh,recorded]
    rcases hs d (List.mem_cons_self) with hd | hd
    · rw [hd,zpow_one,read_generator]
      rfl
    · rw [hd,zpow_neg_one,read_generator_inv]
      rfl

lemma reduced_of_no_pair (col : D → Fin m) (s : D → ℤ) (c : D → G) (l : List D)
    (hs : ∀ d ∈ l, s d = 1 ∨ s d = -1)
    (hn : ¬ ∃ pre post x y, l = pre ++ x :: y :: post ∧
        col x = col y ∧ c x = 1 ∧ s y = -s x) :
    FreeGroup.IsReduced (recorded col s c l) := by
  induction l with
  | nil => exact FreeGroup.IsReduced.nil
  | cons x l ih =>
    have htail := ih (fun d hd => hs d (List.mem_cons_of_mem _ hd)) (by
      rintro ⟨pre,post,d,e,hde,hh⟩
      exact hn ⟨x :: pre,post,d,e,by rw [hde]; rfl,hh⟩)
    cases l with
    | nil => exact FreeGroup.IsReduced.singleton
    | cons y l =>
      rw [recorded,recorded,FreeGroup.isReduced_cons_cons]
      refine ⟨?_,htail⟩
      intro heq
      have hcol : col x = col y := code_injective (inv_inj.mp (congrArg Prod.snd heq))
      have hc : c x = 1 :=
        (mul_eq_right (a := c x) (b := coeff c (y :: l))).mp (congrArg Prod.fst heq)
      have hsame : s x = s y := by
        by_contra hne
        apply hn
        refine ⟨[],l,x,y,rfl,hcol,hc,?_⟩
        rcases hs x (by simp) with h | h <;> rcases hs y (by simp) with k | k <;> omega
      change decide (s x = 1) = decide (s y = 1)
      rw [hsame]

/-- A nonempty coefficient-valued outer word contains a genuine adjacent
cancellation with matching color and identity intervening coefficient. -/
theorem colored_pinch (col : D → Fin m) (s : D → ℤ) (c : D → G) (l : List D)
    (hl : l ≠ []) (hs : ∀ d ∈ l, s d = 1 ∨ s d = -1) (g : G)
    (he : eval col s c l = Coprod.inl g) :
    ∃ pre post x y, l = pre ++ x :: y :: post ∧
      col x = col y ∧ c x = 1 ∧ s y = -s x := by
  have hh := read_eval col s c l hs
  rw [he, tagging_inl, recorder_coeff] at hh
  have heq : FreeGroup.mk (recorded col s c l) = FreeGroup.mk [] :=
    congrArg Prod.snd hh.symm
  obtain ⟨u,hu,hu'⟩ := FreeGroup.Red.exact.mp heq
  by_contra hn
  have hred := reduced_of_no_pair col s c l hs hn
  have hnil := (hred.red_iff_eq.mp hu).symm.trans (FreeGroup.Red.nil_iff.mp hu')
  cases l with
  | nil => exact hl rfl
  | cons d l => simp [recorded] at hnil

/-- An outer marker may contribute an arbitrary initial coefficient. -/
theorem marked_pinch (col : D → Fin m) (s : D → ℤ) (c : D → G) (l : List D)
    (hl : l ≠ []) (hs : ∀ d ∈ l, s d = 1 ∨ s d = -1) (a g : G)
    (he : Coprod.inl a * eval col s c l = Coprod.inl g) :
    ∃ pre post x y, l = pre ++ x :: y :: post ∧
      col x = col y ∧ c x = 1 ∧ s y = -s x := by
  apply colored_pinch col s c l hl hs (a⁻¹ * g)
  rw [map_mul,map_inv,← he,inv_mul_cancel_left]

end IdentitySystem.Pinch
