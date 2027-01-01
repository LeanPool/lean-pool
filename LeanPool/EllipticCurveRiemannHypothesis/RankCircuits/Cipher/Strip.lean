/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Cipher.Cover
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Veil.Layer

/-! # Strips and patterns over a rack -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

namespace Igneous.Rack
open Cipher EC Leaf
variable {E : Env} {r : Rack} {u : Job E} {A : Type}

/-- A predicate on hidden bits, a sheet from packets and masks to `A`, a registry shift for each
mask and a step size. -/
structure Strip (r : Rack) (u : Job E) (A : Type) where
  /-- The predicate on the bits of the rack `r` marking the hidden ones. -/
  hide : r.Bit → Prop
  /-- The function assigning a value in `A` to each packet and mask. -/
  sheet : r.Packet u → r.Mask → A
  /-- The registry shift associated with each mask. -/
  shift : r.Mask → r.Registry u
  /-- The natural number step size of the strip. -/
  step : ℕ

namespace Strip
variable (S : r.Strip u A)

open Classical in
/-- The packet with the hidden bits zeroed, as marks and bits. -/
def clear (p : r.Packet u) : r.Marks u × r.Bits E :=
  (p.1, fun j => if S.hide j then 0 else p.2.1 j)

/-- Conditions that the step divides `u.d`, the sheet is uniform and independent of the cleared
packet. -/
def Ready [Finite A] [Nonempty A] : Prop :=
  (S.step ∣ u.d) ∧ Uniform S.sheet ∧ Indep S.clear S.sheet

/-- Predicate that the strip reads `x` through `d`: `d` preserves the cleared packet and shifts of
the sheet give `x`. -/
def Reads (x : r.Packet u → A) (d : Equiv.Perm (r.Packet u)) : Prop :=
  (∀ p, S.clear (d p) = S.clear p) ∧
  ∀ i η, VeilShift S.step (S.shift i) η →
    ∀ p, S.sheet (d (advance η p)) i = x p

end Strip

/-- A pattern with bit positions for each mask and digit, a code from digits to `A` and marks of
each digit. -/
structure Pattern (r : Rack) (u : Job E) (A D : Type) where
  /-- The embedding assigning a bit position of the rack to each pair of mask and digit. -/
  bit : r.Mask × D ↪ r.Bit
  /-- The code sending each assignment of digits in `ZMod E.ℓ` to a value in `A`. -/
  code : (D → ZMod E.ℓ) → A
  /-- The grid point marking each digit in each row of the rack. -/
  mark : D → r.Row → Grid u.d

namespace Pattern
variable {D : Type} (P : r.Pattern u A D)

/-- The digits stored in the bits of `b` at the positions of the pattern. -/
def payload (b : r.Bits E) : r.Mask → D → ZMod E.ℓ :=
  fun i j => b (P.bit (i,j))

/-- The embedding of the digits into columns at the bit positions for the mask `i`. -/
def col (i : r.Mask) : D ↪ r.Col where
  toFun j := .inr (P.bit (i,j))
  inj' := fun _ _ h => congrArg Prod.snd (P.bit.injective (Sum.inr.inj h))

/-- The registry shift whose entries are the marks of the digits, supported on the columns of mask
`i`. -/
def shift (i : r.Mask) : r.Registry u := fun a =>
  Function.extend (P.col i) (fun j => P.mark j a.1) 0 a.2

theorem locate {i p} (h : P.shift i p ≠ 0) :
    ∃ j, p.2 = Sum.inr (P.bit (i,j)) ∧ P.mark j p.1 ≠ 0 := by
  unfold shift at h
  by_cases e : p.2 ∈ Set.range (P.col i)
  · obtain ⟨j,e⟩ := e
    rw [← e,(P.col i).injective.extend_apply] at h
    exact ⟨j,e.symm,h⟩
  rw [Function.extend_apply' _ _ _ e] at h
  exact (h rfl).elim

/-- The strip of the pattern with step `c`, hiding the pattern bits and reading codes of their
payload. -/
def strip (c : ℕ) : r.Strip u A where
  hide j := j ∈ Set.range P.bit
  sheet p i := P.code (P.payload p.2.1 i)
  shift := P.shift
  step := c

/-- The functions on the bit positions outside the range of the pattern into `ZMod E.ℓ`. -/
abbrev Residual := ({j // j ∉ Set.range P.bit} → ZMod E.ℓ)

open Classical in
/-- The equivalence splitting the bits into the payload digits and the residual bits. -/
def separate : r.Bits E ≃ (r.Mask → D → ZMod E.ℓ) × P.Residual :=
  (Equiv.piEquivPiSubtypeProd (· ∈ Set.range P.bit) _).trans
    ((((Equiv.ofInjective _ P.bit.injective).symm.arrowCongr (Equiv.refl _)).trans
      (Equiv.curry _ _ _)).prodCongr (Equiv.refl _))

theorem clear_same {p q : r.Packet u} (h : p.1 = q.1)
    (t : (P.separate p.2.1).2 = (P.separate q.2.1).2) (c) :
    (P.strip c).clear p = (P.strip c).clear q := by
  unfold Strip.clear
  refine Prod.ext h ?_
  dsimp only
  funext j
  split
  · rfl
  · exact congrFun t ⟨j,by assumption⟩

variable [Finite D]
omit [Finite D] in
theorem card_hide (c) :
    Nat.card {j // (P.strip c).hide j} = Nat.card r.Mask * Nat.card D := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofInjective _ P.bit.injective).symm

theorem ready [Finite A] [Nonempty A]
    (h : Cover P.code) {c} (d : c ∣ u.d) : (P.strip c).Ready := by
  have w : Uniform (fun p : r.Packet u => (p.1,P.separate p.2.1)) :=
    ((Uniform.equiv (Equiv.prodAssoc ..).symm).comp Uniform.fst).comp
      (Uniform.equiv ((Equiv.refl _).prodCongr P.separate))
  refine ⟨d, ((w.comp Uniform.snd).comp Uniform.fst).comp h.pi.uniform, ?_⟩
  have e : Uniform (fun p : r.Packet u =>
      ((p.1,(P.separate p.2.1).2), P.payload p.2.1)) :=
    (w.comp (Uniform.equiv ((Equiv.refl _).prodCongr (Equiv.prodComm ..)))).comp
      (Uniform.equiv (Equiv.prodAssoc ..).symm)
  refine (Indep.of_uniform e).of
    (fun _ _ z => P.clear_same (Prod.mk.inj z).1 (Prod.mk.inj z).2 _) ?_
  exact fun _ _ z => funext fun i => congrArg P.code (congrFun z i)

end Pattern
end Igneous.Rack
end OAI.NumberTheory.RankCircuits
