/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Aero.Sector
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Chip.Syntax

/-! # Chipped signals as Laurent polynomials -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector
    Bose Device

namespace Spool
open Chip AddMonoidAlgebra

variable {R L α β : Type} [Field L]

open scoped Classical in
/-- Families indexed by `α` of Laurent polynomials in variables indexed by `R`. -/
abbrev Wires (R L α : Type) [Field L] := α → AddMonoidAlgebra L (R → ℤ)

open scoped Classical in
/-- Y_r (the row variable will be −Y_r). -/
def y (r : R) : Wires R L α := fun _ => single (Pi.single r 1) 1

open scoped Classical in
/-- Inverse variable. -/
def inv (r : R) : Wires R L α := fun _ => single (-Pi.single r 1) 1

open scoped Classical in
/-- The algebra map embedding functions on `α` as constant Laurent polynomials. -/
def feed : (α → L) →ₐ[L] Wires R L α :=
  AlgHom.pi (fun a => (Algebra.ofId L _).comp (Pi.evalAlgHom _ _ a))

open scoped Classical in
lemma feed_apply (z : α → L) (a : α) : feed (R:=R) z a = single 0 (z a) := rfl

open scoped Classical in
/-- The ring map from signals to wires, sending each variable `r` to `-y r`. -/
def route : Signal R L α →+* Wires R L α :=
  MvPolynomial.eval₂Hom feed.toRingHom fun r => -y r

open scoped Classical in
@[simp] lemma route_ofFun (z : α → L) :
    route (R:=R) (ofFun z) = feed z := by simp [route,ofFun]

open scoped Classical in
@[simp] lemma route_variableAt (r : R) :
    route (variableAt r : Signal R L α) = -y r := by simp [route,variableAt]

open scoped Classical in
/-- The algebra map pulling wires back along `f`. -/
def link (f : β → α) : Wires R L α →ₐ[L] Wires R L β :=
  AlgHom.pi fun b => Pi.evalAlgHom _ _ (f b)

open scoped Classical in
@[simp] lemma link_y (f : β → α) (r : R) : link (L:=L) f (y r) = y r := rfl
open scoped Classical in
@[simp] lemma link_inv (f : β → α) (r : R) : link (L:=L) f (inv r) = inv r := rfl

open scoped Classical in
lemma route_pull (f : β → α) (z : Signal R L α) :
    route (signalPull f z) = link f (route z) := by
  induction z using MvPolynomial.induction_on with
  | C a => simp [route,signalPull]; rfl
  | add _ _ h i => simp [h,i]
  | mul_X _ r h =>
    simp only [map_mul,h]
    simp [route,signalPull]

open scoped Classical in
/-- Uses only these row variables. -/
def Uses (s : Set R) (x : Wires R L α) :=
  ∀ r ∉ s, ∀ a m, m r ≠ 0 → (x a).coeff m = 0

variable {s t : Set R} {x z : Wires R L α}

open scoped Classical in
lemma uses_feed (s : Set R) (x : α → L) : Uses s (feed x) := by
  intro r _ a m h
  simp [feed_apply,show (0 : R → ℤ) ≠ m from fun e => h (by rw [← e]; rfl)]

open scoped Classical in
lemma uses_one (s : Set R) : Uses s (1 : Wires R L α) := by
  simpa using uses_feed s (1 : α → L)

open scoped Classical in
lemma uses_y {r} (h : r ∈ s) : Uses s (y r : Wires R L α) := by
  intro p hp a m hm
  have : (Pi.single r 1 : R → ℤ) ≠ m := fun e =>
      hm (by rw [← e]; exact Pi.single_eq_of_ne (ne_of_mem_of_not_mem h hp).symm _)
  simp [y,this]

open scoped Classical in
lemma uses_inv {r} (h : r ∈ s) : Uses s (inv r : Wires R L α) := by
  intro p hp a m hm
  have : (-Pi.single r 1 : R → ℤ) ≠ m := fun e =>
      hm (by rw [← e]; simp [(ne_of_mem_of_not_mem h hp).symm])
  simp [inv,this]

open scoped Classical in
lemma Uses.neg (h : Uses s x) : Uses s (-x) := by
  intro r hr a m hm
  simp [h r hr a m hm]

open scoped Classical in
lemma Uses.add (h : Uses s x) (g : Uses s z) : Uses s (x+z) := by
  intro r hr a m hm
  simp [h r hr a m hm,g r hr a m hm]

open scoped Classical in
lemma Uses.mul (h : Uses s x) (g : Uses s z) : Uses s (x*z) := by
  intro r hr a m hm
  rw [Pi.mul_apply,coeff_mul_apply_left]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hd0 : d r = 0 := not_not.mp fun e => Finsupp.mem_support_iff.mp hd (h r hr a d e)
  dsimp only
  rw [g r hr a _ (by simpa [hd0] using hm),mul_zero]

open scoped Classical in
lemma Uses.pow (h : Uses s x) (n : ℕ) : Uses s (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact uses_one _
  | succ n ih => rw [pow_succ]; exact ih.mul h

open scoped Classical in
lemma uses_route {p : Signal R L α} (h : vars p ⊆ s) : Uses s (route p) := by
  let e : R → Wires R L α := fun r => if r ∈ s then -y r else 1
  unfold route
  rw [MvPolynomial.eval₂Hom_congr' (g₂:=e) rfl (fun r hr _ => by simp [e,h hr]) rfl]
  clear h
  induction p using MvPolynomial.induction_on with
  | C a => simpa using uses_feed s a
  | add _ _ h i => rw [map_add]; exact h.add i
  | mul_X _ r h =>
    rw [map_mul,MvPolynomial.eval₂Hom_X']
    refine h.mul ?_
    unfold e
    split
    · exact (uses_y ‹_›).neg
    · exact uses_one _

open scoped Classical in
/-- Evaluation: total constant coefficient. -/
def echo [Finite α] : Wires R L α →ₗ[L] L where
  toFun x := ∑ᶠ a, (x a).coeff 0
  map_add' x z := by
      let := Fintype.ofFinite α; simp [finsum_eq_sum_of_fintype,Finset.sum_add_distrib]
  map_smul' c x := by let := Fintype.ofFinite α; simp [finsum_eq_sum_of_fintype,Finset.mul_sum]

open scoped Classical in
lemma echo_sum [Fintype α] (x : Wires R L α) :
    echo x = ∑ a, (x a).coeff 0 := finsum_eq_sum_of_fintype _

variable [Finite α] [Finite β]

open scoped Classical in
lemma echo_feed (x : α → L) :
    echo (R:=R) (feed x) = readAll α x := by
  let := Fintype.ofFinite α
  simp [echo_sum,feed_apply,readAll_sum]

open scoped Classical in
lemma echo_link (f : β ≃ α) (x : Wires R L α) :
    echo (link f x) = echo x := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [echo_sum,echo_sum]
  exact f.sum_comp fun a => (x a).coeff 0

open scoped Classical in
lemma echo_prod {w : Wires R L β}
    (h : Uses s x) (g : Uses t w) (d : Disjoint s t) :
    echo (link Prod.fst x * link Prod.snd w) = echo x * echo w := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [echo_sum,echo_sum,echo_sum,Fintype.sum_prod_type,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change (x a * w b).coeff 0 = _
  rw [coeff_mul_apply_left,Finsupp.sum,Finset.sum_eq_single 0]
  · simp
  · intro m hm hn
    obtain ⟨r,hr⟩ : ∃ r, m r ≠ 0 := Function.ne_iff.mp hn
    have hs : r ∈ s := not_not.mp fun h' => Finsupp.mem_support_iff.mp hm (h r h' a m hr)
    rw [g r (Set.disjoint_left.mp d hs) b _ (by simpa using hr),mul_zero]
  · simp only [Finsupp.mem_support_iff, ne_eq, Decidable.not_not, neg_zero, add_zero, mul_eq_zero];
        exact Or.inl

open Polynomial

variable {r : R}

open scoped Classical in
lemma echo_letter (h : Uses s x) (hr : r ∉ s) (i e : ℕ) :
    echo (x * (y r^i * inv r^e)) = echo (x * ((Polynomial.X^i).coeff e)) := by
  let := Fintype.ofFinite α
  rw [echo_sum,echo_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold y inv
  rw [Pi.mul_apply,Pi.mul_apply,Pi.pow_apply,Pi.pow_apply,single_pow,single_pow,single_mul_single,
    coeff_mul_single_apply,coeff_X_pow]
  split
  · subst e; simp
  · rw [h r hr a _ (by simp; omega)]
    simp

open scoped Classical in
lemma echo_fresh (h : Uses s x) (g : Uses s z) (hr : r ∉ s) (i j e : ℕ) :
    echo (x * (y r^i * (z+y r)^j * inv r^e)) =
      echo (x * ((Polynomial.X^i * (C z + Polynomial.X)^j).coeff e)) := by
  induction j generalizing i x with
  | zero => simpa only [pow_zero,mul_one] using echo_letter h hr i e
  | succ j ih =>
    rw [pow_succ, pow_succ,
      show x * (y r^i * ((z+y r)^j * (z+y r)) * inv r^e) =
        x*z * (y r^i * (z+y r)^j * inv r^e) + x * (y r^(i+1) * (z+y r)^j * inv r^e) by ring,
      map_add,ih (h.mul g),ih h,
      show Polynomial.X^i * ((C z + Polynomial.X)^j * (C z + Polynomial.X)) =
        C z * (Polynomial.X^i * (C z + Polynomial.X)^j) +
        Polynomial.X^(i+1) * (C z + Polynomial.X)^j by ring,
      Polynomial.coeff_add, coeff_C_mul,mul_add,map_add,mul_assoc]

end Spool
end OAI.NumberTheory.RankCircuits.Aero
