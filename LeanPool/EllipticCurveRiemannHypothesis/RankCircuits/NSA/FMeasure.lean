/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.Analysis.Real.Sqrt

/-!
# Standard side of internal discrete measure calculus

Finite-support nonnegative weights organized around the positive
linear functional, so e.g. expectation of bind computes directly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open scoped Classical in
/-- A finite-support measure on `I`: a linear, monotone functional on real functions that depends
only on values over a finite set. -/
@[ext] structure FMeasure (I : Type u) where
  /-- The value of the finite-support measure on a real function on `I`. -/
  eval : (I → ℝ) → ℝ
  eval_add (f g) : eval (fun i => f i + g i) = eval f + eval g
  eval_mul (a : ℝ) (f) : eval (fun i => a * f i) = a * eval f
  mono {f g} : (∀ i, f i ≤ g i) → eval f ≤ eval g
  finite_support : ∃ s : Finset I, ∀ f g, (∀ i ∈ s, f i = g i) → eval f = eval g

variable {I : Type u} {J : Type v}

namespace FMeasure

section

variable (μ : FMeasure I)

open scoped Classical in
/-- The total mass of `μ`, its integral of the constant `1`. -/
def mass := μ.eval (fun _ => 1)

open scoped Classical in
@[simp] theorem eval_one : μ.eval (fun _ => 1) = μ.mass := rfl

open scoped Classical in
theorem eval_const (c : ℝ) : μ.eval (fun _ => c) = μ.mass * c := by
  rw [mul_comm]
  simpa using μ.eval_mul c (fun _ => 1)

open scoped Classical in
@[simp] theorem eval_zero : μ.eval (fun _ => 0) = 0 := by rw [eval_const, mul_zero]

open scoped Classical in
theorem nonneg {f} (hf : ∀ i, 0 ≤ f i) : 0 ≤ μ.eval f :=
  μ.eval_zero ▸ μ.mono (f:=fun _ => 0) hf

open scoped Classical in
theorem mass_nonneg : 0 ≤ μ.mass := μ.nonneg (fun _ => zero_le_one)

open scoped Classical in
theorem eval_neg (f) : μ.eval (fun i => -f i) = -μ.eval f := by
  simpa using μ.eval_mul (-1) f

open scoped Classical in
theorem eval_sub (f g) : μ.eval (fun i => f i - g i) = μ.eval f - μ.eval g := by
  simp only [sub_eq_add_neg, eval_add, eval_neg]

open scoped Classical in
theorem eval_sum (s : Finset J) (f : I → J → ℝ) :
    μ.eval (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, μ.eval (fun i => f i j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s na ih => simp [na, eval_add, ih]

open scoped Classical in
/-- The weight of `μ` at `i`, its integral of the indicator of `i`. -/
def weight (i : I) := μ.eval fun x => if i = x then 1 else 0

open scoped Classical in
theorem weight_nonneg (i : I) : 0 ≤ μ.weight i :=
  μ.nonneg (fun _ => by
      split
      · exact zero_le_one
      · exact le_rfl)

open scoped Classical in
/-- Support, constructed using the finite-support property. -/
def supp : Finset I := μ.finite_support.choose.filter (fun i => μ.weight i ≠ 0)

open scoped Classical in
theorem mem_supp_iff {i} : i ∈ μ.supp ↔ μ.weight i ≠ 0 := by
  rw [supp, Finset.mem_filter, and_iff_right_iff_imp]
  contrapose
  intro h
  rw [weight, μ.finite_support.choose_spec _ (fun _ => 0), eval_zero]
  intro j hj
  exact ite_eq_right (fun e : i = j => h (e ▸ hj))

open scoped Classical in
theorem mem_supp_iff_pos {i} : i ∈ μ.supp ↔ 0 < μ.weight i := by
  rw [mem_supp_iff, (μ.weight_nonneg i).lt_iff_ne, ne_comm]

open scoped Classical in
theorem spike (i : I) (c : ℝ) :
    μ.eval (fun x => if i = x then c else 0) = μ.weight i * c := by
  rw [mul_comm, weight, ← eval_mul]
  simp [mul_ite]

open scoped Classical in
theorem eval_eq (f) : μ.eval f = ∑ i ∈ μ.supp, μ.weight i * f i := by
  let s := μ.finite_support.choose
  suffices μ.eval f = ∑ i ∈ s, μ.weight i * f i by
    rw [this, supp, Finset.sum_filter]
    exact Finset.sum_congr rfl (fun i _ => by split <;> simp_all only [not_not, zero_mul])
  simp_rw [← μ.spike]
  rw [← μ.eval_sum s (fun x i => if i = x then f i else 0)]
  refine μ.finite_support.choose_spec _ _ ?_
  intro x hx
  simp [s, hx]

open scoped Classical in
theorem eval_eq_of_subset {s : Finset I} (hs : μ.supp ⊆ s) (f) :
    μ.eval f = ∑ i ∈ s, μ.weight i * f i := by
  rw [eval_eq]
  exact Finset.sum_subset hs fun i _ hi => by
    rw [mem_supp_iff, not_not] at hi; rw [hi,zero_mul]

open scoped Classical in
theorem mono_on {f g} (h : ∀ i ∈ μ.supp, f i ≤ g i) : μ.eval f ≤ μ.eval g := by
  rw [eval_eq, eval_eq]
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (μ.weight_nonneg i))

open scoped Classical in
theorem mono_on_strict {f g} (h : ∀ i ∈ μ.supp, f i ≤ g i)
    (s : ∃ i ∈ μ.supp, f i < g i) : μ.eval f < μ.eval g := by
  rw [eval_eq, eval_eq]
  obtain ⟨j,hj,v⟩ := s
  exact Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (μ.weight_nonneg i))
    ⟨j,hj,mul_lt_mul_of_pos_left v (μ.mem_supp_iff_pos.mp hj)⟩

open scoped Classical in
theorem congr {f g} (h : ∀ i ∈ μ.supp, f i = g i) : μ.eval f = μ.eval g :=
  (μ.mono_on fun i hi => (h i hi).le).antisymm (μ.mono_on fun i hi => (h i hi).ge)

open scoped Classical in
theorem supp_nonempty_iff : μ.supp.Nonempty ↔ 0 < μ.mass := by
  constructor
  · rintro ⟨i,hi⟩
    rw [← μ.eval_zero, ← μ.eval_one]
    exact μ.mono_on_strict (fun _ _ => zero_le_one) ⟨i,hi,zero_lt_one⟩
  · intro h
    contrapose! h
    rw [mass, eval_eq, h]
    simp

open scoped Classical in
theorem eval_comm (ν : FMeasure J) (f : I → J → ℝ) :
    μ.eval (fun i => ν.eval (f i)) = ν.eval (fun j => μ.eval (fun i => f i j)) := by
  simp_rw [μ.eval_eq, ν.eval_sum, ν.eval_mul]

open scoped Classical in
theorem cs (f g : I → ℝ) :
    μ.eval (fun i => f i * g i) ^ 2 ≤
      μ.eval (fun i => f i ^ 2) * μ.eval (fun i => g i ^ 2) := by
  simp_rw [eval_eq]
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (μ.weight_nonneg i) (sq_nonneg _))
    (fun i _ => mul_nonneg (μ.weight_nonneg i) (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))

end

open scoped Classical in
theorem eq_of_weight {μ ν : FMeasure I} (h : ∀ i, μ.weight i = ν.weight i) : μ = ν := by
  have e : μ.supp = ν.supp := Finset.ext fun i => by simp only [mem_supp_iff, h]
  ext f
  rw [eval_eq, eval_eq, e]
  simp_rw [h]

open scoped Classical in
/-- The counting measure on the finite set `s`. -/
def count (s : Finset I) : FMeasure I where
  eval f := ∑ i ∈ s, f i
  eval_add _ _ := Finset.sum_add_distrib
  eval_mul _ _ := (Finset.mul_sum ..).symm
  mono h := Finset.sum_le_sum (fun i _ => h i)
  finite_support := ⟨s,fun _ _ => Finset.sum_congr rfl⟩

open scoped Classical in
@[simp] theorem eval_count (s : Finset I) (f) :
    (count s).eval f = ∑ i ∈ s, f i := rfl

open scoped Classical in
@[simp] theorem mass_count (s : Finset I) : (count s).mass = s.card := by simp [mass]

open scoped Classical in
theorem weight_count (s : Finset I) (i : I) :
    (count s).weight i = if i ∈ s then 1 else 0 := by simp [weight]

open scoped Classical in
@[simp] theorem supp_count (s : Finset I) : (count s).supp = s := by
  ext; simp [mem_supp_iff, weight_count]

open scoped Classical in
/-- The Dirac measure at `i`. -/
def dirac (i : I) : FMeasure I where
  eval f := f i
  eval_add _ _ := rfl
  eval_mul _ _ := rfl
  mono h := h i
  finite_support := ⟨{i},fun _ _ h => h i (by simp)⟩

open scoped Classical in
@[simp] theorem eval_dirac (i : I) (f) : (dirac i).eval f = f i := rfl
open scoped Classical in
@[simp] theorem mass_dirac (i : I) : (dirac i).mass = 1 := rfl

open scoped Classical in
/-- The composite of `μ` with the family of measures `ν`. -/
def bind (μ : FMeasure I) (ν : I → FMeasure J) : FMeasure J where
  eval f := μ.eval (fun i => (ν i).eval f)
  eval_add _ _ := by simp only [eval_add]
  eval_mul _ _ := by simp only [eval_mul]
  mono h := μ.mono fun i => (ν i).mono h
  finite_support :=
    ⟨μ.supp.biUnion fun i => (ν i).supp,
     fun _ _ h => μ.congr fun i hi => (ν i).congr fun j hj =>
       h j (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)⟩

open scoped Classical in
@[simp] theorem eval_bind (μ : FMeasure I) (ν : I → FMeasure J) (f) :
    (μ.bind ν).eval f = μ.eval (fun i => (ν i).eval f) := rfl

open scoped Classical in
theorem weight_bind (μ : FMeasure I) (ν : I → FMeasure J) (j : J) :
    (μ.bind ν).weight j = μ.eval fun i => (ν i).weight j := rfl

open scoped Classical in
@[simp] theorem mass_bind (μ : FMeasure I) (ν : I → FMeasure J) :
    (μ.bind ν).mass = μ.eval fun i => (ν i).mass := rfl

open scoped Classical in
/-- The pushforward of `μ` along `g`. -/
def map (μ : FMeasure I) (g : I → J) : FMeasure J := μ.bind fun i => dirac (g i)

open scoped Classical in
@[simp] theorem eval_map (μ : FMeasure I) (g : I → J) (f) :
    (μ.map g).eval f = μ.eval (fun i => f (g i)) := rfl

open scoped Classical in
@[simp] theorem mass_map (μ : FMeasure I) (g : I → J) : (μ.map g).mass = μ.mass := rfl

open scoped Classical in
/-- The product of the measures `μ` and `ν`. -/
def prod (μ : FMeasure I) (ν : FMeasure J) : FMeasure (I × J) :=
  μ.bind fun i => ν.map (Prod.mk i)

open scoped Classical in
@[simp] theorem eval_prod (μ : FMeasure I) (ν : FMeasure J) (f) :
    (μ.prod ν).eval f = μ.eval (fun i => ν.eval (fun j => f (i,j))) := rfl

open scoped Classical in
@[simp] theorem mass_prod (μ : FMeasure I) (ν : FMeasure J) :
    (μ.prod ν).mass = μ.mass * ν.mass := by simp [prod, eval_const]

open scoped Classical in
/-- The measure `μ` with density `w`, given that `w` is nonnegative on the support of `μ`. -/
def density (μ : FMeasure I) (w : I → ℝ) (h : ∀ i ∈ μ.supp, 0 ≤ w i) : FMeasure I where
  eval f := μ.eval (fun i => w i * f i)
  eval_add _ _ := by simp only [mul_add, eval_add]
  eval_mul _ _ := by rw [← eval_mul]; exact congrArg _ (funext fun _ => mul_left_comm ..)
  mono k := μ.mono_on fun i hi => mul_le_mul_of_nonneg_left (k i) (h i hi)
  finite_support := ⟨μ.supp, fun _ _ e => μ.congr fun i hi => by rw [e i hi]⟩

open scoped Classical in
@[simp] theorem eval_density (μ : FMeasure I) (w) (h) (f) :
    (μ.density w h).eval f = μ.eval (fun i => w i * f i) := rfl

open scoped Classical in
@[simp] theorem mass_density (μ : FMeasure I) (w) (h) :
    (μ.density w h).mass = μ.eval w := by simp [mass]

open scoped Classical in
theorem weight_density (μ : FMeasure I) (w) (h) (i) :
    (μ.density w h).weight i = μ.weight i * w i := by
  rw [← spike, weight, eval_density]
  refine congrArg _ (funext fun j => ?_)
  by_cases e : i = j <;> simp [e]

end FMeasure

open scoped Classical in
/-- Finite-support probability. -/
structure FProb (I : Type u) extends FMeasure I where
  mass_eq_one : toFMeasure.mass = 1

open scoped Classical in
attribute [simp] FProb.mass_eq_one

open scoped Classical in
/-- The probability measure obtained by scaling `μ` by the inverse of its positive mass. -/
def FMeasure.normalize (μ : FMeasure I) (h : 0 < μ.mass) : FProb I where
  toFMeasure := μ.density (fun _ => μ.mass⁻¹) (fun _ _ => (inv_pos.mpr h).le)
  mass_eq_one := by rw [mass_density, eval_const, mul_inv_cancel₀ h.ne']

open scoped Classical in
theorem FMeasure.eval_normalize (μ : FMeasure I) (h : 0 < μ.mass) (f) :
    (μ.normalize h).eval f = μ.eval f / μ.mass := by
  rw [div_eq_inv_mul]
  exact μ.eval_mul _ _

namespace FProb

open scoped Classical in
@[simp] theorem eval_const (P : FProb I) (c : ℝ) :
    P.eval (fun _ => c) = c := by rw [FMeasure.eval_const,mass_eq_one,one_mul]

open scoped Classical in
theorem supp_nonempty (P : FProb I) : P.supp.Nonempty :=
  P.supp_nonempty_iff.mpr (by simp)

open scoped Classical in
/-- The Dirac probability measure at `i`. -/
def dirac (i : I) : FProb I := ⟨.dirac i,rfl⟩

open scoped Classical in
/-- The pushforward of the finite probability `P` along `g`. -/
def map (P : FProb I) (g : I → J) : FProb J :=
  ⟨P.toFMeasure.map g,P.mass_eq_one⟩

open scoped Classical in
/-- The composite of the finite probability `P` with the family `Q`. -/
def bind (P : FProb I) (Q : I → FProb J) : FProb J :=
  ⟨P.toFMeasure.bind (fun i => (Q i).toFMeasure), by simp⟩

open scoped Classical in
/-- The product of two finite probabilities. -/
def prod (P : FProb I) (Q : FProb J) : FProb (I × J) :=
  ⟨P.toFMeasure.prod Q.toFMeasure, by simp⟩

open scoped Classical in
/-- The uniform probability on a nonempty finite set `s`. -/
def uniform (s : Finset I) (h : s.Nonempty) : FProb I :=
  (FMeasure.count s).normalize <| by
    rw [FMeasure.mass_count]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr h)

open scoped Classical in
theorem eval_uniform (s : Finset I) (h : s.Nonempty) (f) :
    (uniform s h).eval f = (∑ i ∈ s, f i) / s.card := by
  rw [uniform, FMeasure.eval_normalize, FMeasure.eval_count, FMeasure.mass_count]

end FProb

end OAI.NumberTheory.RankCircuits.NSA
