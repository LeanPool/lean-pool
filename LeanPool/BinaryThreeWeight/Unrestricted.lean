/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.BinaryThreeWeight.Projective
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A symmetry-free reduction on the genuine nine-dimensional message space.
The computational nonexistence check is separate from these kernel proofs. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted
open Finset Bias

/-- The binary vector space of dimension nine. -/
abbrev V := Fin 9 → ZMod 2
/-- A binary linear map from the nine-dimensional space to words of length 48. -/
abbrev Generator := V →ₗ[ZMod 2] Word
/-- A binary linear functional on the nine-dimensional space. -/
abbrev Frequency := V →ₗ[ZMod 2] ZMod 2

open scoped Classical in
/-- The integer sign taking zero to one and one to negative one. -/
def bitSign (b : ZMod 2) : ℤ := if b = 0 then 1 else -1
open scoped Classical in
/-- The character sum of `g` at the given frequency. -/
def transform (g : V → ℤ) (l : Frequency) := ∑ x, g x * bitSign (l x)
open scoped Classical in
/-- Sum of the signs of the 48 bits of the generated word. -/
def amplitude (A : Generator) (x : V) := ∑ i, bitSign (A x i)

open scoped Classical in
/-- All first derivatives must be quadratic. No group action is required. -/
structure Spectrum (g : V → ℤ) : Prop where
  zero : g 0 = 1
  pm : IsSign g
  cubic : ∀ u, IsQuad (diff g u)
  total : ∑ x, g x = -184
  frequencies : ∀ l : Frequency, ∃ n : ℤ, 0 ≤ n ∧ transform g l = 72 - 32*n

open scoped Classical in
/-- A realization of the signed square by 48 distinct nonzero linear forms. -/
structure Lift (g : V → ℤ) (A : Generator) : Prop where
  full : ∀ i, ∃ x, A x i ≠ 0
  separate : ∀ i j, i ≠ j → ∃ x, A x i ≠ A x j
  square : ∀ x, (amplitude A x)^2 = 32 - 32*g x + if x = 0 then 2304 else 0

/-- Existence of a spectrum and a generator lifting it. -/
def FiniteInstance : Prop := ∃ (g : V → ℤ) (A : Generator), Spectrum g ∧ Lift g A

open scoped Classical in
theorem card : Fintype.card V = 512 := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]; decide

theorem amp (A : Generator) (x : V) : amplitude A x = 48 - 2*(weight (A x) : ℤ) :=
  signed_eq (A x)

private def col (A : Generator) (i : Position) : Frequency where
  toFun x := A x i
  map_add' x y := by rw [map_add]; rfl
  map_smul' a x := by rw [map_smul]; rfl

/-- The sum of the two columns at positions `i` and `j` equals the functional `l`. -/
def hit (A : Generator) (l : Frequency) (i j : Position) : Prop :=
  ∀ x, A x i + A x j = l x

open scoped Classical in
private theorem pair_transform (A : Generator) (l : Frequency) (i j : Position) :
    ∑ x : V, bitSign (A x i) * bitSign (A x j) * bitSign (l x) =
      512 * (if hit A l i j then 1 else 0) := by
  let f := (col A i + col A j + l).toAddMonoidHom
  have e := orthogonal (G := V) f
  rw [card] at e
  have r (x : V) : sign (f x) = bitSign (A x i) * bitSign (A x j) * bitSign (l x) := by
    change sign (A x i + A x j + l x) = _
    rw [sign_add,sign_add]; rfl
  have z : (∀ x, f x = 0) ↔ hit A l i j := by
    apply forall_congr'
    intro x
    exact (by decide : ∀ a b : ZMod 2, a+b=0 ↔ a=b) (A x i + A x j) (l x)
  simp_rw [← r]
  rw [e]
  by_cases h : hit A l i j <;> simp [z,h]

open scoped Classical in
/-- Number of unordered pairs of distinct positions whose columns sum to `l`. -/
noncomputable def pairs (A : Generator) (l : Frequency) : ℤ :=
  ∑ i, ∑ j, if i < j ∧ hit A l i j then 1 else 0

open scoped Classical in
private theorem pairs_zero {g : V → ℤ} {A : Generator} (h : Lift g A) : pairs A 0 = 0 := by
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  rw [ite_eq_right]
  rintro ⟨lt,e⟩
  obtain ⟨x,hx⟩ := h.separate i j lt.ne
  exact hx ((by decide : ∀ a b : ZMod 2, a+b=0 → a=b) _ _ (e x))

open scoped Classical in
private theorem square_transform (A : Generator) (l : Frequency) :
    ∑ x, (amplitude A x)^2 * bitSign (l x) =
      512 * ((if l = 0 then 48 else 0) + 2 * pairs A l) := by
  let f (i j : Position) : ℤ := if i < j ∧ hit A l i j then 1 else 0
  have part (i j : Position) : (if hit A l i j then (1:ℤ) else 0) =
      (if i = j then (if l = 0 then 1 else 0) else 0) + f i j + f j i := by
    have swap : hit A l j i ↔ hit A l i j := forall_congr' fun x => by rw [add_comm]
    rcases lt_trichotomy i j with lt|e|lt
    · by_cases h : hit A l i j <;> simp [f,swap,h,lt.ne,lt,not_lt.mpr lt.le]
    · subst j
      have diag : hit A l i i ↔ l = 0 := by
        have b : ∀ x : ZMod 2, x+x=0 := by decide
        constructor
        · intro h; apply LinearMap.ext; intro x; exact (h x).symm.trans (b _)
        · intro h; subst l; exact fun x => b _
      simp [f,diag]
    · by_cases h : hit A l i j <;> simp [f,swap,h,lt.ne',lt,not_lt.mpr lt.le]
  have expand (x : V) : (amplitude A x)^2 * bitSign (l x) =
      ∑ i, ∑ j, bitSign (A x i) * bitSign (A x j) * bitSign (l x) := by
    simp only [← sum_mul,← mul_sum,amplitude,sq]
  simp_rw [expand]
  have reorder :
      (∑ x, ∑ i, ∑ j, bitSign (A x i) * bitSign (A x j) * bitSign (l x)) =
        ∑ i, ∑ j, ∑ x, bitSign (A x i) * bitSign (A x j) * bitSign (l x) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  have rev : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  rw [reorder]
  simp_rw [pair_transform,part]
  change _ = 512 * ((if l = 0 then 48 else 0) + 2 * ∑ i, ∑ j, f i j)
  by_cases h : l = 0 <;> simp [← mul_sum,sum_add_distrib,rev,h] <;> ring

open scoped Classical in
theorem Lift.spectrum_eq {g : V → ℤ} {A : Generator} (h : Lift g A) (l : Frequency) :
    transform g l = 72 - 32*(pairs A l + if l = 0 then 8 else 0) := by
  have chars : ∑ x : V, bitSign (l x) = if l = 0 then (512:ℤ) else 0 := by
    have t := orthogonal (G := V) l.toAddMonoidHom
    rw [card] at t
    have z : (∀ x, l.toAddMonoidHom x = 0) ↔ l = 0 :=
      ⟨fun e => LinearMap.ext e,fun e => by subst l; intro x; rfl⟩
    simp only [z] at t
    exact t
  have row (x : V) : (amplitude A x)^2 * bitSign (l x) =
      32 * bitSign (l x) - 32 * (g x * bitSign (l x)) +
        (if x = 0 then 2304 else 0) := by
    rw [h.square, add_mul, sub_mul,mul_assoc]
    by_cases z : x = 0
    · subst x; simp [bitSign]
    simp [z]
  have t := square_transform A l
  simp_rw [row] at t
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,chars] at t
  unfold transform
  by_cases e : l = 0
  · subst l
    simp only [ite_true, sum_ite_eq', mem_univ] at t ⊢
    omega
  simp only [ite_eq_right e, sum_ite_eq', mem_univ,ite_true] at t ⊢
  omega

open scoped Classical in
theorem Lift.total {g : V → ℤ} {A : Generator} (h : Lift g A) : ∑ x, g x = -184 := by
  have t := h.spectrum_eq 0
  rw [pairs_zero h] at t
  simpa [transform,bitSign] using t

open scoped Classical in
theorem Lift.bound {g : V → ℤ} {A : Generator} (h : Lift g A) (l : Frequency) :
    ∃ n : ℤ, 0 ≤ n ∧ transform g l = 72 - 32*n := by
  refine ⟨pairs A l + (if l = 0 then 8 else 0), add_nonneg ?_ (by split <;> decide),
      h.spectrum_eq l⟩
  unfold pairs
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  split <;> decide

open scoped Classical in
private theorem realization (C : Code) (dim : Module.finrank (ZMod 2) C = 9)
    (pr : Projective C) (hw : AllowedWeights C) : FiniteInstance := by
  let e : V ≃ₗ[ZMod 2] C := LinearEquiv.ofFinrankEq _ _ (by
    rw [dim,Module.finrank_fin_fun])
  let A : Generator := C.subtype.comp e.toLinearMap
  let g (x : V) := phase (e x)
  have lift : Lift g A := by
    constructor
    · intro i
      obtain ⟨u,h⟩ := pr.1 i
      obtain ⟨x,rfl⟩ := e.surjective u
      exact ⟨x,h⟩
    · intro i j ne
      obtain ⟨u,h⟩ := pr.2 i j ne
      obtain ⟨x,rfl⟩ := e.surjective u
      exact ⟨x,h⟩
    · intro x
      rw [amp]
      change (48 - 2 * (weight (e x).val : ℤ))^2 =
        32 - 32 * phase (e x) + if x = 0 then 2304 else 0
      by_cases z : x = 0
      · subst x; norm_num [phase,weight,hammingNorm]
      have ne : e x ≠ 0 := fun t => z (e.injective (t.trans (map_zero e).symm))
      rcases hw _ ne with w|w|w <;> norm_num [phase,z,w]
  refine ⟨g,A,⟨?_,fun x => phase_pm _,?_,lift.total,lift.bound⟩,lift⟩
  · simp [g,phase,weight,hammingNorm]
  intro u v
  refine ⟨fun x => polar (e u) (e v) (e x),?_,?_,?_⟩
  · intro x; dsimp only [polar]; split <;> simp
  · intro x y
    simp only [map_add,polar_add]
  · intro x
    have eq (z : V) : diff g u z = q (e u) (e z) := by simp only [diff,q,g,map_add]
    change diff g u x * diff g u (x+v) = diff g u 0 * diff g u (0+v) * polar (e u) (e v) (e x)
    simp only [eq,map_add,map_zero,zero_add]
    rw [difference hw]
    unfold q
    simp [phase,weight,hammingNorm]

open scoped Classical in
theorem Lift.injective {g : V → ℤ} {A : Generator} (h : Lift g A) (p : IsSign g) :
    Function.Injective A := by
  apply (injective_iff_map_eq_zero A).mpr
  intro x hx
  by_contra ne
  have t := h.square x
  rw [amp,hx,ite_eq_right ne] at t
  rcases p x with w|w <;> norm_num [weight,w] at t

open scoped Classical in
theorem Lift.allowed {g : V → ℤ} {A : Generator} (h : Lift g A) (p : IsSign g) :
    AllowedWeights A.range := by
  rintro ⟨_,x,rfl⟩ ne
  have nz : x ≠ 0 := by
    intro z
    exact ne (Subtype.ext (show A x = 0 by rw [z,map_zero]))
  have t := h.square x
  rw [amp,ite_eq_right nz] at t
  change weight (A x) = 20 ∨ weight (A x) = 24 ∨ weight (A x) = 28
  have b : weight (A x) ≤ 48 := by
    unfold weight hammingNorm
    exact (card_filter_le _ _).trans (by simp)
  have test : ∀ n : Fin 49, (48 - 2 * (n.val : ℤ))^2 = 0 ∨
      (48 - 2 * (n.val : ℤ))^2 = 64 → n.val = 20 ∨ n.val = 24 ∨ n.val = 28 := by decide
  apply test ⟨_,Nat.lt_succ_of_le b⟩
  dsimp only
  rcases p x with w|w <;> rw [w] at t <;> omega

/-- Exact reduction with no symmetry assumption and no numerical premise. -/
theorem exists_iff :
    (∃ C : Code, Module.finrank (ZMod 2) C = 9 ∧ Projective C ∧ AllowedWeights C) ↔
      FiniteInstance := by
  constructor
  · rintro ⟨C,dim,pr,hw⟩
    exact realization C dim pr hw
  rintro ⟨g,A,s,h⟩
  refine ⟨A.range,?_,⟨?_,?_⟩,h.allowed s.pm⟩
  · rw [LinearMap.finrank_range_of_inj (h.injective s.pm), Module.finrank_fin_fun]
  · intro i
    obtain ⟨x,hx⟩ := h.full i
    exact ⟨⟨A x,x,rfl⟩,hx⟩
  · intro i j ne
    obtain ⟨x,hx⟩ := h.separate i j ne
    exact ⟨⟨A x,x,rfl⟩,hx⟩

open scoped Classical in
/-- There are precisely 164 positive signs, including the zero message. -/
theorem Spectrum.plus_count {g : V → ℤ} (s : Spectrum g) : plus g = 164 := by
  have h := s.pm.total
  rw [card,s.total] at h
  omega

open scoped Classical in
/-- The single missing finite exclusion is equivalent to the sharp bound
for projective codes, even if some allowed weights are absent. -/
theorem maximum_iff :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧
      Module.finrank (ZMod 2) C = k} 8 ↔ ¬FiniteInstance := by
  rw [← exists_iff]
  constructor
  · rintro h ⟨C,dim,pr,hw⟩
    have le : 9 ≤ 8 := h.2 ⟨C,pr,hw,dim⟩
    omega
  intro noNine
  constructor
  · obtain ⟨d,_,w,_⟩ := Example8.example_spec
    exact ⟨_,Example8.projective,w,d⟩
  rintro _ ⟨C,pr,w,rfl⟩
  have le := dimension_le_nine C w
  have ne : Module.finrank (ZMod 2) C ≠ 9 := fun d => noNine ⟨C,d,pr,w⟩
  omega

end LeanPool.BinaryThreeWeight.Unrestricted
