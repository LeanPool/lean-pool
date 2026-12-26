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

public import LeanPool.BinaryThreeWeight.Unrestricted
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Recover sums over individual column layers by an eight-point transform.
No condition here asks for an automorphism of the code. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted
open Finset Bias

/-- The three binary coordinates used to label layers. -/
abbrev B := Fin 3 → ZMod 2
/-- A binary linear functional on the three high coordinates. -/
abbrev Tag := B →ₗ[ZMod 2] ZMod 2
/-- A linear map of the three high coordinates into the nine-dimensional space. -/
abbrev Axis := B →ₗ[ZMod 2] V

/-- Column `i` restricts to tag `b` along `T`. -/
def tagged (A : Generator) (T : Axis) (b : Tag) (i : Position) : Prop :=
  ∀ t, A (T t) i = b t

open scoped Classical in
/-- The sum of signs at `x` over columns with tag `b`. -/
noncomputable def layer (A : Generator) (T : Axis) (b : Tag) (x : V) : ℤ :=
  ∑ i, if tagged A T b i then bitSign (A x i) else 0

open scoped Classical in
theorem layer_size (A : Generator) (T : Axis) (b : Tag) :
    layer A T b 0 = (univ.filter (tagged A T b)).card := by
  simp [layer,bitSign]

open scoped Classical in
private theorem one_column (A : Generator) (T : Axis) (b : Tag) (i : Position) :
    ∑ t : B, bitSign (A (T t) i) * bitSign (b t) =
      if tagged A T b i then 8 else 0 := by
  let l : Tag := (LinearMap.proj i).comp (A.comp T) + b
  have ort := orthogonal (G := B) l.toAddMonoidHom
  have n : Fintype.card B = 8 := by
    rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]; decide
  have tag : (∀ t, l.toAddMonoidHom t = 0) ↔ tagged A T b i := by
    apply forall_congr'
    intro t
    exact (by decide : ∀ a c : ZMod 2, a+c=0 ↔ a=c) (A (T t) i) (b t)
  have split (t : B) :
      bitSign (A (T t) i) * bitSign (b t) = sign (l.toAddMonoidHom t) :=
    (sign_add (A (T t) i) (b t)).symm
  simp_rw [split]
  rw [ort,n]
  simp only [tag]; simp

open scoped Classical in
theorem inversion (A : Generator) (T : Axis) (b : Tag) (x : V) :
    8 * layer A T b x = ∑ t, amplitude A (x+T t) * bitSign (b t) := by
  have split (i : Position) (t : B) : bitSign (A (x+T t) i) * bitSign (b t) =
      bitSign (A x i) * (bitSign (A (T t) i) * bitSign (b t)) := by
    rw [map_add,Pi.add_apply,← mul_assoc]
    exact congrArg (· * bitSign (b t)) (sign_add _ _)
  unfold layer amplitude
  simp_rw [sum_mul,split]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,one_column]
  split <;> ring

variable {g : V → ℤ} {A : Generator}

open scoped Classical in
/-- Actual amplitudes supply a single row of signs simultaneously for
every layer. This is the membership test in the direct search. -/
theorem Lift.row (h : Lift g A) (s : IsSign g) (T : Axis) (x : V)
    (off : ∀ t, x + T t ≠ 0) :
    ∃ a : B → ℤ, (∀ t, if g (x+T t) = 1 then a t = 0 else a t = 1 ∨ a t = -1) ∧
      ∀ b : Tag, layer A T b x = ∑ t, a t * bitSign (b t) := by
  let a (t : B) := amplitude A (x+T t) / 8
  have cases (t : B) :
      (amplitude A (x+T t) = 8*a t) ∧
      (if g (x+T t) = 1 then a t = 0 else a t = 1 ∨ a t = -1) := by
    have eq := h.square (x+T t)
    rw [ite_eq_right (off t)] at eq
    rcases s (x+T t) with e|e
    · rw [e] at eq
      have z : amplitude A (x+T t) = 0 := sq_eq_zero_iff.mp eq
      simp [e,a,z]
    · rw [e] at eq
      have w : (amplitude A (x+T t))^2 = (8:ℤ)^2 := eq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp w with k|k <;> norm_num [e,a,k]
  refine ⟨a,fun t => (cases t).2,fun b => ?_⟩
  have eq := inversion A T b x
  simp_rw [fun t => (cases t).1,mul_assoc,← mul_sum] at eq
  omega

open scoped Classical in
/-- The paired layer equality used for the lookup keys, including the
forced zero when the whole coset has sign +1. -/
theorem Lift.paired (h : Lift g A) (s : IsSign g) (T : Axis) (x : V)
    (off : ∀ t, x + T t ≠ 0) (l : Tag)
    (affine : ∀ t, g (x + T t) = g x * bitSign (l t)) (b : Tag) :
    layer A T (b+l) x = -g x * layer A T b x := by
  obtain ⟨a,ha,eq⟩ := h.row s T x off
  rw [eq,eq,mul_sum]
  apply sum_congr rfl
  intro t _
  have v := ha t
  by_cases z : g (x+T t) = 1
  · rw [ite_eq_left z] at v
    simp [v]
  have w := (s (x+T t)).resolve_left z
  rw [affine] at w
  have p : bitSign (l t) = -g x := by
    rcases s x with r|r <;> rw [r] at w ⊢ <;> omega
  have mult : bitSign ((b+l) t) = bitSign (b t) * bitSign (l t) :=
    sign_add _ _
  rw [mult,p]
  ring

open scoped Classical in
private theorem tag_sum (b : Tag) : 8 ∣ ∑ t, bitSign (b t) := by
  have h := orthogonal (G := B) b.toAddMonoidHom
  change 8 ∣ ∑ t, sign (b.toAddMonoidHom t)
  rw [h]
  split
  · rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]; decide
  exact dvd_zero _

open scoped Classical in
private theorem amp_mod (h : Lift g A) (s : IsSign g) (x : V) :
    16 ∣ amplitude A x - 4*(1 - g x) := by
  by_cases z : x = 0
  · subst x
    have t := h.square 0
    norm_num [amp,weight] at t ⊢
    omega
  have w := h.square x
  rw [ite_eq_right z] at w
  rcases s x with r|r
  · rw [r] at w ⊢
    have k : amplitude A x = 0 := sq_eq_zero_iff.mp w
    rw [k]; decide
  rw [r] at w ⊢
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (amplitude A x)^2 = (8:ℤ)^2 from w)
    with k|k <;> rw [k] <;> decide

open scoped Classical in
/-- This applies to the zero coset too. Together with the same assertion
at zero, it gives equal parities of the negative counts in every layer. -/
theorem Lift.layer_mod (h : Lift g A) (s : IsSign g) (T : Axis) (x : V)
    (l : Tag) (affine : ∀ t, g (x + T t) = g x * bitSign (l t)) (b : Tag) :
    4 ∣ layer A T b x - layer A T 0 x := by
  let m (t : B) := 4 * (bitSign (b t) - 1 - g x * (bitSign ((b+l) t) - bitSign (l t)))
  have div : 32 ∣ ∑ t, m t := by
    have c : 8 ∣ ∑ _ : B, (1:ℤ) := by
      rw [sum_const,card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin]
      decide
    unfold m
    rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_sub_distrib]
    exact mul_dvd_mul (dvd_refl 4) (dvd_sub (dvd_sub (tag_sum b) c)
      (dvd_mul_of_dvd_right (dvd_sub (tag_sum (b+l)) (tag_sum l)) _))
  have r (t : B) : 32 ∣ amplitude A (x+T t) * bitSign (b t) -
      amplitude A (x+T t) * bitSign ((0 : Tag) t) - m t := by
    have small : 2 ∣ bitSign (b t) - 1 := by unfold bitSign; split <;> decide
    have id : bitSign ((b+l) t) = bitSign (b t) * bitSign (l t) := sign_add _ _
    have eq : amplitude A (x+T t) * bitSign (b t) -
        amplitude A (x+T t) * bitSign ((0 : Tag) t) - m t =
        (amplitude A (x+T t) - 4*(1 - g (x+T t))) * (bitSign (b t) - 1) := by
      unfold m
      rw [id,affine,show bitSign ((0 : Tag) t) = 1 by rfl]
      ring
    rw [eq]
    exact mul_dvd_mul (amp_mod h s _) small
  have t := dvd_sum (s := univ) fun i _ => r i
  rw [sum_sub_distrib,sum_sub_distrib,← inversion,← inversion] at t
  omega

/-- The first high coordinate vector. -/
def e₁ : B := ![1,0,0]
/-- The second high coordinate vector. -/
def e₂ : B := ![0,1,0]
/-- The third high coordinate vector. -/
def e₃ : B := ![0,0,1]

open scoped Classical in
private noncomputable def octet : Fin 8 ≃ B := Equiv.ofBijective
    ![0,e₁,e₂,e₁+e₂,e₃,e₁+e₃,e₂+e₃,e₁+e₂+e₃] (by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      constructor
      · unfold Function.Injective
        decide +kernel
      rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]
      decide)

open scoped Classical in
private theorem eight (f : B → ℤ) : ∑ t, f t =
    f 0 + f e₁ + f e₂ + f (e₁+e₂) + f e₃ + f (e₁+e₃) + f (e₂+e₃) + f (e₁+e₂+e₃) := by
  rw [← Equiv.sum_comp octet f]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  change f 0 + (f e₁ + (f e₂ + (f (e₁+e₂) + (f e₃ + (f (e₁+e₃) +
    (f (e₂+e₃) + f (e₁+e₂+e₃))))))) = _
  simp only [add_assoc]

open scoped Classical in
private theorem select (a c d : ℤ) (ha : a = 8 ∨ a = -8)
    (hc : c = 8 ∨ c = -8) (hd : d = 8 ∨ d = -8) :
    ∃ l : Tag, a * bitSign (l e₁) = -8 ∧ c * bitSign (l e₂) = -8 ∧
      d * bitSign (l e₃) = -8 := by
  let z (n : ℤ) : ZMod 2 := if n = 8 then 1 else 0
  refine ⟨z a • LinearMap.proj 0 + z c • LinearMap.proj 1 + z d • LinearMap.proj 2,?_,?_,?_⟩
  all_goals simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  · rcases ha with rfl|rfl <;> simp [e₁,z,bitSign]
  · rcases hc with rfl|rfl <;> simp [e₂,z,bitSign]
  · rcases hd with rfl|rfl <;> simp [e₃,z,bitSign]

open scoped Classical in
/-- Under the normal form on the three-dimensional axis, reindexing the
layers by one translation leaves exactly two possible size profiles. -/
theorem Lift.sizes (h : Lift g A) (T : Axis) (inj : Function.Injective T)
    (axis : ∀ t, g (T t) = bitSign (t 0 + t 1 + t 2)) :
    ∃ (l : Tag) (r : ℤ), (r = 1 ∨ r = -1) ∧ ∀ b : Tag,
      layer A T (l+b) 0 = 6 - bitSign (b e₁) - bitSign (b e₂) - bitSign (b e₃) +
        r * bitSign (b (e₁+e₂+e₃)) := by
  let a (t : B) := amplitude A (T t)
  have sqr (t : B) (ne : t ≠ 0) : (a t)^2 = 32 - 32*bitSign (t 0 + t 1 + t 2) := by
    have nt : T t ≠ 0 := fun e => ne (inj (e.trans (map_zero T).symm))
    rw [show a t = amplitude A (T t) from rfl,h.square,axis,ite_eq_right nt,add_zero]
  have pos (t : B) (ne : t ≠ 0) (e : bitSign (t 0 + t 1 + t 2) = 1) : a t = 0 := by
    have p := sqr t ne
    rw [e] at p
    exact sq_eq_zero_iff.mp p
  have neg (t : B) (ne : t ≠ 0) (e : bitSign (t 0 + t 1 + t 2) = -1) :
      a t = 8 ∨ a t = -8 := by
    have p := sqr t ne
    rw [e] at p
    exact sq_eq_sq_iff_eq_or_eq_neg.mp p
  have z : a 0 = 48 := by simp [a,amp,weight,hammingNorm]
  have p₁ := pos (e₁+e₂) (by decide +kernel) (by decide +kernel)
  have p₂ := pos (e₁+e₃) (by decide +kernel) (by decide +kernel)
  have p₃ := pos (e₂+e₃) (by decide +kernel) (by decide +kernel)
  obtain ⟨l,h₁,h₂,h₃⟩ := select (a e₁) (a e₂) (a e₃)
    (neg _ (by decide +kernel) (by decide +kernel))
    (neg _ (by decide +kernel) (by decide +kernel))
    (neg _ (by decide +kernel) (by decide +kernel))
  have last : ∃ r : ℤ, (r = 1 ∨ r = -1) ∧
      a (e₁+e₂+e₃) * bitSign (l (e₁+e₂+e₃)) = 8*r := by
    rcases neg (e₁+e₂+e₃) (by decide +kernel) (by decide +kernel) with v|v <;>
      rw [v] <;> unfold bitSign <;> split <;> first
        | exact ⟨1, .inl rfl, rfl⟩
        | exact ⟨-1, .inr rfl, rfl⟩
  obtain ⟨r,hr,k⟩ := last
  refine ⟨l,r,hr,fun b => ?_⟩
  have eq := inversion A T (l+b) 0
  have step (t : B) : amplitude A (0+T t) * bitSign ((l+b) t) =
      a t * bitSign (l t) * bitSign (b t) := by
    have v : bitSign ((l+b) t) = bitSign (l t) * bitSign (b t) := sign_add _ _
    rw [v,zero_add,← mul_assoc]
  simp_rw [step] at eq
  rw [eight,z,p₁,p₂,p₃,h₁,h₂,h₃,k,map_zero,map_zero,show bitSign 0 = 1 by rfl] at eq
  apply mul_left_cancel₀ (by decide : (8 : ℤ) ≠ 0)
  rw [eq]
  ring

end LeanPool.BinaryThreeWeight.Unrestricted
