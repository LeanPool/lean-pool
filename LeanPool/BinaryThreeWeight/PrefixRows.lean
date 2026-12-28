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

public import LeanPool.BinaryThreeWeight.JointRows
import all LeanPool.BinaryThreeWeight.Moments
import all LeanPool.BinaryThreeWeight.Layers
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Normalize at an actual column and expose only the four small layers.
The output of this reduction still needs a finite table of refutations. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint
open Finset

/-- A binary linear functional on the six low coordinates. -/
abbrev Point := K →ₗ[ZMod 2] ZMod 2
open scoped Classical in
/-- A finite set of low points for each tag. -/
abbrev Prefix := Tag → Finset Point

/-- The tag is zero or one of the three coordinate projections. -/
def small (b : Tag) : Prop :=
  b = 0 ∨ b = LinearMap.proj 0 ∨ b = LinearMap.proj 1 ∨ b = LinearMap.proj 2

/-- The prescribed layer size for sign `s` and tag `b`. -/
def size (s : ℤ) (b : Tag) : ℤ :=
  6 - bitSign (b e₁) - bitSign (b e₂) - bitSign (b e₃) +
    s * bitSign (b (e₁+e₂+e₃))

open scoped Classical in
/-- Sum of the character values at `z` over layer `b`. -/
def coeff (P : Prefix) (z : K) (b : Tag) := ∑ v ∈ P b, bitSign (v z)

/-- An admissible row whose four small entries agree with the prefix coefficients. -/
def pinned (s : ℤ) (P : Prefix) (z : K) (r : Row) : Prop :=
  admissible s z r ∧ ∀ b, small b → r b = coeff P z b

open scoped Classical in
/-- A prefix with the required origin, sizes, pair restrictions and row completions. -/
structure Candidate (s : ℤ) (P : Prefix) : Prop where
  origin : 0 ∈ P 0
  number : ∀ b, small b → ((P b).card : ℤ) = size s b
  units : ∀ b, small b → ∀ u ∈ P b, ∀ v ∈ P b, ∀ j : Fin 6, u + v ≠ LinearMap.proj j
  pass : ∀ z, ∃ r, pinned s P z r

/-- This is a finite obligation. Only the entries at tags 0,1,2,4 matter. -/
def PrefixCheck (s : ℤ) := ∀ P : Prefix, Candidate s P → Refutes (pinned s P)

/-- Add column `i` of the generator to every column. -/
def translate (A : Generator) (i : Position) : Generator where
  toFun x j := A x j + A x i
  map_add' x y := by funext j; simp only [map_add,Pi.add_apply]; ac_rfl
  map_smul' c x := by funext j; simp [mul_add]

/-- The restriction of column `i` to the low coordinates. -/
def pt (A : Generator) (i : Position) : Point := (LinearMap.proj i).comp (A.comp low)

open scoped Classical in
/-- The positions of the columns with tag `b`. -/
noncomputable def fibre (A : Generator) (b : Tag) : Finset Position :=
  univ.filter (tagged A high b)

open scoped Classical in
/-- The point sets obtained by projecting each tagged set of columns. -/
noncomputable def projected (A : Generator) : Prefix :=
  fun b => (fibre A b).image (pt A)

private theorem twice (a : ZMod 2) : a+a=0 := by revert a; decide

private theorem kept {A : Generator} {l : Tag} {i : Position} (hi : tagged A high l i)
    (b : Tag) (j : Position) : tagged (translate A i) high b j ↔ tagged A high (l+b) j := by
  apply forall_congr'
  intro t
  change A (high t) j + A (high t) i = b t ↔ A (high t) j = l t + b t
  rw [hi]
  exact (by decide : ∀ a c d : ZMod 2, a+c=d ↔ a=c+d) _ _ _

theorem shift {A : Generator} {l : Tag} {i : Position} (hi : tagged A high l i)
    (z : K) (b : Tag) :
    rows (translate A i) 0 z b = rows A l z b * bitSign (A (low z) i) := by
  unfold rows layer
  rw [zero_add,sum_mul]
  apply sum_congr rfl
  intro j _
  by_cases t : tagged A high (l + b) j
  · rw [ite_eq_left ((kept hi b j).mpr t), ite_eq_left t]
    exact sign_add _ _
  · rw [ite_eq_right (mt (kept hi b j).mp t), ite_eq_right t, zero_mul]

open scoped Classical in
private theorem closed {A : Generator} {l : Tag} {i : Position} {s : ℤ}
    (hi : tagged A high l i) (ok : ∀ z, admissible s z (rows A l z)) (z : K) :
    admissible s z (rows (translate A i) 0 z) := by
  have u := ok z
  by_cases o : z = 0
  · subst z
    rw [admissible,ite_eq_left rfl] at u ⊢
    intro b
    rw [shift hi,map_zero,map_zero]
    simpa [bitSign] using u b
  rw [admissible,ite_eq_right o] at u ⊢
  obtain ⟨a,ha,w⟩ := u
  let k := bitSign (A (low z) i)
  refine ⟨fun t => a t * k,?_,?_⟩
  · intro t
    have v := ha t
    by_cases f : model (low z + high t) = 1 <;> simp only [f, ↓reduceIte] at v ⊢
    · simp [v]
    · rcases v with e|e <;> rw [e] <;> unfold k bitSign <;> split <;> decide
  · intro b
    rw [shift hi,w,sum_mul]
    apply sum_congr rfl
    intro t _
    exact mul_right_comm _ _ _

open scoped Classical in
private theorem separate_low {A : Generator} (i : Position)
    {b : Tag} {j k : Position} (hj : j ∈ fibre (translate A i) b)
    (hk : k ∈ fibre (translate A i) b) (x : V) :
    A x j + A x k = (pt (translate A i) j + pt (translate A i) k)
      ![x 0,x 1,x 2,x 3,x 4,x 5] := by
  let z : K := ![x 0,x 1,x 2,x 3,x 4,x 5]
  let t : B := ![x 6,x 7,x 8]
  have decomp : x = low z + high t := by
    funext r
    fin_cases r <;> simp [z,t,low,high]
  have same : A (high t) j = A (high t) k := by
    have e := ((mem_filter.mp hj).2 t).trans ((mem_filter.mp hk).2 t).symm
    exact add_right_cancel (show A (high t) j + A (high t) i =
      A (high t) k + A (high t) i from e)
  change _ = A (low z) j + A (low z) i + (A (low z) k + A (low z) i)
  conv_lhs => rw [decomp]
  rw [map_add,Pi.add_apply,Pi.add_apply,same,add_add_add_comm,twice,add_zero,
    add_add_add_comm (A (low z) j),twice,add_zero]

open scoped Classical in
private theorem inj_low {A : Generator} (h : Lift model A) (i : Position) (b : Tag) :
    Set.InjOn (pt (translate A i)) ↑(fibre (translate A i) b) := by
  intro j hj k hk eq
  by_contra ne
  obtain ⟨x,hx⟩ := h.separate j k ne
  have p := separate_low i hj hk x
  rw [eq,LinearMap.add_apply,twice] at p
  exact hx ((by decide : ∀ a c : ZMod 2, a+c=0 → a=c) _ _ p)

open scoped Classical in
private theorem positive_pair {A : Generator} {j k : Position} {f : Frequency}
    (lt : j < k) (e : hit A f j k) : 0 < pairs A f := by
  unfold pairs
  apply sum_pos' (fun _ _ => sum_nonneg (fun _ _ => by split <;> decide))
  refine ⟨j,mem_univ _,?_⟩
  apply sum_pos' (fun _ _ => by split <;> decide)
  exact ⟨k,mem_univ _,by rw [ite_eq_left ⟨lt,e⟩]; decide⟩

open scoped Classical in
private theorem no_unit {A : Generator} (h : Lift model A) (i : Position)
    (b : Tag) (u : Point) (hu : u ∈ projected (translate A i) b)
    (v : Point) (hv : v ∈ projected (translate A i) b)
    (r : Fin 6) : u + v ≠ LinearMap.proj r := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
  intro eq
  let d : Fin 9 := ⟨r.val,by omega⟩
  have hit0 : hit A (LinearMap.proj d) j k := by
    intro x
    rw [separate_low i hj hk,eq,LinearMap.proj_apply,LinearMap.proj_apply]
    unfold d
    fin_cases r <;> rfl
  have zero := model_no_units h d r.isLt
  rcases lt_trichotomy j k with lt|e|gt
  · exact (ne_of_gt (positive_pair lt hit0)) zero
  · subst k
    have p := hit0 (fun _ => 1)
    exact zero_ne_one (show (0 : ZMod 2) = 1 from (twice _).symm.trans p)
  · have rev : hit A (LinearMap.proj d) k j := fun x => (add_comm _ _).trans (hit0 x)
    exact (ne_of_gt (positive_pair gt rev)) zero

open scoped Classical in
theorem get_prefix {A : Generator} (h : Lift model A) :
    ∃ (s : ℤ) (P : Prefix) (D : Generator), (s = 1 ∨ s = -1) ∧
      Candidate s P ∧ ∀ z, pinned s P z (rows D 0 z) := by
  obtain ⟨l,s,hs,ok⟩ := admissible_of_lift h
  have start := ok 0
  rw [admissible,ite_eq_left rfl] at start
  have q := start 0
  rw [rows,map_zero,layer_size,add_zero] at q
  simp only [LinearMap.zero_apply,show bitSign 0 = 1 by rfl] at q
  have nz : 0 < (fibre A l).card := by unfold fibre; rcases hs with rfl|rfl <;> omega
  obtain ⟨i,hi⟩ := card_pos.mp nz
  have tag := (mem_filter.mp hi).2
  let D := translate A i
  have ok' := closed tag ok
  have eq (z : K) (b : Tag) : rows D 0 z b = coeff (projected D) z b := by
    rw [rows,zero_add,coeff,projected,sum_image (inj_low h i b)]
    unfold layer fibre
    rw [sum_filter]
    rfl
  have pinned' (z : K) : pinned s (projected D) z (rows D 0 z) :=
    ⟨ok' z,fun b _ => eq z b⟩
  refine ⟨s,projected D,D,hs,⟨?_,?_,fun b _ => no_unit h i b,fun z => ⟨_,pinned' z⟩⟩,pinned'⟩
  · apply mem_image.mpr
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,fun t => twice _⟩,?_⟩
    exact LinearMap.ext fun x => twice _
  · intro b _
    have a := ok' 0
    rw [admissible,ite_eq_left rfl] at a
    rw [projected,card_image_of_injOn (inj_low h i b)]
    have m := a b
    rw [rows,zero_add,map_zero,layer_size] at m
    exact m

theorem noColumns_of_prefix (a : PrefixCheck (-1)) (b : PrefixCheck 1) : NoColumns := by
  rintro ⟨A,h⟩
  obtain ⟨s,P,D,hs,c,mem⟩ := get_prefix h
  rcases hs with rfl|rfl
  · exact (b P c).sound D 0 mem
  · exact (a P c).sound D 0 mem

end LeanPool.BinaryThreeWeight.Unrestricted.Joint
