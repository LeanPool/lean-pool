/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Burke.Flag

/-! # Sums, products and determinants of ok elements -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open scoped Classical in
/-- Rules of availability (instantiate at center in `Gas.furnace`). -/
structure Fuel (A : Type) [CommRing A] where
  /-- The predicate that an element of `A` is available at a given real level. -/
  ok : ℝ → A → Prop
  zero a : ok a 0
  one : ok 0 1
  neg {a x} : ok a x → ok a (-x)
  add {a x y} : ok a x → ok a y → ok a (x+y)
  mul {a b x y} : ok a x → ok b y → ok (a+b) (x*y)

namespace Fuel

variable {A ι : Type} [CommRing A] (f : Fuel A)

open scoped Classical in
lemma sum {a} (s : Finset ι) {x : ι → A} (h : ∀ i ∈ s, f.ok a (x i)) :
    f.ok a (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => f.add) (f.zero _) h

open scoped Classical in
lemma prod (s : Finset ι) {a : ι → ℝ} {x : ι → A} (h : ∀ i ∈ s, f.ok (a i) (x i)) :
    f.ok (∑ i ∈ s, a i) (∏ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty,Finset.prod_empty]; exact f.one
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    exact f.mul (h i (by simp)) (ih (fun _ hj => h _ (by simp [hj])))

open scoped Classical in
lemma pow {a} {x : A} (h : f.ok a x) (n : ℕ) : f.ok (a*n) (x^n) := by
  induction n with
  | zero => simpa using f.one
  | succ n ih => rw [pow_succ,Nat.cast_succ,mul_add,mul_one]; exact f.mul ih h

open scoped Classical in
/-- Pay column scores; determinant gets sum. -/
lemma det [Fintype ι] [DecidableEq ι] (B : Matrix ι ι A) {a : ι → ℝ}
    (h : ∀ j i, f.ok (a i) (B j i)) : f.ok (∑ i, a i) B.det := by
  rw [Matrix.det_apply]
  refine f.sum _ fun p _ => ?_
  have term := f.prod Finset.univ (fun i _ => h (p i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e | e
  · simpa [e]
  · simpa [e] using f.neg term

end Fuel

variable {σ : Type} [Fintype σ]
variable {K : Type} [CommRing K]

open scoped Classical in
/-- Score on monomials induced by variable scores. -/
def linear (s : σ → ℝ) : (σ →₀ ℕ) →+ ℝ where
  toFun a := ∑ i, s i * a i
  map_zero' := by simp
  map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]

open scoped Classical in
theorem linear_one (s : σ → ℝ) (i : σ) : linear s (Finsupp.single i 1) = s i := by
  simp [linear,Finsupp.single_apply]

open MvPolynomial

open scoped Classical in
lemma Fuel.mon (f : Fuel (MvPolynomial σ K)) {s}
    (h : ∀ i, f.ok (s i) (X i)) (a : σ →₀ ℕ) :
    f.ok (linear s a) (monomial a 1) := by
  rw [monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (by simp)]
  exact f.prod Finset.univ (fun i _ => f.pow (h i) _)

namespace Flag

open Burke Route
variable {F : Fleet} (k : F.I) (r : Route (F.c k).l (F.c k).m (F.c k).n)

open scoped Classical in
lemma path_at_y (i : (F.c k).Col) (j : (F.c k).Row) :
    path k r (F.y k j i) = if r.y i j then 1 else 0 := by
  rw [path,tracks,sum_apply]
  have miss (a : r.Node) : xw k r a a (F.y k j i) = 0 := by
    rw [xw]
    split <;> simp [Fleet.x,Fleet.y,Chunk.x,Chunk.y]
  simp only [add_apply, miss, zero_add]
  simp only [Equiv.Perm.one_apply, yw,
    Finsupp.single_apply, Fleet.y, Chunk.y, Sigma.mk.injEq, heq_eq_eq, true_and,
    Sum.inr.injEq, Prod.mk.injEq]
  by_cases h : r.y i j
  · let a : r.Node := ⟨i,j,h⟩
    rw [ite_eq_left h,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [ite_eq_left (And.intro ((r.row_eq a j).mp h).symm (show i = a.val from rfl))]
    · exact fun b _ ne => ite_eq_right fun e => ne (Subtype.ext e.2.symm)
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun b _ => ite_eq_right (by
      rintro ⟨rfl,rfl⟩; exact h (r.row_mem b))

open scoped Classical in
lemma path_at_x (i : (F.c k).Col) (j : (F.c k).Lane) :
    path k r (F.x k i j) = if r.x i j then 1 else 0 := by
  rw [path,tracks,sum_apply]
  have miss (a : r.Node) : yw k r a a (F.x k i j) = 0 := by
    simp [yw,Fleet.x,Fleet.y,Chunk.x,Chunk.y]
  simp only [add_apply, Equiv.Perm.one_apply, miss,add_zero]
  by_cases h : r.x i j
  · let a : r.Node := ⟨i,r.link h⟩
    have mark : r.Mark a := ⟨j,h⟩
    rw [ite_eq_left h,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [xw,dite_eq_left mark,(lane_eq mark j).mp h,Finsupp.single_eq_same]
    · intro b _ ne
      have : b.val ≠ i := fun e => ne (Subtype.ext e)
      rw [xw]; split <;> simp [Fleet.x,Chunk.x,this]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [xw]; split
    · rename_i hb
      rw [Finsupp.single_apply,ite_eq_right]
      simp only [Fleet.x,Chunk.x,Sigma.mk.injEq, heq_eq_eq,true_and,
        Sum.inl.injEq, Prod.mk.injEq]
      rintro ⟨rfl,rfl⟩; exact h (lane_mem hb)
    · rfl

open scoped Classical in
lemma path_out (k' : F.I) (ne : k ≠ k') (s : (F.c k').Slot) :
    path k r ⟨k',s⟩ = 0 := by
  rw [path,tracks,sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [add_apply,xw,yw]
  split <;> simp [Fleet.x,Fleet.y,ne]

open scoped Classical in
theorem marks :
    r.marks = ∑ i, if r.Mark i then 1 else 0 := by
  unfold Route.marks
  have sub :
      (∑ i : r.Node, ∑ j, if r.x i j then 1 else 0) =
        ∑ i, ∑ j, if r.x i j then 1 else 0 := by
    refine (Finset.sum_subtype (Finset.univ.filter fun i => ∃ j, r.y i j)
      (fun _ => by simp)
      (fun i => ∑ j, if r.x i j then 1 else 0)).symm.trans ?_
    exact Finset.sum_subset (Finset.filter_subset _ _) (fun i hi hn =>
      Finset.sum_eq_zero fun _ _ => ite_eq_right fun hx =>
        hn (Finset.mem_filter.mpr ⟨hi,r.link hx⟩))
  rw [←sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rename_i h
    simp [lane_eq h]
  · rename_i h
    exact Finset.sum_eq_zero fun j _ => ite_eq_right fun e => h ⟨j,e⟩

open scoped Classical in
/-- Score route determinant: linear plus bonus e per mark. -/
theorem coupon (f : Fuel (MvPolynomial F.Slot K)) (s : ℝ) (e : F.I → ℝ)
    (var : ∀ i, f.ok s (X i))
    (out : ∀ j, f.ok (2 * s + e j.1) (F.quad K j)) :
    f.ok (linear (fun _ => s) (path k r) + e k * r.marks) (mat k r K).det := by
  rw [path,tracks,map_sum,marks,Nat.cast_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply f.det
  intro j i
  simp only [mat,Matrix.of_apply,map_add,yw,linear_one,xw]
  by_cases h : r.Mark i
  · rw [dite_eq_left h,ite_eq_left h,dite_eq_left h,linear_one,Nat.cast_one,mul_one,←two_mul]
    exact out ⟨k,_⟩
  · simpa [h] using var (F.y k (r.row j) i)

end Flag
end OAI.NumberTheory.EllipticRank.Apex
