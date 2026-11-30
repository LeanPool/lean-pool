/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149SymbolicDegreeBranches
public import LeanPool.C149.C149PolynomialSignTableTransforms

/-!
Degree-count and finite sign-test tools for the polynomial-family induction.
-/

@[expose] public section

noncomputable section
open Polynomial
namespace C149.SymbolicDegreeBranches
open C149.PolynomialDegreeBranches
variable {R : Type*} [CommRing R]

/-- Count the polynomials at the selected degree. -/
def topCount (N : ℕ) : List R[X] → ℕ
  | [] => 0
  | p :: ps => (if p.natDegree = N then 1 else 0) + topCount N ps

@[simp] lemma topCount_nil (N : ℕ) : topCount N ([] : List R[X]) = 0 := rfl
@[simp] lemma topCount_cons (N : ℕ) (p : R[X]) (ps : List R[X]) :
    topCount N (p::ps) = (if p.natDegree = N then 1 else 0) + topCount N ps := rfl
@[simp] lemma topCount_append (N : ℕ) (ps qs : List R[X]) :
    topCount N (ps++qs) = topCount N ps + topCount N qs := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [topCount, ih, Nat.add_assoc]

lemma topCount_eq_zero (N : ℕ) (ps : List R[X])
    (h : ∀ p ∈ ps, p.natDegree ≠ N) : topCount N ps = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [topCount_cons, ite_eq_right (h p (by simp)), zero_add]
    exact ih (fun q hq => h q (by simp [hq]))

lemma topCount_eq_zero_iff (N : ℕ) (ps : List R[X]) :
    topCount N ps = 0 ↔ ∀ p ∈ ps, p.natDegree ≠ N := by
  constructor
  · intro h
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have hp : p.natDegree ≠ N := by
        intro hp
        simp [topCount, hp] at h
      have ht : topCount N ps = 0 := by simpa [topCount, hp] using h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · exact ih ht q hq
  · exact topCount_eq_zero N ps

lemma exists_top_split (N : ℕ) (ps : List R[X]) (h : topCount N ps ≠ 0) :
    ∃ a p b, ps = a ++ p :: b ∧ p.natDegree = N := by
  have hex : ∃ p ∈ ps, p.natDegree = N := by
    by_contra hn
    have hh : ∀ p ∈ ps, p.natDegree ≠ N := by simpa using hn
    exact h (topCount_eq_zero N ps hh)
  obtain ⟨p, hp, hd⟩ := hex
  obtain ⟨a, b, he⟩ := List.mem_iff_append.mp hp
  exact ⟨a, p, b, he, hd⟩

lemma map_trunc_of_top_zero (f : R →+* ℝ) (N : ℕ) (hN : 0 < N)
    (p : R[X]) (hp : p.natDegree ≤ N) (hz : f (p.coeff N) = 0) :
    (trunc p (N-1)).map f = p.map f := by
  apply map_trunc_eq_map
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases he : i = N
  · simpa [he] using hz
  · have hNi : N < i := by omega
    simp [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hNi)]

lemma map_natDegree_of_top_nonzero (f : R →+* ℝ) (N : ℕ)
    (p : R[X]) (hp : p.natDegree ≤ N) (hz : f (p.coeff N) ≠ 0) :
    (p.map f).natDegree = N := by
  exact natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_map_le : (p.map f).natDegree ≤ p.natDegree).trans hp)
    (by simpa using hz)

lemma agree_append_left (a b : List R) (f g : R →+* ℝ)
    (h : Agree (a ++ b) f g) : Agree a f g := by
  intro x hx
  exact h x (List.mem_append_left b hx)

lemma agree_append_right (a b : List R) (f g : R →+* ℝ)
    (h : Agree (a ++ b) f g) : Agree b f g := by
  intro x hx
  exact h x (List.mem_append_right a hx)

lemma agree_flatMap {ι : Type*} [Fintype ι] (ts : ι → List R) (f g : R →+* ℝ)
    (h : Agree (Finset.univ.toList.flatMap ts) f g) (i : ι) : Agree (ts i) f g := by
  classical
  intro x hx
  apply h
  exact List.mem_flatMap.mpr ⟨i, by simp, hx⟩

/-- Finite coefficient tests in an arbitrary commutative coefficient ring. -/
def HasFiniteTests (ps : List R[X]) : Prop :=
  ∃ ts : List R, ∀ f g : R →+* ℝ, Agree ts f g →
    C149.PolynomialSignTable.SameTable (ps.map (Polynomial.map f))
      (ps.map (Polynomial.map g))

lemma hasFiniteTests_nil : HasFiniteTests ([] : List R[X]) := by
  refine ⟨[], fun f g _ => ?_⟩
  exact C149.PolynomialSignTable.SameTable.refl []

lemma hasFiniteTests_constants (ps : List R[X])
    (hp : ∀ p ∈ ps, p.natDegree = 0) : HasFiniteTests ps := by
  induction ps with
  | nil => exact hasFiniteTests_nil
  | cons p ps ih =>
    obtain ⟨ts, ht⟩ := ih (fun q hq => hp q (by simp [hq]))
    refine ⟨p.coeff 0 :: ts, fun f g hs => ?_⟩
    have hp0 := hp p (by simp)
    apply C149.PolynomialSignTable.SameTable.const_cons
      (ht f g (fun x hx => hs x (by simp [hx])))
    · have hm := (natDegree_map_le : (p.map f).natDegree ≤ p.natDegree)
      omega
    · have hm := (natDegree_map_le : (p.map g).natDegree ≤ p.natDegree)
      omega
    · simpa only [coeff_map] using hs (p.coeff 0) (by simp)

end C149.SymbolicDegreeBranches
