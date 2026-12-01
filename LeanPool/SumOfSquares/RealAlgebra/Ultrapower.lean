/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Ultrapowers of real closed fields

For an ultrafilter `φ` on `I`, the germs `Filter.Germ (φ : Filter I) F` of functions `I → F` form
an ordered field (Mathlib's `Mathlib.Order.Filter.FilterProduct`).

* `Filter.Germ.isRealClosed`: an ultrapower of a real closed ordered field is real closed: square
  roots and roots of odd-degree polynomials are taken coordinatewise.
* `Filter.Germ.exists_ultrafilter_cut`: every cut of an ordered field is realized in an
  ultrapower: for a downward closed set `L`, an ultrafilter on the finite subsets `T` of `F`, finer
  than the filter of supersets of each finite set, and the function choosing a point between
  `T ∩ L` and `T \ L`.
* `Filter.Germ.exists_eval_of_eval_germ`: a finite system of polynomial inequalities `p ≥ 0` and
  equations `q = 0` over `F` with a solution in an ultrapower of `F` has a solution in `F`: each
  condition holds at the coordinates of a set of the ultrafilter, and finitely many such sets meet.
-/

@[expose] public section

open MvPolynomial

namespace Filter.Germ

variable {I F : Type*} [Field F]

/-- The constant germs, as a ring hom. -/
def constRingHom (l : Filter I) : F →+* Germ l F := (coeRingHom l).comp (Pi.constRingHom I F)

@[simp] theorem constRingHom_apply (l : Filter I) (a : F) : constRingHom l a = (a : Germ l F) :=
  rfl

/-- Every germ is the germ of a function. -/
private theorem exists_coe_eq {β : Type*} {l : Filter I} (x : Germ l β) :
    ∃ f : I → β, (f : Germ l β) = x :=
  Quot.exists_rep x

/-- The germ of a pointwise finite sum is the sum of the germs. -/
private theorem coe_sum {ι : Type*} (l : Filter I) (s : Finset ι) (f : ι → I → F) :
    ((fun i ↦ ∑ k ∈ s, f k i : I → F) : Germ l F) = ∑ k ∈ s, (f k : Germ l F) := by
  have h := map_sum (coeRingHom l) f s
  rw [coe_coeRingHom, Finset.sum_fn] at h
  exact h

/-- Evaluating a polynomial at the germs of functions `g k` gives the germ of the pointwise
evaluations. -/
private theorem eval₂_coe (l : Filter I) {m : ℕ} (g : Fin m → I → F)
    (p : MvPolynomial (Fin m) F) :
    eval₂ (constRingHom l) (fun k ↦ (g k : Germ l F)) p =
      ((fun i ↦ eval (fun k ↦ g k i) p : I → F) : Germ l F) := by
  have h : eval₂Hom (constRingHom l) (fun k ↦ (g k : Germ l F)) =
      (coeRingHom l).comp (RingHom.pi fun i ↦ eval fun k ↦ g k i) :=
    MvPolynomial.ringHom_ext
      (fun a ↦ by
        simp only [eval₂Hom_C, RingHom.comp_apply, coe_coeRingHom, constRingHom_apply]
        exact congrArg ofFun (funext fun i ↦ by simp))
      (fun k ↦ by
        simp only [eval₂Hom_X', RingHom.comp_apply, coe_coeRingHom]
        exact congrArg ofFun (funext fun i ↦ by simp))
  exact congrArg (· p) h

/-- Coordinatewise roots: an odd-degree polynomial over the germs has a root. -/
private theorem exists_isRoot_of_odd_natDegree [IsRealClosed F] (φ : Ultrafilter I)
    {p : Polynomial (Germ (φ : Filter I) F)} (hp : Odd p.natDegree) : ∃ x, p.IsRoot x := by
  classical
  choose c hc using fun k ↦ exists_coe_eq (p.coeff k)
  set d := p.natDegree
  let q : I → Polynomial F := fun i ↦
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (c k i) * Polynomial.X ^ k
  have hq_coeff i n : (q i).coeff n = if n < d + 1 then c n i else 0 := by
    simp [q]
  have hlead : ∀ᶠ i in (φ : Filter I), c d i ≠ 0 := by
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp [d] at hp
    have hcd : p.coeff d ≠ 0 := mt Polynomial.leadingCoeff_eq_zero.mp hp0
    rw [← hc, ← coe_zero, Ne, coe_eq] at hcd
    exact Ultrafilter.eventually_not.mpr hcd
  have hr i : ∃ r : F, c d i ≠ 0 → (q i).IsRoot r := by
    by_cases hi : c d i = 0
    · exact ⟨0, fun h ↦ absurd hi h⟩
    · have hdeg : (q i).natDegree = d :=
        Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
          (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ by
            simp [hq_coeff]
            omega)
          (by simp [hq_coeff, hi])
      obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := q i) (hdeg ▸ hp)
      exact ⟨r, fun _ ↦ hr⟩
  choose r hr using hr
  refine ⟨(r : Germ (φ : Filter I) F), ?_⟩
  have h : ((fun i ↦ ∑ k ∈ Finset.range (d + 1), c k i * r i ^ k : I → F) :
      Germ (φ : Filter I) F) = 0 := by
    rw [← coe_zero, coe_eq]
    exact hlead.mono fun i hi ↦ by simpa [q, Polynomial.eval_finsetSum] using hr i hi
  rw [coe_sum] at h
  rw [Polynomial.IsRoot.def, Polynomial.eval_eq_sum_range]
  convert h using 2 with k
  rw [← hc k, ← coe_pow, ← coe_mul]
  rfl

variable [LinearOrder F] [IsStrictOrderedRing F]

/-- Coordinatewise square roots: a nonnegative germ is a square. -/
private theorem isSquare_of_nonneg [IsRealClosed F] (φ : Ultrafilter I)
    {x : Germ (φ : Filter I) F} (hx : 0 ≤ x) : IsSquare x := by
  obtain ⟨f, rfl⟩ := exists_coe_eq x
  have h i : ∃ r : F, 0 ≤ f i → f i = r * r := by
    by_cases hi : 0 ≤ f i
    · obtain ⟨r, hr⟩ := IsSquare.of_nonneg hi
      exact ⟨r, fun _ ↦ hr⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose r hr using h
  refine ⟨(r : Germ (φ : Filter I) F), ?_⟩
  rw [← coe_mul, coe_eq]
  exact (coe_nonneg.mp hx).mono fun i hi ↦ hr i hi

/-- An ultrapower of a real closed ordered field is real closed. -/
theorem isRealClosed [IsRealClosed F] (φ : Ultrafilter I) :
    IsRealClosed (Germ (φ : Filter I) F) :=
  IsRealClosed.of_linearOrderedField (isSquare_of_nonneg φ) (exists_isRoot_of_odd_natDegree φ)

/-- Every cut of an ordered field is realized in an ultrapower: for a downward closed set `L`,
there are an ultrafilter `φ` and a germ `s` above every element of `L` and below every other
element. -/
theorem exists_ultrafilter_cut (L : Set F) (hL : ∀ a b, b ∈ L → a < b → a ∈ L) :
    ∃ (φ : Ultrafilter (Finset F)) (s : Finset F → F), ∀ a : F,
      (a ∈ L → constRingHom (φ : Filter (Finset F)) a < (s : Germ (φ : Filter (Finset F)) F)) ∧
      (a ∉ L → (s : Germ (φ : Filter (Finset F)) F) < constRingHom (φ : Filter (Finset F)) a) := by
  classical
  obtain ⟨φ, hφ⟩ := Filter.exists_ultrafilter_le (Filter.atTop : Filter (Finset F))
  have hs (T : Finset F) :
      ∃ x : F, (∀ b ∈ T.filter (· ∈ L), b < x) ∧ ∀ a ∈ T.filter (· ∉ L), x < a := by
    refine Order.exists_between_finsets _ _ fun b hb a ha ↦ ?_
    rw [Finset.mem_filter] at hb ha
    by_contra h
    rcases (not_lt.mp h).lt_or_eq with h | h
    · exact ha.2 (hL a b hb.2 h)
    · exact ha.2 (h ▸ hb.2)
  choose s hs using hs
  refine ⟨φ, s, fun a ↦ ?_⟩
  have hT : ∀ᶠ T in (φ : Filter (Finset F)), a ∈ T :=
    hφ ((Filter.eventually_ge_atTop {a}).mono fun T hT ↦ Finset.singleton_subset_iff.mp hT)
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · rw [constRingHom_apply]
    exact coe_lt.mpr (hT.mono fun T hT ↦ (hs T).1 a (Finset.mem_filter.mpr ⟨hT, ha⟩))
  · rw [constRingHom_apply]
    exact coe_lt.mpr (hT.mono fun T hT ↦ (hs T).2 a (Finset.mem_filter.mpr ⟨hT, ha⟩))

omit [IsStrictOrderedRing F] in
/-- A finite system of polynomial inequalities and equations over an ordered field, with a
solution in an ultrapower of the field, has a solution in the field. -/
theorem exists_eval_of_eval_germ (φ : Ultrafilter I) {m : ℕ}
    {P Q : Finset (MvPolynomial (Fin m) F)} (ξ : Fin m → Germ (φ : Filter I) F)
    (hP : ∀ p ∈ P, 0 ≤ eval₂ (constRingHom (φ : Filter I)) ξ p)
    (hQ : ∀ q ∈ Q, eval₂ (constRingHom (φ : Filter I)) ξ q = 0) :
    ∃ y : Fin m → F, (∀ p ∈ P, 0 ≤ eval y p) ∧ ∀ q ∈ Q, eval y q = 0 := by
  choose g hg using fun k ↦ exists_coe_eq (ξ k)
  obtain rfl : ξ = fun k ↦ (g k : Germ (φ : Filter I) F) := funext fun k ↦ (hg k).symm
  simp only [eval₂_coe] at hP hQ
  have hP' : ∀ᶠ i in (φ : Filter I), ∀ p ∈ P, 0 ≤ eval (fun k ↦ g k i) p :=
    (Filter.eventually_all_finset P).mpr fun p hp ↦ coe_nonneg.mp (hP p hp)
  have hQ' : ∀ᶠ i in (φ : Filter I), ∀ q ∈ Q, eval (fun k ↦ g k i) q = 0 := by
    refine (Filter.eventually_all_finset Q).mpr fun q hq ↦ ?_
    have h := hQ q hq
    rw [← coe_zero, coe_eq] at h
    exact h
  obtain ⟨i, hi⟩ := (hP'.and hQ').exists
  exact ⟨fun k ↦ g k i, hi⟩

end Filter.Germ
