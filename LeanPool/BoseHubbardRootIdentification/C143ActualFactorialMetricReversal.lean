/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualRootAlgebra
public import LeanPool.BoseHubbardRootIdentification.C143ActualGeneratedLie
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Actual factorial coefficient metric and paired reversal

Every form and operator below acts on the SAME unrestricted
`MvPolynomial (Option V) ℂ` used by the two accepted dependencies. The form is
constructed from actual finitely supported coefficients. Its positivity and
the multiplication/partial-derivative pairing are conclusions, not premises.
`Pair` is a relation between two polynomial endomorphisms; no adjoint or star
is assigned to arbitrary endomorphisms.

Couplings are absent from the metric. The literal graph Hamiltonian and
interior drift are symmetric for real couplings. Nonzero couplings enter only
the recipe accessibility join. Products of endomorphisms act right to left;
paired reversal reverses products, conjugates scalars and negates [B,-].
The generated Lie theorem uses Lie-span induction and bracket closure only.
Vacuum strict positivity detects `X 1 ≠ 0`, not `X ≠ 0`.

This is a polynomial-core result. Completion, unbounded operator domains,
self-adjointness, physical evolution/jets, support propagation and occupation
shells are separate joins.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualFactorialMetricReversal

open AbPhLean.C143ActualRootAlgebra
open AbPhLean.C143ActualGeneratedLie
open scoped BigOperators ComplexConjugate

universe u

variable {V : Type u} [Fintype V]

/-- The commutator Lie ring on polynomial endomorphisms. -/
local instance associativeLieRing : LieRing (Op V) :=
  LieRing.ofAssociativeRing

/-- The compatible complex Lie algebra on polynomial endomorphisms. -/
local instance associativeLieAlgebra : LieAlgebra ℂ (Op V) :=
  LieAlgebra.ofAssociativeAlgebra

attribute [local instance] Classical.propDecidable

/-! The actual finite coefficient form, with the bosonic factorial weights. -/

/-- The factorial metric weight, given by the product of site occupation factorials. -/
def weight (m : Option V →₀ ℕ) : ℕ :=
  ∏ i : Option V, (m i).factorial

@[simp] theorem weight_zero : weight (0 : Option V →₀ ℕ) = 1 := by
  simp [weight]

theorem weight_pos (m : Option V →₀ ℕ) : 0 < weight m := by
  exact Finset.prod_pos fun i _ => Nat.factorial_pos (m i)

theorem weight_succ (m : Option V →₀ ℕ) (i : Option V) :
    weight (m + Finsupp.single i 1) = (m i + 1) * weight m := by
  classical
  have hprod :
      (∏ j ∈ (Finset.univ : Finset (Option V)).erase i,
        ((m + Finsupp.single i 1 : Option V →₀ ℕ) j).factorial) =
      ∏ j ∈ (Finset.univ : Finset (Option V)).erase i, (m j).factorial := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [hji]
  unfold weight
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j : Option V => ((m + Finsupp.single i 1 : Option V →₀ ℕ) j).factorial)
    (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j : Option V => (m j).factorial) (Finset.mem_univ i)]
  rw [hprod]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  ring

/-- Conjugate-linear in the first argument, linear in the second. -/
def form (p q : Poly V) : ℂ :=
  p.coeff.sum fun m z => conj z * q.coeff m * (weight m : ℂ)

theorem form_eq_sum (p q : Poly V) :
    form p q = ∑ m ∈ p.support, conj (p.coeff m) * q.coeff m * (weight m : ℂ) := by
  exact MvPolynomial.sum_def

theorem form_eq_sum_of_support_subset (p q : Poly V)
    (s : Finset (Option V →₀ ℕ)) (hp : p.support ⊆ s) :
    form p q = ∑ m ∈ s, conj (p.coeff m) * q.coeff m * (weight m : ℂ) := by
  classical
  rw [form_eq_sum]
  apply Finset.sum_subset hp
  intro m _ hm
  simp [MvPolynomial.notMem_support_iff.mp hm]

@[simp] theorem form_zero_left (q : Poly V) : form 0 q = 0 := by
  simp [form]

@[simp] theorem form_zero_right (p : Poly V) : form p 0 = 0 := by
  simp [form, Finsupp.sum]

theorem form_add_right (p q r : Poly V) : form p (q + r) = form p q + form p r := by
  simp only [form_eq_sum, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, add_mul,
    Finset.sum_add_distrib]

theorem form_smul_right (z : ℂ) (p q : Poly V) :
    form p (z • q) = z * form p q := by
  rw [form_eq_sum, form_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [MvPolynomial.coeff_smul, smul_eq_mul]
  ring

theorem form_hermitian (p q : Poly V) : form p q = conj (form q p) := by
  classical
  let s := p.support ∪ q.support
  rw [form_eq_sum_of_support_subset p q s Finset.subset_union_left,
    form_eq_sum_of_support_subset q p s Finset.subset_union_right, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp [mul_comm]

theorem form_add_left (p q r : Poly V) : form (p + q) r = form p r + form q r := by
  calc
    form (p + q) r = conj (form r (p + q)) := form_hermitian _ _
    _ = conj (form r p) + conj (form r q) := by rw [form_add_right, map_add]
    _ = form p r + form q r := by rw [← form_hermitian p r, ← form_hermitian q r]

theorem form_smul_left (z : ℂ) (p q : Poly V) :
    form (z • p) q = conj z * form p q := by
  calc
    form (z • p) q = conj (form q (z • p)) := form_hermitian _ _
    _ = conj z * conj (form q p) := by rw [form_smul_right, map_mul]
    _ = conj z * form p q := by rw [← form_hermitian p q]

theorem form_neg_left (p q : Poly V) : form (-p) q = -form p q := by
  simpa using form_smul_left (-1) p q

theorem form_neg_right (p q : Poly V) : form p (-q) = -form p q := by
  simpa using form_smul_right (-1) p q

theorem form_sub_left (p q r : Poly V) : form (p - q) r = form p r - form q r := by
  simp only [sub_eq_add_neg, form_add_left, form_neg_left]

theorem form_sub_right (p q r : Poly V) : form p (q - r) = form p q - form p r := by
  simp only [sub_eq_add_neg, form_add_right, form_neg_right]

theorem form_monomial_left (m : Option V →₀ ℕ) (z : ℂ) (q : Poly V) :
    form (MvPolynomial.monomial m z) q = conj z * q.coeff m * (weight m : ℂ) := by
  exact MvPolynomial.sum_monomial_eq (by simp)

theorem form_monomials (m n : Option V →₀ ℕ) (z t : ℂ) :
    form (MvPolynomial.monomial m z) (MvPolynomial.monomial n t) =
      if n = m then conj z * t * (weight m : ℂ) else 0 := by
  classical
  rw [form_monomial_left, MvPolynomial.coeff_monomial]
  split_ifs <;> simp_all

theorem form_self_eq_weighted_normSq (p : Poly V) :
    form p p =
      ((∑ m ∈ p.support, (weight m : ℝ) * Complex.normSq (p.coeff m) : ℝ) : ℂ) := by
  rw [form_eq_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro m _
  rw [Complex.normSq_eq_conj_mul_self]
  ring

theorem form_self_im (p : Poly V) : (form p p).im = 0 := by
  rw [form_self_eq_weighted_normSq]
  simp

theorem form_self_re (p : Poly V) :
    (form p p).re = ∑ m ∈ p.support, (weight m : ℝ) * Complex.normSq (p.coeff m) := by
  rw [form_self_eq_weighted_normSq]
  simp

theorem form_self_re_nonneg (p : Poly V) : 0 ≤ (form p p).re := by
  rw [form_self_re]
  exact Finset.sum_nonneg fun m _ =>
    mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)

theorem form_self_re_pos {p : Poly V} (hp : p ≠ 0) : 0 < (form p p).re := by
  classical
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hp
  rw [form_self_re]
  apply Finset.sum_pos'
  · intro n _
    exact mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)
  · refine ⟨m, MvPolynomial.mem_support_iff.mpr hm, ?_⟩
    exact mul_pos (by exact_mod_cast weight_pos m) (Complex.normSq_pos.mpr hm)

theorem form_self_re_pos_iff (p : Poly V) : 0 < (form p p).re ↔ p ≠ 0 := by
  constructor
  · intro hpos hp
    subst p
    simp at hpos
  · exact form_self_re_pos

theorem form_self_re_eq_zero (p : Poly V) : (form p p).re = 0 ↔ p = 0 := by
  constructor
  · intro h
    by_contra hp
    have hpos := form_self_re_pos hp
    rw [h] at hpos
    exact (lt_irrefl 0) hpos
  · rintro rfl
    simp

theorem form_self_eq_zero (p : Poly V) : form p p = 0 ↔ p = 0 := by
  constructor
  · intro h
    apply (form_self_re_eq_zero p).mp
    rw [h]
    rfl
  · rintro rfl
    simp

theorem form_nondegenerate_left {p : Poly V} (h : ∀ q, form p q = 0) : p = 0 :=
  (form_self_eq_zero p).mp (h p)

theorem form_nondegenerate_right {q : Poly V} (h : ∀ p, form p q = 0) : q = 0 :=
  (form_self_eq_zero q).mp (h q)

@[simp] theorem form_one_left (p : Poly V) : form 1 p = p.coeff 0 := by
  calc
    form 1 p = form (MvPolynomial.monomial 0 1) p := by congr 1
    _ = p.coeff 0 := by rw [form_monomial_left]; simp

theorem form_vacuum : form (1 : Poly V) 1 = 1 := by
  simp

/-! Actual multiplication by X and actual pderiv, including zero occupation. -/

omit [Fintype V] in
theorem create_monomial (i : Option V) (m : Option V →₀ ℕ) (z : ℂ) :
    create i (MvPolynomial.monomial m z) =
      MvPolynomial.monomial (m + Finsupp.single i 1) z := by
  simp [create_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, add_comm]

theorem create_annihilate_monomial_pair (i : Option V)
    (m n : Option V →₀ ℕ) (z t : ℂ) :
    form (create i (MvPolynomial.monomial m z)) (MvPolynomial.monomial n t) =
      form (MvPolynomial.monomial m z) (annihilate i (MvPolynomial.monomial n t)) := by
  classical
  rw [create_monomial, annihilate_monomial, form_monomials, form_monomials]
  by_cases hn : n i = 0
  · have hne : n ≠ m + Finsupp.single i 1 := by
      intro he
      have hi := congrArg (fun k : Option V →₀ ℕ => k i) he
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hi
      omega
    simp [hne, hn]
  · by_cases he : n = m + Finsupp.single i 1
    · subst n
      rw [ite_eq_left rfl, add_tsub_cancel_right, ite_eq_left rfl, weight_succ]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      ring
    · have hs : n - Finsupp.single i 1 ≠ m := by
        intro h
        apply he
        calc
          n = n - Finsupp.single i 1 + Finsupp.single i 1 :=
            (Finsupp.sub_add_single_one_cancel hn).symm
          _ = m + Finsupp.single i 1 := by rw [h]
      simp [he, hs]

/-- A relation on actual polynomial endomorphisms, not a global adjoint. -/
def Pair (A B : Op V) : Prop := ∀ p q : Poly V, form (A p) q = form p (B q)

theorem pair_create_annihilate (i : Option V) : Pair (create i) (annihilate i) := by
  intro p q
  induction p using MvPolynomial.induction_on' with
  | monomial m z =>
    induction q using MvPolynomial.induction_on' with
    | monomial n t => exact create_annihilate_monomial_pair i m n z t
    | add q r hq hr =>
      simp only [map_add, form_add_right, hq, hr]
  | add p r hp hr =>
    simp only [map_add, form_add_left, hp, hr]

theorem pair_symm {A B : Op V} (h : Pair A B) : Pair B A := by
  intro p q
  calc
    form (B p) q = conj (form q (B p)) := form_hermitian _ _
    _ = conj (form (A q) p) := congrArg (fun z : ℂ => conj z) (h q p).symm
    _ = form p (A q) := (form_hermitian _ _).symm

theorem pair_annihilate_create (i : Option V) : Pair (annihilate i) (create i) :=
  pair_symm (pair_create_annihilate i)

theorem pair_zero : Pair (0 : Op V) 0 := by intro p q; simp

theorem pair_one : Pair (1 : Op V) 1 := by intro p q; rfl

theorem pair_add {A B C D : Op V} (hAB : Pair A B) (hCD : Pair C D) :
    Pair (A + C) (B + D) := by
  intro p q
  simp only [LinearMap.add_apply, form_add_left, form_add_right, hAB p q, hCD p q]

theorem pair_smul (z : ℂ) {A B : Op V} (h : Pair A B) : Pair (z • A) (conj z • B) := by
  intro p q
  change form (z • A p) q = form p (conj z • B q)
  rw [form_smul_left, form_smul_right, h p q]

theorem pair_neg {A B : Op V} (h : Pair A B) : Pair (-A) (-B) := by
  simpa using pair_smul (-1) h

theorem pair_sub {A B C D : Op V} (hAB : Pair A B) (hCD : Pair C D) :
    Pair (A - C) (B - D) := by
  simpa only [sub_eq_add_neg] using pair_add hAB (pair_neg hCD)

theorem pair_mul {A B C D : Op V} (hAB : Pair A B) (hCD : Pair C D) :
    Pair (A * C) (D * B) := by
  intro p q
  change form (A (C p)) q = form p (D (B q))
  rw [hAB, hCD]

theorem pair_pow {A B : Op V} (h : Pair A B) (n : ℕ) : Pair (A ^ n) (B ^ n) := by
  induction n with
  | zero => simpa using pair_one (V := V)
  | succ n ih =>
    rw [show A ^ (n + 1) = A ^ n * A from pow_succ A n,
      show B ^ (n + 1) = B * B ^ n from pow_succ' B n]
    exact pair_mul ih h

theorem pair_comm {A B C D : Op V} (hAB : Pair A B) (hCD : Pair C D) :
    Pair (comm A C) (comm D B) :=
  pair_sub (pair_mul hAB hCD) (pair_mul hCD hAB)

theorem pair_sum {ι : Type*} (s : Finset ι) (A B : ι → Op V)
    (h : ∀ i ∈ s, Pair (A i) (B i)) : Pair (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => intro h; simpa using pair_zero (V := V)
  | @insert i s hi ih =>
    intro h
    simp only [Finset.sum_insert hi]
    exact pair_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem pair_unique {A B C : Op V} (hAB : Pair A B) (hAC : Pair A C) : B = C := by
  apply LinearMap.ext
  intro q
  have hzero : (B - C) q = 0 := by
    apply form_nondegenerate_right
    intro p
    change form p (B q - C q) = 0
    rw [form_sub_right, ← hAB p q, ← hAC p q, sub_self]
  exact sub_eq_zero.mp hzero

theorem pair_a_c : Pair (a : Op V) c := pair_annihilate_create none

theorem pair_c_a : Pair (c : Op V) a := pair_create_annihilate none

theorem pair_number : Pair (number : Op V) number := pair_mul pair_c_a pair_a_c

theorem pair_cubic : Pair (cubic : Op V) cubicReverse :=
  pair_mul pair_c_a (pair_pow pair_a_c 2)

theorem pair_kerr_site (i : Option V) :
    Pair ((create i) ^ 2 * (annihilate i) ^ 2)
      ((create i) ^ 2 * (annihilate i) ^ 2) :=
  pair_mul (pair_pow (pair_create_annihilate i) 2)
    (pair_pow (pair_annihilate_create i) 2)

theorem pair_rootKerr : Pair (rootKerr : Op V) rootKerr := by
  simpa [rootKerr, kerrTwice, a, c, Complex.conj_ofNat] using
    pair_smul ((1 : ℂ) / 2) (pair_kerr_site (none : Option V))

/-! Literal finite graph sums. The exchange of hopping indices uses G.adj_comm. -/

theorem pair_neighbors (G : SimpleGraph (Option V)) : Pair (b G) (bReverse G) := by
  classical
  unfold b bReverse
  apply pair_sum
  intro v _
  split_ifs
  · exact pair_annihilate_create (some v)
  · exact pair_zero

theorem pair_hopping_sum {ι : Type*} (s : Finset ι) (site : ι → Option V)
    (G : SimpleGraph (Option V)) :
    Pair (∑ i ∈ s, ∑ j ∈ s,
      if G.Adj (site i) (site j) then create (site i) * annihilate (site j) else 0)
      (∑ i ∈ s, ∑ j ∈ s,
      if G.Adj (site i) (site j) then create (site i) * annihilate (site j) else 0) := by
  classical
  have h :
      Pair (∑ i ∈ s, ∑ j ∈ s,
        if G.Adj (site i) (site j) then create (site i) * annihilate (site j) else 0)
        (∑ i ∈ s, ∑ j ∈ s,
        if G.Adj (site i) (site j) then create (site j) * annihilate (site i) else 0) := by
    apply pair_sum
    intro i _
    apply pair_sum
    intro j _
    split_ifs
    · exact pair_mul (pair_create_annihilate (site i)) (pair_annihilate_create (site j))
    · exact pair_zero
  have he :
      (∑ i ∈ s, ∑ j ∈ s,
        if G.Adj (site i) (site j) then create (site j) * annihilate (site i) else 0) =
      ∑ j ∈ s, ∑ i ∈ s,
        if G.Adj (site j) (site i) then create (site j) * annihilate (site i) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [G.adj_comm]
  rw [he] at h
  exact h

theorem pair_interiorHopping (G : SimpleGraph (Option V)) :
    Pair (interiorHopping G) (interiorHopping G) := by
  simpa only [interiorHopping] using pair_hopping_sum Finset.univ some G

theorem pair_rootHopping (G : SimpleGraph (Option V)) :
    Pair (rootHopping G) (rootHopping G) := by
  classical
  unfold rootHopping
  apply pair_sum
  intro v _
  split_ifs
  · simpa only [add_comm] using
      pair_add (pair_mul pair_c_a (pair_annihilate_create (some v)))
        (pair_mul (pair_create_annihilate (some v)) pair_a_c)
  · exact pair_zero

theorem pair_graphHopping (G : SimpleGraph (Option V)) :
    Pair (graphHopping G) (graphHopping G) := by
  simpa only [graphHopping_eq_ordered_sum, id_eq] using pair_hopping_sum Finset.univ id G

theorem pair_interiorKerr : Pair (interiorKerr : Op V) interiorKerr := by
  unfold interiorKerr
  simpa [Complex.conj_ofNat] using pair_smul ((1 : ℂ) / 2)
    (pair_sum Finset.univ
      (fun v : V => (create (some v)) ^ 2 * (annihilate (some v)) ^ 2)
      (fun v : V => (create (some v)) ^ 2 * (annihilate (some v)) ^ 2)
      (fun v _ => pair_kerr_site (some v)))

theorem pair_graphKerr : Pair (graphKerr : Op V) graphKerr :=
  pair_add pair_rootKerr pair_interiorKerr

theorem pair_interiorDrift_conjugate (G : SimpleGraph (Option V)) (J U : ℂ) :
    Pair (interiorDrift G J U) (interiorDrift G (conj J) (conj U)) :=
  pair_add (pair_smul J (pair_interiorHopping G)) (pair_smul U pair_interiorKerr)

theorem pair_hamiltonian_conjugate (G : SimpleGraph (Option V)) (J U : ℂ) :
    Pair (hamiltonian G J U) (hamiltonian G (conj J) (conj U)) :=
  pair_add (pair_smul J (pair_graphHopping G)) (pair_smul U pair_graphKerr)

theorem pair_interiorDrift_real (G : SimpleGraph (Option V)) (J U : ℝ) :
    Pair (interiorDrift G (J : ℂ) (U : ℂ)) (interiorDrift G (J : ℂ) (U : ℂ)) := by
  simpa using pair_interiorDrift_conjugate G (J : ℂ) (U : ℂ)

theorem pair_hamiltonian_real (G : SimpleGraph (Option V)) (J U : ℝ) :
    Pair (hamiltonian G (J : ℂ) (U : ℂ)) (hamiltonian G (J : ℂ) (U : ℂ)) := by
  simpa using pair_hamiltonian_conjugate G (J : ℂ) (U : ℂ)

theorem pair_coherent_drive (f : ℂ) :
    Pair (f • (c : Op V) + conj f • a) (f • c + conj f • a) := by
  simpa only [starRingEnd_self_apply, add_comm] using
    pair_add (pair_smul f pair_c_a) (pair_smul (conj f) pair_a_c)

/-! Syntactic reversal and its actual same-core pairing interpretation. -/

/-- Conjugate coefficients, exchange neighbor ladders, and reverse ordered products. -/
def reverseRecipe : Recipe → Recipe
  | .one => .one
  | .neighbor => .neighborReverse
  | .neighborReverse => .neighbor
  | .add R S => .add (reverseRecipe R) (reverseRecipe S)
  | .smul z R => .smul (conj z) (reverseRecipe R)
  | .mul R S => .mul (reverseRecipe S) (reverseRecipe R)
  | .drift R => .smul (-1) (.drift (reverseRecipe R))

theorem recipe_pair_conjugate (G : SimpleGraph (Option V)) (J U : ℂ) (R : Recipe) :
    Pair (Recipe.eval G J U R) (Recipe.eval G (conj J) (conj U) (reverseRecipe R)) := by
  induction R with
  | one => exact pair_one
  | neighbor => exact pair_neighbors G
  | neighborReverse => exact pair_symm (pair_neighbors G)
  | add R S hR hS => exact pair_add hR hS
  | smul z R hR => exact pair_smul z hR
  | mul R S hR hS => exact pair_mul hR hS
  | drift R hR =>
    have hp := pair_comm (pair_interiorDrift_conjugate G J U) hR
    have hs :
        comm (Recipe.eval G (conj J) (conj U) (reverseRecipe R))
            (interiorDrift G (conj J) (conj U)) =
        (-1 : ℂ) • comm (interiorDrift G (conj J) (conj U))
          (Recipe.eval G (conj J) (conj U) (reverseRecipe R)) := by
      rw [comm_skew_local, neg_one_smul]
    rw [hs] at hp
    exact hp

theorem recipe_pair_real (G : SimpleGraph (Option V)) (J U : ℝ) (R : Recipe) :
    Pair (Recipe.eval G (J : ℂ) (U : ℂ) R)
      (Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe R)) := by
  simpa using recipe_pair_conjugate G (J : ℂ) (U : ℂ) R

theorem recipe_reverse_involutive_eval (G : SimpleGraph (Option V)) (J U : ℝ) (R : Recipe) :
    Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe (reverseRecipe R)) =
      Recipe.eval G (J : ℂ) (U : ℂ) R := by
  exact pair_unique (recipe_pair_real G J U (reverseRecipe R))
    (pair_symm (recipe_pair_real G J U R))

theorem recipe_reverse_congr (G : SimpleGraph (Option V)) (J U : ℝ) {R S : Recipe}
    (h : Recipe.eval G (J : ℂ) (U : ℂ) R = Recipe.eval G (J : ℂ) (U : ℂ) S) :
    Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe R) =
      Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe S) := by
  apply pair_unique (recipe_pair_real G J U R)
  rw [h]
  exact recipe_pair_real G J U S

/-! The paired partner is derived inside the actual generated Lie algebra. -/

theorem generated_pair_exists (G : SimpleGraph (Option V)) (J U : ℝ)
    {A : Op V} (hA : A ∈ generated G (J : ℂ) (U : ℂ)) :
    ∃ B : Op V, B ∈ generated G (J : ℂ) (U : ℂ) ∧ Pair A B := by
  change A ∈ LieSubalgebra.lieSpan ℂ (Op V)
    {hamiltonian G (J : ℂ) (U : ℂ), a, c} at hA
  refine LieSubalgebra.lieSpan_induction ℂ
    (p := fun X _ => ∃ Y : Op V, Y ∈ generated G (J : ℂ) (U : ℂ) ∧ Pair X Y)
    ?_ ?_ ?_ ?_ ?_ hA
  · intro X hX
    have hx : X = hamiltonian G (J : ℂ) (U : ℂ) ∨ X = a ∨ X = c := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hX
    rcases hx with rfl | rfl | rfl
    · exact ⟨_, hamiltonian_mem G _ _, pair_hamiltonian_real G J U⟩
    · exact ⟨_, c_mem G _ _, pair_a_c⟩
    · exact ⟨_, a_mem G _ _, pair_c_a⟩
  · exact ⟨0, (generated G (J : ℂ) (U : ℂ)).zero_mem, pair_zero⟩
  · intro X Z _ _ hX hZ
    obtain ⟨Y, hY, hXY⟩ := hX
    obtain ⟨W, hW, hZW⟩ := hZ
    exact ⟨Y + W, (generated G (J : ℂ) (U : ℂ)).add_mem hY hW, pair_add hXY hZW⟩
  · intro z X _ hX
    obtain ⟨Y, hY, hXY⟩ := hX
    exact ⟨conj z • Y, (generated G (J : ℂ) (U : ℂ)).smul_mem _ hY, pair_smul z hXY⟩
  · intro X Z _ _ hX hZ
    obtain ⟨Y, hY, hXY⟩ := hX
    obtain ⟨W, hW, hZW⟩ := hZ
    refine ⟨comm W Y, comm_mem G _ _ hW hY, ?_⟩
    exact pair_comm hXY hZW

theorem generated_pair_existsUnique (G : SimpleGraph (Option V)) (J U : ℝ)
    {A : Op V} (hA : A ∈ generated G (J : ℂ) (U : ℂ)) :
    ∃! B : Op V, B ∈ generated G (J : ℂ) (U : ℂ) ∧ Pair A B := by
  obtain ⟨B, hB, hp⟩ := generated_pair_exists G J U hA
  refine ⟨B, ⟨hB, hp⟩, ?_⟩
  intro C hC
  exact (pair_unique hp hC.2).symm

/-! Accessibility of BOTH evaluated orientations uses the accepted recipe theorem. -/

/-- The root commutation, generated-Lie tags, and exposure facts for an interior operator. -/
def Access (G : SimpleGraph (Option V)) (J U : ℂ) (X : Op V) : Prop :=
  RootCommutes X ∧
  a * X ∈ generated G J U ∧
  a ^ 2 * X ∈ generated G J U ∧
  c * X ∈ generated G J U ∧
  number * X ∈ generated G J U ∧
  comm (c * X) a = -X ∧
  X ∈ generated G J U

theorem recipe_access (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe) :
    Access G J U (Recipe.eval G J U R) :=
  recipe_accessibility G J U hJ hU R

theorem paired_recipe_accessibility (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe) :
    Pair (Recipe.eval G (J : ℂ) (U : ℂ) R)
      (Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe R)) ∧
    Access G (J : ℂ) (U : ℂ) (Recipe.eval G (J : ℂ) (U : ℂ) R) ∧
    Access G (J : ℂ) (U : ℂ) (Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe R)) := by
  have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ
  have hUc : (U : ℂ) ≠ 0 := by exact_mod_cast hU
  exact ⟨recipe_pair_real G J U R, recipe_access G _ _ hJc hUc R,
    recipe_access G _ _ hJc hUc (reverseRecipe R)⟩

theorem paired_root_tags {X Y : Op V} (h : Pair X Y) (hY : RootCommutes Y) :
    Pair (a * X) (c * Y) ∧ Pair (c * X) (a * Y) := by
  have hc : Y * c = c * Y := (sub_eq_zero.mp hY.2).symm
  have ha : Y * a = a * Y := (sub_eq_zero.mp hY.1).symm
  constructor
  · simpa only [hc] using pair_mul pair_a_c h
  · simpa only [ha] using pair_mul pair_c_a h

/-- The actual coefficient-of-vacuum functional, with no analytic assumptions. -/
def vacuum (A : Op V) : ℂ := (A 1).coeff 0

theorem vacuum_eq_form (A : Op V) : vacuum A = form 1 (A 1) := by
  simp [vacuum]

theorem vacuum_pair {X Y : Op V} (h : Pair X Y) :
    vacuum (Y * X) = form (X 1) (X 1) := by
  rw [vacuum_eq_form]
  exact (h 1 (X 1)).symm

theorem vacuum_pair_weighted_normSq {X Y : Op V} (h : Pair X Y) :
    vacuum (Y * X) =
      ((∑ m ∈ (X 1).support,
        (weight m : ℝ) * Complex.normSq ((X 1).coeff m) : ℝ) : ℂ) := by
  rw [vacuum_pair h, form_self_eq_weighted_normSq]

theorem vacuum_pair_positive {X Y : Op V} (h : Pair X Y) :
    (vacuum (Y * X)).im = 0 ∧ 0 ≤ (vacuum (Y * X)).re ∧
      ((vacuum (Y * X)).re = 0 ↔ X 1 = 0) := by
  rw [vacuum_pair h]
  exact ⟨form_self_im _, form_self_re_nonneg _, form_self_re_eq_zero _⟩

theorem recipe_vacuum_positive (G : SimpleGraph (Option V)) (J U : ℝ) (R : Recipe) :
    (vacuum (Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe R) *
      Recipe.eval G (J : ℂ) (U : ℂ) R)).im = 0 ∧
    0 ≤ (vacuum (Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe R) *
      Recipe.eval G (J : ℂ) (U : ℂ) R)).re ∧
    ((vacuum (Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe R) *
      Recipe.eval G (J : ℂ) (U : ℂ) R)).re = 0 ↔
      Recipe.eval G (J : ℂ) (U : ℂ) R 1 = 0) :=
  vacuum_pair_positive (recipe_pair_real G J U R)

/-! The noncommuting drift/product representative, with its literal reversed order. -/

/-- The drift-product recipe evaluated at real couplings. -/
def driftX (G : SimpleGraph (Option V)) (J U : ℝ) : Op V :=
  comm (interiorDrift G (J : ℂ) (U : ℂ)) (b G) * bReverse G

/-- The reversed drift-product operator at real couplings. -/
def driftY (G : SimpleGraph (Option V)) (J U : ℝ) : Op V :=
  -(b G * comm (interiorDrift G (J : ℂ) (U : ℂ)) (bReverse G))

theorem driftX_eq_eval (G : SimpleGraph (Option V)) (J U : ℝ) :
    driftX G J U = Recipe.eval G (J : ℂ) (U : ℂ) driftProduct := rfl

theorem driftY_eq_eval_reverse (G : SimpleGraph (Option V)) (J U : ℝ) :
    driftY G J U = Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe driftProduct) := by
  simp only [driftY, driftProduct, reverseRecipe, Recipe.eval, neg_one_smul]
  apply LinearMap.ext
  intro p
  change -(b G (comm (interiorDrift G (J : ℂ) (U : ℂ)) (bReverse G) p)) =
    b G (-(comm (interiorDrift G (J : ℂ) (U : ℂ)) (bReverse G) p))
  exact (map_neg (b G) _).symm

theorem actual_drift_pair (G : SimpleGraph (Option V)) (J U : ℝ) :
    Pair (driftX G J U) (driftY G J U) := by
  rw [driftX_eq_eval, driftY_eq_eval_reverse]
  exact recipe_pair_real G J U driftProduct

theorem actual_drift_paired_accessibility (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) :
    Pair (driftX G J U) (driftY G J U) ∧
    Access G (J : ℂ) (U : ℂ) (driftX G J U) ∧
    Access G (J : ℂ) (U : ℂ) (driftY G J U) := by
  rw [driftX_eq_eval, driftY_eq_eval_reverse]
  exact paired_recipe_accessibility G J U hJ hU driftProduct

theorem actual_drift_paired_tags (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) :
    Pair (a * driftX G J U) (c * driftY G J U) ∧
    Pair (c * driftX G J U) (a * driftY G J U) := by
  have h := actual_drift_paired_accessibility G J U hJ hU
  exact paired_root_tags h.1 h.2.2.1

theorem actual_drift_both_c_exposures (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) :
    c * driftX G J U ∈ generated G (J : ℂ) (U : ℂ) ∧
    comm (c * driftX G J U) a = -driftX G J U ∧
    driftX G J U ∈ generated G (J : ℂ) (U : ℂ) ∧
    c * driftY G J U ∈ generated G (J : ℂ) (U : ℂ) ∧
    comm (c * driftY G J U) a = -driftY G J U ∧
    driftY G J U ∈ generated G (J : ℂ) (U : ℂ) := by
  have h := actual_drift_paired_accessibility G J U hJ hU
  exact ⟨h.2.1.2.2.2.1, h.2.1.2.2.2.2.2.1, h.2.1.2.2.2.2.2.2,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

theorem actual_drift_vacuum_positive (G : SimpleGraph (Option V)) (J U : ℝ) :
    (vacuum (driftY G J U * driftX G J U)).im = 0 ∧
    0 ≤ (vacuum (driftY G J U * driftX G J U)).re ∧
    ((vacuum (driftY G J U * driftX G J U)).re = 0 ↔ driftX G J U 1 = 0) :=
  vacuum_pair_positive (actual_drift_pair G J U)

theorem actual_drift_reverse_vacuum_positive (G : SimpleGraph (Option V)) (J U : ℝ) :
    (vacuum (driftX G J U * driftY G J U)).im = 0 ∧
    0 ≤ (vacuum (driftX G J U * driftY G J U)).re ∧
    ((vacuum (driftX G J U * driftY G J U)).re = 0 ↔ driftY G J U 1 = 0) :=
  vacuum_pair_positive (pair_symm (actual_drift_pair G J U))

end AbPhLean.C143ActualFactorialMetricReversal
