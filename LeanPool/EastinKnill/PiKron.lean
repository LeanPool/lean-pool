/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import LeanPool.EastinKnill.Defs
public import Mathlib.Topology.Instances.Matrix

-- Modified by Lean Pool contributors for this port.

/-!
# Tensor products of site operators

`piKron A` is the tensor product of the site operators `A i`. It is multiplicative, unital and
compatible with conjugate transposes, so `transversal` is a group homomorphism into the unitary
group, and `onSite i` is a star-algebra homomorphism.
-/

@[expose] public section

open Matrix

namespace EastinKnill

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

omit [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
@[simp]
lemma piKron_apply (A : (i : ι) → Matrix (X i) (X i) ℂ) (x y : (i : ι) → X i) :
    piKron A x y = ∏ i, A i (x i) (y i) := rfl

omit [∀ i, DecidableEq (X i)] in
lemma piKron_mul (A B : (i : ι) → Matrix (X i) (X i) ℂ) :
    piKron A * piKron B = piKron fun i => A i * B i := by
  ext x y
  simp only [Matrix.mul_apply, piKron_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun z _ => (Finset.prod_mul_distrib).symm

omit [DecidableEq ι] [∀ i, Fintype (X i)] in
lemma piKron_one : piKron (fun i => (1 : Matrix (X i) (X i) ℂ)) = 1 := by
  ext x y
  simp only [piKron_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    simp only [h, ite_false]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

omit [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
lemma piKron_conjTranspose (A : (i : ι) → Matrix (X i) (X i) ℂ) :
    (piKron A)ᴴ = piKron fun i => (A i)ᴴ := by
  ext x y
  simp [conjTranspose_apply, piKron_apply]

omit [∀ i, DecidableEq (X i)] in
lemma piKron_commute {A B : (i : ι) → Matrix (X i) (X i) ℂ} (h : ∀ i, Commute (A i) (B i)) :
    Commute (piKron A) (piKron B) := by
  change piKron A * piKron B = piKron B * piKron A
  rw [piKron_mul, piKron_mul]
  exact congrArg piKron (funext fun i => h i)

/-! ### Transversal unitaries -/

lemma transversal_mul (g h : (i : ι) → Matrix.unitaryGroup (X i) ℂ) :
    transversal (g * h) = transversal g * transversal h := by
  simp only [transversal, piKron_mul]
  rfl

omit [DecidableEq ι] in
lemma transversal_one : transversal (1 : (i : ι) → Matrix.unitaryGroup (X i) ℂ) = 1 := by
  simp only [transversal]
  exact piKron_one

omit [DecidableEq ι] in
lemma transversal_conjTranspose (g : (i : ι) → Matrix.unitaryGroup (X i) ℂ) :
    (transversal g)ᴴ = transversal g⁻¹ := by
  simp only [transversal, piKron_conjTranspose]
  rfl

lemma transversal_mem_unitaryGroup (g : (i : ι) → Matrix.unitaryGroup (X i) ℂ) :
    transversal g ∈ Matrix.unitaryGroup ((i : ι) → X i) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, transversal_conjTranspose,
    ← transversal_mul, mul_inv_cancel, transversal_one]

/-! ### Operators on one site -/

omit [∀ i, Fintype (X i)] in
lemma onSite_apply (i : ι) (E : Matrix (X i) (X i) ℂ) (x y : (i : ι) → X i) :
    onSite i E x y = E (x i) (y i) *
      ∏ j ∈ ({i}ᶜ : Finset ι), (1 : Matrix (X j) (X j) ℂ) (x j) (y j) := by
  rw [onSite, piKron_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · rw [show Finset.univ.erase i = ({i}ᶜ : Finset ι) by ext; simp]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (by simpa using hj)]

lemma onSite_mul (i : ι) (E F : Matrix (X i) (X i) ℂ) :
    onSite i E * onSite i F = onSite i (E * F) := by
  rw [onSite, onSite, onSite, piKron_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [Function.update_of_ne h]

omit [∀ i, Fintype (X i)] in
lemma onSite_one (i : ι) : onSite i (1 : Matrix (X i) (X i) ℂ) = 1 := by
  rw [onSite, Function.update_eq_self_iff.mpr rfl, piKron_one]

omit [∀ i, Fintype (X i)] in
lemma onSite_add (i : ι) (E F : Matrix (X i) (X i) ℂ) :
    onSite i (E + F) = onSite i E + onSite i F := by
  ext x y
  simp only [onSite_apply, Matrix.add_apply, add_mul]

omit [∀ i, Fintype (X i)] in
lemma onSite_smul (i : ι) (c : ℂ) (E : Matrix (X i) (X i) ℂ) :
    onSite i (c • E) = c • onSite i E := by
  ext x y
  simp only [onSite_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

omit [∀ i, Fintype (X i)] in
lemma onSite_zero (i : ι) : onSite i (0 : Matrix (X i) (X i) ℂ) = 0 := by
  simpa using onSite_smul i 0 0

omit [∀ i, Fintype (X i)] in
lemma onSite_conjTranspose (i : ι) (E : Matrix (X i) (X i) ℂ) :
    (onSite i E)ᴴ = onSite i Eᴴ := by
  rw [onSite, onSite, piKron_conjTranspose]
  congr 1
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [Function.update_of_ne h]

lemma onSite_commute {i j : ι} (hij : i ≠ j) (E : Matrix (X i) (X i) ℂ)
    (F : Matrix (X j) (X j) ℂ) : Commute (onSite i E) (onSite j F) := by
  refine piKron_commute fun k => ?_
  by_cases hi : k = i
  · subst hi
    simp [Function.update_of_ne hij]
  · by_cases hj : k = j
    · subst hj
      simp [Function.update_of_ne hi]
    · simp [Function.update_of_ne hi, Function.update_of_ne hj]

/-- `onSite i` as a star-algebra homomorphism. -/
noncomputable def onSiteHom (i : ι) :
    Matrix (X i) (X i) ℂ →⋆ₐ[ℂ] Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ where
  toFun := onSite i
  map_one' := onSite_one i
  map_mul' E F := (onSite_mul i E F).symm
  map_zero' := onSite_zero i
  map_add' := onSite_add i
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, onSite_smul, onSite_one]
  map_star' E := by
    rw [star_eq_conjTranspose, star_eq_conjTranspose, onSite_conjTranspose]

@[simp]
lemma onSiteHom_apply (i : ι) (E : Matrix (X i) (X i) ℂ) : onSiteHom i E = onSite i E := rfl

omit [∀ i, Fintype (X i)] in
lemma continuous_onSite (i : ι) : Continuous (onSite (X := X) i) := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  simp only [onSite_apply]
  exact (continuous_apply_apply (x i) (y i)).mul continuous_const

/-- A product of operators on different sites, one per site in `s`, is the tensor product with
the identity on the other sites. -/
lemma piKron_insert {s : Finset ι} {a : ι} (ha : a ∉ s) (A : (i : ι) → Matrix (X i) (X i) ℂ) :
    piKron (fun i => if i ∈ insert a s then A i else 1) =
      onSite a (A a) * piKron (fun i => if i ∈ s then A i else 1) := by
  rw [onSite, piKron_mul]
  congr 1
  funext i
  by_cases h : i = a
  · subst h
    simp [ha]
  · simp [h]

end EastinKnill
