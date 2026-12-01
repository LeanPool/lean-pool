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

public import LeanPool.SumOfSquares.System
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Sum-of-squares proofs

A *certificate* from a system `A` (`SoS.Certificate A`) is a finite sum of terms of two kinds:

* `s ∏_{p ∈ S} p`, for a sum of squares `s` and a finite set `S` of inequality constraints of `A`;
* `r h`, for an equality constraint `h` of `A` and any polynomial `r`.

The terms `r h` alone form a certificate of an equality (`SoS.IdealCertificate A`). The value of a
certificate is nonnegative wherever the constraints hold, and that of a certificate of an
equality vanishes there. A certificate has *degree* at most `k` when every term has, with
`deg s + ∑_{p ∈ S} deg p ≤ k` and `deg r + deg h ≤ k`; *width* at most `q` when every product
has at most `q` inequality constraints; and *size* `∑ ‖s‖₁ ∏_{p ∈ S} ‖p‖₁ + ∑ ‖r‖₁ ‖h‖₁`.

* `SoS.Derives A k q Z g`: a certificate from `A` of value `g`, degree at most `k`, width at most
  `q`, and size at most `Z` (a degree-`k` sum-of-squares proof that `A` implies `g ≥ 0`).
* `SoS.DerivesEq A k Z b`: a certificate of an equality from `A` of value `b`, degree at most `k`,
  and size at most `Z`, so that `A` implies `b = 0`.

**Why this size.** The sum-of-squares algorithm finds a pseudo-expectation that satisfies the
constraints up to an error `η`, measured against the coefficient norms of the constraints; then
`𝔼 g ≥ -η Z` (`SoS.Derives.neg_le_apply`). The size does not change when a constraint is rescaled,
bounds `‖g‖₁` (`SoS.Derives.coeffNorm1_le`), and is submultiplicative, since `‖·‖₁` is.

**Rules.** `zero`, `one`, `of_isSumSq`, `of_mem` (an inequality constraint, size `‖p‖₁`), `ideal`
(an equality constraint times any polynomial `r`, size `‖r‖₁ ‖h‖₁`), `add`, `sum`, `list_sum`,
`mul_left` (times a sum of squares), `C_mul` (times a nonnegative constant), `mono` (with
`mono_degree`, `mono_size`), `mono_width`, `congr`, `of_subset`, `of_width_zero` (a proof with no
hypotheses in any of its terms, from every system whose equalities include those of `A`), and
the bounds
`size_nonneg`, `coeffNorm1_le`, `totalDegree_le`, `min_ncard`; a proof from the empty system is a
sum of squares (`isSumSq_of_empty`), and one from a single inequality `b ≥ 0` is `σ₀ + σ₁ b` for
sums of squares `σ₀`, `σ₁` (`exists_isSumSq_eq_add_mul`). For derived equalities: `zero`, `of_mem`,
`ideal`, `mul_left` (times any polynomial), `add`, `neg`, `sub`, `sum`, `list_sum`, `C_mul`, `mono`
(with `mono_degree`, `mono_size`), `congr`, `of_subset`, and `SoS.DerivesEq.derives`. Products,
substitution, and composition are in `SumOfSquares/Calculus.lean`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {σ : Type*}

/-! ### Certificates of equalities -/

/-- A certificate of an equality from the system `A`: the terms `r h`, for equality constraints
`h` and any polynomials `r`. -/
structure IdealCertificate (A : System σ) where
  /-- The terms `r h`, as pairs `(h, r)`. -/
  terms : List (MvPolynomial σ ℝ × MvPolynomial σ ℝ)
  /-- The terms are multiples of equality constraints. -/
  mem_eq : ∀ t ∈ terms, t.1 ∈ A.eq

namespace IdealCertificate

variable {A B : System σ} (c c' : IdealCertificate A)

/-- The value `∑ r h` of the certificate. -/
noncomputable def value : MvPolynomial σ ℝ := (c.terms.map fun t ↦ t.2 * t.1).sum

/-- Every term has degree at most `k`: `deg r + deg h ≤ k`. -/
def DegreeLE (k : ℕ) : Prop := ∀ t ∈ c.terms, t.2.totalDegree + t.1.totalDegree ≤ k

/-- The size `∑ ‖r‖₁ ‖h‖₁`. -/
noncomputable def size : ℝ := (c.terms.map fun t ↦ coeffNorm1 t.2 * coeffNorm1 t.1).sum

theorem size_nonneg : 0 ≤ c.size :=
  List.sum_nonneg fun x hx ↦ by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
    positivity

/-- The size bounds the value: `‖value‖₁ ≤ size`. -/
theorem coeffNorm1_value_le : coeffNorm1 c.value ≤ c.size := by
  refine (coeffNorm1_list_sum_le _).trans (le_of_eq_of_le (by rw [List.map_map]) ?_)
  exact List.sum_le_sum fun t _ ↦ coeffNorm1_mul_le _ _

variable {c c'}

/-- A certificate of degree at most `k` has a value of degree at most `k`. -/
theorem totalDegree_value_le {k : ℕ} (h : c.DegreeLE k) : c.value.totalDegree ≤ k := by
  refine totalDegree_list_sum_le fun x hx ↦ ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact (totalDegree_mul _ _).trans (h t ht)

theorem DegreeLE.mono {k k' : ℕ} (h : c.DegreeLE k) (hk : k ≤ k') : c.DegreeLE k' :=
  fun t ht ↦ (h t ht).trans hk

/-- The empty certificate, of value `0`. -/
def zero (A : System σ) : IdealCertificate A := ⟨[], by simp⟩

/-- The certificate `r h` of an equality constraint `h` times `r`. -/
def ofEq {h : MvPolynomial σ ℝ} (hh : h ∈ A.eq) (r : MvPolynomial σ ℝ) : IdealCertificate A :=
  ⟨[(h, r)], by simpa using hh⟩

/-- The sum of two certificates. -/
def add (c c' : IdealCertificate A) : IdealCertificate A :=
  ⟨c.terms ++ c'.terms, fun t ht ↦ (List.mem_append.1 ht).elim (c.mem_eq t) (c'.mem_eq t)⟩

/-- A certificate times any polynomial `s`: every term `r h` becomes `(s r) h`. -/
noncomputable def mulLeft (s : MvPolynomial σ ℝ) (c : IdealCertificate A) : IdealCertificate A :=
  ⟨c.terms.map fun t ↦ (t.1, s * t.2), fun t ht ↦ by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact c.mem_eq u hu⟩

/-- A certificate from `A` is one from every system whose equalities include those of `A`. -/
def ofSubset (hAB : A.eq ⊆ B.eq) (c : IdealCertificate A) : IdealCertificate B :=
  ⟨c.terms, fun t ht ↦ hAB (c.mem_eq t ht)⟩

@[simp] theorem value_zero : (zero A).value = 0 := by simp [zero, value]

@[simp] theorem value_ofEq {h : MvPolynomial σ ℝ} (hh : h ∈ A.eq) (r : MvPolynomial σ ℝ) :
    (ofEq hh r).value = r * h := by
  simp [ofEq, value]

@[simp] theorem value_add (c c' : IdealCertificate A) : (c.add c').value = c.value + c'.value := by
  simp [add, value]

@[simp] theorem value_mulLeft (s : MvPolynomial σ ℝ) (c : IdealCertificate A) :
    (c.mulLeft s).value = s * c.value := by
  simp only [mulLeft, value, List.map_map]
  rw [← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun t _ ↦ by simp [mul_assoc])

theorem size_zero : (zero A).size = 0 := by simp [zero, size]

theorem size_ofEq {h : MvPolynomial σ ℝ} (hh : h ∈ A.eq) (r : MvPolynomial σ ℝ) :
    (ofEq hh r).size = coeffNorm1 r * coeffNorm1 h := by
  simp [ofEq, size]

theorem size_add (c c' : IdealCertificate A) : (c.add c').size = c.size + c'.size := by
  simp [add, size]

theorem size_mulLeft_le (s : MvPolynomial σ ℝ) (c : IdealCertificate A) :
    (c.mulLeft s).size ≤ coeffNorm1 s * c.size := by
  simp only [mulLeft, size, List.map_map]
  rw [← List.sum_map_mul_left]
  refine List.sum_le_sum fun t _ ↦ ?_
  simp only [Function.comp, ← mul_assoc]
  gcongr
  exact coeffNorm1_mul_le _ _

theorem degreeLE_zero (k : ℕ) : (zero A).DegreeLE k := by simp [zero, DegreeLE]

theorem degreeLE_ofEq {h : MvPolynomial σ ℝ} (hh : h ∈ A.eq) (r : MvPolynomial σ ℝ) {k : ℕ}
    (hk : r.totalDegree + h.totalDegree ≤ k) : (ofEq hh r).DegreeLE k := by
  simpa [ofEq, DegreeLE] using hk

theorem DegreeLE.add {k : ℕ} (h : c.DegreeLE k) (h' : c'.DegreeLE k) : (c.add c').DegreeLE k :=
  fun t ht ↦ (List.mem_append.1 ht).elim (h t) (h' t)

theorem DegreeLE.mulLeft (s : MvPolynomial σ ℝ) {k : ℕ} (h : c.DegreeLE k) :
    (c.mulLeft s).DegreeLE (s.totalDegree + k) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  have := h u hu
  have := totalDegree_mul s u.2
  dsimp only
  omega

end IdealCertificate

/-! ### Certificates -/

/-- A sum-of-squares certificate from the system `A`: the terms `s ∏_{p ∈ S} p`, for sums of
squares `s` and finite sets `S` of inequality constraints, and the terms `r h` of a certificate of
an equality. -/
structure Certificate (A : System σ) where
  /-- The terms `s ∏_{p ∈ S} p`, as pairs `(S, s)`. -/
  pos : List (Finset (MvPolynomial σ ℝ) × MvPolynomial σ ℝ)
  /-- The terms `r h`. -/
  ideal : IdealCertificate A
  /-- The products are of inequality constraints. -/
  subset_ineq : ∀ t ∈ pos, (t.1 : Set (MvPolynomial σ ℝ)) ⊆ A.ineq
  /-- The multipliers of the products are sums of squares. -/
  isSumSq_pos : ∀ t ∈ pos, IsSumSq t.2

namespace Certificate

variable {A B : System σ} (c c' : Certificate A)

/-- The value of the terms `s ∏_{p ∈ S} p`. -/
noncomputable def posValue : MvPolynomial σ ℝ := (c.pos.map fun t ↦ t.2 * ∏ p ∈ t.1, p).sum

/-- The value `∑ s ∏_{p ∈ S} p + ∑ r h` of the certificate. -/
noncomputable def value : MvPolynomial σ ℝ := c.posValue + c.ideal.value

/-- Every term has degree at most `k`: `deg s + ∑_{p ∈ S} deg p ≤ k` and `deg r + deg h ≤ k`. -/
def DegreeLE (k : ℕ) : Prop :=
  (∀ t ∈ c.pos, t.2.totalDegree + ∑ p ∈ t.1, p.totalDegree ≤ k) ∧ c.ideal.DegreeLE k

/-- Every product has at most `q` inequality constraints. -/
def WidthLE (q : ℕ) : Prop := ∀ t ∈ c.pos, t.1.card ≤ q

/-- The size of the terms `s ∏_{p ∈ S} p`: `∑ ‖s‖₁ ∏_{p ∈ S} ‖p‖₁`. -/
noncomputable def posSize : ℝ := (c.pos.map fun t ↦ coeffNorm1 t.2 * ∏ p ∈ t.1, coeffNorm1 p).sum

/-- The size `∑ ‖s‖₁ ∏_{p ∈ S} ‖p‖₁ + ∑ ‖r‖₁ ‖h‖₁`. -/
noncomputable def size : ℝ := c.posSize + c.ideal.size

/-! #### Basic bounds -/

theorem posSize_nonneg : 0 ≤ c.posSize :=
  List.sum_nonneg fun x hx ↦ by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
    exact mul_nonneg (coeffNorm1_nonneg _) (prod_nonneg fun _ _ ↦ coeffNorm1_nonneg _)

theorem size_nonneg : 0 ≤ c.size := add_nonneg c.posSize_nonneg c.ideal.size_nonneg

theorem coeffNorm1_posValue_le : coeffNorm1 c.posValue ≤ c.posSize := by
  refine (coeffNorm1_list_sum_le _).trans (le_of_eq_of_le (by rw [List.map_map]) ?_)
  refine List.sum_le_sum fun t _ ↦ ?_
  exact (coeffNorm1_mul_le _ _).trans (by gcongr; exact coeffNorm1_prod_le _ _)

/-- The size bounds the value: `‖value‖₁ ≤ size`. -/
theorem coeffNorm1_value_le : coeffNorm1 c.value ≤ c.size :=
  (coeffNorm1_add_le _ _).trans (add_le_add c.coeffNorm1_posValue_le c.ideal.coeffNorm1_value_le)

variable {c c'}

theorem totalDegree_posValue_le {k : ℕ} (h : c.DegreeLE k) : c.posValue.totalDegree ≤ k := by
  refine totalDegree_list_sum_le fun x hx ↦ ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact (totalDegree_mul _ _).trans ((add_le_add le_rfl (totalDegree_finsetProd _ _)).trans
    (h.1 t ht))

/-- A certificate of degree at most `k` has a value of degree at most `k`. -/
theorem totalDegree_value_le {k : ℕ} (h : c.DegreeLE k) : c.value.totalDegree ≤ k :=
  (totalDegree_add _ _).trans
    (max_le (totalDegree_posValue_le h) (IdealCertificate.totalDegree_value_le h.2))

theorem DegreeLE.mono {k k' : ℕ} (h : c.DegreeLE k) (hk : k ≤ k') : c.DegreeLE k' :=
  ⟨fun t ht ↦ (h.1 t ht).trans hk, h.2.mono hk⟩

theorem WidthLE.mono {q q' : ℕ} (h : c.WidthLE q) (hq : q ≤ q') : c.WidthLE q' :=
  fun t ht ↦ (h t ht).trans hq

/-! #### Building certificates -/

/-- The empty certificate, of value `0`. -/
def zero (A : System σ) : Certificate A :=
  ⟨[], .zero A, by simp, by simp⟩

/-- The certificate `s` of a sum of squares `s`, a product of no constraints. -/
def ofIsSumSq (A : System σ) {s : MvPolynomial σ ℝ} (hs : IsSumSq s) : Certificate A :=
  ⟨[(∅, s)], .zero A, by simp, by simpa using hs⟩

/-- The certificate `1 · p` of an inequality constraint `p`. -/
noncomputable def ofIneq {p : MvPolynomial σ ℝ} (hp : p ∈ A.ineq) : Certificate A :=
  ⟨[({p}, 1)], .zero A, by simpa using hp, by simp⟩

/-- A certificate of an equality, with no products. -/
def ofIdeal (c : IdealCertificate A) : Certificate A :=
  ⟨[], c, by simp, by simp⟩

/-- The sum of two certificates. -/
def add (c c' : Certificate A) : Certificate A where
  pos := c.pos ++ c'.pos
  ideal := c.ideal.add c'.ideal
  subset_ineq t ht := (List.mem_append.1 ht).elim (c.subset_ineq t) (c'.subset_ineq t)
  isSumSq_pos t ht := (List.mem_append.1 ht).elim (c.isSumSq_pos t) (c'.isSumSq_pos t)

/-- A certificate times a sum of squares `s`. -/
noncomputable def mulSumSq {s : MvPolynomial σ ℝ} (hs : IsSumSq s) (c : Certificate A) :
    Certificate A where
  pos := c.pos.map fun t ↦ (t.1, s * t.2)
  ideal := c.ideal.mulLeft s
  subset_ineq t ht := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact c.subset_ineq u hu
  isSumSq_pos t ht := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact hs.mul (c.isSumSq_pos u hu)

/-- A certificate from `A` is one from every system containing `A`. -/
def ofSubset (hAB : A ⊆ B) (c : Certificate A) : Certificate B :=
  ⟨c.pos, c.ideal.ofSubset hAB.2, fun t ht ↦ (c.subset_ineq t ht).trans hAB.1, c.isSumSq_pos⟩

/-! #### Values, degrees, and sizes of the constructions -/

@[simp] theorem value_zero : (zero A).value = 0 := by simp [zero, value, posValue]

@[simp] theorem value_ofIsSumSq {s : MvPolynomial σ ℝ} (hs : IsSumSq s) :
    (ofIsSumSq A hs).value = s := by
  simp [ofIsSumSq, value, posValue]

@[simp] theorem value_ofIneq {p : MvPolynomial σ ℝ} (hp : p ∈ A.ineq) : (ofIneq hp).value = p := by
  simp [ofIneq, value, posValue]

@[simp] theorem value_ofIdeal (c : IdealCertificate A) : (ofIdeal c).value = c.value := by
  simp [ofIdeal, value, posValue]

@[simp] theorem value_add (c c' : Certificate A) : (c.add c').value = c.value + c'.value := by
  simp only [add, value, posValue, List.map_append, List.sum_append, IdealCertificate.value_add]
  ring

@[simp] theorem value_mulSumSq {s : MvPolynomial σ ℝ} (hs : IsSumSq s) (c : Certificate A) :
    (c.mulSumSq hs).value = s * c.value := by
  simp only [mulSumSq, value, posValue, List.map_map, mul_add, IdealCertificate.value_mulLeft]
  rw [← List.sum_map_mul_left]
  congr 2
  exact List.map_congr_left fun t _ ↦ by simp [mul_assoc]

theorem size_zero : (zero A).size = 0 := by simp [zero, size, posSize, IdealCertificate.size_zero]

theorem size_ofIsSumSq {s : MvPolynomial σ ℝ} (hs : IsSumSq s) :
    (ofIsSumSq A hs).size = coeffNorm1 s := by
  simp [ofIsSumSq, size, posSize, IdealCertificate.size_zero]

theorem size_ofIneq {p : MvPolynomial σ ℝ} (hp : p ∈ A.ineq) :
    (ofIneq hp).size = coeffNorm1 p := by
  simp [ofIneq, size, posSize, IdealCertificate.size_zero, coeffNorm1_one]

theorem size_ofIdeal (c : IdealCertificate A) : (ofIdeal c).size = c.size := by
  simp [ofIdeal, size, posSize]

theorem size_add (c c' : Certificate A) : (c.add c').size = c.size + c'.size := by
  simp only [add, size, posSize, List.map_append, List.sum_append, IdealCertificate.size_add]
  ring

theorem size_mulSumSq_le {s : MvPolynomial σ ℝ} (hs : IsSumSq s) (c : Certificate A) :
    (c.mulSumSq hs).size ≤ coeffNorm1 s * c.size := by
  rw [size, size, mul_add]
  refine add_le_add ?_ (c.ideal.size_mulLeft_le s)
  simp only [mulSumSq, posSize, List.map_map]
  rw [← List.sum_map_mul_left]
  refine List.sum_le_sum fun t _ ↦ ?_
  simp only [Function.comp, ← mul_assoc]
  gcongr
  exact coeffNorm1_mul_le _ _

theorem degreeLE_zero (k : ℕ) : (zero A).DegreeLE k :=
  ⟨by simp [zero], IdealCertificate.degreeLE_zero k⟩

theorem degreeLE_ofIsSumSq {s : MvPolynomial σ ℝ} (hs : IsSumSq s) {k : ℕ}
    (hk : s.totalDegree ≤ k) : (ofIsSumSq A hs).DegreeLE k :=
  ⟨by simpa [ofIsSumSq] using hk, IdealCertificate.degreeLE_zero k⟩

theorem degreeLE_ofIneq {p : MvPolynomial σ ℝ} (hp : p ∈ A.ineq) {k : ℕ}
    (hk : p.totalDegree ≤ k) : (ofIneq hp).DegreeLE k :=
  ⟨by simpa [ofIneq] using hk, IdealCertificate.degreeLE_zero k⟩

theorem degreeLE_ofIdeal {c : IdealCertificate A} {k : ℕ} (hk : c.DegreeLE k) :
    (ofIdeal c).DegreeLE k :=
  ⟨by simp [ofIdeal], hk⟩

theorem DegreeLE.add {k : ℕ} (h : c.DegreeLE k) (h' : c'.DegreeLE k) : (c.add c').DegreeLE k :=
  ⟨fun t ht ↦ (List.mem_append.1 ht).elim (h.1 t) (h'.1 t), h.2.add h'.2⟩

theorem DegreeLE.mulSumSq {s : MvPolynomial σ ℝ} (hs : IsSumSq s) {k : ℕ} (h : c.DegreeLE k) :
    (c.mulSumSq hs).DegreeLE (s.totalDegree + k) := by
  refine ⟨fun t ht ↦ ?_, h.2.mulLeft s⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  have := h.1 u hu
  have := totalDegree_mul s u.2
  dsimp only
  omega

theorem widthLE_zero (q : ℕ) : (zero A).WidthLE q := by simp [zero, WidthLE]

theorem widthLE_ofIsSumSq {s : MvPolynomial σ ℝ} (hs : IsSumSq s) (q : ℕ) :
    (ofIsSumSq A hs).WidthLE q := by
  simp [ofIsSumSq, WidthLE]

theorem widthLE_ofIneq {p : MvPolynomial σ ℝ} (hp : p ∈ A.ineq) {q : ℕ} (hq : 1 ≤ q) :
    (ofIneq hp).WidthLE q := by
  simpa [ofIneq, WidthLE] using hq

theorem widthLE_ofIdeal (c : IdealCertificate A) (q : ℕ) : (ofIdeal c).WidthLE q := by
  simp [ofIdeal, WidthLE]

theorem WidthLE.add {q : ℕ} (h : c.WidthLE q) (h' : c'.WidthLE q) : (c.add c').WidthLE q :=
  fun t ht ↦ (List.mem_append.1 ht).elim (h t) (h' t)

theorem WidthLE.mulSumSq {s : MvPolynomial σ ℝ} (hs : IsSumSq s) {q : ℕ} (h : c.WidthLE q) :
    (c.mulSumSq hs).WidthLE q := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  exact h u hu

end Certificate

/-! ### Sum-of-squares proofs -/

/-- `A` proves `g ≥ 0` in degree `k`, with at most `q` inequality hypotheses in each term of the
proof, and size at most `Z`: `g = ∑ s ∏_{p ∈ S} p + ∑ r h` for sums of squares `s`, finite sets
`S` of at most `q` inequality constraints, equality constraints `h`, and polynomials `r`, with
every term of degree at most `k` and `∑ ‖s‖₁ ∏_{p ∈ S} ‖p‖₁ + ∑ ‖r‖₁ ‖h‖₁ ≤ Z`. -/
def Derives (A : System σ) (k q : ℕ) (Z : ℝ) (g : MvPolynomial σ ℝ) : Prop :=
  ∃ c : Certificate A, c.value = g ∧ c.DegreeLE k ∧ c.WidthLE q ∧ c.size ≤ Z

/-- `A` proves `b = 0` in degree `k` with size at most `Z`: `b = ∑ r h` for equality
constraints `h` and polynomials `r` with `deg r + deg h ≤ k` and `∑ ‖r‖₁ ‖h‖₁ ≤ Z`. -/
def DerivesEq (A : System σ) (k : ℕ) (Z : ℝ) (b : MvPolynomial σ ℝ) : Prop :=
  ∃ c : IdealCertificate A, c.value = b ∧ c.DegreeLE k ∧ c.size ≤ Z

namespace Derives

variable {A B : System σ} {k k' q q' : ℕ} {Z Z' Z₁ Z₂ : ℝ} {g g' g₁ g₂ : MvPolynomial σ ℝ}

theorem size_nonneg (h : Derives A k q Z g) : 0 ≤ Z := by
  obtain ⟨c, -, -, -, hZ⟩ := h
  exact c.size_nonneg.trans hZ

/-- The size bounds the proved polynomial: `‖g‖₁ ≤ Z`. -/
theorem coeffNorm1_le (h : Derives A k q Z g) : coeffNorm1 g ≤ Z := by
  obtain ⟨c, rfl, -, -, hZ⟩ := h
  exact c.coeffNorm1_value_le.trans hZ

theorem totalDegree_le (h : Derives A k q Z g) : g.totalDegree ≤ k := by
  obtain ⟨c, rfl, hk, -, -⟩ := h
  exact Certificate.totalDegree_value_le hk

/-- A proof from the empty system is a sum of squares. -/
theorem isSumSq_of_empty (h : Derives (∅ : System σ) k q Z g) : IsSumSq g := by
  obtain ⟨c, rfl, -, -, -⟩ := h
  have hI : c.ideal.value = 0 := by
    have : c.ideal.terms = [] := List.eq_nil_iff_forall_not_mem.2 fun t ht ↦ by
      simpa using c.ideal.mem_eq t ht
    simp [IdealCertificate.value, this]
  rw [Certificate.value, hI, add_zero, Certificate.posValue]
  have key : ∀ l : List (Finset (MvPolynomial σ ℝ) × MvPolynomial σ ℝ),
      (∀ t ∈ l, t.1 = ∅ ∧ IsSumSq t.2) → IsSumSq (l.map fun t ↦ t.2 * ∏ p ∈ t.1, p).sum := by
    intro l hl
    induction l with
    | nil => exact IsSumSq.zero
    | cons t l ih =>
      obtain ⟨h1, h2⟩ := hl t List.mem_cons_self
      rw [List.map_cons, List.sum_cons, h1, prod_empty, mul_one]
      exact h2.add (ih fun t ht ↦ hl t (List.mem_cons_of_mem _ ht))
  refine key _ fun t ht ↦ ⟨?_, c.isSumSq_pos t ht⟩
  have := c.subset_ineq t ht
  simpa [Set.subset_empty_iff] using this

/-- The terms `s ∏_{p ∈ S} p` with `S = ∅` or `S = {b}` add up to `σ₀ + σ₁ b`. -/
private theorem exists_isSumSq_eq_add_mul_aux {b : MvPolynomial σ ℝ}
    (l : List (Finset (MvPolynomial σ ℝ) × MvPolynomial σ ℝ))
    (hl : ∀ t ∈ l, (t.1 = ∅ ∨ t.1 = {b}) ∧ IsSumSq t.2 ∧
      t.2.totalDegree + ∑ p ∈ t.1, p.totalDegree ≤ k) :
    ∃ σ₀ σ₁ : MvPolynomial σ ℝ, IsSumSq σ₀ ∧ IsSumSq σ₁ ∧
      (l.map fun t ↦ t.2 * ∏ p ∈ t.1, p).sum = σ₀ + σ₁ * b ∧ σ₀.totalDegree ≤ k ∧
      (σ₁ = 0 ∨ σ₁.totalDegree + b.totalDegree ≤ k) ∧
      coeffNorm1 σ₀ + coeffNorm1 σ₁ * coeffNorm1 b ≤
        (l.map fun t ↦ coeffNorm1 t.2 * ∏ p ∈ t.1, coeffNorm1 p).sum := by
  induction l with
  | nil => exact ⟨0, 0, IsSumSq.zero, IsSumSq.zero, by simp, by simp, Or.inl rfl, by simp⟩
  | cons t l ih =>
    obtain ⟨σ₀, σ₁, h₀, h₁, he, hd₀, hd₁, hZ⟩ := ih fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)
    obtain ⟨ht | ht, hts, htd⟩ := hl t List.mem_cons_self
    · rw [ht, sum_empty, add_zero] at htd
      refine ⟨t.2 + σ₀, σ₁, hts.add h₀, h₁, ?_, (totalDegree_add _ _).trans (max_le htd hd₀), hd₁,
        ?_⟩
      · rw [List.map_cons, List.sum_cons, he, ht, prod_empty]
        ring
      · rw [List.map_cons, List.sum_cons, ht, prod_empty, mul_one]
        linarith [coeffNorm1_add_le t.2 σ₀]
    · rw [ht, sum_singleton] at htd
      refine ⟨σ₀, t.2 + σ₁, h₀, hts.add h₁, ?_, hd₀, Or.inr ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons, he, ht, prod_singleton]
        ring
      · have h := totalDegree_add t.2 σ₁
        rcases hd₁ with rfl | hd₁
        · rwa [add_zero]
        · exact (Nat.add_le_add_right h _).trans (by omega)
      · rw [List.map_cons, List.sum_cons, ht, prod_singleton]
        nlinarith [coeffNorm1_add_le t.2 σ₁, coeffNorm1_nonneg b]

/-- **A proof from one inequality** `b ≥ 0` is `σ₀ + σ₁ b` for sums of squares `σ₀` and `σ₁`,
with `deg σ₀ ≤ k`, `deg σ₁ + deg b ≤ k` unless `σ₁ = 0`, and `‖σ₀‖₁ + ‖σ₁‖₁ ‖b‖₁ ≤ Z`. -/
theorem exists_isSumSq_eq_add_mul {b : MvPolynomial σ ℝ}
    (h : Derives (System.ineqs {b}) k q Z g) :
    ∃ σ₀ σ₁ : MvPolynomial σ ℝ, IsSumSq σ₀ ∧ IsSumSq σ₁ ∧ g = σ₀ + σ₁ * b ∧
      σ₀.totalDegree ≤ k ∧ (σ₁ = 0 ∨ σ₁.totalDegree + b.totalDegree ≤ k) ∧
      coeffNorm1 σ₀ + coeffNorm1 σ₁ * coeffNorm1 b ≤ Z := by
  classical
  obtain ⟨c, rfl, hd, -, hZ⟩ := h
  have hI : c.ideal.value = 0 := by
    have : c.ideal.terms = [] := List.eq_nil_iff_forall_not_mem.2 fun t ht ↦ by
      simpa using c.ideal.mem_eq t ht
    simp [IdealCertificate.value, this]
  obtain ⟨σ₀, σ₁, h₀, h₁, he, hd₀, hd₁, hZ'⟩ := exists_isSumSq_eq_add_mul_aux c.pos fun t ht ↦
    ⟨Finset.subset_singleton_iff.1 fun p hp ↦ by simpa using c.subset_ineq t ht hp,
      c.isSumSq_pos t ht, hd.1 t ht⟩
  refine ⟨σ₀, σ₁, h₀, h₁, ?_, hd₀, hd₁,
    hZ'.trans ((le_add_of_nonneg_right c.ideal.size_nonneg).trans hZ)⟩
  rw [Certificate.value, hI, add_zero, Certificate.posValue, he]

/-- A proof in degree `k` with size `Z` is one in every degree `k' ≥ k` with every size
`Z' ≥ Z`. -/
theorem mono (h : Derives A k q Z g) (hk : k ≤ k') (hZ : Z ≤ Z') : Derives A k' q Z' g := by
  obtain ⟨c, hc, hd, hw, hs⟩ := h
  exact ⟨c, hc, hd.mono hk, hw, hs.trans hZ⟩

theorem mono_degree (h : Derives A k q Z g) (hk : k ≤ k') : Derives A k' q Z g :=
  h.mono hk le_rfl

theorem mono_size (h : Derives A k q Z g) (hZ : Z ≤ Z') : Derives A k q Z' g :=
  h.mono le_rfl hZ

theorem mono_width (h : Derives A k q Z g) (hq : q ≤ q') : Derives A k q' Z g := by
  obtain ⟨c, hc, hd, hw, hs⟩ := h
  exact ⟨c, hc, hd, hw.mono hq, hs⟩

theorem congr (h : Derives A k q Z g) (e : g = g') : Derives A k q Z g' := e ▸ h

/-- A proof from `A` is one from every system containing `A`. -/
theorem of_subset (hAB : A ⊆ B) (h : Derives A k q Z g) : Derives B k q Z g := by
  obtain ⟨c, hc, hd, hw, hs⟩ := h
  exact ⟨c.ofSubset hAB, hc, hd, hw, hs⟩

/-- A proof with no hypotheses in any of its terms is a proof from every system whose equalities
include those of `A`. -/
theorem of_width_zero (h : Derives A k 0 Z g) (hAB : A.eq ⊆ B.eq) : Derives B k 0 Z g := by
  obtain ⟨c, hc, hd, hw, hs⟩ := h
  have hpos : ∀ t ∈ c.pos, t.1 = ∅ := fun t ht ↦ Finset.card_eq_zero.1 (Nat.le_zero.1 (hw t ht))
  exact ⟨⟨c.pos, ⟨c.ideal.terms, fun t ht ↦ hAB (c.ideal.mem_eq t ht)⟩,
    fun t ht ↦ by simp [hpos t ht], c.isSumSq_pos⟩, hc, hd, hw, hs⟩

/-- When `A` has finitely many inequality constraints, every product uses at most all of them. -/
theorem min_ncard (hA : A.ineq.Finite) (h : Derives A k q Z g) :
    Derives A k (min q A.ineq.ncard) Z g := by
  obtain ⟨c, hc, hd, hw, hs⟩ := h
  refine ⟨c, hc, hd, fun t ht ↦ le_min (hw t ht) ?_, hs⟩
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (c.subset_ineq t ht) hA

theorem zero (A : System σ) (k q : ℕ) (hZ : 0 ≤ Z) : Derives A k q Z 0 :=
  ⟨Certificate.zero A, Certificate.value_zero, Certificate.degreeLE_zero k,
    Certificate.widthLE_zero q, by rw [Certificate.size_zero]; exact hZ⟩

/-- A sum of squares, a product of no constraints. -/
theorem of_isSumSq (A : System σ) {p : MvPolynomial σ ℝ} (hp : IsSumSq p)
    (hdeg : p.totalDegree ≤ k) (hZ : coeffNorm1 p ≤ Z) : Derives A k q Z p :=
  ⟨Certificate.ofIsSumSq A hp, Certificate.value_ofIsSumSq hp,
    Certificate.degreeLE_ofIsSumSq hp hdeg, Certificate.widthLE_ofIsSumSq hp q,
    by rwa [Certificate.size_ofIsSumSq]⟩

theorem one (A : System σ) : Derives A 0 0 1 1 :=
  of_isSumSq A IsSumSq.one (by simp) (by simp [coeffNorm1_one])

/-- An inequality constraint, of size `‖p‖₁`. -/
theorem of_mem {p : MvPolynomial σ ℝ} (hp : p ∈ A.ineq) (hdeg : p.totalDegree ≤ k)
    (hq : 1 ≤ q := by omega) : Derives A k q (coeffNorm1 p) p :=
  ⟨Certificate.ofIneq hp, Certificate.value_ofIneq hp, Certificate.degreeLE_ofIneq hp hdeg,
    Certificate.widthLE_ofIneq hp hq, (Certificate.size_ofIneq hp).le⟩

/-- An equality constraint `h` times any polynomial `r`, of size `‖r‖₁ ‖h‖₁`. -/
theorem ideal {h : MvPolynomial σ ℝ} (hh : h ∈ A.eq) (r : MvPolynomial σ ℝ)
    (hd : r.totalDegree + h.totalDegree ≤ k) :
    Derives A k q (coeffNorm1 r * coeffNorm1 h) (r * h) := by
  refine ⟨.ofIdeal (.ofEq hh r), by simp, Certificate.degreeLE_ofIdeal
    (IdealCertificate.degreeLE_ofEq hh r hd), Certificate.widthLE_ofIdeal _ q, ?_⟩
  rw [Certificate.size_ofIdeal, IdealCertificate.size_ofEq]

theorem add (h₁ : Derives A k q Z₁ g₁) (h₂ : Derives A k q Z₂ g₂) :
    Derives A k q (Z₁ + Z₂) (g₁ + g₂) := by
  obtain ⟨c₁, rfl, hd₁, hw₁, hs₁⟩ := h₁
  obtain ⟨c₂, rfl, hd₂, hw₂, hs₂⟩ := h₂
  exact ⟨c₁.add c₂, Certificate.value_add c₁ c₂, hd₁.add hd₂, hw₁.add hw₂,
    by rw [Certificate.size_add]; exact add_le_add hs₁ hs₂⟩

theorem sum {ι : Type*} (s : Finset ι) {g : ι → MvPolynomial σ ℝ} {Z : ι → ℝ}
    (h : ∀ i ∈ s, Derives A k q (Z i) (g i)) :
    Derives A k q (∑ i ∈ s, Z i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero A k q le_rfl
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

/-- A list sum of proofs. -/
theorem list_sum {α : Type*} (l : List α) {f : α → MvPolynomial σ ℝ} {Z : α → ℝ}
    (h : ∀ x ∈ l, Derives A k q (Z x) (f x)) :
    Derives A k q (l.map Z).sum (l.map f).sum := by
  induction l with
  | nil => simpa using zero A k q le_rfl
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h x List.mem_cons_self).add (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

/-- Multiplying by a sum of squares `s` adds `deg s` to the degree and multiplies the size by
`‖s‖₁`. -/
theorem mul_left {s : MvPolynomial σ ℝ} (hs : IsSumSq s) (h : Derives A k q Z g) :
    Derives A (s.totalDegree + k) q (coeffNorm1 s * Z) (s * g) := by
  obtain ⟨c, rfl, hd, hw, hZ⟩ := h
  exact ⟨c.mulSumSq hs, Certificate.value_mulSumSq hs c, hd.mulSumSq hs, hw.mulSumSq hs,
    (Certificate.size_mulSumSq_le hs c).trans (by gcongr)⟩

/-- Multiplying by a nonnegative constant. -/
protected theorem C_mul {c : ℝ} (hc : 0 ≤ c) (h : Derives A k q Z g) :
    Derives A k q (c * Z) (C c * g) := by
  have := h.mul_left (isSumSq_C hc)
  rwa [totalDegree_C, zero_add, coeffNorm1_C, abs_of_nonneg hc] at this

end Derives

namespace DerivesEq

variable {A B : System σ} {k k' q : ℕ} {Z Z' Z₁ Z₂ : ℝ} {b b' b₁ b₂ : MvPolynomial σ ℝ}

theorem size_nonneg (h : DerivesEq A k Z b) : 0 ≤ Z := by
  obtain ⟨c, -, -, hZ⟩ := h
  exact c.size_nonneg.trans hZ

/-- The size bounds the derived polynomial: `‖b‖₁ ≤ Z`. -/
theorem coeffNorm1_le (h : DerivesEq A k Z b) : coeffNorm1 b ≤ Z := by
  obtain ⟨c, rfl, -, hZ⟩ := h
  exact c.coeffNorm1_value_le.trans hZ

theorem totalDegree_le (h : DerivesEq A k Z b) : b.totalDegree ≤ k := by
  obtain ⟨c, rfl, hk, -⟩ := h
  exact IdealCertificate.totalDegree_value_le hk

/-- A derived equality in degree `k` with size `Z` is one in every degree `k' ≥ k` with every
size `Z' ≥ Z`. -/
theorem mono (h : DerivesEq A k Z b) (hk : k ≤ k') (hZ : Z ≤ Z') : DerivesEq A k' Z' b := by
  obtain ⟨c, hc, hd, hs⟩ := h
  exact ⟨c, hc, hd.mono hk, hs.trans hZ⟩

theorem mono_degree (h : DerivesEq A k Z b) (hk : k ≤ k') : DerivesEq A k' Z b :=
  h.mono hk le_rfl

theorem mono_size (h : DerivesEq A k Z b) (hZ : Z ≤ Z') : DerivesEq A k Z' b :=
  h.mono le_rfl hZ

theorem congr (h : DerivesEq A k Z b) (e : b = b') : DerivesEq A k Z b' := e ▸ h

/-- A derived equality from `A` is one from every system whose equalities include those of `A`. -/
theorem of_subset (hAB : A.eq ⊆ B.eq) (h : DerivesEq A k Z b) : DerivesEq B k Z b := by
  obtain ⟨c, hc, hd, hs⟩ := h
  exact ⟨c.ofSubset hAB, hc, hd, hs⟩

theorem zero (A : System σ) (k : ℕ) (hZ : 0 ≤ Z) : DerivesEq A k Z 0 :=
  ⟨IdealCertificate.zero A, IdealCertificate.value_zero, IdealCertificate.degreeLE_zero k,
    by rw [IdealCertificate.size_zero]; exact hZ⟩

/-- An equality constraint times any polynomial `r`, of size `‖r‖₁ ‖h‖₁`. -/
theorem ideal {h : MvPolynomial σ ℝ} (hh : h ∈ A.eq) (r : MvPolynomial σ ℝ)
    (hd : r.totalDegree + h.totalDegree ≤ k) :
    DerivesEq A k (coeffNorm1 r * coeffNorm1 h) (r * h) :=
  ⟨.ofEq hh r, IdealCertificate.value_ofEq hh r, IdealCertificate.degreeLE_ofEq hh r hd,
    (IdealCertificate.size_ofEq hh r).le⟩

/-- An equality constraint, of size `‖h‖₁`. -/
theorem of_mem {h : MvPolynomial σ ℝ} (hh : h ∈ A.eq) (hd : h.totalDegree ≤ k) :
    DerivesEq A k (coeffNorm1 h) h := by
  simpa [coeffNorm1_one] using ideal hh 1 (by simpa using hd)

theorem add (h₁ : DerivesEq A k Z₁ b₁) (h₂ : DerivesEq A k Z₂ b₂) :
    DerivesEq A k (Z₁ + Z₂) (b₁ + b₂) := by
  obtain ⟨c₁, rfl, hd₁, hs₁⟩ := h₁
  obtain ⟨c₂, rfl, hd₂, hs₂⟩ := h₂
  exact ⟨c₁.add c₂, IdealCertificate.value_add c₁ c₂, hd₁.add hd₂,
    by rw [IdealCertificate.size_add]; exact add_le_add hs₁ hs₂⟩

/-- Multiplying a derived equality by any polynomial `s` adds `deg s` to the degree and
multiplies the size by `‖s‖₁`. -/
theorem mul_left (s : MvPolynomial σ ℝ) (h : DerivesEq A k Z b) :
    DerivesEq A (s.totalDegree + k) (coeffNorm1 s * Z) (s * b) := by
  obtain ⟨c, rfl, hd, hs⟩ := h
  exact ⟨c.mulLeft s, IdealCertificate.value_mulLeft s c, hd.mulLeft s,
    (c.size_mulLeft_le s).trans (by gcongr)⟩

/-- Multiplying by a constant. -/
protected theorem C_mul (c : ℝ) (h : DerivesEq A k Z b) : DerivesEq A k (|c| * Z) (C c * b) := by
  have := h.mul_left (C c)
  rwa [totalDegree_C, zero_add, coeffNorm1_C] at this

theorem neg (h : DerivesEq A k Z b) : DerivesEq A k Z (-b) := by
  have := h.C_mul (-1)
  rwa [abs_neg, abs_one, one_mul, C_neg, C_1, neg_one_mul] at this

theorem sub (h₁ : DerivesEq A k Z₁ b₁) (h₂ : DerivesEq A k Z₂ b₂) :
    DerivesEq A k (Z₁ + Z₂) (b₁ - b₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

theorem sum {ι : Type*} (s : Finset ι) {b : ι → MvPolynomial σ ℝ} {Z : ι → ℝ}
    (h : ∀ i ∈ s, DerivesEq A k (Z i) (b i)) :
    DerivesEq A k (∑ i ∈ s, Z i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero A k le_rfl
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

/-- A list sum of derived equalities. -/
theorem list_sum {α : Type*} (l : List α) {f : α → MvPolynomial σ ℝ} {Z : α → ℝ}
    (h : ∀ x ∈ l, DerivesEq A k (Z x) (f x)) :
    DerivesEq A k (l.map Z).sum (l.map f).sum := by
  induction l with
  | nil => simpa using zero A k le_rfl
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h x List.mem_cons_self).add (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

/-- A derived equality is a proof, with no hypotheses in any term of the proof. -/
theorem derives (h : DerivesEq A k Z b) : Derives A k q Z b := by
  obtain ⟨c, rfl, hd, hs⟩ := h
  exact ⟨.ofIdeal c, Certificate.value_ofIdeal c, Certificate.degreeLE_ofIdeal hd,
    Certificate.widthLE_ofIdeal c q, by rwa [Certificate.size_ofIdeal]⟩

end DerivesEq

end SoS
