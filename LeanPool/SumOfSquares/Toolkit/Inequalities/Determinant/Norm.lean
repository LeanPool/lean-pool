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

public import LeanPool.SumOfSquares.Toolkit.Inequalities.Determinant.Blade

/-!
# The blade norm identity

* `SoS.Clifford.mul_vec_blade_apply_of_card`: the top component of `u (v₀ ∧ ⋯)` is
  `u ∧ v₀ ∧ ⋯`, for every `u`.
* `SoS.Clifford.mul_vec_blade`: for `u` orthogonal to every `vₐ`, `u (v₀ ∧ ⋯) = u ∧ v₀ ∧ ⋯`, and
  `SoS.Clifford.mul_blade_vec`: `(v₀ ∧ ⋯ ∧ v_{k-1}) u = (-1)^k u (v₀ ∧ ⋯ ∧ v_{k-1})`.
* **The blade norm identity** (`SoS.Clifford.mul_rev_blade`): `α_tilde α = D(v)` for
  `α = v₀ ∧ ⋯ ∧ v_{k-1}`, so `‖α z‖² = D(v) ‖z‖²` for every multivector `z`
  (`SoS.Clifford.normSq_mul_blade`).

**Proof.** For a vector `u`, `(u η)_L = ∑ⱼ (-1)^{ν({j}, {j} △ L)} uⱼ η_{{j} △ L}`: the terms with
`j ∈ L` form `u ∧ η` (Laplace expansion of the minors along the first row), and those with
`j ∉ L` form the contraction `ι_u η`, which vanishes for the blade of vectors orthogonal to `u`
(Laplace expansion along the column `j`, then `∑ⱼ uⱼ vₐⱼ = 0`). The norm identity is proved by
induction on `k`, first for the universal vectors (the rows of a matrix of indeterminates over
`ℤ`, an integral domain): with `u = v₀` and `bₐ = λ vₐ - (u · vₐ) u` orthogonal to `u`,
`λ^k α = u β` for `β = b₁ ∧ ⋯`, so `λ^{2k} α_tilde α = β_tilde u u β = λ β_tilde β = λ D(b) =
λ^{2k} D(v)`, and
`λ = ‖u‖² ≠ 0` cancels. Ring homomorphisms then give every family of vectors.
-/

@[expose] public section

namespace SoS

open Finset

namespace Clifford

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {R : Type*} [CommRing R]

/-! ### Sorted enumerations of finite sets -/

omit [Fintype κ] in
/-- The `c`-th smallest element of `s` has exactly `c` smaller elements in `s`. -/
private theorem card_filter_lt_orderEmbOfFin {n : ℕ} (s : Finset κ) (h : s.card = n)
    (c : Fin n) : #{l ∈ s | l < s.orderEmbOfFin h c} = c := by
  have : {l ∈ s | l < s.orderEmbOfFin h c} =
      (Iio c).map (s.orderEmbOfFin h).toEmbedding := by
    ext l
    simp only [mem_filter, mem_map, mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hl, hlt⟩
      obtain ⟨i, rfl⟩ : l ∈ Set.range (s.orderEmbOfFin h) := by
        rw [range_orderEmbOfFin]; exact hl
      exact ⟨i, (s.orderEmbOfFin h).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨orderEmbOfFin_mem _ _ _, (s.orderEmbOfFin h).lt_iff_lt.2 hi⟩
  rw [this, card_map, Fin.card_Iio]

omit [Fintype κ] in
/-- Removing the `c`-th smallest element of `s` skips `c` in the sorted enumeration. -/
private theorem orderEmbOfFin_of_eq_erase {n : ℕ} {s t : Finset κ} (hs : s.card = n + 1)
    (ht : t.card = n) (c : Fin (n + 1)) (hst : t = s.erase (s.orderEmbOfFin hs c)) (i : Fin n) :
    t.orderEmbOfFin ht i = s.orderEmbOfFin hs (c.succAbove i) := by
  have := orderEmbOfFin_unique ht (f := fun i ↦ s.orderEmbOfFin hs (c.succAbove i))
    (fun i ↦ by
      rw [hst, mem_erase]
      exact ⟨fun h ↦ c.succAbove_ne i ((s.orderEmbOfFin hs).injective h),
        orderEmbOfFin_mem _ _ _⟩)
    ((s.orderEmbOfFin hs).strictMono.comp (Fin.strictMono_succAbove c))
  exact (congrFun this i).symm

omit [Fintype κ] in
private theorem sum_orderEmbOfFin {n : ℕ} (s : Finset κ) (h : s.card = n) (f : κ → R) :
    ∑ j ∈ s, f j = ∑ c, f (s.orderEmbOfFin h c) := by
  conv_lhs => rw [← s.map_orderEmbOfFin_univ h]
  rw [sum_map]
  rfl

omit [Fintype κ] in
private theorem symmDiff_singleton_of_mem {j : κ} {L : Finset κ} (hj : j ∈ L) :
    symmDiff {j} L = L.erase j := by
  ext l
  simp only [mem_symmDiff, mem_singleton, mem_erase]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨h, h'⟩)
    · exact absurd hj h
    · exact ⟨h', h⟩
  · rintro ⟨h, h'⟩
    exact Or.inr ⟨h', h⟩

omit [Fintype κ] in
private theorem symmDiff_singleton_of_notMem {j : κ} {L : Finset κ} (hj : j ∉ L) :
    symmDiff {j} L = insert j L := by
  ext l
  simp only [mem_symmDiff, mem_singleton, mem_insert]
  constructor
  · rintro (⟨rfl, -⟩ | ⟨h, -⟩)
    · exact Or.inl rfl
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inl ⟨rfl, hj⟩
    · exact Or.inr ⟨h, by rintro rfl; exact hj h⟩

omit [Fintype κ] in
private theorem card_filter_lt_symmDiff (j : κ) (L : Finset κ) :
    #{l ∈ symmDiff {j} L | l < j} = #{l ∈ L | l < j} := by
  congr 1
  ext l
  simp only [mem_filter, mem_symmDiff, mem_singleton]
  constructor
  · rintro ⟨(⟨rfl, -⟩ | ⟨h, -⟩), hl⟩
    · exact absurd hl (lt_irrefl _)
    · exact ⟨h, hl⟩
  · rintro ⟨h, hl⟩
    exact ⟨Or.inr ⟨h, hl.ne⟩, hl⟩

omit [Fintype κ] in
private theorem inv_singleton_left (j : κ) (J : Finset κ) : inv {j} J = #{l ∈ J | l < j} := by
  unfold inv
  rw [singleton_product, filter_map, card_map]
  rfl

/-! ### Blades -/

omit [Fintype κ] in
private theorem blade_of_card {k : ℕ} (v : Fin k → κ → R) {I : Finset κ} (h : I.card = k) :
    blade v I = ((Matrix.of v).submatrix id (I.orderEmbOfFin h)).det :=
  dite_eq_left h

omit [Fintype κ] in
/-- The minor of `v` on `s` without its `c`-th smallest element. -/
private theorem blade_erase {n : ℕ} (v : Fin n → κ → R) {s : Finset κ} (hs : s.card = n + 1)
    (c : Fin (n + 1)) {t : Finset κ} (hst : t = s.erase (s.orderEmbOfFin hs c)) :
    blade v t = ((Matrix.of v).submatrix id fun i ↦ s.orderEmbOfFin hs (c.succAbove i)).det := by
  have ht : t.card = n := by
    rw [hst, card_erase_of_mem (orderEmbOfFin_mem _ _ _), hs, Nat.add_sub_cancel]
  rw [blade_of_card v ht]
  congr 1
  ext a i
  simp [orderEmbOfFin_of_eq_erase hs ht c hst i]

/-- `(u x)_L = ∑ⱼ (-1)^{#{l ∈ L : l < j}} uⱼ x_{{j} △ L}`. -/
private theorem mul_vec_apply (u : κ → R) (x : Finset κ → R) (L : Finset κ) :
    mul (vec u) x L = ∑ j, (-1) ^ #{l ∈ L | l < j} * u j * x (symmDiff {j} L) := by
  simp only [mul, vec, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_eq_single {j}]
  · simp [inv_singleton_left, card_filter_lt_symmDiff]
  · intro I _ hI
    simp [hI]
  · simp

/-! ### The product of a vector and a blade -/

/-- The top component of `u (v₀ ∧ ⋯ ∧ v_{k-1})` is `u ∧ v₀ ∧ ⋯ ∧ v_{k-1}`, for every `u`. -/
theorem mul_vec_blade_apply_of_card {k : ℕ} (u : κ → R) (v : Fin k → κ → R) {L : Finset κ}
    (hL : L.card = k + 1) :
    mul (vec u) (blade v) L = blade (Fin.cons u v : Fin (k + 1) → κ → R) L := by
  calc mul (vec u) (blade v) L
      = ∑ j ∈ L, (-1) ^ #{l ∈ L | l < j} * u j * blade v (symmDiff {j} L) := by
        rw [mul_vec_apply]
        refine (sum_subset (subset_univ L) fun j _ hj ↦ ?_).symm
        rw [symmDiff_singleton_of_notMem hj, blade_apply_of_card_ne, mul_zero]
        rw [card_insert_of_notMem hj, hL]
        omega
    _ = ∑ c : Fin (k + 1), (-1) ^ (c : ℕ) * u (L.orderEmbOfFin hL c) *
          ((Matrix.of v).submatrix id fun i ↦ L.orderEmbOfFin hL (c.succAbove i)).det := by
        rw [sum_orderEmbOfFin L hL]
        refine sum_congr rfl fun c _ ↦ ?_
        rw [card_filter_lt_orderEmbOfFin, symmDiff_singleton_of_mem (orderEmbOfFin_mem L hL c),
          blade_erase v hL c rfl]
    _ = _ := by
        rw [blade_of_card _ hL, Matrix.det_succ_row_zero]
        refine sum_congr rfl fun c _ ↦ ?_
        congr 2

omit [Fintype κ] in
/-- The Laplace expansion along the column `j` of the matrix with the columns `j` and `L`. -/
private theorem sum_laplace_of_mem {m : ℕ} (v : Fin (m + 1) → κ → R) {L : Finset κ}
    (hL : L.card = m) {j : κ} (hj : j ∈ L) :
    ∑ a : Fin (m + 1), (-1) ^ (a : ℕ) * v a j *
      ((Matrix.of v).submatrix a.succAbove (L.orderEmbOfFin hL)).det = 0 := by
  obtain ⟨q, hq⟩ : j ∈ Set.range (L.orderEmbOfFin hL) := by
    rw [range_orderEmbOfFin]; exact hj
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun a ↦ Fin.cons (v a j) fun c ↦ v a (L.orderEmbOfFin hL c)
  have h0 : N.det = 0 :=
    Matrix.det_zero_of_column_eq (Fin.succ_ne_zero q).symm fun a ↦ by simp [N, hq]
  rw [← h0, Matrix.det_succ_column_zero]
  refine sum_congr rfl fun a _ ↦ ?_
  congr 2

omit [Fintype κ] in
/-- The Laplace expansion of the minor of `v` on `insert j L` along the column `j`. -/
private theorem blade_insert {m : ℕ} (v : Fin (m + 1) → κ → R) {L : Finset κ}
    (hL : L.card = m) {j : κ} (hj : j ∉ L) :
    blade v (insert j L) = (-1) ^ #{l ∈ L | l < j} * ∑ a : Fin (m + 1), (-1) ^ (a : ℕ) * v a j *
      ((Matrix.of v).submatrix a.succAbove (L.orderEmbOfFin hL)).det := by
  have hs : (insert j L).card = m + 1 := by rw [card_insert_of_notMem hj, hL]
  obtain ⟨p, hp⟩ : j ∈ Set.range ((insert j L).orderEmbOfFin hs) := by
    rw [range_orderEmbOfFin]; exact mem_insert_self j L
  have hpos : #{l ∈ L | l < j} = p := by
    have := card_filter_lt_orderEmbOfFin (insert j L) hs p
    rwa [hp, filter_insert, ite_eq_right (lt_irrefl j)] at this
  have hLe : L = (insert j L).erase ((insert j L).orderEmbOfFin hs p) := by
    rw [hp, erase_insert hj]
  rw [blade_of_card v hs, Matrix.det_succ_column _ p, hpos, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  have hsub : ((Matrix.of v).submatrix id ((insert j L).orderEmbOfFin hs)).submatrix
      a.succAbove p.succAbove = (Matrix.of v).submatrix a.succAbove (L.orderEmbOfFin hL) := by
    ext i i'
    simp [orderEmbOfFin_of_eq_erase hs hL p hLe i']
  rw [hsub, Matrix.submatrix_apply, Matrix.of_apply, id, hp, pow_add]
  ring

/-- For `u` orthogonal to every `vₐ`, the contraction `ι_u (v₀ ∧ ⋯ ∧ v_m)` vanishes. -/
private theorem mul_vec_blade_apply_of_card_add_one {m : ℕ} {u : κ → R}
    {v : Fin (m + 1) → κ → R} (h : ∀ a, ∑ j, u j * v a j = 0) {L : Finset κ}
    (hL : L.card = m) : mul (vec u) (blade v) L = 0 := by
  set S : κ → R := fun j ↦ ∑ a : Fin (m + 1), (-1) ^ (a : ℕ) * v a j *
    ((Matrix.of v).submatrix a.succAbove (L.orderEmbOfFin hL)).det with hS
  have hterm : ∀ j, (-1) ^ #{l ∈ L | l < j} * u j * blade v (symmDiff {j} L) = u j * S j := by
    intro j
    by_cases hj : j ∈ L
    · have hS0 : S j = 0 := sum_laplace_of_mem v hL hj
      rw [symmDiff_singleton_of_mem hj, blade_apply_of_card_ne, hS0]
      · ring
      · rw [card_erase_of_mem hj, hL]
        omega
    · rw [symmDiff_singleton_of_notMem hj, blade_insert v hL hj]
      have hsq : ((-1 : R) ^ #{l ∈ L | l < j}) * (-1) ^ #{l ∈ L | l < j} = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      linear_combination (u j * S j) * hsq
  rw [mul_vec_apply, sum_congr rfl fun j _ ↦ hterm j]
  simp only [hS, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun a _ ↦ ?_
  calc ∑ j, u j * ((-1) ^ (a : ℕ) * v a j *
        ((Matrix.of v).submatrix a.succAbove (L.orderEmbOfFin hL)).det)
      = (-1) ^ (a : ℕ) * ((Matrix.of v).submatrix a.succAbove (L.orderEmbOfFin hL)).det *
          ∑ j, u j * v a j := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ ↦ by ring
    _ = 0 := by rw [h a, mul_zero]

/-- For `u` orthogonal to every `vₐ`, `u (v₀ ∧ ⋯ ∧ v_{k-1}) = u ∧ v₀ ∧ ⋯ ∧ v_{k-1}`. -/
theorem mul_vec_blade {k : ℕ} {u : κ → R} {v : Fin k → κ → R}
    (h : ∀ a, ∑ j, u j * v a j = 0) :
    mul (vec u) (blade v) = blade (Fin.cons u v : Fin (k + 1) → κ → R) := by
  funext L
  by_cases hL : L.card = k + 1
  · exact mul_vec_blade_apply_of_card u v hL
  rw [blade_apply_of_card_ne _ hL]
  by_cases hk : L.card + 1 = k
  · subst hk
    exact mul_vec_blade_apply_of_card_add_one h rfl
  rw [mul_vec_apply]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [blade_apply_of_card_ne, mul_zero]
  by_cases hj : j ∈ L
  · have := card_pos.2 ⟨j, hj⟩
    rw [symmDiff_singleton_of_mem hj, card_erase_of_mem hj]
    omega
  · rw [symmDiff_singleton_of_notMem hj, card_insert_of_notMem hj]
    omega

/-! ### Reversal -/

omit [Fintype κ] [LinearOrder κ] in
/-- The reversal of a multivector of grade `n` is `(-1)^{n(n-1)/2}` times it. -/
private theorem rev_of_grade {n : ℕ} {x : Finset κ → R} (hx : ∀ I, I.card ≠ n → x I = 0) :
    rev x = ((-1) ^ (n * (n - 1) / 2) : R) • x := by
  funext I
  simp only [rev, Pi.smul_apply, smul_eq_mul]
  by_cases hI : I.card = n
  · rw [hI]
  · rw [hx I hI, mul_zero, mul_zero]

omit [Fintype κ] in
private theorem rev_blade {n : ℕ} (v : Fin n → κ → R) :
    rev (blade v) = ((-1) ^ (n * (n - 1) / 2) : R) • blade v :=
  rev_of_grade fun _ hI ↦ blade_apply_of_card_ne v hI

private theorem rev_vec (u : κ → R) : rev (vec u) = vec u := by
  rw [rev_of_grade (n := 1)]
  · simp
  · intro I hI
    refine sum_eq_zero fun j _ ↦ ite_eq_right ?_
    rintro rfl
    exact hI (card_singleton j)

omit [Fintype κ] [LinearOrder κ] in
private theorem rev_smul (c : R) (x : Finset κ → R) : rev (c • x) = c • rev x := by
  funext I
  simp only [rev, Pi.smul_apply, smul_eq_mul]
  ring

/-- For `u` orthogonal to every `vₐ`, `(v₀ ∧ ⋯ ∧ v_{k-1}) u = (-1)^k u (v₀ ∧ ⋯ ∧ v_{k-1})`. -/
theorem mul_blade_vec {k : ℕ} {u : κ → R} {v : Fin k → κ → R}
    (h : ∀ a, ∑ j, u j * v a j = 0) :
    mul (blade v) (vec u) = ((-1) ^ k : R) • mul (vec u) (blade v) := by
  have h1 := congrArg rev (mul_vec_blade h)
  rw [rev_mul, rev_vec, rev_blade, rev_blade, Clifford.smul_mul, ← mul_vec_blade h,
    Nat.triangle_succ, pow_add, ← smul_smul] at h1
  have hs : ((-1 : R) ^ (k * (k - 1) / 2)) * (-1) ^ (k * (k - 1) / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc mul (blade v) (vec u)
      = ((-1 : R) ^ (k * (k - 1) / 2) * (-1) ^ (k * (k - 1) / 2)) • mul (blade v) (vec u) := by
        rw [hs, one_smul]
    _ = _ := by rw [← smul_smul, h1, smul_smul, hs, one_smul]

/-! ### The blade norm identity -/

omit [Fintype κ] [LinearOrder κ] in
/-- The reversal commutes with ring homomorphisms of the coefficients. -/
private theorem map_rev {S : Type*} [CommRing S] (f : R →+* S) (x : Finset κ → R) :
    (fun I ↦ f (rev x I)) = rev fun I ↦ f (x I) := by
  funext I
  simp [rev]

private theorem mul_rev_blade_fin_zero (v : Fin 0 → κ → R) :
    mul (rev (blade v)) (blade v) = gramDet v • one := by
  rw [rev_blade, blade_fin_zero]
  simp [gramDet, Clifford.one_mul]

/-- The blade norm identity transfers along ring homomorphisms. -/
private theorem mul_rev_blade_map {S : Type*} [CommRing S] (f : R →+* S) {k : ℕ}
    (v : Fin k → κ → R) (H : mul (rev (blade v)) (blade v) = gramDet v • one) :
    mul (rev (blade fun a j ↦ f (v a j))) (blade fun a j ↦ f (v a j)) =
      gramDet (fun a j ↦ f (v a j)) • one := by
  rw [← map_blade, ← map_rev, ← Clifford.map_mul, H, ← map_gramDet]
  funext I
  simp [one, apply_ite f]

/-- The induction step for the universal vectors: `λ^{2k} α_tilde α = λ^{2k} D(v)`, then cancel. -/
private theorem mul_rev_blade_universal_succ {k : ℕ}
    (ih : ∀ w : Fin k → κ → MvPolynomial (Fin (k + 1) × κ) ℤ,
      mul (rev (blade w)) (blade w) = gramDet w • one) :
    mul (rev (blade fun a j ↦ (MvPolynomial.X (a, j) : MvPolynomial (Fin (k + 1) × κ) ℤ)))
        (blade fun a j ↦ MvPolynomial.X (a, j)) =
      gramDet (fun a j ↦ (MvPolynomial.X (a, j) : MvPolynomial (Fin (k + 1) × κ) ℤ)) • one := by
  set V : Fin (k + 1) → κ → MvPolynomial (Fin (k + 1) × κ) ℤ := fun a j ↦ MvPolynomial.X (a, j)
  set u := V 0
  set w : Fin k → κ → MvPolynomial (Fin (k + 1) × κ) ℤ := Fin.tail V
  set lam := ∑ i, u i ^ 2 with hlam
  set b : Fin k → κ → MvPolynomial (Fin (k + 1) × κ) ℤ :=
    fun a j ↦ lam * w a j - (∑ i, u i * w a i) * u j
  have hV : (Fin.cons u w : Fin (k + 1) → κ → _) = V := Fin.cons_self_tail V
  have horth : ∀ a, ∑ j, u j * b a j = 0 := by
    intro a
    have : ∑ j, u j * b a j = lam * ∑ j, u j * w a j - (∑ i, u i * w a i) * ∑ j, u j ^ 2 := by
      simp only [b, mul_sub, sum_sub_distrib, mul_sum]
      congr 1 <;> exact sum_congr rfl fun j _ ↦ by ring
    rw [this, hlam]
    ring
  have h1 : blade (Fin.cons u b) = lam ^ k • blade V := by
    have := blade_cons_orth u w
    rw [hV] at this
    exact this
  have h2 : mul (vec u) (blade b) = blade (Fin.cons u b) := mul_vec_blade horth
  have h3 : lam * gramDet b = lam ^ (2 * k) * gramDet V := by
    have := gramDet_orth u w
    rw [hV] at this
    exact this
  have hvec : mul (vec u) (vec u) = lam • one := mul_vec_self u
  have key : lam ^ (2 * k) • mul (rev (blade V)) (blade V) =
      lam ^ (2 * k) • (gramDet V • one) := by
    calc lam ^ (2 * k) • mul (rev (blade V)) (blade V)
        = mul (rev (lam ^ k • blade V)) (lam ^ k • blade V) := by
          rw [rev_smul, Clifford.smul_mul, Clifford.mul_smul, smul_smul, ← pow_add, two_mul]
      _ = mul (rev (mul (vec u) (blade b))) (mul (vec u) (blade b)) := by rw [h2, h1]
      _ = mul (rev (blade b)) (mul (mul (vec u) (vec u)) (blade b)) := by
          rw [rev_mul, rev_vec,
            Clifford.mul_assoc (rev (blade b)) (vec u) (mul (vec u) (blade b)),
            Clifford.mul_assoc (vec u) (vec u) (blade b)]
      _ = lam • mul (rev (blade b)) (blade b) := by
          rw [hvec, Clifford.smul_mul, Clifford.one_mul, Clifford.mul_smul]
      _ = (lam * gramDet b) • one := by rw [ih, smul_smul]
      _ = lam ^ (2 * k) • (gramDet V • one) := by rw [h3, smul_smul]
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨j₀⟩⟩
  · have hb0 : blade V = 0 := by
      funext I
      exact blade_apply_of_card_ne V (by simp [Finset.eq_empty_of_isEmpty I])
    have hg0 : gramDet V = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ by simp
    rw [hb0, hg0]
    funext I
    simp [mul]
  · have hlam0 : lam ≠ 0 := by
      intro h0
      have := congrArg (MvPolynomial.eval fun p : Fin (k + 1) × κ ↦
        if p = (0, j₀) then (1 : ℤ) else 0) h0
      simp [hlam, u, V] at this
    funext I
    have := congrFun key I
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    exact mul_left_cancel₀ (pow_ne_zero _ hlam0) this

/-- The blade norm identity for the universal vectors, the rows of a matrix of indeterminates. -/
private theorem mul_rev_blade_universal (k : ℕ) :
    mul (rev (blade fun a j ↦ (MvPolynomial.X (a, j) : MvPolynomial (Fin k × κ) ℤ)))
        (blade fun a j ↦ MvPolynomial.X (a, j)) =
      gramDet (fun a j ↦ (MvPolynomial.X (a, j) : MvPolynomial (Fin k × κ) ℤ)) • one := by
  induction k with
  | zero => exact mul_rev_blade_fin_zero _
  | succ k ih =>
    refine mul_rev_blade_universal_succ fun w ↦ ?_
    have hw : (fun a j ↦ MvPolynomial.eval₂Hom (Int.castRingHom _) (fun p ↦ w p.1 p.2)
        (MvPolynomial.X (a, j))) = w := by
      funext a j
      simp
    rw [← hw]
    exact mul_rev_blade_map _ _ ih

/-- **The blade norm identity**: `α_tilde α = det [vₐ · v_b]` for the blade `α = v₀ ∧ ⋯ ∧
v_{k-1}`. -/
theorem mul_rev_blade {k : ℕ} (v : Fin k → κ → R) :
    mul (rev (blade v)) (blade v) = gramDet v • one := by
  have hv : (fun a j ↦ MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p : Fin k × κ ↦ v p.1 p.2)
      (MvPolynomial.X (a, j))) = v := by
    funext a j
    simp
  rw [← hv]
  exact mul_rev_blade_map _ _ (mul_rev_blade_universal k)

/-- `‖α z‖² = det [vₐ · v_b] ‖z‖²` for the blade `α = v₀ ∧ ⋯ ∧ v_{k-1}` and every multivector
`z`. -/
theorem normSq_mul_blade {k : ℕ} (v : Fin k → κ → R) (z : Finset κ → R) :
    normSq (mul (blade v) z) = gramDet v * normSq z := by
  rw [normSq_eq, normSq_eq, rev_mul, Clifford.mul_assoc, ← Clifford.mul_assoc (rev (blade v)),
    mul_rev_blade, Clifford.smul_mul, Clifford.one_mul, Clifford.mul_smul]
  rfl

end Clifford

end SoS
