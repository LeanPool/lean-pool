/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Seesaw.LatticeAndTorsionDefs
public import LeanPool.GeneralizedRiemannHypothesis.New.Seesaw.IndexTypes

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: Glued lattice is unimodular and real frames exist for the spaces Y_j. -/

@[expose] public section

namespace GRH

open Matrix Fintype
attribute [local simp] Matrix.mul_apply Matrix.diagonal Matrix.of_apply
attribute [local simp ←] Matrix.ext_iff Matrix.submatrix_map
variable {R X ι : Type _} {s N : ℕ} [CommRing R]

/-- A form on `X ⊕ Unit` plus a string of `s` vectors, by blocks: identity on `X`; string vectors
paired antidiagonally to `1`, with `-p` in the middle; for odd `s` the vector of `Unit` has norm
`q` and pairs to `-1` with the middle vector (for even `s` it is a unit vector orthogonal to the
string). -/
private noncomputable def gluedGram {K : Type*} [CommRing K] (p q : K) :
    Matrix ((X ⊕ Unit) ⊕ Fin s) ((X ⊕ Unit) ⊕ Fin s) K :=
  let C : Matrix (X ⊕ Unit) (Fin s) K := of (0 ⊕ᵥ fun _ b ↦ if b = b.rev then -1 else 0)
  fromBlocks (diagonal (1 ⊕ᵥ fun _ : Unit ↦ if Odd s then q else 1)) C Cᵀ
    (of fun b c ↦ if b = c.rev then (if b = c then -p else 1) else 0)

/-- For odd `s`, the reversal `c ↦ s - 1 - c` of `Fin s` fixes exactly the middle index. -/
private lemma eq_rev_iff_of_odd (hs : Odd s) (c : Fin s) : c = c.rev ↔ c = ⟨s / 2, by grind⟩ := by
  grind

/-- For even `s`, the reversal `c ↦ s - 1 - c` of `Fin s` has no fixed point. -/
private lemma ne_rev_of_not_odd (hs : ¬ Odd s) (c : Fin s) : c ≠ c.rev := by grind

/-- A ring homomorphism carries `gluedGram p q` to the form with parameters `(f p, f q)`. -/
private lemma map_gluedGram {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (p q : K) :
    (gluedGram p q).map f = gluedGram (X := X) (s := s) (f p) (f q) := by
  ext ((i | i) | b) ((j | j) | c) <;> simp [gluedGram, apply_ite f, Function.swap]

/-- The matrices `gluedGram p 0` and `gluedGram 0 p` multiply to `1`. -/
private lemma gluedGram_mul_eq_one [Fintype X] {K : Type*} [CommRing K] (p : K) :
    gluedGram (X := X) (s := s) p 0 * gluedGram 0 p = 1 := by
  -- The product is computed block by block, by cases on whether there is a middle vector; `A r`,
  -- `C` and `J r` name the blocks of `gluedGram`.
  let J (r : K) : Matrix (Fin s) (Fin s) K :=
    of fun b c ↦ if b = c.rev then (if b = c then -r else 1) else 0
  let A (r : K) : Matrix (X ⊕ Unit) (X ⊕ Unit) K :=
    diagonal (1 ⊕ᵥ fun _ : Unit ↦ if Odd s then r else 1)
  let C : Matrix (X ⊕ Unit) (Fin s) K := of (0 ⊕ᵥ fun _ b ↦ if b = b.rev then -1 else 0)
  change fromBlocks (A 0) C Cᵀ (J p) * fromBlocks (A p) C Cᵀ (J 0) = 1
  suffices (A 0 * A p + C * Cᵀ = 1 ∧ A 0 * C + C * J 0 = 0 ∧ Cᵀ * C + J p * J 0 = 1) ∧
      Cᵀ * A p + J p * Cᵀ = 0 by
    rw [fromBlocks_multiply, this.1.1, this.1.2.1, this.2, this.1.2.2, fromBlocks_one]
    ext i j
    by_cases equal : i = j <;> simp [equal]
  by_cases hs : Odd s
  · constructor
    · simp [A, C, J, hs, eq_rev_iff_of_odd hs, Function.swap]
      grind
    · simp [A, C, J, hs, eq_rev_iff_of_odd hs, Function.swap, ← Fin.rev_eq_iff]
      grind
  · simp [A, C, J, hs, ne_rev_of_not_odd hs, Function.swap]
    grind

/-- A ring homomorphism carries the graded Gram matrix with parameter `r` to the one with `f r`. -/
private lemma map_gradedGram (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) {S : Type*} [CommRing S]
    (f : S →+* R) (r : S) :
    (gradedGram e r).map f = gradedGram e (f r) := by
  simp [gradedGram, ← ext_iff, reindex_equiv e, apply_ite f]

/-- The image of the graded Gram matrix `gradedGram e N`, with `N` a natural number, under a
ring homomorphism `f` into a star ring is hermitian. -/
private lemma isHermitian_map_gradedGram_natCast (e : (X ⊕ Unit) ⊕ Fin s ≃ ι)
    {S : Type*} [CommRing S] [StarRing R] (f : S →+* R) :
    ((gradedGram e (N : S)).map f).IsHermitian := by
  -- The blocks are `1`, `0`, `0` and a symmetric matrix with entries fixed by `star`.
  rw [map_gradedGram, map_natCast]
  refine (isHermitian_one.fromBlocks (by simp) (.ext fun b c ↦ ?_)).submatrix e.symm
  have h_rev : c = b.rev ↔ b = c.rev := by rw [eq_comm, Fin.rev_eq_iff]
  have h_eq : c = b ↔ b = c := eq_comm
  change star (if c = b.rev then (if c = b then -(N : R) else 1) else 0) =
    if b = c.rev then (if b = c then -(N : R) else 1) else 0
  simp only [h_rev, h_eq, apply_ite star, star_neg, star_natCast, star_one, star_zero]

variable [Fintype ι]

private def latticeWeight [StarRing R] (a : Rˣ) (b : Fin s) : R :=
  if Odd s then 1 else if 2 * (b : ℕ) < s then (a⁻¹ : Rˣ).val else star (a : R)

private lemma star_latticeWeight_mul [StarRing R] (a : Rˣ) (i j : Fin s) (rev : i = j.rev) :
    star (latticeWeight a i) * latticeWeight a j = 1 := by
  by_cases odd : Odd s
  · simp [latticeWeight, odd]
  · have opposite : (2 * (i : ℕ) < s) ↔ ¬ (2 * (j : ℕ) < s) := by
      have positions : (j.rev : ℕ) = s - 1 - j := by
        simp only [Fin.val_rev]
        omega
      rw [rev, positions]
      grind
    by_cases half : 2 * (j : ℕ) < s
    · have other : ¬ (2 * (i : ℕ) < s) := fun h ↦ opposite.1 h half
      simp [latticeWeight, odd, half, other]
    · simp [latticeWeight, odd, half, opposite.2 half, ← star_mul]

/-- Let `e` index `X ⊕ Unit` and a string of `s` vectors by `ι`. Let `J = New.gradedGram e N` be the
form that is the identity on `X ⊕ Unit` and pairs string vectors `b` and `s - 1 - b` to `1`, or to
`-N` if they are equal, carried from `S` to the star ring `R` by `f`; write `π̄ = star π` and
`ā = star a`. The columns of `B = New.gradedLatticeBasis e a π u` are the basis vectors, changed as
follows. For odd `s`, the string vectors are multiplied by `u` and the vector `y` of `Unit` becomes
`y / π̄ + u z / (π π̄)`, with `z` the middle string vector. For even `s`, the first half of the
string is multiplied by `u a⁻¹` and the second half by `u ā`. If `N = π π̄` in `R`, then `Bᴴ J B`
is `gluedGram N 0`, reindexed by `e`. It agrees with `J` except that, for odd `s`, the vector of
`Unit` has norm `0` and pairs to `-1` with the middle vector. -/
private lemma gram_gradedLatticeBasis_eq_gluedGram (e : (X ⊕ Unit) ⊕ Fin s ≃ ι)
    {S : Type*} [CommRing S] [StarRing R] {f : S →+* R} (a : Rˣ) {π : Rˣ} (u : unitary R)
    (hN : f (N : S) = π * star (π : R)) :
    (gradedLatticeBasis e a π u)ᴴ * (gradedGram e (N : S)).map f * gradedLatticeBasis e a π u =
      reindex e e (gluedGram (N : R) 0) := by
  let : Fintype X := Fintype.ofInjective (fun x ↦ e (Sum.inl (Sum.inl x)))
    (e.injective.comp (Sum.inl_injective.comp Sum.inl_injective))
  -- The blocks of the basis are `T`, `0`, `Z`, `D`; the form is `G` on the string.
  let T : Matrix (X ⊕ Unit) (X ⊕ Unit) R :=
    if Odd s then diagonal (1 ⊕ᵥ fun _ : Unit ↦ ((star π)⁻¹ : Rˣ).val) else 1
  let Z : Matrix (Fin s) (X ⊕ Unit) R := of fun b : Fin s ↦
    0 ⊕ᵥ fun _ : Unit ↦ if b = b.rev then (u : R) * ((star π * π)⁻¹ : Rˣ).val else 0
  let δ := latticeWeight (s := s) a
  let D : Matrix (Fin s) (Fin s) R := diagonal fun b ↦ (u : R) * δ b
  let G : Matrix (Fin s) (Fin s) R :=
    of fun b c ↦ f (if b = c.rev then (if b = c then -(N : S) else 1) else 0)
  let C : Matrix (X ⊕ Unit) (Fin s) R := of (0 ⊕ᵥ fun _ b ↦ if b = b.rev then -1 else 0)
  -- The unit `u` drops out as `ū u = 1`. For even `s` the factors `a⁻¹` and `ā` on partners in
  -- the string cancel; for odd `s` the last vector of `X ⊕ Unit` is glued, by `π π̄ = N`.
  have hu : star (u : R) * u = 1 := Unitary.coe_star_mul_self u
  have h_X : Tᴴ * T + Zᴴ * G * Z = diagonal (1 ⊕ᵥ fun _ ↦ if Odd s then 0 else 1) := by
    by_cases hs : Odd s
    · simp [T, Z, G, hs, eq_rev_iff_of_odd hs, apply_ite star, diagonal, ← ext_iff]
      grind [star_mul, star_one, Units.mul_inv, map_natCast]
    · simp [T, Z, G, hs, ne_rev_of_not_odd hs, diagonal, ← ext_iff]
  have h_mixed : Zᴴ * G * D = C ∧ Dᴴ * G * Z = Cᵀ := by
    by_cases hs : Odd s
    · constructor
      · ext (i | i) j
        · simp [Z, D, δ, latticeWeight, G, C, hs]
        · simp [Z, D, δ, latticeWeight, G, C, hs, eq_rev_iff_of_odd hs, apply_ite star]
          grind [star_mul, star_one, Units.mul_inv, map_natCast]
      · ext i (j | j)
        · simp [Z, D, δ, latticeWeight, G, C, hs]
        · simp [Z, D, δ, latticeWeight, G, C, hs, eq_rev_iff_of_odd hs, apply_ite star]
          grind [star_mul, star_one, Units.mul_inv, map_natCast]
    · have zeroZ : Z = 0 := by
        ext i (j | j) <;> simp [Z, ne_rev_of_not_odd hs]
      have zeroC : C = 0 := by
        ext (i | i) j <;> simp [C, ne_rev_of_not_odd hs]
      simp [zeroZ, zeroC]
  have dStar : Dᴴ = diagonal (fun b : Fin s ↦ star ((u : R) * δ b)) := by
    ext b c
    by_cases equal : b = c
    · subst c
      simp [D]
    · simp [D, equal, Ne.symm equal]
  have h_string : Dᴴ * G * D =
      of fun b c ↦ if b = c.rev then (if b = c then -(N : R) else 1) else 0 := by
    rw [dStar]
    ext i j
    rw [Matrix.mul_assoc, diagonal_mul]
    rw [show (G * D) i j = G i j * ((u : R) * δ j) from mul_diagonal _ _ _ _]
    by_cases rev : i = j.rev
    · have cancel :
          star ((u : R) * δ i) * (G i j * ((u : R) * δ j)) = G i j := by
        rw [star_mul]
        calc
          _ = (star (u : R) * u) * (star (δ i) * δ j) * G i j := by ring
          _ = G i j := by rw [hu, star_latticeWeight_mul a i j rev, one_mul, one_mul]
      rw [cancel]
      simp [G, rev, apply_ite f]
    · simp [G, rev]
  have h_basis : gradedLatticeBasis e a π u = reindex e e (fromBlocks T 0 Z D) := rfl
  have h_form : (gradedGram e (N : S)).map f = reindex e e (fromBlocks 1 0 0 G) := by
    simp [gradedGram, G, ← ext_iff, reindex_equiv e, apply_ite f]
  have h_blocks : (fromBlocks T 0 Z D)ᴴ * fromBlocks 1 0 0 G * fromBlocks T 0 Z D =
      fromBlocks (Tᴴ * T + Zᴴ * G * Z) (Zᴴ * G * D) (Dᴴ * G * Z) (Dᴴ * G * D) := by
    simp [fromBlocks_conjTranspose, fromBlocks_multiply]
  have h_gram : (fromBlocks T 0 Z D)ᴴ * fromBlocks 1 0 0 G * fromBlocks T 0 Z D =
      gluedGram (N : R) 0 := by
    simp only [h_blocks, h_X, h_mixed, h_string, gluedGram, C]
  simp [h_basis, h_form, ← h_gram]

/-- Let `e` index `X ⊕ Unit` and a string of `s` vectors by `ι`. Let `J = New.gradedGram e N` be the
form that is the identity on `X ⊕ Unit` and pairs string vectors `b` and `s - 1 - b` to `1`, or to
`-N` if they are equal, carried from `S` to the star ring `R` by `f`. For units `a`, `π` and a
unitary `u` of `R`, the columns of `B = New.gradedLatticeBasis e a π u` are the basis vectors,
changed as follows. For odd `s`, the string vectors are multiplied by `u` and the vector `y` of
`Unit` becomes `y / π̄ + u z / (π π̄)`, with `z` the middle string vector. For even `s`, the first
half of the string is multiplied by `u a⁻¹` and the second half by `u ā`. If `N = π π̄` in `R`,
then `Bᴴ J B` is unimodular over every subring `O` of `R`: it is hermitian and lies in `GL(O)`. -/
lemma isUnimodular_gradedLatticeBasis_gram {s N : ℕ} (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) {S : Type*}
    {O : Subring R} [CommRing S] [StarRing R] {f : S →+* R} {a π : Rˣ} {u : unitary R}
    (hN : f (N : S) = π * star (π : R)) :
    IsUnimodular O ((gradedLatticeBasis e a π u)ᴴ * (gradedGram e (N : S)).map f *
      gradedLatticeBasis e a π u) := by
  let : Fintype X := Fintype.ofInjective (fun x ↦ e (Sum.inl (Sum.inl x)))
    (e.injective.comp (Sum.inl_injective.comp Sum.inl_injective))
  -- The Gram matrix is `gluedGram N 0`, reindexed by `e`; it and its inverse `gluedGram 0 N` have
  -- entries in `O`.
  let B : Matrix ι ι R := gradedLatticeBasis e a π u
  let J : Matrix ι ι R := (gradedGram e (N : S)).map f
  let H (p q : O) : Matrix ι ι O := reindex e e (gluedGram p q)
  have h_hermitian : (Bᴴ * J * B).IsHermitian :=
    isHermitian_conjTranspose_mul_mul B (isHermitian_map_gradedGram_natCast e f)
  have h_inv : H N 0 * H 0 N = 1 := by simp [H, gluedGram_mul_eq_one]
  have h_gram : (H N 0).map O.subtype = Bᴴ * J * B := by
    simp only [B, J, H, gram_gradedLatticeBasis_eq_gluedGram e a u hN, reindex_apply,
      ← submatrix_map, map_gluedGram, map_natCast, map_zero]
  let w : GL ι O := .mkOfMulEqOne (H N 0) (H 0 N) h_inv
  exact ⟨h_hermitian, GeneralLinearGroup.map O.subtype w, ⟨w, rfl⟩, h_gram⟩

/-- The signs on a string of `s` vectors: `-1` at the first `⌊(s + 1) / 2⌋` indices and `1` at
the others. -/
private def stringSign (s : ℕ) (b : Fin s) : ℤˣ := if (b : ℕ) < (s + 1) / 2 then -1 else 1

/-- A complex frame for a string of `s` vectors `e_b`, with `σ = stringSign s`. Column `b` is
`(σ b • e_b + e_{s - 1 - b}) / √2`. At the middle index `b = s - 1 - b` these two terms cancel,
as `σ b = -1`, and `e_b / √N` is added. -/
private noncomputable def stringFrame (s N : ℕ) : Matrix (Fin s) (Fin s) ℂ :=
  of fun a b : Fin s ↦
    (if a = b then ((stringSign s b / √2 : ℝ) : ℂ) else 0) +
      if a = b.rev then ((√2⁻¹ + if a = b then √N⁻¹ else 0 : ℝ) : ℂ) else 0

/-- On a string of `s` vectors `e_b`, take the form that pairs `e_b` and `e_{s - 1 - b}` to `1`, or
to `-N` if they are equal, with `N` a positive integer. Let `σ = stringSign s` be `-1` at the first
`⌊(s + 1) / 2⌋` indices and `1` at the others. The frame `stringFrame s N` has column `b` equal to
`(σ b • e_b + e_{s - 1 - b}) / √2`, or to `e_b / √N` if `b = s - 1 - b`. Its Gram matrix is the
diagonal matrix `signMatrix σ` of the signs `σ b`. -/
private lemma gram_stringFrame_eq_signMatrix {s N : ℕ} (hN : 0 < N) :
    (stringFrame s N)ᴴ *
        (of fun a b : Fin s ↦ if a = b.rev then (if a = b then -(N : ℂ) else 1) else 0) *
        stringFrame s N =
      signMatrix (stringSign s) := by
  -- Away from the middle, columns `a` and `a.rev` span a hyperbolic plane, are orthogonal as their
  -- signs are opposite, and have norms `± 1`; the middle column has norm `-N / N = -1`.
  let σ (b : Fin s) : ℂ := stringSign s b
  let t : ℂ := (√2⁻¹ : ℝ)
  let r : ℂ := (√N⁻¹ : ℝ)
  have ht : t * t = 2⁻¹ := by simp [t, ← mul_inv, ← Complex.ofReal_mul]
  have hr : r * r * N = 1 := by simp [r, ← mul_inv, ← Complex.ofReal_mul, hN.ne']
  have hσ_mid (a : Fin s) (ha : a = a.rev) : σ a = -1 := by
    have h_lt : (a : ℕ) < (s + 1) / 2 := by grind
    simp [σ, stringSign, h_lt]
  have hσ_rev (a : Fin s) (ha : a ≠ a.rev) : σ a * σ a.rev = -1 := by
    have h_iff : (a.rev : ℕ) < (s + 1) / 2 ↔ ¬ (a : ℕ) < (s + 1) / 2 := by grind
    simp only [σ, stringSign, h_iff]
    by_cases h_lt : (a : ℕ) < (s + 1) / 2 <;> simp [h_lt]
  have h_col_mid (b : Fin s) (hb : b = b.rev) (i : Fin s) :
      stringFrame s N i b = if i = b then r else 0 := by
    by_cases hi : i = b <;> simp [stringFrame, ← hb, hi, r, σ, hσ_mid b hb, neg_div]
  have h_col (b : Fin s) (hb : b ≠ b.rev) (i : Fin s) :
      stringFrame s N i b = (if i = b then σ b * t else 0) + if i = b.rev then t else 0 := by
    by_cases hi : i = b <;> simp [stringFrame, hb, hi, t, σ, div_eq_mul_inv]
  have h_star (i b : Fin s) : star (stringFrame s N i b) = stringFrame s N i b := by
    simp [stringFrame, apply_ite star]
  ext a b
  suffices h_entry : ∑ i : Fin s, stringFrame s N i a *
      ((if i = i.rev then -(N : ℂ) else 1) * stringFrame s N i.rev b) = if a = b then σ a else 0 by
    rw [Matrix.mul_assoc]
    simpa [mul_apply, h_star, signMatrix, diagonal_apply, ← Fin.rev_eq_iff] using h_entry
  by_cases ha : a = a.rev
  · simp only [h_col_mid a ha, ite_mul, zero_mul, Fintype.sum_ite_eq', ← ha, hσ_mid a ha]
    by_cases hb : b = b.rev
    · -- Both columns are the middle one, and `r * (-N * r) = -1` by `hr`.
      rw [h_col_mid b hb]
      grind
    · -- Column `b` vanishes at the middle index.
      rw [h_col b hb]
      grind
  · simp only [h_col a ha, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Fintype.sum_ite_eq',
      Fin.rev_rev]
    by_cases hb : b = b.rev
    · -- The middle column vanishes at `a` and `a.rev`.
      simp only [h_col_mid b hb]
      grind
    · -- The entry is `2 * σ a * t * t = σ a` if `b = a` (`ht`), `(σ a * σ b + 1) * t * t = 0` if
      -- `b = a.rev` (`hσ_rev`), and `0` otherwise.
      simp only [h_col b hb]
      grind

/-- For `N = 1` the frame `stringFrame s N` is unitary. -/
private lemma conjTranspose_stringFrame_one_mul_self :
    (stringFrame s 1)ᴴ * stringFrame s 1 = 1 := by
  ext a b
  simp only [stringFrame, stringSign, Complex.ofReal_div, Complex.ofReal_intCast, Real.sqrt_inv,
    Nat.cast_one, inv_one, Real.sqrt_one, Complex.ofReal_add, Complex.ofReal_inv, Matrix.mul_apply,
    conjTranspose_apply, of_apply, star_add, apply_ite star, star_div₀, star_intCast,
    RCLike.star_def,
    Complex.conj_ofReal, star_zero, star_inv₀, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.rev_inj, Matrix.one_apply]
  split_ifs <;>
    first
    | lia
    | norm_cast; grind
    | norm_cast; simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]; grind

/-- Let `e` index `X ⊕ Unit` and a string of `s` vectors by `ι`, and let `N` be a positive integer.
Let `J` be the image under `φ` of `gradedGram e N`, the form that is the identity on `X ⊕ Unit`
and pairs string vectors `b` and `s - 1 - b` to `1`, or to `-N` if they are equal. If exactly
`⌊(s + 1) / 2⌋` of the signs `ε i` are `-1`, then `yᴴ J y = diag(ε)` (`signMatrix ε`) for some
complex matrix `y`, which is unitary if `N = 1`. -/
lemma exists_frame_gradedGram (e : (X ⊕ Unit) ⊕ Fin s ≃ ι)
    (φ : R →+* ℂ) (hN : 0 < N) {ε : ι → ℤˣ} (hε : negCount ε = (s + 1) / 2) :
    ∃ y : Matrix ι ι ℂ, yᴴ * (gradedGram e (N : R)).map φ * y = signMatrix ε ∧
      (N = 1 → yᴴ * y = 1) := by
  let : Fintype X := Fintype.ofInjective (fun x ↦ e (Sum.inl (Sum.inl x)))
    (e.injective.comp (Sum.inl_injective.comp Sum.inl_injective))
  -- Up to a bijection `f` of the indices the signs are `1` on `X ⊕ Unit` and `stringSign s` on
  -- the string. The frame is the identity on `X ⊕ Unit` and `stringFrame s N` on the string.
  let σ : (X ⊕ Unit) ⊕ Fin s → ℤˣ := 1 ⊕ᵥ stringSign s
  have h_card : negCount σ = (s + 1) / 2 := by
    rw [negCount_sumElim]
    simp [stringSign, negCount, card_fin_lt_of_le (show (s + 1) / 2 ≤ s by lia)]
  obtain ⟨f, rfl⟩ : ∃ f : ι ≃ (X ⊕ Unit) ⊕ Fin s, σ ∘ f = ε :=
    exists_equiv_of_card_neg (card_congr e.symm) (hε.trans h_card.symm)
  refine ⟨gradedBlocks e f.symm 1 (stringFrame s N), ?_, fun hN1 ↦ ?_⟩
  · rw [map_gradedGram, map_natCast, gradedGram]
    simp [σ, fromBlocks_conjTranspose, fromBlocks_multiply, gram_stringFrame_eq_signMatrix hN,
      signMatrix, ← ext_iff, reindex_equiv f.symm]
  · simp [hN1, fromBlocks_conjTranspose, fromBlocks_multiply,
      conjTranspose_stringFrame_one_mul_self]

end GRH
