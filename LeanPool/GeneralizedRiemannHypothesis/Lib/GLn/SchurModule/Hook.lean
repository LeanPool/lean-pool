/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.GLn.SchurModule.RationalRep

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Standard basis theorem for Schur (dual Weyl) modules over any ring, with character
(known result; see Lib.GLn.SchurModule.MinorBasis).

This file: Weights majorised by λ, extremal weights have multiplicity one, symmetric power case.
Positivity and crude bound for Fischer norms of products of minors. -/

@[expose] public section

namespace GRH

variable {Φ R} [CommRing R] [Fintype Φ] {n n' : Φ → _} {κ} [∀ τ, Fintype (n τ)]
  [∀ τ, Fintype (n' τ)] (e : ∀ τ, n τ ≃ Fin (rankAt n τ)) (i : WeylIndexFam n κ)

open MvPolynomial Finset Matrix PolyRep Equiv Fintype

attribute [local simp] tableauWeight rowSubst permArray weylEval minor tableauPoly
  Finsupp.single_apply ite_and RingHom.map_det highestPoly
  AlgHom.map_det Matrix.map diagramWeight sum_card_fiberwise_eq_card_filter Fin.val_inj weylKernel

omit [Fintype Φ] in
lemma tableau_col_injective [Finite Φ] τ h j : ((i τ).val h j).Injective := by
  let := Fintype.ofFinite Φ
  intro _ _ equal
  by_contra different
  exact (@linearIndependent_nablaBasis _ ℤ).ne_zero i (by
    simpa [nablaBasis, prod_eq_zero_iff] using
      ⟨τ, h, j, det_zero_of_row_eq different (by aesop)⟩)

omit [Fintype Φ] in
/-- For a family i of chosen standard fillings and a place τ, the total number of entries of
i_τ, summed over all rows a, equals Σ_{h<|n_τ|} h·κ_τ(h). -/
lemma sum_tableauWeight τ : ∑ a, tableauWeight i τ a = ∑ h ∈ range (rankAt n τ), h * κ τ h := by
  simp [sum_comm, sum_range, mul_comm]

/-- For a set A of rows at τ, the number of entries of i_τ lying in A is at most Σ_{j<|A|}
λ(τ,j), where λ(τ,j) = Σ_{j<h<|n_τ|} κ_τ(h); if equality holds, all entries of columns of
height at most |A| lie in A. -/
lemma sum_tableauWeight_le τ A : A.sum (tableauWeight i τ ·) ≤ (range #A).sum
  (diagramWeight (rankAt n) κ ⟨τ, ·⟩) ∧ (∑ x ∈ range #A, (diagramWeight (rankAt n) κ) (τ, x) ≤
  A.sum (tableauWeight i τ ·) → ∀ h j s, h.val ≤ #A → (i τ).val h j s ∈ A) := by
  have c (p : Σ h, Fin (κ ..)) := le_min (card_le_card_of_injOn (t := A) _
    (mem_filter_univ · |>.1) (tableau_col_injective i τ _ p.2).injOn) (card_le_univ _)
  simpa [-mem_range, mul_comm, Fintype.sum_sigma, sum_range (n := rankAt ..), sum_comm] using
    And.intro (sum_mono c) fun e h j s _ ↦ card_filter_eq_iff.1
    (congr($((Pi.le_def.2 c).eq_of_not_lt ((sum_strictMono ·).mt e)) ⟨h, j⟩).trans (by simpa)) s

omit [Fintype Φ] [∀ τ, Fintype (n' τ)] in
lemma PolyRep.eval_rowSubst z y f : eval y (@rowSubst Φ R _ n n' _ z f) = eval (fun x ↦ ∑ a,
    z _ x.1.2 a * y (⟨_, a⟩, x.2)) f := (comp_aeval_apply _ (aeval y) f).trans (by simp)

/-- If the sizes fit κ (`FitsRanks`), then ∏_τ det(y_τ)^{d_τ} · S_κ(z) ev_y = ev_{zy}, where ev
is the evaluation vector, y_τ the first |n_τ| columns of block τ, and d_τ is given by
`schurDetExp`. -/
lemma schur_mulVec_weylEval (h : FitsRanks n n' κ) z y :
  (detPow R n (schurDetExp n n' κ)).eval y • schur κ z *ᵥ weylEval n κ y = weylEval n' κ fun x ↦
  ∑ a, z _ x.1.2 a * y (⟨_, a⟩, x.2) := funext (by simpa [↓PolyRep.eval_rowSubst,
  mulVec_apply_eq_sum, mul_sum, mul_rotate'] using congr(eval y $(sum_schur_smul_nablaBasis h _ ·)))

lemma schur_mulVec_weylEval_of_detExp_zero (h : FitsRanks n n' κ) (d :
  schurDetExp n n' κ = 0) z (y : _ → R) : schur κ z *ᵥ weylEval n κ y = weylEval n'
  κ fun x ↦ ∑ a, z _ x.1.2 a * y (⟨_, a⟩, x.2) := by simp [← schur_mulVec_weylEval, *]

lemma weylKernel_mem_nablaFam y : weylKernel n κ y ∈ nablaFam R n κ :=
  rowSubst_mem_nabla _ prod_tableauPoly_mem_nabla

lemma PolyRep.eval_weylKernel_permArray : (weylKernel n κ (permArray e)).eval (permArray e) =
  (1 : R) := by simp [reindex_equiv (e _).symm, ← diagonal.eq_1]

/-- Let w be the permutation matrix of the row numbering e, φ a linear form, b_i a basis
product. If φ(b_i) ≠ 0 forces b_i to have degree ≥ λ_τ(e a) in every row (τ,a), then φ(b_i)
= φ(f_λ(wᵀx))·b_i(w), f_λ = `highestPoly`. -/
lemma map_nablaBasis_eq_mul_weylEval (φ : _ →ₗ[R] R) (h : φ (nablaBasis R n κ i) ≠ 0 → ∀ τ a,
  diagramWeight (rankAt n) κ (τ, e τ a) ≤ tableauWeight i τ a) : φ (nablaBasis R n κ i) =
  φ (weylKernel n κ (permArray e)) * weylEval n κ (permArray e) i := by
  by_cases! p : ∀ τ h j s, e τ ((i τ).val h j s) < h
  · rw [mul_comm, ← smul_eq_mul, ← map_smul]
    simp only [nablaBasis, tableauPoly, minor, Function.comp_apply, weylEval, map_prod,
      RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map, of_apply, eval_X, permArray, weylKernel,
      rowSubst, Fin.val_inj, ite_smul, one_smul, zero_smul, highestPoly,
      AlgHom.map_det, AlgHom.mapMatrix_apply, aeval_X, ← C_mul',
      MonoidWithZeroHom.map_ite_one_zero, ← prod_mul_distrib, ← det_mul]
    congr!
    ext row col
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [sum_eq_ite ⟨_, p ..⟩] <;> aesop
  · obtain ⟨τ, k, j, s, p⟩ := p
    convert (mul_zero _).symm
    · by_contra nonzero
      simpa [p.not_gt] using (sum_tableauWeight_le i τ ((Iio k).map (e τ).symm)).2 (by
        grw [← h nonzero]
        simp [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio]) _ j s
    · simp only [weylEval, nablaBasis, tableauPoly, minor, Function.comp_apply, map_prod,
        RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map, of_apply, eval_X, permArray]
      repeat apply prod_eq_zero (mem_univ ‹_›)
      grind only [det_eq_zero_of_row_eq_zero s, of_apply]

omit [Fintype Φ] in
private lemma rename_aeval_monomial {m σ : Type} (q : σ ≃ m) (d : σ →₀ ℕ) :
    rename (fun x ↦ q.symm x.1.2) (aeval (R := R)
      (fun x ↦ (X ⟨⟨(), q x⟩, 0⟩ : MvPolynomial (((_ : Unit) × m) × ℕ) R)) (monomial d 1)) =
      monomial d 1 := by
  rw [rename_aeval]
  simpa using aeval_X_left_apply (monomial d (1 : R))

omit [Fintype Φ] in
/-- One place, |m| > 1, a columns of height 1, none of heights 2, …, |m|−1: the basis products are
the monomials of degree a in the first column of variables, each once. -/
private lemma exists_nablaBasis_eq_aeval_monomial [Nontrivial R] {a m σ} [Fintype m] [Fintype σ]
    {k} (q : σ ≃ m) (h : 1 < card m) (hκ : ∀ i > 0, i < card m → k i = ite (i = 1) a 0)
    (s : ∑ h ∈ range (card m), h * k h = a) :
    ∃ φ : WeylIndexFam (fun _ : Unit ↦ m) (fun () ↦ k) ≃ Monomials σ a, ∀ i,
      nablaBasis R (fun _ ↦ m) (fun () ↦ k) i = aeval (R := R)
        (fun x ↦ (X ⟨⟨(), q x⟩, 0⟩ : MvPolynomial (((_ : Unit) × m) × ℕ) R))
        (monomial (φ i).val 1) := by
  choose φ B using fun i ↦ (⟨⟨∑ h, ∑ j, ∑ s, .single (q.symm ((i ()).val h j s)) 1, by
    simp [@sum_comm _ _ σ, ← s, sum_range, mul_comm, @eq_comm σ _ (q.symm _)]⟩, by
    simp only [nablaBasis, univ_unique, PUnit.default_eq_unit, tableauPoly, minor,
      Function.comp_apply, prod_singleton, monomial_sum_one, ← X.eq_1, map_prod, aeval_X,
      apply_symm_apply]; congr! with ⟨_ | _ | _⟩ <;> simp [univ_eq_empty]
    grind [Fin]⟩ : ∃ d : Monomials σ a, nablaBasis R (fun _ ↦ m) (fun () ↦ k) i = aeval (R := R)
      (fun x ↦ (X ⟨⟨(), q x⟩, 0⟩ : MvPolynomial (((_ : Unit) × m) × ℕ) R)) (monomial d.val 1))
  have image i : rename (q.symm ·.1.2) (nablaBasis R (fun _ ↦ m) (fun () ↦ k) i) =
      monomial (φ i).val 1 := by rw [B, rename_aeval_monomial]
  refine ⟨.ofBijective φ ⟨fun i j c ↦ (@linearIndependent_nablaBasis _ R).injective (by grind),
    fun ⟨d, _⟩ ↦ ?_⟩, B⟩
  have member : aeval (R := R) (fun x ↦ (X ⟨⟨(), q x⟩, 0⟩ : MvPolynomial (((_ : Unit) × m) × ℕ) R))
      (monomial d 1) ∈ nablaFam R (fun _ ↦ m) fun () ↦ k := by
    simp_all only [gt_iff_lt, monomial_eq, C_1, Finsupp.prod_pow, one_mul, map_prod, map_pow,
      aeval_X, mem_finsuppAntidiag, subset_univ, and_true, mem_nabla, borelMul,
      zero_add, range_one, sum_singleton, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum,
      diagramWeight, univ_unique, PUnit.default_eq_unit]
    rw [sum_eq_ite 1] <;> simp_all <;> grind
  by_contra! missing
  have equal := congr((rename (q.symm ·.1.2) $(sum_coords_nablaBasis member)).coeff d)
  rw [rename_aeval_monomial, coeff_monomial, ite_eq_left rfl, map_sum, coeff_sum,
    Finset.sum_eq_zero fun i _ ↦ by
      rw [map_smul, image, smul_monomial, coeff_monomial, ite_eq_right]
      exact fun same ↦ missing i (Subtype.ext same.symm)] at equal
  exact zero_ne_one equal

/-- One place, |m| > 1, a columns of height 1, none of heights 2, …, |m|−1: up to a bijection φ
of basis indices with degree a monomials, c^a·S(z) is the transpose of the symmetric power
`symPowMatrix` a of c·zᵀ, for complex c, z. -/
lemma schur_one_row_eq_symPowMatrix {a m σ} [Fintype m] [Fintype σ] {k} (q : σ ≃ m) (h : 1 < card m)
  (hκ : ∀ i > 0, i < card m → k i = ite (i = 1) a 0) : ∃ φ : _ ≃ _, ∀ (c : ℂ) z i j, c ^ a * schur
  (fun () ↦ k) (fun _ ↦ z) i j = symPowMatrix a (c • zᵀ.submatrix q q) (φ j) (φ i) := by
  have s : ∑ h ∈ range (card m), h * k h = a := by grind [sum_eq_ite 1]
  obtain ⟨φ, B⟩ := exists_nablaBasis_eq_aeval_monomial (R := ℂ) q h hκ s
  use φ, fun c z ↦ congrFun₂ (.trans (funext₂ (by simp [schur_smul, s]))
    (schur_eq_of_expansion (z := fun () ↦ c • z) (by
      simpa [*, monomial_eq, reindex_equiv q, ↓← φ.sum_comp, symPowMatrix, linSubst] using fun j ↦
        congrArg (aeval fun x ↦ (X ⟨⟨(), q x⟩, 0⟩ : MvPolynomial (((_ : Unit) × m) × ℕ) ℂ))
          (sum_monomials_eq_of_isHomogeneous ((φ j).isHomogeneous_linSubst _)))))

open Finsupp Nat RingHom
variable {Φ : _} [Fintype Φ] {κ : Φ → ℕ → ℕ} {N : Φ → ℕ} {L : ℕ}

/-- The hook number ⟨f,f⟩ = f(∂)f(0) is positive, where f is the product over τ and h < N_τ of
the leading principal h×h minors raised to κ_τ(h). -/
@[simp] lemma hookNumber_pos : 0 < hookNumber κ N := (fockPairing_star_self_pos
  (ne_of_apply_ne (eval (permArray fun _ ↦ (↑))) (by simp [highestPoly, tableauPoly, minor, map_det,
  Matrix.map, permArray, Fin.val_inj, ← diagonal.eq_1]))).trans_eq (congr (by simp) rfl)

@[simp] lemma hookNumber_ne_zero : hookNumber κ N ≠ 0 := hookNumber_pos.ne'

private lemma prod_factorial_le_factorial_sum {ι : Type} (s : Finset ι) (a : ι → ℕ) :
    ∏ i ∈ s, (a i)! ≤ (∑ i ∈ s, a i)! :=
  le_of_dvd (factorial_pos _) (prod_factorial_dvd_factorial_sum s a)

/-- Two monomials with coefficients `± 1` have Fock pairing at most `d !`, where `d` is the degree
of the first. -/
private lemma fockPairing_monomial_monomial_le {σ : Type} (α β : σ →₀ ℕ) (ε ε' : ℤˣ) :
    fockPairing ℤ (monomial α (ε : ℤ)) (monomial β (ε' : ℤ)) ≤ (α.degree)! := by
  classical
  have h_factorial : (α.prod fun _ a ↦ a !) ≤ (α.degree)! :=
    prod_factorial_le_factorial_sum α.support α
  have h_unit : (ε : ℤ) * ε' ≤ 1 := Int.le_of_dvd one_pos (ε.isUnit.mul ε'.isUnit).dvd
  have h_coeff : (ε : ℤ) * (monomial β (ε' : ℤ)).coeff α ≤ 1 := by grind [coeff_monomial]
  grw [fockPairing_monomial, h_coeff, mul_one, h_factorial]

/-- Take at each place `τ` a filling `T τ` with `κ τ h` columns of height `h` for `h < N τ`, and
multiply the minors of all columns. If the degree `∑ τ, ∑ h < N τ, h * κ τ h` of this product is at
most `L`, then its Fock pairing with itself is at most `L ^ (3 * L)`. -/
private lemma fockPairing_tableauPoly_le {n : Φ → Type} (T : ∀ τ : Φ, @Tableau (n τ) (N τ) (κ τ))
    (h_degree : ∑ τ : Φ, ∑ h ∈ range (N τ), h * κ τ h ≤ L) :
    fockPairing ℤ (∏ τ : Φ, tableauPoly ℤ (Sigma.mk τ) (T τ))
      (∏ τ : Φ, tableauPoly ℤ (Sigma.mk τ) (T τ)) ≤ (L : ℤ) ^ (3 * L) := by
  classical
  -- Expand each minor over permutations. The product becomes a sum of signed monomials of degree
  -- `d`, one for each choice `s : S` of a permutation for every column, and `card S ≤ d !`.
  let S : Type := ∀ (τ : Φ) (h : Fin (N τ)), Fin (κ τ h) → Equiv.Perm (Fin h)
  let α (s : S) : (Σ τ : Φ, n τ) × ℕ →₀ ℕ :=
    ∑ τ : Φ, ∑ h : Fin (N τ), ∑ j : Fin (κ τ h), ∑ i : Fin h, single (⟨τ, T τ h j (s τ h j i)⟩, i) 1
  let ε (s : S) : ℤˣ := ∏ τ : Φ, ∏ h : Fin (N τ), ∏ j : Fin (κ τ h), (s τ h j).sign
  let d : ℕ := ∑ τ : Φ, ∑ h : Fin (N τ), κ τ h * h
  have h_expand :
      ∏ τ : Φ, tableauPoly ℤ (Sigma.mk τ) (T τ) = ∑ s : S, monomial (α s) (ε s : ℤ) := by
    simp_rw [tableauPoly, minor, det_apply, prod_univ_sum, prod_smul, of_apply, X,
      ← monomial_sum_one, smul_monomial]
    simp [α, ε, S, Units.smul_def]
  have h_degree_eq (s : S) : (α s).degree = d := by simp [α, d]
  have h_card : Fintype.card S ≤ d ! := by
    -- the product over all columns of (height)! is at most the factorial of the sum of the heights
    let height : (Σ (τ : Φ) (h : Fin (N τ)), Fin (κ τ h)) → ℕ := fun ⟨_, h, _⟩ ↦ h
    simpa [S, d, height, Fintype.card_perm, Fintype.prod_sigma, Fintype.sum_sigma] using
      prod_factorial_le_factorial_sum univ height
  have h_d_le : d ≤ L := by simpa only [d, sum_range, mul_comm] using h_degree
  rw [h_expand]
  calc
    _ = ∑ s : S, ∑ t : S, fockPairing ℤ (monomial (α s) (ε s : ℤ)) (monomial (α t) (ε t : ℤ)) := by
      simp_rw [LinearMap.map_sum₂, map_sum]
    _ ≤ ∑ _s : S, ∑ _t : S, (d ! : ℤ) := by
      gcongr with s _ t
      grw [fockPairing_monomial_monomial_le, h_degree_eq]
    _ = Fintype.card S * (Fintype.card S * (d ! : ℤ)) := by simp
    _ ≤ (d ! : ℤ) ^ 3 := by grw [h_card, h_card, pow_three]
    _ ≤ ((L : ℤ) ^ L) ^ 3 := by grw [h_d_le, factorial_le_pow, cast_pow]
    _ = (L : ℤ) ^ (3 * L) := by rw [← pow_mul, mul_comm]

/-- Suppose the diagrams with `κ τ h` columns of height `h < N τ` have at most `L` boxes in total,
that is, Σ_τ Σ_{h<N τ} h·κ τ h ≤ L. Then `hookNumber κ N` is at most `(L ^ L) ^ 3`. Here
`hookNumber κ N` is the integer ⟨f,f⟩ = f(∂)f(0), where f is the product over places τ and heights
h < N τ of the leading principal h×h minors raised to the power κ τ h. -/
lemma hookNumber_le (h_degree : ∑ τ : Φ, ∑ h ∈ range (N τ), h * κ τ h ≤ L) :
    hookNumber κ N ≤ ((L : ℤ) ^ L) ^ 3 := by
  -- `highestPoly ℤ κ N` is the product of minors for the fillings `T` with `i` in row `i`.
  let T : ∀ τ : Φ, @Tableau (Fin (N τ)) (N τ) (κ τ) := fun _ h _ ↦ Fin.castLE h.is_le'
  have bound := fockPairing_tableauPoly_le T h_degree
  rwa [mul_comm 3 L, pow_mul] at bound

end GRH
