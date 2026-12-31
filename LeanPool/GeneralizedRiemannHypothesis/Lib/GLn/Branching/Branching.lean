/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.Topology.VectorBundle.Basic
public import LeanPool.GeneralizedRiemannHypothesis.Lib.GLn.Branching.BranchingVector
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.LinearAlgebra.ExpSurjective

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Branching from GL(n+1) to GL(n) with multiplicity one. For one interlacing pair,
this file gives an integer matrix with an explicit norm bound, equivariant over every field of
characteristic 0, of which every unitarily equivariant map is a multiple. The matrix is shown to be
non-zero only inside the proof. Source: Goodman, Wallach 2009, Theorem 8.1.1; Zhelobenko, Compact
Lie Groups and their Representations, 1973, ch. X; Molev, Gelfand-Tsetlin bases for classical Lie
algebras, arXiv math/0211289.

Known result: Dual of a Weyl module by Jacobi's complementary minors, and the Cartan component. The
groups here are products of GL_n, and the duality and the Cartan map are integer matrices, isometric
and equivariant over fields of characteristic 0. The duality has an integral inverse, and the Cartan
map has an integral left inverse. Source: Fulton, Harris, Representation Theory, 1991, section 15.5;
Jantzen 2003; for Jacobi's identity, Grinberg, An Introduction to Algebraic Combinatorics, Thm
6.4.48.

This file: Extremal vector is cyclic; Schur's lemma for U(n) on Weyl modules. Dual of a Weyl module
by Jacobi complementary minors, as unimodular integral isometry. Multiplicity-one branching GL(n+1)
to GL(n) as an integral map with explicit norm bound. -/

@[expose] public section

namespace GRH

open Finset ComplexOrder Equiv PolyRep Matrix MvPolynomial RingHom SetLike

variable {Φ} {K : Type} [Field K] [CharZero K] [Fintype Φ] {n} [∀ τ : Φ, Fintype (n τ)] {κ}
  (e : ∀ τ, n τ ≃ Fin (rankAt n τ))

/-- Over a field K of characteristic zero, two linear maps on coordinate vectors of weight κ
that agree on all S_κ(g)ev, g in ∏_τ GL(n_τ,K), with ev the evaluation vector at the
permutation array of the enumerations e, are equal. -/
lemma PolyRep.ext_schur_weylEval {M} [AddCommGroup M] [Module K M] {L L' : _ →ₗ[K] M} (h :
  ∀ (g : ∀ _, GL _ K) v, v = schur κ (g · |>.val) *ᵥ weylEval n κ (permArray e) → L v = L' v) : L =
  L' := ext_weylEval 1 fun y _ _ ↦ h
  (fun τ ↦ ((isUnit_submatrix_equiv (rowPos n τ).symm (e τ).symm).1 (by simp_all [detPow, minor,
  det_apply, isUnit_iff_isUnit_det, prod_eq_zero_iff])).unit) _ (schur_squarePart_mulVec ..).symm

/-- Schur's lemma: a complex matrix commuting with the Schur matrix S_κ(g) for every tuple g of
unitary matrices g_τ is scalar.

Known result: Contravariant form on Weyl's lattice, Fischer product, irreducibility under U(n). -/
lemma scalar_of_commute_schur {T} (h : ∀ g : ∀ τ, Matrix (n τ) _ ℂ, (∀ τ, (g τ)ᴴ * g τ = 1) →
  Commute T (schur κ g)) : T ∈ Set.range (scalar _) := by
  let v : _ → ℂ := weylEval n κ (permArray (rowPos n)); have H g i := by
    simpa +contextual [Ring.lie_def, ↓map_mulVec, Matrix.map_sub, (h ..).eq, Function.comp_def,
      ← mulVec_mulVec] using
      zariski_dense_unitary (n := n) g ((⁅schur κ (genericMatrixAt ℂ n), T.map C⁆ *ᵥ C ∘ v) i)
  have p i :=
    map_nablaBasis_eq_mul_weylEval (rowPos n) i (fockPairing ℂ (toPoly n κ (T *ᵥ v))) fun k τ a ↦ by
    have := (toPoly_injective (by simp [v, rowSubst_weylKernel_permArray]; rfl) : schur κ (fun σ ↦
      diagonal (if σ = τ ∧ · ≍ a then 2 else 1)) *ᵥ v = (_ : ℂ) • v) ▸ congr(‖$(H _ i)‖)
    simp_all [schur_diagonal, ite_and]
  use ?_, toLin'.injective (ext_schur_weylEval (rowPos n) (by
    simp_all only [← funext (H _), implies_true, fockPairing_toPoly_nablaBasis,
      ← toPoly_weylEval, fockPairing_toPoly_toPoly, mul_assoc, mul_eq_mul_left_iff,
      Int.cast_eq_zero, hookNumber_ne_zero, or_false, scalar_apply, toLin'_apply',
      mulVecLin_apply, diagonal_const_mulVec, ← mulVec_smul, forall_eq, v]
    rw [funext p]; tauto))

section

attribute [local simp] Fin.val_inj filter_eq' prod_eq_zero_iff squarePart schur_squarePart_mulVec
  transpose_map transpose_nonsing_inv eq_inv_smul_iff ite_and minor mul_pow weylRep smul_smul

variable {Φ : Type} {n : Φ → Type} [Fintype Φ] [∀ τ : Φ, Fintype (n τ)] {κ κ' : Φ → ℕ → ℕ}
  (e e' : ∀ τ, n τ ≃ Fin (rankAt n τ)) (he : e' = (e · |>.trans Fin.revPerm))
  (hκ : ∀ τ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h))

include hκ in
private lemma complementary_product_mem
    (D : ∀ τ (h : Fin (rankAt n τ)), Fin (κ' τ h) → MatrixPoly (Sigma n) ℤ)
    (membership : ∀ τ (h : Fin (rankAt n τ)) (j : Fin (κ' τ h)), D τ h j ∈
      nabla ℤ Sigma.fst (∑ l ∈ range (rankAt n τ - h), Finsupp.single (τ, l) 1)) :
    ∏ τ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ' τ h),
      D τ h j ^ min 1 (h : ℕ) ∈ nablaFam ℤ n κ := by
  have grades (τ : Φ) :
      (∑ h : Fin (rankAt n τ), κ' τ h •
        (min 1 (h : ℕ) • ∑ l ∈ range (rankAt n τ - h), Finsupp.single (τ, l) 1)) =
      ∑ h ∈ range (rankAt n τ), κ τ h • ∑ l ∈ range h, Finsupp.single (τ, l) 1 := by
    exact (sum_equiv (.neg (Fin (rankAt n τ))) (by simp)
      (by rintro ⟨⟨⟩⟩ <;> simp [*, Fin.neg_def])).trans (sum_range _).symm
  change _ ∈ nabla ℤ Sigma.fst (diagramWeight (rankAt n) κ)
  erw [show diagramWeight (rankAt n) κ = ∑ τ, ∑ h : Fin (rankAt n τ),
      κ' τ h • (min 1 (h : ℕ) • ∑ l ∈ range (rankAt n τ - h), Finsupp.single (τ, l) 1)
        by simp only [grades, diagramWeight]]
  refine SetLike.prod_mem_graded _ _ _ fun τ _ ↦ SetLike.prod_mem_graded _ _ _ fun h _ ↦ ?_
  rw [show κ' τ h • (min 1 (h : ℕ) • ∑ l ∈ range (rankAt n τ - h), Finsupp.single (τ, l) 1) =
      ∑ _ : Fin (κ' τ h), min 1 (h : ℕ) • ∑ l ∈ range (rankAt n τ - h), Finsupp.single (τ, l) 1
        by simp]
  exact SetLike.prod_mem_graded _ _ _ fun j _ ↦ SetLike.pow_mem_graded _ (membership τ h j)

private lemma sign_mul_det_complementary_minor {R m a b : Type*} [CommRing R] [Fintype m]
    [DecidableEq m] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {A : Matrix m m R} (hA : IsUnit A.det)
    (ρ : a ⊕ b ≃ m) (π : Equiv.Perm m) :
    π.sign * (A.submatrix (π ∘ ρ ∘ Sum.inr) (ρ ∘ Sum.inr)).det =
      A.det * (A⁻¹ᵀ.submatrix (π ∘ ρ ∘ Sum.inl) (ρ ∘ Sum.inl)).det := by
  let : DecidableEq (a ⊕ b) := instDecidableEqSum
  -- Multiply `B`, the rearranged `A`, by `M`, whose columns are columns of `B⁻¹` on the first part
  -- and unit vectors on the second; `M` and `B * M` are block triangular.
  let B : Matrix (a ⊕ b) (a ⊕ b) R := (A.submatrix π id).submatrix ρ ρ
  let M : Matrix (a ⊕ b) (a ⊕ b) R := ((A⁻¹ᵀ.submatrix (π ∘ ρ ∘ .inl) ρ).fromRows (fromCols 0 1))ᵀ
  have hB : B.det = π.sign * A.det := by rw [det_submatrix_equiv_self, det_permute]
  let D := A⁻¹ᵀ.submatrix (π ∘ ρ ∘ Sum.inl) (ρ ∘ Sum.inl)
  let V := A⁻¹ᵀ.submatrix (π ∘ ρ ∘ Sum.inl) (ρ ∘ Sum.inr)
  have blocks : Mᵀ = fromBlocks D V (0 : Matrix b a R) 1 := by
    ext (i | i) (j | j) <;> rfl
  have hM : M.det = D.det := by
    rw [← det_transpose M, blocks]
    simpa only [det_one, mul_one] using Matrix.det_fromBlocks_zero₂₁ D V (1 : Matrix b b R)
  have second (s : a ⊕ b) (t : b) : M s (.inr t) = if s = .inr t then 1 else 0 := by
    cases s <;> simp [M, Matrix.transpose_apply, Matrix.one_apply, eq_comm]
  have rightProduct (s : a ⊕ b) (t : b) : (B * M) s (.inr t) = B s (.inr t) := by
    simp [Matrix.mul_apply, second, mul_ite]
  have first (s : a ⊕ b) (t : a) :
      M s (.inl t) = A⁻¹ (ρ s) (π (ρ (.inl t))) := by rfl
  have leftProduct (s : a ⊕ b) (t : a) :
      (B * M) s (.inl t) = (1 : Matrix m m R) (π (ρ s)) (π (ρ (.inl t))) := by
    rw [← Matrix.mul_nonsing_inv A hA]
    simp only [Matrix.mul_apply, B, first, submatrix_apply, Function.id_def]
    exact ρ.sum_comp (fun x ↦ A (π (ρ s)) x * A⁻¹ x (π (ρ (.inl t))))
  let E := A.submatrix (π ∘ ρ ∘ Sum.inr) (ρ ∘ Sum.inr)
  have hBM : B * M = fromBlocks 1 B.toBlocks₁₂ (0 : Matrix b a R) E := by
    ext (s | s) (t | t)
    · by_cases eq : s = t
      · subst t
        simpa [Matrix.one_apply] using leftProduct (.inl s) s
      · simpa [Matrix.one_apply, eq] using leftProduct (.inl s) t
    · exact rightProduct (.inl s) t
    · simpa [Matrix.one_apply] using leftProduct (.inr s) t
    · exact rightProduct (.inr s) t
  have h_det : E.det = B.det * M.det := by
    rw [← det_mul, hBM]
    simpa only [det_one, one_mul] using
      (Matrix.det_fromBlocks_zero₂₁ (1 : Matrix a a R) B.toBlocks₁₂ E).symm
  -- The sign of `π` squares to `1`.
  change π.sign * E.det = A.det * D.det
  rw [h_det, hB, hM, ← mul_assoc, ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one,
    one_mul]

private def complementaryMinorIndex {m : Type*} {r : ℕ} (e : m ≃ Fin r) (h : Fin r) :
    Fin h ⊕ Fin (r - (h : ℕ)) ≃ m :=
  (Perm.sumCongr 1 Fin.revPerm).trans (finSumFinEquiv.trans
    ((finCongr (Nat.add_sub_of_le h.is_le')).trans e.symm))

private lemma complementaryMinorIndex_inl {m : Type*} {r : ℕ} (e : m ≃ Fin r) (h : Fin r)
    (j : Fin h) : (e (complementaryMinorIndex e h (.inl j)) : ℕ) = j := by
  simp [complementaryMinorIndex]

private lemma complementaryMinorIndex_inr {m : Type*} {r : ℕ} (e : m ≃ Fin r) (h : Fin r)
    (j : Fin (r - (h : ℕ))) :
    (((e.trans Fin.revPerm) (complementaryMinorIndex e h (.inr j))) : ℕ) = j := by
  simp [complementaryMinorIndex, Fin.val_rev, Fin.val_natAdd]
  omega

omit [Fintype Φ] in
private lemma exists_complementary_minor_polynomials
    (reversal : e' = fun τ ↦ (e τ).trans Fin.revPerm) :
    ∃ D : ∀ (τ : Φ) (h : Fin (rankAt n τ)), (Fin h ↪ n τ) → MatrixPoly (Sigma n) ℤ,
      (∀ τ (h : Fin (rankAt n τ)) I, D τ h I ∈
        nabla ℤ Sigma.fst (∑ l ∈ range (rankAt n τ - h), Finsupp.single (τ, l) 1)) ∧
      ∀ (R : Type) [CommRing R] (g : ∀ τ, Matrix (n τ) (n τ) R)
        (_ : ∀ τ, IsUnit (g τ).det) (y z : (Sigma n) × ℕ → R),
        squarePart e' y = g → squarePart e z = (fun τ ↦ (g⁻¹ τ)ᵀ) →
        ∀ τ (h : Fin (rankAt n τ)) I,
          aeval y (D τ h I) = (g τ).det * aeval z (minor R (⟨τ, I ·⟩)) := by
  let ρ {τ} {h : Fin (rankAt n τ)} := complementaryMinorIndex (e τ) h
  choose π q using fun {τ h} ↦ Perm.exists_smul_eq_embedding (.trans .inl (@ρ τ h).toEmbedding)
  let D (τ : Φ) (h : Fin (rankAt n τ)) (I : Fin h ↪ n τ) : MatrixPoly (Sigma n) ℤ :=
    (π I).sign • minor ℤ (Sigma.mk τ ∘ @π τ h I ∘ @ρ τ h ∘ Sum.inr)
  refine ⟨D, ?_, ?_⟩
  · intro τ h I
    let rows : Fin (rankAt n τ - h) → Sigma n := Sigma.mk τ ∘ π I ∘ @ρ τ h ∘ Sum.inr
    have minorWeight :
        minor ℤ rows ∈ nabla ℤ Sigma.fst
          (∑ l ∈ range (rankAt n τ - h), Finsupp.single (τ, l) 1) :=
      minor_mem_nabla (R := ℤ) (c := Sigma.fst) (I := rows) (fun _ ↦ rfl)
    exact _root_.zsmul_mem minorWeight (π I).sign
  intro R _ g units y z w hz τ h I
  have rightColumn (j : Fin (rankAt n τ - (h : ℕ))) :
      ((e' τ) ((@ρ τ h) (.inr j)) : ℕ) = j := by
    rw [reversal]
    exact complementaryMinorIndex_inr (e τ) h j
  have leftColumn (j : Fin h) : ((e τ) ((@ρ τ h) (.inl j)) : ℕ) = j :=
    complementaryMinorIndex_inl (e τ) h j
  have row (i : Fin h) : (π I) ((@ρ τ h) (.inl i)) = I i :=
    DFunLike.congr_fun (q I) i
  have rightMatrix :
      (g τ).submatrix ((π I) ∘ (@ρ τ h) ∘ Sum.inr) ((@ρ τ h) ∘ Sum.inr) =
        of (fun i (j : Fin (rankAt n τ - h)) ↦ y ⟨⟨τ, (π I) ((@ρ τ h) (.inr i))⟩, j⟩) := by
    ext i j
    rw [← w]
    simp only [submatrix_apply, Function.comp_apply, squarePart, of_apply, rightColumn]
  have leftMatrix :
      ((g τ)⁻¹ᵀ).submatrix ((π I) ∘ (@ρ τ h) ∘ Sum.inl) ((@ρ τ h) ∘ Sum.inl) =
        of (fun i (j : Fin h) ↦ z ⟨⟨τ, I i⟩, j⟩) := by
    have inverse : (g τ)⁻¹ᵀ = squarePart e z τ := (congrFun hz τ).symm
    rw [inverse]
    ext i j
    simp only [submatrix_apply, Function.comp_apply, squarePart, of_apply, leftColumn, row]
  have identity := sign_mul_det_complementary_minor (units τ) (@ρ τ h) (π I)
  rw [rightMatrix, leftMatrix] at identity
  have evalMinor {C : Type} [CommRing C] [Algebra C R] {d : ℕ}
      (q : (Sigma n) × ℕ → R) (rows : Fin d → Sigma n) :
      aeval q (minor C rows) = (of (fun i (j : Fin d) ↦ q (rows i, j))).det := by
    rw [minor, AlgHom.map_det]
    congr 1
    ext i j
    exact aeval_X q (rows i, (j : ℕ))
  dsimp only [D]
  rw [map_zsmul_unit, Units.smul_def, zsmul_eq_mul, evalMinor, evalMinor]
  exact identity

include he hκ

/-- Let e' be the reversal of the enumerations e, and κ'_τ(h) = κ_τ(|n_τ|−h) for 1 ≤ h < |n_τ|.
Some integer matrix J satisfies J·S_κ(g)·ev_{e'} = ∏_τ det(g_τ)^{Σ_{1≤h<|n_τ|}
κ'_τ(h)}·S_κ'(g^{−T})·ev_e over every commutative ring, for all invertible g; ev_e is
evaluation at the permutation array of e. -/
lemma PolyRep.exists_int_duality_matrix : ∃ J, ∀ R [CommRing R] g, (∀ τ, @IsUnit R _ (g τ).det) →
  map J Int.cast *ᵥ schur κ g *ᵥ weylEval n _ (permArray e') = (∏ τ, (g τ).det ^ diagramWeight
  (rankAt n) κ' (τ, 0)) • (schur κ' fun τ ↦ (g⁻¹ τ)ᵀ) *ᵥ weylEval n _ (permArray e) := by
  obtain ⟨D, membership, evaluation⟩ := exists_complementary_minor_polynomials e e' he
  constructor
  focus
    intro R _ g _
    ext i
    have p p : (@squarePart _ R n _ p).Surjective :=
      (⟨fun (a, k) ↦ ∑ b with p _ b = k, · _ a.2 b, by bound⟩)
    obtain ⟨y, w⟩ := p e' g
    obtain ⟨z, hz⟩ := p e fun τ ↦ (g⁻¹ τ)ᵀ
    have M := complementary_product_mem hκ
      (fun τ h j ↦ D τ h ⟨_, tableau_col_injective i τ h j⟩)
      (fun τ h j ↦ membership τ h ⟨_, tableau_col_injective i τ h j⟩)
    have H := evaluation R g ‹∀ τ, IsUnit (g τ).det› y z w hz
    convert congr(aeval y $(sum_coords_nablaBasis M))
    focus
      simp [← w, aeval_def, ← eval_map]
      rfl
    simp only [diagramWeight, sum_range, FunLike.coe_sum, FunLike.coe_smul, nsmul_eq_mul,
      Finset.sum_apply, Pi.mul_apply, Pi.natCast_apply, Nat.cast_id, Finsupp.single_apply,
      Prod.mk.injEq,
      ite_and, sum_ite_irrel, sum_boole, sum_const_zero, mul_ite, mul_zero, sum_ite_eq, mem_univ,
      ↓reduceIte, ↓← hz, schur_squarePart_mulVec, Pi.smul_apply, weylEval, nablaBasis, tableauPoly,
      minor, Function.comp_apply, map_prod, smul_eq_mul, map_pow, H, Function.Embedding.coeFn_mk,
      aeval_eq_eval, mul_pow, prod_mul_distrib, ↓prod_pow_eq_pow_sum, sum_const, card_univ,
      Fintype.card_fin]
    congr with <;> congr with ⟨⟨⟩⟩
    all_goals
      first
      | simp; done
      | simp only [le_add_iff_nonneg_left, zero_le, inf_of_le_left, mul_one]
    rename_i τ m hm
    have only_zero : (Finset.univ.filter fun j : Fin (m + 1) ↦ 0 = j.val) = {0} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact eq_comm.trans Fin.val_eq_zero_iff
    rw [only_zero, Finset.card_singleton, Nat.mul_one]

/-- Duality: for e' reversing the enumerations e and κ'_τ(h) = κ_τ(|n_τ|−h), 1≤h<|n_τ|, some
unimodular integer matrix J has JᵀG_κJ = G_κ' and, over characteristic zero fields, J ev_e =
ev_e' and S_κ(g^{−T})J = ∏det(g_τ)^{−Σ_{1≤i<|n_τ|}κ_τ(i)}·J·S_κ'(g) for invertible g.

Known result: Dual of a Weyl module by Jacobi's complementary minors; Cartan component. -/
lemma exists_dual_isometry : ∃ (J : Matrix ..) (J' :
  Matrix (WeylIndexFam n κ') (WeylIndexFam n κ) ℤ), J * J' = 1 ∧ J' * J = 1 ∧
  Jᵀ * weylGram n κ * J = weylGram n κ' ∧ ∀ R [Field R] [CharZero R], let j := J.map (@Int.cast R _)
  j *ᵥ weylEval n _ (permArray e) = weylEval n κ (permArray e') ∧ ∀ g : ∀ τ, GL (n τ) R, schur κ
    (fun τ ↦ (g τ)⁻¹.valᵀ) * j = j * weylRep κ' (fun τ ↦ -(Ico 1 (rankAt n τ)).sum (κ τ ·)) g := by
  obtain ⟨K, hK⟩ := exists_int_duality_matrix e e' he hκ
  have reverseEnumeration : e = fun τ ↦ (e' τ).trans Fin.revPerm := by
    funext τ
    ext i
    simp [he]
  have reverseWeight (τ : Φ) (h : ℕ) (hh : h ∈ Ico 1 (rankAt n τ)) :
      κ τ h = κ' τ (rankAt n τ - h) := by
    have reflected : rankAt n τ - h ∈ Ico 1 (rankAt n τ) := by
      rw [mem_Ico] at hh ⊢
      omega
    rw [hκ τ _ reflected]
    congr 1
    exact (Nat.sub_sub_self (mem_Ico.1 hh).2.le).symm
  obtain ⟨J, hJ⟩ := exists_int_duality_matrix e' e reverseEnumeration reverseWeight
  have weight (τ : Φ) : diagramWeight (rankAt n) κ (τ, 0) =
      ∑ h ∈ Ico 1 (rankAt n τ), κ τ h := by
    simp [diagramWeight_apply, ← Ico_add_one_left_eq_Ioo]
  have complementaryWeight (τ : Φ) : diagramWeight (rankAt n) κ' (τ, 0) =
      ∑ h ∈ Ico 1 (rankAt n τ), κ τ h := by
    simp +contextual [diagramWeight_apply, ← Ico_add_one_left_eq_Ioo, hκ, sum_Ico_reflect]
  have map_product {m₁ m₂ m₃ : Type} [Fintype m₂] (A : Matrix m₁ m₂ ℤ)
      (B : Matrix m₂ m₃ ℤ) :
      (A * B).map (Int.cast : ℤ → ℂ) = A.map Int.cast * B.map Int.cast :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  have inverse_of_duality {c c' : Φ → ℕ → ℕ}
      (e₁ e₂ : (τ : Φ) → n τ ≃ Fin (rankAt n τ))
      (M : Matrix (WeylIndexFam n c) (WeylIndexFam n c') ℤ)
      (N : Matrix (WeylIndexFam n c') (WeylIndexFam n c) ℤ)
      (hM : ∀ g : ∀ τ, Matrix (n τ) (n τ) ℂ, (∀ τ, IsUnit (g τ).det) →
        M.map Int.cast *ᵥ schur c' g *ᵥ weylEval n c' (permArray e₂) =
          (∏ τ, (g τ).det ^ diagramWeight (rankAt n) c (τ, 0)) •
            (schur c fun τ ↦ (g⁻¹ τ)ᵀ) *ᵥ weylEval n c (permArray e₁))
      (hN : ∀ g : ∀ τ, Matrix (n τ) (n τ) ℂ, (∀ τ, IsUnit (g τ).det) →
        N.map Int.cast *ᵥ schur c g *ᵥ weylEval n c (permArray e₁) =
          (∏ τ, (g τ).det ^ diagramWeight (rankAt n) c' (τ, 0)) •
            (schur c' fun τ ↦ (g⁻¹ τ)ᵀ) *ᵥ weylEval n c' (permArray e₂))
      (weightEq : ∀ τ, diagramWeight (rankAt n) c (τ, 0) =
        diagramWeight (rankAt n) c' (τ, 0)) : M * N = 1 := by
    apply map_injective (Int.cast_injective (α := ℂ))
    refine toLin'.injective (ext_schur_weylEval e₁ fun g v hv ↦ ?_)
    let G (τ : Φ) : Matrix (n τ) (n τ) ℂ := (g τ).val
    let inverse (τ : Φ) := ((G τ)⁻¹)ᵀ
    have units (τ : Φ) : IsUnit (G τ).det := (isUnit_iff_isUnit_det _).1 (g τ).isUnit
    have inverseUnits (τ : Φ) : IsUnit (inverse τ).det := by
      rw [show (inverse τ).det = ((G τ)⁻¹).det from det_transpose _]
      exact isUnit_nonsing_inv_det _ (units τ)
    have inverseTwice : (fun τ ↦ ((inverse τ)⁻¹)ᵀ) = G := by
      funext τ
      simp only [inverse, ← transpose_nonsing_inv, transpose_transpose]
      exact nonsing_inv_nonsing_inv _ (units τ)
    have cancel :
        (∏ τ, (G τ).det ^ diagramWeight (rankAt n) c' (τ, 0)) *
          (∏ τ, (inverse τ).det ^ diagramWeight (rankAt n) c (τ, 0)) = 1 := by
      rw [← prod_mul_distrib]
      refine prod_eq_one fun τ _ ↦ ?_
      rw [weightEq τ, ← mul_pow, show (inverse τ).det = ((G τ)⁻¹).det from det_transpose _,
        mul_comm (G τ).det, det_nonsing_inv_mul_det _ (units τ), one_pow]
    simp only [toLin'_apply', mulVecLin_apply, map_product, ← mulVec_mulVec, hv]
    rw [hN G units, mulVec_smul]
    simp only [Pi.inv_apply]
    change _ • M.map Int.cast *ᵥ schur c' inverse *ᵥ _ = _
    rw [hM inverse inverseUnits]
    simp only [Pi.inv_apply, inverseTwice, smul_smul, cancel, one_smul]
    have one_map : (1 : Matrix (WeylIndexFam n c) _ ℤ).map (Int.cast : ℤ → ℂ) = 1 :=
      Matrix.map_one (Int.castRingHom ℂ) (map_zero _) (map_one _)
    rw [one_map, one_mulVec]
  have rightInverse : J * K = 1 :=
    inverse_of_duality e' e J K (hJ ℂ) (hK ℂ)
      (fun τ ↦ (weight τ).trans (complementaryWeight τ).symm)
  have leftInverse : K * J = 1 :=
    inverse_of_duality e e' K J (hK ℂ) (hJ ℂ)
      (fun τ ↦ (complementaryWeight τ).trans (weight τ).symm)
  have A (R : Type) [Field R] [CharZero R] : let j := J.map (@Int.cast R _)
      j *ᵥ weylEval n _ (permArray e) = weylEval n κ (permArray e') ∧
      ∀ g : ∀ τ, GL (n τ) R,
        schur κ (fun τ ↦ (g τ)⁻¹.valᵀ) * j =
          j * weylRep κ' (fun τ ↦ -(Ico 1 (rankAt n τ)).sum (κ τ ·)) g := by
    refine ⟨by simpa using hJ R 1, fun g ↦ toLin'.injective (ext_schur_weylEval e ?_)⟩
    intro h v hv
    rw [hv]
    simp only [toLin'_apply', mulVecLin_apply, ← mulVec_mulVec]
    let G (τ : Φ) : Matrix (n τ) (n τ) R := (g τ).val
    let H (τ : Φ) : Matrix (n τ) (n τ) R := (h τ).val
    let inverse (W : ∀ τ, Matrix (n τ) (n τ) R) (τ : Φ) := ((W τ)⁻¹)ᵀ
    have unitsG (τ : Φ) : IsUnit (G τ).det := (isUnit_iff_isUnit_det _).1 (g τ).isUnit
    have unitsH (τ : Φ) : IsUnit (H τ).det := (isUnit_iff_isUnit_det _).1 (h τ).isUnit
    have unitsGH (τ : Φ) : IsUnit (G τ * H τ).det := by
      rw [det_mul]
      exact (unitsG τ).mul (unitsH τ)
    have decomposition : inverse (fun τ ↦ G τ * H τ) =
        fun τ ↦ inverse G τ * inverse H τ := by
      funext τ
      simp only [inverse, Matrix.mul_inv_rev, transpose_mul]
    have productG :
        (weylRep κ' (fun τ ↦ -(Ico 1 (rankAt n τ)).sum (κ τ ·)) g) =
          (∏ τ, ((g τ).det : R) ^ (-(Ico 1 (rankAt n τ)).sum (κ τ ·) : ℤ)) • schur κ' G := by
      simp only [weylRep, MonoidHom.coe_mk, OneHom.coe_mk, Units.smul_def]
      conv_lhs => change (Units.coeHom R (∏ τ, (g τ).det ^ (-(Ico 1 (rankAt n τ)).sum
        (κ τ ·) : ℤ))) • schur κ' G
      rw [map_prod]
      simp only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val]
    have inverseValue (τ : Φ) : (g τ)⁻¹.valᵀ = inverse G τ := by
      simp only [inverse, G, coe_units_inv]
    simp only [inverseValue]
    rw [hJ R H unitsH, mulVec_smul, productG, smul_mulVec, mulVec_smul]
    change _ =
      _ • J.map Int.cast *ᵥ schur κ' G *ᵥ (schur κ' H *ᵥ weylEval n κ' (permArray e))
    rw [mulVec_mulVec _ (schur κ' G) (schur κ' H), ← schur_mul_left FitsRanks.refl,
      hJ R (fun τ ↦ G τ * H τ) unitsGH]
    change _ = _ • _ • schur κ (inverse fun τ ↦ G τ * H τ) *ᵥ _
    rw [decomposition, schur_mul_left FitsRanks.refl, smul_smul, ← mulVec_mulVec]
    simp only [weight, det_mul, mul_pow, prod_mul_distrib]
    have scalar :
        (∏ τ, ((g τ).det : R) ^ (-(Ico 1 (rankAt n τ)).sum (κ τ ·) : ℤ)) *
          ((∏ τ, (G τ).det ^ (Ico 1 (rankAt n τ)).sum (κ τ ·)) *
            ∏ τ, (H τ).det ^ (Ico 1 (rankAt n τ)).sum (κ τ ·)) =
          ∏ τ, (H τ).det ^ (Ico 1 (rankAt n τ)).sum (κ τ ·) := by
      rw [← mul_assoc]
      have cancel :
          (∏ τ, ((g τ).det : R) ^ (-(Ico 1 (rankAt n τ)).sum (κ τ ·) : ℤ)) *
            (∏ τ, (G τ).det ^ (Ico 1 (rankAt n τ)).sum (κ τ ·)) = 1 := by
        rw [← prod_mul_distrib]
        exact prod_eq_one fun τ _ ↦ by
          rw [_root_.zpow_neg, zpow_natCast]
          change ((G τ).det ^ _)⁻¹ * (G τ).det ^ _ = (1 : R)
          exact inv_mul_cancel₀ (pow_ne_zero _ (unitsG τ).ne_zero)
      rw [cancel, one_mul]
    rw [scalar]
    rfl
  refine ⟨J, K, rightInverse, leftInverse, ?_, fun R _ _ ↦ A R⟩
  apply map_injective (Int.cast_injective (α := ℂ))
  simp only [map_product]
  refine weylGram_posDef.isUnit.dvd.elim fun T q ↦ q.trans ?_
  obtain ⟨_, rfl⟩ := scalar_of_commute_schur (T := T) fun g h ↦
    weylGram_posDef.isUnit.mul_left_cancel (by simp [← q, weylGram_mul_schur,
    det_ne_zero_of_left_inverse (h _), ← transpose_mul, ← fun (g h : ∀ _, _) ↦ by
                     simpa using (A ℂ).2 fun τ ↦ .mk'' (g τ) (h τ), Units.smul_def,
                     Matrix.mul_assoc _ _ (schur _ _), ← Matrix.mul_assoc, mul_assoc])
  simp [← by simpa [← mulVec_mulVec, ← toBilin'_comp, toBilin'_apply', A, eval_weylKernel_permArray]
    using congr((toBilin' $q).toQuadraticMap (weylEval _ _ (permArray e)))]

end

attribute [local simp ←] Equiv.eq_symm_apply mul_sum coe_weylNormSq rowSubst_branchVector
  diagonal.eq_1 mulVec_mulVec
  submatrix_map vecMul_vecMul coe_eval₂Hom coeff_map eval₂_comp monomial_sum_one weylEval.eq_1

attribute [local simp] Fin.top_eq_last prod_eq_zero_iff Function.comp_def blockScalar.eq_unfold
  squarePart eval_toPoly nablaCombination_weylGramOver_mulVec weylNormSq_weylEval_permArray
  BlockTriangular fromBlocks_transpose mulVec_transpose Matrix.mul_assoc smul_vecMul vecMul_smul
  vecMul_sub aeval_def map_det map_dotProduct map_matrix_mul map_mulVec Units.smul_def permArray
  weylGram_mul_schur diagramWeight_add minor mul_assoc weylRep _root_.zpow_add

variable {n N : Φ → _} [∀ τ, Fintype (n τ)] [∀ τ, Fintype (N τ)] (ι : ∀ τ, n τ ⊕ Unit ≃ N τ) {κ κ₀ :
  Φ → ℕ → ℕ} (e₀ e : Φ → ℤ) (A : Matrix (WeylIndexFam n κ₀) (WeylIndexFam N κ) ℂ) {γ κ' : Φ → ℕ → ℕ}

/-- The property of A that every complex matrix T with Tρ_{κ,e}(diag(g,1)) = ρ_{κ₀,e₀}(g)T for
all tuples g of unitary matrices (ρ = `weylRep`) is a scalar multiple of A. -/
def SpansBranchingMaps := ∀ T, (∀ g : ∀ _, GL _ ℂ, (∀ τ, (g τ).valᴴ * (g τ).val = 1) → ∃ x,
    (∀ τ, (x τ).val = blockScalar ι (g · |>.val) 1 τ) ∧ T * weylRep κ e x = weylRep κ₀ e₀ g * T) →
  ∃ a : ℂ, T = a • A

open Norms.L2Operator

/-- There is a complex vector v whose images S_κ(diag(g,1))v, for g ranging over tuples of lower
triangular matrices on the rows n_τ, span the whole space: a row vector r killing all of
them is zero. -/
lemma PolyRep.exists_cyclic_lower_triangular κ : ∃ v, ∀ r, (∀ g, (∀ τ, (g τ)ᵀ.BlockTriangular
  (rowPos n τ)) → r ⬝ᵥ schur κ (blockScalar ι g 1) *ᵥ v = (0 : ℂ)) → r = 0 := by
  let E := newRowOrder ι ⊤; let u τ := of fun a c ↦ ite (a = ι τ (.inr ()) ∨ a = c) (1 : ℂ) 0
  let U := ((by constructor <;> simp [funext_iff] <;> grind : IsLinearMap ℂ fun (M : type_of% u) τ ↦
    of fun a c ↦ ite (E τ a < E τ c) (M τ a c) 0 + ite (a = c) (M τ (ι τ (.inr ())) c -
    ∑ d with E τ d < E τ c, M τ d c) 0).mk' _).toContinuousLinearMap
  let v := weylEval (R := ℂ) N κ (permArray E); use schur κ u *ᵥ v, fun r h ↦
    (dotProductEquiv ..).injective (ext_schur_weylEval E fun g ↦ ?_)
  simpa using eq_zero_of_submersion (analyticOnNhd_evalMat (P :=
    C ∘ r ⬝ᵥ schur κ (genericMatrixAt ℂ _) *ᵥ C ∘ v)) (((1 - u •
    U).hasStrictFDerivAt.const_add u).fun_mul' (U.hasStrictFDerivAt.const_add 1)) (a := 0)
    (by bound) (.of_forall fun M ↦ let g τ := ((1 + M - U M) τ).submatrix (ι τ ∘ .inl) (ι τ ∘ .inl)
    have ⟨l, k⟩ : _ ∧ u + (1 - u • U) M = blockScalar ι g 1 * u := .imp_left (h g) (by
      simp [funext_iff, entrywise, reindex_equiv (ι _), u, U, E, newRowOrder, sum_filter,
        g]; grind-order)
    by simp [↓k, -Pi.smul_apply, l, -blockScalar.eq_unfold, schur_mul_left, (toPoly_injective
      (by simpa [v] using (rowSubst_weylKernel_permArray _ _ (by simp [U]; grind))) :
      schur κ (1 + U M ·) *ᵥ v = (_ : ℂ) • v)]) _

attribute [-simp] finRotate_symm_apply in
private noncomputable abbrev branchKernel {S : Type} [CommRing S] (γ κ' : Φ → ℕ → ℕ)
    (x : (Sigma n) × ℕ → S) (y : (Sigma N) × ℕ → S) :=
  eval y
    (rowSubst (blockScalar ι (fun τ ↦ (squarePart (rowPos n) x τ)ᵀ) 1) (branchVector S ι γ κ'))

private lemma branchKernel_map {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T)
    (x : (Sigma n) × ℕ → S) (y : (Sigma N) × ℕ → S) :
    φ (branchKernel ι γ κ' x y) = branchKernel ι γ κ' (φ ∘ x) (φ ∘ y) := by
  simp [branchKernel, branchVector, weylKernel, eval_rowSubst, reindex_equiv (ι _), map_eval,
    apply_ite]

private lemma branchKernel_blockScalar {S : Type} [CommRing S] (g : ∀ τ : Φ, Matrix (n τ) (n τ) S)
    (s : Φ → S) (x : Sigma n × ℕ → S) (y : Sigma N × ℕ → S) :
    branchKernel ι γ κ' x (fun p : Sigma N × ℕ ↦
        ∑ a : N p.1.fst, blockScalar ι g s p.1.fst p.1.snd a * y (⟨p.1.fst, a⟩, p.2)) =
      (∏ τ : Φ, s τ ^ diagramWeight (rankAt N) γ (τ, 0)) *
        branchKernel ι γ κ' (fun p : Sigma n × ℕ ↦
          ∑ a : n p.1.fst, (g p.1.fst)ᵀ p.1.snd a * x (⟨p.1.fst, a⟩, p.2)) y := by
  let a (τ : Φ) : Matrix (n τ) (n τ) S := (squarePart (rowPos n) x τ)ᵀ
  have h_square : (fun τ : Φ ↦ (squarePart (rowPos n) (fun p : Sigma n × ℕ ↦
      ∑ b : n p.1.fst, (g p.1.fst)ᵀ p.1.snd b * x (⟨p.1.fst, b⟩, p.2)) τ)ᵀ) =
        fun τ : Φ ↦ a τ * g τ := by
    ext τ i j
    simp [a, squarePart, Matrix.mul_apply, mul_comm]
  have h_block : (fun τ : Φ ↦ blockScalar ι a 1 τ * blockScalar ι g s τ) =
      fun τ : Φ ↦ blockScalar ι 1 s τ * blockScalar ι (fun σ : Φ ↦ a σ * g σ) 1 τ := by
    funext τ
    simp [blockScalar, fromBlocks_multiply]
  rw [branchKernel, branchKernel, h_square, ← eval_rowSubst, rowSubst_rowSubst, h_block,
    ← rowSubst_rowSubst, rowSubst_branchVector, map_smul, smul_eval]

omit [Fintype Φ] in
private lemma sum_rows_after_shift {S : Type} [AddCommMonoid S] {d : ℕ} (τ : Φ) (i : Fin d)
    (hd : d < rankAt n τ) (f : ℕ → S) :
    let _ : NeZero (rankAt n τ) := ⟨(Nat.zero_lt_of_lt hd).ne'⟩
    let p : Fin (rankAt n τ) := ⟨i, i.isLt.trans hd⟩
    ∑ a : n τ, (if rowPos n τ a - 1 = p then f (rowPos n τ a) else 0) = f ((i : ℕ) + 1) := by
  classical
  dsimp only
  have hi := i.isLt
  have hs : (i : ℕ) + 1 < rankAt n τ := by omega
  let : NeZero (rankAt n τ) := ⟨(Nat.zero_lt_of_lt hd).ne'⟩
  let p : Fin (rankAt n τ) := ⟨i, hi.trans hd⟩
  let row := (rowPos n τ).symm (p + 1)
  rw [Finset.sum_eq_single row]
  · have selected : (rowPos n τ) row - 1 = p := by
      simp only [row, Equiv.apply_symm_apply, add_sub_cancel_right]
    have index : ((p + 1 : Fin (rankAt n τ)) : ℕ) = (i : ℕ) + 1 := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < rankAt n τ)]
      exact Nat.mod_eq_of_lt hs
    have indexRow : ((rowPos n τ row) : ℕ) = (i : ℕ) + 1 :=
      congrArg Fin.val ((rowPos n τ).apply_symm_apply (p + 1)) |>.trans index
    simp [← show p = ⟨i, i.isLt.trans hd⟩ from rfl, selected, indexRow]
  · intro other _ different
    have notSelected : (rowPos n τ) other - 1 ≠ p := by
      intro eq
      apply different
      exact (rowPos n τ).injective
        ((sub_eq_iff_eq_add.1 eq).trans ((rowPos n τ).apply_symm_apply (p + 1)).symm)
    simp [← show p = ⟨i, i.isLt.trans hd⟩ from rfl, notSelected]
  · simp

private noncomputable abbrev branchKernelLift (S : Type) [CommRing S] :
    (WeylIndexFam n κ₀ → S) →ₗ[S] MatrixPoly (Sigma n) S :=
  .mulRight S (detPow S n fun τ ↦ κ' τ (rankAt n τ)) ∘ₗ toPoly n κ₀

private lemma branchKernelLift_schur {S} [CommRing S] [IsDomain S] [CharZero S]
    (g : ∀ τ, Matrix (n τ) (n τ) S) (θ : WeylIndexFam n κ₀ → S) :
    branchKernelLift (κ' := κ') S
        ((∏ τ, (g τ).det ^ κ' τ (rankAt n τ)) • schur κ₀ g *ᵥ θ) =
      rowSubst (fun τ ↦ (g τ)ᵀ) (branchKernelLift (κ' := κ') S θ) := by
  simp [branchKernelLift]

private lemma branchKernel_last_row {c : ℤ} {η : _ → ℤ}
    (hη : c • (weylKernel n (γ · <| · + 1) (permArray fun τ a ↦
      (finRotate _).symm (rowPos n τ a)) * weylKernel n κ' (permArray (rowPos n))) =
      toPoly n κ₀ η)
    (y : (Sigma N) × ℕ → MatrixPoly (Sigma N) ℤ)
    (Y : ∀ τ j, y (⟨τ, ι τ (.inr ())⟩, j + 1) = 0) :
    ∃ θ, ∀ x, eval x (branchKernelLift (n := n) (κ₀ := κ₀) (κ' := κ')
      (MatrixPoly (Sigma N) ℤ) θ) = c * branchKernel ι γ κ' x y := by
  let L S [CommRing S] := branchKernelLift S (n := n) (κ₀ := κ₀) (κ' := κ')
  have G {S} [CommRing S] [IsDomain S] [CharZero S] g θ :
      L S ((∏ τ, (g τ).det ^ κ' τ (rankAt n τ)) • schur _ g *ᵥ θ) =
        rowSubst (fun τ ↦ (g τ)ᵀ) (L S θ) := by simp [L, branchKernelLift]
  exact
    ⟨(∏ τ, ∏ h ∈ range (rankAt n τ), y (⟨τ, ι τ (.inr ())⟩, 0) ^ γ τ (h + 1)) • _, fun x ↦ by
    rw [map_smul, G (fun τ ↦ of (y ⟨⟨τ, ι τ <| .inl ·⟩, rowPos n τ ·⟩)) (C ∘ η),
      LinearMap.comp_apply]
    simp only [transpose_of, detPow, minor, ↓← map_toPoly, ← hη, weylKernel, finRotate_symm_apply,
      rowSubst_highestPoly, zsmul_eq_mul, map_mul, map_intCast, map_prod, map_pow, map_det,
      RingHom.mapMatrix_apply, Matrix.map, of_apply, map_sum, map_X, LinearMap.mulRight_apply,
      mul_assoc, smul_eval, eval_rowSubst, mul_comm _ (x _), eval_X, branchKernel,
      blockScalar.eq_unfold, reindex_apply, squarePart, Pi.one_apply, diagonal_one, branchVector,
      rankAt_eq_succ ι, prod_range_succ' (_ ^ γ _ ·), coe_det_isEmpty, Function.const_apply,
      one_pow, mul_one, prod_range_succ, prod_mul_distrib, submatrix_apply]
    simp only [permArray, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
      newRowOrder, Pi.zero_apply, optionCongr_symm, symm_trans, symm_symm, finCongr_symm,
      trans_apply, optionCongr_apply, finCongr_apply, Fin.val_cast, reindex_equiv (ι _),
      symm_apply_apply, Fintype.sum_sum_type, univ_unique, PUnit.default_eq_unit, sum_singleton,
      optionEquivSumPUnit_symm_inl, Option.map_some, finSuccEquiv'_symm_some, Fin.zero_succAbove,
      Fin.val_succ, fromBlocks_apply₁₁, of_apply, fromBlocks_apply₁₂, Matrix.zero_apply, add_zero,
      optionEquivSumPUnit_symm_inr, Option.map_none, finSuccEquiv'_symm_none,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, fromBlocks_apply₂₁, sum_const_zero, fromBlocks_apply₂₂,
      one_apply_eq, zero_add, sum_ite_irrel, det_succ_row_zero', Nat.succ_eq_add_one,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, submatrix,
      Nat.add_right_cancel_iff, Nat.right_eq_add, mul_assoc, Fin.sum_univ_succ, pow_zero, Y,
      mul_zero, mul_pow, prod_mul_distrib, Pi.top_apply, Fin.top_eq_last, Fin.succAbove_last,
      Fin.val_castSucc, Fin.val_last]
    rw [mul_left_comm]
    clear * -
    conv_rhs => simp +singlePass [← det_transpose]
    congr! <;> simp +instances (disch := grind) only [← Fin.eq_mk_iff_val_eq, Function.swap,
      Fin.val_succ, ← eq_symm_apply, Fin.zero_succAbove, sum_ite_eq', mem_univ, ↓reduceIte,
      apply_symm_apply, transpose_of, EmbeddingLike.apply_eq_iff_eq, ite_eq_right, add_zero,
      Fin.eta]
    rename_i τ hτ degree hdegree
    funext i j
    simpa [Function.swap] using sum_rows_after_shift (n := n) τ i (Finset.mem_range.1 hdegree)
      (fun m ↦ ∑ a, x (⟨τ, a⟩, (j : ℕ)) * y (⟨τ, ι τ (.inl a)⟩, m))⟩

/-- If c·K_{γ(·+1)}·K_{κ'} = `toPoly` η, η integral of type κ₀ (kernels `weylKernel` at the
cyclic shift and at 1), some integer matrix B has BᵀG·ev₁ = coordinates of c·`PolyRep.branchVector`
over ℂ, and B·S_{γ+κ'}(diag(g,s)) = ∏_τ s_τ^{∑_{0<h≤|n_τ|} γ_τ(h)}
det(g_τ)^{κ'_τ(|n_τ|)}·S_{κ₀}(g)·B over fields of characteristic 0. -/
lemma PolyRep.exists_int_branching_of_weylKernel {c : ℤ} {η : _ → ℤ} (hη :
  c • (weylKernel n (γ · <| · + 1) (permArray fun τ a ↦
  (finRotate _).symm (rowPos n τ a)) * weylKernel n κ' (permArray (rowPos n))) = toPoly n κ₀ η) :
  ∃ B : Matrix _ _ ℤ, nablaCombination (γ + κ') ((weylGramOver *ᵥ weylEval n κ₀ (permArray
  (rowPos n))) ᵥ* B.map (↑)) = (c : ℂ) • branchVector ℂ ι γ κ' ∧ ∀ R [Field R] [CharZero R] g (s :
  _ → R), let b := B.map (@Int.cast R _); b * schur (γ + κ') (blockScalar ι g s) = (∏ τ, s τ ^
    diagramWeight (rankAt N) γ (τ, 0) * (g τ).det ^ κ' τ (rankAt n τ)) • (schur κ₀ g * b) := by
  let K {S} [CommRing S] := branchKernel (S := S) ι γ κ'
  let L S [CommRing S] := branchKernelLift S (n := n) (κ₀ := κ₀) (κ' := κ')
  have A S T [CommRing S] [CommRing T] (φ : S →+* T) x y : φ (K x y) = K (φ <| x ·) (φ <| y ·) :=
    branchKernel_map ι φ x y
  have Z S [CommRing S] b x y : K x _ = _ * K x y := mem_nabla.1 (rowSubst_mem_nabla _
    (by apply_rules [mul_mem_graded, weylKernel_mem_nablaFam])) S b y
  let β : Φ × ℕ × ℕ → MatrixPoly (Sigma N) ℤ := fun (τ, i, j) ↦
    (if i = j then 1 else if i = 0 then -1 else 0) * X (⟨τ, ι τ (.inr ())⟩, j - i)
  have newRow (τ : Φ) (j : ℕ) : borelMul Sigma.fst β X (⟨τ, ι τ (.inr ())⟩, j + 1) = 0 := by
    simp [β, borelMul, sum_range_succ', mul_comm]
  obtain ⟨θ, μ, H⟩ : ∃ (θ : WeylIndexFam n κ₀ → MatrixPoly (Sigma N) ℤ)
      (μ : (Sigma N × ℕ) →₀ ℕ), ∀ x : Sigma n × ℕ → MatrixPoly (Sigma N) ℤ,
      eval x (L _ θ) = monomial μ 1 * (K x X * (c : MatrixPoly (Sigma N) ℤ)) := by
    obtain ⟨θ, hθ⟩ := branchKernel_last_row (γ := γ) (κ' := κ') (κ₀ := κ₀) ι hη _ newRow
    change ∀ x, eval x (L _ θ) = ↑c * K x (borelMul Sigma.fst β X) at hθ
    let weight := diagramWeight (rankAt N) γ + diagramWeight (rankAt N) κ'
    let μ : (Sigma N × ℕ) →₀ ℕ := ∑ p ∈ weight.support,
      Finsupp.single (⟨p.1, ι p.1 (.inr ())⟩, 0) (weight p)
    refine ⟨θ, μ, fun x ↦ ?_⟩
    have factor : (weight.prod fun p k ↦ β (p.1, p.2, p.2) ^ k) =
        (monomial μ 1 : MatrixPoly (Sigma N) ℤ) := by
      simp only [β, ite_true, Nat.sub_self, one_mul, X_pow_eq_monomial, Finsupp.prod, μ,
        ← monomial_sum_one]
    dsimp only [weight] at factor
    rw [hθ, Z, factor]
    ac_rfl
  let F : MvPolynomial (Sigma N × ℕ) (MatrixPoly (Sigma n) ℤ) := c • K (C ∘ @X ℤ _ _) X
  obtain ⟨f, s⟩ := nabla_le_span_nablaBasis_mul_detPow
    (κ := γ + κ') 0 (x := F) (by simp [F, mem_nabla, A, Z, mul_left_comm])
  have coeffMem (δ : (Sigma N × ℕ) →₀ ℕ) : F.coeff δ ∈ (L ℤ).range.toAddSubgroup := by
    refine ⟨fun i ↦ (θ i).coeff (μ + δ), funext fun x ↦ ?_⟩
    have casted : K (C ∘ x) X =
        K (fun j ↦ (x j : MatrixPoly (Sigma N) ℤ)) (fun j ↦ X j) := by
      congr 1
    have shifted : (eval (C ∘ x) (L _ θ)).coeff (μ + δ) =
        (K (fun j ↦ (x j : MatrixPoly (Sigma N) ℤ)) (fun j ↦ X j) * ↑c).coeff δ := by
      rw [H, coeff_monomial_mul, one_mul, casted]
    simpa [← map_nablaBasis C, ← map_detPow C, L, branchKernelLift, weylEval, entrywise,
      -map_nablaBasis, -map_detPow, A, F, coeff_sum, mul_comm (eval x _),
      ← Int.cast_comm, ← zsmul_eq_mul, -Function.comp_def] using shifted
  have coordinates (i : WeylIndexFam N (γ + κ')) : f i ∈ (L ℤ).range.toAddSubgroup :=
    coord_mem_of_coeff_mem (n := N) (e := (0 : Φ → ℕ))
      (A := (L ℤ).range.toAddSubgroup)
      (by simpa [Fintype.linearCombination_apply] using s) coeffMem i
  choose B l using coordinates
  have k {T} [CommRing T] y x : eval x (L T ((of B)ᵀ.map (↑) *ᵥ weylEval N _ y)) = c * K x y := by
    simpa [← eval_map, dotProduct, L, branchKernelLift, ← l, A, F, weylEval, mulVec_eq_sum,
      smul_eq_C_mul, mul_comm (eval y _), Fintype.linearCombination_apply] using
      congr(eval₂ (aeval x).toRingHom y $s)
  refine ⟨(of B)ᵀ, funext fun y ↦ ?_, ?_⟩
  · simpa [Fintype.linearCombination_apply, K, branchKernel, L, branchKernelLift, detPow,
      ← dotProduct.eq_1, dotProduct_mulVec, Fin.val_inj, Matrix.map.eq_1 (of _),
      vecMul_mulVec, ← transpose_map, weylGram_isSymm.eq] using k y (permArray (rowPos n))
  intro S _ _ g s
  refine toLin'.injective (ext_weylEval 0 (fun y _ _ ↦ ?_) Set.infinite_univ)
  apply toPoly_injective
  apply (isRegular_detPow (n := n) (R := S) (e := fun τ ↦ κ' τ (rankAt n τ))).right
  change L S _ = L S _
  refine MvPolynomial.funext fun x ↦ ?_
  simp only [transpose_of, toLin'_apply', mulVecLin_mul, LinearMap.coe_comp, Function.comp_apply,
    mulVecLin_apply, FitsRanks.refl, schurDetExp_self,
    schur_mulVec_weylEval_of_detExp_zero,
    prod_mul_distrib, mul_smul, map_smul, LinearMap.smul_apply, smul_eval]
  let v : WeylIndexFam n κ₀ → S := (of B)ᵀ.map (↑) *ᵥ weylEval N (γ + κ') y
  let x' (p : Sigma n × ℕ) := ∑ a, (g p.1.fst)ᵀ p.1.snd a * x (⟨p.1.fst, a⟩, p.2)
  let y' (p : Sigma N × ℕ) := ∑ a, blockScalar ι g s p.1.fst p.1.snd a * y (⟨p.1.fst, a⟩, p.2)
  have lifted : (∏ τ, (g τ).det ^ κ' τ (rankAt n τ)) *
      eval x (L S (schur κ₀ g *ᵥ v)) = eval x' (L S v) := calc
    _ = eval x (L S ((∏ τ, (g τ).det ^ κ' τ (rankAt n τ)) • schur κ₀ g *ᵥ v)) := by
      simp only [map_smul, smul_eval]
    _ = _ := by
      rw [show L S ((∏ τ, (g τ).det ^ κ' τ (rankAt n τ)) • schur κ₀ g *ᵥ v) = _ from
        branchKernelLift_schur (κ' := κ') g v, eval_rowSubst]
  change eval x (L S ((of B)ᵀ.map (↑) *ᵥ weylEval N (γ + κ') y')) =
    (∏ τ, s τ ^ diagramWeight (rankAt N) γ (τ, 0)) *
      ((∏ τ, (g τ).det ^ κ' τ (rankAt n τ)) * eval x (L S (schur κ₀ g *ᵥ v)))
  rw [lifted, k, show eval x' (L S v) = _ from k y x']
  have equivariant : K x y' =
      (∏ τ, s τ ^ diagramWeight (rankAt N) γ (τ, 0)) * K x' y :=
    branchKernel_blockScalar (γ := γ) (κ' := κ') ι g s x y
  rw [equivariant, mul_left_comm (c : S)]

/-- Branching from rank n+1 to n = |n_τ|: let κ = γ+κ', κ₀(h) = κ'(h)+γ(h+1) for 0<h<n, e₀ =
e+κ'(n), κ'(i) = 0 for i<q. Some integer matrix br satisfies `SpansBranchingMaps`,
br·ρ_{κ,e}(diag(g,s)) = ∏_τ s_τ^{e_τ+∑_{1≤h≤n}γ_τ(h)}·ρ_{κ₀,e₀}(g)·br over fields of
characteristic 0, and ‖br‖ ≤ L^{3L} in Gram norms whenever L ≥ ∑_τ∑_{q≤h<n} hκ₀(h).

Known result: Branching from GL(n+1) to GL(n) with multiplicity one. -/
lemma exists_branching_matrix κ₀ q (e e₀ : Φ → ℤ) (k : γ + κ' = κ) (h₀ : ∀ τ,
  ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = κ' τ h + γ τ (h + 1)) (hq : ∀ τ, ∀ i < q, κ' τ i = 0) (h₁ :
  ∀ τ, e₀ τ = e τ + κ' τ (rankAt n τ)) : ∃ br : Matrix (WeylIndexFam n κ₀) (WeylIndexFam N κ) ℤ,
  (∀ R [Field R] [CharZero R] g (s : Φ → Rˣ) x, (∀ τ, (x τ).val = blockScalar ι
  (g · |>.val) (s · |>.val) τ) → br.map (@Int.cast R _) * weylRep κ e x = (∏ τ,
  s τ ^ (diagramWeight (rankAt N) γ (τ, 0) + e τ)) • (weylRep κ₀ e₀ g * br.map (@Int.cast R _))) ∧
  (∀ L, ∑ τ, ∑ h ∈ Ico q (rankAt n τ), h * κ₀ τ h ≤ L → ∀ ξ, weylNormSq (br.map (↑) *ᵥ ξ) ≤
  ((L ^ L) ^ 3) ^ 2 * weylNormSq ξ) ∧ SpansBranchingMaps ι e₀ e (br.map (↑)) := by
  obtain ⟨⟨v, hv⟩, I, rfl, c, hc, hA, η, hη⟩ := exists_cyclic_lower_triangular ι κ,
    (@weylGram_posDef _ _ N _ κ).isUnit.invertible, k, exists_smul_weylKernel_mul_eq_toPoly
    (rowPos n · |>.trans (finRotate _).symm) (by simp; grind [Fin.val_sub_one_of_ne_zero]) hq h₀
  obtain ⟨B, ha, he⟩ := exists_int_branching_of_weylKernel ι hη; set G₀ :=
    weylGramOver (R := ℂ) (n := n); set x := G₀ *ᵥ _
  have E := by simpa using (he ℂ · 1)
  use B, by simp_all [mul_zpow, smul_smul, mul_left_comm], fun A H ξ ↦ ?_, fun T l ↦ ?_
  · set T := map B _; have hC := weylGramOver.mul_invOf_cancel_left (Tᵀ * G₀); set C :=
      I.invOf * (Tᵀ * G₀)
    let w := C *ᵥ weylEval n _ (permArray (rowPos n)); trans weylNormSq w * weylNormSq ξ
    · obtain ⟨⟨m, hm⟩, p, q⟩ := scalar_of_commute_schur (T := T * C) fun g u ↦ by
        simpa [commute_iff_eq, det_ne_zero_of_left_inverse (u _),
          (weylGramOver.mul_right_injective_of_invertible
          (by simpa [hC, G₀, ← weylGramOver.mul_assoc] using congr($(E _)ᵀ * G₀)) : schur (γ + κ')
          (blockScalar ι g 1) * C = (_ : ℂ) • C * schur κ₀ g), -blockScalar.eq_unfold]
          using congr($(he ℂ g 1) * C), mul_nonneg (weylNormSq_nonneg ξ) (weylNormSq_nonneg w),
        posDef_cauchy_schwarz weylGram_posDef (C *ᵥ T *ᵥ ξ) ξ
      simp [w, weylNormSq.eq_1 (C *ᵥ _), star_mulVec_dotProduct C, T, mulVec_mulVec _ T, ← hm, by
        simpa [weylGram_posDef.1.eq, transpose_conjTranspose, G₀] using
          (congr($hCᴴ *ᵥ ·))] at *; nlinarith
    · grw [weylNormSq_le_mul_of_toPoly_eq (by
        rw [map_smul, toPoly_weylEval, toPoly_weylEval, ← nablaCombination_weylGramOver_mulVec,
          mulVec_mulVec, hC]
        simpa), weylNormSq_smul, Complex.norm_intCast, hA _ H] <;> simp
  · let D {R} [CommRing R] g :=
      mulRightLinearMap _ R (schur (γ + κ') (blockScalar (R := R) ι g 1)) -
        (∏ τ, (g τ).det ^ κ' τ (rankAt n τ)) • mulLeftLinearMap _ R (schur κ₀ g)
    have top T (hT : ∀ g, D g T = 0) (h : x ᵥ* T ⬝ᵥ v = 0) : T = 0 :=
      have hT := by simpa [D] using (congr(x ᵥ* $(hT ·)))
      transpose_injective (mul_left_injective_of_inv _ _ weylGram_posDef.isUnit.mul_val_inv
      (toLin'.injective (ext_schur_weylEval _ fun g ↦ by simpa [mulVec_mulVec _ weylGramOver,
        (hv (x ᵥ* T) fun g l ↦ by simp [hT, h, dotProduct_mulVec,
        (by simpa [vecMul_schur_eq_iff, x, G₀] using rowSubst_weylKernel_permArray _ _ l :
        x ᵥ* schur _ g = (_ : ℂ) • x)])] using (hT (g · |>.val.transpose)).symm)))
    exact ⟨_, sub_eq_zero.1 (top _ (fun g ↦ by ext; simpa [map_sub, D, E] using
      (zariski_dense_unitary g (D (genericMatrixAt ℂ _) (T.map C) _ _) fun g u ↦
      (l (⟨_, _, mul_eq_one_symm <| u ·, u _⟩) u).elim fun x ⟨y,
      h⟩ ↦ by simpa [D, h₁, y, det_ne_zero_of_left_inverse (u _)] using congr($h _ _))) (by
      simp [← div_eq_iff (mt (top _ (sub_eq_zero.2 <| E ·)) (by simpa [·, branchVector, hc.ne',
        (ne_zero_of_map (ne_zero_of_eq_one (eval_weylKernel_permArray _)))] using ha.symm))]; rfl))⟩

end GRH
