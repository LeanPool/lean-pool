/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
public import LeanPool.GeneralizedRiemannHypothesis.New.Core.ModuleIndex
public import LeanPool.GeneralizedRiemannHypothesis.New.TwistedHecke.Counting

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! An approximate projector from averages over generic matrices. Conjugation-invariant linear forms
on polynomials in a generic Levi matrix split evaluation at the identity by weight, up to a
controlled power of p, and the resulting approximate projector onto forms nearly obeying the
Frobenius inequalities shows that the two halves of the Hecke operator pair almost perfectly. The
Schur algebra as dual of polynomials in a generic matrix, spanned by finite points in low degree,
and truncation by weights are known. Related work: Benson–Doty, Schur–Weyl duality over finite
fields, 2009; Green, Polynomial representations of GL_n, 1980; Donkin, On Schur algebras and related
algebras I, 1986.

Part of: A Frobenius-twisted Hecke operator has small elementary divisors (see
New.Columns.TwistedHeckeType).

This file: Twisted Hecke operator has small elementary divisors; approximate projector; Smith form
of ends. -/

@[expose] public section

namespace GRH

namespace TwistingData

open MvPolynomial Matrix IsLocalRing Function Module PiTensorProduct Finset Fintype Kronecker Equiv
  ClassMean Ideal Pointwise MatMul
attribute [local simp] dotProduct prod_prod_type prod_eq_zero_iff mul_sum sum_mul vecMul
  sum_prod_type mulVec polyOfCoeffs Matrix.map le_iff_mem_imp_mem Submodule.mem_sup_left
attribute [local simp ←] map_mul kroneckerPi_mul Matrix.mul_apply
attribute [-simp] Matrix.one_apply _root_.map_inv
attribute [local grind .] dvd_trans pow_dvd_pow dvd_mul_of_dvd_right
attribute [local grind =] pow_mul dvd_def
attribute [local grind] deepIndicator twoBlock
variable {N k n W O X E H} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O] [IsDomain O]
  [ValuationRing O] (T : TwistingData N W O) (c : ℕ) {a r : Fin k}

section

variable [Fintype X] [Fintype E] (Q M : Matrix (X × (ZMod N → Monomials (Fin k) n)) E O)
  (R β : type_of% Qᵀ)

omit [Fintype E] in
lemma card_le_finrank_translatesIn {s G B} (h : ∀ j ∈ s, ∀ i, (R * Q) i j = ite (i = j) 1 0)
    (hs : ∀ j ∈ s, ∀ x, Q.col j ∘ (x, ·) ∈ T.translatesIn n G (maximalIdeal O) B) :
    #s ≤ finrank (ResidueField O) (X → (map (residue O) T).translatesIn n G ⊥ B) := by
  let image (j : s) (x : X) :
      (map (residue O) T).translatesIn n G (⊥ : Ideal (ResidueField O)) B :=
    ⟨residue O ∘ Q.col j ∘ (x, ·), by
      intro g hg β hβ
      have coefficient := hs j j.property x g hg β hβ
      apply Ideal.mem_bot.2
      simpa [letterRep_map, ← map_sum] using (residue_eq_zero_iff _).2 coefficient⟩
  rw [← card_coe s]
  refine LinearIndependent.fintype_card_le_finrank (b := image)
    (linearIndependent_iff.2 fun g hg i ↦ ?_)
  simpa [image, mul_sum _, sum_comm, mul_left_comm, h, ← mul_sum, ← map_sum] using
    congr(∑ y, residue O (R i y) * ($hg y.1).val y.2)

/-- Let RQ = 1, w be a non-unit and βM ≡ a mod aw. If Qu − Mv = aw·F forces each F(x, ·) into
`TwistingData.translatesIn` n G 𝔪 B, then im(βQ) + z·O^E has index (`IndexDvd`) dividing a^{|E|}z^l,
with |E| + l ≤ |X|·dim of that condition over the residue field. -/
lemma of_pairing a z {w G B} (hR : R * Q = 1) (hw : ¬IsUnit w) (h : ∀ i j, a * w ∣
    (β * M - a • 1 :) i j) (hn : ∀ u v F, Q *ᵥ u - M *ᵥ v = (a * w) • F → ∀ x, F ∘ (x, ·) ∈
    T.translatesIn n G (maximalIdeal O) B) : ∃ l, card E + l ≤
  finrank (ResidueField O) (X → (map (residue O) T).translatesIn n G ⊥ B) ∧
  IndexDvd ⊤ (.map (β * Q).mulVecLin ⊤ ⊔ z • ⊤) (a ^ card E * z ^ l) := by
  obtain ⟨⟨U, V⟩, _, G, _, t, e⟩ := isValuationPair_top.smith_normal_form ((Q * R * M - M) * R)
  rw [← G.mul_inv_eq_iff_eq_mul] at e
  choose s _ using (ValuationRing.cond (a * w) <| t ·)
  choose W _ using h
  let A := β * U * (diagonal (a • w • s) - diagonal t)
  refine ⟨_, (T.card_le_finrank_translatesIn (Q.fromCols U) (R.fromRows (V - V * Q * R))
    (by simp_all [V.mul_apply, Q.mul_apply, Matrix.one_apply, by
    simpa [← ext_iff, ← Matrix.mul_assoc, hR, or_iff_not_imp_right] using
      congr(R * $e)]) ?_).trans_eq' (card_disjSum _ {i | t i ∣ a * w ∧ t i ≠ 0}), .trans
    (.of_det_dvd (A := A * G.val * Q + β * Q * R * M) ?_ ?_) (.map (.of_det_dvd (by
    rw [det_diagonal,
    ← prod_const, prod_filter]) le_rfl) A.mulVecLin le_rfl (le_sup_of_le_right ?_))⟩
  · simpa using ⟨fun j ↦ hn (Pi.single j _) 0 _ (by aesop), fun _ _ ⟨c, h⟩ _ ↦ hn _ _ _ (by
      simpa [-mulVec_smul, h, ↓ ← mulVec_mulVec, ↓diagonal_mulVec_single,
        ↓op_smul_eq_smul] using! congr($e *ᵥ Pi.single (_, _) c))⟩
  · convert ((1 + w • (of W + β * U * diagonal s * G.val * Q)).det_smul a).dvd.trans _
    · ext
      simp_all [A, ← e]
      grind
    · simp_all [↓det_one_add_smul w, map_mul, ← residue_ne_zero_iff_isUnit, -residue_eq_zero_iff]
  · simp [Submodule.add_mem_sup, -mulVec_mulVec]
  · simpa using
      (⟨A *ᵥ ·, by simp [-sub_mulVec, A, _root_.funext_iff, -Matrix.mul_assoc]; grind⟩)

variable [CharZero O]

/-- Let a<r, all r-depths ≤x, e↦(s(e), g_e⁻¹𝒫) onto, 𝒫 the two-block parahoric. The matrix of
φ↦(w^{depth}ρ(g_e)φ(s(e)))_e is Qd, Q left invertible, det d ∣ w^{|X|∑_{τ<x}dim V_τ} (V_τ: residue
forms with all GL_k(W)-translates of depth ≥τ), and values of Q satisfy `TwistingData.excessCond`
modulo w^c at each e for h≥2c. -/
lemma exists_depth_factorization (ha : a < r) {x} (hm : ∀ β, T.depth k n r β ≤ x) (s : E → X) (g : E
  → _) (hs : Surjective fun e ↦ ((s e, ⟦(g e)⁻¹⟧) : X × _ ⧸ parahoric W (twoBlock k r))) : ∃ (Q d :
  Matrix _ _ O) (R : type_of% Qᵀ), (Q * d = of fun (e, α) (x, β) ↦ ite (s e = x) ((diagonal (T.w ^
  T.depth k n r ·) * T.letterRep n (g e) :) α β) 0) ∧ d.det ∣ T.w ^ ∑ τ ∈ range x,
  finrank (ResidueField O) (X → (map (residue O) T).deepForms k n r τ) ∧ R * Q = 1 ∧
  ∀ j e {h : ℝ}, 2 * c ≤ h → (Q *ᵥ j) ∘ (e, ·) ∈ T.excessCond n a r (span {T.w ^ c}) h := by
  set J := of _
  have hJ φ e : (J *ᵥ φ) ∘ (e, ·) = _ *ᵥ φ ∘ _ := funext (by simp [J, -diagonal_mul]; tauto)
  have hf {z φ} (h : ∀ y, z ∣ (J *ᵥ φ) y) x γ β :
      z ∣ T.w ^ T.depth k n r β * (T.letterRep n γ *ᵥ φ ∘ (x, ·)) β := by
    obtain ⟨e, rfl, he⟩ := by simpa [QuotientGroup.eq] using hs (x, ↑γ⁻¹)
    choose A hA using show ∀ s i j,
      T.w ^ T.deepIndicator r (j, s) ∣ T.w ^ T.deepIndicator r (i, s) * T.letterMatrix s
      (g e * γ⁻¹)⁻¹ i j by grind [p_dvd_letterMatrix_of_mem_parahoric, inv_mem, w_sq]
    rw [← mulVec_diagonal (_ ^ T.depth k n r ·), ← inv_mul_cancel_right γ, map_mul, mulVec_mulVec, ←
      mul_assoc, (?_ : diagonal _ * _ = kroneckerPi (symPowMatrix n ∘ of ∘ A) * _), mul_assoc,
      ← mulVec_mulVec, ← hJ]
    · exact dvd_sum (by grind)
    simp only [diagonal_pow_depth, letterRep, MonoidHom.coe_mk, OneHom.coe_mk,
      ← kroneckerPi_mul, ← map_mul, Function.comp_apply]
    congr! 3
    ext; simpa [mul_comm] using hA ..
  have ⟨U, _, D, _, e, _⟩ := isValuationPair_top.hermite
    (.ofSurjective _ ((Prod.fst_surjective.comp hs).prodMap surjective_id)) J
  obtain ⟨K, -, P, -, t, rfl⟩ := isValuationPair_top.smith_normal_form D
  have h0 i := @hf (t i) (P.invᵀ i) (by simp [e, ← Matrix.mul_assoc])
  choose t' ht using fun i ↦ by simpa using show t i ∣ (P.val * T.w ^ x • P.inv) i i from (dvd_sum
    fun ⟨y, β⟩ _ ↦ by grw [h0 i y 1 β, hm]; simp [-mulVec])
  refine ⟨_, _, U.inv.submatrix _ id, e.symm, ?_, by
    simpa [← submatrix_mul] using submatrix_one_embedding _, fun j _ _ _ l hl β ⟨i, h⟩ ↦ ?_⟩
  · simp only [Matrix.mul_assoc, det_mul, det_diagonal, isUnits_det_units, IsUnit.mul_left_dvd,
      IsUnit.mul_right_dvd]
    grw [prod_dvd_prod_of_dvd _ (T.w ^ #{τ ∈ range x | ¬t · ∣ T.w ^ τ}) fun i _ ↦ by
      set m := #_
      grind [@card_le_card _ (range (m + 1))]]
    erw [prod_pow_eq_pow_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    gcongr
    refine T.card_le_finrank_translatesIn P.inv P.val (by simp [Matrix.one_apply]) ?_
    intro i hi y γ _ β hβ e
    exact (mem_filter.1 hi).2 ((e.dvd_mul_right.1 (h0 ..)).trans (pow_dvd_pow _ hβ.le))
  · -- `J` takes `P⁻¹ t' K⁻¹ j` to `w ^ x` times the value at `j` of the primitive factor
    have hφ := congr($e *ᵥ P.inv *ᵥ diagonal t' *ᵥ K.inv *ᵥ j)
    simp only [Units.inv_eq_val_inv, coe_units_inv, mulVec_mulVec, Matrix.mul_assoc,
      isUnits_det_units,
      mul_nonsing_inv_cancel_left, ← mul_assoc (diagonal t), diagonal_mul_diagonal, ← ht,
      ← smul_one_eq_diagonal, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm,
      mul_nonsing_inv,
      Matrix.mul_smul, Matrix.mul_one, smul_mulVec] at hφ
    rw [mem_span_singleton, ← mul_dvd_mul_iff_left (pow_ne_zero x T.w_ne_zero), ← pow_add, ←
      smul_eq_mul, ← Pi.smul_apply, ← mulVec_smul, ← Pi.smul_comp, ← hφ, ← mulVec_mulVec, hJ,
      mulVec_mulVec, Commute.left_comm, ← map_mul, ← mulVec_mulVec, mulVec_diagonal]
    · -- a term least for valuation plus weight `ω` among all translates of `F` weighs at least `x`
      set F := _ ∘ _
      let ω y := T.deepIndicator r y - T.excessWeight i a r y / 2
      choose l L g G using fun γ ↦ @Nat.exists_not_and_succ_of_not_zero_of_exists
        (fun l ↦ ∃ g, ¬T.w ^ l ∣ (T.letterRep n g *ᵥ F) γ ∨
          ⌈x - (exponentOf γ).weight ω⌉₊ < l) (by simp) ⟨_, 1, .inr .refl⟩
      let ⟨γ, H⟩ := (@Finite.exists_min _ _ _ ⟨β⟩ _ fun γ ↦
        l γ + (exponentOf γ).weight ω).imp fun _ M g δ ↦
        (pow_dvd_pow _ (Nat.ceil_le.2 (sub_le_iff_le_add.2 (M δ)))).trans
          (by_contra (L δ ⟨g, .inl ·⟩))
      have := (G γ).imp_left fun hg ↦ And.intro (fun d : _ ≤ x ↦ hg (by
        grw [← mul_dvd_mul_iff_left (pow_ne_zero _ T.w_ne_zero), ← @hf (_ ^ x), ← pow_add, ← d]
        simp [hφ, -mulVec])) (T.root_lemma i ha.ne 0 ω _
        (f := polyOfCoeffs (T.letterRep n (g γ) *ᵥ F))
        (fun g _ ↦ by simpa [↓polyAction_polyOfCoeffs, -mulVec] using
        (_root_.sum_mem fun _ _ ↦ monomial_mem_gaussFiltration (H ..)))
        (by simpa [coeff_sum]) rfl (by simp [ω, deepIndicator]; grind [excessWeight_mem_Icc]))
      grw [← H, ← pow_add, pow_dvd_pow]
      simp only [depth, Finsupp.weight_eq_sum, smul_eq_mul, sum_prod_type, ← add_assoc,
        Order.add_one_le_iff, imp_false, not_lt, nsmul_eq_mul, mul_sub, mul_div, sum_sub_distrib,
        ← sum_div, Order.lt_add_one_iff, Nat.ceil_le, tsub_le_iff_right, ω] at this h ⊢
      rify at *; grind [Nat.le_ceil]
    simp only [letterRep, MonoidHom.coe_mk, OneHom.coe_mk, diagonal_pow_depth, commute_iff_eq,
      ← kroneckerPi_mul, ← map_mul]
    congr! 3
    ext
    simp only [letterMatrix, Matrix.map, MonoidHom.coe_mk, OneHom.coe_mk, mul_diagonal, of_apply,
      diagonal_mul]
    clear * - hl
    grind [hl _, inv_mem hl _,
      transpose_apply]

end

variable [CharZero O]

/-- Tensor product of linear forms on polynomial rings: there is a multilinear S into linear
forms on R[X_{ι×σ}] with S(l)(∏_j f_j(X_{j,·})) = ∏_j l_j(f_j) for all l_j and f_j, ι
finite. -/
lemma _root_.GRH.exists_tensor_dual ι σ R [Fintype ι] [CommRing R] : ∃ S :
    MultilinearMap (RingHom.id R) (fun _ : ι ↦ Dual R (MvPolynomial σ R))
      (Dual R (MvPolynomial (ι × σ) R)), ∀ l
    (f : _ → _), S l (∏ j, rename (j, ·) (f j)) = ∏ j, l j (f j) := ⟨((aeval fun (i, v) ↦
    singleAlgHom i (X v)).toLinearMap.dualMap ∘ₗ dualDistrib).compMultilinearMap (tprod R), by
  simp [aeval_rename, comp_def, ← comp_aeval, -singleAlgHom_apply]; simp [← tprod_prod]⟩

private abbrev ProjectorTensor (N k : ℕ) (O : Type) [CommRing O] :=
  MultilinearMap (RingHom.id O) (fun _ : ZMod N ↦ Dual O (MvPolynomial (Fin k × Fin k) O))
    (Dual O (MvPolynomial (ZMod N × (Fin k × Fin k)) O))

omit [IsDomain O] [ValuationRing O] in
private lemma projector_pairing_mem {ℓ : ℕ} (ha : a + 1 = r.val)
    (hn : N * n * k * (ℓ + 2) ≤ T.P ^ ℓ) (hℓ : ℓ ≤ N)
    (S : ProjectorTensor N k O)
    (hS : ∀ l (f : ZMod N → MvPolynomial (Fin k × Fin k) O),
      S l (∏ j, rename (j, ·) (f j)) = ∏ j, l j (f j))
    (i : ZMod N) {m : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)}
    (l : type_of% m) {g : GL (Fin k) W} {y F : (ZMod N → Monomials (Fin k) n) → O}
    (hg : g ∈ levi W (twoBlock k r)) (e : ∀ j f, m j f = l j (conjSubst (T.ι j) g f))
    (H : ∀ β, (y ᵥ* T.letterRep n g⁻¹) β ∉ span {T.w ^ c} → ∀ ν : ZMod N × (Fin k × Fin k) →₀ ℕ,
      (∏ j, l j (monomial (ν.curry j) 1)) = 0 ∨
        (∀ j ≠ i, Finsupp.weight (T.indexWeight ℓ a r ·.1) (ν.curry j) =
          Finsupp.weight (T.indexWeight ℓ a r ·.2) (ν.curry j)) ∧
        2 * c + 1 < |Finsupp.weight (T.excessWeight (i + ℓ) a r) (exponentOf β) -
          Finsupp.weight (T.indexWeight ℓ a r ·.1) (ν.curry i)|) :
    let Z := ((LinearMap.mapMatrixLinear O).flip
      (T.frobOperator r ℓ n T.frobGenericMatrix)).compMultilinearMap S
    y ⬝ᵥ Z m *ᵥ F ∈ span {T.w ^ c} := by
  let Z := ((LinearMap.mapMatrixLinear O).flip
    (T.frobOperator r ℓ n T.frobGenericMatrix)).compMultilinearMap S
  change y ⬝ᵥ Z m *ᵥ F ∈ span {T.w ^ c}
  have hν l f : S l f = ∑ ν ∈ f.support, f.coeff ν * ∏ j, l j (monomial (ν.curry j) 1) :=
    (congrArg _ f.as_sum).trans (by simp [← hS, monomial_eq, C_mul'])
  rw [(congr(.map _ $(show _ = _ ∘ₗ (aeval _).toLinearMap by
    ext; simp [single_eq_monomial, hν m, e]
    simp [← hS, monomial_eq])) : Z _ = .map (.map ((T.map C).frobOperator _ _ _ _) (eval₂Hom C
    fun (j, v) ↦ rename (j, ·) (conjSubst (T.ι j) g (X v)))) (S l)), frobOperator_map _ _ hg]
  simp_rw [letterRep_map, map_C_mul_mul_C, ← mulVec_mulVec, dotProduct_mulVec y, funext (hν l)]
  exact sum_mem fun β _ ↦ dite _ (mul_mem_right _ _) fun q ↦ mem_span_singleton.2 (.mul_left
    (dvd_sum fun _ _ ↦ .mul_right (dvd_sum fun ν _ ↦ (H β q ν).elim (· ▸ by simp) (And.elim
    (T.pow_dvd_coeff_conj_frobOperator ha i hn hℓ g (by
      simp only [letterConj, Matrix.map, map, Function.comp_apply, RingHom.coe_comp,
        coe_units_inv, mul_assoc, conjSubst, linSubst, kroneckerMap_apply, transpose_apply, ←
        C_mul', map_mul, sum_prod_type, aeval_X, map_sum, algHom_C,
        algebraMap_eq, rename_X, coe_aeval_eq_eval₂Hom, of_apply, RingHom.coe_coe, map_pow,
        MonoidHom.coe_mk, OneHom.coe_mk, inv_inv]
      ext s d
      congr 3
      ext x
      simp [Matrix.mul_apply, mul_sum]
      ac_rfl)) · |>.mul_right _)) _) _)

omit [IsDomain O] [ValuationRing O] [CharZero O] in
private lemma frobOperator_eval_identity (ℓ n : ℕ) (r : Fin k) :
    (T.frobOperator r ℓ n T.frobGenericMatrix).map
      (eval (vec (1 : Matrix (Fin k) (Fin k) O) ·.2)) = 1 := by
  have evaluated (s : ZMod N) (d : ℕ) :
      (T.frobGenericMatrix s d).map (eval (vec (1 : Matrix (Fin k) (Fin k) O) ·.2)) = 1 := by
    ext i j
    by_cases equal : i = j
    · subst j
      simp [Matrix.one_apply, map_pow, eval_X, vec]
    · simp [Matrix.one_apply, map_pow, eval_X, vec, equal, Ne.symm equal,
        T.prime.ne_zero]
  rw [T.frobOperator_map _ (one_mem _)]
  simp only [evaluated, map_one, inv_one, Matrix.one_mul, Matrix.mul_one]
  have identityFactor (s : ZMod N) : (of fun b c : Fin k ↦
      (if T.isEven s then id else fun x : Matrix (Fin k) (Fin k) O ↦ x.adjugateᵀ) 1 b c) = 1 := by
    split
    · rfl
    · change (1 : Matrix (Fin k) (Fin k) O).adjugateᵀ = 1
      simp
  simp [frobOperator, identityFactor]

omit [IsDomain O] [ValuationRing O] [CharZero O] in
private lemma frobOperator_mean_at_identity {ℓ : ℕ} (S : ProjectorTensor N k O)
    (hS : ∀ l (f : ZMod N → MvPolynomial (Fin k × Fin k) O),
      S l (∏ j, rename (j, ·) (f j)) = ∏ j, l j (f j))
    (I : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O))
    (hI : ∀ j (α : Fin k × Fin k →₀ ℕ), I j (monomial α 1) =
      if Finsupp.degree α ≤ N * (n * (k * ((ℓ + 2) * T.P ^ ℓ))) then
        (T.p : O) ^ (k ^ 2 * (T.o₀ * N)) • eval (vec 1) (monomial α 1) else 0) :
    let Z := ((LinearMap.mapMatrixLinear O).flip
      (T.frobOperator r ℓ n T.frobGenericMatrix)).compMultilinearMap S
    Z I = ((T.p : O) ^ (k ^ 2 * (T.o₀ * N))) ^ N • 1 := by
  let Z := ((LinearMap.mapMatrixLinear O).flip
    (T.frobOperator r ℓ n T.frobGenericMatrix)).compMultilinearMap S
  change Z I = ((T.p : O) ^ (k ^ 2 * (T.o₀ * N))) ^ N • 1
  have hν l f : S l f = ∑ ν ∈ f.support, f.coeff ν * ∏ j, l j (monomial (ν.curry j) 1) :=
    (congrArg _ f.as_sum).trans (by simp [← hS, monomial_eq, C_mul'])
  rw [← T.frobOperator_eval_identity ℓ n r]
  ext i j
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.flip_apply,
    LinearMap.mapMatrixLinear_apply, LinearMap.mapMatrix_apply, Matrix.map, hν, of_apply,
    vec, eval_eq', prod_prod_type,
    Matrix.smul_apply, smul_eq_mul, mul_sum, Z]
  congr! 1
  simp only [hI, T.degree_le_of_coeff_frobOperator (mem_support_iff.1 ‹_›), ↓reduceIte,
    eval_monomial, vec, Finsupp.prod_pow, Finsupp.curry_apply, prod_prod_type, one_mul,
    smul_eq_mul, prod_mul_distrib, prod_const, card_univ, ZMod.card]
  rw [mul_left_comm]

omit [IsDomain O] [ValuationRing O] [CharZero O] in
private lemma multilinear_difference_mem {ι V : Type} [Finite ι] [DecidableEq ι]
    [AddCommMonoid V] [Module O V]
    (Y : MultilinearMap (RingHom.id O) (fun _ : ι ↦ V) O)
    (l r : ι → V) (I : Ideal O)
    (entries : ∀ (s : ι) (t : Finset ι), s ∉ t → Y ((insert s t).piecewise l r) ∈ I) :
    Y (l + r) - Y r ∈ I := by
  classical
  let := Fintype.ofFinite ι
  have expansion := (Y.map_add_univ l r).trans
    (sum_eq_add_sum_compl (∅ : Finset ι) fun t ↦ Y (t.piecewise l r))
  simp only [piecewise_empty] at expansion
  rw [sub_eq_of_eq_add' expansion]
  apply Ideal.sum_mem
  intro t ht
  have nonempty : t ≠ ∅ := by simpa using ht
  induction t using Finset.induction_on with
  | empty => exact (nonempty rfl).elim
  | insert s rest absent _ => exact entries s rest absent

omit [IsDomain O] [ValuationRing O] in
private lemma projector_difference_dvd {ℓ : ℕ} {θ : ℝ} (ha : a + 1 = r.val)
    (hn : N * n * k * (ℓ + 2) ≤ T.P ^ ℓ) (hℓ : ℓ ≤ N)
    (S : ProjectorTensor N k O)
    (hS : ∀ l (f : ZMod N → MvPolynomial (Fin k × Fin k) O),
      S l (∏ j, rename (j, ·) (f j)) = ∏ j, l j (f j))
    (κ : Prop → ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O))
    (h0 : ∀ P j u, u ∈ levi W (twoBlock k r) →
      ∀ f, κ P j (conjSubst (T.ι j) u f) = κ P j f)
    (h2 : ∀ P j ν, Finsupp.weight (T.indexWeight ℓ a r ·.1) ν ≠
      Finsupp.weight (T.indexWeight ℓ a r ·.2) ν → κ P j (monomial ν 1) = 0)
    (h3 : ∀ j, κ False j ∈ Submodule.span O {l ∘ₗ (conjSubst (T.ι j) u).toLinearMap |
      (u ∈ levi W (twoBlock k r)) (l : Dual O _) (_ : ∀ ν,
        ¬(False ∨ θ - (2 * c + 1) < Finsupp.weight (T.indexWeight ℓ a r ·.1) ν) →
          l (monomial ν 1) = 0)})
    (b b' y F : (ZMod N → Monomials (Fin k) n) → O)
    (hy : y ∈ T.excessCond n a r (span {T.w ^ c}) (θ - (4 * c + 2)))
    (transposeWeight : ∀ (γ : GL (Fin k) W) α β,
      b β * T.letterRep n (transposeGL γ) β α = b α * T.letterRep n γ α β) :
    let Z := ((LinearMap.mapMatrixLinear O).flip
      (T.frobOperator r ℓ n T.frobGenericMatrix)).compMultilinearMap S
    let Y := (dotProductBilin O O (b * y) ∘ₗ toLin'.toLinearMap.flip (b' * F)).compMultilinearMap Z
    T.w ^ c ∣ Y (-κ False + κ True) - Y (κ True) := by
  let Z := ((LinearMap.mapMatrixLinear O).flip
    (T.frobOperator r ℓ n T.frobGenericMatrix)).compMultilinearMap S
  let Y := (dotProductBilin O O (b * y) ∘ₗ toLin'.toLinearMap.flip (b' * F)).compMultilinearMap Z
  change T.w ^ c ∣ Y (-κ False + κ True) - Y (κ True)
  have key := T.projector_pairing_mem c ha (n := n) (ℓ := ℓ) hn hℓ S hS
  apply mem_span_singleton.1
  refine multilinear_difference_mem Y (-κ False) (κ True) _ fun s t absent ↦ ?_
  rw [piecewise_insert]
  refine neg_mem (Submodule.mem_span.1 (h3 s) (.comap (Y.toLinearMap _ s) (span _)) ?_)
  rintro _ ⟨u, hu, γ, hγ, rfl⟩
  let base : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O) :=
    t.piecewise (-κ False) (κ True)
  let m := update base s (γ ∘ₗ (conjSubst (T.ι s) u).toLinearMap)
  let l := update base s γ
  change (b * y) ⬝ᵥ (Z m *ᵥ (b' * F)) ∈ span {T.w ^ c}
  apply key s (m := m) l hu
  · intro j f
    by_cases same : j = s
    · subst j
      simp only [l, m, update_self, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    · by_cases selected : j ∈ t <;>
        simp [m, l, base, same, selected, h0 _ _ u hu]
  · intro β outside ν
    by_cases vanishes : ∃ j, l j (monomial (ν.curry j) 1) = 0
    · exact Or.inl (prod_eq_zero (mem_univ vanishes.choose) vanishes.choose_spec)
    · right
      have nonzero j : l j (monomial (ν.curry j) 1) ≠ 0 := fun h ↦ vanishes ⟨j, h⟩
      constructor
      · intro j different
        by_contra unbalanced
        apply nonzero j
        by_cases selected : j ∈ t <;>
          simp [l, base, different, selected, h2 False j _ unbalanced, h2 True j _ unbalanced]
      · have high : θ - (2 * c + 1) < Finsupp.weight (T.indexWeight ℓ a r ·.1) (ν.curry s) := by
          by_contra! low
          apply nonzero s
          simpa only [l, update_self] using hγ _ (by simp [not_lt_of_ge low])
        have adjoint :
            ((b * y) ᵥ* T.letterRep n u⁻¹) β =
              b β * (T.letterRep n (transposeGL u⁻¹) *ᵥ y) β := by
          change (∑ i, (b i * y i) * T.letterRep n u⁻¹ i β) = _
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_right_comm (b i), ← transposeWeight u⁻¹ i β, mul_assoc]
        have low : Finsupp.weight (T.excessWeight (s + ℓ) a r) (exponentOf β) ≤
            θ - (4 * c + 2) := by
          by_contra! high
          apply outside
          rw [adjoint]
          exact mul_mem_left _ _ (hy (transposeGL u⁻¹)
            (swap (inv_mem hu · · ·.symm)) β ⟨s + ℓ, high⟩)
        rw [abs_of_nonpos (by linarith)]
        linarith


/-- Projector modulo w^c. For p a non-unit, a+1 = r, 2ℓ = N, Nnk(ℓ+2)+n+k < P^ℓ there are b, Z with
all ZF in `TwistingData.excessCond` at θ, y·diag(b)ZF ≡ p^{(k+k²)o₀N²} y·F for y in it at θ−(4c+2),
and diag(b)ρ(γᵀ) = ρ(γ)ᵀdiag(b).

An approximate projector from averages over generic matrices. -/
lemma exists_projector (hp : ¬IsUnit (T.p : O)) (ha : a + 1 = r.val) {ℓ} θ (e : ℓ + ℓ = N)
    (h : N * (n * (k * (ℓ + 2))) + n + k < T.P ^ ℓ) : ∃ b Z, (∀ F, Z *ᵥ F ∈ T.excessCond n a r
    (span {T.w ^ c}) θ) ∧ (∀ y ∈ T.excessCond n a r (span {T.w ^ c}) (θ - (4 * c + 2)), ∀ F,
    T.w ^ c ∣ y ⬝ᵥ (b * Z *ᵥ F) - T.p ^ ((k + k ^ 2) * (T.o₀ * N) * N) * y ⬝ᵥ F) ∧
    ∀ γ α β, b β * T.letterRep n (transposeGL γ) β α = b α * T.letterRep n γ α β := by
  obtain ⟨⟨S, hS⟩, q, b₀, hb, hx⟩ := exists_tensor_dual (ZMod N) (Fin k × Fin k) O, e ▸ Nat.pow_add
    .. ▸ Nat.mul_le_mul_right _ h, exists_invariant_diagonal_form (Fin k) T.prime hp (T.o₀ * N)
  let b (β : ZMod N → Monomials _ n) := ∏ s, b₀ (β s).val
  choose b' hb' using fun β ↦ (prod_dvd_prod_of_dvd _ _ fun s _ ↦
    Dvd.intro_left _ (hb _ (by grind [Monomials.degree_eq])).symm : b β ∣ _)
  let Z := ((LinearMap.mapMatrixLinear O).flip
    (T.frobOperator r ℓ n T.frobGenericMatrix)).compMultilinearMap S
  have key := T.projector_pairing_mem c ha (n := n) (ℓ := ℓ) (by lia) (by lia) S hS
  choose κ h0 h2 h1 h3 using fun P j ↦ exists_mean (twoBlock k r) (T.ι j) T.prime hp (T.o₀ * N)
    (by grind) (D := N * (n * (k * ((ℓ + 2) * T.P ^ ℓ)))) (by grind [card_residueField])
    (T.indexWeight ℓ a r) (P ∨ θ - (2 * c + 1) < ·)
  have transposeWeight (γ : GL (Fin k) W) (α β : ZMod N → Monomials (Fin k) n) :
      b β * T.letterRep n (transposeGL γ) β α = b α * T.letterRep n γ α β := by
    simp only [letterRep, kroneckerPi, MonoidHom.coe_mk, OneHom.coe_mk, of_apply, ←
      prod_mul_distrib, b]
    congr! 1
    erw [mul_comm, letterMatrix]
    bound
  use b, Z (-κ False + κ True) * diagonal b', fun F g hg β ⟨i, hi⟩ ↦ mulVec_mulVec F (Z _) _ ▸
    key (i - ℓ) (-κ False + κ True) hg (by simp [h0 _ _ g hg]) (by
    intro index outside ν
    have indexEq : index = β := by
      by_contra distinct
      apply outside
      simp [Ne.symm distinct]
    subst index
    by_cases vanishes : ∃ j, (-κ False j + κ True j) (monomial (ν.curry j) 1) = 0
    · exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ vanishes.choose) vanishes.choose_spec)
    · right
      have nonzero j : (-κ False j + κ True j) (monomial (ν.curry j) 1) ≠ 0 :=
        fun h ↦ vanishes ⟨j, h⟩
      constructor
      · intro j _
        by_contra unequal
        apply nonzero j
        simp [h2 False j _ unequal, h2 True j _ unequal]
      · have low : Finsupp.weight (T.indexWeight ℓ a r ·.1) (ν.curry (i - ℓ)) ≤
            θ - (2 * c + 1) := by
          by_contra! high
          apply nonzero (i - ℓ)
          simp [h1 False _ _ (Or.inr high), h1 True _ _ (Or.inl True.intro)]
        rw [sub_add_cancel]
        have strict : θ < Finsupp.weight (T.excessWeight i a r) (exponentOf β) := hi
        rw [abs_of_nonneg (by linarith)]
        linarith), fun y hy F ↦ ?_, transposeWeight
  let Y := (dotProductBilin O O (b * y) ∘ₗ toLin'.toLinearMap.flip (b' * F)).compMultilinearMap Z
  have hz := T.frobOperator_mean_at_identity (n := n) (r := r) (ℓ := ℓ) S hS
    (κ True) fun j α ↦ by
      simpa only [nsmul_eq_mul, Nat.cast_pow, smul_eq_mul] using h1 True j α (Or.inl True.intro)
  simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ, ZMod.card] at hb'
  have diagonalAction : diagonal b' *ᵥ F = b' * F :=
    funext (Matrix.mulVec_diagonal b' F)
  have applyY (l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)) :
      Y l = y ⬝ᵥ (b * (Z l * diagonal b') *ᵥ F) := by
    rw [← Matrix.mulVec_mulVec, diagonalAction]
    change (b * y) ⬝ᵥ (Z l *ᵥ (b' * F)) = y ⬝ᵥ (b * (Z l *ᵥ (b' * F)))
    simp only [dotProduct, Pi.mul_apply]
    exact Finset.sum_congr rfl fun i _ ↦
      (mul_assoc _ _ _).trans (mul_left_comm _ _ _)
  have compareBaseline :
      Y (κ True) = (T.p : O) ^ ((k + k ^ 2) * (T.o₀ * N) * N) * (y ⬝ᵥ F) := by
    rw [applyY, hz, Matrix.smul_mul, Matrix.one_mul, smul_mulVec, diagonalAction]
    simp only [dotProduct, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro index _
    calc
      _ = (b index * b' index * (((T.p : O) ^ (k ^ 2 * (T.o₀ * N))) ^ N)) *
          (y index * F index) := by ring
      _ = _ := by
        rw [show b index * b' index = ((T.p : O) ^ (k * (T.o₀ * N))) ^ N from (hb' index).symm,
          ← mul_pow, ← pow_add, ← add_mul, ← pow_mul]
  erw [← applyY, ← compareBaseline]
  exact T.projector_difference_dvd c ha (by lia) (by lia) S hS κ h0 h2 (h3 False)
    b b' y F hy transposeWeight

/-- Elementary divisors of the twisted Hecke operator (AF)(c) = ∑_b (u_e ⊗ (ρ(g_e) p^{depth}
ρ(γ_b))ᵀ) F(src e), e = (c,b), the γ_b representing the cosets 𝒫γ of the parahoric. Assume p is a
non-unit, `HeckeSizes`, and e ↦ (src e, 𝒫g_eᵀ) injective. If Yf = fA, then Y has type
(z + κm + y)|X||I| at m on im f (`HasType`: Y preserves M = im f, and YM + p^m M has index dividing
p^l for some l at most this number).

A Frobenius-twisted Hecke operator has small elementary divisors. -/
lemma hasType_twisted_hecke (hp : ¬IsUnit (T.p : O)) {r ℓ κ y z} (big : HeckeSizes T.P T.o₀ N k n r
  ℓ κ y z) [Finite X] {I M : Type} [Fintype H] [Fintype (_ ⧸ parahoric W (twoBlock k r))]
  [Fintype I]
  [AddCommGroup M] [Module O M] (f : (X → I → O) →ₗ[O] M) {Y : End O M} (src :
  X × _ ⧸ parahoric W (twoBlock k r) → X) (g : _ → GL (Fin k) W) (u : _ → GL H O) (J : I ≃ _ × H)
  (hs : Injective fun e ↦ ((src e, ↑(transposeGL (g e))⁻¹) : X × _ ⧸ parahoric W (twoBlock k r)))
  (hY : ∀ F, Y (f F) = f fun c i ↦ ∑ b, ∑ j, u (c, b) (J i).2 (J j).2 * (T.letterRep n (g (c, b)) *
  diagonal ((T.p : O) ^ T.depth k n r ·) * T.letterRep n b.out⁻¹ :) (J j).1 (J i).1 * F (src (c, b))
  j) m : HasType ↑T.p f.range m Y ((z + κ * m + y) * (Nat.card X * Nat.card I)) := by
  let _ := Fintype.ofFinite X
  have ⟨_, _, _, _, e, h1, _⟩ := big
  set c := 2 * _ + 2
  let S := T.map (residue O)
  have ha : @Fin.val k ⟨r - 1, by lia⟩ + 1 = @Fin.val k ⟨r, by lia⟩ := by lia
  obtain ⟨hu, _, x, hm⟩ := (T.w_sq ▸ hp) ∘ .pow 2, CharP.of_eq_zero S.prime
    ((residue_eq_zero_iff _).2 hp), Finite.exists_le (T.depth k n r)
  obtain ⟨U, U', ⟨b, Z, hZ, hZ', hρ⟩, ⟨Q, d, R, hj, h₀, hR, hQ⟩, Q', d', R', j', h₁, hR', hQ'⟩ :=
    S.index_mul_finrank_excessCond_le ha big, S.sum_finrank_deepForms_le big x, T.exists_projector c
    hp ha y e h1, T.exists_depth_factorization c ha.le hm _ _ ((prodAssoc H ..).symm.surjective.comp
    (surjective_id.prodMap hs.bijective_of_finite.2)), T.exists_depth_factorization c ha.le hm (.map
    id (·.1)) (·.2.2.out⁻¹) (⟨prodAssoc H X _ ·, by simp⟩)
  obtain ⟨l, L, key⟩ := T.of_pairing Q (blockDiagonal (u · |>.2) ⊗ₖ Z * R'ᵀ) R
    (Q'ᵀ * blockDiagonal (u · |>.1) ⊗ₖ diagonal b) (T.w ^ _) (T.p ^ m) hR hu (fun i j ↦ by
    grw [← pow_succ, one_le_two]
    convert univ.dvd_sum fun y _ ↦ hZ' _ (hQ' (Pi.single i 1) y (by bound)) (R' j ⟨y, ·⟩)
    simp [← transpose_eq_one.2 hR', ← (_ ⊗ₖ _).mul_assoc, ← mul_kronecker_mul, w_sq,
      ← blockDiagonal_mul, Matrix.mul_apply, diagonal, blockDiagonal_apply, mul_assoc,
      pow_mul]
    simp [Matrix.one_apply]
    )
      fun v _ _ h x γ hγ β hβ e ↦ by simpa [← pow_succ, pow_dvd_pow_iff T.w_ne_zero hu, c, e,
      mem_span_singleton, Pi.smul_comp, -mulVec] using (Set.mem_of_eq_of_mem (congr($h
      ∘ (x, ·)).symm.trans (by
      rw [← mulVec_mulVec, ← (vec_bijective.2 (R'ᵀ *ᵥ _)).choose_spec, kronecker_mulVec_vec]; ext
      simp; rfl)) (sub_mem (hQ v x (by bound)) (hZ _)) γ hγ β hβ)
  let ε := .funCongrLeft O O ((((prodComm ..).trans (J.prodCongr (.refl X))).trans
    (prodAssoc ..)).trans (prodComm ..)) ≪≫ₗ .curry ..
  have := (IndexDvd.of_det_dvd (d'.det_transpose ▸ h₁) le_sup_left).comp le_top
    (key.comp le_top (.of_det_dvd h₀ le_sup_left))
  simp_rw [mul_left_comm, ← mul_pow, ← sq, pow_mul, w_sq, ← pow_mul, ← pow_add] at this
  refine ⟨by simp [hY], _, ?_, this.map (f ∘ₗ ε) (by simp) ?_⟩
  · grw [← (by bound : c / 2 ≤ y)]
    simp only [Subgroup.index, card_congr J, c, ← mul_sum, card_prod, Fintype.card_pi, card_coe,
      prod_const, card_univ, ZMod.card, finrank_pi_fintype, sum_const, smul_eq_mul, Nat.cast_add,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_sum, Nat.card_eq_fintype_card] at L U U' ⊢
    rify at L
    linear_combination (norm := linarith!) ↑m * L + card X * card H * (↑m * U + U')
  · simp only [mulVecLin_transpose, Matrix.mul_assoc, mulVecLin_mul, Submodule.map_top, ←
      LinearMap.range_comp, Submodule.map_sup, Submodule.map_pointwise_smul, LinearEquiv.range_comp,
      sup_le_iff, le_sup_right, and_true]
    refine le_sup_of_le_left fun | _, ⟨F, rfl⟩ => ⟨ε ((b ·.2) * F), ?_⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
        mulVecBilin_apply,
      mulVec_mulVec, LinearMap.flip_apply, vecMulBilin_apply, vecMul_vecMul, hY]
    erw [hj, j']
    congr!
    simp only [diagonal, ← w_sq, sq, mul_pow, Matrix.mul_apply, of_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', mem_univ, ↓reduceIte, mul_sum, LinearEquiv.funCongrLeft_comp,
      LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply, coe_prodComm, prodCongr_apply,
      coe_refl, LinearEquiv.coe_curry, Function.curry_apply, LinearMap.funLeft_apply,
      Prod.swap_prod_mk, Prod.map_apply, id_eq, prodAssoc_apply, Pi.mul_apply, sum_mul, ←
      J.symm.sum_comp, apply_symm_apply, @sum_prod_type_right _ _ H, blockDiagonal, Prod.map_fst,
      Prod.map_snd, ite_mul, zero_mul, Finset.sum_ite_eq, ← mulVec_mulVec, vecMul, dotProduct,
      mulVec, kroneckerMap_apply, sum_prod_type, sum_ite_irrel, sum_const_zero, Prod.mk.injEq,
      ite_and, ε]
    congr!; rw [sum_comm_cycle]; clear * - hρ; grind

end TwistingData

end GRH
