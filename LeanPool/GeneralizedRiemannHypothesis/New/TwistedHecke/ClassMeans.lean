/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.RingTheory.Finiteness.Lattice
public import LeanPool.GeneralizedRiemannHypothesis.New.TwistedHecke.DeepFormCost

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! General lemmas of commutative and general algebra (textbook or folklore).

Part of: An approximate projector from averages over generic matrices (see
New.TwistedHecke.ElementaryDivisors).

This file: Integral conjugation-invariant means on generic Levi matrices splitting evaluation at 1
by weight. -/

@[expose] public section

namespace GRH

open IsLocalRing Module Nat Finset Finsupp LinearMap Matrix MvPolynomial Submodule

attribute [-simp] coe_units_inv mulVec_single

attribute [local simp] Finset.mul_sum Fintype.sum_prod_type LinearMap.ext_iff restrict_apply mulVec
  Matrix.mul_apply Matrix.trace coeff_sum eval_monomial map_eval RingHom.map_det _root_.funext_iff

private lemma add_degree_step {R : Type*} [CommRing R] (e d : ℕ)
    (weight coefficient value monomialValue : R) (balance : e = d → weight * coefficient = value) :
    (if e < d then value * monomialValue else 0) +
        weight * (if e = d then coefficient * monomialValue else 0) =
      if e < d + 1 then value * monomialValue else 0 := by
  by_cases equal : e = d
  · simp only [equal, lt_self_iff_false, ↓reduceIte, zero_add, Nat.lt_succ_self]
    rw [← mul_assoc, balance equal]
  · have earlier : e < d + 1 ↔ e < d := by omega
    simp [equal, earlier]

variable {k D : ℕ} {W O σ : Type} [CommRing W] [IsLocalRing W] [CommRing O] (τ : Fin k → ℕ)
  (ι : W →+* O) [Fintype σ]

/-- For ι: W → O and a in GL_k(W), the O-algebra endomorphism of polynomials in the entries of a
generic k×k matrix x given by substituting ι(a⁻¹) x ι(a) for x. -/
noncomputable def ClassMean.conjSubst (a : GL (Fin k) W) :=
  linSubst (a⁻¹.valᵀ.kroneckerMap (ι · * ι ·) a.val)

lemma ClassMean.map_C_mul_mul_C {ν} (A B : Matrix σ σ O) (X : Matrix σ σ (MvPolynomial ν O))
    (l : Dual O _) : (A.map C * X * B.map C).map l = A * X.map l * B := ext
    (by simp [mul_comm (∑ _, _), C_mul', mul_left_comm])

attribute [local simp ←] ClassMean.map_C_mul_mul_C Matrix.map_map Matrix.map_mul monomial_sum_prod
  cast_prod cast_sum kroneckerPi_map kroneckerPi_mul mul_assoc

/-- Zariski density: if n + e ≤ #(residue field of W) (0 if infinite) and a form d of degree e
takes a unit value, the vectors (ι(b^γ)) over monomials γ of degree n, for b with d(b) a
unit, span everything over O. -/
lemma ClassMean.eq_top_of_eval_monomial n {e d} (hd : d.IsHomogeneous e) (hW : n + e ≤ .card
    (ResidueField W)) {b} (hb : IsUnit (eval b d)) {p : Submodule O (Monomials σ n → O)}
    (hp : ∀ b, IsUnit (eval b d) → (ι <| eval b <| monomial ·.val 1) ∈ p) : p = ⊤ := by
  let q := p.comap (σ₁₂ := ι) ⟨⟨(ι ∘ ·), by simp⟩, by simp⟩
  simpa [q, Pi.single, Function.comp_update, eq_top_iff_forall_basis_mem (Pi.basisFun ..)] using
    subsingleton_tensorProduct.1
    ((subsingleton_dual_iff _).1 ((liftBaseChangeEquiv _).subsingleton_congr.1
    (subsingleton_of_forall_eq 0 fun e ↦ (by ext γ; simpa using congrArg (·.coeff γ) ·)
    ((mul_eq_zero_iff_right (by simpa [·] using hb.map (residue W))).1 (((IsHomogeneous.sum univ _ _
    fun γ _ ↦ isHomogeneous_monomial (e (q.mkQ (Pi.single γ 1))) γ.degree_eq).mul (hd.map
    (residue W))).eq_zero_of_forall_eval_eq_zero_of_le_card (by
    simpa [residue_surjective.comp_left.forall, mul_comm (e _),
      Algebra.smul_def _ (e _), or_iff_not_imp_right, ← residue_ne_zero_iff_isUnit] using
      fun b h ↦ congr(e $(q.ker_mkQ.ge ((pi_eq_sum_univ' _).subst (hp b h)))))
    ((Cardinal.natCast_toNat_le _).trans' (mod_cast hW)))))))

private lemma trace_comp_eq_sum_coords {R M P I : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] [Fintype I]
    (b : Basis I R M) (f : P →ₗ[R] End R M) :
    trace R M ∘ₗ f = ∑ i, (f.flip.compr₂ (b.coord i)) (b i) := by
  classical
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, trace_eq_matrix_trace R b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.sum_apply,
    LinearMap.compr₂_apply, LinearMap.flip_apply]
  rfl

private lemma trace_polynomial_product {d : ℕ}
    (matrix : Matrix (Fin d → Fin k) (Fin d → Fin k) (MvPolynomial (Fin k × Fin k) O))
    (diagonal : ∀ t : Fin d → Fin k, matrix t t = ∏ i, (X (t i, t i) : MvPolynomial _ O))
    (q : (Fin k × Fin k →₀ ℕ) → O) (α : Fin k × Fin k →₀ ℕ) :
    Matrix.trace (matrix.map (q α • lcoeff O α)) =
      q α * ((∑ i : Fin k × Fin k, vec (1 : Matrix (Fin k) (Fin k) O) i • X i) ^ d).coeff α := by
  have sumVariables : (∑ i : Fin k × Fin k, vec (1 : Matrix (Fin k) (Fin k) O) i • X i) =
      ∑ i : Fin k, (X (i, i) : MvPolynomial (Fin k × Fin k) O) := by
    rw [Fintype.sum_prod_type]
    simp [vec, Matrix.one_apply, ite_smul]
  have diagonalSum : ∑ t, matrix t t = (∑ i : Fin k, X (i, i)) ^ d := by
    rw [Fintype.sum_pow]
    refine Finset.sum_bij (fun t _ ↦ t) ?_ (fun _ _ _ _ h ↦ h) ?_ (fun t _ ↦ diagonal t)
    · intro t _
      exact @Finset.mem_univ _
        (@Pi.instFintype (Fin d) (fun _ ↦ Fin k) (instDecidableEqFin _) _ _) t
    · intro t _
      exact ⟨t, @Finset.mem_univ _ _ t, rfl⟩
  change (∑ t, q α * (lcoeff O α) (matrix t t)) = _
  rw [← Finset.mul_sum, ← map_sum (lcoeff O α), diagonalSum, sumVariables]
  rfl

variable (σ) [IsDomain O] [CharZero O] [ValuationRing O]

/-- Let k be a prime, non-unit in a valuation domain O of characteristic zero. There are q_γ in O
with multinomial(γ)·q_γ = k^{|σ|f} when deg γ < k^f, and coeff_α(A·x^β)q_α = q_β·coeff_β(Aᵀ·x^α) for
all square matrices A acting by `linSubst`. -/
lemma ClassMean.exists_invariant_diagonal_form (pp : k.Prime) (hp : ¬IsUnit (k : O)) f : ∃ q :
    _ → O, (∀ γ : σ →₀ ℕ, γ.degree < k ^ f → k ^ (Fintype.card σ * f) = γ.multinomial * q γ) ∧ ∀ A α
    β, (linSubst A (monomial β 1)).coeff α * q α = q β * (linSubst Aᵀ (monomial α 1)).coeff β := by
  have M s α (h : s.sum α < k ^ f) : (@multinomial σ s α : O) ∣ k ^ (#s * f) := by
    induction s using cons_induction
    · simp_all only [sum_empty, multinomial_empty, cast_one, card_empty, zero_mul, pow_zero,
        dvd_refl]
    · simp_all only [pow_mul', cons_eq_insert, not_false_eq_true, sum_insert, multinomial_insert,
        cast_mul, card_insert_of_notMem, _root_.pow_succ']
      gcongr
      · grw [← (Nat.choose ..).ordProj_mul_ordCompl_eq_self, cast_mul, cast_pow,
          (notMem_maximalIdeal.1 (Ideal.IsPrime.notMem_of_isCoprime_of_mem
            (coprime_ordCompl pp (choose_ne_zero le_self_add)).cast hp)).mul_right_dvd,
          factorization_choose_le_log, h, log_pow pp.one_lt]
      · lia
  choose q hq using fun γ ↦ iteInduction (M univ γ) fun _ ↦ dvd_zero _
  use (q ·), by grind [multinomial_eq_of_support_subset, degree_eq_sum], fun A α β ↦
    nsmul_right_injective α.degree.factorial_ne_zero
    (by grind [degree_eq_sum, by simpa [fockPairing, jet_eq_sum, prod_fintype, -coe_monomial] using
    (fockPairing_linSubst A (monomial α 1) (monomial β 1)), !congr(($(multinomial_spec ..) : O)),
    (Monomials.isHomogeneous_linSubst _ ⟨α, by aesop⟩).coeff_eq_zero])

private def meanAdmissible (p f : ℕ) (x : Fin k → ℝ) (P : ℝ → Prop) (d : ℕ)
    (κ : Dual O (MvPolynomial (Fin k × Fin k) O)) : Prop :=
  (∀ a ∈ levi W τ, ∀ g, κ (ClassMean.conjSubst ι a g) = κ g) ∧
  (∀ α, weight (x ·.1) α ≠ weight (x ·.2) α → κ (monomial α 1) = 0) ∧
  (∀ α, P (weight (x ·.1) α) → κ (monomial α 1) =
    if degree α < d then p ^ (k ^ 2 * f) • eval (vec 1) (monomial α 1) else 0) ∧
  κ ∈ span O {l ∘ₗ (ClassMean.conjSubst ι u).toLinearMap |
    (u ∈ levi W τ) (l : Dual O _) (_ : ∀ α, ¬P (weight (x ·.1) α) → l (monomial α 1) = 0)}

/-- Let O be a valuation domain of characteristic 0, the prime p a non-unit, W local, D < p^f,
D + k < #residue field of W. For any property P of x-weights, some Levi-conjugation invariant linear
form κ on polynomials in a generic matrix kills monomials with row weight ≠ column weight, sends
monomials with row weight in P to p^{k²f}·(value at 1) (0 in degree > D), and is a combination of
Levi conjugates of forms killing the monomials with row weight outside P.

An approximate projector from averages over generic matrices. -/
lemma ClassMean.exists_mean {p : ℕ} (pp : p.Prime) (hp : ¬IsUnit (p : O)) f (hD : D < p ^ f)
    (hW : D + k < .card (ResidueField W)) (x : _ → ℝ) (P : ℝ → _) : ∃ κ : Dual O _,
  (∀ a ∈ levi W τ, ∀ g, κ (conjSubst ι a g) = κ g) ∧ (∀ α, weight (x ·.1) α ≠ weight (x ·.2) α
  → κ (monomial α 1) = 0) ∧ (∀ α, P (weight (x ·.1) α) → κ (monomial α 1) = if degree α ≤ D then p ^
  (k ^ 2 * f) • eval (vec 1) (monomial α 1) else 0) ∧ κ ∈ span O {l ∘ₗ (conjSubst ι u).toLinearMap |
  (u ∈ levi W τ) (l : Dual O _) (_ : ∀ α, ¬P (weight (x ·.1) α) → l (monomial α 1) = 0)} := by
  let admissible := meanAdmissible τ ι p f x P
  suffices existence : ∀ d : Fin (D + 2), ∃ κ, admissible d κ by
    simpa only [admissible, meanAdmissible, Fin.val_last, le_iff_lt_add_one]
      using existence (Fin.last (D + 1))
  intro d
  induction d using Fin.induction with
  | zero => exact ⟨0, by simp [admissible, meanAdmissible]⟩
  | succ d inductionHypothesis =>
    obtain ⟨κ, invariant, vanishes, u, w⟩ := inductionHypothesis
    simp only [admissible, meanAdmissible, Fin.val_succ] at invariant vanishes u w ⊢
    let Y := of fun i j ↦ C (@ite W (τ i = τ j) _ 1 0) * X (j, i)
    let g := kroneckerPi fun _ : Fin d ↦ Y.map (·.map ι)
    have H m t α w : (g m t).coeff α ≠ 0 → α.weight w = ∑ l, (w (t l, m l) : ℝ) := by
      simp +contextual [g, Y, kroneckerPi, ↓C_mul_X_eq_monomial, weight, eq_comm]
    let S := (Pi.basisFun O (Monomials _ d)).constr O fun γ ↦ g.map (·.coeff γ.val)
    have E (l : Dual ..) : S (l <| monomial · 1) = g.map l := ext fun m t ↦ by
      simp [Matrix.sum_apply, S, mul_comm,
        ← congr(l $(sum_monomials_eq_of_isHomogeneous (by simpa [weight_eq_sum] using H m t · 1)))]
    have hv b : _ = kroneckerPi fun _ ↦ (Y.map (eval b)).map ι :=
      (E (aeval (ι ∘ b)).toLinearMap).trans (ext (by simp [g, kroneckerPi]))
    have L (a : levi W τ) : Y.map (eval (vec a.val)) = a.val :=
      ext (by simp_all [Y, apply_ite, a.property _])
    choose ev he using (mem_range.2 ⟨_, L · ▸ hv _⟩)
    have sp p (hp' : ∀ {c} a, S c = S (ev a) → c ∈ p) := eq_top_of_eval_monomial ι d (Y.det_apply' ▸
      IsHomogeneous.sum _ _ _ fun _ _ ↦ .C_mul
        (.prod _ _ 1 (by solve_by_elim [isHomogeneous_C_mul_X]))
      _) (by simp; lia) (by simpa using L 1 ▸ isUnits_det_units 1) (by simpa using! fun b h ↦ (hp' _
      ((hv b).trans (he ⟨.mk'' _ h, by clear * -; simp_all [Y, levi]⟩).symm)))
    let N := ⨆ t, (toLin'.toLinearMap.flip (Pi.single t (ite (P (∑ l, x (t l))) 1 0)) ∘ₗ S).range
    obtain ⟨m, _, q, hq, hq'⟩ := iSup_le_iff.1 (le_refl N),
      @free_of_flat_of_isLocalRing O N _ _ _ _ _ (Flat.flat_iff_torsion_eq_bot_of_isBezout.2
        (isTorsionFree_iff_torsion_eq_bot.1 inferInstance)),
      exists_invariant_diagonal_form (Fin k × Fin k) pp hp f
    let K := pi fun γ : Monomials _ d ↦ (lcoeff O γ.val).smulRight (q γ.val)
    have hK α : S (K (monomial α 1)) = _ :=
      congr(S $(by simp [K]; lia)).trans (E (q α • lcoeff O α))
    have adj (a : levi W τ) :
        S ∘ₗ K ∘ₗ (conjSubst ι a.val).toLinearMap =
          mulLeftRight O (S (ev a), S (ev a⁻¹)) ∘ₗ S ∘ₗ K := by
      apply linearMap_ext
      intro α
      apply ext_ring
      erw [congrArg S (funext (hq' _ · α)), E ((q α • lcoeff O α) ∘ₗ (linSubst _).toLinearMap)]
      simp only [coe_comp, AlgHom.coe_toLinearMap, ← Matrix.map_map, InvMemClass.coe_inv,
        Function.comp_apply, mulLeftRight_apply, ← map_C_mul_mul_C, ← kroneckerPi_map,
        ← kroneckerPi_mul, g, he, hK]
      congr!
      simp only [kroneckerPi, MonoidWithZeroHom.map_ite_one_zero, map_apply, of_apply,
        map_mul, map_X, linSubst, transpose_apply, kroneckerMap_apply, ← C_mul',
        Fintype.sum_prod_type, Matrix.mul_apply, ← mul_assoc, mul_ite, mul_one,
        mul_zero, univ.sum_mul, ← ext_iff, map_prod, aeval_X, Finset.mul_sum, Y]
      congr! 3
      grind [a.property _, inv_mem a.property _]
    let ρ : _ →ₗ[O] End O N := ⟨⟨(S · |>.toLin'.restrict (id ((sp ((N.compatibleMaps N).comap
      (toLin'.toLinearMap ∘ₗ S)) fun a _ ↦ iSup_le fun v ↦ range_le_iff_comap.2 (sp _ fun b _ ↦
      m v ⟨ev (a * b), by simp [*]⟩)).ge ⟨⟩))), by simp⟩, by simp⟩
    have ρValue (c : Monomials (Fin k × Fin k) d → O) (y : N) :
        (ρ c y).val = S c *ᵥ y.val := rfl
    let b := finBasis O N
    have traceEntries := trace_polynomial_product g
      (fun t ↦ by simp [g, Y, kroneckerPi]) q
    use κ + trace O N ∘ₗ ρ ∘ₗ K, fun a h f ↦ by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, invariant a h f]
      congr 1
      let u : levi W τ := ⟨a, h⟩
      have restrictionProduct : ρ (K ((conjSubst ι a) f)) =
          ρ (ev u) * ρ (K f) * ρ (ev u⁻¹) := by
        ext v i
        change (S (K ((conjSubst ι a) f)) *ᵥ v.val) i =
          (S (ev u) *ᵥ (S (K f) *ᵥ (S (ev u⁻¹) *ᵥ v.val))) i
        rw [mulVec_mulVec, mulVec_mulVec]
        exact congrArg (fun M ↦ (M *ᵥ v.val) i) (DFunLike.congr_fun (adj u) f)
      rw [restrictionProduct, (ρ (ev u)).trace_mul_cycle O]
      congr 1
      ext v i
      change (S (ev u⁻¹) *ᵥ (S (ev u) *ᵥ (S (K f) *ᵥ v.val))) i =
        (S (K f) *ᵥ v.val) i
      have invMatrix : S (ev u⁻¹) * S (ev u) = 1 := by
        rw [he, he, ← kroneckerPi_mul]
        simp only [← Matrix.map_mul, ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel,
          Subgroup.coe_one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _),
          kroneckerPi_one]
      rw [mulVec_mulVec, invMatrix, one_mulVec], fun α h ↦ by simpa [*, ρ] using
      (LinearMap.isNilpotent_trace_of_isNilpotent (End.isNilpotent.restrict _ (.map ⟨2, (sq _).trans
      (ext fun _ _ ↦ sum_eq_zero (by simp; grind))⟩ toLinAlgEquiv'))).eq_zero, fun α h ↦ by
      let A := S (K (monomial α 1))
      have columns (t : Fin (d : ℕ) → Fin k) : A *ᵥ Pi.single t 1 ∈ N :=
        by
          apply m t
          refine ⟨K (monomial α 1), ?_⟩
          change A *ᵥ Pi.single t (if P (∑ l, x (t l)) then 1 else 0) = A *ᵥ Pi.single t 1
          by_cases selected : P (∑ l, x (t l))
          · rw [ite_eq_left selected]
          · have columnZero (s : Fin (d : ℕ) → Fin k) : A s t = 0 := by
              have coeffZero : (g s t).coeff α = 0 := by
                by_contra nonzero
                exact selected ((H s t α (x ·.1) nonzero) ▸ h)
              change S (K (monomial α 1)) s t = 0
              rw [hK]
              simp [coeffZero]
            rw [ite_eq_right selected]
            ext s
            simp [columnZero]
      have columnRange : Set.range A.col ⊆ (N : Set ((Fin (d : ℕ) → Fin k) → O)) := by
        rintro _ ⟨j, rfl⟩
        change A.col j ∈ N
        rw [← Matrix.mulVec_single_one]
        exact columns j
      have mapsTo (v : (Fin (d : ℕ) → Fin k) → O) : toLin' A v ∈ N :=
        ((range_mulVecLin A).trans_le (span_le.2 columnRange)) ⟨v, rfl⟩
      let restricted := codRestrict N (toLin' A) mapsTo
      have traceRestriction : trace O N (ρ (K (monomial α 1))) = trace O _ (toLin' A) :=
        trace_comp_comm' N.subtype restricted
      have traceFull : trace O _ (toLin' A) = Matrix.trace (g.map (q α • lcoeff O α)) := by
        rw [toLin'_apply', Matrix.trace_mulVecLin_eq]
        exact congrArg Matrix.trace (hK α)
      change κ (monomial α 1) + trace O N (ρ (K (monomial α 1))) = _
      rw [u α h, traceRestriction, traceFull, traceEntries α,
        coeff_linearCombination_X_pow_of_fintype]
      let monomialValue : O := α.prod (fun r m ↦ vec (1 : Matrix (Fin k) (Fin k) O) r ^ m)
      have value : (p ^ (k ^ 2 * f) : ℕ) • eval (vec 1) (monomial α 1) =
          (p : O) ^ (k ^ 2 * f) * monomialValue := by
        simp only [eval_monomial, one_mul, monomialValue, nsmul_eq_mul, Nat.cast_pow]
      change ((if degree α < (d : ℕ) then
          (p ^ (k ^ 2 * f) : ℕ) • eval (vec 1) (monomial α 1) else 0) +
        q α * (if degree α = (d : ℕ) then (α.multinomial : O) * monomialValue else 0)) =
        if degree α < (d : ℕ) + 1 then
          (p ^ (k ^ 2 * f) : ℕ) • eval (vec 1) (monomial α 1) else 0
      simp only [value]
      apply add_degree_step
      intro atDegree
      have below : α.degree < p ^ f := by omega
      simpa only [Fintype.card_prod, Fintype.card_fin, pow_two, mul_comm (α.multinomial : O)] using
        (hq α below).symm
    let target : Submodule O (Dual O (MvPolynomial (Fin k × Fin k) O)) :=
      span O {l ∘ₗ (conjSubst ι u).toLinearMap |
        (u ∈ levi W τ) (l : Dual O _) (_ : ∀ α, ¬P (weight (x ·.1) α) → l (monomial α 1) = 0)}
    let coordinate (j : Fin (finrank O N)) := ((ρ ∘ₗ K).flip.compr₂ (b.coord j))
    have diagonalMember (j : Fin (finrank O N)) : coordinate j (b j) ∈ target := by
      have rangeTarget : N ≤ (target.comap (coordinate j)).map N.subtype := by
        apply iSup_le
        intro v
        apply range_le_iff_comap.2
        refine sp _ fun {c} a equals ↦ ?_
        have inverseMatrix : S (ev a) * S (ev a⁻¹) = 1 := by
          rw [he, he, ← kroneckerPi_mul]
          simp only [← Matrix.map_mul, ← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel,
            Subgroup.coe_one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _),
            kroneckerPi_one]
        have adjoint (f : MvPolynomial (Fin k × Fin k) O) :
            S (ev a) * S (K ((conjSubst ι (↑a⁻¹)) f)) = S (K f) * S (ev a) := by
          have entries : S (K (conjSubst ι (↑a⁻¹) f)) = S (ev a⁻¹) * S (K f) * S (ev a) :=
            inv_inv a ▸ DFunLike.congr_fun (adj a⁻¹) f
          rw [entries, ← Matrix.mul_assoc, ← Matrix.mul_assoc, inverseMatrix, Matrix.one_mul]
        let basisVector : (Fin (d : ℕ) → Fin k) → O :=
          Pi.single v (if P (∑ l, x (v l)) then 1 else 0)
        let columnFor (c : Monomials (Fin k × Fin k) d → O) : N :=
          ⟨_, m v ⟨c, rfl⟩⟩
        let columnMap := codRestrict N _ (m v ⟨·, rfl⟩)
        have columnValue c : (columnFor c).val = S c *ᵥ basisVector := rfl
        have columnMap_apply c : columnMap c = columnFor c := rfl
        let form : Dual O (MvPolynomial (Fin k × Fin k) O) :=
          (b.coord j ∘ₗ ρ c) ∘ₗ columnMap ∘ₗ K
        have formZero α (away : ¬P (weight (x ·.1) α)) : form (monomial α 1) = 0 := by
          have columnZero : columnFor (K (monomial α 1)) = 0 := by
            apply Subtype.ext
            rw [columnValue, hK]
            ext i
            by_cases selected : P (∑ l, x (v l))
            · have coeffZero : (g i v).coeff α = 0 := by
                by_contra nonzero
                exact away ((H i v α (x ·.1) nonzero).symm ▸ selected)
              simp [basisVector, selected, coeffZero]
            · simp [basisVector, selected]
          simp only [form, LinearMap.comp_apply, columnMap_apply, columnZero, map_zero]
        refine ⟨columnFor c, subset_span ⟨_, a⁻¹.property, form, formZero, ?_⟩, rfl⟩
        apply LinearMap.ext
        intro f
        simp only [coordinate, form, LinearMap.comp_apply, LinearMap.compr₂_apply,
          LinearMap.flip_apply, AlgHom.toLinearMap_apply]
        apply congrArg (b.coord j)
        apply Subtype.ext
        simp only [columnMap_apply, ρValue, columnValue]
        simpa only [equals, Matrix.mulVec_mulVec] using
          congrArg (fun M ↦ M *ᵥ basisVector) (adjoint f)
      exact (mem_map.1 (rangeTarget (b j).property)).elim fun y ⟨hy, equal⟩ ↦
        (Subtype.ext equal : y = b j) ▸ hy
    have traceSum : trace O N ∘ₗ ρ ∘ₗ K = ∑ j, coordinate j (b j) := by
      exact trace_comp_eq_sum_coords b (ρ ∘ₗ K)
    have traceMember : trace O N ∘ₗ ρ ∘ₗ K ∈ target := by
      rw [traceSum]
      exact sum_mem (fun j _ ↦ diagonalMember j)
    exact add_mem w traceMember

end GRH
