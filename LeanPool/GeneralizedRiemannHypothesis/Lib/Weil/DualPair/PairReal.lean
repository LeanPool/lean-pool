/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.MixedModel.NameModulus
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.CuspForms.Petersson
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.DualPair.PairSplitting

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

Part of: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (known result;
see Lib.Weil.Fock.OscillatorPair).

This file: Real dual pair on Fock space; maximal compact subgroups act by substitution and
character. -/

@[expose] public section

namespace GRH

noncomputable section


section

variable (E : Type) [Field E] [NumberField E] {n n' : Type} [Fintype n] [Fintype n'] (s : n → ℤˣ)
  (s' : n' → ℤˣ) (γ γ' : _ → ℤ) {x : GInf E s} {y : GInf E s'}
open Matrix Kronecker Fintype Finset Space MvPolynomial Heisenberg.IsVacuum AutChar

/-- The Fock space for the signs s′_i s_j of Hom(S,T), repeated at every infinite place. -/
abbrev PairFock := fockSpace (realSigns E (homSigns s s'))

variable {E s s'}

/-- The homomorphism sending real points (x, y) to the action z ↦ y_w z x_w⁻¹ on matrices at
each infinite place w, as one block diagonal unitary matrix. -/
def pairHomInf := blockU.comp (.pi fun w ↦ (pairHom ..).comp ((Pi.evalMonoidHom _ w).prodMap
  (Pi.evalMonoidHom _ w)) : GInf .. × GInf .. →* GInf E (homSigns s s'))

/-- The real Weil representation of the pair with weights γ, γ′: (x, y) acts by ∏_w (det
y_w)^{γ_w} (det x_w)^{−γ′_w} times the Fock operator of z ↦ y z x⁻¹. -/
@[simps! -isSimp apply_apply] def realPairWeil := (⟨⟨fun p ↦ (∏ w, (p.2 w).val.val.det ^ γ w *
  (p.1 w).val.val.det ^ (-γ' w)) • realWeil (pairHomInf p), by simp⟩, by
  simp_intro .. [mul_zpow]; module⟩ : _ →* PairFock E s s' →L[ℂ] PairFock ..)

@[fun_prop] lemma continuous_realPairWeil : Continuous fun q : _ × PairFock E s s' ↦
  realPairWeil γ γ' q.1 q.2 := by
  have : Continuous (@pairHomInf E _ _ _ _ _ _ s
    s') := by
      simp only [pairHomInf, pairHom, MonoidHom.coe_comp, continuous_U_iff_matrix,
        Function.comp_apply, val_blockU_apply_coe, MonoidHom.pi_apply, MonoidHom.coe_prodMap,
        Pi.coe_evalMonoidHom, U.val_kron_apply_coe, Prod.map_snd, Function.eval, Prod.map_fst,
        ← coe_units_inv, ← InvMemClass.coe_inv]
      fun_prop [kroneckerMap]
  simp only [realPairWeil, _root_.zpow_neg, MonoidHom.coe_mk, OneHom.coe_mk, _root_.smul_apply]
  fun_prop (disch := simp)

attribute [simp] principalMinor_of_forall principalMinor_of_forall_not

lemma det_eq_prod_principalMinor {u : USign s} (h : ↑u ∈ blockDiagAlg s) : u.val.val.det = ∏ σ,
  principalMinor u (s · = σ) := by
  simpa using! BlockTriangular.det_fintype (mem_blockDiagAlg.1 h · · ·.ne')

/-- For x, y block diagonal for signs s, s′ of signatures (p,q), (p′,q′): Ω(x,y)v_P = ∏_w (det
y⁺)^{γ−q}(det y⁻)^{γ−p}(det x⁺)^{q′−γ′}(det x⁻)^{p′−γ′} v_Q, Q from P by X_{ab} ↦ ∑
y_{ia}(x⁻¹)_{bj}X_{ij} if s′_a = s_b, else ∑ (y⁻¹)_{ai}x_{jb}X_{ij}. -/
lemma realPairWeil_polyVector (hx : ∀ w, ↑(x w) ∈ blockDiagAlg s) (hy : ∀ w,
  ↑(y w) ∈ blockDiagAlg s') P : realPairWeil γ γ' (x, y) (polyVector _ P) =
  (∏ w, ∏ σ ∈ {1, -1}, principalMinor (y w) (s' · = σ) ^ (γ w - Nat.card {i //
  s i = -σ}) * principalMinor (x w) (s · = σ) ^ (Nat.card {i // s' i = -σ} - γ' w)) •
  polyVector _ (aeval (fun c ↦ ∑ i, ∑ j, ite (s' c.2.1 = s c.2.2) ((y c.1).val.val i c.2.1 *
  (x c.1)⁻¹.val.val c.2.2 j) ((y c.1)⁻¹.val.val c.2.1 i * (x c.1).val.val j c.2.2) • X (c.1, i,
  j)) P) := by
  have e := maxCompactU.coe_inv ⟨pairHomInf (x, y), ?_⟩
  focus
    erw [_root_.smul_apply, weilRep_eq_integral, ← integrated_vacElem (polyVector _ (aeval _ P)),
      smul_smul, congr(_ * $(realMultiplier_blockU _)), ← prod_mul_distrib]
  focus
    congrm (∏ w, ?_) • ∫ _, ?_ • _ ∂_
  focus
    rw [realMultiplier, ← U.principalMinor_coe_inv,
      ← div_eq_of_eq_mul _ (principalMinor_mul (b := y w ⊗ₖ 1) _)]
  pick_goal 4
  focus
    simp only [unitary_smul_eq_mulVec, InvMemClass.coe_inv, coe_units_inv, polyVector_apply,
      realVac, star_mulVec_dotProduct, conjTranspose_conjTranspose, mulVec_mulVec, ite_smul,
      sum_ite_irrel, RingHom.id_apply, e]
    simp only [← e, isUnit_iff_ne_zero, ne_eq, GeneralLinearGroup.det_ne_zero, not_false_eq_true,
      mul_nonsing_inv, one_mulVec, mul_eq_mul_right_iff, Complex.exp_ne_zero, or_false]
    convert! (map_aeval ..).symm
    · rename_i v
      have constants : (eval (holCoord (realSigns E (homSigns s s')) v)).comp
          (algebraMap ℂ (MvPolynomial (NumberField.InfinitePlace E × n' × n) ℂ)) =
          RingHom.id ℂ := by ext <;> simp [algebraMap_eq]
      rw [constants]
      rfl
    nth_rw 1 [holCoord_eq, e]; norm_cast
  · simp only [pairSign, one_mul, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self, pairHomInf, pairHom,
      MonoidHom.coe_comp, Function.comp_apply, val_blockU_apply_coe, MonoidHom.pi_apply,
      MonoidHom.coe_prodMap,
      Pi.coe_evalMonoidHom, Prod.map_apply, Function.eval, U.val_kron_apply_coe,
      conjTranspose_submatrix,
      blockDiagonal_conjTranspose, conjTranspose_kronecker,
      conjTranspose_transpose_eq_transpose_conjTranspose,
      Pi.star_apply, entrywise, submatrix_apply, blockDiagonal_apply, Prod.snd_swap, Prod.fst_swap,
      kroneckerMap_apply,
      conjTranspose_apply, RCLike.star_def, transpose_apply, ite_mul, zero_mul, sum_prod_type,
      sum_ite_irrel,
      sum_const_zero, Finset.sum_ite_eq, mem_univ, ↓reduceIte, star_sum, star_mul',
      RingHomCompTriple.comp_apply,
      RingHom.id_apply, ← map_inv, Prod.inv_mk, Pi.inv_apply, InvMemClass.coe_inv, coe_units_inv,
      inv_inv_of_invertible,
      holCoord_eq, apply_ite, map_sum, smul_eval, eval_X]
    split <;> grind [mul_eq_zero, mem_blockDiagAlg, → blockDiagAlg.inv_mem]
  · simp only [det_eq_prod_principalMinor, UnitsInt.univ, mem_singleton, units_ne_neg_self,
      not_false_eq_true,
      prod_insert, prod_singleton, mul_zpow, _root_.zpow_neg, _root_.mul_inv_rev, pairHom,
      MonoidHom.pi_apply,
      MonoidHom.coe_comp, MonoidHom.coe_prodMap, Pi.coe_evalMonoidHom, Function.comp_apply,
      Prod.map_apply, Function.eval,
      ← map_inv, Prod.inv_mk, U.val_kron_apply_coe, InvMemClass.coe_inv, coe_units_inv,
      inv_inv_of_invertible,
      ← mul_kronecker_mul, isUnit_iff_ne_zero, ne_eq, mul_eq_zero, U.principalMinor_sign_ne_zero,
      or_self,
      nonsing_inv_mul, mul_one, one_kronecker, reindex_apply, Equiv.prodComm_symm,
      Equiv.coe_prodComm, pairSign, one_mul,
      principalMinor_blockDiagonal, principalMinor_transpose,
      ← fun w ↦ prod_fiberwise' s' fun c ↦ principalMinor (x w) (c * s · = -1), prod_const,
      card_univ, neg_mul, neg_inj,
      principalMinor_kronecker_one,
      ← fun w ↦ prod_fiberwise' s fun c ↦ principalMinor (y w) (s' · * c = -1), mul_neg,
      Nat.card_eq_fintype_card, zpow_sub₀, zpow_natCast, prod_mul_distrib, prod_div_distrib,
      neg_neg, hy, hx]
    grind [mul_eq_zero, mem_blockDiagAlg, → blockDiagAlg.inv_mem]
  · simp only [pairSign, one_mul, principalMinor_kronecker_one,
      ← fun w ↦ prod_fiberwise' s fun c ↦ principalMinor (y w) (s' · * c = -1), UnitsInt.univ,
      prod_const, card_univ,
      mem_singleton, units_ne_neg_self, not_false_eq_true, prod_insert, mul_one, prod_singleton,
      mul_neg, neg_inj, ne_eq,
      mul_eq_zero, pow_eq_zero_iff', U.principalMinor_sign_ne_zero, false_and,
      or_self]
  · simp only [pairSign, one_mul, pairHom, MonoidHom.pi_apply, MonoidHom.coe_comp,
      MonoidHom.coe_prodMap,
      Pi.coe_evalMonoidHom, Function.comp_apply, Prod.map_apply, Function.eval, ← map_inv,
      Prod.inv_mk,
      U.val_kron_apply_coe, InvMemClass.coe_inv, coe_units_inv, inv_inv_of_invertible,
      kroneckerMap_apply,
      transpose_apply, mul_eq_zero, Matrix.one_apply, apply_ite, mul_one, mul_zero,
      ite_eq_right_iff, Prod.forall]
    grind [mul_eq_zero, mem_blockDiagAlg, → blockDiagAlg.inv_mem]
  · simp only [pairHomInf, pairHom, MonoidHom.coe_comp, Function.comp_apply, mem_maxCompactU,
      pairSign, one_mul,
      val_blockU_apply_coe, MonoidHom.pi_apply, MonoidHom.coe_prodMap, Pi.coe_evalMonoidHom,
      Prod.map_apply,
      Function.eval, U.val_kron_apply_coe, mem_blockDiagAlg, ne_eq, submatrix_apply,
      blockDiagonal_apply, Prod.snd_swap,
      Prod.fst_swap, kroneckerMap_apply, transpose_apply, ite_eq_right_iff, mul_eq_zero,
      Prod.forall]
    grind [mul_eq_zero, mem_blockDiagAlg, → blockDiagAlg.inv_mem]

end

open Matrix Kronecker Fintype Finset Space MvPolynomial Heisenberg.IsVacuum AutChar

variable {E : Type} [Field E] [CMType E] {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} {γ γ' : _ → ℤ} {x : GInf E s} {y : GInf E s'} [WeilData E] (S : Space E n s)
  (T : Space E n' s') (a b : AutChar E) {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
  {ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}

/-- The theta kernel of the pair S, T with characters a, b: the representation ω_{a,b} on
𝒮(Hom(S,T)) and the theta functional of Hom(S,T), as a `ThetaKernel`. -/
@[simps] abbrev pairThetaKer : ThetaKernel (𝒮 (S.hom T)) S T :=
  ⟨pairWeil S T a b, θ _, by fun_prop, by simp_all [← Prod.mk_mul_mk, pairWeil_of_mem_Gamma]⟩

attribute [local simp] pairWeil omega_integrated G.onHom_eq realPairWeil HasWeight.apply_eq
  pairHomInf MonoidHom.pi

/-- If a has weight γ and b has weight γ' (with tame parts ψ, ψ'), then for real points x, y,
ω_{a,b}(x,y)(v⊗f) = (Ω(x,y)v)⊗f, where Ω is the real Weil representation of the pair for the
weights γ, γ'. -/
lemma pairWeil_integrated [HasWeight a γ ψ] [HasWeight b γ' ψ'] x y v f :
  pairWeil S T a b ((x, 1), y, 1) (integrated _ v f) =
  integrated _ (realPairWeil γ γ' (x, y) v) f := by simp [← Submonoid.one_def]

@[simp] lemma pairWeil_integrated_fin k k' v f : pairWeil S T a b ((1, k), 1, k') (integrated _ v
  f) = integrated _ v (pairWeil S T a b ((1, k), 1, k') f) := by simp [← Pi.one_def]

variable {S T}

lemma pairWeil_integrated_right {f} [ha : HasWeight a γ ψ] h v : pairWeil S T a b (1, h, 1)
  (integrated _ v f) = integrated _ (realPairWeil γ 0 (1, h) v) f := by simp [← Submonoid.one_def]

lemma pairWeil_integrated_all {a b} [HasWeight a γ ψ] [HasWeight b γ' ψ'] x k y k' v f :
  pairWeil S T a b ((x, k), y, k')
  (integrated _ v f) = integrated _ (realPairWeil γ γ' (x, y) v) (pairWeil S T a b (k, k') f) := by
  rw [← pairWeil_integrated_fin, ← pairWeil_integrated S T a b, rep_apply_apply]; simp

end

end GRH
