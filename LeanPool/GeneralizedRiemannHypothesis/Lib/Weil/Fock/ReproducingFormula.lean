/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.Etale.TestRings
public import LeanPool.GeneralizedRiemannHypothesis.Lib.GaloisRep.EvenRank.ThetaLift

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: the basis problem in the stable range, as a reproducing formula. In this unitary
version at a fixed level, pairing with a holomorphic discrete series coefficient is a fixed finite
combination of values of theta lifts to a large definite group. This is deduced from injectivity by
linear duality. Source: S. Böcherer, Über die Fourier-Jacobi-Entwicklung Siegelscher
Eisensteinreihen, Math. Z. 183 (1983); J.-S. Li, Crelle 428 (1992).

Part of: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (known result;
see Lib.Weil.Fock.OscillatorPair).

Part of: Harmonic highest vectors for (U(p,q), U(n)) give holomorphic vectors (known result; see
Lib.Weil.Lift.Staircase).

This file: Reproducing formula by theta lifts to large definite groups; holomorphic determinant
vectors. -/

@[expose] public section

namespace GRH

open MeasureTheory Set Matrix MvPolynomial Finset Submodule NumberField Sum Sgn Heisenberg.IsVacuum
  Fintype ComplexConjugate Space Function Complex
variable {n n'} [Fintype n] [Fintype n'] {s O} (ho :
  @IsPosFirstOrder n s O) {E} [Field E] [CMType E] {p q} [Fintype.{0} p] [Fintype q] {s' : n' → _}
attribute [local simp] Matrix.map AlgHom.map_det vacuumWeight pairSign realConv pairHom pairHomInf
  letterMinor

lemma linSubst_letterMinor {i} {c : p → n} {κ} (hi : ∀ a, s' (i a) = κ) (hc : c.Injective) (h : ∀ k,
  s k = κ ↔ k ∈ range c) (u : GInf E s) τ : linSubst (complexLinearPart (pairHomInf (s' :=
  s') (u⁻¹, 1))) (letterMinor τ i c) = principalMinor (u τ) (s · = κ) • letterMinor τ i c := by
  rw [letterMinor, ← det_transpose, AlgHom.map_det, ← C_mul', principalMinor, ← det_reindex_self
    (.trans (.subtypeEquivRight h) (.symm (.ofInjective c hc))), C.map_det, ← det_mul]
  congr with; simp only [
    linSubst, complexLinearPart, posProj, pairSign, one_mul, mul_eq_one_iff_eq_inv',
    Int.units_inv_eq_self, pairHomInf, pairHom, MonoidHom.coe_comp, Function.comp_apply,
    val_blockU_apply_coe, MonoidHom.pi_apply, MonoidHom.coe_prodMap, Pi.coe_evalMonoidHom,
    Prod.map_apply, Function.eval, Pi.inv_apply, Pi.one_apply, U.val_kron_apply_coe,
    OneMemClass.coe_one, Units.val_one, one_classical, InvMemClass.coe_inv, coe_units_inv,
    inv_inv_of_invertible, Pi.neg_apply, conjTranspose_submatrix, blockDiagonal_conjTranspose,
    transpose_submatrix, blockDiagonal_transpose, Matrix.add_apply, mul_diagonal, diagonal_mul,
    submatrix_apply, blockDiagonal_apply, Prod.snd_swap, Prod.fst_swap, kroneckerMap_apply,
    Matrix.one_apply, transpose_apply, ite_mul, zero_mul, mul_ite, mul_zero, mul_one,
    conjTranspose_apply, RCLike.star_def, sum_prod_type, transpose_of,
    AlgHom.mapMatrix_apply, Matrix.map, of_apply, aeval_X, Set.mem_range,
    exists_apply_eq_apply, (h _).2, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul,
    FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    reindex_apply, Equiv.symm_trans, Equiv.symm_symm, Equiv.coe_trans, RingHom.mapMatrix_apply,
    Equiv.ofInjective_apply, @Matrix.mul_apply p, coeff_C_mul]
  rw [sum_of_injective c] <;> aesop

lemma realInner_realPairWeil_eq_holMinorsPi (s : n → _) (s' : n' → _) P (hP :
  P ∈ supported ℂ {p | realSigns E (homSigns s s') p = 1}) {ν c : _ → ℕ} γ e (h : ∀ u : GInf E s,
  linSubst (complexLinearPart (pairHomInf (s' := s') (u⁻¹, 1))) P =
  (∏ w, principalMinor (u w) (s · = 1) ^ ν w * principalMinor (u w) (s · = -1) ^ c w) • P) u :
  let v w i := ite (s i = 1) (-ν w : ℤ) ↑(card n' - negCount s') - c w - e w
  let k w i : ℤ := ite (s i = 1) (-(c w + negCount s')) 0
  let C u y := realInner P (realPairWeil (s' := s') γ e (u, y) P)
  C u 1 = C 1 1 * holMinorsPi s v u * conj (holMinorsPi s k u) := by
  simp only [
    realPairWeil, _root_.zpow_neg, prod_mul_distrib, prod_inv_distrib, pairHomInf, pairHom,
    MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, Pi.one_apply,
    OneMemClass.coe_one, Units.val_one, one_classical, det_one, _root_.one_zpow, prod_const_one,
    one_mul, _root_.smul_apply, map_smul, smul_eq_mul, Prod.mk_one_one, map_one, one_apply_eq_self,
    holMinorsPi, negCount, ← card_subtype_compl, Int.units_ne_iff_eq_neg, neg_neg, ite_sub,
    neg_add_rev, map_prod]
  rw [← fockMatrixCoeff, fockMatrixCoeff_eq_realInner (d := const _ 0),
    ← congrArg (linSubst _) ((inv_smul_eq_iff₀ _).2 (h u⁻¹))]
  any_goals grind [_root_.GRH.pderiv_comm,
    pderiv_eq_zero_of_notMem_vars ∘ Set.notMem_subset (MvPolynomial.mem_supported.1 hP)]
  all_goals simp [← linSubst_mul, ← U.principalMinor_coe_inv, ← inv_eq_conj, holMinors_ite_sign,
    one_kronecker, jacobi_complementary_minor, ← fun w ↦ prod_fiberwise' s' fun σ ↦
    principalMinor (u w) (σ * s · = 1) / (u w).val.val.det, zpow_add₀, field,
    zpow_sub₀, div_pow, prod_ne_zero_iff, neg_eq_iff_eq_neg]

/-- For signature (p,q) and a definite second space of rank n′, the product over places of the
d-th power of a p×p minor in the positive columns is nonzero, and its Fock vector is
holomorphic of weight −d on positive, n′ on negative indices. -/
lemma prod_letterMinor_mem_holomorphicData {O} (ho : @IsPosFirstOrder (p ⊕ q) (1 ⊕ᵥ -1) O) (i :
  p ↪ n') d γ : let Q := ∏ w, ∏ _ : Fin d, letterMinor w i inl
  Q ≠ 0 ∧ polyVector _ Q ∈ holomorphicData (E := E) (1 ⊕ᵥ -1) 1 O (fun _ ↦ -d ⊕ᵥ card n') γ 0 := by
  apply prod_mem_holomorphicData ho (by tauto) fun w ↦
    IsLayering.joint_highest_prod_det (l := 0) ⟨const _ i.inj', ?_, ?_, by tauto⟩
    ⟨const (Fin d) inl_injective, ?_, ?_, ?_⟩ rfl <;> simp [filter_eq']

lemma realPairWeil_mem_span_pairedDetProd i {Y : Matrix n' n' E} (hY : IsUnit Y) d γ y :
  realPairWeil (s := 1 ⊕ᵥ -1) (s' := 1) γ 0 (1, y) (polyVector _ (∏ w, ∏ _ : Fin d,
  letterMinor w i (@inl p q))) ∈ span ℂ (.range fun I : _ → Fin d → _ ↦
  polyVector _ (pairedDetProd (X ⟨·, ·, inl ·⟩) fun w k ↦ (Y.map (Φ w)).submatrix (I w k) id)) := by
  choose M e using fun w ↦ (hY.map (Φ w).mapMatrix).unit.mulRight.surjective (y w).val.valᵀ
  rw [realPairWeil_polyVector]
  · simp_rw [map_prod]
    rw [prod_congr _ _ fun w ↦
      prod_congr _ _ fun _ ↦ .trans ?_ ((detRowAlternating.restrictScalars ℂ).map_sum fun a c ↦
      M w (i a) c • fun b ↦ ∑ k, C (Φ w (Y c k)) * X (w, k, inl b))]
    · simp_rw [MultilinearMap.map_smul_univ, Fintype.prod_sum, prod_smul]
      aesop (add safe sum_mem)
    · simp only [
        RingHom.mapMatrix_apply, Matrix.map, Units.mulRight_apply, IsUnit.unit_spec, ← ext_iff,
        transpose_apply, Pi.one_apply, inv_one, OneMemClass.coe_one, Units.val_one,
        Matrix.one_apply,
        mul_ite, mul_one, mul_zero, InvMemClass.coe_inv, coe_units_inv, ite_smul, zero_smul,
        sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq',
        letterMinor, AlgHom.map_det, AlgHom.mapMatrix_apply, of_apply,
        aeval_X,
        elim_inl, MultilinearMap.coe_restrictScalars, AlternatingMap.coe_multilinearMap] at *
      congr with
      first
      | (solve | simp [← e, C_mul', smul_sum])
      | simp only [← e, C_mul', smul_sum, of_apply, AddMonoidAlgebra.coeff_sum,
          AddMonoidAlgebra.coeff_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        rw [sum_comm]
        simp only [Matrix.mul_apply, of_apply, Finset.sum_mul, mul_assoc]
  all_goals simp

include ho

/-- Let the orders o, O be those of an injective parameter l, and κ have no column longer than
the number of signs c. The highest vector of weight κ, in the letters of sign c, is a
nonzero polynomial, holomorphic of weight `staircaseWeight`.

Known result: Harmonic highest vectors for (U(p,q), U(n)) give holomorphic vectors. -/
lemma letterPoly_highestVector_holomorphic {o} {l : n → ℤ} (hl : ∀ a b, s a = s b → O a < O b →
  l a < l b) (hi : (-l).Injective) (hO : ∀ a, o a = #{b | s b = s a ∧ s a * l a < s a * l b}) c {κ γ
  w} (hκ : ∀ τ i, card {a // s a = c} < i → κ τ i = 0) : let Q := letterPoly s o c κ (highestVector
    κ fun _ ↦ (equivFin n' ·)); Q ≠ 0 ∧ polyVector _ Q ∈ holomorphicData (E := E) s 1 O (fun τ ↦
    staircaseWeight n' s o (Pi.single c (κ τ)) (-w τ)) γ w := by
  apply prod_mem_holomorphicData ho (fun _ ↦ hl) (fun τ ↦ staircase_harmonic_highest (l' :=
    (c * equivFin n' ·)) hi ?_ hO _ (by aesop) ?_ (by tauto)) <;> fin_cases c <;> simp [letterPoly,
    highestVector, weylKernel, highestPoly, tableauPoly, minor, _root_.GRH.permArray, fockLetters,
    ite_and, sum_filter, rowSubst, apply_ite, Fin.val_inj, decrPosition, Injective]

/-- Reproducing formula. Let 2n < n′, 𝔪 = (N) ≠ (1), c, b unramified, Q₀ ≠ 0 holomorphic of
dominant weight u, m = `holMinorsPi` s u integrable, Q spanning the U(n′)(ℝ)-translates of Q₀
at each class. For each x, ψ ↦ ∫ψ(xh)m(h)dh on rapid level-N ψ combines the pairings with
θ^{S,I_{n′}}_{c,b}[1_e,Q] linearly.

Known result: Basis problem in the stable range, as a reproducing formula. -/
lemma reproducing_formula_modKernel [WeilData E] {𝔪 N} [Fact (N ≠ 0)] (hN : 𝔪.ideal =
  .span {N}) (h𝔪 : Nonempty 𝔪.places) (S : Space E n s) {c b γ' γ u} (hc : c.HasWeight γ' 1) (hb :
  b.HasWeight γ 1) (hd : ∀ w, IsKDominant s O (u w)) (hi : Integrable (holMinorsPi s u)) (hn : 2 *
  card n < card n') (e : n ↪ n') {Q₀} (hQ : Q₀ ≠ 0 ∧ polyVector _ Q₀ ∈ holomorphicData s 1 O u γ' γ)
  {ι} [Fintype ι] (Q : StdClasses (principalLevel _ N) → ι → _) (hs : ∀ p y, realPairWeil (s :=
  s) (s' := 1) γ' 0 (1, y) (polyVector _ Q₀) ∈ span ℂ (.range (polyVector _ <| Q p ·))) x :
  ∃ a : _ × ι → ℂ, ∀ ψ ∈ rapidOfLevel S N, ∫ h, ψ (x * (h, 1)) * holMinorsPi s u h = ∑ i, a i * ∫ g,
  ψ g * modKernelI S c b 𝔪 (Pi.single (inclMatrix _ e) 1) (Q i.1 i.2) g i.1.out ∂S.quotMeasure := by
  let T := stdSpace E n'
  refine ((mem_span_range_iff_exists_fun _).1 (mem_span_of_iInf_ker_le_ker (L := fun i ↦ .proj
    (1, i.1.out) ∘ₗ (pairThetaKer S T ..).liftBilin _ ∘ₗ inclusion (p := rapidOfLevel S N)
    inf_le_left) (K := ⟨⟨(realConv (holMinorsPi s u) ·.val x), ?_⟩,
        ?_⟩) fun ψ hψ ↦ ?_)).imp fun a e ψ
    l ↦ by simpa [mul_comm (ψ _)] using! congr($e.symm ⟨ψ, l⟩)
  rotate_left 2
  · have' convolutionZero := congrFun (realConv_eq_zero_of_lift_eq_zero
      (isSharp_modDatum T b _ (inclMatrix _ e)ᵀ ..) _
      (forall_mem_image.2 (congrFun <| ψ.property.2 ⟨·, (𝔪.mem_principalLevel_iff hN _).2 ·⟩))
      ψ.property.1
      _ (by
      ext y; choose p g w _ using
        exists_eq_map_mul_rep_mul T.embFin (principalLevel _ N) (·.out_eq) y.2
      rw [show y = T.ratEmbed g * ↑p.out * ↑w * ((T.ratEmbed g⁻¹ * y).1, 1) by aesop,
        lift_mul_right,
        lift_mul_right, ThetaKernel.fixesLeft_lift _ _ ⟨g, rfl⟩, pairWeil_integrated_right c,
        (by simpa [hc.apply_det_eq_one w.property.1, modDatum,
        (𝔪.mem_principalLevel_iff hN _).1] using
        (pairWeil_modDatum_Kf S T c b 𝔪 1 ⟨_, w.property.1⟩) :)]
      exact mem_span.1 (hs p _) (.proj _ ∘ₗ (pairThetaKer ..).liftBilin.flip _ ∘ₗ
        ((integrated _).flip _).toLinearMap).ker (by aesop)) γ' _) x
    all_goals try revert convolutionZero
    all_goals simp [*, (hQ.2 (realInner Q₀)).eq_holMinorsPi_mul ho hd (by
      rw [conj_modelInner, ← modelInner_weilRep (realAction _) <| pairHomInf ⟨·, 1⟩]
      simp [realPairWeil, rep_apply_apply, ← map_mul, inv_eq_conj]), hi.mul_const, mul_assoc,
      eq_zero_of_modelInner_self.mt, mul_left_comm (holMinorsPi ..)]
  all_goals simp [*, mul_add, mul_left_comm (holMinorsPi ..), integral_add,
    fun ψ : rapidOfLevel S N ↦
      IsBoundedMeasurable.integrable_mul_comp (.of ψ.property.1.2.bounded ψ.property.1.1.continuous)
          hi (x * ⟨·, 1⟩)]

end GRH
