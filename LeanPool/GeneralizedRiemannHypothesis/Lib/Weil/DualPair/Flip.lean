/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.DualPair.PairSumNegation

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

This file: Adjoint map exchanges the two groups of a dual pair, up to a phase. -/

@[expose] public section

namespace GRH

open Matrix Fintype G Int stdLattice MvPolynomial NumberField Sgn _root_.GRH.Std WeilData

attribute [-simp] matToVec_smul

variable {E : Type} [Field E] [CMType E] [WeilData E] {n a : Type}
  [Fintype n] [Fintype a] {s t t'} {c : (Ô E)ˣ} (hc : star c.val.val * c = -1) (ht : t' = -t)
  (V : Space E a t) (W : Space E n s)

/-- For a sign t and a unit c of Ô, the idele with component t at every infinite place and
finite part cα/αBar. -/
@[simps! -isSimp val] noncomputable def flipIdele (c : (Ô E)ˣ) (t : ℤˣ) :
    (𝔸 E)ˣ := MulEquiv.prodUnits.symm (t.map (castRingHom _).toMonoidHom, c.map (Ô E).subtype * α *
        star α⁻¹)

attribute [local simp] sum_prod_type Matrix.mul_assoc starCoordEquiv
  pairSign realVac val_flipIdele pairWeil

include hc ht in
/-- For a unit c of Ô with cBarc = −1 and signs t′ = −t, the change of coordinates x ↦ (1, cα/αBar)
ε_s x* ε_t from signs t′_i s_j to signs s_j t_i. -/
noncomputable def flipCoords : _root_.GRH.Std E (.id ℂ) (homSigns t s) (homSigns s t') := by
  use starCoordEquiv (.prodComm ..) (flipIdele c ∘ homSigns t s),
    starCoordEquiv (.prodCongr 1 (.prodComm ..)) (.map (castRingHom ℂ) <| homSigns t s ·.2),
    starCoordEquiv (.prodComm ..) fun _ ↦ c.map (Ô E).subtype
  on_goal 6 => intro; erw [Submodule.smul_mem_iff' _ c]
  · simp_all only [mul_comm, _root_.funext_iff, Pi.neg_apply, starCoordEquiv, Function.comp_apply,
      pairSign, mul_one, val_flipIdele, Units.val_mul, Equiv.prodComm_apply, star_mul',
      Equiv.prodComm_symm, Equiv.coe_prodComm, realHeis, signMatrix, dotProduct, Pi.star_apply,
      RCLike.star_def, adelicSum, Prod.fst_mul, Pi.mul_apply, Prod.snd_mul,
      ContinuousAddEquiv.coe_mk, AddEquiv.coe_mk, Equiv.coe_fn_mk, ← mul_assoc, map_mul,
      Units.coe_map, MonoidHom.coe_ofClass, eq_intCast, ← cast_mul, Equiv.prodCongr_apply,
      Equiv.Perm.coe_one, _root_.mul_inv_rev, Units.val_inv_eq_inv_val, star_inv₀, star_intCast,
      Equiv.prodCongr_symm, Subring.subtype_apply, Units.coe_map_inv, Prod.map_apply, id_eq,
      Prod.ext_iff, Prod.fst_star, Pi.intCast_apply, val_scaleIdele_fst, Complex.conj_ofReal,
      implies_true, Prod.snd_star, val_scaleIdele_snd, true_and, Prod.forall, Prod.swap_prod_mk,
      forall_const]
    grind [star_mul', star_one, α.mul_inv, star_star, star_mem_Ô]
  · simp_all only [mul_comm, _root_.funext_iff, Pi.neg_apply, realHeis, dotProduct, Pi.star_apply,
      RCLike.star_def, signMatrix, pairSign, mul_one, Units.val_mul, mulVec_diagonal,
      sum_prod_type, starCoordEquiv, map_mul, Units.coe_map, MonoidHom.coe_ofClass, eq_intCast, ←
      cast_mul, Equiv.prodCongr_apply, Equiv.Perm.coe_one, Equiv.coe_prodComm, _root_.mul_inv_rev,
      Units.val_inv_eq_inv_val, ← mul_assoc, star_mul', star_inv₀, star_intCast,
      Equiv.prodCongr_symm, Equiv.prodComm_symm, ContinuousAddEquiv.coe_mk, AddEquiv.coe_mk,
      Equiv.coe_fn_mk, Prod.map_apply, id_eq, Prod.swap_prod_mk, units_coe_mul_self, cast_one,
      one_mul, map_intCast, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_neg, Units.val_neg,
      cast_neg, neg_mul, Finset.sum_neg_distrib, Finset.sum_comm (γ := a), sub_neg_eq_add]
    grind [star_mul', star_one, α.mul_inv, star_star, star_mem_Ô]
  · simp_all only [mul_comm, _root_.funext_iff, Pi.neg_apply, realVac, dotProduct, starCoordEquiv,
      pairSign, mul_one, map_mul, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, eq_intCast,
      ← cast_mul, Equiv.prodCongr_apply, Equiv.Perm.coe_one, Equiv.coe_prodComm, RCLike.star_def,
      _root_.mul_inv_rev, Units.val_inv_eq_inv_val, ← mul_assoc, star_mul', star_inv₀,
      star_intCast, Equiv.prodCongr_symm, Equiv.prodComm_symm, ContinuousAddEquiv.coe_mk,
      AddEquiv.coe_mk, Equiv.coe_fn_mk, Pi.star_apply, RingHomCompTriple.comp_apply,
      RingHom.id_apply, units_coe_mul_self, cast_one, one_mul, sum_prod_type, Prod.map_apply,
      id_eq, Prod.swap_prod_mk, Finset.sum_comm (γ := a), implies_true]
  · simp_all only [mul_comm, _root_.funext_iff, Pi.neg_apply, dotProduct, starCoordEquiv,
      Units.coe_map, MonoidHom.coe_ofClass, Subring.subtype_apply, Equiv.prodComm_apply,
      Units.coe_map_inv, star_mul', Equiv.prodComm_symm, Equiv.coe_prodComm,
      ContinuousAddEquiv.coe_mk, AddEquiv.coe_mk, Equiv.coe_fn_mk, Pi.star_apply, star_star, ←
      mul_assoc, mul_right_comm _ _ (star c.val.val), neg_mul, one_mul, Finset.sum_neg_distrib,
      sum_prod_type, Prod.swap_prod_mk, mul_neg, ← psi₀_star, star_sum, RingHom.id_apply,
      Finset.sum_comm (γ := a)]
    grind [star_mul', star_one, α.mul_inv, star_star, star_mem_Ô]
  · simp_all only [mul_comm, _root_.funext_iff, Pi.neg_apply, dotProduct, starCoordEquiv,
      Units.coe_map, MonoidHom.coe_ofClass, Subring.subtype_apply, Equiv.prodComm_apply,
      Units.coe_map_inv, star_mul', Equiv.prodComm_symm, Equiv.coe_prodComm,
      ContinuousAddEquiv.coe_mk, AddEquiv.coe_mk, Equiv.coe_fn_mk, Pi.star_apply, star_star, ←
      mul_assoc, mul_right_comm _ _ (star c.val.val), neg_mul, one_mul, Finset.sum_neg_distrib,
      sum_prod_type, Prod.swap_prod_mk, mul_neg, Finset.sum_comm (γ := a), implies_true]
  · simp_all only [mul_comm, _root_.funext_iff, Pi.neg_apply, intVectors, Prod.forall,
      Equiv.prodComm_apply, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, Prod.swap_prod_mk, stdLattice, AddSubgroup.mem_mk]
    grind [star_mul',
      star_one, α.mul_inv, star_star, star_mem_Ô]

attribute [local simp] _root_.funext_iff

/-- Let c be a unit of Ô with cBarc = −1 and t' = −t. The change of coordinates `flipCoords` sends
an adelic matrix x to u·ε_s x* ε_t, with ε_s, ε_t the standard forms and u the idele (1,
cα/αBar), 1 at infinity. -/
lemma flipCoords_apply x : (flipCoords (s := s) hc ht).φ x =
    matToVec ((flipIdele c 1).val • (stdForm
  E s * (vecToMat x)ᴴ * stdForm E t)) := by
  simp [flipCoords, stdForm, matToVec, vecToMat, field, Prod.ext_iff, mul_assoc,
    mul_left_comm, mul_comm]

/-- Let c ∈ Ô^× have cBarc = −1, V′ have signs opposite to V, and φ be the adjoint `flipCoords`.
Then (ω(g,h)f)^φ = υ(det g)^{rk W} υ(det h)^{−rk V} ω(h,g)f^φ, for the Weil representations
of Hom(V,W) and Hom(W,V′). -/
lemma flipCoords_map_omega {V'} g h f : (flipCoords hc rfl).map ((V.hom W).ω (onHom (g, h)) f) =
  pairChar (upsilonU1 ^ card n)
  (upsilonU1 ^ card a) (h, g) • (W.hom V').ω (onHom (h, .neg g)) ((flipCoords hc rfl).map f) := by
  apply ω_map
  all_goals try solve | simp [↓onHom_mulVec, flipCoords_apply, mat_inv]
  simp only [RingHom.id_apply, pairChar_apply, SubmonoidClass.coe_pow,
    _root_.pow_apply, Circle.coe_pow]
  convert weilMultiplier_neg _ (onHom (g, h))⁻¹.mat_neg <;>
    try solve | simp [← adelicAction_Δ, det_onHom]
  rw [weilMultiplier, finMultiplier, ((saturatingElem _).property.map_of_le_comap
    (reindexRingEquiv _ (.prodComm ..)).toRingHom (by tauto)).glMultiplier_transpose]
  focus
    congr 2 with
    focus
      rw [realMultiplier, ← principalMinor_submatrix (.prodComm ..), ← principalMinor_transpose]
      congr
  any_goals (try ext); apply_rules [mul_comm, det_reindex_self]
  simp [mul_comm]

/-- The opposite space of V = (J, x): matrix −J, opposite signs, point x scaled by the idele (1,
cBarαBar/α), c the fixed finite idele with cBarc = −1. -/
@[simps -isSimp] noncomputable def flipSpace : Space E _ (-t) := ⟨-V.J, .scalar _
  (star (flipIdele Weil.normNegOne 1)) * V.x, by
  have norm : (Weil.normNegOne (E := E) : Ô E).val *
      star (Weil.normNegOne (E := E) : Ô E).val = -1 :=
    (mul_comm ..).trans star_normNegOne_mul_self
  simp [Matrix.map_neg, V.gram_point, stdForm, ← smul_eq_diagonal_mul, ← diagonal_smul,
    Prod.ext_iff, star_one, star_star, mul_assoc, mul_left_comm, mul_comm,
    ← star_mul', α.mul_inv, norm]⟩

/-- Let V' have signs opposite to V and x_{V'} l = (1, conj(cα/αBar))·x_V. For each b some z of
modulus one has θ^{W,V'}_{b⁻¹υ^{rk W}, a'⁻¹υ^{rk V}}(f^φ)(h, lg) = z θ^{V,W}_{a',b}(f)(g,h)
for all a', f, g, h, φ being `flipCoords`. -/
lemma exists_pairTheta_flip V' (l : G E t') (hl : V'.x.val * l.mat = star (flipIdele c 1).val • V.x)
    b :
  ∃ z, ‖z‖ = 1 ∧ ∀ a' f g h g', g'.mat = l.mat * g.mat → pairTheta W V' (b⁻¹ * upsilonU1 ^ card n)
  (a'⁻¹ * upsilonU1 ^ card a) ((flipCoords hc ht).map f) (h, g') =
  z * pairTheta V W a' b f (g, h) :=
  have ⟨z, k, H⟩ := (flipCoords hc ht).exists_theta_omega_map (V.hom W) (W.hom V') (onHom (1, l))
    fun _ ↦ W.mem_ratVectors_hom.2 ∘ .imp' (V.J⁻¹ * ·ᴴ * W.J)
    (by simp_all [← conjTranspose_map_toAdele, V.map_J_inv, W.map_J, flipCoords_apply,
    ← V'.x.val.mul_assoc, conjTranspose_nonsing_inv, ↓onHom_mulVec]) ∘ V.mem_ratVectors_hom.1
  ⟨(b⁻¹ * upsilonU1 ^ card n).val l.det / z, by simpa, by
    cases ht; intros; have : z ≠ 0 := by grind [norm_zero]
    simp [ext_mat (g' := l * .neg _) (by simpa), *, pairTheta, field, flipCoords_map_omega,
    rep_apply_apply, ← onHom.map_mul, mul_pow]⟩

/-- The ℂ-algebra map on polynomials sending the variable X_(τ,i,j) to −s_i t_j X_(τ,j,i):
transposition with signs. -/
noncomputable def flipPoly t s := aeval (R := ℂ) fun p :
    InfinitePlace E × n × a ↦ (homSigns (-t) s p.2 : ℂ) • X (R := ℂ) (p.1, p.2.swap)

lemma realMap_flipCoords_polyVector P : (flipCoords (s := s) hc ht).realMap (polyVector _ P) =
  polyVector _ (flipPoly t' s P) := by
  ext; simp [realMap, ← aeval_eq_eval, comp_aeval_apply, ↓vac_realEquiv, flipPoly]
  congr; aesop (add simp [holCoord_eq, flipCoords, mul_comm])

end GRH
