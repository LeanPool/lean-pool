/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import LeanPool.GeneralizedRiemannHypothesis.Lib.LocalGL.Shintani.LabelCharacters

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
Lib.LocalGL.Green.LabelDegree).

This file: Twisting a Green character by a determinant character scales the label's roots. Label
idempotents are orthogonal projections; they kill twisted sums over hyperplane-fixing elements. -/

@[expose] public section

namespace GRH

open Nat Finite Function Hall Matrix Polynomial Finset

/-- For nonzero a in k, the multiplicative bijection of k[X] to itself scaling the roots of a
polynomial by a, with inverse scaling by a⁻¹. -/
noncomputable def scaleRootsEquiv {k} [Field k] (a : kˣ) : k[X] ≃* k[X] := by
  use! (·.scaleRoots a), (·.scaleRoots a⁻¹) <;>
    simp_intro _ [← scaleRoots_mul, mul_scaleRoots_of_noZeroDivisors]

variable {k K : Type _} {r : ℕ} [Field k] [Finite k] [Field K] {c : k[X]}

omit [Finite k] in
lemma IsLabel.scaleRoots (a : kˣ) (hc : IsLabel r c) :
    IsLabel r (c.scaleRoots a) := by
  simp_all only [IsLabel, Monic, ne_eq, leadingCoeff_scaleRoots, natDegree_scaleRoots,
    coeff_scaleRoots, tsub_zero, _root_.mul_eq_zero, pow_eq_zero_iff', Units.ne_zero,
    false_and, or_self, not_false_eq_true, and_self, and_true, true_and]
  exact (reindex_equiv _).1.2 fun x h ↦
    (hc.2.1 x ((map_dvd_iff (scaleRootsEquiv a)).1 (by simpa))).map _

/-- Let q = |k| ≡ 1 mod 9, r = 3^{e+1}, ξ a primitive (q^r − 1)-th root of unity and l prime.
Then ξ^{l^a} has r distinct conjugates: its q^i-th powers, 0 ≤ i < r, are distinct. -/
lemma frobenius_conj_pow_injOn {ξ : K} {e l} a (h3 : 9 ∣ .card k - 1) (h :
  IsPrimitiveRoot ξ (.card k ^ 3 ^ (e +
  1) - 1)) (hl : Nat.Prime l) : (Set.Iio (3 ^ (e + 1))).InjOn ((ξ ^ l ^ a) ^ .card k ^ ·) := by
  obtain ⟨o, u, s, hy⟩ := @one_lt_card k _ _, h.pow_eq_one,
      h3.trans (sub_one_dvd_pow_sub_one _ (3 ^ e))
  convert @minimalPeriod_eq_prime_pow _ (· ^ Nat.card k) (ξ ^ l ^ a) 3 e _ ?_ ?_ ▸
    iterate_injOn_Iio_minimalPeriod <;>
    simp_all only [pow_succ, succ_le_iff, ne_eq, _root_.mul_eq_zero,
      OfNat.ofNat_ne_zero, false_and, or_self, not_false_eq_true, Nat.one_lt_pow_iff,
      pow_pred_eq_one_iff, Nat.card_pos, pow_pos, tsub_eq_iff_eq_add_of_le, IsPeriodicPt,
      IsFixedPt, pow_iterate, pow_right_comm ξ (l ^ a), mul_pow, pow_eq_zero_iff',
      not_and, Decidable.not_not, mul_eq_right₀]
  exact ((dvd_prime_pow hl).1 ∘ (h.pow (b := s * (81 * s + 27) + 3) (by simpa)
    (by rw [pow_mul, hy]; lia)).dvd_of_pow_eq_one _).mt (by
      rintro ⟨n, _, D⟩
      have positive : s ≠ 0 := by
        rintro rfl
        exact (_root_.one_lt_pow o (pow_ne_zero e three_ne_zero)).ne' (by simpa using hy)
      have divides : 3 ∣ l ^ n := D ▸ ⟨s * (27 * s + 9) + 1, by ring⟩
      obtain rfl : 3 = l := ((dvd_prime hl).1 (prime_three.dvd_of_dvd_pow divides)).resolve_left
        (by decide)
      have factor : s * (81 * s + 27) = 9 * (s * (9 * s + 3)) := by ring
      rcases n with _ | _ | n
      · rw [pow_zero] at D; lia
      · exact positive (by simpa using D)
      · rw [pow_succ, pow_succ] at D; lia)

private lemma thetaChar_scale [Algebra k K] {T} {P : k[X]} {y z : K}
    (a : kˣ) (hp : Irreducible P) (hp₀ : P.coeff 0 ≠ 0) (hy : P.aeval y = 0)
    (hz : z ^ Nat.card k ^ P.natDegree = z) :
    thetaChar T (Nat.card k) (algebraMap k K a)
        ((Multiset.range P.natDegree).map (z ^ Nat.card k ^ ·)).prod *
      thetaChar T (Nat.card k ^ P.natDegree) y z =
    thetaChar T (Nat.card k ^ P.natDegree) (algebraMap k K a * y) z := by
  by_cases hz₀ : z = 0
  · simp [hz₀, MulChar.map_zero]
  obtain ⟨hy₁, hcard⟩ := root_pow_card_pow_pred_eq_one hp hp₀ hy
  have hz₁ := (pow_pred_eq_one_iff hcard).2 ⟨hz₀, hz⟩
  have ha : (algebraMap k K a : K) ^ (Nat.card k ^ P.natDegree - 1) = 1 := by
    apply (pow_pred_eq_one_iff hcard).2
    refine ⟨(map_ne_zero_iff _ (algebraMap k K).injective).2 a.ne_zero, ?_⟩
    exact (root_pow_card_pow_eq_self_iff (irreducible_X_sub_C (a : k)) (by simp)).2 (by simp)
  have normCharacter := thetaChar_eq_apply_norm_pow T Finite.one_lt_card
    (algebraMap_pow_card_pred_eq_one (K := K) a) hcard rfl (pow_one (algebraMap k K a)) hz₁
  have product : ((Multiset.range P.natDegree).map (z ^ Nat.card k ^ ·)).prod =
      z ^ ∑ i ∈ Finset.range P.natDegree, Nat.card k ^ i := by
    rw [← Finset.range_val, ← Finset.prod_pow_eq_pow_sum]
    rfl
  rw [product, ← pow_one (thetaChar T (Nat.card k) (algebraMap k K a) _), ← normCharacter,
    thetaChar_mul T hcard ha hy₁ hz₁]

/-- For T injective, a label c (of any degree r, not tied to n) and a multiplicative character χ of
k, Ξ_c(g)·χ(det g) = Ξ_{c'}(g) on GL_n(k), where the roots of c' are x_χ times those of c. -/
lemma labelChar_mul_det [Algebra k K] {n} [Fintype n] {T} [IsFaithfulMulChar K T] (hc :
  IsLabel r c) χ (g : GL n k) :
  (labelChar T c).evalGL g * χ g.val.det = (labelChar T (c.scaleRoots (charName T χ))).evalGL
      g := by
  -- `θ` extends `χ` to `K` (`thetaChar_charName`), so `χ (det g)` is the value `w` of `θ` at the
  -- product of the eigenvalues of `g` in `K`. It is multiplicative in stable subspace and quotient,
  -- so by induction on `c` it is enough to twist each factor `labelChar T P`.
  let a : kˣ := charName T χ
  let θ : MulChar K ℂ := thetaChar T (.card k) (algebraMap k K a)
  let w (x : SimClass k) : ℂ := θ (x.charpoly.aroots K).prod
  have h_det_eq : χ g.val.det = w (simClassOf g.val.toLin') := by
    rw [← thetaChar_charName T, RingHom.map_det, det_eq_prod_roots_charpoly,
      RingHom.mapMatrix_apply, charpoly_map, ← charpoly_mulVecLin, ← toLin'_apply',
      ← charpoly_simClassOf]
  have h_w_mul {m : ℕ} {f : Module.End k (Fin m → k)} (W : StableSubspace f) :
      w (simClassOf f) = w (simClassOf W.endOnSub) * w (simClassOf W.endOnQuot) := by
    simp [w, ← charpoly_endOnSub_mul_endOnQuot _ W, aroots_mul,
      (LinearMap.charpoly_monic _).ne_zero]
  have h_scale_irred {P : k[X]} {y : K} (hP_monic : P.Monic) (hP_irred : Irreducible P)
      (hP_coeff : P.coeff 0 ≠ 0) (hy : P.aeval y = 0) :
      labelChar T (P.scaleRoots a) = fun x ↦ labelChar T P x * w x := by
    ext m f
    have hP_irred_scaled : Irreducible (P.scaleRoots a) := hP_irred.map (scaleRootsEquiv a)
    -- `greenTau` may be computed with any root: take `y` for `P` and `a * y` for the scaled `P`.
    rw [labelChar_eq_greenTau T hP_irred_scaled (by simpa [Monic] using hP_monic),
      labelChar_eq_greenTau T hP_irred hP_monic, greenTau_eq hP_irred hP_coeff hy,
      greenTau_eq hP_irred_scaled (by simpa) (scaleRoots_aeval_eq_zero hy)]
    suffices h_cusp : m = P.natDegree →
      greenCuspidal k (thetaChar T (.card k ^ P.natDegree) (algebraMap k K a * y)) (simClassOf f) =
        w (simClassOf f) * greenCuspidal k (thetaChar T (.card k ^ P.natDegree) y) (simClassOf f) by
      -- Both sides vanish unless `m = P.natDegree`, where `h_cusp` applies.
      by_cases hm : m = P.natDegree <;>
        simp_all [_root_.mul_comm (w (simClassOf f)), _root_.mul_assoc]
    -- By `greenCuspidal_simClassOf_eq_mul`, compare the two characters at `z` when the eigenvalues
    -- of `f` are the `z ^ q ^ i`, `i < deg P`, `q = |k|`. Then `w (simClassOf f)` is `θ` at the
    -- norm of `z`, which is the value at `z` of the character named by `a` for `q ^ deg P`
    -- (`thetaChar_eq_apply_norm_pow`).
    intro hm
    refine greenCuspidal_congr (g := f) (K := K) _ _ fun z hz ↦ ?_
    have orbit : (LinearMap.charpoly f).aroots K =
        (Multiset.range P.natDegree).map (z ^ Nat.card k ^ ·) := by
      simpa [hm] using hz.1
    have fixed : z ^ Nat.card k ^ P.natDegree = z := by simpa [hm] using hz.2
    simpa [w, θ, charpoly_simClassOf, orbit] using
      thetaChar_scale (T := T) a hP_irred hP_coeff hy fixed
  have h_scaleRoots_eq : labelChar T (c.scaleRoots a) = fun x ↦ labelChar T c x * w x := by
    refine hc.induction_irreducible_mul K ?_ fun P _ c y hP_monic hP_irred hP_coeff hy ih ↦
      Hall.ext fun _ f ↦ ?_
    · -- The constant `1`: both sides are read in dimension `0`.
      funext x
      simp_all [w, simClassOf_eq_of_dim_zero]
    simp only [mul_scaleRoots_of_noZeroDivisors, map_mul, ih, mul_simClassOf, finsum_mul]
    refine finsum_congr fun W ↦ ?_
    rw [h_scale_irred hP_monic hP_irred hP_coeff hy, h_w_mul W, mul_mul_mul_comm]
  simp [h_det_eq, h_scaleRoots_eq, a, Hall.evalGL]

open Finset LinearMap Fint Submodule MonoidAlgebra Representation
variable {n ι : Type _} [Fintype n] [Fintype ι] {k : Type _} [Field k] [Finite k]

attribute [local simp] labelIdem coeff_mul_apply_right Finsupp.sum_fintype finMean_prod
  Units.smul_def evalGL_conj reflectionSum asAlgebraHom_eq_sum LinearMap.ext_ring_iff character skew
  detChar Units.ext_iff

lemma labelIdem_orthogonal : OrthogonalIdempotents (labelIdem (k := k) n) :=
  .iff_mul_eq.2 fun c d ↦ by
  ext x
  have (h : IsLabel _ d) := (h.isIrrChar_labelChar (faithfulChar k)).2.2
    (labelChar (faithfulChar k) c).evalGL evalGL_conj x⁻¹
  simp only [labelIdem]; split_ifs <;> simp_all [Finsupp.sum_fintype, GRH.finMean,
    classInner_evalGL, rankInner_labelChar, eq_comm, mul_mul_mul_comm _ _ (_ / _), ← mul_sum,
    ← (IsLabel.isIrrChar_labelChar _ _).1.apply_inv] <;> grind

private lemma sum_translate_eq_zero {H G : Type*} [Group H] [Group G] [Fintype G]
    (i : G →* H) (ψ : G →* ℂ) {C : H → ℂ} (character : IsChar C)
    (vanishing : finMean
      (C ∘ i * Representation.character (show Representation ℂ G ℂ from .comp .smulOneHom ψ)) = 0)
    (s : H) : ∑ g, C (i g * s) * ψ g = 0 := by
  have h := character.groupAlgElem_eq_zero i s vanishing
  have value := congrArg (fun m : Module.End ℂ ℂ ↦ m 1) h
  simpa [asAlgebraHom_eq_sum] using value

omit [Finite k] in
private def reflectionSubmonoid (l : n → k) : Submonoid (GL n k) where
  carrier := {g | ∃ u : n → k, g.val = 1 + vecMulVec u l}
  mul_mem' := by
    simp_all [mul_add, mul_vecMulVec, add_assoc, ← add_vecMulVec, add_mulVec]
    tauto
  one_mem' := by simp

omit [Finite k] in
private noncomputable def reflectionTwist (χ : MulChar k ℂ) (l : n → k) :
    reflectionSubmonoid l →* ℂ where
  toFun g := χ⁻¹ g.val.det
  map_one' := by simp
  map_mul' := by simp

private lemma reflectionOrthogonality {c : Polynomial k} {χ : MulChar k ℂ}
    (hc : IsLabel (Fintype.card n) c) (hχ : ¬c.IsRoot (charName (faithfulChar k) χ))
    {l : n → k} (hl : l ≠ 0) :
    let N := reflectionSubmonoid l
    let ρ : Representation ℂ N ℂ := .comp .smulOneHom (reflectionTwist χ l)
    finMean ((labelChar (faithfulChar k) c).evalGL ∘ N.subtype * ρ.character) = 0 := by
  let N := reflectionSubmonoid l
  let instCancel : LeftCancelMonoid N := {}
  let instGroup : Group N := LeftCancelMonoid.groupOfFinite
  let ρ : Representation ℂ N ℂ := .comp .smulOneHom (reflectionTwist χ l)
  let Ξ : GL n k → ℂ := (labelChar (faithfulChar k) c).evalGL
  change finMean (Ξ ∘ N.subtype * ρ.character) = 0
  -- Split `n → k` as `k` times a copy of the hyperplane `l ⬝ᵥ u = 0`.
  obtain ⟨L, hL⟩ := (ker (dotProductEquiv k n l)).exists_isCompl
  have h_range_dot : LinearMap.range (dotProductEquiv k n l) = ⊤ := by
    simpa [range_eq_top, surjective_iff_ne_zero]
  let e : (n → k) ≃ₗ[k] k × ((n → k) ⧸ L) :=
    (dotProductEquiv k n l).equivProdOfSurjectiveOfIsCompl L.mkQ h_range_dot L.range_mkQ
      (by simpa using hL)
  -- `1 + (E u).1` and `(E u).2` are the scalar block and the off-diagonal block of `1 + u lᵀ`.
  let E : (n → k) ≃ₗ[k] (k →ₗ[k] k) × (k →ₗ[k] (n → k) ⧸ L) :=
    e ≪≫ₗ .symm (prodEquiv k ≪≫ₗ ringLmapEquivSelf k k (k × ((n → k) ⧸ L)))
  have h_det (u : n → k) : (1 + vecMulVec u l).det = (1 + (E u).1).det := by
    simp [E, e, vecMulVec_eq Unit, det_one_add_mul_comm]
  have h_cls (u : n → k) : simClassOf (.id + (vecMulVec u l).mulVecLin) =
      simClassOf (blockTriangularEnd 1 (1 + (E u).1) (E u).2) :=
    simClassOf_eq_of_equiv e (by simp [E, e, vecMulVec_mulVec, add_comm])
  -- `N` is parametrized by an invertible scalar block `g` and an arbitrary off-diagonal block `x`.
  let param (g : (Module.End k k)ˣ) (x : k →ₗ[k] (n → k) ⧸ L) : N :=
    ⟨.mk'' (1 + vecMulVec (E.symm (g.val - 1, x)) l)
      (by simpa [h_det] using g.isUnit.map LinearMap.det), _, rfl⟩
  have h_param : Bijective (uncurry param) := by
    refine ⟨?_, fun ⟨g, u, hu⟩ ↦ ⟨(g.det • 1, (E u).2), ?_⟩⟩
    · rintro ⟨g, x⟩ ⟨g', x'⟩ h_param_eq
      have h_vecMulVec_eq :
          vecMulVec (E.symm (g.val - 1, x)) l = vecMulVec (E.symm (g'.val - 1, x')) l := by
        simpa [param, Units.ext_iff] using h_param_eq
      obtain ⟨i, hi⟩ : ∃ i, l i ≠ 0 := by simpa [funext_iff] using hl
      have inputEq : (g.val - 1, x) = (g'.val - 1, x') := E.symm.injective
        (funext fun j ↦ mul_right_cancel₀ hi (congrFun₂ h_vecMulVec_eq j i))
      have sameScalar : (g.val : Module.End k k) = g'.val :=
        sub_left_inj.1 (congrArg Prod.fst inputEq)
      exact Prod.ext (Units.ext sameScalar) (show x = x' from congrArg Prod.snd inputEq)
    · apply Subtype.ext
      apply Units.ext
      simp_all [param, E, Units.smul_def]
  -- Through `param`, the mean over `N` becomes the mean over the scalar block `g` of `χ⁻¹(det g)`
  -- times the block average over `x`: a value of the skew function of `χ ∘ det`.
  have h_skew : skew (Module.finrank k k) ((detChar χ).rankPart (Module.finrank k k))
      (labelChar (faithfulChar k) c) = 0 := by
    simpa using skew_detChar_labelChar_eq_zero (faithfulChar k) hc hχ
  have h_skew_at : (finMean fun g : (Module.End k k)ˣ ↦
      starRingEnd ℂ ((detChar χ).rankPart (Module.finrank k k) (simClassOf g.val)) *
        finMean fun x : k →ₗ[k] (n → k) ⧸ L ↦
          labelChar (faithfulChar k) c (simClassOf (blockTriangularEnd 1 g.val x))) = 0 := by
    simpa only [skew, rankInner_eq_classInner_simClassOf, classInner, blockAverage_simClassOf,
      Hall.zero_apply] using congrFun h_skew (simClassOf (1 : Module.End k ((n → k) ⧸ L)))
  have h_term (g : (Module.End k k)ˣ) (x : k →ₗ[k] (n → k) ⧸ L) :
      (Ξ ∘ N.subtype * ρ.character) (param g x) =
        starRingEnd ℂ ((detChar χ).rankPart (Module.finrank k k) (simClassOf g.val)) *
          labelChar (faithfulChar k) c (simClassOf (blockTriangularEnd 1 g.val x)) := by
    have determinant : g.val 1 = -(LinearMap.charpoly g.val).coeff 0 := by
      rw [← LinearMap.det_ring g.val]
      simpa using LinearMap.det_eq_sign_charpoly_coeff (f := g.val)
    simp [Ξ, ρ, reflectionTwist, param, _root_.mul_comm (labelChar _ c _), h_det, h_cls,
      ← χ.star_apply', Hall.evalGL, determinant, character, detChar]
  rw [finMean_equiv (.ofBijective _ h_param) (fun p ↦ h_term p.1 p.2), finMean_prod]
  simpa only [finMean_const_mul] using h_skew_at

private lemma reflection_sum_eq {l : n → k} {f : GL n k → ℂ} :
    (∑ g : {g : GL n k // ∃ u : n → k, (g : Matrix n n k) = 1 + vecMulVec u l}, f g.val) =
      ∑ g : reflectionSubmonoid l, f g.val := by
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  let source : Fintype {g : GL n k // ∃ u : n → k, g.val = 1 + vecMulVec u l} := inferInstance
  let target : Fintype (reflectionSubmonoid l) := inferInstance
  exact congrArg (@Finset.univ (reflectionSubmonoid l)) (Subsingleton.elim source target)

/-- For any polynomial c, if the element x_χ naming χ is not a root of c, and l ≠ 0, then e_c kills
the sum of χ(det h)⁻¹ h over the invertible h = 1 + u lᵀ. -/
lemma reflectionSum_mul_labelIdem {c : Polynomial k} {χ} (hχ : ¬c.IsRoot
  (charName (faithfulChar k) χ)) {l} (hl : l ≠ 0) : reflectionSum χ l * labelIdem n c = 0 := by
  rw [IsClassFunction.commute (by aesop)]
  obtain hc | hc := em' (IsLabel (Fintype.card n) c)
  · -- If `c` is not a label of degree `|n|`, then `e_c = 0`.
    simp [hc, labelIdem]
  let N := reflectionSubmonoid l
  let instCancel : LeftCancelMonoid N := {}
  let instGroup : Group N := LeftCancelMonoid.groupOfFinite
  have h_isChar := (hc.isIrrChar_labelChar (n := n) (faithfulChar k)).1
  have h_orth := reflectionOrthogonality hc hχ hl
  -- Orthogonality kills every translate of the character, hence every coefficient of the product.
  ext x
  -- The coefficient at `x` is `Ξ 1 / |GL n k|` times this sum, which simp writes over the subtype
  -- of the `g` with `g = 1 + u lᵀ`: that is `N` with its definition unfolded.
  have h_sum_zero : ∑ g : {g : GL n k // ∃ u : n → k, (g : Matrix n n k) = 1 + vecMulVec u l},
      (labelChar (faithfulChar k) c).evalGL (g.val * x⁻¹) * χ⁻¹ g.val.val.det = 0 := by
    rw [reflection_sum_eq (f := fun g ↦ (labelChar (faithfulChar k) c).evalGL (g * x⁻¹) *
      χ⁻¹ g.val.det)]
    exact sum_translate_eq_zero N.subtype (reflectionTwist χ l) h_isChar h_orth x⁻¹
  simp [hc, sum_ite, ← sum_subtype_eq_sum_filter, ← h_isChar.apply_inv, _root_.mul_assoc, ← mul_sum,
    labelIdem, reflectionSum, coeff_mul_apply_right, Finsupp.sum_fintype, h_sum_zero]

variable {k : ι → _} [∀ w, Field (k w)] [∀ w, Finite (k w)] (c : ∀ w, Polynomial (k w))

variable (n) in
/-- For a tuple (c_w) of polynomials over the fields k_w, the tensor product of the label
idempotents e_{c_w} in the group algebra of ∏ GL_n(k_w). -/
noncomputable def tupleIdem := piTensorElem (labelIdem n <| c ·)

/-- For every tuple (c_w) of polynomials, the element ⊗_w e_{c_w} is a central idempotent of the
group algebra of ∏_w GL_n(k_w). -/
lemma isCentralProj_tupleIdem : IsCentralProj (tupleIdem n c) :=
  .piTensorElem (⟨labelIdem_orthogonal.idem <| c ·, by aesop⟩)

/-- The elements ⊗_w e_{c_w} of the group algebra of ∏_w GL_n(k_w), indexed by all tuples (c_w)
of polynomials, are idempotents, and those of distinct tuples have product zero. -/
lemma tupleIdem_orthogonal : OrthogonalIdempotents (tupleIdem (k := k) n) :=
  ⟨(isCentralProj_tupleIdem · |>.1),
  fun _ _ e ↦ piTensorElem_mul_eq_zero _ (labelIdem_orthogonal.ortho (ne_iff.1 e).choose_spec)⟩

/-- For every finite set s of tuples (c_w) of polynomials over the finite fields k_w, the sum
over s of the idempotents ⨂_w e_{c_w} is a central idempotent of the complex group algebra
of ∏_w GL_n(k_w). -/
lemma isCentralProj_sum_tupleIdem {s} : IsCentralProj (∑ c ∈ s, tupleIdem (k := k) n c) :=
  ⟨tupleIdem_orthogonal.isIdempotentElem_sum, by simp [(isCentralProj_tupleIdem _).2]⟩

end GRH
