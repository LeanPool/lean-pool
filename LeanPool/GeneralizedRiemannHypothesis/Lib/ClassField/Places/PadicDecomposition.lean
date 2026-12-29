/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Basic
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicHodge.PeriodRings.CpIntegers
public import LeanPool.GeneralizedRiemannHypothesis.Lib.ClassField.Places.UnramifiedCharacters

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).
-- `norm_zeta_sub_one_pow` adapts `IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime` from
-- `Mathlib/NumberTheory/NumberField/Cyclotomic/Ideal.lean`.

/-! Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

Part of: Ax–Sen–Tate theorem and Tate's vanishing of the invariants of C_p(i) (known result; see
Lib.PadicHodge.TateSen.NearOne).

This file: Ax-Sen-Tate: fixed points in C_p are limits of fixed algebraic numbers. Decomposition
group identified with Galois group of the p-adic completion (Krasner). -/

@[expose] public section

namespace GRH

open Nat Polynomial Finset InfiniteGalois IntermediateField IsAlgClosed IsPrimitiveRoot
  IsUltrametricDist Multiset Padic PadicComplex Real UniformSpace.Completion
variable {F} [NormedField F] [IsUltrametricDist F] {ζ : F} {p : ℕ} [Fact p.Prime]

lemma norm_pow_sub_one_le_norm_sub_one (h : ‖ζ‖ ≤ 1) a : ‖ζ ^ a - 1‖ ≤ ‖ζ - 1‖ :=
    (Valuation.integer.integers NormedField.valuation).le_of_dvd (sub_one_dvd_pow_sub_one ⟨ζ, h⟩ a)

/-- If ζ is a primitive p^(m+1)-th root of unity in an ultrametric normed field, then ‖ζ −
1‖^(p^m(p−1)) = ‖p‖. -/
lemma norm_zeta_sub_one_pow {m} (h : IsPrimitiveRoot ζ (p ^ (m + 1))) :
    ‖ζ - 1‖ ^ φ (p ^ (m + 1)) = ‖(p : F)‖ := by
  simp [← eval_one_cyclotomic_prime_pow m, cyclotomic_eq_prod_X_sub_primitiveRoots h, eval_prod]
  grind [prod_eq_pow_card, card_primitiveRoots, mem_primitiveRoots, isOfFinOrder, norm_sub_rev,
    isPrimitiveRoot_iff, IsOfFinOrder.norm_eq_one, norm_pow_sub_one_le_norm_sub_one]

/-- Let K be algebraically closed, L a normed field over K, f in K[X] with leading coefficient
a, x in L, r ≥ 0. If ‖x − w‖ ≥ r for every root w of f, then ‖f(x)‖ ≥ ‖a‖ r^(deg f). -/
lemma pow_le_norm_aeval {K L} [Field K] [IsAlgClosed K] [NormedField L] [Algebra K L] (f : K[X]) x
    {r} (hr : 0 ≤ r) (h : ∀ w ∈ f.roots, r ≤ ‖x - algebraMap K L w‖) :
    ‖algebraMap K L f.leadingCoeff‖ * r ^ f.natDegree ≤ ‖aeval x f‖ := by
  nth_rw 3 [(splits f).eq_prod_roots]
  simp only [map_mul, aeval_C, ← normHom_apply, map_multiset_prod]
  grw [← prod_map_le_prod_map₀ fun _ ↦ r] <;> simp_all [card_roots_eq_natDegree]; aesop

/-- Ax's theorem: for a subgroup J of G_p, every x in C_p fixed by J is within any distance ε > 0 of
an element of QBar_p fixed by J.

Known result: Ax's approximation step of the Ax–Sen–Tate theorem. -/
lemma ax_exists_near_fixed (J : Subgroup (Gp p)) {x : ℂ_[p]} (hx : ∀ g ∈ J, g • x = x) : x ∈ closure
    (coe' '' fixedField J) := SeminormedAddCommGroup.mem_closure_iff.2 fun ε _ ↦ by_contra fun _ ↦
  have H {k} : ∀ S, #(toFinset S) ≤ 2 ^ k → (∀ g ∈ J, ∀ z, z ∈ S ↔ g z ∈ S) → ∀ z ∈ S, ε / 16 *
    2 ^ ((2 * k.cast + 4) / 2 ^ k : ℝ) ≤ ‖x - z‖ := k.rec (by simp_all [card_le_one]; grind)
    fun k ih S h _ z _ ↦ le_of_pow_le_pow_left₀ k.two_pow_pos.ne' (by simp) (by
    let T := S.toFinset.filter (‖x - coe' ·‖ = ‖x - z‖); let f := ∑ t ∈ T, (X - C t) ^ 2 ^ k
    have hf : f.coeff (2 ^ k) = (#T : ℚ_[p]) := by
      simp [f, sub_eq_add_neg, ← map_neg, coeff_X_add_C_pow]
    have hT : T.Nonempty := ⟨z, by grind⟩; have := natDegree_eq_of_le_of_coeff_ne_zero (by
      simp [f, natDegree_sum_le_of_forall_le]) (hf.trans_ne (by aesop))
    apply ((pow_le_norm_aeval f _ (by bound) (ih _ (by grind [toFinset_card_le, card_roots']) (by
      simp only [mem_roots', ne_eq, IsRoot.def, eval_finsetSum, eval_pow, eval_sub, eval_X, eval_C,
        and_congr_right_iff, f]
      introv _ _
      rw [← map_eq_zero g, map_sum, sum_equiv g.toEquiv]
      <;> simp; grind [smul_coe_Cp, dist_smul, =_ dist_eq_norm]))).trans (by simp_all [f, T,
      ← coe_eq, norm_sum_le_of_forall_le_of_nonneg])).trans'
    simp_all only [Set.mem_image, SetLike.mem_coe, mem_fixedField_iff, exists_exists_and_eq_and,
      not_exists, not_and, not_lt, succ_eq_add_one, cast_add, cast_one, leadingCoeff,
      norm_algebraMap', ne_eq, cast_eq_zero, Finset.card_eq_zero, hT.ne_empty, not_false_eq_true,
      norm_eq_zpow_neg_valuation, valuation_natCast, zpow_neg, zpow_natCast, cast_pos, NeZero.pos,
      pow_pos, le_inv_mul_iff₀']
    nth_grw 1 [← cast_pow, le_of_dvd hT.card_pos (pow_multiplicity_dvd p _), card_filter_le, h]
    simp [mul_pow, ← rpow_mul_natCast, ← rpow_add_natCast, field]; ring_nf; rfl)
  (denseRange_coe.exists_dist_lt x (by bound : 0 < ε / 16)).rec fun z ↦ by
   grw [dist_eq_norm, ← H ((minpoly ℚ_[p] z).aroots _) lt_log2_self.le] <;> simp (disch :=
    bound) [one_le_rpow, aeval_algEquiv, minpoly.ne_zero_iff, IsGalois.integral]

/-- If x in ℂ_p is fixed by every g in some neighbourhood of the identity of G_p, then x lies in
the image of QBar_p in ℂ_p. -/
lemma exists_algebraic_of_fixed_near_one {x : ℂ_[p]} (hx : ∀ᶠ g : Gp p in nhds 1, g • x = x) :
    ∃ y, x = coe' y := ((krullTopology_mem_nhds_one_iff ..).1 hx).elim fun E ⟨_, h⟩ ↦
    ((E.toSubmodule.map toComplL.toLinearMap).isClosed_of_finiteDimensional.closure_subset
    (fixedField_fixingSubgroup E ▸ ax_exists_near_fixed _ h)).imp (by tauto)

open Subtype decompGroup MulSemiringAction PadicInt Set Topology
variable {p : _} [Fact (Nat.Prime p)] (ι : Ω →+* PadicAlgCl p) {K} [Field K] {Γ} [Group Γ]
  [TopologicalSpace Γ] (e : K →+* PadicAlgCl p) (j : Γ →* Gp p)

lemma valuation_comap_intQpBar_lt_one :
  ((intQpBar p).comap ι) p < 1 := by simp [val_comap_lt_one, GRH.norm_p_lt_one]

lemma residueCard_padic : residueCard ℚ_[p] (intQpBar p) = p :=
  (Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv
  (.subringCongr (t := subring p) (by aesop))).trans residueField).toEquiv).trans (by simp)

instance isLocalGalois_padic : IsLocalGalois (Gp p) ℚ_[p] (intQpBar p) := ⟨fun g ↦
  mem_decompGroup_iff.2 (by simp [← nnDist_zero_right, ← nnDist_smul g ·]), (congrArg (a₁ :=
  subring p) (IsDiscreteValuationRing ·) (by aesop)).mp instIsDiscreteValuationRing,
  (Nat.card_ne_zero.1 (residueCard_padic.trans_ne NeZero.out)).2⟩

/-- In a normed field F over ℚ_p, the topological closure of any subfield contains the image of
ℚ_p. -/
lemma padic_mem_topologicalClosure {F} [NormedField F] [PadicField F p] (S : Subfield F) x :
  algebraMap ℚ_[p] F x ∈
  S.topologicalClosure := map_mem_closure (by fun_prop) (x.denseRange_ratCast _) (by simp)

/-- Every embedding of Ω, the algebraic closure of ℚ, into ℚBar_p has dense image. -/
lemma denseRange_emb_padicAlgCl : DenseRange ι := isDenseInducing_coe.dense_iff.2
  (let L :=
    Subfield.toIntermediateField _ (padic_mem_topologicalClosure (coeRingHom.comp ι).fieldRange)
  range_comp .. ▸ (IsGalois.integral _ · |>.algebraMap.mem_intermediateField_of_minpoly_splits
  ((@IsAlgClosed.of_denseRange Ω L _ _ isClosed_closure.completeSpace_coe _ _ (RingHom.codRestrict _
  L (subset_closure ⟨·, rfl⟩)).toAlgebra (dense_iff.2 (range_comp .. ▸ .rfl)) _).splits _)))

/-- The homomorphism j : Γ → Gal(QBar_p over ℚ_p) is an open embedding whose image consists of the
elements fixing e(K) pointwise. -/
def IsCompletionGroup := IsOpenEmbedding j ∧ ∀ g, g ∈ j.range ↔ ∀ x, g (e x) = e x

/-- If j is an open embedding of the topological group Γ into G_p, then Γ, acting on QBar_p
through j, is the absolute Galois group of the fixed field of j(Γ), in the sense of
`IsLocalGalois` for the integers of QBar_p. -/
lemma isLocalGalois_localFieldOf {j : Γ →* Gp p} (hj :
  IsOpenEmbedding j) : let := compHom (PadicAlgCl p) j
  IsLocalGalois Γ (fixedFieldOf j.range) (intQpBar p) := by intro; exact
  { IsClosedEmbedding.compactSpace ⟨hj.toIsEmbedding, j.range.isClosed_of_isOpen hj.isOpen_range⟩,
      hj.isTopologicalGroup,
  hj.toHomeomorph.symm.totallyDisconnectedSpace, IsGaloisGroup.of_mulEquiv (j.ofInjective
  hj.toIsEmbedding.injective) (by
  tauto), (isLocalGalois_padic.of_finite (id ⟨j.range, hj.isOpen_range⟩)).1 with
                                mem_decompGroup g := isLocalGalois_padic.mem_decompGroup _,
                                isOpen_stabilizer x :=
                                  hj.continuous.isOpen_preimage _
                                      (isLocalGalois_padic.toIsProGalois.isOpen_stabilizer x) }

/-- e : Ω → ℚBar_p induces A, and j embeds the decomposition group of A openly in Gal(ℚBar_p over
ℚ_p), compatibly with e, onto the elements fixing e(K) pointwise. -/
def InducesPlace [MulSemiringAction Γ Ω] K [Field K] [Algebra K Ω] (A : ClosurePlace) e (j :
  decompGroup Γ A →* Gp p) := ((intQpBar p).comap e = A ∧ ∀ g x, j g (e x) = e (g.val • x)) ∧
  IsCompletionGroup (e.comp (algebraMap K Ω)) j

variable (K Γ) [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

/-- An embedding ι : Ω → QBar_p pulling the integers back to A induces an open embedding j of the
decomposition group of A in Gal(QBar_p/ℚ_p), with j(g)(ιx) = ι(gx), whose image consists of
the automorphisms fixing ι(K) pointwise. -/
lemma exists_inducesPlace [NumberField K] {ι A} (h : (intQpBar p).comap ι = A) :
    ∃ j, InducesPlace (Γ := Γ) K A ι j := h ▸ let U := id (OpenSubgroup.mk _
         (adjoin ℚ_[p] (Set.range (ι.comp (algebraMap K Ω)))).fixingSubgroup_isOpen)
  have ⟨⟨f, c⟩, hf⟩ := exists_galois_restrict Γ U.toSubgroup ι
  let e := (f.ofInjective fun g h e ↦ Subtype.coe_injective (eq_of_smul_eq_smul
    ((denseRange_emb_padicAlgCl ι).eq (hf g · ▸ e ▸ hf ..)))).trans (.subgroupCongr
    (le_antisymm (fun _ ⟨o, k⟩ ↦ k ▸ decompGroup.map hf <|
    isLocalGalois_padic.mem_decompGroup o.val) fun σ s ↦
    fixingSubgroup_fixedFieldOf _ (h := (isCompact_range c).isClosed).le fun ⟨x, m⟩ ↦ ι.injective
    (dist_le_zero.1 (_root_.dist_self (ι x) ▸ le_on_closure (by simp [dist_eq_norm,
    ← valuation_intQpBar_le_iff, ← map_sub, ← Valuation.comap_apply, ← isEquiv_comap _,
    ← val_smul s (x - _), smul_sub]) (by fun_prop) (by fun_prop) (adjoin_le_subfield _ _ (fun _ ⟨o,
    k⟩ ↦ k ▸ padic_mem_topologicalClosure (RingHom.fieldRange _) o) subset_closure
    ((fixedFieldOf_fixingSubgroup _).le (hf · x ▸ congrArg ι (m ⟨_, _, rfl⟩))))))))
  ⟨U.toSubgroup.subtype.comp e.symm, by simpa [↓e.surjective.forall, eq_comm] using! hf,
    U.isOpen'.isOpenEmbedding_subtypeVal.comp ((c.subtype_mk _).homeoOfEquivCompactToT2 (f :=
    e.toEquiv)).symm.isOpenEmbedding, by simp [U, MonoidHom.range_comp, ← AlgEquiv.smul_def,
    forall_mem_adjoin_smul_eq_self_iff]⟩

end GRH
