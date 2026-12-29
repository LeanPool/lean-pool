/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.LinearAlgebra.Span.TensorProduct
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Valuation.LocalSubring
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Geometry.ReducedClosure
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.GoodReduction.ThetaOrthogonality

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).
-- `exists_arc` adapts `Ideal.map_height_le_one_of_mem_minimalPrimes`,
-- `AlgebraicGeometry.ValuativeCriterion.Existence.specializingMap` from
-- `Mathlib/RingTheory/Ideal/KrullsHeightTheorem.lean`,
-- `Mathlib/AlgebraicGeometry/ValuativeCriterion.lean`.
-- `map_homogeneousSubmodule_eq_formSpan` adapts `Ideal.span_pow_eq_map_homogeneousSubmodule`,
-- `Ideal.span_eq_map_homogeneousSubmodule` from `Mathlib/RingTheory/MvPolynomial/Homogeneous.lean`.

/-! General lemmas of algebraic geometry (textbook or folklore).

Part of: Normal generation of sections on abelian varieties, kept under good reduction (known
result; see Lib.Shimura.ThetaNormality.RiemannRelation).

This file: Every point is centre of a rank-one valuation at a dense complex point. Finite products
of proper schemes over a base are proper. Sup-norm balls of theta functions: powers of balls are
balls, rank of reduction. -/

@[expose] public section

namespace GRH

open Ideal IsLocalRing AlgebraicGeometry CategoryTheory CommRingCat IsIntegrallyClosed Module
  MvPolynomial NNReal Set Valuation ValuativeRel Scheme AlgebraicGeometry.Spec
  IsLocalization.AtPrime

/-- Let p be a minimal prime over x in a Noetherian domain A, and J a prime of R whose preimage
in A[X_σ] lies in pA[X_σ]. If that preimage is non-zero, it is pA[X_σ]. -/
private lemma map_C_le_comap_of_minimalPrimes {A R σ : Type} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [CommRing R] {x : A} {p : Ideal A} [primeP : p.IsPrime]
    (above : span {x} ≤ p) (minimal : ∀ q : Ideal A, q.IsPrime ∧ span {x} ≤ q → q ≤ p → p ≤ q)
    (g : MvPolynomial σ A →+* R) {J : Ideal R} [primeJ : J.IsPrime]
    (below : ∀ a, g a ∈ J → a ∈ p.map (C : A →+* MvPolynomial σ A)) {w : MvPolynomial σ A}
    (nonzero : w ≠ 0) (member : g w ∈ J) : p.map C ≤ J.comap g := by
  obtain ⟨n, u, hu, w, rfl⟩ := w.exists_fin_rename
  have primeC : (p.map (C : A →+* MvPolynomial (Fin n) A)).IsPrime :=
    p.mk_ker ▸ ker_map (Ideal.Quotient.mk p) ▸ .comap _
  let Q : Ideal (MvPolynomial (Fin n) A) := J.comap (g.comp (rename u).toRingHom)
  have primeQ : Q.IsPrime := primeJ.comap _
  have contracted : Q ≤ p.map C := fun a m ↦ MvPolynomial.mem_map_C_iff.2 fun c ↦
    coeff_rename_mapDomain u hu a c ▸ MvPolynomial.mem_map_C_iff.1 (below _ m) _
  have nonzeroQ : Q ≠ ⊥ := fun zero ↦ nonzero (by
    have inside : w ∈ Q := member
    rw [zero, Ideal.mem_bot] at inside
    simp [inside])
  have principal : ((span {x}).map (C : A →+* MvPolynomial (Fin n) A)).IsPrincipal := by
    rw [map_span, image_singleton]
    exact ⟨_, rfl⟩
  have retract : (p.map (C : A →+* MvPolynomial (Fin n) A)).comap C = p :=
    p.comap_map_eq_self_of_faithfullyFlat
  have minimalC : p.map (C : A →+* MvPolynomial (Fin n) A) ∈ ((span {x}).map C).minimalPrimes :=
    ⟨⟨primeC, map_mono above⟩, fun r ⟨primeR, k⟩ h ↦ map_le_of_le_comap (minimal _
      ⟨primeR.comap _, le_comap_of_map_le k⟩ ((comap_mono h).trans_eq retract))⟩
  have small : (p.map (C : A →+* MvPolynomial (Fin n) A)).height ≤ 1 :=
    height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ minimalC
  have large : 1 ≤ Q.height := by simpa [Order.one_le_iff_ne_zero] using nonzeroQ
  have height : (p.map C).height ≤ Q.height := small.trans large
  exact map_le_iff_le_comap.2 fun a m ↦ by
    simpa [Q] using (eq_of_le_of_height_le Q contracted height).ge (mem_map_of_mem C m)

/-- A ring homomorphism from a Noetherian local ring O to ℂ factors through the ring of some
real-valued valuation on ℂ, with the maximal ideal of O mapped into the maximal ideal. -/
private lemma exists_rankOne_valuation {O : Type} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] (φ : O →+* ℂ) :
    ∃ (v : Valuation ℂ NNReal) (ψ : O →+* v.valuationSubring),
      v.valuationSubring.subtype.comp ψ = φ ∧
        maximalIdeal O ≤ (maximalIdeal v.valuationSubring).comap ψ := by
  obtain ⟨⟨W, hW, hl⟩, r, hr⟩ := exists_factor_valuationRing φ,
    (maximalIdeal O).fg_of_isNoetherianRing
  let := (RingHom.codRestrict _ W hW).toAlgebra
  choose x k hk using ((Std.Total.mk fun a b ↦ ValuationRing.dvd_total b a).directed
    (this.algebraMap ·.val)).finite_le (inclusion (hr ▸ subset_span))
  let A := (aeval (R := O) k).range
  obtain ⟨⟨⟨p, ⟨_, h₁⟩, h₂⟩⟩, t, ht⟩ := nonempty_minimalPrimes (span_singleton_ne_top
    (x := algebraMap O A x) (x.property ∘ hl.map_nonunit _ ∘ .map A.val)),
    exists_isTranscendenceBasis A ℂ
  have P {σ} : (p.map (@C A σ _)).IsPrime := p.mk_ker ▸ ker_map (Ideal.Quotient.mk p) ▸ .comap _
  let e : _ ≃+* (Algebra.adjoin ..).toSubring := ht.1.aevalEquiv.toRingEquiv
  have prime : ((p.map C).map e.toRingHom).IsPrime := map_isPrime_of_equiv e
  obtain ⟨U, hU, hl⟩ := (LocalSubring.ofPrime _
    ((p.map C).map e.toRingHom)).exists_le_valuationSubring
  let f : _ →+* U := Subring.inclusion ((LocalSubring.le_ofPrime ..).trans hU)
  have H : (maximalIdeal U).comap f = (p.map C).map e.toRingHom :=
    congr(under _ $(maximalIdeal_comap (Subring.inclusion hU))).trans LiesOver.over.symm
  have ⟨q, h₄@⟨⟨_, h₃⟩, _⟩, _⟩ := exists_minimalPrimes_le (H ▸ map_comap_le)
  simp only [map_le_iff_le_comap] at h₃
  let V := U.ofPrime q
  let := ofValuation V.valuation
  let := (algebraMap _ V).comp f
  refine have ⟨g, k⟩ := (@isRankLeOne_iff_mulArchimedean ℂ).2 ⟨valuation_surjective.forall₂.2 ?_⟩
    ⟨.map ⟨g, k.monotone⟩ (valuation ℂ), ((isEquiv_iff_valuationSubring ..).1
    (isEquiv_map_self_of_strictMono ⟨g, k.monotone⟩ k.injective · · |>.trans
      (valuation ℂ).vle_iff_le.symm)).trans
    V.valuationSubring_valuation ▸ ⟨this.comp (e.toRingHom.comp (algebraMap O _)),
    RingHom.ext ((aeval_C ..).trans <| W.coe_mk _ <| hW ·),
    hr.ge.trans (span_le.2 fun y hy ↦ (under_maximalIdeal _ q).ge (h₃ (h₁
      (mem_span_singleton.2 ⟨⟨_, _, aeval_X ..⟩, Subtype.ext (hk ⟨y, hy⟩)⟩))))⟩⟩
  simp_intro z y h [← one_vlt_iff]
  exact Exists₂.imp (by have := h.ne_zero; simp [V.smul_def, field]) ((radical_eq_sInf
    ((Algebra.linearMap ..).range.comap (.smulRight .id z))).ge (mem_sInf.2 fun J ⟨j, hJ⟩ ↦
    hJ.radical_le_iff.2
    ((e.surjective.exists.1 (ht.isAlgebraic.isAlgebraic z).exists_integral_multiple).elim fun w ⟨h0,
    d⟩ ↦ by
    have contained := map_C_le_comap_of_minimalPrimes h₁ (fun q ↦ h₂ (y := q))
      (this.comp e.toRingHom) (J := J) (fun a m ↦ by
        obtain ⟨b, member, equal⟩ :=
          (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).1
            (H.le (le_maximalIdeal (hJ.under U).ne_top' m))
        exact e.injective equal ▸ member) (fun zero ↦ h0 (by simp [zero]))
      (j (isIntegral_iff.1 (d.map_of_comp_eq this (RingHom.id ℂ) rfl)))
    simp only [map_le_iff_le_comap] at contained ⊢
    exact contained)
    ((radical_map_of_mem_minimalPrimes V q _ h₄).ge ((map_eq_maximalIdeal ..).ge
    (V.mem_nonunits_iff_exists_mem_maximalIdeal.1 (inv_lt_one_of_one_lt₀ (not_le.1 h))).2))))

/-- Let S be a locally Noetherian scheme, with finitely many complex points η_i of dense image.
Every point s of S is the image of the closed point under some Spec V → S extending an η_i, V the
ring of a real-valued valuation on ℂ. -/
lemma exists_arc {S ι} [IsLocallyNoetherian S] [Finite ι] η (hη :
  @IsDenseFamily ι S η) s : ∃ i, ∃ (v : Valuation ℂ NNReal), ∃ a,
  specMap v.valuationSubring.subtype ≫ a = η i ∧ a (closedPoint _) = s := by
  obtain ⟨i, h⟩ := by simpa [← iUnion_singleton_eq_range, ← specializes_iff_mem_closure] using hη s
  obtain ⟨v, ψ, factor, maximal⟩ := exists_rankOne_valuation (O := S.presheaf.stalk s)
    (S.presheaf.stalkSpecializes h ≫ stalkClosedPointTo _).hom
  have closed : specMap ψ (closedPoint _) = closedPoint (S.presheaf.stalk s) :=
    top_unique (α := PrimeSpectrum _) maximal
  exact ⟨i, v, specMap ψ ≫ S.fromSpecStalk s, map_comp_assoc .. ▸
    congr(Spec.map (ofHom $factor) ≫ _).trans (by simp [Spec_stalkClosedPointTo_fromSpecStalk _]),
    (Scheme.Hom.comp_apply ..).trans ((congrArg _ closed).trans fromSpecStalk_closedPoint)⟩

/-- A finite product of proper schemes over S is proper over S. -/
instance isProper_pi {S J} [Finite J] {A : J → Over S} [h : ∀ l, IsProper (A l).hom] :
    IsProper (∏ᶜ A).hom := let P : MorphismProperty _ := @IsProper
  have := MorphismProperty.HasOfPostcompProperty.of_le P _ @IsProper.toIsSeparated
  (P.over_iso_iff (Limits.PreservesProduct.iso (MorphismProperty.Over.forget P ⊤ S) (⟨_, h ·⟩))).1
    (MorphismProperty.Comma.prop _)

attribute [-simp] Subtype.forall

variable {ι V : Type} [FinComplexSpace V] {L : Submodule ℤ V} {B : LatticeForm L} {χ g u} {f :
  V → ℂ} {v : Valuation ℂ ℝ≥0} {r a : ℕ} {M : Submodule v.valuationSubring
  (V → ℂ)} (R) {A} [CommRing R] [CommRing A] [Algebra R A] (x : ι → A) (m) (G : HasGoodReduction B χ
  v r) (hf : f ∈ B.thetaSpace χ) (f0 : f ≠ 0) {L₀ ζ} (le : L ≤ L₀) [IsFullRankLattice L₀] (Z :
  IsAppellHumbert (L := L₀) B ζ) (Hf : f ∈ B.thetaSpace (L := L₀) ζ) (Hg : g ∈ B.thetaSpace (L :=
  L₀) ζ) (s : ∀ u ∈ B.dualLattice (L := L₀), B.thetaShift u f ∈ M) (dv : ∀ u, r • u ∈ L → u ∈ L₀)

/-- The m-th power of the R-span of the x_i in A, that is, the values at x of the forms of
degree m over R. -/
abbrev formSpan := Submodule.span R (range x) ^ m

lemma map_homogeneousSubmodule_eq_formSpan : (homogeneousSubmodule ι R m).map (aeval x).toLinearMap
  = _root_.GRH.formSpan R x m := by simp [Submodule.map_pow, ← homogeneousSubmodule_one_pow R m,
  Submodule.map_span, homogeneousSubmodule_one_eq_span_X, ← range_comp']

/-- p is a primitive integral scaling of w: p_j = w_j/s for one complex s and all j, and some
coordinate p_c is a unit of the valuation ring. -/
def IsIntegralCoords (w : V → ℂ) (p : V → v.valuationSubring) := ∃ s, (∀ j, p j = w j / s) ∧ ∃ c,
  v (p c) = 1

lemma thetaNorm_smul c : B.thetaNorm v (c • f) =
  v c * B.thetaNorm v f := by simp [↓NNReal.mul_iSup, LatticeForm.sizeAt, iSup, range]

@[simp] lemma thetaNorm_zero : B.thetaNorm v 0 = 0 := by simp [range, LatticeForm.sizeAt]

lemma thetaNorm_pow : (a • B).thetaNorm v (f ^ a) =
  B.thetaNorm v f ^ a := by simp [iSup, range, sizeAt_pow, ↓iSup_pow]

lemma dualLattice_nsmul_le {L₀} (hr : r ≠ 0) (h : ∀ u, r • u ∈ L → u ∈ L₀) : (r • B).dualLattice
  (L := L₀) ≤ B.dualLattice := fun _ k l i ↦ by simpa [*, ← smul_assoc] using k ((r⁻¹ : ℝ) • l)

variable [IsFullRankLattice L]

lemma IsAmpleType.thetaNorm_thetaShift (G : IsAmpleType B χ) (hu : u ∈ B.dualLattice) :
  B.thetaNorm v (B.thetaShift u f) = B.thetaNorm v f := have := G.isPosRiemann
  .trans (iSup_congr (G.sizeAt_thetaShift ⟨_,
    G.exists_nsmul_mem_of_mem_dualLattice.imp (by tauto)⟩)) (Equiv.addRight _).iSup_comp

/-- The ball of radius ‖f‖: the module, over the valuation ring of v, of theta functions in
`RealComplexForm.thetaSpace` whose size `LatticeForm.sizeAt` is at most ‖f‖ at every torsion
point. -/
noncomputable def HasGoodReduction.normBall (_ : HasGoodReduction B χ v r) f :=
  (B.thetaSpace χ).restrictScalars v.valuationSubring ⊓ ⨅ x : torsionPoints L,
  Submodule.comap ((.proj 0 ∘ₗ B.thetaShift x).restrictScalars _) (v.leSubmodule (B.thetaNorm v f))

@[local simp, local grind =] lemma HasGoodReduction.mem_normBall : f ∈ G.normBall g ↔
  f ∈ B.thetaSpace χ ∧ B.thetaNorm v f ≤ B.thetaNorm v
  g := by simpa +contextual [normBall, ciSup_le_iff (bddAbove_of_mem_sizes ⟨G.toIsAmpleType, _⟩)]
      using by tauto

@[local grind .] lemma HasGoodReduction.thetaShift_mem_normBall : u ∈ B.dualLattice → f ∈ G.normBall
  g → B.thetaShift u f ∈ G.normBall g := by grind [G.thetaNorm_thetaShift, G.thetaShift_mem_of_dual]

include G in
omit [IsFullRankLattice L] in
lemma HasGoodReduction.pow j : HasGoodReduction (r ^ j • B) (χ ^ r ^ j) v r := { G.nsmul (by grind
  [HasGoodReduction]), G with dual_torsion := G.dual_torsion.imp' (· * r ^ j) (by
  simp_all [G.val_eq_one,
  mul_smul, mem_dualLattice_nsmul]) }

include G hf f0 le Z Hf Hg s in
/-- Assume good reduction; let f ≠ 0 and g be theta functions for (L, χ) and for (L₀, ζ), L ⊂
L₀, and let M contain the translates of f by the dual of L₀. Then g = cx with x in M and ‖g‖
= v(c)‖f‖. -/
lemma HasGoodReduction.exists_smul_thetaNorm_eq : ∃ c, ∃ x ∈ M, g = c • x ∧ B.thetaNorm v g =
  v c * B.thetaNorm v f := have := G.isPosRiemann
  by if g = 0 then exact ⟨0, by aesop⟩ else
       obtain ⟨⟨N⟩, γ, _, H⟩ := Z.exists_nsmul_mem_of_mem_dualLattice,
         G.dual_torsion.elim fun _ ⟨n, _⟩ ↦ by
         simpa [*] using Z.exists_proportional_orbit_lattice ![⟨g, Hg⟩] ![⟨f, Hf⟩] 0 0 1
           ((valuationSubring.integers v).isUnit_of_one' n) (by solve_by_elim (maxDepth := 12))
       have k y := H (G.normBall y) fun _ _ _ ↦ G.thetaShift_mem_normBall (by tauto)
       specialize H (⨅ b ∈ B.dualLattice (L := L₀), M.comap ((B.thetaShift b).restrictScalars _))
       simp_all only [ne_eq, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_restrictScalars,
      Z.thetaShift_thetaShift, implies_true, map_smul, true_iff, mem_normBall, true_and]
       exact ⟨γ⁻¹, _, H (fun u k x h b l ↦ M.smul_mem ⟨_,
         (Z.valuation_exp_riemannForm ⟨_, N, by tauto⟩ ⟨_, N, by tauto⟩).le⟩ (by bound)) 0
         (by simp), by simp_all [((k _).2 _).antisymm ((k _).1 _).2, (k f).1, thetaNorm_smul]⟩

include hf le Z Hf Hg s in
/-- Assume good reduction; let f and g be theta functions for (L, χ) and for (L₀, ζ), L ⊂ L₀,
with ‖g‖ ≤ ‖f‖. Every module M over the valuation ring that contains the translates of f by
the dual of L₀ contains g. -/
lemma HasGoodReduction.mem_of_mem_normBall (k : g ∈ G.normBall f) : g ∈ M :=
  by_cases (by grind [!G.thetaNorm_pos, thetaNorm_zero, zero_mem]) (G.exists_smul_thetaNorm_eq
  hf · le Z Hf Hg s |>.rec fun _ ⟨_, H, E, _⟩ ↦ E ▸ M.smul_mem ⟨_, by simp_all [G.thetaNorm_pos]⟩ H)

include hf Z Hf dv in
/-- Assume good reduction, and let f be a theta function for (L, χ) and also for a lattice L₀
containing r⁻¹L. Then the r-th power of the ball of radius ‖f‖ is the ball of radius ‖f^r‖
in degree rB. -/
lemma HasGoodReduction.normBall_pow (R : HasGoodReduction (r • B) (χ ^ r) v r) : G.normBall f ^ r =
  R.normBall (f ^ r) := by
  obtain ⟨Y, p, P, a, rfl⟩ := Z.nsmul r, thetaSpace.pow hf, thetaSpace.pow Hf,
    le_iff_exists_add'.1 G.one_lt.le
  exact le_antisymm (by delta normBall; exact a.rec (by simp) fun _ h ↦ (mul_left_mono h).trans (by
    simpa [↓thetaNorm_pow, pow_add, add_smul, ↓Submodule.mul_le] using fun _ i k _ j l ↦
      ⟨thetaSpace.mul i j, fun i ↦ (v.map_mul ..).trans_le (mul_le_mul' (k i) (l i))⟩)) fun x h ↦
    R.mem_of_mem_normBall (p _) le_rfl R.isAppellHumbert (p _) h.1 (fun b k ↦ by
    apply R.mem_of_mem_normBall (succ_nsmul B _ ▸ thetaSpace.mul (p a)
      (G.thetaShift_mem_of_dual (mem_dualLattice_nsmul.1 k) hf)) (by solve_by_elim [nsmul_mem])
      (Y.shift b) ((thetaSpace.mul (P a) (Z.thetaShift_mem Hf _)).imp_right (by
      simp; grind)) <;> grind [Y.thetaShift_mem, Submodule.mul_mem_mul, Submodule.pow_mem_pow,
      thetaShift_mul, (dualLattice_nsmul_le _ dv ·), thetaShift_pow, succ_nsmul,
      mem_dualLattice_nsmul, HasGoodReduction, sizeAt_mul, G.thetaNorm_thetaShift,
      G.thetaShift_mem_of_dual, G.hasMultiplicativeNorm ⟨G.nsmul _, _⟩ ⟨G.toIsAmpleType, _⟩]) h

include hf Z Hf dv in
/-- Integral normal generation: under good reduction, if f is a theta function for (L, χ) and
also for a lattice containing r⁻¹L, the r^j-th power of the ball of radius ‖f‖ is the ball
of radius ‖f^(r^j)‖ in degree r^j B.

Known result: Normal generation of sections on abelian varieties, kept under good reduction. -/
lemma HasGoodReduction.normBall_pow_pow j : G.normBall f ^ r ^ j =
  (G.pow j).normBall (f ^ r ^ j) := by induction j <;> simp_all [pow_add, pow_mul, mul_nsmul,
  thetaSpace.pow, ← (G.pow _).normBall_pow _ (Z.nsmul _)]

lemma HasGoodReduction.exists_eq_smul_normBall (hf : f ∈ B.thetaSpace χ) (f0 : f ≠ 0) (hg : g ∈
  thetaSpace χ B) : ∃ c, ∃ y ∈ G.normBall f, g = c • y ∧ B.thetaNorm v g = v c * B.thetaNorm v f :=
  G.exists_smul_thetaNorm_eq hf f0 le_rfl G.isAppellHumbert hf hg (by grind)

open Submodule

variable {W : Type} [AddCommGroup W] [Module v.valuationSubring W] {x : W →ₗ[_] _}
  (h : x.range = G.normBall f)

include hf f0 h

/-- Assume `HasGoodReduction`, f a non-zero theta function, φ onto k killing exactly the non-units.
If x maps a finite module onto the ball of radius ‖f‖, and the φ-semilinear y kills w
exactly when ‖x w‖ < ‖f‖, the image of y spans dimension dim Theta(L, B, χ).

Known result: Normal generation of sections on abelian varieties, kept under good reduction. -/
lemma HasGoodReduction.finrank_reduction_eq {k Q} [Field k] [AddCommGroup Q] [Module k Q]
  [Module.Finite v.valuationSubring W] {φ : v.valuationSubring →+* k} (hφ : (⇑φ).Surjective) {y :
  W →ₛₗ[φ] Q} (H : ∀ w, y w = 0 ↔ B.thetaNorm v (x w) < B.thetaNorm v f) :
  finrank k (Submodule.span k (range y)) = finrank ℂ (B.thetaSpace χ) := by
  -- The ball is finitely generated and torsion free over the valuation ring, hence free. A basis
  -- `b` of it spans `B.thetaSpace χ` over `ℂ`, and its reduction is a basis of the image
  -- of the reduction map.
  have h_flat : Flat v.valuationSubring x.range :=
    Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
      (isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  have h_free : Free v.valuationSubring x.range := free_of_flat_of_isLocalRing
  have h_surj : RingHomSurjective φ := ⟨hφ⟩
  have h_flat_ℂ : Flat v.valuationSubring ℂ :=
    IsLocalization.flat ℂ (nonZeroDivisors v.valuationSubring)
  let b : Basis (Fin (finrank v.valuationSubring x.range)) v.valuationSubring x.range :=
    finBasis v.valuationSubring x.range
  have h_span : span ℂ (x.range : Set (V → ℂ)) = B.thetaSpace χ := by
    refine span_eq_of_le _ (fun z hz ↦ (G.mem_normBall.mp (h.le hz)).left) fun g hg ↦ ?_
    -- Every theta function is a multiple of an element of the ball.
    obtain ⟨c, z, hz, rfl, -⟩ : ∃ c : ℂ, ∃ z ∈ G.normBall f,
        g = c • z ∧ B.thetaNorm v g = v c * B.thetaNorm v f :=
      G.exists_eq_smul_normBall hf f0 hg
    exact smul_mem _ c (subset_span (h.ge hz))
  -- `y` factors through `W ⧸ ker x`, which `e` identifies with the ball; `red` is the
  -- induced map.
  have h_ker : x.ker ≤ y.ker := fun w hw ↦ by
    simp [H, LinearMap.mem_ker.mp hw, G.thetaNorm_pos hf f0]
  let red : W ⧸ x.ker →ₛₗ[φ] Q := x.ker.liftQ y h_ker
  let e : x.range ≃ₗ[v.valuationSubring] W ⧸ x.ker := x.quotKerEquivRange.symm
  have h_image : y.range = span k (range (red ∘ b.map e)) := by
    rw [← x.ker.range_liftQ y h_ker, LinearMap.range_eq_map, ← (b.map e).span_eq,
      Submodule.map_span, ← range_comp]
  -- An element killed by `red` is `a • z` with `v a < 1` and `z` in the ball, so its coordinates
  -- lie in the maximal ideal, the kernel of `φ`.
  have h_coord (t : x.range) (ht : red (e t) = 0)
      (i : Fin (finrank v.valuationSubring x.range)) :
      φ (b.repr t i) = 0 := by
    obtain ⟨_, w, rfl⟩ := t
    have h_e : e ⟨x w, w, rfl⟩ = x.ker.mkQ w :=
      x.quotKerEquivRange_symm_apply_image w ⟨w, rfl⟩
    -- `red (e t)` is `y w`, so `x w` has norm less than `f`.
    replace ht : B.thetaNorm v (x w) < B.thetaNorm v f := by simpa [red, h_e, H] using ht
    obtain ⟨a, z, hz, hw, h_norm⟩ : ∃ a : ℂ, ∃ z ∈ G.normBall f,
        x w = a • z ∧ B.thetaNorm v (x w) = v a * B.thetaNorm v f :=
      G.exists_eq_smul_normBall hf f0 (G.mem_normBall.mp (h.le ⟨w, rfl⟩)).left
    have ha : v a < 1 := by simpa [h_norm, G.thetaNorm_pos hf f0] using ht
    have ha_red : φ ⟨a, ha.le⟩ = 0 := (ker_eq_maximalIdeal φ hφ).ge (v.mem_maximalIdeal_iff.mpr ha)
    have h_repr : b.repr ⟨a • z, w, hw⟩ =
        (⟨a, ha.le⟩ : v.valuationSubring) • b.repr ⟨z, h.ge hz⟩ :=
      b.repr.map_smul ⟨a, ha.le⟩ ⟨z, h.ge hz⟩
    simp [hw, h_repr, ha_red]
  have h_indep : LinearIndependent k (red ∘ b.map e) := by
    rw [Fintype.linearIndependent_iff]
    -- As φ is onto, the coefficients are φ of the coordinates of some t in the ball.
    have h_lift : Function.Surjective fun t : x.range ↦ φ ∘ b.equivFun t :=
      hφ.comp_left.comp b.equivFun.surjective
    refine h_lift.forall.mpr fun t ht i ↦ h_coord t ?_ i
    simpa [← map_smulₛₗ, ← map_smul, ← map_sum] using ht
  -- Both sides are the rank of the ball; on the right, `ℂ` is flat over the valuation ring.
  calc
    finrank k (span k (range y)) = finrank v.valuationSubring x.range := by
      rw [← y.coe_range, Submodule.span_eq, h_image, finrank_span_eq_card h_indep, Fintype.card_fin]
    _ = finrank ℂ (span ℂ (x.range : Set (V → ℂ))) := by simp
    _ = finrank ℂ (B.thetaSpace χ) := by rw [h_span]

/-- Assume `HasGoodReduction`. Let (x_j) enumerate the ball of a theta function f ≠ 0, (a_b) meet
every class of L^∨/L, and p_b primitively scale (x_j(a_b))_j. Then ‖x_j‖ < ‖f‖ iff p_{b,j}
is a non-unit for all b. -/
lemma HasGoodReduction.thetaNorm_lt_iff_coords {I} {a : I → V} (ha : ∀ u : B.dualLattice, ∃ b,
  a b - u ∈ L) {p : I → W → v.valuationSubring} (hp : ∀ b, IsIntegralCoords (x · (a b)) (p b)) j :
  B.thetaNorm v (x j) < B.thetaNorm v f ↔ ∀ b, v (p b j) < 1 := by
  have h_coords : ∀ b : I, ∃ s : ℂ,
      (∀ w : W, (p b w : ℂ) = x w (a b) / s) ∧ ∃ c : W, v (p b c) = 1 := by
    simpa only [IsIntegralCoords] using hp
  choose s hp_eq c hc using h_coords
  have h_ball_mem (i : W) : x i ∈ G.normBall f := h.le ⟨i, rfl⟩
  have hw₀_theta : x j ∈ B.thetaSpace χ := (G.mem_normBall.mp (h_ball_mem j)).left
  have h_int (b : I) (y : V → ℂ) (hy : y ∈ G.normBall f) : v (y (a b) / s b) ≤ 1 := by
    obtain ⟨i, rfl⟩ := h.ge hy
    simpa [← hp_eq, v.mem_valuationSubring_iff] using (p b i).prop
  constructor
  · intro h_lt b
    obtain ⟨γ, y, hy, h_eq, hγ⟩ := G.exists_eq_smul_normBall hf f0 hw₀_theta
    have hγ_lt : v γ < 1 := by simpa [hγ, G.thetaNorm_pos hf f0] using h_lt
    have hp_mul : (p b j : ℂ) = γ * (y (a b) / s b) := by simp [hp_eq, h_eq, mul_div_assoc]
    rw [hp_mul, map_mul]
    exact mul_lt_one_of_lt_of_le hγ_lt (h_int b y hy)
  intro h_small
  by_contra h_norm
  -- Take a point a b in L; N consists of the functions whose p value there is a non-unit.
  obtain ⟨b, hb⟩ : ∃ b : I, a b ∈ L := by simpa using ha 0
  set N : Submodule v.valuationSubring (V → ℂ) :=
    comap (.smulRight (.proj (a b)) (s b)⁻¹) (v.ltSubmodule 1)
  -- By the definitions of `comap` and `ltSubmodule`.
  have mem_N (y : V → ℂ) : y ∈ N ↔ v (y (a b) / s b) < 1 := .rfl
  have h_shift_mem (u : V) (hu : u ∈ B.dualLattice) : B.thetaShift u (x j) ∈ N := by
    -- a b + u is congruent to some a d, and by quasi-periodicity the values there differ by a
    -- factor common to all x i.
    obtain ⟨d, hd : a d - (a b + u) ∈ L⟩ :=
      ha ⟨a b + u, add_mem (G.le_dualLattice hb) hu⟩
    set l : V := a d - (a b + u) with hl
    have h_quasi (i : W) :
        x i (a d) =
          χ l * Complex.exp (B l (a b + u) + B l l / 2) * x i (a b + u) := by
      simpa only [hl, add_sub_cancel] using
        (G.mem_normBall.mp (h_ball_mem i)).left.2 l hd (a b + u)
    have h_shift_val (i : W) :
        B.thetaShift u (x i) (a b) =
          Complex.exp (-(B u (a b) + B u u / 2)) * x i (a b + u) := by simp [thetaShift]
    -- So the shifted values at a b are proportional to p d, whose coordinate c d is a unit.
    have h_cross : p d (c d) * (B.thetaShift u (x j) (a b) / s b) =
        p d j * (B.thetaShift u (x (c d)) (a b) / s b) := by
      simp only [hp_eq, h_quasi, h_shift_val]
      ring
    rw [mem_N]
    calc
      _ = v (p d j) * v (B.thetaShift u (x (c d)) (a b) / s b) := by
        rw [← map_mul, ← h_cross, map_mul, hc, one_mul]
      _ < 1 :=
        mul_lt_one_of_lt_of_le (h_small d)
          (h_int b _ (G.thetaShift_mem_normBall hu (h_ball_mem (c d))))
  obtain ⟨hc_theta, hc_le⟩ := G.mem_normBall.mp (h_ball_mem (c b))
  have h_ball : x (c b) ∈ G.normBall (x j) :=
    G.mem_normBall.mpr ⟨hc_theta, hc_le.trans (not_lt.mp h_norm)⟩
  have h_mem : x (c b) ∈ N :=
    G.mem_of_mem_normBall hw₀_theta le_rfl G.isAppellHumbert hw₀_theta hc_theta h_shift_mem h_ball
  have h_unit : v (x (c b) (a b) / s b) = 1 := by rw [← hp_eq, hc]
  exact ((mem_N (x (c b))).mp h_mem).ne h_unit

end GRH
