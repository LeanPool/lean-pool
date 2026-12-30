/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.Completion.RootSystems

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Crystalline comparison: p-adic étale cohomology with good reduction is crystalline
(known result; see Lib.PadicComparison.Crystalline.CrystallineClasses).

This file: Completed divided power envelope, its universal property, lifts from perfect rings and
Witt vectors. -/

@[expose] public section

namespace GRH

noncomputable section

open CategoryTheory CommAlgCat Ideal Quotient Nat Function Algebra TensorProduct Perfection
  WittVector IsScalarTower nonZeroDivisors AlgHom DFunLike
variable {p} [hp : ThePrime p] {S T} [CommRing S] [CommRing T] [Algebra S T] {x M} [CommMonoid M]
  [PerfectRing M p] (h : IsCompleteTorsionFree S) (E : CrysTest S)

/-- For p not a unit in S, the ring homomorphism S/𝔡(S) → S/p induced by x ↦ x^p, where 𝔡(S) is
the ideal of elements with divided powers. -/
def frobModPd [Fact ¬IsUnit (p : S)] : S ⧸ pdIdeal S →+* ModP S p := lift _ (.comp (frobenius
  ..) (mk _)) fun _ h ↦ (eq_zero_iff_dvd ..).2 ((dvd_factorial Fin.pos' .refl).natCast.trans (h p))

include h

/-- If S is p-torsion-free and p-adically complete, then p lies in the ideal 𝔡(S) of the x such
that n! divides x^n for every n. -/
lemma IsCompleteTorsionFree.p_mem_pdIdeal : ↑p ∈ pdIdeal S := fun n ↦ (coprime_ordCompl hp.out
  n.factorial_ne_zero).cast.elim fun a ⟨b, _⟩ ↦ ((Ring.mem_jacobson_iff.1 (h.complete.le_jacobson _
  (subset_span rfl)) (-a)).dvd_mul_right.1 ⟨b, by grind [congr(($(ordProj_mul_ordCompl_eq_self n !
  p) : S)), factorization_def, hp.out]⟩).trans (pow_dvd_pow _ (multiplicity_factorial_le p n))

lemma IsCompleteTorsionFree.isLocalHom_pdQuotientMk : IsLocalHom (pdQuotientMk S) :=
  isLocalHom_of_le_jacobson fun _ y ↦
  (show (Ring.jacobson S).IsRadical by simpa using isRadical_jacobson (⊥ : Ideal S))
    ⟨p, h.complete.le_jacobson _
      (mem_span_singleton.2 ((dvd_factorial Fin.pos' .refl).natCast.trans (y p)))⟩

/-- Let S be p-torsion-free and p-adically complete and M a commutative monoid on which x ↦ x^p
is bijective. Then reduction modulo 𝔡(S) is a bijection from monoid homomorphisms M → S to
monoid homomorphisms M → S/𝔡(S). -/
lemma IsCompleteTorsionFree.monoidHom_lift_bijective :
  Bijective ((pdQuotientMk S).toMonoidHom.comp : (M →* S) → _) := by
  have := h.complete
  nontriviality S using bijective_iff_existsUnique, ExistsUnique, ext_iff
  refine ((liftMonoidHom ..).toEquiv.symm.bijective_comp _).1 (((quotientMulEquiv p
    _).monoidHomCongrRightEquiv.trans (liftMonoidHom ..).toEquiv.symm).trans
    ⟨(factor (by simp [h.p_mem_pdIdeal]
    )).toMonoidHom.comp, (frobModPd.toMonoidHom.comp <| ·.comp (powMulEquiv M p).symm), ?_,
        ?_⟩).bijective <;>
    intro x
    <;> ext m <;> rw [← powMulEquiv_symm_pow_p _ p m, x.map_pow] <;> simp <;> rcases x _ <;> rfl

/-- Let S be p-torsion-free and p-complete, 𝔡 its ideal of elements with divided powers, b a perfect
ring with p = 0. Each ring map f: b → S/𝔡 has a unique ring map g: W(b) → S with g(x) ≡ f(x₀) mod 𝔡
for every x in W(b), x₀ the zeroth coordinate. -/
lemma IsCompleteTorsionFree.existsUnique_witt_lift {b} [CommRing b] [PerfectRing b p] (e :
  (p : b) = 0) (f : b →+* _) : ∃! g : WittVector p b →+* S, ∀ x, pdQuotientMk S (g x) =
  f (x.coeff 0) := have := h.complete; by
    by_cases! Subsingleton S
    · use .mk' 1 ?_ <;> aesop_cat
    have := @CharP.of_eq_zero _ _ (frobModPd.comp f).domain_nontrivial _ hp.out e
    exact .imp (fun _ a ↦ ⟨a, fun _ e ↦
      witt_hom_ext (congr($(@h.monoidHom_lift_bijective.1 (.comp ..) (.comp ..) (by aesop)) ·))⟩)
      ⟨(fontaineTheta ..).comp (map ((pthRoot ..).comp (lift _ _ _ (frobModPd.comp f)))),
      fun x ↦ congr(factor (by simp [h.p_mem_pdIdeal]) $(mk_fontaineTheta _)).trans
      ((by rcases f _; rfl : factor _ (frobModPd _) = f _ ^ p).trans (by simp [← f.map_pow]))⟩

omit h

omit [ThePrime p] in
/-- If a map κ: C → W of S-algebras is bijective modulo every power of p and the S-algebra X is
p-adically complete, then composition with κ is a bijection Hom(W, X) → Hom(C, X). -/
lemma IsBijOnCompletion.comp_bijective {C W X : CommAlg S} (κ : C ⟶ W) (c :
  IsBijOnCompletion p κ.hom.toLinearMap) (d : IsAdicComplete (span {(p : X)}) X) :
  Bijective (κ ≫ · : (W ⟶ X) → _) := have := isAdicComplete_over_base (S := S) d
  ⟨fun _ _ e ↦ hom_ext (toLinearMap_injective (c.linearMap_comp_bijective.1 congr($(e).hom'))),
    (c.linearMap_comp_bijective.2 ·.hom'.toLinearMap |>.elim fun G
    e ↦ have m x := @c.linearMap_comp_bijective.1 (G ∘ₗ .mulLeft _ x) (G x •
    G); by
      simp only [ext_iff, LinearMap.coe_comp, coe_toLinearMap, Function.comp_apply,
        toLinearMap_apply, LinearMap.mulLeft_apply, LinearMap.coe_smul, Pi.smul_apply,
        smul_eq_mul, LinearMap.smul_apply] at *
      use ofHom (.ofLinearMap G (by grind [e 1]) (m · fun t ↦
        by rw [mul_comm, m, mul_comm]; simp_all [← map_mul]))
      bound)⟩

instance : CoeSort (CrysTest S) Type := ⟨(·.obj)⟩

instance : HasUniqueDiv E := ⟨fun n a _ _ _ ↦
  E.property.regular.pow n ((E.property.p_mem_pdIdeal n).elim (by
      grind [congr(($(mul_factorial_pred a) : E))]))⟩

lemma CrysTest.p_eq_zero_mod_pdIdeal : (p : _ ⧸ pdIdeal E) = 0 :=
  eq_zero_iff_mem.2 E.property.p_mem_pdIdeal

variable (S) (J : Set T)

/-- For a subset J of T, the T-subalgebra of T ⊗_ℤ ℚ generated by the divided powers x^n/n! with
x in J and n ≥ 0. -/
def preEnvelope := adjoin T {(x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹ | (x ∈ J) (n)}

/-- The divided power envelope of T along J: the p-adic completion of `preEnvelope`, as a
p-torsion-free p-complete S-algebra. -/
abbrev Envelope : CrysTest S := ⟨.of S (PadicCompletion (preEnvelope J) p),
  isCompleteTorsionFree_completion fun _ _ h ↦ Subtype.ext
  (((isUnit_of_invertible ↑p).map includeRight).mul_left_cancel (by simpa using congr($(h).val)))⟩

/-- Universal property of the envelope: an S-algebra map h from T to a p-torsion-free p-complete
S-algebra B that sends J into the elements with divided powers factors uniquely through the
canonical map from T to the envelope of J. -/
lemma Envelope.existsUnique_lift {B} h (hJ : ∀ x ∈ J, h x ∈ pdIdeal _) : ∃! g : Envelope S J ⟶ B,
    g.hom.hom.comp (toAlgHom ..) = h := let := h.toRingHom.toAlgebra
  let F := (AlgEquiv.ofInjective _ (includeLeft_injective Int.cast_injective)).symm.toAlgHom.comp
    ((Subalgebra.inclusion (by exact Subalgebra.map_le.2 (adjoin_le fun y ⟨x, hx, n, e⟩ ↦ (hJ x hx
    n).imp fun c hc ↦ by simpa [← e, ← hc] using! (smul_tmul n ! c (n ! :
    ℚ)⁻¹).symm))).comp (subalgebraMap (preEnvelope J) (rTensor ℚ (ofId ..))))
  ((isBijOnCompletion_completion.comp_bijective (ofHom _) B.property.complete).existsUnique
    (ofHom (F.restrictScalars S))).elim fun G e H ↦
    ⟨⟨G⟩, ext (F.commutes' · ▸ congr($e _)),
        fun ⟨G⟩ e ↦ H G (hom_ext (ext fun x ↦ (IsLocalizedModule.surj
    ℤ⁰ (toAlgHom ℤ T _).toLinearMap x.val).elim fun ⟨t, n⟩ c ↦ zsmul_right_injective (coe_ne_zero n)
    (by simpa [↓← map_zsmul, (Subtype.ext c : n.val • x = ofId T _ t)] using! congr($e t)))) ▸ rfl⟩

/-- For a subset J of the S-algebra T and x in J, the image of x in the envelope E of T along J
lies in 𝔡(E): n! divides its n-th power for every n. -/
lemma Envelope.algebraMap_mem_pdIdeal (hx : x ∈ J) : algebraMap T (Envelope S J) x ∈ pdIdeal _ :=
  pdIdeal_le_comap (algebraMap (preEnvelope J) _)
  (⟨⟨_, subset_adjoin ⟨x, hx, ·, rfl⟩⟩, by ext; simp [natCast_def']⟩)

lemma powers_le_comap_powers (p : ℕ) {A B} [CommRing A] [CommRing B] (f : A →+* B) :
    .powers p ≤ (Submonoid.powers ↑p).comap f := by simp [Submonoid.powers_le]

/-- The ring S[1/p] obtained by inverting p in the ring S of a p-adic test. -/
abbrev PadicTest.GenericRing {p} [ThePrime p] (c : PadicTest) := Localization.Away (p : c.ProdRing)

lemma PadicTest.eq_zero_of_algebraMap_genericRing {p} [ThePrime p] (c : PadicTest) x (e :
  algebraMap c.ProdRing c.GenericRing x = 0) :
  x = 0 := (IsLocalization.Away.exists_of_eq _ (by simpa)).elim (c.isLeftRegular_p.pow · ·)

end

end GRH
