/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Finite
public import LeanPool.GeneralizedRiemannHypothesis.New.Patching.OnePrime
public import LeanPool.GeneralizedRiemannHypothesis.New.Selmer.RibetFirstOrder
public import LeanPool.GeneralizedRiemannHypothesis.Lib.GaloisRep.LocalGlobal.TypeFrobenius
public import LeanPool.GeneralizedRiemannHypothesis.Lib.LocalGL.TaylorWiles.AuxPlaceOperators

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Deformed trace at one auxiliary level bounds the denominator. At one deep auxiliary level the
trace to the old level is deformed in parameters, one per prime, tying tame inertia to Frobenius,
and the top coefficient of Ribet's Hecke element, a polynomial in them, clears the denominator of
the projection to lifts up to a known factor. Auxiliary tame level and first-order derivatives in
diamond operators occur in the literature in other settings. Related work: Wiles, The Iwasawa
conjecture for totally real fields, 1990; Lecouturier, Mazur–Tate conjecture for prime conductor,
2019; Dotto–Thorne, Residually reducible representations of rank 2, 2026.

Ties hold on forms and weak lifts do not move. At a suitable Frobenius element the Hecke polynomial
of a weak lift (an eigenform whose normalised Galois representation has the eigenvalue 1 at every
element) is a full string of roots times a factor integral once normalised, and with the chain
lemma this gives, at each added prime, an integral operator on forms under which the tie of inertia
to Frobenius holds and weak lifts do not move. The chain lemma follows from the spherical unitary
dual and Jacquet modules. Related work: Tadić, Spherical unitary dual of GL(n), 1986; Casselman,
Unramified principal series of p-adic groups I, 1980; Clozel–Harris–Taylor, Automorphy for some
l-adic lifts (Lemma 3.1.3, §3.4), 2008.

This file: Tie at each new prime; top coefficient of Ribet's element clears the projection's
denominator. -/

@[expose] public section

namespace GRH

open Function Nat Algebra ComplexOrder Fint Fintype Group Module MonoidHom Pi Polynomial Submodule

attribute [-instance] LinearMap.instLoewnerPartialOrder SetLike.GradeZero.instCommRing
  Subalgebra.normedCommRing SubfieldClass.toSubringClass

attribute [-simp] _root_.mul_apply

private lemma residue_sum_mul_eq {G R : Type*} [Group G] [Fintype G] [Semiring R]
    (r : G →* R) (g : G) : (∑ x, r x) * r g = ∑ x, r x := by
  rw [Finset.sum_mul]
  simp only [← map_mul]
  exact (mulRight_bijective g).sum_comp r

variable {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E} [Field E] [CMType E]
  [Algebra E Ω] {n} [Fintype n] [Nonempty n] {V κ J} [Fintype J] {ν c}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (ℓ ^ ν))
  (hQ : ∀ j, D.IsOffLevel (ℓ := ℓ) ![] (Q.w j))
  {N : Isotypic V κ → GalRep ℓ E n} {L : J → FinPlace E} [V.IsStd] [WeilData E] {a :
  _ →* EllAdicIntegers} (hN : ∀ x g, (N x g).val = algebraMap EllAdicIntegers (PadicAlgCl ℓ) (a g) •
  (x.galRep g).val) (ha : ∀ j, a (Q.frobData j).isPlaceOver.tameGenerator = 1)

omit [Fintype J] [Nonempty n] [V.IsStd] [WeilData E] in
/-- Testing on eigenvectors. Let ρ(Γ) consist of operators at w, g = f(· − k) − i·f, W = ∑_γ
g(c(γ))ρ(γ), b = B∘W. If r(x)z = s(x)Bz via ι for all nonzero z of a system x on which Γ
acts by ψ∘c, ψ(k) ≠ i, then W·r = b·s. -/
lemma BaseLevel.weightedSum_ext [Finite J] {j} {r s : D.heckeAlgebra Q.w}
  {Γ} [Group Γ] [Fintype Γ] {ρ : Γ →* D.integralEnd Q.w} {c g b} k i (B : _ →ₗ[ℂ] _)
  (hρ : ∀ g, ρ g ∈ D.localOps Q j)
  (hb : ∀ y,
  b.val y = B ((weightedSum ρ c g).val y)) (f : ZMod (ℓ ^ ν) → ℂ) (h : ∀ x (ψ : AddChar _ ℂ) z,
  z.val ∈ x.val.val → (∀ g, (ρ g).val z = ψ (c g).toAdd • z) → z.val ≠ 0 → ψ k ≠ i →
  ιℓ.symm (r.val x) • z.val =
  ιℓ.symm (s.val x) • B z) (e : ∀ x, f (x - k) - i * f x = g x := by simp) :
  weightedSum ρ c g * heckeAction r = b * heckeAction s := Subtype.ext (formEnd_ext fun x y hy ↦ by
  let T := ∑ g, (.proj ((c g).toAdd - k) - i • .proj (c g).toAdd : (_ → ℂ) →ₗ[ℂ] ℂ).smulRight
    ((ρ g).val y); ext1
  simpa [T, hb, weightedSum, e, Int.cast_smul_eq_zsmul, heckeAction, systemAction,
    diagOp_apply _ x hy, ← SetLike.mk_smul_mk, LinearMap.restrict_apply]
    using congr($(((AddChar.complexBasis _).ext fun ψ ↦ dite _ _root_.id fun o ↦ h x ψ⁻¹ _
    (by choose a q using hρ; simp [T, q, sum_mem, smul_mem, Isotypic.map_mem (a _).property hy])
    (fun
    g ↦ by simpa [T, Finset.smul_sum] using sum_equiv (.mulLeft g) _ _ (by simp [← ψ.map_add_eq_mul,
    smul_smul, mul_left_comm, mul_sub, add_sub])) (o ∘ by simp +contextual) (o <| by simp [← ·, T,
    sub_eq_neg_add, ψ.map_add_eq_mul]) : ιℓ.symm _ • (formsOfLevel _).subtype ∘ₗ T =
    ιℓ.symm _ • B ∘ₗ T)) f))

include hN

omit [Fintype J] in
/-- Let N_x(g) be a(g) times the Galois representation of x, for a character a with values in O.
Each coefficient of the characteristic polynomial of N_x(g), as a function of the system x,
lies in the Hecke algebra of level L. -/
lemma BaseLevel.charpoly_mem_heckeAlgebra [Finite J] g i :
  (N ·.val g |>.val.charpoly.coeff i) ∈ D.heckeAlgebra L := by
  simp_rw [hN, charpoly_smul_coeff]
  refine mul_mem (pow_mem (algebraMap_mem _ (a g)) _) (isClosed_heckeAlgebra.mem_of_tendsto
    (tendsto_pi_nhds.2 (·.property.elim fun _ ⟨m, h⟩ ↦ (Isotypic.attached_galRep m.1
    h).tendsto_charpoly_coeff ..)) (Filter.mem_inf_of_left (eventually_mostFrobenii
    (D.eventually_isOffLevel (L := L)) fun w ⟨_, _, k, h⟩ ↦ ?_)))
  conv => simp [-Int.cast_ite]
  exact mul_mem (intCast_mem ..) fun y e ↦ (formsOfLevel_le_of_eigensystem (N :=
    (heckeSplit (V.formTranslation κ) (isSplit_of_q_prime w.prime_q) _).eqLocus (diagOp _))
    (fun x f m ↦ by
      simp [diagOp_apply _ x m.1, by simpa [eigenformsAt] using h _ x.property m]; rfl)
    y.property).subst (localGroupAlgebra_le_endPreserving k (heckeFun_mem_localGroupAlgebra _
    (.id _)) _ e)

/-- The member x ↦ tr(P(N_x(h)) N_x(g)) of the Hecke algebra, where N_x is the Galois
representation of the system x twisted by the O-valued character a. -/
noncomputable def BaseLevel.traceElem (P : EllAdicIntegers[X]) (h g : Gal(Ω/E)) :
  D.heckeAlgebra L := ⟨fun x ↦ (aeval (N x h).val P *
  (N x g).val).trace, by simpa [aeval_eq_sum_range, Finset.sum_mul, Finset.sum_fn, neg_def, ←
  Matrix.trace_eq_neg_charpoly_coeff] using (sum_mem fun k _ ↦ (heckeAlgebra L).smul_mem
  (neg_mem (charpoly_mem_heckeAlgebra hN (h ^ k * g) (card n - 1))) (P.coeff k))⟩

omit hN [V.IsStd] [WeilData E] in
include hQ in
seal weightedSum in
attribute [-instance] Subalgebra.toCommRing in
private lemma BaseLevel.tie_sum_mul_eq_zero (j : J) {e t} (ht : t ≠ 0) (T : D.heckeAlgebra Q.w)
    (H : ∀ x, x.val ∈ D.Eigensystem ![] → T.val x ≠ 0 →
      HasRootString (x.val.heckePolyAt (Q.w j)) (e.map (algebraMap EllAdicIntegers ℂ)) (Q.w j).q
        (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t)
    (ϖ : (LocField (Q.w j))ˣ) (vϖ : Valued.v ϖ.val = WithZero.exp (-1))
    (K : Subgroup (GL (Fin (card n)) (ResField (Q.w j))))
    (b : K →* Multiplicative (ZMod (ℓ ^ ν))) (B : D.integralEnd Q.w)
    (hB : B ∈ D.localOps Q j) :
    let π := localFormRep V κ (Q.apart.star_ne j j)
    let ρ' := ((D.residueRep Q).comp (.mulSingle _ j)).comp K.subtype
    let p := X * e - (Q.w j).q ^ t.pred • e
    let G := p.comp (C (a (Q.frobData j).frob) * X)
    (∀ y, (B.val y).val = aeval (heckeCoset π.ρ proIwahori (diagGL (Pi.mulSingle 0 ϖ))) G
        (((weightedSum ρ' b 1).val y).val)) →
    (∀ y, (((weightedSum ρ' b 1).val y).val) ∈ levelSpace π.ρ proIwahori) →
    (heckeAction T * ∑ g, D.residueRep Q g) * B = 0 := by
  intro π ρ' p G eB k1
  have W := (hQ j).2.2.2
  obtain ⟨F, hF, hF'⟩ := V.exists_isUnitary_formTranslation κ; ext y : 3
  refine by_contra (hF _ · |>.ne' (congr(F _ ($((Commute.sum_right _ _ _ fun g _ ↦
    Submonoid.pi_mem_of_mulSingle_mem (H := (Submonoid.centralizer {_}).comap _) g (fun
    _ ↦ forall_eq.2 (localOps.commute_heckeAction (residueRep_mem_localOps hQ _) T)) _
    rfl).mul_right (localOps.commute_heckeAction hB _)).val
    y).val).trans (formsOfLevel_le_of_eigensystem (N := (F.flip _ ∘ₛₗ diagOp _).ker) (fun x w m ↦
    by_contra fun h ↦ ?_) (mem_baseLevel_iff_residueRep_fixed.2
    fun g ↦ by simpa using sum_equiv (.mulLeft g) _ _ (by simp)))))
  let ξ : Eigensystem Q.w := ⟨x.val, x.property.imp fun _ ↦
    .imp_left (.imp_right (formsOfLevel_base_le _ ·))⟩
  conv at h => simp [diagOp_apply _ ξ m.1, ← Finset.mul_sum]
  obtain ⟨hK, _, i, o⟩ :=
    hasHeckePolyAt_iff_localFormRep.1 (hasHeckePolyAt_of_mem_eigenformsAt (W _ x.property m) _)
  -- `w` is orthogonal to the image of `B` by the chain lemma, hence to `u`
  refine h.2 (sum_eq_zero _ fun g ↦ congr(F $(mem_baseLevel_iff_residueRep_fixed (y := ⟨_,
    formsOfLevel_base_le _ m.2⟩).1 m.2 g).val _).symm.trans ((hF' ..).trans ?_))
  erw [coe_subtype, eB, ← aeval_map_algebraMap ℂ]
  simpa [G, p, e.map_comp] using (chain_lemma ⟨hF, by tauto⟩ hK (h.2 <| by simp [·]) i o vϖ).2 _
    (((isUnit _).map a).map _).ne_zero _ _ (succ_pred ht ▸ H ξ x.property h.1 :) _ (k1 _)

include hQ ha

seal weightedSum in
attribute [-instance] Subalgebra.toCommRing in
omit hN ha [WeilData E] [V.IsStd] in
private lemma BaseLevel.localOpsOneInvariant (j : J) (ϖ : (LocField (Q.w j))ˣ)
    (vϖ : Valued.v ϖ.val = WithZero.exp (-1))
    (K : Subgroup (GL (Fin (card n)) (ResField (Q.w j))))
    (b : K →* Multiplicative (ZMod (ℓ ^ ν))) (G : EllAdicIntegers[X])
    (hK : ∀ g : Kw (Fin (card n)) (Q.w j),
      reduceGL g ∈ K ↔ g.val ∈ blockParahoric (min 1)) :
    let ρ := (D.residueRep Q).comp (.mulSingle _ j)
    let π := localFormRep V κ (Q.apart.star_ne j j)
    let ρ' := ρ.comp K.subtype
    (∀ (g : Kw (Fin (card n)) (Q.w j)) (hg : reduceGL g ∈ K) (y : D.formsOfLevel Q.w),
      π g.val y.val = (ρ' ⟨reduceGL g, hg⟩).val y) →
    (∀ y : D.formsOfLevel Q.w, ((weightedSum ρ' b 1).val y).val ∈ levelSpace π.ρ proIwahori) →
    ∀ B : D.integralEnd Q.w, (∀ y : D.formsOfLevel Q.w,
      (B.val y).val = aeval (heckeCoset π.ρ proIwahori (diagGL (Pi.mulSingle 0 ϖ))) G
        ((weightedSum ρ' b 1).val y).val) →
      ∀ p ∈ K, ρ p * B = B := by
  intro ρ π ρ' act k1 B eB
  refine reduceGL_surjective.forall.2 fun k m ↦ ?_
  ext y : 3
  simpa [eB, ρ, residueRep_mulSingle hQ k] using! (aeval_apply_smul_mem_of_le_comap (by
    use k1 y, fun c m ↦ by simpa [act ⟨c, m.1⟩ ((hK _).2 m)] using!
      congr($(mul_weightedSum ρ' b 1 _).val y)) (G.map (algebraMap ..)) _
    (heckeCoset_mem_parahoricEigenspace π vϖ (χ := 1))).2 _ ((hK _).1 m)

private lemma BaseLevel.diamond_trace_action (j : J) :
    let θ := Q.frobData j
    let ρ := (D.residueRep Q).comp (.mulSingle _ j)
    let π := localFormRep V κ (Q.apart.star_ne j j)
    ∀ (ε ϖ : (LocField (Q.w j))ˣ),
    localArtin (Gal(Ω/E)) θ.valRing θ.w ε =
      ⟦⟨_, θ.isPlaceOver.tameGenerator.property.1⟩⟧ →
    Valued.v ε.val = 1 → Valued.v ϖ.val = WithZero.exp (-1) →
    localArtin (Gal(Ω/E)) θ.valRing θ.w ϖ = ⟦⟨_, inv_mem_iff.1 θ.isFrob.1⟩⟧ →
    ↑ℓ ∉ (Q.w j).asIdeal →
    ∀ (K : Subgroup (GL (Fin (card n)) (ResField (Q.w j))))
      (b : K →* Multiplicative (ZMod (ℓ ^ ν)))
      (lg d : LocField (Q.w j) → Multiplicative (ZMod (ℓ ^ ν)))
      (γ : GL (Fin (card n)) (ResField (Q.w j))),
    (∀ (g : Kw (Fin (card n)) (Q.w j)),
      (reduceGL g ∈ K ↔ g.val ∈ blockParahoric (min 1)) ∧
      (∀ h : reduceGL g ∈ K, b ⟨reduceGL g, h⟩ = lg (g.val.val 0 0)) ∧
      b.transfer (reduceGL g) = d g.val.val.det ∧
      (g.val ∈ proIwahori → b.transfer (reduceGL g) = 1 ∧
        ∀ h : reduceGL g ∈ K, b ⟨reduceGL g, h⟩ = 1)) →
    b.transfer γ = d ε →
    let ρ' := ρ.comp K.subtype
    (∀ y : D.formsOfLevel Q.w, (∀ p : K, b p = 1 → b.transfer p = 1 → (ρ' p).val y = y) →
      y.val ∈ levelSpace π.ρ proIwahori) →
    ∀ (g : Gal(Ω/E)) (p : EllAdicIntegers[X]) (f : ZMod (ℓ ^ ν) → ℤ),
      weightedSum ρ b.transfer f *
        heckeAction (traceElem hN p θ.frob (θ.isPlaceOver.tameGenerator * g) -
          traceElem hN p θ.frob g) =
        (ρ γ - 1) * weightedSum ρ b.transfer f * heckeAction (traceElem hN p θ.frob g) := by
  intro θ ρ π ε ϖ tame εUnit vϖ frob l K b lg d γ hK hγ ρ' k0 g p f
  refine weightedSum_ext Q 0 0 ((formsOfLevel _).subtype ∘ₗ (ρ γ - 1).val)
    (residueRep_mem_localOps hQ) (fun _ ↦ rfl) (f ·) fun x ψ z m h o _ ↦ ?_
  simp [h, traceElem, hN _ θ.isPlaceOver.tameGenerator, ha, hγ,
    by simpa [← Units.coe_prod] using ((galRep_of_parahoric_type θ.isPlaceOver vϖ frob
      θ.isFrob εUnit tame (by simp) l m o 0 ⟨k0 z (by simp +contextual [h, ρ']), fun k m ↦
        by simpa [hK] using (residueRep_mulSingle hQ ⟨k, m.1⟩ _).symm.trans congr($(h _))⟩
      (by simp)).1 (X - ιℓ (ψ (d ε).toAdd) • 1) :)]
  module

omit hQ hN ha [Nonempty n] [V.IsStd] [WeilData E] in
private lemma BaseLevel.additive_hecke_weightedSum (j : J)
    (K : Subgroup (GL (Fin (card n)) (ResField (Q.w j))))
    (b : K →* Multiplicative (ZMod (ℓ ^ ν))) (operator : End ℂ (V.forms κ))
    (B : (ZMod (ℓ ^ ν) → ℤ) → D.integralEnd Q.w) :
    let ρ := (D.residueRep Q).comp (.mulSingle _ j)
    let action := ρ.comp K.subtype
    (∀ f (y : D.formsOfLevel Q.w),
      (B f |>.val y).val = operator (((weightedSum action b f).val y).val)) →
    ∃ B' : (ZMod (ℓ ^ ν) → ℤ) →+ D.integralEnd Q.w,
      (∀ f, B' f = B f) ∧ ∀ f (p : K), B' f * ρ p = B' (f <| · - (b p).toAdd) := by
  intro ρ action eB
  let B' : (ZMod (ℓ ^ ν) → ℤ) →+ D.integralEnd Q.w :=
    .mk' B fun _ _ ↦ by ext; simp [eB]
  refine ⟨B', fun _ ↦ rfl, fun f p ↦ ?_⟩
  change B f * ρ p = B (f <| · - (b p).toAdd)
  ext
  simpa [eB, weightedSum, -zsmul_eq_mul] using sum_equiv (.mulRight p) _ _ (by simp [action])

private lemma BaseLevel.frobenius_trace_action (j : J) (p : EllAdicIntegers[X]) :
    let θ := Q.frobData j
    let ρ := (D.residueRep Q).comp (.mulSingle _ j)
    let π := localFormRep V κ (Q.apart.star_ne j j)
    ∀ (ε ϖ : (LocField (Q.w j))ˣ),
    localArtin (Gal(Ω/E)) θ.valRing θ.w ε =
      ⟦⟨_, θ.isPlaceOver.tameGenerator.property.1⟩⟧ →
    Valued.v ε.val = 1 → Valued.v ϖ.val = WithZero.exp (-1) →
    localArtin (Gal(Ω/E)) θ.valRing θ.w ϖ = ⟦⟨_, inv_mem_iff.1 θ.isFrob.1⟩⟧ →
    ↑ℓ ∉ (Q.w j).asIdeal →
    ∀ (K : Subgroup (GL (Fin (card n)) (ResField (Q.w j))))
      (b : K →* Multiplicative (ZMod (ℓ ^ ν)))
      (lg d : LocField (Q.w j) → Multiplicative (ZMod (ℓ ^ ν))),
    (∀ (g : Kw (Fin (card n)) (Q.w j)),
      (reduceGL g ∈ K ↔ g.val ∈ blockParahoric (min 1)) ∧
      (∀ h : reduceGL g ∈ K, b ⟨reduceGL g, h⟩ = lg (g.val.val 0 0)) ∧
      b.transfer (reduceGL g) = d g.val.val.det ∧
      (g.val ∈ proIwahori → b.transfer (reduceGL g) = 1 ∧
        ∀ h : reduceGL g ∈ K, b ⟨reduceGL g, h⟩ = 1)) →
    lg ε = Multiplicative.ofAdd 1 →
    let ρ' := ρ.comp K.subtype
    (∀ y : D.formsOfLevel Q.w, (∀ p : K, b p = 1 → b.transfer p = 1 → (ρ' p).val y = y) →
      y.val ∈ levelSpace π.ρ proIwahori) →
    let G := p.comp (C (a θ.frob) * X)
    let operator := aeval (heckeCoset π.ρ proIwahori (diagGL (Pi.mulSingle 0 ϖ))) G
    ∀ (B : (ZMod (ℓ ^ ν) → ℤ) →+ D.integralEnd Q.w),
      (∀ f y, (B f |>.val y).val = operator ((weightedSum ρ' b f).val y).val) →
      ∀ (g : Gal(Ω/E)) (f : ZMod (ℓ ^ ν) → ℤ),
        let r q := traceElem hN q θ.frob (θ.isPlaceOver.tameGenerator * g) -
          traceElem hN q θ.frob g
        let shifted := (fun x ↦ f (x - (card n)!)) - f
        B shifted * heckeAction (r 1) = weightedSum ρ' b shifted * heckeAction (r p) := by
  intro θ ρ π ε ϖ tame εUnit vϖ frob l K b lg d hK hu ρ' k0 G operator B eB g f r shifted
  refine (weightedSum_ext Q (j := j) (r := r p) (s := r 1) (ρ := ρ')
    (card n)! 1 (operator.domRestrict _) (residueRep_mem_localOps hQ ·.val)
    (eB shifted) (f ·) (e := fun x ↦ by simp [shifted]) fun x ψ z m h _ different ↦ ?_).symm
  have nontrivial : ψ (lg ε).toAdd ^ (card n)! ≠ 1 := by
    simpa [hu, ← ψ.map_nsmul_eq_pow] using different
  have fixed := k0 z (by simp +contextual [h])
  have translation (k : GL (Fin (card n)) (LocField (Q.w j)))
      (hk : k ∈ blockParahoric (min 1)) :
      π k z.val = ψ (lg (k.val 0 0)).toAdd • z.val := by
    let integral : Kw (Fin (card n)) (Q.w j) := ⟨k, hk.1⟩
    have member : reduceGL integral ∈ K := (hK integral).1.2 hk
    exact (residueRep_mulSingle hQ integral z).symm.trans
      ((congrArg Subtype.val (h ⟨_, member⟩)).trans
        (congrArg (fun m : Multiplicative (ZMod (ℓ ^ ν)) ↦ ψ m.toAdd • z.val)
          ((hK integral).2.1 member)))
  have comparison :=
    hecke_eq_frob_on_parahoricEigenspace θ.isPlaceOver vϖ frob θ.isFrob εUnit tame
      (by simp) l m (fun u ↦ ψ (lg u).toAdd) (ψ.val_isUnit _).ne_zero nontrivial
      (G.map (algebraMap ..)) (M := (N x.val g).val) ⟨fixed, translation⟩
  simpa [r, traceElem, G, operator, π, ha, hN _ θ.isPlaceOver.tameGenerator, hN _ θ.frob,
    mul_sub, sub_mul, mul_assoc, aeval_comp, ← Algebra.smul_def, map_map,
    (RingHom.ext iota_ell_algebraMap : ιℓ.toRingHom.comp _ = _),
    -RingEquiv.toRingHom_eq_coe] using comparison.symm

omit hN ha [V.IsStd] [WeilData E] in
private lemma BaseLevel.exists_weightedHeckeOperator (j : J) {e t} (ht : t ≠ 0)
    (T : D.heckeAlgebra Q.w)
    (H : ∀ x, x.val ∈ D.Eigensystem ![] → T.val x ≠ 0 →
      HasRootString (x.val.heckePolyAt (Q.w j)) (e.map (algebraMap EllAdicIntegers ℂ)) (Q.w j).q
        (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t)
    (ϖ : (LocField (Q.w j))ˣ) (vϖ : Valued.v ϖ.val = WithZero.exp (-1))
    (K : Subgroup (GL (Fin (card n)) (ResField (Q.w j))))
    (b : K →* Multiplicative (ZMod (ℓ ^ ν)))
    (hK : ∀ g : Kw (Fin (card n)) (Q.w j),
      reduceGL g ∈ K ↔ g.val ∈ blockParahoric (min 1)) :
    let ρ := (D.residueRep Q).comp (.mulSingle _ j)
    let ρ' := ρ.comp K.subtype
    let π := localFormRep V κ (Q.apart.star_ne j j)
    let p := X * e - (Q.w j).q ^ t.pred • e
    let G := p.comp (C (a (Q.frobData j).frob) * X)
    let operator := aeval (heckeCoset π.ρ proIwahori (diagGL (Pi.mulSingle 0 ϖ))) G
    (∀ (k : Kw (Fin (card n)) (Q.w j)) (hk : reduceGL k ∈ K) (y : D.formsOfLevel Q.w),
      π k.val y.val = (ρ' ⟨reduceGL k, hk⟩).val y) →
    (∀ f y, ((weightedSum ρ' b f).val y).val ∈ levelSpace π.ρ proIwahori) →
    ∃ B' : (ZMod (ℓ ^ ν) → ℤ) →+ D.integralEnd Q.w,
      (∀ f (y : D.formsOfLevel Q.w), (B' f |>.val y).val =
          operator ((weightedSum ρ' b f).val y).val) ∧
      (∀ f (p : K), B' f * ρ p = B' (f <| · - (b p).toAdd)) ∧
      (∀ f, B' f ∈ D.localOps Q j) ∧
      (heckeAction T * ∑ g, D.residueRep Q g) * B' 1 = 0 ∧ ∀ p ∈ K, ρ p * B' 1 = B' 1 := by
  intro ρ ρ' π p G operator parahoric k1
  have weightedMem (f : ZMod (ℓ ^ ν) → ℤ) : weightedSum ρ' b f ∈ D.localOps Q j := by
    simp [weightedSum, ρ', ρ, sum_mem, mul_mem, residueRep_mem_localOps hQ]
  choose B hB eB using fun f ↦
    exists_localOps_aeval_hecke hQ (weightedMem f) (diagGL (Pi.mulSingle 0 ϖ)) G (k1 f)
  obtain ⟨B', agrees, translate⟩ := additive_hecke_weightedSum Q j K b operator B eB
  refine ⟨B', fun f y ↦ by rw [agrees]; exact eB f y, translate, fun f ↦ agrees f ▸ hB f, ?_, ?_⟩
  · rw [agrees]
    exact tie_sum_mul_eq_zero Q hQ j ht T H ϖ vϖ K b (B 1) (hB 1) (eB 1) (k1 1)
  · intro p hp
    rw [agrees]
    exact localOpsOneInvariant Q hQ j ϖ vϖ K b G hK parahoric (k1 1) (B 1) (eB 1) p hp

/-- Modulo ℓ^ν (after σ), with N the sum over GL_n(k_{w_j}), k = 2·n!, and e containing the Hecke
polynomials off the string where T ≠ 0: some F at w_j has cF(g − 1) = NZ, T·(full sum)·Z = 0; and
r = tr((τ_j − 1)g) has Nr = 0, kFr = kN·tr((φ_j − 1)e(φ_j)g).

Ties hold on forms and weak lifts do not move. -/
lemma BaseLevel.exists_tie j {e t} (ht : t ≠ 0) T (H : ∀ x, x.val ∈ D.Eigensystem ![] → T.val
    x ≠ 0 → HasRootString (x.val.heckePolyAt (Q.w j)) (e.map (algebraMap EllAdicIntegers ℂ))
    (Q.w j).q
  (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t) {R} [Ring R] (σ : _ →+* R) (hm :
  ((ℓ ^ ν : ℕ) : R) = 0) : let ρ := (D.residueRep Q).comp (.mulSingle _ j); let N := ∑ g, ρ g; ∃ F ∈
      D.localOps Q j, (∀ g, ∃ Z, σ (c • (F * (ρ g - 1))) = σ (N * Z) ∧ heckeAction T * (∑ g,
      D.residueRep Q g) * Z = 0) ∧ ∀ g, let r := σ (heckeAction (traceElem hN (X - 1) (Q.frobData
        j).isPlaceOver.tameGenerator g)); σ N * r = 0 ∧ (2 * (card n)!) • (σ F * r) = (2 * (card
        n)!) • (σ N * σ (heckeAction (traceElem hN ((X - 1) * e) (Q.frobData j).frob g))) := by
  intro ρ
  set θ := Q.frobData j
  obtain ⟨⟨ε, _, q, A, U⟩, ⟨_, _, l, W⟩, ϖ, vϖ, s⟩ :=
    θ.isPlaceOver.exists_localArtin_eq_tameGenerator, hQ j,
    θ.isPlaceOver.exists_localArtin_eq θ.isFrob 1
  let p := X * e - (Q.w j).q ^ t.pred • e
  choose K b lg d γ hK hu hγ bu using exists_line_stabilizer_log (card n) (Q.dvd_q_sub_one j) A
  let π := localFormRep V κ (Q.apart.star_ne j j); let ρ' := ρ.comp K.subtype; let G :=
    p.comp (C (a θ.frob) * X)
  have act {k} (m : k ∈ blockParahoric _) y : π k _ = (ρ' ⟨_, (hK ⟨k, m.1⟩).1.2 m⟩).val y :=
    (residueRep_mulSingle hQ ⟨k, _⟩ y).symm
  have k0 y (h : ∀ p, b p = 1 → b.transfer p = 1 → (ρ' p).val y = y) :
    ↑y ∈ levelSpace π.ρ proIwahori :=
    fun g ↦ by simp [act (proIwahori_le_blockParahoric (by omega) g.property), h, (hK _).2.2.2]
  have k1 f y := k0 _ fun p h _ ↦ congr($(mul_weightedSum ρ' b f p).val y).trans (by simp [h])
  let operator : End ℂ (V.forms κ) :=
    aeval (heckeCoset π.ρ proIwahori (diagGL (Pi.mulSingle 0 ϖ))) G
  have parahoric (k : Kw (Fin (card n)) (Q.w j)) (hk : reduceGL k ∈ K) (y : D.formsOfLevel Q.w) :
      π k.val y.val = (ρ' ⟨reduceGL k, hk⟩).val y := act ((hK k).1.1 hk) y
  obtain ⟨B', eB, translate, hB', annihilateB, invariantB⟩ :=
    exists_weightedHeckeOperator Q hQ j ht T H ϖ vϖ K b (fun k ↦ (hK k).1) parahoric k1
  let actionSum : D.integralEnd Q.w := heckeAction T * ∑ g, D.residueRep Q g
  have stableSum : ∀ g, actionSum * ρ g = actionSum := by
    intro g
    change (heckeAction T * ∑ g', D.residueRep Q g') *
      D.residueRep Q (Pi.mulSingle j g) = actionSum
    rw [mul_assoc]
    exact congrArg (heckeAction T * ·)
      (residue_sum_mul_eq (D.residueRep Q) (Pi.mulSingle j g))
  obtain ⟨Ψ, averaging⟩ := exists_higman_operator hQ (.comp (.mulSingle _ j) K.subtype)
    (fun _ ↦ by simp)
  have regular : IsSMulRegular (D.integralEnd Q.w) (card (GL (Fin (card n)) (ResField (Q.w j)))) :=
    fun _ _ h ↦ Subtype.ext (smul_right_injective _ card_ne_zero congr($h))
  have firstOrder := one_prime_first_order (ρ := ρ) (ac := heckeAction)
    (L := actionSum) (γ := γ) (n := c) (k := (card n)!) (Ψ := Ψ) σ hm b B' translate
    (D.localOps Q j).toSubring (residueRep_mem_localOps hQ) hB' localOps.commute_heckeAction
    averaging invariantB annihilateB stableSum regular bu
  refine firstOrder.imp fun F ↦ .imp_right (.imp_right ?_)
  intro h g u
  let P g : _ →+ D.heckeAlgebra Q.w := .mk' (traceElem hN · θ.frob g) (by simp [traceElem, add_mul,
    add_def])
  let r := P (θ.isPlaceOver.tameGenerator * g) - P g
  rw [(congr(σ (heckeAction $(by ext; simp [r, P, traceElem, sub_mul]))) : u =
    σ (heckeAction (r 1)))]
  -- where `GL n` acts through `det`, the tame generator is the diamond operator
  have hS p f : weightedSum ρ b.transfer f * heckeAction (r p) =
    (ρ γ - 1) * weightedSum ρ b.transfer f * heckeAction (P g p) :=
    diamond_trace_action Q hQ hN ha j ε ϖ q U vϖ s l K b lg d γ hK hγ k0 g p f
  have q_cast : ((Q.w j).q : R) = 1 := by
    obtain ⟨s, hs⟩ := Q.dvd_q_sub_one j
    calc
      ((Q.w j).q : R) = ((((Q.w j).q - 1) + 1 : ℕ) : R) :=
        congrArg (fun n : ℕ ↦ (n : R)) (Nat.sub_add_cancel (Q.w j).one_lt_q.le).symm
      _ = 1 := by rw [Nat.cast_add, Nat.cast_one, hs, Nat.cast_mul, hm, zero_mul, zero_add]
  have hFrob : ∀ f : ZMod (ℓ ^ ν) → ℤ,
      B' ((fun x ↦ f (x - (card n)!)) - f) * heckeAction (r 1) =
        weightedSum ρ' b ((fun x ↦ f (x - (card n)!)) - f) * heckeAction (r p) :=
    frobenius_trace_action Q hQ hN ha j p ε ϖ q U vϖ s l K b lg d hK hu k0 B' eB g
  have reducePolynomial :
      σ (heckeAction (P g p)) = σ (heckeAction (P g ((X - 1) * e))) := by
    simp only [p, sub_mul, one_mul, map_sub, map_nsmul]
    simp only [nsmul_eq_mul, Nat.cast_pow, q_cast, one_pow, one_mul]
  refine ⟨?_, (h hFrob (hS p)).trans ?_⟩
  · simpa [↓sub_mul, ↓mul_weightedSum, weightedSum] using congr(σ $(hS 1 1))
  · rw [reducePolynomial]
    rfl

attribute [-instance] Ideal.Quotient.isScalarTower IsScalarTower.to_smulCommClass
  Module.End.instDivisionRing Subalgebra.seminormedCommRing Subalgebra.smulCommClass_left

attribute [-simp] CompTriple.comp_eq map_pow map_smul _root_.mul_eq_zero smul_eq_zero

omit hN hQ ha [Nonempty n] [V.IsStd] [WeilData E] in
private lemma BaseLevel.exists_quotient_form_operator (Ψ : D.integralEnd Q.w)
    (hΨ : ∑ g, D.residueRep Q g⁻¹ * Ψ * D.residueRep Q g = c)
    (l y : D.formsOfLevel Q.w) (hl : l.val ∈ D.formsOfLevel ![])
    (T : D.heckeAlgebra Q.w)
    (agree : ∀ s : D.heckeAlgebra Q.w, T ∣ s → diagOp s.val l.val = diagOp s.val y.val) :
    ∃ (B : ModuleCat.{0} EllAdicIntegers)
      (σ : D.integralEnd Q.w →ₐ[EllAdicIntegers] End EllAdicIntegers B), ∃ z,
      ((ℓ ^ ν : ℕ) : End EllAdicIntegers B) = 0 ∧ ∀ s, T ∣ s →
    (σ (heckeAction s) (σ (∑ g, D.residueRep Q g) z) = 0 ↔ ∃ V : integralEnd _, ℓ ^ ν • V.val l =
    c • (heckeAction s).val y) :=
  let := Module.compHom (D.formsOfLevel Q.w) (D.integralEnd Q.w).val.toRingHom
  let e := LinearMap.toSpanSingleton ..
  ⟨.of EllAdicIntegers (_ ⧸ (ℓ ^ ν • e).range.comap e), lsmul .., mkQ _ Ψ, LinearMap.ext
    (Quot.ind ((Quotient.mk_eq_zero _).2 ⟨·, rfl⟩)), fun s ⟨_, h⟩ ↦ (Quotient.mk_eq_zero _).trans
    (exists_congr fun _ ↦ Eq.congr_right ((congrArg (heckeAction s).val (by
    simpa [← Equiv.sum_comp (.inv _) (D.residueRep Q), mem_baseLevel_iff_residueRep_fixed.1 hl]
      using congr(($hΨ).val l) : _ = c • l)).trans ((map_nsmul ..).trans
    (congrArg _ (Subtype.ext (agree s ⟨_, h⟩))))))⟩


omit hN ha [Nonempty n] [V.IsStd] [WeilData E] in
private lemma BaseLevel.exists_coefficient_operators (B : ModuleCat.{0} EllAdicIntegers)
    (σ : D.integralEnd Q.w →ₐ[EllAdicIntegers] End EllAdicIntegers B)
    (F : J → D.integralEnd Q.w) (hF : ∀ j, F j ∈ D.localOps Q j)
    (o : J →₀ ℕ) (ho : ∀ j, o j = 1) :
    let M (j : J) : D.localOps Q j := ∑ g, ⟨_, residueRep_mem_localOps hQ g⟩
    ∃ Θ : (J →₀ ℕ) → End EllAdicIntegers B,
      (∀ (t : D.heckeAlgebra Q.w) d z,
        σ (heckeAction t) (Θ d z) = Θ d (σ (heckeAction t) z)) ∧
      Θ o = ∑ g, σ (D.residueRep Q g) ∧
      (∀ d, ¬d ≤ o → Θ d = 0) ∧
      ∀ j t r d, σ (F j) * t = σ (M j) * r → σ (M j) * t = 0 →
        Θ d * t = Θ (d + Finsupp.single j 1) * r := by
  -- Θ d is the coefficient complementary to d of the family ∏ (M j + α j F j)
  let Φ := noncommPiCoprod (fun j ↦ (σ.comp (D.localOps Q j).val).toMonoidHom) fun i j h ⟨_, p,
    a⟩ ⟨_, q, b⟩ ↦ .map (by
    ext y : 3; simpa [*] using congr($(commute_of_mem_adjoin_of_forall_mem_commute q.property fun _
      ⟨_, m, e⟩ ↦ e ▸ (commute_of_mem_localGroupAlgebra p.property (by simp [Gf.mem_supportedOn.1 m,
      Q.apart.injective.ne h, Q.apart.star_ne])).symm) y)) σ
  have U j x : Φ x = _ * σ (x j) :=
    (by simpa [Φ, ← Pi.mulSingle.eq_1] using congr(Φ $(update_mul x 1 j 1 (x j))))
  let M j : D.localOps Q j := ∑ g, ⟨_, residueRep_mem_localOps hQ g⟩
  let S (d : J →₀ ℕ) j := [⟨_, hF j⟩, M j].getD (d j) 0
  let Θ := Φ ∘ S
  have cm t d z := by simpa using congr($(Commute.eq (b := Θ d) (commute_noncommPiCoprod _
    (fun _ ⟨_, x⟩ ↦ (localOps.commute_heckeAction x t).map σ) _)) z)
  have top : Θ o = ∑ g, σ (D.residueRep Q g) := by
    let multilinear : MultilinearMap (RingHom.id EllAdicIntegers)
        (fun j ↦ ↥(D.localOps Q j)) (End EllAdicIntegers B) :=
      MultilinearMap.mk' Φ (by intro m i x y; simp [U i, mul_add])
        (by intro m i c x; simp [U i, σ.map_smul_of_tower])
    refine .trans congr(Φ $(by simp [ho, M])) ((multilinear.map_sum fun _ g ↦
      ⟨_, residueRep_mem_localOps hQ g⟩).trans congr(∑ g, $(noncommPiCoprodEquiv.right_inv
      (σ.toMonoidHom.comp (D.residueRep Q))) g))
  have zero d (hd : ¬d ≤ o) : Θ d = 0 := (not_forall.1 hd).rec (by simp +contextual [Θ, U ·, S, ho])
  have step {j t r d} : σ (F j) * t = σ (M j) * r → σ (M j) * t = 0 → Θ d * t = Θ (d + .single j
      1) * r := by rcases h : d j with _ | _ | n <;> simp +contextual +unfoldPartialApp
      [Θ, S, U j, Function.update, mul_assoc, h]
  exact ⟨Θ, cm, top, zero, fun _ _ _ _ ↦ step⟩

omit hQ hN ha [Nonempty n] [V.IsStd] [WeilData E] in
private lemma BaseLevel.coefficient_map_pow_eq_zero (B : ModuleCat.{0} EllAdicIntegers)
    (σ : D.integralEnd Q.w →ₐ[EllAdicIntegers] End EllAdicIntegers B)
    (Ψ : D.integralEnd Q.w) (hΨ : ∑ g, D.residueRep Q g⁻¹ * Ψ * D.residueRep Q g = c)
    (F : J → D.integralEnd Q.w) (T : D.heckeAlgebra Q.w)
    (o : J →₀ ℕ) (Θ : (J →₀ ℕ) → End EllAdicIntegers B)
    (cm : ∀ (t : D.heckeAlgebra Q.w) d z, σ (heckeAction t) (Θ d z) =
      Θ d (σ (heckeAction t) z))
    (top : Θ o = ∑ g, σ (D.residueRep Q g))
    (zero : ∀ d, ¬d ≤ o → Θ d = 0) :
    let M (j : J) : D.integralEnd Q.w :=
      ∑ g : GL (Fin (card n)) (ResField (Q.w j)), D.residueRep Q (Pi.mulSingle j g)
    (∀ j t r d, σ (F j) * t = σ (M j) * r → σ (M j) * t = 0 →
      Θ d * t = Θ (d + Finsupp.single j 1) * r) →
    (∀ j (g : GL (Fin (card n)) (ResField (Q.w j))), ∃ Z,
      σ (c • (F j * (D.residueRep Q (Pi.mulSingle j g) - 1))) = σ (M j * Z) ∧
      heckeAction T * (∑ x, D.residueRep Q x) * Z = 0) →
    ∀ {k : ℕ}, o.degree < k → ∀ n d z, k ≤ d.degree + n →
      Θ o (σ (heckeAction T) z) = 0 → σ (heckeAction ((c ^ 2 • T) ^ n)) (Θ d z) = 0 := by
  intro M step h k minimum n d z e H
  let P : D.heckeAlgebra Q.w := c ^ 2 • T
  induction n generalizing d z with
  | zero =>
    have tooLarge : o.degree < d.degree := minimum.trans_le (by simpa using e)
    simp [zero d (fun le ↦ tooLarge.not_ge (Finsupp.degree_mono le))]
  | succ n ih =>
    let W := σ (heckeAction (P ^ n)) * Θ d * c
    have inv g : _ = _ := Submonoid.pi_mem_of_mulSingle_mem (H :=
      Submonoid.mk ⟨{g | W * σ (D.residueRep
      Q g) = W}, by simp +contextual [← mul_assoc]⟩ (by simp)) g fun j ↦ sub_eq_zero.1 (by
      obtain ⟨Z, k, l⟩ := h j (g j)
      rw [← _root_.mul_sub_one, mul_assoc, mul_assoc,
        step _ _ _ _ (by simpa [M, ← nsmul_eq_mul] using k)
        (by
          have sumFixed : M j * D.residueRep Q (Pi.mulSingle j (g j)) = M j := by
            simp only [M, Finset.sum_mul, ← map_mul, ← mulSingle_mul]
            exact (mulRight_bijective (g j)).sum_comp
              (fun a ↦ D.residueRep Q (Pi.mulSingle j a))
          have mapped : σ (M j) * σ (D.residueRep Q (Pi.mulSingle j (g j))) = σ (M j) := by
            rw [← map_mul, sumFixed]
          rw [Nat.cast_comm c (σ (D.residueRep Q (Pi.mulSingle j (g j))) - 1), ← mul_assoc,
            mul_sub, mul_one, mapped, sub_self, zero_mul])]
      ext; exact ih _ _ (by simpa [add_right_comm]) (by simpa [← top, cm] using congr(σ $l _)))
    have averaged : W * σ c = W * σ Ψ * Θ o := by
      rw [top, ← hΨ, map_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      simp only [map_mul, ← mul_assoc, inv]
    simpa [W, H, P, pow_succ, cm] using congr($averaged (σ (heckeAction T) z))

omit hQ hN ha [Nonempty n] [Fintype J] [V.IsStd] [WeilData E] [Algebra E Ω] in
private lemma BaseLevel.integrality_of_tied_operator [Finite J]
    (places : J → FinPlace E)
    (P A b v s : D.heckeAlgebra places) (k d κ : ℕ) (correction w : EllAdicIntegers)
    (hv : P ^ k - correction • A ^ k = b * v)
    (l : D.formsOfLevel places) (il : d • l.val ∈ ellIntegralForms)
    (y : D.formsOfLevel places) (hw : (ℓ : EllAdicIntegers) ^ ν = κ * correction * w)
    (annihilate : (heckeAction b).val y = 0)
    (V : D.integralEnd places) (hV : ℓ ^ ν • V.val l =
        c • (heckeAction (P ^ k * w • κ • s)).val y) :
    d • c • diagOp (A ^ k * s).val y.val ∈ ellIntegralForms := by
  have value : V.val l = c • (heckeAction (A ^ k * s)).val y := smul_right_injective _ NeZero.out
    (hV.trans (by
      simp [eq_add_of_sub_eq hv, add_mul, mul_rotate b, annihilate, AlgHom.map_smul_of_tower,
        ↓← cast_smul_eq_nsmul EllAdicIntegers, hw]
      module))
  simpa [-map_mul, value] using! V.property (d • l) il

/-- Given the string condition, the divisibility of ℓ^ν and Ribet's element with v(md) ≤ γ, some
eigenvalues s have v(m s(π)) ≤ γ and make c·s(y) integral for base forms y supported on 𝓧 agreeing
with an integral base form where p(b) ≠ 0.

Deformed trace at one auxiliary level bounds the denominator. -/
lemma BaseLevel.exists_diagOp_mem_ellIntegralForms (b : D.Eigensystem Q.w → PadicAlgCl ℓ) (p :
  EllAdicIntegers[X]) (𝓧 : Set (D.Eigensystem Q.w)) (π : 𝓧) e {t} (ht : t ≠ 0) (he :
  ∀ j (x : D.Eigensystem Q.w), x.val ∈ D.Eigensystem ![] → aeval (b x) p ≠ 0 → (∀ u : D.heckeAlgebra
  Q.w, u.val x = 0 → ‖u.val π‖ < 1) →
  HasRootString (x.val.heckePolyAt (Q.w j)) ((e j).map (algebraMap
  EllAdicIntegers ℂ)) (Q.w j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t) (hν :
  (2 * (card n)! : ℕ) * (p.coeff 0 * c ^ 2) ^ (card J + 1) ∣ ℓ ^ ν) {m γ} (rib : ∀ S 𝒥,
  IsTraceIdeal (S := S) (Y := D.Eigensystem Q.w) 𝒥 (N ·.val · |>.val) (ℓ ^ ν : EllAdicIntegers)
  (Q.frobData · |>.isPlaceOver.tameGenerator) (Q.frobData · |>.frob) (·) e → ∃ d,
  IsRibetElement 𝒥 b π d ∧ ellVal (m * d) ≤ γ) : ∃ s, ellVal (m * s π.val) ≤
  γ ∧ ∀ l ∈ D.formsOfLevel ![], ∀ d : ℕ, d • l ∈ ellIntegralForms → ∀ y ∈ D.formsOfLevel ![],
  (∀ s, (∀ x ∈ 𝓧, s x = 0) → diagOp s y = 0) → (∀ s, (∀ x, aeval (b x) p = 0 → s x = 0) →
  diagOp s l = diagOp s y) → d • c • diagOp s y ∈ ellIntegralForms := by
  choose u u₀ u₁ using @Subtype.prop _ (∃ u : heckeAlgebra _, u.val · = 0 ∧ 1 ≤ ‖u.val π.val‖)
  set k := _ + 1; let ψ := AlgHom.pi fun x : Eigensystem _ ↦ MvPolynomial.mapAlgHom (σ := J)
    ((evalAlgHom _ _ x).comp (D.heckeAlgebra Q.w).val)
  obtain ⟨_, ⟨⟨β, hβ⟩, ⟨_, f, rfl⟩, ⟨F, hI, hf⟩, h₅, rfl⟩, hP⟩ := rib ψ.range ⟨(span _ {z :
    MvPolynomial J (D.heckeAlgebra Q.w) | ∃ g, z = ℓ ^ ν • .C (traceElem hN 1 1 g) ∨ ∃ j, z =
    .C (traceElem hN (X - 1) (Q.frobData j).isPlaceOver.tameGenerator g) - .X j * .C
    (traceElem hN ((X - 1) * e j) (Q.frobData j).frob g)}).toAddSubmonoid.map ψ, by
    rintro ⟨_, a, rfl⟩ _ ⟨b, h, rfl⟩; use a * b, smul_mem _ a h, map_mul ..⟩ (by refine ⟨(⟨.X ·,
    ?_⟩), (⟨.C ⟨_, charpoly_mem_heckeAlgebra hN · ·⟩, ?_⟩), fun g ↦
    ⟨⟨_, subset_span ⟨g, .inl rfl⟩, ?_⟩, (⟨_, subset_span ⟨g, .inr ⟨·, rfl⟩⟩, ?_⟩)⟩⟩ <;> simp [ψ,
    traceElem, map_pow, Algebra.smul_def, funext_iff])
  lift b to D.heckeAlgebra Q.w using (funext
    (by simpa [ψ] using congr($hβ · |>.constantCoeff))).subst β.constantCoeff.property
  obtain rfl : F = .C b * f := by ext; simpa [ψ, mul_comm (f.map _)] using! congr(($hf _).coeff _)
  set o : J →₀ ℕ := Finset.sum ..
  let A := ∏ x, u x; let T := A * aeval b p; let P := c ^ 2 • T
  refine ⟨(A ^ k * f.coeff o :), (ellVal_le_ellVal (by
    conv => simp [A]
    grw [← u₁]
    simp
    rfl)).trans hP, fun l hl d il y hy m ey ↦ ?_⟩
  obtain ⟨⟨w, hw⟩, ⟨Ψ, hΨ⟩, v, hv⟩ := hν, exists_higman_operator hQ (.id _) injective_id,
    (Ideal.Quotient.eq_zero_iff_dvd b (P ^ k - (p.coeff 0 * c ^ 2) ^ k • A ^ k)).1 (by
    simp [P, T, map_pow, aeval_def, hom_eval₂, Algebra.smul_def]
    ring)
  lift l to D.formsOfLevel Q.w using formsOfLevel_base_le _ hl; lift y to D.formsOfLevel Q.w using
    formsOfLevel_base_le _ hy
  -- the module that l spans over the integral operators, modulo ℓ ^ ν
  obtain ⟨B, σ, z, hm, ker⟩ := exists_quotient_form_operator Q Ψ hΨ l y hl T
    (fun s ⟨_, h⟩ ↦ ey s.val (by simp +contextual [h, T, aeval_eq_sum_range]))
  choose F hF h hu using fun j ↦ exists_tie Q hQ hN ha j ht T (fun x h ↦ by
    simpa [T, A, _root_.mul_eq_zero, Finset.prod_eq_zero_iff, aeval_eq_sum_range, -not_exists,
      -Subtype.exists] using fun e f ↦ he j x h f fun v a ↦ not_le.1 (e ⟨_, u₀ ⟨x, v, a, ·⟩⟩)) σ hm
  generalize 2 * _ = κ at hw hu
  obtain ⟨Θ, cm, top, zero, step⟩ :=
    exists_coefficient_operators Q hQ B σ F hF o (by intro j; simp [o])
  have F2 := coefficient_map_pow_eq_zero Q B σ Ψ hΨ F T o Θ cm top zero
    (fun j t r d first second ↦ step j t r d (by simpa using first) (by simpa using second))
    h (k := k) (by simp [o, k])
  let L := ∑ d ≤ o,
    Θ d • (σ.comp heckeAction).toAddMonoidHom.comp (MvPolynomial.coeffAddMonoidHom d)
  have Lm e s : L (.monomial e s) =
    Θ e * σ (heckeAction s) := by simp +contextual [L, apply_ite, zero]
  -- the family kills the ideal
  simp only [sub_mul] at hu
  have K := closure_induction (p := fun F _ ↦ κ • L F = 0) (by simp) (by simp +contextual)
    (·.induction_on' (by
    rintro degree s _ ⟨g, rfl | ⟨j, rfl⟩⟩
    · simp [← MvPolynomial.monomial_zero', hm, Lm, mul_comm s,
        ↓nsmul_eq_mul' (_ : End ..), -nsmul_eq_mul]
    · conv =>
        simp [← MvPolynomial.monomial_zero', mul_sub, hm, Lm, MvPolynomial.X, mul_assoc,
          mul_comm s, sub_mul, ↓nsmul_eq_mul' (_ : End ..), -nsmul_eq_mul]
      have traceZero := (hu j g).1
      have traceZero' :
          (∑ x, σ (D.residueRep Q (Pi.mulSingle j x))) *
            σ (heckeAction (traceElem hN (X - 1) (Q.frobData j).isPlaceOver.tameGenerator g)) = 0 :=
        by
        simpa [map_sum] using traceZero
      have traceTie :
          ((κ : End EllAdicIntegers B) * σ (F j)) *
            σ (heckeAction (traceElem hN (X - 1) (Q.frobData j).isPlaceOver.tameGenerator g)) =
          ((κ : End EllAdicIntegers B) * ∑ x, σ (D.residueRep Q (Pi.mulSingle j x))) *
            σ (heckeAction (traceElem hN (X * e j - e j) (Q.frobData j).frob g)) := by
        simpa only [nsmul_eq_mul, ← mul_assoc, map_sum, one_mul, AlgHom.coe_toRingHom,
          MonoidHom.comp_apply, MonoidHom.mulSingle_apply] using (hu j g).2
      apply step
      · simpa [← κ.cast_comm, ← mul_assoc] using
          congrArg (fun operator ↦ operator * σ (heckeAction s)) traceTie
      · simp [← κ.cast_comm, ↓← mul_assoc, traceZero'])
    (by simp +contextual [add_mul, -Set.mem_ofPred_eq])) (smul_mem _ (.C v) hI)
  have mx s h : (heckeAction s).val y = 0 := Subtype.ext (m s h)
  have kill (v : B) : (ℓ ^ ν : ℕ) • v = 0 := by
    have action := congrArg (fun T : End EllAdicIntegers B ↦ T v) hm
    simpa only [natCast_apply_eq_smul, LinearMap.zero_apply] using action
  have killFactor (v : B) :
      (((p.coeff 0 * c ^ 2) ^ k) * w * (κ : EllAdicIntegers)) • v = 0 := by
    rw [mul_right_comm, mul_comm ((p.coeff 0 * c ^ 2) ^ k), ← hw, ← Nat.cast_pow,
      cast_smul_eq_nsmul]
    exact kill v
  have evaluateL (u : MvPolynomial J (D.heckeAlgebra Q.w)) :
      L u = ∑ d ≤ o, Θ d * σ (heckeAction (u.coeff d)) := by
    let eval : (MvPolynomial J (D.heckeAlgebra Q.w) →+ End EllAdicIntegers B) →+
        End EllAdicIntegers B := ⟨⟨fun F ↦ F u, rfl⟩, fun _ _ ↦ rfl⟩
    exact map_sum eval _ _
  let correction := (p.coeff 0 * c ^ 2) ^ k
  let polynomial : MvPolynomial J (D.heckeAlgebra Q.w) :=
    MvPolynomial.C (σ := J) v • (MvPolynomial.C b * f)
  have coeffSubtract d :
      polynomial.coeff d =
        P ^ k * f.coeff d - correction • (A ^ k * f.coeff d) := by
    simp only [polynomial, smul_eq_mul, ← mul_assoc, ← map_mul, MvPolynomial.coeff_C_mul]
    rw [mul_comm v b, ← hv, sub_mul, smul_mul_assoc]
  have termSubtract d :
      w • κ • (Θ d * σ (heckeAction (polynomial.coeff d))) =
        w • κ • (Θ d * σ (heckeAction (P ^ k * f.coeff d))) := by
    rw [coeffSubtract, map_sub, map_sub, mul_sub, smul_sub, smul_sub, sub_eq_self]
    rw [AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower, mul_smul_comm]
    ext vector
    simp only [LinearMap.smul_apply, LinearMap.zero_apply]
    rw [← cast_smul_eq_nsmul EllAdicIntegers, smul_smul, smul_smul,
      show w * (κ : EllAdicIntegers) * correction = correction * w * (κ : EllAdicIntegers)
        from by ac_rfl]
    exact killFactor ((Θ d * σ (heckeAction (A ^ k * f.coeff d))) vector)
  have weightedSumZero :
      w • κ • (∑ d ≤ o, Θ d * σ (heckeAction (P ^ k * f.coeff d))) = 0 := by
    have original : w • κ • L polynomial = 0 := by rw [show κ • L polynomial = 0 from K, smul_zero]
    simpa only [← Finset.smul_sum] using
      (calc
        (∑ d ≤ o, w • κ • (Θ d * σ (heckeAction (P ^ k * f.coeff d)))) =
            ∑ d ≤ o, w • κ • (Θ d * σ (heckeAction (polynomial.coeff d))) :=
          Finset.sum_congr rfl fun d _ ↦ (termSubtract d).symm
        _ = 0 := by simpa only [evaluateL, Finset.smul_sum] using original)
  have individual {d : J →₀ ℕ} (hd : d ∈ Finset.Iic o) (different : d ≠ o) :
      (Θ d * σ (heckeAction (P ^ k * f.coeff d))) z = 0 := by
    have test := (ker (T * f.coeff d) ⟨f.coeff d, rfl⟩).2 ⟨0, by
      simp [mx (f.coeff d) (h₅ ⟨·, ·⟩ |>.2 d ((Finset.mem_Iic.1 hd).lt_of_ne different))]⟩
    have tested : Θ o (σ (heckeAction T) (σ (heckeAction (f.coeff d)) z)) = 0 := by
      have joined : (σ (heckeAction (T * f.coeff d))) (Θ o z) = 0 := by
        rw [top]
        simpa only [map_sum] using test
      rw [cm, map_mul, map_mul, mul_apply_eq_comp] at joined
      exact joined
    have vanishes := F2 k d (σ (heckeAction (f.coeff d)) z) le_add_self tested
    rw [map_mul, map_mul, mul_apply_eq_comp]
    change Θ d (σ (heckeAction (P ^ k)) (σ (heckeAction (f.coeff d)) z)) = 0
    rw [← cm]
    exact vanishes
  have single :
      (∑ d ≤ o, (Θ d * σ (heckeAction (P ^ k * f.coeff d))) z) =
        (Θ o * σ (heckeAction (P ^ k * f.coeff o))) z :=
    Finset.sum_eq_single_of_mem o (Finset.mem_Iic.2 le_rfl) (fun _ ↦ individual)
  have selectedZero :
      w • κ • (Θ o * σ (heckeAction (P ^ k * f.coeff o))) z = 0 := by
    simpa only [LinearMap.smul_apply, LinearMap.zero_apply, LinearMap.sum_apply, single] using
      congrArg (fun M : End EllAdicIntegers B ↦ M z) weightedSumZero
  have chosenAction :
      (σ (heckeAction (P ^ k * w • κ • f.coeff o))) (Θ o z) = 0 := by
    rw [cm, ← cast_smul_eq_nsmul EllAdicIntegers κ (f.coeff o), mul_smul_comm, mul_smul_comm]
    simp only [AlgHom.map_smul_of_tower, LinearMap.smul_apply, LinearMap.map_smul]
    change w • κ • Θ o (σ (heckeAction (P ^ k * f.coeff o)) z) = 0 at selectedZero
    simpa only [← cast_smul_eq_nsmul EllAdicIntegers κ] using selectedZero
  have sumAt : σ (∑ g, D.residueRep Q g) = Θ o := (map_sum σ _ _).trans top.symm
  obtain ⟨V, e⟩ := (ker (P ^ k * w • κ • f.coeff o) (.mul_right (by simp [P, dvd_pow]) _)).1 (by
    rwa [sumAt])
  have annihilate : (heckeAction b).val y = 0 :=
    mx _ (h₅ ⟨·, ·⟩ |>.1)
  exact integrality_of_tied_operator Q.w P A b v (f.coeff o) k d κ correction w
    hv l il y hw annihilate V e

end GRH
