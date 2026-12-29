/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.SiegelWeil.Tower.LineGaussSum
public import LeanPool.GeneralizedRiemannHypothesis.Lib.SiegelWeil.Tower.ConstantTerm

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Tower property for the constant term of a theta lift along an isotropic line. In the literature
the lifted form is cuspidal, while here it is a character and the data are ramified. The isotropic
orbit survives as a Tate integral, so the constant term is the smaller lift times a factor whose
size is a ratio of Hecke L-values. Source: S. Rallis, On the Howe duality conjecture, Compositio
Math. 51 (1984), Thm I.1.1; unitary case C. Wu, Irreducibility of theta lifting for unitary groups,
J. Number Theory 133 (2013), Prop. 3.1.

This file: Constant term of lifted character equals smaller lift times explicit Hecke L-value
factor. -/

@[expose] public section

namespace GRH

open Complex Fintype MatMul MeasureTheory ProbabilityTheory Real SemilocalField Set Space WeilData
  MeasureTheory.Measure

attribute [-instance] DiscreteUniformity.instDiscreteTopology

attribute [-simp] card_punit card_unique Nat.cast_add θ_apply map_smul

variable {E} [Field E] [CMType E] {μ} (𝔠 : SplitTameChar E μ) (e : ℤ)

/-- The number (∏_{w ∈ S} Nw)^(e²) · ∏_{z=1}^{e} |L^S(z, ν)|², for a natural number e. -/
noncomputable def lValueProd S (ν : AutChar E) (e : ℕ) :=
  (∏ᶠ w ∈ S, FinPlace.q w : ℕ) ^ e ^ 2 * ∏ z ∈ .Icc 1 e, ‖ν.L S z‖ ^ 2

/-- For an integer e, the number Π(e): `lValueProd` at e for the character and places of 𝔠 if
e ≥ 0, its inverse at −e if e < 0. -/
noncomputable def lValueProdInt := lValueProd 𝔠.S 𝔠.ν e.toNat / lValueProd 𝔠.S 𝔠.ν (-e).toNat

private lemma lValueProd_pos (a : ℕ) : 0 < lValueProd 𝔠.S 𝔠.ν a := by
  unfold lValueProd
  rw [finprod_mem_coe_finset, Nat.cast_prod]
  apply mul_pos
  · exact pow_pos (Finset.prod_pos fun i _ ↦ by
      exact_mod_cast (zero_lt_one.trans i.one_lt_q)) _
  · refine Finset.prod_pos fun i hi ↦ sq_pos_of_ne_zero (norm_ne_zero_iff.2 ?_)
    exact 𝔠.hasWeight.L_ne_zero 𝔠.S.finite_toSet
      (fun h ↦ (𝔠.weight_pos (Classical.choice inferInstance)).ne' (congrFun h _))
      (by exact_mod_cast (Finset.mem_Icc.1 hi).1)

lemma lValueProdInt_pos : 0 < lValueProdInt 𝔠 e :=
  div_pos (lValueProd_pos 𝔠 _) (lValueProd_pos 𝔠 _)

variable [WeilData E] {n n' r r'} [Fintype n] [Fintype n'] [Fintype r] [Fintype r'] {s s' t t'}
  {W : Space E n s} {W' : Space E n' s'} {V : Space E r t} {V' : Space E r' t'} {b} [Fintype b] {ν :
  AutChar E} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit) [IsBaseAdapted A] [IsBaseAdapted X]

lemma rankTwist_eq_mul_of_splitting (A : W'.Splitting W b) : rankTwist ν n' = rankTwist ν n *
  upsilonU1 ^ card b := by simp [rankTwist, mul_assoc, pow_add, A.card_eq, Nat.add_mul_div_left]

omit [Fintype r'] in
/-- A datum f with real part v, the standard function `stdRowDatum` at the places of 𝔠 and the
vacuum elsewhere is fixed by the integral finite points k of U(V), when the character on
U(V) is ν⁻¹υ^⌊rk W/2⌋. -/
lemma pairWeil_stdRowDatum_eq_self [Finite r'] {𝔠 : SplitTameChar E μ} {c v z k f}
    (σ : r' ⊕ r ≃ n) (hz :
  IsIntMatrix O z) (hk : k ∈ Kf E r) (e : localDatum W V v (stdRowDatum σ 𝔠.χ z) 𝔠.readsAt = f) :
  pairWeil W V (rankTwist 𝔠.ν⁻¹ n) c (1, k) f = f := by
  let := Fintype.ofFinite r'
  erw [← e, 𝔠.readsAt.pairWeil_localDatum_of_mem_Kf (stdRowDatum_mem ..) (by simp) hk, ← map_smul,
    smul_name]
  congr!; convert (isPartner_stdRowDatum_stdColDatum σ hz).left_mul (g :=
    atPlaces _ k⁻¹) _ <;> cases mem_intGL.1 hk <;> simp_all [atPlaces,
    rankTwist, ↓← 𝔠.nu_det_of_mem_Kf (s := t), ← map_inv, mem_intGL, evalPlaces_mem_O]

local instance : LocallyCompactSpace (maxCompact E t) := inferInstance

omit [Fintype b] in
private lemma sourceTerm_zero_std_row (𝔠 : SplitTameChar E μ)
    (σ' : b ⊕ r' ≃ n') (v : PairFock E s' t') (y : Matrix b n (LocProd 𝔠.S)) :
    A.sourceTerm V' 0 (localDatum W' V' v
      (stdRowDatum σ' 𝔠.χ (y * (adaptedFrame 𝔠.readsAt A).I')) 𝔠.readsAt) = 0 := by
  let N := adaptedFrame 𝔠.readsAt A
  have slice := 𝔠.readsAt.sourceTerm_localDatum A V' (G := 0)
    (stdRowDatum_mem σ' 𝔠.χ (s := y * N.I')) 0 v fun w k ↦ by
      by_contra outside
      simpa [k, IntegralFrame.blocks_spec, N] using congr(N.K' *
        $((isPrimitiveMatrix_of_stdColDatum_ne_zero .one _
          (.trans_eq outside (ite_self 0))).2.choose_spec.2) * N.K)
  simpa [localDatum, namedVector, ← Pi.zero_def, N] using slice

omit [WeilData E] in
private lemma finite_tate_factor_translate (𝔠 : SplitTameChar E μ) (c : (𝔸f E)ˣ)
    (outside : ∀ w, star w ∉ 𝔠.S → c.val w = 1)
    (residue : evalPlaces 𝔠.S (star c.val) = ϖ.val) (a : 𝔸f E) :
    let f p a := ite (idem (conjClosure 𝔠.S)ᶜ * a ∈ Ô E)
      (invOnUnits 𝔠.χ (evalPlaces _ a) / invOnUnits 𝔠.χ (evalPlaces _ (star a) * p)) 0
    f ϖ.val a = f 1 (a * c) := by
  dsimp only
  have remaining : evalPlaces 𝔠.S c.val = 1 :=
    funext (outside _ <| 𝔠.star_notMem _ ·.property)
  simp +contextual [outside, residue, idem_mul_mem_Ô, remaining]

omit [Fintype b] in
private lemma integrable_large_cone (𝔠 : SplitTameChar E μ)
    (σ : b ⊕ r ≃ n) (v : PairFock E s' t') (hv : IsRapidDatum v)
    (y : Matrix b n (LocProd 𝔠.S)) (g : G E s) (β : Bool) {x : ℝ} (hx : 1 ≤ x) :
    let L h := θ _ ∘L pairWeil W V (rankTwist 𝔠.ν⁻¹ n) (rankTwist 𝔠.ν⁻¹ n) (g, h) ∘L
      (integrated _).flip (namedVector W V (stdRowDatum σ 𝔠.χ y) 𝔠.readsAt)
    Integrable (fun p : G E t × (maxCompact E t' × _) ↦ L p.1 (coneIntegrand A X μ β x v p.2))
      (V.quotMeasure.prod (haar.prod haar)) := by
  intro L
  have : TopologicalSpace.PseudoMetrizableSpace (G E t) := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace (G E t') := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace (maxCompact E t') :=
    TopologicalSpace.PseudoMetrizableSpace.subtype (maxCompact E t' : Set (G E t'))
  have : TopologicalSpace.PseudoMetrizableSpace ((NumberField.InfinitePlace E → ℂ)ˣ) :=
    inferInstance
  have continuousL : Continuous (L · ·).uncurry := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, L]
    fun_prop
  obtain ⟨m, i, -, H⟩ := stdRowDatum_mem σ 𝔠.χ, integrable_coneIntegrand A X μ β hx hv
  exact (pairTheta_decay_of_onto W V _ _ _ 𝔠.readsAt.disjoint_star (𝔠.readsAt.isSchwartzBruhat m)
      (fun _ ↦
    @m.2.2 _) 0).elim fun N ⟨Q, D, b⟩ ↦ (H Q).elim fun _ ⟨j, H⟩ ↦
    ((j.comp_snd _).norm.const_mul _).mono'
    (continuousL.comp_aestronglyMeasurable₂ (by fun_prop) i.1.comp_snd)
    (.of_forall fun p ↦ (mul_one _).ge.trans ((b _ _ _ ((H _).trans_lt eNorm_lt_top).ne).trans
    (by grw +useKAbstract [mul_right_comm, le_abs_self (D * _), H, toReal_eNorm]; simp)))

omit [Fintype b] in
private lemma large_cone_kernel_factor (𝔠 : SplitTameChar E μ) (σ : b ⊕ r ≃ n)
    (v : PairFock E s' t') (y₀ : Matrix b n (LocProd 𝔠.S)) (g : G E s)
    (l : Bool → ℂˣ) (γ : ℂ) (c : (𝔸f E)ˣ) (u principal : (𝔸 E)ˣ) (β : Bool)
    (s : ℝ) (d : ℕ) (hc : card n = 2 * d) (k : maxCompact E t') (h : G E t)
    (y : (NumberField.InfinitePlace E → ℂ)ˣ × (𝔸f E)ˣ)
    (outside : ∀ w, star w ∉ 𝔠.S → c.val w = 1)
    (residue : evalPlaces 𝔠.S (star c.val) = ϖ.val)
    (principalAbs : ideleAbs principal = 1) (principalChar : 𝔠.ν.baseChange.val principal = 1) :
    let q := 𝔠.readsAt
    let K := finIdeleIncl c⁻¹ * scaleIdele E
    let R := l β * γ * 𝔠.ν.baseChange.val K * (ideleAbs K ^ s : ℝ)
    let f (p : LocProd 𝔠.S) (a : 𝔸f E) := ite (idem (conjClosure 𝔠.S)ᶜ * a ∈ Ô E)
      (invOnUnits 𝔠.χ (evalPlaces _ a) / invOnUnits 𝔠.χ (evalPlaces _ (star a) * p)) 0
    let a := (_root_.cond β id star⁻¹)
      (principal⁻¹ * (y.1.map (.inl ..) * finIdeleIncl y.2 * finIdeleIncl c⁻¹ * scaleIdele E)) * u⁻¹
    let x : 𝔸 E := (principal.val * ite β (↑(a * u) : 𝔸 E) (star ↑(a * u)⁻¹)) *
      ↑(scaleIdele E)⁻¹
    let τ : ℝ := d - card r + ite β (s - 1) (-s)
    let P := pairWeil W V (rankTwist 𝔠.ν⁻¹ n) (rankTwist 𝔠.ν⁻¹ n) (g, h)
    let L := θ _ ∘L P ∘L (integrated _).flip (namedVector W V (stdRowDatum σ 𝔠.χ y₀) q)
    let v₀ := realPairWeil (fun w ↦ ↑(card n' / 2) + (-μ) w) 0 (1, k.val.1) v
    (L (lineTermReal A X β ↑y.1 v₀) * (∏ w, (y.1.val w / ↑‖y.1.val w‖) ^ (2 * μ w)) *
        (ideleAbs (y.1.map (.inl ..)) ^ s : ℝ)) *
        (R * (f 1 y.2.val * (HeckeChar.finPart 𝔠.ν.baseChange) y.2 * (finIdeleAbs y.2 ^ s : ℝ))) =
      (↑(ideleAbs a) : ℂ) ^ (card r + 1) *
        θ _ (((↑(√(ideleAbs u)) : ℂ) ^ (2 * card r + 2) /
          (𝔠.ν⁻¹.baseChange.val (a * u) * (↑(√(ideleAbs (a * u))) : ℂ) ^ (card n + ite β 0 2))) •
          P ((l β * γ * f ϖ.val x.2) • localDatum W V (lineTermReal A X β x.1 v₀)
            (stdRowDatum σ 𝔠.χ y₀) q)) * (ideleAbs (a * u) ^ τ : ℝ) := by
  intro q K R f a x τ P L v₀
  have translate (b : 𝔸f E) : f ϖ.val b = f 1 (b * c.val) :=
    finite_tate_factor_translate 𝔠 c outside residue b
  have conjugate (x : (𝔸 E)ˣ) : 𝔠.ν.baseChange.val (star x) = 𝔠.ν.baseChange.val x⁻¹ :=
    congr(𝔠.ν.val ⟨$(by simp [mul_comm]), _⟩)
  cases β <;>
    simp [↓translate, principalAbs, a, x, P, L, v₀, τ, R, K, hc, pow_mul,
      conjugate, pow_add, 𝔠.hasWeight.baseChange_apply_inf, HeckeChar.finPart, finIdeleAbs,
      mul_pow, rpow_add, rpow_sub, inv_rpow, rpow_neg, mul_rpow, ← ofReal_pow, principalChar]
  all_goals field_simp (disch := simp [rpow_def_of_pos])

/-- Removing a plane, large side: for standard data, the constant term along A of the theta
integral for (W′, V′) is γ times that for (W, V) with a cone integral as real datum, where
|γ|²Π(e) = CΠ(e+1), e = rk V − rk W/2, C free of 𝔠.

Known result: Tower property: constant term of a theta lift along an isotropic line. -/
lemma exists_constant_term_thetaLarge {b} [Finite b] σ' (σ : b ⊕ r ≃ n) (hn : 2 ∣ card n) μ : ∃ β,
  ∃ z ≥ 1, ∃ C, ∀ 𝔠 : SplitTameChar E μ, ∃ γ ≠ 0, ‖γ‖ ^ 2 * lValueProdInt 𝔠 (card r - card n / 2) =
  C * lValueProdInt 𝔠 (card r - card n / 2 + 1) ∧ ∀ v', IsRapidDatum v' → ∀ y₀, IsIntMatrix O y₀ →
  ∀ u g, u = 1 ∨ card r = card n → ∫ q, thetaLarge W' V' 𝔠 v' (stdRowDatum σ' 𝔠.χ (y₀ *
  (adaptedFrame 𝔠.readsAt A).I')) (lineRadical A q * A.levi (.scalar _ u, g)) ∂radicalMeasure = γ
  * thetaLarge W V 𝔠 (haar.prod haar)[coneIntegrand A X μ β z v'] (stdRowDatum σ 𝔠.χ y₀) g := by
  let := Fintype.ofFinite b
  obtain ⟨a, ⟨d, hc⟩, β, z, hz⟩ := @measurePreserving_prodAssoc, id hn, (Int.rec (⟨true, ·, rfl⟩)
    (⟨false, ·, by lia⟩) : ∀ e, ∃ β, ∃ z : ℕ, e = _root_.cond β ↑z (-↑z - 1)) (card r - card n / 2)
  let τ (β : Bool) x : ℝ := d - card r + ite β (x - 1) (-x)
  obtain ⟨⟨c₁, _, H₁⟩, ⟨l, H₃⟩, e, k, k'⟩ := exists_unfold_constant_term A X,
    exists_lineTerm_localDatum A σ' σ X,
    show τ β z.succ = 0 ∧ (1 : ℝ) ≤ z.succ ∧ (1 : ℝ) < z.succ + 1 by norm_cast +zetaDelta +beta; lia
  let j β : (𝔸 E)ˣ ≃ₜ* _ := _root_.cond β (.refl _)
    ⟨.inv _ * starMulAut, continuous_star.inv, continuous_inv.star⟩
  let ε β := (j β).trans {MulEquiv.prodUnits, Homeomorph.prodUnits with}
  choose ρ _ hε using fun β ↦ by
    have := (ε β).isHaarMeasure_map haar
    exact (⟨_, .nnreal_smul haar (haarScalarFactor_pos_of_isHaarMeasure
    ..).ne', by fun_prop, (isMulLeftInvariant_eq_smul ..).trans (prod_smul_right _).symm⟩ :
    ∃ ρ, IsHaarMeasure ρ ∧ MeasurePreserving (ε β) haar (haar.prod ρ))
  let η β := (ρ β).real (@idelesUnitOff E _ _ ∅ ∩ univ)
  refine ⟨β, _, k, ‖c₁ * η β * (l β).val * ideleAbs (scaleIdele E) ^ z.succ‖ ^ 2, fun 𝔠 ↦ ?_⟩
  obtain ⟨i, q, ⟨γ, hγ, H₃⟩, w, c, d₁, d₂, d₃ : ideleAbs (finIdeleIncl c)⁻¹ = _⟩ :=
    𝔠.hasWeight.isHeckeOfType, 𝔠.readsAt, H₃ 𝔠.readsAt
    𝔠.tameLocalChar, (lValueProdInt_pos 𝔠 z.succ).ne', exists_idele_star_eq_unif 𝔠
  set N := adaptedFrame q A
  let K := finIdeleIncl c⁻¹ * scaleIdele E
  let R β (s : ℝ) := l β * γ * 𝔠.ν.baseChange.val K * (ideleAbs K ^ s :)
  let f p a := ite (idem (conjClosure 𝔠.S)ᶜ * a ∈ Ô E)
    (invOnUnits 𝔠.χ (evalPlaces _ a) / invOnUnits 𝔠.χ (evalPlaces _ (star a) * p)) 0
  -- Tate's integral at the finite places
  choose U M Y using fun β ↦ i.tate_integral (conjClosure 𝔠.S) (f 1 ·) _ (ρ β) isOpen_univ ⟨⟩ (by
    unfold f; simp +contextual [invOnUnits, ↓isIntegralUnit_iff_v_eq_one, or_imp, idem_mul_mem_Ô,
      star_involutive.surjective.forall (p := (star · ∈ _ → _))])
    (by unfold f; simp +contextual [div_mul_eq_mul_div, 𝔠.invOnUnits_mul_div_star, idem_mul_mem_Ô])
    (by unfold f; simp +contextual [mem_Ô, evalPlaces, RingHom.pi, ↓idem_mul_mem_Ô])
  let coefficient : ℂ := (c₁ : ℂ) * (R β z.succ * (𝔠.ν.L 𝔠.S z.succ * η β))
  refine ⟨coefficient, (fun h ↦ ⟨fun e ↦ U β
    (by simpa [(lValueProdInt_pos ..).ne', η, *] using h.1), h⟩) (.symm ⟨?_, ?_⟩)⟩
  · intro v hv y₀ hs u g hu
    refine (.trans (integral_thetaIntegral_lineRadical A _ _
      (q.isTargetBounded hv (stdRowDatum_mem ..)) _)
      (H₁ _ _ _ _ |> fun H ↦ And.elim (H (by
        simp [rankTwist_eq_mul_of_splitting A, constTermAt_zero, A.sourceTerm_levi,
          sourceTerm_zero_std_row A 𝔠 σ' v y₀, N]) · |>.trans) ?_))
    extract_lets F T Θ₀ m at H
    let L h := θ _ ∘L pairWeil W V (rankTwist 𝔠.ν⁻¹ n) (rankTwist 𝔠.ν⁻¹ n) (g,
      h) ∘L (integrated _).flip (namedVector W V (stdRowDatum σ 𝔠.χ y₀) q)
    have key β ξ p : T β ξ p = θ _ _ := rfl
    simp_rw [F, (by simp : ∀ (x : G E s') (y k : G E t'), (x, y * k) = (x, y) * ((1, k.1, 1) * (1,
      ↑k.2))), ← rep_apply_apply, pairWeil_stdRowDatum_eq_self _ (hs.mul N.blocks_spec.2.1) (_ :
      maxCompact ..).property.2 rfl, pairWeil_integrated_right, rankTwist_eq_mul_of_splitting A,
      card_unit,
      pow_one, lineTerm_pairWeil_levi A X hu, spaceChar_rankTwist hn, H₃] at key
    let J β : _ ≃ principalAdeleUnits E := (_root_.cond β 1 (.inv _ * starMulAut.toEquiv)).trans
      (.ofInjective _ (Units.map_injective (@toAdele E ..).injective))
    have P β p : _ = ∑' ξ, T β (toAdele ξ) p := Units.val_injective.tsum_eq fun _ ↦ Ne.isUnit ∘
      mt (by simp [invOnUnits, key, ·])
    let Θ σ p := Θ₀ p * (ideleAbs (p.1.1 * u)).rpow σ
    let Z β x := (L · <| coneIntegrand A X μ β x v ·).uncurry
    have o β : Z β = _ := funext₂ fun x p ↦ (map_smul ..).trans (mul_rotate ..).symm
    have hI β x (h : 1 ≤ x) : Integrable (Z β x) (V.quotMeasure.prod _) :=
      integrable_large_cone A X 𝔠 σ v hv y₀ g β h
    have B (β : Bool) (s : ℝ) (h : 1 < s) : Integrable (Θ (τ β s)) m ∧ m[Θ (τ β s)] =
        R β s * (𝔠.ν.L 𝔠.S s * η β) * (V.quotMeasure.prod (haar.prod haar))[Z β s] := by
      refine (?_ : _ = Θ _) ▸ ((((a ..).prod (.id _)).comp ((a ..).symm.comp (.comp (.prod (.id _)
        ((hε β).comp (measurePreserving_orbitMeasure.mul_right _ (u / (j β).symm K))))
        ((a ..).comp ((measurePreserving_swap.comp (a ..)).prod (.id _)))))).fubini
        ((hI β s h.le).mul_prod ((M β s h).const_mul _))).imp (·.integral_prod_left)
        (by erw [·, ← Y β s h, mul_comm, ← integral_const_mul, ← integral_prod_mul])
      simp_rw [Θ, Θ₀, fun p ↦ (P _ p).trans (.trans ((tsum_lineTerm A X β).1 _) (P β p).symm), ←
        tsum_mul_left, ← tsum_mul_right, integral_count_eq_tsum, ← (J β).tsum_eq]
      congr! with ⟨⟨a, h⟩, k⟩ ξ
      simp only [MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk, MeasurableEquiv.symm_mk,
        Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Prod.swap, Function.comp_apply,
        Prod.map_apply, id_eq, ofReal_pow, rpow_eq_pow]
      have e : toAdele ξ.val = j β (J β ξ) := β.rec (eq_star_of_eq_star (star_toAdele _).symm) rfl
      generalize coordinates : ε _ _ = y
      rw [(by rw [← coordinates, (Units.ext (Prod.fst_mul_snd _) : (ε β _).1.map
        (.inl ..) * finIdeleIncl (ε β _).2 = j β _)]; simp [Subgroup.smul_def, mul_assoc, K] : a =
        (j β).symm ((j β (J β ξ))⁻¹ * (y.1.map (.inl ..) * finIdeleIncl y.2 * finIdeleIncl c⁻¹ *
        scaleIdele E)) * u⁻¹), (β.rec rfl rfl : ⇑(j β).symm = _root_.cond β id star⁻¹)]
      have principalAbs : ideleAbs (j β (J β ξ)) = 1 :=
        (congrArg ideleAbs (Units.ext e)).symm.trans (ideleAbs_toAdele ξ)
      have principalChar : 𝔠.ν.baseChange.val (j β (J β ξ)) = 1 :=
        𝔠.ν.baseChange.property _ ⟨_, e⟩
      rw [e, key, congrFun (o β) s]
      exact large_cone_kernel_factor A X 𝔠 σ v y₀ g l γ c u _ β s d hc k h y
        d₁ d₂ principalAbs principalChar
    have I := mellin_analytic_on_strip (μ := m) (T := Θ₀)
      (N := fun p ↦ ideleAbs (p.1.1 * u)) (by simp) (by fun_prop)
      (B false _ k').1.2 (B true _ k').1
    have a := I.1 0 (by clear * - e; grind)
    let upper : ℝ := z.succ + 1
    let interval := Icc (1 : ℝ) upper
    let leftValue (x : ℝ) := m[Θ (τ β x)]
    let rightValue (x : ℝ) :=
      R β x * (𝔠.ν.L 𝔠.S x * η β) * (V.quotMeasure.prod (haar.prod haar))[Z β x]
    have eqInterior : EqOn leftValue rightValue (Ioc 1 upper) :=
      fun x hx ↦ (B β x hx.1).2
    have leftContinuous : ContinuousOn leftValue interval :=
      I.2.1.comp (by unfold τ; split <;> fun_prop) fun _ ↦ by clear * -; grind
    have charNeOne := i.ne_one (by simp [↓funext_iff, (𝔠.weight_pos _).ne'])
    have LContinuous : ContinuousOn (fun x : ℝ ↦ 𝔠.ν.L 𝔠.S x) interval :=
      ((i.exists_hasPrimeDensity (by simp [Finite.star]) charNeOne).1.mono fun _ ↦ (·.1))
    have coneContinuous : ContinuousOn
        (fun x : ℝ ↦ (V.quotMeasure.prod (haar.prod haar))[Z β x]) interval :=
      o β ▸ (mellin_analytic_on_strip (by simp)
      (continuous_ideleAbs.comp (.units_map _ (.prodMk_left _))).snd'.snd'.measurable (o β ▸ hI β 1
        le_rfl).2 (o β ▸ hI β _ k'.le)).2.1
    have rightContinuous : ContinuousOn rightValue interval :=
      ((show ContinuousOn (R β) interval from by fun_prop (disch := simp)).mul
        (LContinuous.mul_const _)).mul coneContinuous
    have same := eqInterior.of_subset_closure leftContinuous rightContinuous Ioc_subset_Icc_self
      (by simp [interval, upper])
    have a' := same ⟨k, by simp [upper]⟩
    dsimp only [leftValue, rightValue] at a'
    rw [e] at a'
    simp only [Real.rpow_zero, Complex.ofReal_one, mul_one] at a
    have rpow_zero (p : ((𝔸 E)ˣ × G E t) × maxCompact E t') :
        (ideleAbs (p.1.1 * u)).rpow 0 = 1 := Real.rpow_zero _
    simp only [Θ, rpow_zero, Complex.ofReal_one, mul_one] at a'
    use a
    change (c₁ : ℂ) * m[Θ₀] = _
    rw [a']
    erw [← mul_assoc, integral_prod _ (hI β _ k)]
    change coefficient * _ = coefficient * _
    congr 1
    apply integral_congr_ae
    exact .of_forall fun h ↦ (L h).integral_comp_comm (integrable_coneIntegrand _ _ _ β k hv).1
  · cases β <;>
      simp [coefficient, hz, mul_pow, lValueProdInt, lValueProd, add_comm (1 : ℤ), R, K, d₃,
        Finset.prod_Icc_succ_top, ↓neg_add', ↓finprod_mem_coe_finset, card_ResField,
        ← 𝔠.S.prod_attach, hγ, TameLocalChar.ResidueRing, Nat.card_pi] at w ⊢ <;>
      field (disch := simp [w])

end GRH
