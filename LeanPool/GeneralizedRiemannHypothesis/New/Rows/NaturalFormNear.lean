/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Rows.Carrier
public import LeanPool.GeneralizedRiemannHypothesis.New.Exchange.GridModuli
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Fock.ReproducingFormula
public import LeanPool.GeneralizedRiemannHypothesis.New.Rows.SparseThetaSum

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Products of theta forms detect all good forms (see New.Rows.Separation).

Part of: The carrier: one fixed form under all twists (see New.Rows.Carrier).

This file: The carrier is non-zero, of level one, rapidly decreasing and holomorphic. Combinations
of twist-free theta forms approximate a fixed test function at points away from the cusps (first
minimum bounded below). -/

@[expose] public section

namespace GRH

open scoped WithCStarModule

open Finset Fintype Matrix NumberField Sum WeilData

variable {E} [Field.{0} E] [CMType E] [WeilData E] {m : ℕ} [NeZero m]

/-- Let m > 0 be even, and let E have a tame character of weight 0. Then `carrierForm` is rapidly
decreasing, automorphic of every level N, and holomorphic of weight 0 and 3m on the two blocks, for
some order with the positive block first.

The carrier: one fixed form under all twists. -/
lemma carrierForm_spec (he : Even m) {𝔪 c χ} (hc : IsTameFor (E := E) 𝔪 c 0 χ) :
  (∀ N, carrierForm E m ∈ rapidOfLevel (signedSpace ..) N)
  ∧ ∃ o, IsPosFirstOrder (1 ⊕ᵥ -1) o ∧ IsAdelicHol o (fun _ ↦ 0 ⊕ᵥ 3 * m) (carrierForm E m) := by
  obtain ⟨⟨n, _, _, _⟩, _, _, H⟩ := id hc, by simpa [classSum, Rat.smul_def, mul_sum,
    ← mul_assoc, ← funext_iff] using (stdClassSum_carrierXi_eq_carrierForm E he).choose_spec hc
  use fun _ ↦ H ▸ (one_mul _).subst (mul_sum_mem_rapidOfLevel fun _ ↦ (one_mul _).substr
    ⟨⟨⟨by fun_prop [modKernel], (pairThetaKer ..).theta_rat_mul, ⟨_, isOpen_Kf⟩, ?l⟩,
    isRapid_modKernel _ _ _ _ n (⟨_, ·.nonsing_inv_mul <| χ.apply_ne_zero_iff.1 ·⟩) _ _⟩,
    (funext <| ?l _ ·.property.1)⟩), (-1 - ·) ⊕ᵥ (·), ?q, H ▸ (.sum _ fun _ ↦ isAdelicHol_pairTheta
    (by simpa +arith using (prod_letterMinor_mem_holomorphicData ?q (@.inl _ (Fin m)) 0 _).2) ·)
  · simp [↓Subtype.forall', modKernel_mul_Kf_left, hc.apply_det, Pi.smul_def, mul_comm,
      χ.apply_eq_zero_iff]
  · simp [IsPosFirstOrder, Function.Injective]; lia

/-- For m > 0 the carrier `carrierForm`, the theta lift of the constant 1 from U(0, m) to U(2m,
m), is not identically zero. -/
lemma carrierForm_ne_zero : carrierForm E m ≠ 0 := by
  have c a := (realInner_realPairWeil_eq_holMinorsPi (E := E) (-1) (1 ⊕ᵥ -1) (∏ τ,
    letterMinor τ (@inr (Fin a) (Fin m)) id ^ a) (by aesop (add safe [prod_mem,
    sum_mem], simp [letterMinor, det_apply', pairSign])) (ν := 0) · 0 fun _ ↦ by
    simpa [linSubst_letterMinor (κ := -1) (elim_inr _ _) Function.injective_id, smul_pow] using
      prod_smul ..)
  have : CompactSpace (@USign (Fin m) _ (-1)) := (by simp [U] : USign _ = U 1).substr inferInstance
  apply mt (integral_eq_zero_of_lift_eq_zero (isSharp_modDatum _ 1 ?_ 0 (by subsingleton) ..)
    _ ?_ ?o ?_ · 0 ?o) <;> simp [Space.IsAutomorphic.mem_rapidFunctions, prod_eq_zero_iff, c,
    Space.petersson, holMinorsPi, holMinors, Heisenberg.IsVacuum.eq_zero_of_modelInner_self.mt,
    inr_injective, MeasureTheory.measureReal_univ_ne_zero, Function.injective_id,
    Space.isAutomorphic_const, NeZero.pos]

attribute [local simp] prod_smul HasHolGap IsKDominant pairSign smul_pow smul_smul

lemma Data.negIndex_posRowIndex_spec {P} {D : Data P} (j : D.LiftIndex) :
  ((negIndex j).Injective ∧ ∀ h, (posRowIndex j h).Injective) ∧
  (∀ a, padSigns j (negIndex j a) = -1) ∧ ∀ h a, padSigns j (posRowIndex j h a) = 1 := by
  refine ⟨⟨?_, fun _ ↦ ?_⟩, ?_, ?_⟩ <;> intro <;> intros <;>
    simp_all [negIndex, posRowIndex, basisVec] <;> split_ifs at * <;> simp_all [signsW] <;> grind

open Norms.L2Operator Data

private lemma linePoly_supported {P} {D : Data P} (j : D.LiftIndex) :
    linePoly j ∈ MvPolynomial.supported ℂ
      {p | realSigns D.E (homSigns (1 ⊕ᵥ -1) (padSigns j)) p = 1} := by
  have hr := D.negIndex_posRowIndex_spec j
  simp (maxDischargeDepth := 9) [linePoly, letterMinor, det_apply', prod_mem, mul_mem, pow_mem,
    sum_mem, hr]

private lemma linePoly_transform {P} {D : Data P} (j : D.LiftIndex)
    (u : GInf D.E ((1 : Fin (2 * D.m) → ℤˣ) ⊕ᵥ (-1 : Fin D.m → ℤˣ))) :
    linSubst (complexLinearPart (pairHomInf (s' := padSigns j) (u⁻¹, 1))) (linePoly j) =
      (∏ w, principalMinor (u w) (((1 : Fin (2 * D.m) → ℤˣ) ⊕ᵥ (-1 : Fin D.m → ℤˣ)) · = 1) ^
          (∑ h : Fin (D.posRank j), (untwistedAuxPair j).colsPlus w h) *
        principalMinor (u w) (((1 : Fin (2 * D.m) → ℤˣ) ⊕ᵥ (-1 : Fin D.m → ℤˣ)) · = -1) ^
          (card (DetIndex j w) + card (BigIndex j) + D.m)) • linePoly j := by
  have hr := D.negIndex_posRowIndex_spec j
  simp [linePoly, prod_pow_eq_pow_sum, -card_sum,
    linSubst_letterMinor (hr.2.2 _) inl_injective, linSubst_letterMinor hr.2.1 inr_injective]

private noncomputable def lineDegree {P} {D : Data P} (j : D.LiftIndex) : ℕ :=
  ∑ τ, ((∑ h : Fin (D.posRank j), 2 * (D.m * (untwistedAuxPair j).colsPlus τ h)) +
    D.m * (card (DetIndex j τ) + card (BigIndex j) + D.m))

private lemma linePoly_smul {P} {D : Data P} (j : D.LiftIndex) (c : ℝ)
    (x : D.Φ × (D.RowIndex ⊕ PadIndex j) × D.CarrierIndex → ℂ) :
    (linePoly j).eval (c • x) = (c : ℂ) ^ lineDegree j * (linePoly j).eval x := by
  simp [-sum_add_distrib, -prod_mul_distrib, linePoly, letterMinor, det_apply',
    ← Complex.coe_smul, -smul_eq_mul, ← smul_sum, ← pow_mul, ← pow_add, prod_pow_eq_pow_sum,
    lineDegree, Nat.mul_assoc]
  rfl

private lemma carrier_error_margin {P} (D : Data P) :
    2 * (5 * D.b) ^ (7 * D.nStar) * ((5 * D.b) ^ (7 * D.nStar) * 4 + 1) <
      (D.b ^ 12) ^ (2 * D.nStar) :=
  D.lt_of_hasLogBound
    (by grind [(D.le_of_hasLogBound : 1 + 7 * |↑(nStar D)| ≤ nStar D * D.logB)])

private lemma lineDegree_error_bound {P} {D : Data P} (j : D.LiftIndex) :
    100 * ((lineDegree j : ℝ) + 2 * ↑(2 * D.nStar)) / (D.b ^ 7 * D.x) ^ 2 ≤
      (D.b ^ 12)⁻¹ := by
  dsimp only [lineDegree]
  grw [Nat.cast_sum, sum_le_card_nsmul _ _ (2 * D.m * (5 * D.b)) fun w _ ↦ by
    grw [← two_mul_card_detIndex_add_le j w]
    norm_cast
    simp [← mul_sum]
    lia]
  simpa using D.le_of_hasLogBound

private lemma carrier_minimum_comparison {P} {D : Data P} (j : D.LiftIndex)
    (x : GRH.G D.E ((1 : Fin (2 * D.m) → ℤˣ) ⊕ᵥ (-1 : Fin D.m → ℤˣ)))
    (g : GRH.G D.E (D.signsW j.val))
    (hx : (√(5 * D.b * D.x₁))⁻¹ ≤ ((signedSpace ..).move x).firstMinimum)
    (hl : (√(5 * D.b * D.b ^ 23))⁻¹ ≤ ((D.spaceW j).move g).firstMinimum)
    (h4 : card D.CarrierIndex ≤ D.t) (n : card (D.RowIndex ⊕ PadIndex j) ≤ D.t)
    (w : InfinitePlace D.E) :
    let S := signedSpace D.E ((1 : Fin (2 * D.m) → ℤˣ) ⊕ᵥ (-1 : Fin D.m → ℤˣ))
    let T := (D.spaceW j).sum ((stdSpace D.E (Fin j.val)).neg.sum (stdSpace D.E (Fin (2 * D.m +
      (D.m - j.val)))))
    (D.b ^ 7 * D.x) * ‖Φ w ((D.N₁ : D.E) / ((D.piGBar ^ 2 : 𝓞 D.E) : D.E))‖ ≤
      √(2 * Real.pi * (Φ w (WeilData.j : D.E)).im) * ((S.move x).hom
        (T.move (G.sum (g, 1)))).firstMinimum := by
  intro S T
  have placeCount : 0 < numInfPlaces D.E := Fintype.card_pos
  have carrierCount : 0 < card D.CarrierIndex := Fintype.card_pos
  have targetCount : 0 < card (D.RowIndex ⊕ PadIndex j) := Fintype.card_pos
  have topCount := D.t_odd.pos
  have conductor : 0 < P.N₁ D.s := Nat.pos_of_ne_zero (NeZero.ne _)
  have discriminant := P.d_prime.pos
  grw [← firstMinimum_mul_le_hom _ P.cycloConductor_mem_different, Space.shortBasisConst,
    ← inf_le_firstMinimum_sum, ← G.sum.map_one, ← inf_le_firstMinimum_sum, ← ((stdSpace ..).move
    _).one_le_firstMinimum, ← ((stdSpace ..).neg.move _).one_le_firstMinimum, inf_idem,
    inf_of_le_left (by simp), ← hl, ← hx, h4, n, show ‖_‖ = (D.N₁ : ℝ) / D.gProd by
    simpa [sq, -Nat.cast_mul] using congr(D.N₁ / ‖Φ w $D.piGBar_mul_star‖)]
  · simpa [WeilData.j] using D.le_of_hasLogBound
  all_goals exact (S.move x).firstMinimum_pos.le

private lemma natural_sum_kernel {P} {D : Data P} (j : D.LiftIndex)
    (e : D.CarrierIndex ↪ D.FlatIndex)
    (Ψ : Matrix (D.RowIndex ⊕ PadIndex j) D.CarrierIndex (D.untwistedModulus 2).ResRing → ℂ)
    (f : Matrix D.CarrierIndex (BigIndex j) (D.untwistedModulus 2).ResRing → ℂ)
    (hf : (∑ u, f u • traceChar u) = fun x ↦
      Ψ x.toRows₁ * (Pi.single (inclMatrix _ e) 1 : _ → ℂ) x.toRows₂)
    (g : GRH.G D.E (D.signsW j.val)) (b : D.LineChoice)
    (cl : ∀ N, carrierForm D.E D.m ∈ rapidOfLevel (signedSpace ..) N) :
    let S := signedSpace D.E ((1 : Fin (2 * D.m) → ℤˣ) ⊕ᵥ (-1 : Fin D.m → ℤˣ))
    let T := (D.spaceW j).sum ((stdSpace D.E (Fin j.val)).neg.sum (stdSpace D.E (Fin (2 * D.m +
      (D.m - j.val)))))
    (∑ i, f i * fNatural j (i, b) g) =
      ∫ z, (carrierForm D.E D.m z *
        modKernel S T (upsilonU1 ^ D.m) (carrierChar j) (D.untwistedModulus 2) Ψ (linePoly j)
          z (G.sum (g, 1))) *
        modKernelI S (upsilonU1 ^ D.m) 1 (D.untwistedModulus 2)
          (Pi.single (inclMatrix _ e) 1)
          (pairedDetProd (fun x1 x2 x3 ↦ MvPolynomial.X (x1, x2, Sum.inl x3))
            fun w k ↦ ((D.shortRows (b.1, 0)).map (Φ w)).submatrix (b.2 w k) id)
          z b.1.out ∂S.quotMeasure := by
  intro S T
  simp only [fNatural]
  rw [← integral_mul_sum_const_mul fun t ↦
    mul_modKernel_mem_rapidOfLevel D.ideal_untwistedModulus_eq_span
      (hb := carrierChar_hasWeight j) (cl _) ..]
  congr with z
  simp only [mul_assoc]
  congr 1
  rw! (transparency := .all) [← modKernel_sum_right]
  simp only [mul_one]
  rw! (transparency := .all) [← hf]
  simp only [← modKernelBilin_apply, map_sum, map_smul, smul_eq_mul, LinearMap.sum_apply,
    LinearMap.smul_apply]
  rfl

private lemma natural_sum_reproduction {P} {D : Data P} (j : D.LiftIndex)
    (e : D.CarrierIndex ↪ D.FlatIndex)
    (Ψ : Matrix (D.RowIndex ⊕ PadIndex j) D.CarrierIndex (D.untwistedModulus 2).ResRing → ℂ)
    (f : Matrix D.CarrierIndex (BigIndex j) (D.untwistedModulus 2).ResRing → ℂ)
    (hf : (∑ u, f u • traceChar u) = fun x ↦
      Ψ x.toRows₁ * (Pi.single (inclMatrix _ e) 1 : _ → ℂ) x.toRows₂)
    (g : GRH.G D.E (D.signsW j.val)) (y : GInf D.E (D.signsW j.val))
    (c : D.LineChoice → ℂ)
    (cl : ∀ N, carrierForm D.E D.m ∈ rapidOfLevel (signedSpace ..) N) :
    let S := signedSpace D.E ((1 : Fin (2 * D.m) → ℤˣ) ⊕ᵥ (-1 : Fin D.m → ℤˣ))
    let T := (D.spaceW j).sum ((stdSpace D.E (Fin j.val)).neg.sum (stdSpace D.E (Fin (2 * D.m +
      (D.m - j.val)))))
    let 𝔪 := D.untwistedModulus 2
    let ι (y : GInf D.E (D.signsW j.val)) : GInf D.E (padSigns j) := (G.sum ((y, 1), 1)).1
    let ψ : GRH.G D.E (1 ⊕ᵥ -1) → ℂ := carrierForm D.E D.m *
      (fun z ↦ modKernel S T (upsilonU1 ^ D.m) (carrierChar j) 𝔪 Ψ (linePoly j) z
        (G.sum (g, 1) * (ι y, 1)))
    (∑ a : MemberIndex j, (c a.2 * f a.1) * fNatural j a (g * (y, 1))) =
      ∑ b, c b * ∫ z, ψ z *
        modKernelI S (upsilonU1 ^ D.m) 1 𝔪 (Pi.single (inclMatrix _ e) 1)
          (pairedDetProd (fun x1 x2 x3 ↦ MvPolynomial.X (x1, x2, Sum.inl x3))
            fun w k ↦ ((D.shortRows (b.1, 0)).map (Φ w)).submatrix (b.2 w k) id)
          z b.1.out ∂S.quotMeasure := by
  intro S T 𝔪 ι ψ
  rw! (transparency := .all) [Fintype.sum_prod_type_right (α₂ := D.LineChoice)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  let U := GRH.G D.E ((-1 : Fin j.val → ℤˣ) ⊕ᵥ
    (1 : Fin (2 * D.m + (D.m - j.val)) → ℤˣ))
  let embed : GRH.G D.E (D.signsW j.val) × U →* GRH.G D.E (padSigns j) := G.sum
  have groupArg : embed (g * (y, 1), 1) = embed (g, 1) * (ι y, 1) := by
    calc
      _ = embed ((g, 1) * ((y, 1), 1)) := congrArg embed (by simp)
      _ = _ := by
        rw [map_mul]
        congr 1
        exact Prod.ext rfl (by simp [embed, G.sum])
  exact (natural_sum_kernel j e Ψ f hf (g * (y, 1)) b cl).trans
    (by
      simp only [ψ, Pi.mul_apply, S, T, 𝔪]
      congr! 4
      rename_i z
      exact congrArg (modKernel S T (upsilonU1 ^ D.m) (carrierChar j) 𝔪 Ψ (linePoly j) z)
        groupArg)

private lemma carrier_reproducing_formula {P} {D : Data P}
    {order : D.CarrierIndex → ℤ} (ho : IsPosFirstOrder (1 ⊕ᵥ -1) order)
    (e : D.CarrierIndex ↪ D.FlatIndex) (x : GRH.G D.E (1 ⊕ᵥ -1)) :
    let ς (_ : D.Φ) : D.CarrierIndex → ℤ := -D.reducedHalfGap ⊕ᵥ card D.FlatIndex
    let S := signedSpace D.E ((1 : Fin (2 * D.m) → ℤˣ) ⊕ᵥ (-1 : Fin D.m → ℤˣ))
    MeasureTheory.Integrable (holMinorsPi (1 ⊕ᵥ -1) ς) →
    ∃ c : D.LineChoice → ℂ, ∀ ψ ∈ rapidOfLevel S (D.piGBar ^ 2),
      ∫ h, ψ (x * (h, 1)) * holMinorsPi (1 ⊕ᵥ -1) ς h =
        ∑ i, c i * ∫ g, ψ g * modKernelI S (upsilonU1 ^ D.m) 1 (D.untwistedModulus 2)
          (Pi.single (inclMatrix _ e) 1)
          (pairedDetProd (fun x1 x2 x3 ↦ MvPolynomial.X (x1, x2, Sum.inl x3))
            fun w k ↦ ((D.shortRows (i.1, 0)).map (Φ w)).submatrix (i.2 w k) id)
          g i.1.out ∂S.quotMeasure := by
  intro ς S integrable
  exact reproducing_formula_modKernel ho D.ideal_untwistedModulus_eq_span nonempty_modulus_places S
    (hasWeight_upsilonU1_pow D.m) .one (u := ς) (by simp [ς]) integrable (by simp; omega)
    e (prod_letterMinor_mem_holomorphicData ho (.trans .inl e) ..) _
    (fun p ↦ realPairWeil_mem_span_pairedDetProd (Y := D.shortRows (p, 0)) _
      (by simp [shortRows]) _ _) x

/-- For 1 ≤ j ≤ m and ν = `Data.nStar` there are a bounded K₀ and ε with 4ε(5b)^{7ν} + ε <
|K₀(1)| such that, whenever λ(g) ≥ (5b²⁴)^{−1/2} (`Space.firstMinimum`), some combination ∑_a
c_a(g)F♮_a(gy) of the `Data.fNatural` is within ‖y‖^{6ν}ε of K₀(y) for all archimedean y. -/
lemma Data.exists_fNatural_approx {P} {D : Data P} (j : D.LiftIndex) :
  ∃ (K₀ : _ → ℂ) (C ε : ℝ), 4 * ε * (5 * D.b) ^ (7 * nStar D) + ε < ‖K₀ 1‖ ∧ (∀ y, ‖K₀ y‖ ≤ C) ∧
  ∀ g, (√(5 * D.b * D.b ^ 23))⁻¹ ≤ ((D.spaceW j).move g).firstMinimum → ∃ c : _ → ℂ, ∀ y, ‖∑ a,
  c a * fNatural j a (g * (y, 1)) - K₀ y‖ ≤ maxOpNorm y ^ (6 * nStar D) * ε := by
  obtain ⟨hm, ⟨h4, n⟩, hr, b2, cl, _, ho, cH⟩ := (by simp [card_neg_signsW, j.property.2, *] :
    negCount (padSigns j) = D.m), (by simp [↓card_rowIndex]; grind : card D.CarrierIndex ≤ D.t ∧
    card (D.RowIndex ⊕ PadIndex j) ≤ D.t), negIndex_posRowIndex_spec j, D.nStar_bounds,
    carrierForm_spec D.m_even (isTameFor_twistedChi (c := 2) j 1)
  obtain ⟨⟨e⟩, ⟨eb, he, pb⟩, x, x0, xm, xl⟩ :=
    @Function.Embedding.nonempty_of_card_le D.CarrierIndex D.FlatIndex _ _
    (by simp; omega), (@exists_eq_left _ (AutChar.HasWeight _ · 1) _).2 (carrierChar_hasWeight j),
    exists_near_max (5 * D.b) D.x₁ ho (by simp; grind) (by simpa [Real.exp_nonneg] using
    D.le_of_hasLogBound) D.le_of_hasLogBound D.le_of_hasLogBound P.star_sqrtNegDInE
    (by simpa [P.d_prime.pos] using D.le_of_hasLogBound) (cl _) cH carrierForm_ne_zero
  let ς (_ : D.Φ) : D.CarrierIndex → ℤ := -D.reducedHalfGap ⊕ᵥ card D.FlatIndex
  have pe := realInner_realPairWeil_eq_holMinorsPi (1 ⊕ᵥ -1) (padSigns j) (linePoly j)
    (linePoly_supported j) (fun _ ↦ D.m) eb (linePoly_transform j)
  extract_lets v k C at pe
  let ι y : GInf D.E (padSigns j) := (G.sum ((y, 1), 1)).1
  have ⟨J, H⟩ := integral_mul_holMinorsPi_le (m := nStar D) (B := 5 * D.b) (by grw [h4])
    D.le_of_hasLogBound D.le_of_hasLogBound ho (w := ς) (k := k) (by simp [ς]) (by simp [k])
    (by simp [ς, reducedHalfGap]; lia) (by
      as_aux_lemma =>
        simp [k, -Nat.cast_sum]
        grind [reducedHalfGap])
    fun w i ↦ by grw [← two_mul_card_detIndex_add_le j w]; clear * - hm; norm_cast; grind
  have integrable : MeasureTheory.Integrable (holMinorsPi (1 ⊕ᵥ -1) ς) := by
    let signs := (1 : Fin (2 * D.m) → ℤˣ) ⊕ᵥ (-1 : Fin D.m → ℤˣ)
    have bound (u : GInf D.E signs) : ‖(1 : ℂ)‖ ≤ 1 * maxOpNorm u ^ (0 : ℕ) := by
      simp only [norm_one, pow_zero, mul_one, le_refl]
    have result := H (fun _ ↦ 1) continuous_const 1 0 (Nat.zero_le _) bound
    exact (show (fun _ ↦ (1 : ℂ)) * holMinorsPi (1 ⊕ᵥ -1) ς =
      holMinorsPi (1 ⊕ᵥ -1) ς by funext u; exact one_mul _) ▸ result.1
  obtain ⟨v0, _, _, _, c, hc⟩ := RingOfIntegers.coe_ne_zero_iff.2 (pow_ne_zero 2 D.piGBar_ne_zero),
    NeZero.ne D.cycloConductor, D.t_odd.pos, ((signedSpace ..).move x).firstMinimum_pos,
    carrier_reproducing_formula ho e x integrable
  have key {A b} N l (h : ∀ u, ‖A u‖ ≤ b * maxOpNorm u ^ N) (a :
    Continuous A := by fun_prop [modKernel]) := H
    _ ((cH x).continuous.fun_mul a) _ N l fun u ↦ by grw [norm_mul, xm, h, mul_comm, mul_right_comm]
  choose _ _ _ l a r using (isUnitaryRep_detTwist (ε :=
    realSigns D.E (homSigns (n := D.CarrierIndex) (1 ⊕ᵥ -1) (padSigns j)))
    (f := .id _) (γ := 0) (one_mul _).ge).exists_innerProductSpace
  simp only [detTwist_apply, zpow_ofNat, pow_zero, MonoidHom.id_apply,
    one_smul, Subtype.forall] at r
  have k0 y :=
    key (A := (C · y)) 0 bot_le fun _ ↦ by
      simp only [realPairWeil, zpow_natCast, _root_.zpow_neg, prod_mul_distrib, prod_inv_distrib,
        MonoidHom.coe_mk, OneHom.coe_mk, smul_apply, ← a, map_smul,
        CStarModule.inner_smul_right, Complex.norm_mul, norm_prod, norm_pow, U.norm_det,
        one_pow, prod_const_one, norm_inv, norm_zpow, _root_.one_zpow, inv_one, mul_one,
        one_mul, pow_zero, C]
      grw [norm_inner_le_norm, r]
  have e1 := IsHolOfWeight.integral_mul_conj_holMinorsPi (u := k) ho (by simp [k]) (by
    as_aux_lemma =>
      convert ((cH x).mul ho.1 (isHolOfWeight_holMinorsPi (u := ς) ho (by simp [ς]))).mul ho.1
        (.sum (T := {0}) ![C 1 1] fun _ ↦ isHolOfWeight_holMinorsPi ho (u := v) (by simp [v]))
      ext w (_ | _) <;> simp [ς, v, k, he, hm, ← card_detIndex_add_bigCharExp j] <;> omega)
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, cons_val_fin_one, sum_const,
    card_singleton, one_smul, Pi.mul_apply, mul_assoc _ (C .. * _), ← pe,
    mul_right_comm _ _ (C ..), Prod.mk_one_one, mul_one, holMinorsPi_one] at e1
  let K y := ∫ h, carrierForm D.E D.m (x * (h, 1)) * C h (ι y) * holMinorsPi (1 ⊕ᵥ -1) ς h
  let vec := polyVector (realSigns D.E (homSigns (1 ⊕ᵥ -1) (padSigns j))) (linePoly j)
  let integralSquare := ∫ h, ‖holMinorsPi (1 ⊕ᵥ -1) k h‖ ^ 2
  let majorant := 2 * ‖carrierForm D.E D.m x‖ * (5 * D.b) ^ (7 * nStar D) * integralSquare
  let degree := lineDegree j
  let ε := (100 * ((degree : ℝ) + 2 * ↑(2 * nStar D)) / (D.b ^ 7 * D.x) ^ 2) ^
      (2 * nStar D) * (‖realInner vec vec‖ * majorant)
  let boundConstant := ‖l vec‖ * ‖l vec‖ * (2 * ‖carrierForm D.E D.m x‖) *
    (5 * D.b) ^ (7 * nStar D) * integralSquare
  refine ⟨K, boundConstant, ε, ?_, fun y ↦ (k0 (ι y)).2, ?_⟩
  · dsimp only [K, ε, majorant, vec, integralSquare, degree, lineDegree]
    grw [show ι 1 = 1 by simp [ι], e1 (k0 _).1, (?_ : _ / _ ≤ (D.b ^ 12)⁻¹)]
    · simp [C, abs_of_pos J, field, ← a, linePoly]
      field_simp [prod_eq_zero_iff, hr, inl_injective, inr_injective]
      exact carrier_error_margin D
    · exact lineDegree_error_bound j
  · intro g hl
    let S := signedSpace D.E ((1 : Fin (2 * D.m) → ℤˣ) ⊕ᵥ (-1 : Fin D.m → ℤˣ))
    let T := (D.spaceW j).sum ((stdSpace D.E (Fin j.val)).neg.sum (stdSpace D.E (Fin (2 * D.m +
      (D.m - j.val)))))
    let 𝔪 := D.untwistedModulus 2
    obtain ⟨Ψ, hΨ⟩ := norm_modKernel_sub_realInner_le (S := S) (g := x)
      (𝔪 := 𝔪) T (hasWeight_upsilonU1_pow _) pb
      (div_ne_zero (NeZero.ne (D.N₁ : D.E)) v0)
      (by simpa [𝔪, Modulus.reduction_eq_zero_iff, ideal_untwistedModulus_eq_span,
        Ideal.mem_span_singleton, ↓dvd_def, -Subtype.forall, ← mul_assoc,
        mul_right_comm _ α.val, ← map_pow, ← map_mul, -Nat.cast_mul, ↓div_mul_cancel₀ _ v0,
        -Subtype.exists] using! fun z : Ô D.E ↦ mul_right_comm _ _ z.val ▸
        mul_mem P.N₁_mul_α_mem z.property)
      (.sum (g, 1)) (D.b ^ 7 * D.x) (2 * nStar D) (HasLogBound.pos D)
      (carrier_minimum_comparison j x g (xl _ le_rfl) hl h4 n)
      (by grw [card_prod, card_prod, h4, n]; use D.nat_lt_of_hasLogBound) (linePoly j) rfl degree
      (linePoly_smul j)
    obtain ⟨f, hf⟩ := exists_sum_smul_addChar_trace_eq
      (D.untwistedModulus 2).isPrimitive_primAddChar
      (fun x ↦ Ψ x.toRows₁ * (Pi.single (inclMatrix _ e) 1 : _ → ℂ) x.toRows₂)
    refine ⟨fun a ↦ c a.2 * f a.1, fun y ↦ ?_⟩
    obtain ⟨i, q⟩ := key _ (by omega) (hΨ · (ι y)) (by
      apply Continuous.sub
      · fun_prop [modKernel]
      · change Continuous (C · (ι y))
        fun_prop)
    have opNorm : maxOpNorm (ι y) ≤ maxOpNorm y := by
      simp [ι, G.sum, U.sum, pi_norm_le_iff_of_nonempty, one_le_maxOpNorm,
        norm_le_pi_norm (y · |>.val.val)]
    let ψ : GRH.G D.E (1 ⊕ᵥ -1) → ℂ := carrierForm D.E D.m *
      (fun z ↦ modKernel S T (upsilonU1 ^ D.m) (carrierChar j) 𝔪 Ψ (linePoly j) z
        (G.sum (g, 1) * (ι y, 1)))
    have rapid : ψ ∈ rapidOfLevel S (D.piGBar ^ 2) :=
      mul_modKernel_mem_rapidOfLevel D.ideal_untwistedModulus_eq_span (hb := pb) (cl _) ..
    have reproduce := hc ψ rapid
    let kernel (h : GInf D.E (1 ⊕ᵥ -1)) :=
      modKernel S T (upsilonU1 ^ D.m) (carrierChar j) 𝔪 Ψ (linePoly j) (x * (h, 1))
        (G.sum (g, 1) * (ι y, 1))
    let base (h : GInf D.E (1 ⊕ᵥ -1)) := carrierForm D.E D.m (x * (h, 1))
    let error (h : GInf D.E (1 ⊕ᵥ -1)) := base h * (kernel h - C h (ι y)) *
      holMinorsPi (1 ⊕ᵥ -1) ς h
    let model (h : GInf D.E (1 ⊕ᵥ -1)) := base h * C h (ι y) * holMinorsPi (1 ⊕ᵥ -1) ς h
    have split : (∫ h, ψ (x * (h, 1)) * holMinorsPi (1 ⊕ᵥ -1) ς h) =
        ∫ h, error h + model h := by
      congr 1
      funext h
      simp only [ψ, Pi.mul_apply, error, model, base, kernel]
      ring
    have sumEq := MeasureTheory.integral_add (f := error) (g := model) i (k0 (ι y)).1
    have sumIdentity := natural_sum_reproduction j e Ψ f hf g y c cl
    have integralIdentity : (∑ a, (c a.2 * f a.1) * fNatural j a (g * (y, 1))) =
        (∫ h, error h) + K y := calc
      _ = _ := sumIdentity
      _ = _ := reproduce.symm
      _ = _ := split
      _ = _ := sumEq
    have difference : (∑ a, (c a.2 * f a.1) * fNatural j a (g * (y, 1))) - K y =
        ∫ h, error h := sub_eq_of_eq_add integralIdentity
    refine (le_of_eq (congrArg (fun z : ℂ ↦ ‖z‖) difference)).trans (q.trans ?_)
    dsimp only [ε, majorant, vec, integralSquare]
    simp_rw [mul_assoc]
    gcongr
    rw [show 3 * (2 * D.nStar) = 6 * D.nStar by omega]
    exact pow_le_pow_left₀ (norm_nonneg _) opNorm _

end GRH
