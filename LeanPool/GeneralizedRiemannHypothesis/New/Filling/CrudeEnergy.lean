/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.BlockBound

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Incoherent and degenerate pairs are negligible. The second moment of the Poincaré series expands
over pairs of rational elements congruent mod g, and discriminant gains, lattice counts and a
weighted Schur test isolate the main term by showing that degenerate terms and pairs with different
Levi parts are negligible and that the rest shrink where frames meet mod g. Discarding small cells
and off-diagonal terms of Petersson-type and relative trace formulas by congruences and counts is
known. Related work: Michel–Ramakrishnan–Yang, Bessel periods on U(2,1)×U(1,1), 2023;
Kowalski–Saha–Tsimerman, Local spectral equidistribution for Siegel modular forms, 2012; Blomer,
Density theorems for GL(n), 2023.

Part of: Agreeing characters force shared vectors up the flag (see New.Filling.BoxPartition).

This file: Agreeing characters with vanishing discriminant force a level; disagreeing terms
contribute zero. Energy of a stable set: incoherent and degenerate pairs of terms are negligible. -/

@[expose] public section

namespace GRH

open Fin ENNReal Matrix MeasureTheory MulAction Set

variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}

private lemma orbitRepresentative_indicator {H A : Type*} [Group H] [MulAction H A]
    (representative : A → H)
    (out : ∀ x, representative x • x = (Quotient.mk (orbitRel H A) x).out)
    (weight : A → ℝ≥0∞) (x : A) (g : H) :
    let y := representative x • x
    {z | z = representative z • z}.indicator 1 (g • y) * weight (g • y) =
      (stabilizer H y : Set H).indicator (fun _ ↦ weight y) g := by
  intro y
  have relation : orbitRel H A (g • y) x :=
    orbitRel_apply.2 ⟨g * representative x, mul_smul ..⟩
  have sameRepresentative : representative (g • y) • (g • y) = y :=
    (out _).trans ((congrArg Quotient.out (Quotient.sound relation)).trans (out x).symm)
  by_cases fixed : g • y = y
  · have leftMember : g • y ∈ {z | z = representative z • z} :=
      fixed.trans sameRepresentative.symm
    have rightMember : g ∈ stabilizer H y := mem_stabilizer_iff.2 fixed
    rw [indicator_of_mem leftMember, indicator_of_mem rightMember, Pi.one_apply, one_mul, fixed]
  · have leftAbsent : g • y ∉ {z | z = representative z • z} :=
      fun equality ↦ fixed (equality.trans sameRepresentative)
    have rightAbsent : g ∉ stabilizer H y := fun h ↦ fixed (mem_stabilizer_iff.1 h)
    rw [indicator_of_notMem leftAbsent, indicator_of_notMem rightAbsent, zero_mul]

private lemma Filling.integral_bessel_cutoff_eq_zero
    {side : Side} {c c' : S.Classes} (γ : S.G E) {u v : S.G E}
    (hu : u ∈ besselU) (hv : v ∈ besselU) (coincide : u * γ = γ * v)
    (nontrivial : (S.unipotentChar (S.ratToFin u))⁻¹ * S.unipotentChar (S.ratToFin v) ≠ 1)
    {β : (NumberField.InfinitePlace E → 𝔰.G₁) → ℝ≥0∞}
    (cutoff : IsCutoff (H := (stabilizer (S.classUnip c) (γ : S.G E ⧸ S.classUnip c')).map
      (S.ratToInf.domRestrict (S.classUnip c))) .count β)
    (discrete : DiscreteTopology ((stabilizer (S.classUnip c) (γ : S.G E ⧸ S.classUnip c')).map
      (S.ratToInf.domRestrict (S.classUnip c)))) :
    (∫ y, (β y).toReal • S.besselKernel (σ := side) γ y) = 0 := by
  let := discrete
  let : BorelSpace (NumberField.InfinitePlace E → 𝔰.G₁) :=
    @Pi.borelSpace (NumberField.InfinitePlace E) (fun _ ↦ 𝔰.G₁) inferInstance
      (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
      (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
  have continuousKernel := continuous_besselKernel (S := S) (side := side) (γ := γ)
  have invariant
      (t : (stabilizer (S.classUnip c) (γ : S.G E ⧸ S.classUnip c')).map
        (S.ratToInf.domRestrict (S.classUnip c))) y :
      S.besselKernel (σ := side) γ (t • y) = S.besselKernel (σ := side) γ y := by
    obtain ⟨_, t, h, rfl⟩ := t
    simp [besselKernel, mul_assoc, besselFn_mul_of_mem_classUnip t,
      ← besselFn_mul_of_mem_classUnip ⟨_, QuotientGroup.eq.1 h.symm⟩ (_ * y)]
  have : MeasurableSMul₂
      ((stabilizer (S.classUnip c) (γ : S.G E ⧸ S.classUnip c')).map
        (S.ratToInf.domRestrict (S.classUnip c)))
      (NumberField.InfinitePlace E → 𝔰.G₁) :=
    ⟨(measurable_subtypeVal.comp measurable_fst).mul measurable_snd⟩
  have fiberHaar : (@volume (U 𝔰.J₁) (measureSpaceU 𝔰.J₁)).IsHaarMeasure := inferInstance
  have fiberSigmaFinite : SigmaFinite (@volume (U 𝔰.J₁) (measureSpaceU 𝔰.J₁)) :=
    Measure.IsHaarMeasure.sigmaFinite _
  let μ : Measure (NumberField.InfinitePlace E → 𝔰.G₁) := volume
  have : μ.IsHaarMeasure := by
    change (Measure.pi
      (fun _ : NumberField.InfinitePlace E ↦ (volume : Measure 𝔰.G₁))).IsHaarMeasure
    exact @Measure.pi.isHaarMeasure (NumberField.InfinitePlace E) (fun _ ↦ 𝔰.G₁)
      inferInstance (fun _ ↦ inferInstance) (fun _ ↦ volume) (fun _ ↦ fiberSigmaFinite)
      (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ fiberHaar)
      (fun _ ↦ inferInstance)
  have : SigmaFinite μ := Measure.IsHaarMeasure.sigmaFinite (μ := μ)
  have : SMulInvariantMeasure
      ((stabilizer (S.classUnip c) (γ : S.G E ⧸ S.classUnip c')).map
        (S.ratToInf.domRestrict (S.classUnip c)))
      (NumberField.InfinitePlace E → 𝔰.G₁) μ :=
    ⟨fun g _ hs ↦ (measurePreserving_mul_left μ g.val).measure_preimage hs.nullMeasurableSet⟩
  refine (cutoff.integral_orbitMeasure (μ := μ) invariant continuousKernel.measurable).symm.trans ?_
  have normOne : ‖(S.unipotentChar (S.ratToFin u))⁻¹ * S.unipotentChar (S.ratToFin v)‖ = 1 :=
    by simp [unipotentChar]
  exact integral_quotMeasure_eq_zero_of_twist μ (fun t ht ↦ invariant ⟨t, ht⟩)
    continuousKernel normOne nontrivial
    (mul_inv_eq_of_eq_mul coincide ▸ besselKernel_besselU_mul hu hv γ)

/-- Under the standing hypotheses, if T is stable under the rational points of 𝐔 on both sides
and no γ in T satisfies `Filling.CharsAgree` (agreement of the finite characters on 𝐔 ∩ γ𝐔γ⁻¹),
then the sum of amplitudes of T over every (c, s, c') vanishes. -/
lemma Filling.amplitudeSum_eq_zero_of_not_charsAgree [StablyUnram E]
    [S.IsAdmissible] {side : Side} {T} (hT :
  S.IsStable T) (h : ∀ γ ∈ T, ¬S.CharsAgree γ) c s c' : S.amplitudeSum (σ := side) T c s c' = 0
    := by
  choose φ measurableCutoff w discrete q using
    (S.exists_cutoff_classUnip <| stabilizer _ (α := _ ⧸ S.classUnip c') ·)
  choose a e using @Quotient.mk_out _ (orbitRel (S.classUnip c) (_ ⧸ S.classUnip c'))
  refine (hasSum_amplitudeSum_change_of_weight (side := side) hT c s _
    (fun γ ↦ (S.classCutoff c' (S.ratToInf γ)⁻¹ * indicator {x | x = a x • x} 1 γ) • φ γ)
    (fun γ _ y ↦ ?_) (fun γ ↦ measurable_const.mul (measurableCutoff γ))).1.unique
    (hasSum_zero.congr_fun fun γ ↦ (h _ γ.property.1).imp_symm fun n _ a _ b e ↦
      eq_of_inv_mul_eq_one (n.imp_symm fun z ↦ ?_))
  · simp only [InvMemClass.coe_inv, map_mul, map_inv, _root_.mul_inv_rev, inv_inv, inv_mem_iff,
      SetLike.coe_mem, QuotientGroup.mk_mul_of_mem, Pi.smul_apply, smul_eq_mul, tsum_prod',
      ENNReal.tsum_mul_right, tsum_classCutoff_eq_one, one_mul]
    erw [← (Equiv.mulRight (a γ)).tsum_eq, ← w (a γ • γ) (S.ratToInf (a γ) * y),
      tsum_subtype _ fun u : S.classUnip c ↦ φ _ (S.ratToInf u * _)]
    apply tsum_congr
    intro u
    let x : S.G E ⧸ S.classUnip c' := γ
    let v := a x • x
    have translate : ((↑((Equiv.mulRight (a x)) u) * γ : S.G E) :
        S.G E ⧸ S.classUnip c') = u • v := by
      rw [← mul_smul]
      rfl
    rw [translate]
    have multiply :
        S.ratToInf (↑((Equiv.mulRight (a x)) u)) * y =
          S.ratToInf u * (S.ratToInf (a x) * y) := by
      change S.ratToInf (↑(u * a x)) * y = _
      rw [Subgroup.coe_mul, map_mul, mul_assoc]
    rw [multiply]
    exact orbitRepresentative_indicator a e (fun z ↦ φ z (S.ratToInf u * (S.ratToInf (a x) * y)))
      x u
  · simp only [Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul, mul_smul, integral_smul]
    suffices integralZero :
        (∫ y, (φ γ y).toReal • S.besselKernel (σ := side) (γ : S.G E) y) = 0 by
      rw [integralZero, smul_zero, smul_zero]
    exact integral_bessel_cutoff_eq_zero (S := S) (side := side)
      (c := c) (c' := c') (γ : S.G E) a b e z (q γ) (discrete γ)

/-- If γ satisfies `Filling.CharsAgree` and the frames f, γf share a vector with leading
coefficients
c, c' at index a, then ccBar = c'cBar' and they share such a vector at every index b ≥ a. -/
lemma Filling.hasCommonFlagVector_of_le {γ} (hr : S.CharsAgree γ) a c c' (h : HasCommonFlagVector γ
  c c' a) : c * star c = c' * star c' ∧ ∀ b ≥ a, HasCommonFlagVector γ c c' b := by
  induction a using reverseInduction with
  | last =>
    obtain ⟨x, y, frameEquality, xTop, yTop, tail⟩ := h
    have topNorm := Filling.star_mul_last_eq_of_frameImage_eq (S := S) frameEquality
    constructor
    · simpa [xTop, yTop, mul_comm] using topNorm
    · intro b hb
      have equality := last_le_iff.1 hb
      exact equality ▸ ⟨x, y, frameEquality, xTop, yTop, tail⟩
  | cast a i =>
    obtain ⟨x, y, sharedAtA⟩ := h
    have := exists_mulVec_eq_of_annihilator (frameImage 1) (frameImage γ) (Iio a.succ) (Iio a.succ)
      (cons 0 (init x)) (cons 0 (init y)) fun l h k ↦
      (algebraMap E (𝔸f E)).injective (eq_of_ψf (denseRange_algebraMap_finAdele.eq fun t ↦ ?_))
    · have lifted : HasCommonFlagVector γ c c' a.succ :=
        this.imp (by simp [forall_fin_succ, init]; grind)
      obtain ⟨norm, shared⟩ := i lifted
      refine ⟨norm, fun b hb ↦ ?_⟩
      by_cases equality : b = a.castSucc
      · exact equality ▸ ⟨x, y, sharedAtA⟩
      · exact shared b (by
          have strict := lt_of_le_of_ne hb (Ne.symm equality)
          exact strict)
    · have ⟨v, Z⟩ := exists_star_vecMul_eq S.ratGram (l ᵥ* γ)
      let r := S.g * S.ϖ * -t
      obtain ⟨⟨u, a, _⟩, w, b, _⟩ := exists_mem_besselU_eq_eichlerMap _ x r (by simp [star_mulVec,
        ← U.form_mul_inv_eq, ← Z ▸ vecMul_vecMul ..] : star (γ *ᵥ v) ᵥ* S.ratGram =
        l ᵥ* 1) (by grind) h, exists_mem_besselU_eq_eichlerMap _ y r Z (by grind) k
      have invariance := hr u a w b (by
        ext : 2
        simp [*, ext_iff_mulVec, U.form_mulVec_mulVec, ← mulVec_mulVec, frameImage_mulVec γ.val.val,
          eichlerMap_mulVec, mulVec_sub])
      simpa [*, r, unipotentChar, gIdele, selfDualChar, ratToFin, simpleRootSum_adelicToFin,
        ← map_mul, mul_assoc, Circle.ext_iff, -vecMul_one] using! invariance

private lemma det_eq_zero_of_no_shared_frame {γ : S.G E} (zeroDisc : S.termDisc γ = 0)
    (vanishing : ∀ x y, frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ y → y = 0) :
    (S.frameProducts γ).det = 0 := by
  obtain ⟨y, hy, lastY⟩ := exists_mulVec_eq_single_det (S.frameProducts γ)
  let v : NumberField.InfinitePlace E := Classical.ofNonempty
  have determinantNorm :
      ‖Φ v (S.frameProducts γ).det‖ ^ 2 = (S.N * ‖Φ v (y 𝔰.top)‖) ^ 2 := by
    change frameDisc (S.N : E) (S.frameProducts γ) = 0 at zeroDisc
    unfold frameDisc at zeroDisc
    have equality := congrArg (fun a : E ↦ ‖Φ v a‖) (sub_eq_zero.1 zeroDisc)
    simpa [map_star_complex, Complex.norm_mul, Complex.norm_conj, ← pow_two, lastY, mul_pow]
      using equality
  have middle := (Filling.norm_sq_middle_part_eq hy rfl).2 v
  obtain ⟨x, hx⟩ := middle.2 (by rw [middle.1, determinantNorm, sub_self])
  have yZero := vanishing x y hx
  simpa [yZero] using (congrFun hy 𝔰.top).symm

/-- If γ satisfies `Filling.CharsAgree` (the finite characters agree on 𝐔 ∩ γ𝐔γ⁻¹) and 𝐠(γ) = 0,
then γ has level j, in the sense of `Filling.HasLevel`, for some j ≤ ϱ.

Agreeing characters force shared vectors up the flag. -/
lemma Filling.CharsAgree.exists_hasLevel {γ} (hr : S.CharsAgree γ) (h : S.termDisc γ = 0) : ∃ j,
  S.HasLevel j γ := (exists_minimal_of_wellFoundedLT (IsNormalForm ·.val γ) ⟨⊤, 1,
      by simp; lia⟩).imp
  fun j m ↦ have M x y (e : frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ y) (z : ∀ i,
      j ≤ i.castSucc →
    y i = 0) : ∀ a, x a = 0 ∧ y a = 0 :=
    WellFoundedGT.fix fun a _ ↦ by grind [IsNormalForm, Minimal, star_one, star_eq_zero,
    fun s ↦ hasCommonFlagVector_of_le hr a (s⁻¹ * x a) (s⁻¹ * y a) ⟨s⁻¹ • x, s⁻¹ • y, by aesop⟩]
  (fun d ↦ ⟨m.1, d, iff_of_false (fun e ↦ d (last_le_iff.1 e ▸
      det_eq_zero_of_no_shared_frame h fun x y eq ↦ funext fun i ↦
        (M x y eq (fun i le ↦ False.elim (by
          have hi := i.isLt
          have topRank := congrArg Fin.val (last_le_iff.1 e)
          have indexRank := Fin.le_def.1 le
          simp only [val_castSucc, val_last] at indexRank topRank
          omega)) i).2))
    (· h)⟩) (by
    intro zero
    obtain ⟨y, yNonzero, paddedZero⟩ :=
      exists_mulVec_eq_zero_iff.2 ((det_paddedLeading (Z := S.frameProducts γ)).trans zero)
    have row i : (if i.val < j.val then (S.frameProducts γ *ᵥ y) i else y i) = 0 := by
      by_cases hi : i.val < j.val
      · simpa [paddedLeading, mulVec_apply, dotProduct, hi] using congrFun paddedZero i
      · simpa [paddedLeading, mulVec_apply, dotProduct, hi, ite_mul] using congrFun paddedZero i
    have tail i (hi : j ≤ i.castSucc) : y i = 0 := by
      have inequality : j.val ≤ i.val := hi
      simpa only [ite_eq_right (not_lt_of_ge inequality)] using row i
    have leading i (hi : i.val < j.val) : (S.frameProducts γ *ᵥ y) i = 0 := by
      simpa only [ite_eq_left hi] using row i
    have productZero : S.frameProducts γ *ᵥ y = 0 := by
      by_cases topIndex : j ≤ 𝔰.top.castSucc
      · apply dotProduct_eq_zero _
        intro w
        obtain ⟨x, z, hz, shared⟩ := exists_frameImage_eq_of_isNormalForm m.1.inv (star w)
        calc
          _ = star z ⬝ᵥ (S.frameProducts γ *ᵥ y) := by
            rw [dotProduct, dotProduct]
            apply Finset.sum_congr rfl
            intro i _
            by_cases hi : i.val < j.val
            · rw [leading i hi, zero_mul, mul_zero]
            · simp only [Pi.star_apply, hz i (Nat.le_of_not_lt hi), star_star, mul_comm]
          _ = star (S.frameProducts γ⁻¹ *ᵥ z) ⬝ᵥ y := by
            have adjoint : S.frameProducts γ⁻¹ = (S.frameProducts γ)ᴴ :=
              by simpa only [← Matrix.coe_units_inv, ← InvMemClass.coe_inv] using
                (Filling.frameGram_inv (T := S.ratMiddle E) (γ := γ))
            rw [star_mulVec_dotProduct, adjoint, conjTranspose_conjTranspose]
          _ = 0 := by
            rw [Filling.frameProducts_mulVec_of_frameImage_eq shared]
            rw [dotProduct]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            by_cases hi : i = 𝔰.top
            · subst i
              simp [tail _ topIndex]
            · simp [hi]
      · ext i
        apply leading
        exact lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) (Nat.lt_of_not_ge topIndex)
    have middle := (Filling.norm_sq_middle_part_eq
      (D := 0) (by simpa using productZero) rfl).2
      (Classical.ofNonempty : NumberField.InfinitePlace E)
    have middleNonpositive : _ := middle.1.trans_le (by
      simp only [map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_sub]
      exact neg_nonpos.mpr (sq_nonneg _))
    obtain ⟨x, shared⟩ := middle.2 middleNonpositive
    exact yNonzero (funext fun i ↦ (M x y shared tail i).2))

attribute [-instance] IdemSemiring.toCanonicallyOrderedAdd IdemSemiring.toMulLeftMono
  IdemSemiring.toMulRightMono


attribute [local irreducible] Filling.classGauge Filling.mainEnergy Filling.saturationIndex
  Filling.termPosition Filling.frameValueIndex link

variable [StablyUnram E]

variable [ok : S.IsAdmissible] {C w : ℝ} (hC : 0 ≤ C) {Ω : Set _} {T X} (hT : S.IsStable T)
  (h₁ : (∃ γ ∈ T, ∃ c c', ∃ s ∈ Ω, γ ∈ S.termsOver c s c' ∧ IsNormalForm 0 γ) →
  S.tailScale ^ 20 * S.besselEnergy ≤ C)
  (hx : X ≠ 0) (hq : ∀ s ∈ Ω, S.FixesNormAtLeast s X) (hw : 0 ≤ w) (hz : S.besselEnergy ≤ C)

include hC hT h₁ hx hq hw hz

omit [StablyUnram E] hC hT h₁ hx hq hw hz in
private lemma level_pair_scale_le {R : Set (Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E))}
    (j : Fin (𝔰.ϱ + 2)) (i : ℕ) (scale : 2 ≤ S.tailScale) (base : 1000 ≤ S.b)
    (nonnegativeBessel : 0 ≤ S.besselEnergy) (nonnegativeMain : 0 ≤ S.mainEnergy)
    (besselBound : S.besselEnergy ≤ C)
    (zeroBound : j.val = 0 → S.tailScale ^ 20 * S.besselEnergy ≤ C)
    (mainBound : 𝔰.ϱ < j → (∃ Λ, Λ ∉ R) → S.tailScale ^ 12 / X ^ 𝔰.k * S.mainEnergy ≤ C)
    (missing : i = 0 → ∃ Λ, Λ ∉ R) :
    S.tailScale ^ 4 * (if 𝔰.ϱ < j then S.mainEnergy else
      S.tailScale ^ 13 / (S.tailScale ^ 32) ^ j.val * S.besselEnergy) *
        (2 * S.tailScale ^ 2) ^ (j - 𝔰.ϱ) * S.codimFactor ^ i /
          (if 𝔰.ϱ < j ∧ i = 0 then X else 1) ^ 𝔰.k ≤ C / S.tailScale ^ 3 := by
  cases j using lastCases with
  | last =>
    simp only [val_last, lt_add_iff_pos_right, Order.lt_one_iff, ↓reduceIte,
      add_tsub_cancel_left, pow_one, true_and, Nat.cast_ite, Nat.cast_one, ite_pow, one_pow]
    cases i with
    | zero =>
      simp only [pow_zero, mul_one, ↓reduceIte]
      have positive : 0 < S.tailScale := lt_of_lt_of_le (by norm_num) scale
      calc
        _ ≤ S.tailScale ^ 4 * S.mainEnergy * (S.tailScale * S.tailScale ^ 2) /
            (X : ℝ) ^ 𝔰.k := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right scale (sq_nonneg _)) (by positivity)) (by positivity)
        _ = S.tailScale ^ 7 * S.mainEnergy / (X : ℝ) ^ 𝔰.k := by ring
        _ ≤ S.tailScale ^ 9 * S.mainEnergy / (X : ℝ) ^ 𝔰.k := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by linarith) (by decide)) nonnegativeMain) (by positivity)
        _ = (S.tailScale ^ 12 / (X : ℝ) ^ 𝔰.k * S.mainEnergy) / S.tailScale ^ 3 := by
          rw [show S.tailScale ^ 12 = S.tailScale ^ 9 * S.tailScale ^ 3 by ring]
          field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (mainBound (by simp) (missing rfl)) (by positivity)
    | succ i =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, div_one]
      grw [pow_le_of_le_one _ ok.codimFactor_le_one, ← besselBound, ← ok.mainEnergy_le, scale]
      all_goals first | positivity | (simp only [fieldLe]; bound)
  | cast j =>
    have ile : j.castSucc.val ≤ 𝔰.ϱ := j.is_le
    simp only [not_lt_of_ge ile, ↓reduceIte, false_and, Nat.cast_one, one_pow, div_one,
      Nat.sub_eq_zero_of_le ile, pow_zero, mul_one]
    grw [ok.codimFactor_le_one]
    rcases j with ⟨⟨⟩⟩
    · grw [← zeroBound rfl]
      simp [field]
    · grw [← besselBound, ← le_self_pow₀]
      all_goals first
      | (change _ + 1 ≠ 0; omega)
      | exact one_le_pow₀ (show 1 ≤ S.tailScale by linarith only [scale])
      | simp only [fieldLe, one_pow, mul_one]
        have powerBound : 1 ≤ S.tailScale ^ (12 : ℕ) :=
          one_le_pow₀ (show 1 ≤ S.tailScale by linarith only [scale])
        exact le_mul_of_one_le_right nonnegativeBessel powerBound

omit hT h₁ hx hq hw hz in
private lemma Filling.pairWeight_total_le (j : Fin (𝔰.ϱ + 2)) :
    ∑ c, ∑ c', ∑' a : S.G E, ∑' b : S.G E,
      .ofReal (C / S.tailScale ^ 3 * S.unipCovolume ^ 2) *
        (S.pairWeight j c c' b a + S.pairWeight j c c' a b) ≤
    .ofReal (C / S.b ^ 30 / 4 ^ j.rev.val * S.unipCovolume ^ 2) :=
  S.of_size_bounds fun _ _ u _ _ _ ↦ by
  intros
  simp only [tsum_add, ← Finset.mul_sum, ENNReal.tsum_mul_left, val_rev, Nat.reduceSubDiff,
    Finset.sum_add_distrib]
  grw [tsum_comm.le, sum_pairWeight_le]
  simp (disch := positivity) only [← ofReal_mul, ← ofReal_add, ofReal_le_ofReal_iff, field]
  ring_nf
  grw +useKAbstract [show 4 ≤ S.b by linarith, ← pow_le_tailScale (e := 𝔰.ϱ + 1 - j + 31)
    (le_mul_of_le_of_one_le (by lia) NeZero.one_le)]
  ring_nf
  rfl

omit hC hT hw in
private lemma Filling.level_pair_product_le (j : Fin (𝔰.ϱ + 2))
    {R : Set (Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E))}
    (hc : ∀ γ ∈ T, S.HasLevel j γ)
    (h₂ : 𝔰.ϱ < j → (∃ Λ, Λ ∉ R) → S.tailScale ^ 12 / X ^ 𝔰.k * S.mainEnergy ≤ C)
    {c c' : S.Classes} {s : S.GRes} {γ γ' : S.G E}
    (hs : s ∈ Ω) (m : γ ∈ T) (m' : γ' ∈ T)
    (a : γ ∈ S.termsOver c s c') (a' : γ' ∈ S.termsOver c s c')
    (n : S.Agrees s ∧ S.IsNearRep c c' γ) (n' : S.Agrees s ∧ S.IsNearRep c c' γ')
    (outside : (link γ, link γ') ∉ Function.diag '' R) :
    .ofReal (S.unipCovolume * S.classSize j (S.classGauge j c c' γ)) *
      .ofReal (S.unipCovolume * S.classSize j (S.classGauge j c c' γ')) ≤
    .ofReal (C / S.tailScale ^ 3 * (S.unipCovolume * S.unipCovolume)) *
      (S.pairWeight j c c' γ' γ + S.pairWeight j c c' γ γ') :=
  S.of_size_bounds fun g t u z v y ↦ by
  intros
  have k := hc _ m
  have level' := hc _ m'
  have fixedNorm := hq s hs
  obtain ⟨⟨i, r, l, L⟩, ⟨-, ⟨d⟩⟩, ⟨-, ⟨d'⟩⟩,
    ⟨⟨_, p⟩, -⟩, ⟨⟨-, q⟩⟩⟩ := pairInvariant_mul_le n.1 a k fixedNorm a' level',
    one_le_xRowsIndex_and_saturationIndex a k, one_le_xRowsIndex_and_saturationIndex a' level',
    exists_link_split_le_classGauge n.1 a k fixedNorm γ',
    exists_link_split_le_classGauge n.1 a' level' fixedNorm γ
  have forward : S.CongruentTerms c c' γ γ' ∧
      (S.IsNearRep c c' γ ∧ S.HasLevel j γ) ∧
      S.IsNearRep c c' γ' ∧ S.HasLevel j γ' := ⟨⟨s, a, a'⟩, ⟨n.2, k⟩, n'.2, level'⟩
  have reverse : S.CongruentTerms c c' γ' γ ∧
      (S.IsNearRep c c' γ' ∧ S.HasLevel j γ') ∧
      S.IsNearRep c c' γ ∧ S.HasLevel j γ := ⟨⟨s, a', a⟩, ⟨n'.2, level'⟩, n.2, k⟩
  simp only [pairWeight, ite_eq_left forward, ite_eq_left reverse]
  unfold termWeight invPowWeight pairInvariant commonLink classSize countWeight at *
  set D := ite (𝔰.ϱ < j) S.mainEnergy _
  have H : S.tailScale ^ 4 * D * (2 * S.tailScale ^ 2) ^ (j - 𝔰.ϱ) * S.codimFactor ^ i / ite
    (𝔰.ϱ < j ∧ i = 0) X 1 ^ 𝔰.k ≤ C / S.tailScale ^ 3
  · have missing (hi : i = 0) : ∃ Λ, Λ ∉ R := ⟨link γ, fun included ↦
      outside ⟨link γ, included, Prod.ext rfl (l hi)⟩⟩
    have zeroBound (hzero : j.val = 0) : S.tailScale ^ 20 * S.besselEnergy ≤ C :=
      h₁ ⟨γ, m, _, _, _, hs, a, hzero ▸ k.1⟩
    simpa only [D] using level_pair_scale_le j i t u v y hz zeroBound h₂ missing
  rw [inf_comm (link γ')] at *
  have M := L
  grw [z] at L
  nth_grw 1 [← show 1 ≤ ite _ X 1 by lia, ← d, ← d', ← g, ← p, ← q] at M; grw [tsub_le_iff_left.2
    (r.trans_eq (add_assoc ..)), ← H, mul_add, ← (ENNReal.pow_le_pow_left_iff (by simp)).1 (.trans
    ?_ ((mul_le_mul' le_self_add le_add_self).trans (sq _).ge))]
  · simp (disch := positivity) only [D, ← ofReal_mul, ← ofReal_pow, ← div_le_iff₀'] at *
    nth_grw 2 [pow_succ _ 𝔰.k, ← M]
    grw +useKAbstract [← L]
    simp (disch := positivity) only [mul_pow, div_pow, Real.sq_sqrt,
      (submoduleIndex ..).cast_mul, submoduleIndex_smul_intVectors S.gIdele_mem,
      Fintype.card_subtype, card_filter_val_lt, S.gIdele_val ▸ genIndex_natCast _]
    congr! 1
    field
  all_goals nlinarith only [t]

/-- Put 𝐝₁ = `Filling.besselEnergy`, 𝐝 = `Filling.mainEnergy`, τ = `Filling.tailScale`, ν =
`Filling.unipCovolume`; "s fixes X" is `Filling.FixesNormAtLeast` s X.
T stable of level j, all s ∈ Ω fixing X ≥ 1; C ≥ 𝐝₁, ≥ τ²⁰𝐝₁ if a term has `IsNormalForm`
0, ≥ τ¹²𝐝/X^|κ| if j > ϱ and R omits a link. If cut `Filling.linkEnergy` ≤ wν², the cut energy
is ≤ w + C/(b³⁰4^(ϱ+1−j)).

Incoherent and degenerate pairs are negligible. -/
lemma Filling.energy_le_of_level_pairs j R (hc : ∀ γ ∈ T, S.HasLevel j γ) (h₂ : 𝔰.ϱ < j →
  (∃ Λ, Λ ∉ R) → S.tailScale ^ 12 / X ^
  𝔰.k * S.mainEnergy ≤ C)
    (h : linkEnergy (σ := .cut) T Ω R ≤ .ofReal (w * S.unipCovolume ^ 2)) :
    energy (S.amplitudeSum (σ := .cut) T) Ω ≤ w + C / S.b ^ 30 / 4 ^ j.rev.val :=
  S.of_size_bounds fun g t u z v y ↦ by
  intros; simp_rw [energy, ← Finset.sum_div]; grw [div_le_iff₀, ← ofReal_le_ofReal_iff, add_mul,
    ofReal_add, ← h, ← pairWeight_total_le (S := S) hC j, linkEnergy] <;> try positivity
  simp (disch := intros; positivity) only [← Finset.sum_subtype_eq_sum_filter, ofReal_sum_of_nonneg,
    tsum_fintype, Finset.subtype_univ, ENNReal.tsum_mul_left, ofReal_pow, ofReal_norm]
  have m {α β : Type} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
      tsum f * tsum g = ∑' p : α × β, f p.1 * g p.2 := by simp
  have B Λ := enorm_amplitudeSum_le_classSize (T :=
    T ∩ link ⁻¹' {Λ}) (by
      exact fun u a u' b γ ↦ and_congr (‹S.IsStable T› u a u' b γ)
        (by simp only [mem_preimage, link_besselU_mul a b])) (hc · ·.1)
  simp_rw [amplitudeSum,
      ← ((summable_amplitude T ..).hasSum.tsum_fiberwise (link ∘ (·.val))).tsum_eq]
  grw [eNorm_tsum_le_tsum_eNorm]; simp_rw [← tsum_image _ injOn_subtypeVal, tsum_subtype
    (_ '' _), preimage_comp, Subtype.image_preimage_coe, T.inter_right_comm _ (_ ⁻¹' _),
    ← tsum_subtype, sq, m]
  have split {L : Type} (f : L × L → ℝ≥0∞) (D : Set (L × L)) :
      (∑' p, f p) = (∑' p : D, f p) + (∑' p : (Dᶜ : Set (L × L)), f p) :=
    (Summable.tsum_add_tsum_compl (s := D) CompleteLattice.summable CompleteLattice.summable).symm
  simp_rw [split _ (Function.diag '' R), Finset.sum_add_distrib]
  gcongr
  · exact ((Equiv.Set.image _ R fun _ _ ↦ by simp).tsum_eq _).ge
  · simp only [amplitudeSum] at B
    grw [_root_.sum_le_tsum, B, B]; simp_rw [m, ← ENNReal.tsum_mul_left, ← _root_.tsum_sigma]
    refine (_root_.tsum_le_tsum fun ⟨s, π, ⟨γ, ⟨⟨m, e⟩, a⟩, n⟩, γ', ⟨⟨m', e'⟩, a'⟩, n'⟩ ↦ ?_).trans
      (tsum_comp_le_tsum_of_injective (f := fun ⟨_, _, a, b⟩ ↦ ⟨a, b⟩) ?_ _);
    · iterate 2 rintro ⟨⟨⟩, ⟨⟨⟩⟩, ⟨_, ⟨⟨⟨_, ⟨⟩⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩⟩⟩, _, ⟨⟨⟨_, ⟨⟩⟩⟩⟩⟩
      rintro ⟨⟩
      rfl
    · dsimp
      have pairOut : (link γ, link γ') ∉ Function.diag '' R := by
        rw [show link γ = π.val.1 from e, show link γ' = π.val.2 from e']
        exact π.property
      exact level_pair_product_le (S := S) h₁ hx hq hz j hc h₂ s.property m m' a a' n n' pairOut

omit hw in
/-- Letters as in `Filling.energy_le_of_level_pairs`.
T stable, all s ∈ Ω fixing X ≥ 1; C ≥ 𝐝₁, and ≥ τ²⁰𝐝₁ if a term has `IsNormalForm` 0. If each γ
∈ T with `Filling.CharsAgree` has a level below n ≤ ϱ+1, the cut energy is ≤ C/(b³⁰4^(ϱ+1−n)). -/
lemma Filling.energy_le_of_level_lt n (h : ∀ γ ∈ T, S.CharsAgree γ → ∃ j < n, S.HasLevel j γ) :
    energy (S.amplitudeSum (σ := .cut) T) Ω ≤ C / S.b ^ 30 / 4 ^ n.rev.val := by
  induction n using Fin.induction generalizing T with
  | zero =>
    have vanishing : S.amplitudeSum (σ := .cut) T = 0 :=
      funext₃ (amplitudeSum_eq_zero_of_not_charsAgree hT (by grind))
    rw [vanishing]
    have energyZero : energy (0 : S.Classes → S.GRes → S.Classes →
        EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord)) Ω = 0 := by
      simp [energy]
    rw [energyZero]
    positivity
  | succ j ih =>
    grw [amplitudeSum_split _ {γ | S.HasLevel j.castSucc γ}, energy_add_le one_pos, ih,
      energy_le_of_level_pairs hC _ _ hx _ le_rfl _ j.castSucc ∅ (h := by simp [linkEnergy])]
    · simp only [rev_castSucc, rev_succ, val_castSucc, val_succ, pow_succ, field]
      ring_nf
      exact le_rfl
    all_goals first
      | assumption
      | exact fun _ m ↦ m.2
      | exact fun big ↦ absurd j.is_lt (by simp at big; omega)
      | exact fun ⟨γ, m, r⟩ ↦ h₁ ⟨γ, m.1, r⟩
      | exact fun u a u' b γ ↦ and_congr (hT u a u' b γ)
          (S.isStable_hasLevel j.castSucc u a u' b γ)
      | exact fun u a u' b γ ↦ and_congr (hT u a u' b γ)
          (not_congr (S.isStable_hasLevel j.castSucc u a u' b γ))
      | exact fun γ m a ↦ (h γ m.1 a).imp fun i ⟨l, k⟩ ↦
          ⟨lt_of_le_of_ne (Fin.le_castSucc_iff.2 l) fun e ↦ m.2 (e ▸ k), k⟩

/-- Crude estimate (letters as in `Filling.energy_le_of_level_pairs`):
T stable, all s ∈ Ω fixing X ≥ 1; C ≥ 𝐝₁, ≥ τ²⁰𝐝₁ if a term has `IsNormalForm`
0, ≥ τ¹²𝐝/X^|κ| if R omits a link. If cut `Filling.linkEnergy` (𝐠 ≠ 0) ≤ wν², the full energy
is ≤ (1+b⁻⁴)²w + b⁻¹²C.

Incoherent and degenerate pairs are negligible. -/
lemma Filling.energy_le_of_linkEnergy_le R (h₂ : (∃ Λ, Λ ∉ R) →
  S.tailScale ^ 12 / X ^ 𝔰.k * S.mainEnergy ≤ C)
  (h : linkEnergy (σ := .cut) (T ∩ {γ | S.termDisc γ ≠ 0}) Ω R ≤ .ofReal (w * S.unipCovolume ^ 2)) :
  energy (S.amplitudeSum (σ := .full) T) Ω ≤ (1 + (S.b ^ 4)⁻¹) ^ 2 * w + (S.b ^ 12)⁻¹ * C := by
  obtain ⟨⟨y, _, e⟩, p⟩ := exists_nonneg_add_of_le S.thousand_le_b,
    (by bound [S.thousand_le_b] : 0 < S.b ^ 4)
  grw [← sub_add_cancel (S.amplitudeSum (σ := _) T) (S.amplitudeSum (σ := .cut) T),
    energy_add_le p,
    energy_sub_cut_le, amplitudeSum_split, energy_add_le p, energy_le_of_level_pairs hC _ _ hx _ _ _
    (last _) R _ _ h, energy_le_of_level_lt hC _ _ hx _ _ (last _), hz, ← e, ← sub_nonneg]
  · simp [field, -sub_nonneg]
    ring_nf
    positivity
  all_goals first
    | assumption
    | exact fun _ ↦ h₂
    | exact fun ⟨γ, m, r⟩ ↦ h₁ ⟨γ, m.1, r⟩
    | exact fun u a u' b γ ↦ and_congr (hT u a u' b γ)
        (not_congr (iff_of_eq (congrArg (· = 0)
          (show S.termDisc (u⁻¹ * γ * u') = S.termDisc γ from
            frameDisc_frameGram_besselU_mul a b _))))
    | exact fun u a u' b γ ↦ and_congr (hT u a u' b γ)
        (not_congr (not_congr (iff_of_eq (congrArg (· = 0)
          (show S.termDisc (u⁻¹ * γ * u') = S.termDisc γ from
            frameDisc_frameGram_besselU_mul a b _)))))
    | exact fun γ m ↦ hasLevel_last m.2
    | exact fun γ m a ↦ (CharsAgree.exists_hasLevel a (not_not.1 m.2)).imp fun i k ↦
        ⟨lt_of_le_of_ne (Fin.le_last _) fun e ↦
          m.2 ((e ▸ k : S.HasLevel (last _) γ).2.2.1 (by simp)), k⟩

end GRH
