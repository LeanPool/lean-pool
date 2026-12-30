/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.StableCells
public import LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.SobolevCell

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Mean-square bound for Bessel integrals on the open cell. -/

@[expose] public section

namespace GRH

open Finset Fintype Subgroup Matrix MeasureTheory Norms.L2Operator ProbabilityTheory
  ENNReal Metric IdemSemiring Measure ComplexConjugate Fin WithLp
attribute [-instance] toMulLeftMono toCanonicallyOrderedAdd

private lemma sectionCoeff_castSucc_apply {𝔰 : Shape} (Z W : 𝔰.FrameMat)
    (i : Fin (𝔰.ϱ + 1)) (a : Fin 𝔰.ϱ) :
    sectionCoeff Z W i a.castSucc =
      -(@Fin.snoc 𝔰.ϱ (fun _ ↦ ℂ) 1 0 i * W⁻¹ i 𝔰.top * 2⁻¹ * Z⁻¹ 𝔰.top a.castSucc) := by
  have middle : (1 - diagLast (𝔰 := 𝔰) 2⁻¹) = diagonal (@Fin.snoc 𝔰.ϱ (fun _ ↦ ℂ) 0 2⁻¹) := by
    ext x y
    by_cases h : x = y
    · subst y
      induction x using Fin.lastCases <;> norm_num [diagLast]
    · simp [diagLast, h]
  have head : (diagLast (𝔰 := 𝔰) 0 - 1) i a.castSucc = 0 := by
    by_cases h : i = a.castSucc
    · subst i
      simp [diagLast]
    · simp [diagLast, h]
  rw [sectionCoeff, Matrix.sub_apply, head, zero_sub, middle]
  simp only [diagLast, Matrix.mul_diagonal, Fin.snoc_castSucc]
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Fin.snoc_castSucc, Fin.snoc_last, mul_zero,
    zero_mul, Finset.sum_const_zero, zero_add, Pi.zero_apply, Pi.one_apply, mul_one]

private lemma norm_mul_column_le {m n l : Type} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n l ℂ) (j : l) {P Q : ℝ}
    (hA : ∀ k, ‖toLp 2 (A · k)‖ ≤ P) (hB : ∀ k, ‖B k j‖ ≤ Q) :
    ‖toLp 2 ((A * B) · j)‖ ≤ card n * (Q * P) := by
  have formula : toLp 2 ((A * B) · j) = ∑ k, B k j • toLp 2 (A · k) := by
    ext i
    simp [Matrix.mul_apply, mul_comm, WithLp.ofLp_sum, Finset.sum_apply]
  rw [formula]
  calc
    _ ≤ ∑ k : n, ‖B k j • toLp 2 (A · k)‖ := norm_sum_le ..
    _ ≤ ∑ _ : n, Q * P := Finset.sum_le_sum fun k _ ↦ by
      rw [norm_smul]
      exact mul_le_mul (hB k) (hA k) (norm_nonneg _) ((norm_nonneg _).trans (hB k))
    _ = _ := by simp

private lemma sum_enorm_sq_mul_conj {ι : Type} [Fintype ι] (a : ℂ)
    (v : EuclideanSpace ℂ ι) :
    (∑ i, ‖a * conj (v i)‖ₑ ^ 2) = ‖a‖ₑ ^ 2 * ‖v‖ₑ ^ 2 := by
  rw [euclidean_enorm_sq_eq_sum, Finset.mul_sum]
  simp only [eNorm_mul, mul_pow, RCLike.eNorm_conj]

private lemma integral_indicator_mul_conj {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) {A : Set Y} (hA : MeasurableSet A) (φ f g : Y → ℂ) :
    (∫ y in A, φ y * (f y * conj (g y)) ∂μ) =
      ∫ y, A.indicator φ y * f y * conj (g y) ∂μ := by
  let integrand (y : Y) := φ y * (f y * conj (g y))
  refine (integral_indicator (μ := μ) (f := integrand) hA).symm.trans ?_
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y ↦ by
    by_cases hy : y ∈ A
    · simp [integrand, Set.indicator_of_mem hy, mul_assoc]
    · simp [Set.indicator_of_notMem hy]

private lemma isL2Contraction_of_gramSection {𝔰 B f γ Z} (X : BesselSystem 𝔰 B f)
    {A : Set 𝔰.G₁} (hA : IsCompact A) {radius c : ℝ} (hc : 0 < c)
    (radius_large : 8 * 𝔰.r ≤ radius) (radius_schur : B ^ 5 ≤ radius)
    (chartBounds : ∀ {y : 𝔰.FrameMat}, y ∈ ball Z (radius ^ 6)⁻¹ →
      c ≤ gramDiscReal y ∧ IsBoundedInCell y radius)
    (hs : ∀ y ∈ A, ‖y.val.val‖ ≤ radius ^ 20)
    {Ω : Set (𝔰.middleGram (1 : ℂ)).besselU0}
    (domain_bound : Set.univ ×ˢ Ω ⊆
      {x : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × besselU0 | ‖x.2.val.val.val‖ ≤ radius ^ 20})
    (transform : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × besselU0 → 𝔰.G₁)
    (h_transform : ∀ x, transform x ∈ besselS)
    {g : 𝔰.G₁} (h_left : g ∈ besselS)
    (decomposition : ∀ x, γ * transform x = g * (gramSection Z * (x.2.val * embedH x.1)⁻¹)) :
    let μ : Measure (GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × besselU0) := volume.prod 𝔰.besselHaar₀
    let domain := Set.univ ×ˢ Ω
    let volumeScale : ENNReal := .ofReal (𝔰.openCellConst * c ^ (𝔰.k - 1))
    let schurConstant : ENNReal :=
      .ofReal (radius ^ (2000 * 𝔰.n ^ 2)) * (.ofReal X.deg⁻¹ * card X.I)
    let factor : ENNReal := (𝔰.besselHaar₀ Ω)⁻¹ * volumeScale⁻¹ * schurConstant
    let density (y : 𝔰.G₁) := A.indicator 1 y * ‖(X.W .full) y‖ₑ ^ 2
    IsL2Contraction μ[|domain] (volume.restrict A) (factor • volume.withDensity density)
      (fun (i, j) x y ↦ X.W .full (γ * transform x * y) i *
        conj (X.W .full (transform x * y) j)) := by
  intro μ domain volumeScale schurConstant factor density φ C mφ hC
  have o := hA.measurableSet
  have R := X.tail.isBesselFunction .full
  have domainVolume : μ domain = 𝔰.besselHaar₀ Ω := by simp [μ, domain, Measure.prod_prod]
  have density_measurable : Measurable density := by dsimp only [density]; fun_prop
  have i := (volume.integrableOn_of_bounded hA.measure_ne_top
    (by fun_prop) (.of_forall hC)).integrable_indicator o
  have b j := by simpa [Pi.mul_def] using i.mul_of_top_left (R.memLp_top.eval_piLp j).star
  have S {β} hi b := funext (eval_integral_piLp (R.integrable_smul (x := β) hi b).eval_piLp)
    ▸ euclidean_enorm_sq_eq_sum _
  have c g j := S ((starL' ℝ).integrable_comp_iff.2 ((R.integrable_smul i g).eval_piLp j))
  have E x g j :=
    (R.enorm_integral_besselS_mul (h_transform x) .. ▸ c ..) ▸ c g j 1
  simp_rw [← RCLike.eNorm_conj (∫ _, _), ← integral_conj] at E
  simp only [sum_prod_type] at E ⊢
  let target (x : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × besselU0) : ENNReal :=
    ∑ i : X.I, ∑ j : X.I,
      ‖∫ y, A.indicator φ y * (X.W .full ((γ * transform x) * y)) i *
        conj ((X.W .full y) j)‖ₑ ^ 2
  have pointwise (x : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × besselU0) :
      (∑ i : X.I, ∑ j : X.I, ‖∫ y in A,
        φ y * ((X.W .full ((γ * transform x) * y)) i *
          conj ((X.W .full (transform x * y)) j))‖ₑ ^ 2) = target x := by
    refine sum_congr rfl fun i _ ↦ ?_
    simp_rw [integral_indicator_mul_conj volume o]
    have normalized := E x (γ * transform x) i
    simpa [target, mul_assoc] using normalized
  let input (j : X.I) (y : 𝔰.G₁) := A.indicator φ y * conj ((X.W .full y) j)
  have inputIntegrable (j : X.I) : Integrable (input j) := b j
  let representative (x : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × besselU0) :=
    gramSection Z * (x.2.val * embedH x.1)⁻¹
  have split_sum (x : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × besselU0) :
      target x = ∑ j : X.I,
        ‖∫ y, input j y • X.W .full (representative x * y)‖ₑ ^ 2 := by
    dsimp only [target]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [decomposition x]
    have invariance := R.enorm_integral_besselS_mul h_left
      (input j) (representative x) (μ := volume)
    rw [← invariance, S (inputIntegrable j)]
    refine sum_congr rfl fun i _ ↦ congrArg (fun z : ℂ ↦ ‖z‖ₑ ^ 2) ?_
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y ↦ by
      simp only [input, PiLp.smul_apply, smul_eq_mul]
      ring
  calc
    _ = ∫⁻ x, target x ∂μ[|domain] := lintegral_congr pointwise
    _ ≤ _ := by
      rw [lintegral_congr split_sum]
      have measurableInput (j : X.I) : Measurable (input j) := by
        have measW : Measurable (X.W .full) := R.stronglyMeasurable.measurable
        dsimp only [input]
        fun_prop
      have supported (j : X.I) (y : 𝔰.G₁) (hy : input j y ≠ 0) :
          ‖y.val.val‖ ≤ radius ^ 20 := by
        apply hs
        by_contra outside
        exact hy (by simp [input, outside])
      have hbound (j : X.I) := lintegral_gramSection_integral_le radius_large
        (X.hasSchurBound radius radius_schur) hc chartBounds
        (measurableInput j) (inputIntegrable j) (supported j)
      have restricted (j : X.I) :
          volumeScale * (∫⁻ x in domain,
            ‖∫ y, input j y • X.W .full (representative x * y)‖ₑ ^ 2 ∂μ) ≤
            schurConstant * ∫⁻ y, ‖input j y‖ₑ ^ 2 := by
        rw [← smul_eq_mul, ← setLIntegral_smul_measure]
        exact (hbound j).trans' (lintegral_mono_set domain_bound)
      have scale_pos : volumeScale ≠ 0 :=
        (ofReal_pos.2 (mul_pos 𝔰.openCellConst_pos (pow_pos hc _))).ne'
      have scale_finite : volumeScale ≠ ∞ := ofReal_ne_top
      have each (j : X.I) :
          (∫⁻ x in domain, ‖∫ y, input j y • X.W .full (representative x * y)‖ₑ ^ 2 ∂μ) ≤
            volumeScale⁻¹ * schurConstant * ∫⁻ y, ‖input j y‖ₑ ^ 2 := by
        rw [mul_assoc]
        rw [← ENNReal.mul_le_mul_iff_right scale_pos scale_finite, ← mul_assoc,
          ENNReal.mul_inv_cancel scale_pos scale_finite, one_mul]
        exact restricted j
      have densityIntegral :
          (∫⁻ y, ‖φ y‖ₑ ^ 2 ∂(volume : Measure 𝔰.G₁).withDensity density) =
            ∫⁻ y, density y * ‖φ y‖ₑ ^ 2 :=
        lintegral_withDensity_eq_lintegral_mul _ density_measurable (by fun_prop)
      calc
        _ ≤ factor * (∫⁻ y, ∑ j, ‖input j y‖ₑ ^ 2) := by
          grw [ProbabilityTheory.cond, lintegral_smul_measure, domainVolume, lintegral_finsetSum,
            each, ← mul_sum, ← lintegral_finsetSum', ← smul_mul_assoc]
          · simp only [factor, smul_eq_mul, mul_assoc, le_refl]
          all_goals fun_prop
        _ = factor * ∫⁻ y, density y * ‖φ y‖ₑ ^ 2 := by
          congr 1
          apply lintegral_congr
          intro y
          by_cases hy : y ∈ A
          · simpa only [input, density, Set.indicator_of_mem hy, Pi.one_apply, one_mul,
              mul_comm (‖φ y‖ₑ ^ 2)] using sum_enorm_sq_mul_conj (φ y) (X.W .full y)
          · simp [input, density, hy]
        _ = _ := (congrArg (factor * ·) densityIntegral.symm).trans
          (lintegral_smul_measure factor _).symm

private lemma norm_le_of_frameBox_and_besselSize {𝔰 : Shape} {M : ℝ}
    (h1 : 1 ≤ M) (h8 : 8 * (𝔰.ϱ + 1) ≤ M) {Z : 𝔰.FrameMat}
    (hγ' : M⁻¹ ≤ gramDiscReal Z) (hO : Z ∈ 𝔰.openCell) (z' : ‖Z⁻¹‖ ≤ M ^ (9 * 𝔰.n))
    (z : 𝔰.G₁) (h : ∀ a, ‖frameVector z a‖ ≤ M)
    (hy : besselSize (gramSection Z * z) ≤ M) : ‖z.val.val‖ ≤ (M ^ (9 * 𝔰.n)) ^ 5 := by
  have l Y a b :=
    mem_openCell_and_bounds_of_near (Z := Y) a h8 b le_rfl (mem_ball_self (by bound))
  have q : M ≤ M ^ (9 * 𝔰.n) := le_self_pow₀ h1 (by simp [Shape.n])
  choose w hw f using exists_norm_le_of_besselSize_le hy
  obtain ⟨b, K, this⟩ := (norm_frameVector_le · |>.trans f), congr($(submatrix_mul_besselFrame hw
    (w * (gramSection Z * z))⁻¹.val.val id) * $(realFrameGram_eq_frameMatrix_mul (gramSection Z)
    hw)ᴴ⁻¹), congr((gramSection Z * z)⁻¹ * $((coe_gramSection hO).trans (sectionMatrix.eq_1 ..)))
  choose _ _ N _ using l (realFrameGram (w * gramSection Z)) (by
    simpa [← Filling.frameDisc_frameGram_besselU_mul hw (one_mem _), realFrameGram_gramSection hO,
      gramDiscReal]) (by grw [norm_realFrameGram_le_mul, b, sq]; simp_intro ..; grw [h])
  grw [q] at h b h8; set Q := M ^ _
  grw [pow_succ', ← h8,
    ← norm_le_of_mem_frameBox _ (h · |>.trans (by bound))]
  · simp
  · bound
  · intro a
    simp only [_root_.mul_inv_rev, Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul,
      coe_units_inv, inv_mul_cancel_right_of_invertible, ← sectionMatrix_mul_frameCols,
      ← coe_gramSection hO, mul_add,
      mul_one, ← Matrix.mul_assoc, Matrix.mul_sub, ← mul_inclMatrix, realFrameGram_gramSection hO,
      conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_inv_rev,
      det_eq_one_of_unitriangular (frameMatrix_unitriangular hw), isUnit_iff_ne_zero, ne_eq,
      one_ne_zero, not_false_eq_true, mul_nonsing_inv_cancel_right] at this K
    have disjoint (i j : Fin (𝔰.ϱ + 1)) :
        @Fin.snoc 𝔰.ϱ (fun _ ↦ 𝔰.BesselIndex) eStar (𝔰.indexX₀ 𝔰.k₀) i ≠ 𝔰.besselFrame j := by
      refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j <;>
        simp [Shape.besselFrame, Shape.indexX₀, Shape.z, eStar]
    have hF : 𝔰.frameColsᴴ * 𝔰.dualFrameCols = 0 :=
      inclMatrix_gram_eq_zero (fun i j eq ↦ disjoint j i eq.symm)
    have hD : 𝔰.dualFrameColsᴴ * 𝔰.dualFrameCols = 1 :=
      inclMatrix_gram_eq_one (by simp [forall_fin_succ'])
    have dual := congrArg (fun A : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ ↦ A * 𝔰.dualFrameCols) this
    rw [K] at dual
    simp only [Matrix.add_mul, Matrix.mul_assoc, hF, hD, Matrix.mul_zero, Matrix.mul_one,
      add_zero] at dual
    let Az : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := (z.val.val)⁻¹
    let Aw : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ :=
      Az * ((gramSection Z).val.val)⁻¹ * (w.val.val)⁻¹
    let G : 𝔰.FrameMat := (realFrameGram (w * gramSection Z))ᴴ⁻¹
    let E := Aw * 𝔰.frameCols * G
    let F := Az * 𝔰.frameCols * sectionCoeff Zᴴ Z
    have cols : (fun i ↦ Az i (eStar a)) = fun i ↦ (E - F) i a.castSucc := by
      ext i
      simpa [Az, Aw, G, E, F, mul_inclMatrix, diagLast, mul_diagonal,
        Matrix.mul_assoc] using congrFun₂ dual i a.castSucc
    rw [show z⁻¹.val.val = Az by simp only [Az, Subgroup.coe_inv, Matrix.coe_units_inv]]
    rw [cols]
    have columns_z (j : Fin (𝔰.ϱ + 1)) :
        ‖toLp 2 ((Az * 𝔰.frameCols) · j)‖ ≤ Q := by
      simpa [Az, frameVector, mul_inclMatrix] using h j
    have columns_w (j : Fin (𝔰.ϱ + 1)) :
        ‖toLp 2 ((Aw * 𝔰.frameCols) · j)‖ ≤ Q := by
      simpa [Aw, Az, frameVector, mul_inclMatrix, ← Matrix.mul_inv_rev, mul_assoc] using b j
    have gram_bound (j : Fin (𝔰.ϱ + 1)) : ‖G j a.castSucc‖ ≤ Q :=
      (norm_apply_le_l2_opNorm ..).trans (by
        simpa [G, ← conjTranspose_nonsing_inv, l2_opNorm_conjTranspose] using N)
    have coeff_bound (j : Fin (𝔰.ϱ + 1)) : ‖sectionCoeff Zᴴ Z j a.castSucc‖ ≤ Q ^ 2 := by
      rw [sectionCoeff_castSucc_apply]
      have snoc_bound : ‖(@Fin.snoc 𝔰.ϱ (fun _ ↦ ℂ) 1 0 j)‖ ≤ 1 := by
        cases j using Fin.lastCases <;> simp
      have adjoint_bound : ‖Zᴴ⁻¹ 𝔰.top a.castSucc‖ ≤ Q :=
        (norm_apply_le_l2_opNorm ..).trans (by
          simpa [← conjTranspose_nonsing_inv, l2_opNorm_conjTranspose] using z')
      grw [norm_neg, norm_mul, norm_mul, norm_mul, snoc_bound, norm_apply_le_l2_opNorm, z',
        adjoint_bound]
      norm_num [norm_inv]
      nlinarith [sq_nonneg Q]
    have triangle : toLp 2 ((E - F) · a.castSucc) =
        toLp 2 (E · a.castSucc) - toLp 2 (F · a.castSucc) := by ext i; rfl
    rw [triangle]
    grw [norm_sub_le, norm_mul_column_le _ _ _ columns_w gram_bound,
      norm_mul_column_le _ _ _ columns_z coeff_bound]
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    have Q_one : 1 ≤ Q := h1.trans q
    have Q_nonnegative : 0 ≤ Q := by positivity
    have rank_nonnegative : 0 ≤ (𝔰.ϱ : ℝ) + 1 := by positivity
    calc
      _ ≤ (𝔰.ϱ + 1 : ℝ) * Q ^ 3 + (𝔰.ϱ + 1 : ℝ) * Q ^ 3 := by
        apply add_le_add
        · rw [← pow_two]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Q_one (by decide))
            rank_nonnegative
        · rw [pow_succ (n := 2)]
      _ ≤ (8 * (𝔰.ϱ + 1 : ℝ)) * Q ^ 3 := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith only [rank_nonnegative])
          (pow_nonneg Q_nonnegative _)
      _ ≤ Q ^ 4 := by
        rw [show Q ^ 4 = Q * Q ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right h8 (pow_nonneg Q_nonnegative _)

/-- Open-cell bound. For ρ ≥ B, 𝐠(Z(γ)) > 0, Box(ρ) meeting γBox(ρ): there are compact A, random
t ∈ 𝐔⁰H and n of mass ≤ `cellMass` with 𝔼‖∫_A φ(y) W(γty)W(ty)* dy‖² ≤ ∫|φ|² dn; almost
surely A contains the y ∈ Box(ρ) with R(γty) ≤ ρ. -/
lemma BesselSystem.open_cell {𝔰 B f ρ γ y} (X : BesselSystem 𝔰 B f) (hγ : 0 < gramDiscReal
  (realFrameGram γ)) (hy : y ∈ frameBox ρ) (hz : γ⁻¹ * y ∈ frameBox ρ) (hρ : B ≤ ρ) : ∃ A n m, ∃ t :
  U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0 → _, IsCompact A ∧ Measurable t ∧
  IsL2Contraction m (volume.restrict A) n (fun (i, j) x y ↦
  X.W .full (γ * t x * y) i * conj (X.W .full (t x * y) j)) ∧ IsProbabilityMeasure m ∧
  IsFiniteMeasure n ∧ n.real .univ ≤ cellMass γ X.deg ρ (card X.I) ∧ ∀ᵐ x ∂m, t x ∈ besselU0 ⊔
  besselH ∧ ∀ y ∈ frameBox ρ, besselSize (γ * t x * y) ≤ ρ → y ∈ A := by
  let _ : MeasurableSpace (GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :=
    (measureSpaceU 1).toMeasurableSpace
  obtain ⟨hB, _⟩ := X.eight_mul_rank_le, X.deg_pos; rw [cellMass]; choose h8 m h1 using show
    8 * (𝔰.ϱ + 1) ≤ ρ ∧ 𝔰.n ≤ ρ ∧ 1 ≤ ρ by simp at hB; grind
  have hZ a c := (norm_realFrameGram_le_mul ..).trans (by grw [hy a, hz c, ← sq])
  set Z := realFrameGram γ; set M := _ / gramDiscReal _; choose hγ' r using show M⁻¹ ≤
    gramDiscReal Z ∧ ρ ≤ M by
    simp only [fieldLe]
    grw [gramDiscReal_eq (mem_openCell_iff.2 hγ).1, cornerDefect, sub_le_self, norm_det_le_norm_pow,
      l2_opNorm_le_of_apply hZ, Fintype.card_fin, m, m]
    · ring_nf
      bound
    · bound
  clear_value M
  grw [r] at hZ h8 h1; have l Z a b :=
    mem_openCell_and_bounds_of_near (Z := Z) a h8 b le_rfl (mem_ball_self (by bound))
  obtain ⟨q, -, hO, z', -⟩ := le_self_pow₀ h1 (n := 9 * 𝔰.n) nofun, l _ hγ' hZ
  obtain ⟨s, u, k, v, j, e⟩ := le_self_pow₀ (h1.trans q) (n := 5) nofun,
    exists_eq_mul_gramSection_mul hO rfl
  choose A Ω hA hΩ h0 hv hs hβ3 hβ1 using exists_tube (s.trans' (by bound))
  obtain ⟨n, c, w, o, t, R⟩ := besselU0_sup_besselH_le_besselS
    (mul_mem_sup (unipotentOf_mem_besselU0 u) (toBesselH_mem k)), 𝔰.openCellConst_pos, toReal_pos h0
    hv, hA.measurableSet, le_self_pow₀ (s.trans' (by bound)) 𝔰.ϱ.succ_ne_zero,
    X.tail.isBesselFunction .full
  have V := lintegral_mul_le_of_frameMatrix_le (R.stronglyMeasurable.eNorm.pow_const 2)
    (by fun_prop) (by simp +contextual
    [R.enorm_besselS_mul]) hβ1 (by simp_intro y h s _ g ..; simpa using! ((norm_apply_le_l2_opNorm
    ..).trans (norm_mul_le_of_le (hs _ g) ((U.norm_inv _).trans_le (hs _ h))))) (by bound)
  grw [X.tail.lintegral_sq_full_eq, (by bound : 2 ≤ M)] at V
  have T (x : _ × besselU0) := mul_mem
    (mul_mem_sup (unipotentOf_mem_besselU0 v) (toBesselH_mem (j * x.1⁻¹)))
        (mem_sup_left x.2⁻¹.property)
  let μ : Measure (GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × besselU0) :=
    volume.prod 𝔰.besselHaar₀
  let domain : Set (GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × besselU0) := Set.univ ×ˢ Ω
  have domainVolume : μ domain = 𝔰.besselHaar₀ Ω := by
    simp [μ, domain, Measure.prod_prod]
  let radius : ℝ := (((M ^ (9 * 𝔰.n)) ^ 5) ^ 𝔰.ϱ.succ)
  let volumeScale : ENNReal := .ofReal (𝔰.openCellConst * (gramDiscReal Z / 2) ^ (𝔰.k - 1))
  let schurConstant : ENNReal :=
    .ofReal (radius ^ (2000 * 𝔰.n ^ 2)) * (.ofReal X.deg⁻¹ * card X.I)
  let density (y : 𝔰.G₁) := A.indicator 1 y * ‖(X.W .full) y‖ₑ ^ 2
  let factor : ENNReal := (𝔰.besselHaar₀ Ω)⁻¹ * volumeScale⁻¹ * schurConstant
  have volumeScale_ne_zero : volumeScale ≠ 0 :=
    (ofReal_pos.2 (mul_pos 𝔰.openCellConst_pos (pow_pos (half_pos hγ) _))).ne'
  have factor_ne_top : factor ≠ ∞ := by
    dsimp only [factor, schurConstant]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by simpa using h0) (by simpa using volumeScale_ne_zero))
      (by finiteness)
  have density_measurable : Measurable density := by
    dsimp only [density]
    fun_prop
  let _ : IsFiniteMeasure (volume.withDensity density) :=
    isFiniteMeasure_withDensity (V.trans_lt (by finiteness)).ne
  let transform (x : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × besselU0) : 𝔰.G₁ :=
    unipotentOf v * toBesselH 𝔰 (1 : ℂ) (j * x.1⁻¹) * x.2⁻¹.val
  let representative (x : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × besselU0) :=
    gramSection Z * (x.2.val * embedH x.1)⁻¹
  have decomposition (x : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × besselU0) :
      γ * transform x = (unipotentOf u * embedH k) * representative x := by
    dsimp only [transform, representative]
    rw [e, map_mul, map_inv]
    change (unipotentOf u * embedH k * gramSection Z * (unipotentOf v * embedH j)⁻¹) *
      (unipotentOf v * (embedH j * (embedH x.1)⁻¹) * (x.2.val)⁻¹) =
      unipotentOf u * embedH k * (gramSection Z * (x.2.val * embedH x.1)⁻¹)
    group
  refine ⟨A, factor • volume.withDensity density, μ[|domain], transform, hA, by fun_prop, ?_,
    cond_isProbabilityMeasure_of_finite (domainVolume ▸ h0) (domainVolume ▸ hv),
    Measure.smul_finite (volume.withDensity density) factor_ne_top, ?_,
    ae_cond_of_forall_mem (.prod .univ hΩ) fun x hx ↦ ⟨T x,
    (mul_left_surjective (x.2 * embedH x.1)).forall.2 fun z ↦ ?_⟩⟩
  · have h_subset : domain ⊆ {x | ‖x.2.val.val.val‖ ≤ radius ^ 20} := fun x hx ↦ by
      have normIdentity : ‖(1 : 𝔰.G₁).val.val‖ ≤ (M ^ (9 * 𝔰.n)) ^ 5 := by
        simp only [OneMemClass.coe_one, Units.val_one, one_classical, norm_one]
        exact (h1.trans q).trans s
      exact hs _ (by simpa using hβ3 _ hx.2 1 normIdentity)
    exact isL2Contraction_of_gramSection X hA (half_pos hγ)
      (by bound) (t.trans' (by bound))
      (mem_openCell_and_bounds_of_near hγ' h8 hZ (s.trans t)) hs h_subset transform
      (fun x ↦ besselU0_sup_besselH_le_besselS (T x)) n decomposition
  · change (factor * (volume.withDensity density) Set.univ).toReal ≤ _
    rw [withDensity_apply _ MeasurableSet.univ, restrict_univ]
    dsimp only [density]
    grw [V]
    · simp (disch := positivity) only [ofReal_mul, ofReal_pow, Nat.succ_eq_add_one,
        ofReal_inv_of_pos, toReal_mul, toReal_inv, toReal_ofReal, toReal_pow, _root_.mul_inv_rev,
        toReal_natCast, Nat.reducePow, fieldLe, factor, volumeScale, schurConstant, radius]
      ring_nf
      simp only [← pow_add]
      exact pow_le_pow_right₀ h1 (by omega)
    · exact ENNReal.mul_ne_top factor_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ofReal_ne_top hv)
          ofReal_ne_top) (ENNReal.natCast_ne_top _))
  intro hBox hSize
  have fixer : x.2.val * embedH x.1 ∈ besselU0 ⊔ besselH :=
    mul_mem (mem_sup_left x.2.property) (mem_sup_right (toBesselH_mem x.1))
  have box : ∀ a, ‖frameVector z a‖ ≤ M := fun a ↦ by
    have h := hBox a
    rw [frameVector_mul fixer] at h
    exact h.trans r
  have eq_size : γ * transform x * (x.2.val * embedH x.1 * z) =
      (unipotentOf u * embedH k) * (gramSection Z * z) := by
    rw [decomposition]
    dsimp only [representative]
    group
  have size : besselSize (gramSection Z * z) ≤ M := by
    rw [eq_size, besselSize_besselS_mul n] at hSize
    exact hSize.trans r
  rw [mul_assoc]
  refine hβ3 _ hx.2 _ ?_
  rw [norm_embedH_mul]
  exact norm_le_of_frameBox_and_besselSize h1 h8 hγ' hO z' z box size


end GRH
