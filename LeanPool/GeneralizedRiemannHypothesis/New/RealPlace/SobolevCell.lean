/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.BesselOrthonormal
public import LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.CellNeighbourhood

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Lower bound for Haar integral via open-cell double coset chart, explicit constant.
Unfolding bound over the Bessel unipotent group when frame entries stay bounded. Schur's bound read
at one section point, via Sobolev chain in derivative words. -/

@[expose] public section

namespace GRH

attribute [-instance] MeasurableSingletonClass.toDiscreteMeasurableSpace

open MeasureTheory Measure Shape ENNReal Matrix.Norms.L2Operator Subgroup


private lemma openCellChart_ae_bound (𝔰 : Shape) :
    ∀ᵐ t : ℝ, ∀ f : 𝔰.G₁ → ℝ≥0∞,
      ∫⁻ p in 𝔰.openCell ×ˢ Set.univ,
        .ofReal ((gramDiscReal p.1 ^ (𝔰.k - 1) *
          (cayleyDensity 1 (skewColumnEquiv 𝔰.k₀ (p.2.1, 0)) *
            cayleyDensity 1 p.2.2.2.1)) / volU (Fintype.card 𝔰.BesselIndex)) *
            f (circleScalar t * openCellChart p) ≤ ∫⁻ g, f g := by
  let I := {i : 𝔰.κ // i ≠ 𝔰.k₀}
  let A := Fin (𝔰.ϱ + 1)
  let B := Fin 𝔰.ϱ
  let Pair := Matrix B 𝔰.κ ℂ × Matrix B B ℝ
  let Lower := Matrix 𝔰.κ 𝔰.κ ℝ × Pair
  let Unipotents := Pair × Lower
  let Middle := (ℝ × (I → ℂ)) × Unipotents
  let V := Matrix A A ℂ × Middle
  let columnHaar : (volume : Measure (ℝ × (I → ℂ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  let _ : BorelSpace (ℝ × (I → ℂ)) := Prod.borelSpace
  let _ : BorelSpace Pair := Prod.borelSpace
  let _ : BorelSpace Lower := Prod.borelSpace
  let _ : BorelSpace Unipotents := Prod.borelSpace
  let _ : BorelSpace Middle := Prod.borelSpace
  let chartBorel : BorelSpace V := Prod.borelSpace
  let _ : (volume : Measure Pair).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let _ : (volume : Measure Lower).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let measurableUnipotents : MeasurableAdd Unipotents := by
    change MeasurableAdd (Pair × Lower)
    exact ⟨fun r ↦ (measurable_const_add r.1).comp measurable_fst |>.prodMk
      ((measurable_const_add r.2).comp measurable_snd),
      fun r ↦ (measurable_add_const r.1).comp measurable_fst |>.prodMk
        ((measurable_add_const r.2).comp measurable_snd)⟩
  let measurableMiddle : MeasurableAdd Middle := by
    change MeasurableAdd ((ℝ × (I → ℂ)) × Unipotents)
    exact ⟨fun r ↦ (measurable_const_add r.1).comp measurable_fst |>.prodMk
      ((measurable_const_add r.2).comp measurable_snd),
      fun r ↦ (measurable_add_const r.1).comp measurable_fst |>.prodMk
        ((measurable_add_const r.2).comp measurable_snd)⟩
  let unipotentHaar : (volume : Measure Unipotents).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  let finiteUnipotents : SFinite (volume : Measure Unipotents) := by
    change SFinite ((volume : Measure Pair).prod (volume : Measure Lower))
    exact Measure.prod.instSFinite
  let middleHaar : (volume : Measure Middle).IsAddHaarMeasure :=
    @Measure.prod.instIsAddHaarMeasure (ℝ × (I → ℂ)) inferInstance inferInstance inferInstance
      Unipotents inferInstance inferInstance inferInstance volume volume columnHaar
      unipotentHaar finiteUnipotents inferInstance measurableUnipotents
  let finiteMiddle : SFinite (volume : Measure Middle) := by
    change SFinite ((volume : Measure (ℝ × (I → ℂ))).prod (volume : Measure Unipotents))
    exact Measure.prod.instSFinite
  let matrixHaar : (volume : Measure (Matrix A A ℂ)).IsAddHaarMeasure := by
    change (volume : Measure (A → A → ℂ)).IsAddHaarMeasure
    infer_instance
  let chartHaar : (volume : Measure V).IsAddHaarMeasure :=
    @Measure.prod.instIsAddHaarMeasure (Matrix A A ℂ) inferInstance inferInstance inferInstance
      Middle inferInstance inferInstance inferInstance volume volume matrixHaar
      middleHaar finiteMiddle inferInstance measurableMiddle
  obtain ⟨e, he, h_jac⟩ := @openCellChart_jacobian 𝔰
  have chartEstimate := @Haar.lintegral_chart_rotate_le 𝔰.BesselIndex inferInstance 𝔰.J₁
    inferInstance V inferInstance inferInstance e inferInstance inferInstance
    chartBorel chartHaar he
  exact chartEstimate (isOpen_openCell.measurableSet.prod .univ)
    (@openCellChart_injOn 𝔰) h_jac

/-- Let f ≥ 0 be measurable on G₁ and g = `gramDiscReal`, Ω = `Shape.openCell`, c_G =
`Shape.openCellConst`. If L ≤ ∫_Ω c_G g(Z)^{|κ|−1}
∫_H∫_{𝐔⁰}∫_{𝐔⁰} f(u k γ_Z (v h)⁻¹) du dv dh dZ for every k in H, then L ≤ ∫_{G₁} f. -/
lemma le_lintegral_of_gramSection {𝔰 : Shape} {f L} (hf : Measurable f) (h : ∀ k,
  L ≤ ∫⁻ Z in openCell, .ofReal (𝔰.openCellConst * gramDiscReal Z ^ (𝔰.k - 1)) * ∫⁻ h, ∫⁻ v, ∫⁻ u,
  f (u.val * (embedH k * (gramSection Z * (v.val * embedH h)⁻¹))) ∂besselHaar₀ ∂𝔰.besselHaar₀) :
  L ≤ ∫⁻ γ, f γ := by
  obtain ⟨t, rotateEstimate⟩ := (openCellChart_ae_bound 𝔰).exists
  let rotated (g : 𝔰.G₁) := f ((circleScalar t : 𝔰.G₁)⁻¹ * g)
  have cancelRotation : ∫⁻ g, rotated g = ∫⁻ g, f g :=
    lintegral_mul_left_eq_self (μ := (volume : Measure 𝔰.G₁)) f (circleScalar t)⁻¹
  refine (le_trans ?_ (rotateEstimate rotated)).trans_eq cancelRotation
  simp only [rotated, inv_mul_cancel_left]
  grw [← one_mul L,
    ← (by simpa [cayleyDenom] using (lintegral_cayleyDensity_skewColumnEquiv 𝔰.k₀ 0 one_pos) :),
    ← lintegral_mul_const, h (cayleyChart 1 (skewColumnEquiv _ (‹_›, 0)))] <;> try fun_prop
  simp (disch := first | finiteness | with_unfolding_all fun_prop) only [openCellConst,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_unique, sphereDensity, one_pow, mul_one,
    besselHaar₀, ne_eq, mul_inv_rev, ← mul_assoc, lintegral_map, lintegral_eq_cayleyChart,
    det_cayleyDenom_one_ne_zero, not_false_eq_true, Set.ofPred_true, restrict_univ,
    ← lintegral_const_mul, ← ofReal_mul, volume_eq_prod _ (_ × _), openCellChart]
  let U := 𝔰.UnipotentParams
  let C := Matrix 𝔰.κ 𝔰.κ ℝ
  let I := {i : 𝔰.κ // i ≠ 𝔰.k₀}
  let Θ := ℝ × (I → ℂ)
  let u : Measure U := volume
  let c : Measure C := volume
  let θ : Measure Θ := volume
  let _ : SFinite u := by
    change SFinite ((volume : Measure (Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ)).prod
      (volume : Measure (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ)))
    exact Measure.prod.instSFinite
  let _ : SFinite c := by
    change SFinite (volume : Measure (𝔰.κ → 𝔰.κ → ℝ))
    infer_instance
  let _ : SFinite (c.prod u) := Measure.prod.instSFinite
  let _ : SFinite (u.prod (c.prod u)) := Measure.prod.instSFinite
  let _ : SFinite (θ.prod (u.prod (c.prod u))) := Measure.prod.instSFinite
  have restrictProduct :=
    Measure.prod_restrict (μ := (volume : Measure 𝔰.FrameMat))
      (ν := θ.prod (u.prod (c.prod u))) (openCell (𝔰 := 𝔰)) Set.univ
  rw [Measure.restrict_univ] at restrictProduct
  erw [← restrictProduct]
  rw [lintegral_lintegral_swap] <;> try fun_prop
  have unfoldProd := @MeasureTheory.lintegral_prod 𝔰.FrameMat
    (Θ × U × C × U) _ Prod.instMeasurableSpace
    ((volume : Measure 𝔰.FrameMat).restrict openCell) (θ.prod (u.prod (c.prod u))) inferInstance
  erw [unfoldProd _ (by fun_prop)]
  · apply setLIntegral_mono' isOpen_openCell.measurableSet
    intro Z hZ
    have splitTheta := MeasureTheory.lintegral_prod
      (μ := θ) (ν := u.prod (c.prod u))
    erw [splitTheta _ (by fun_prop)]
    apply lintegral_mono
    intro x
    dsimp only
    have splitU := MeasureTheory.lintegral_prod (μ := u) (ν := c.prod u)
    erw [splitU _ (by fun_prop)]
    let F (a : C) (q r : U) :=
      ENNReal.ofReal (cayleyDensity 1 (skewColumnEquiv 𝔰.k₀ (x, 0)) /
        (2 * Real.pi ^ Fintype.card 𝔰.κ / ↑(Fintype.card 𝔰.κ - 1).factorial) *
        (volU 𝔰.k / volU (𝔰.ϱ + (Fintype.card 𝔰.κ + 1 + 𝔰.ϱ))) *
        (2 * Real.pi ^ 𝔰.k / ↑(𝔰.k - 1).factorial) * gramDiscReal Z ^ (𝔰.k - 1)) *
      ENNReal.ofReal (cayleyDensity 1 a / volU (Fintype.card 𝔰.κ)) *
        f (unipotentOf r * embedH (cayleyChart 1 (skewColumnEquiv 𝔰.k₀ (x, 0))) *
          gramSection Z * (embedH (cayleyChart 1 a))⁻¹ * (unipotentOf q)⁻¹)
    change (∫⁻ a, ∫⁻ q, ∫⁻ r, F a q r ∂u ∂u ∂c) ≤ _
    have swap (a : C) : (∫⁻ q, ∫⁻ r, F a q r ∂u ∂u) = ∫⁻ r, ∫⁻ q, F a q r ∂u ∂u :=
      lintegral_lintegral_swap (by unfold F; fun_prop)
    simp_rw [swap]
    erw [lintegral_lintegral_swap (μ := c) (ν := u) (by unfold F; fun_prop)]
    apply lintegral_mono
    intro q
    dsimp only
    have splitC := MeasureTheory.lintegral_prod (μ := c) (ν := u)
    erw [splitC _ (by fun_prop)]
    apply lintegral_mono
    intro a
    apply lintegral_mono
    intro r
    dsimp only [F, Prod.fst, Prod.snd]
    apply le_of_eq
    rw [← ENNReal.ofReal_mul' (by exact div_nonneg (by positivity) (volU_pos _).le)]
    congr 2
    have cardκ : 𝔰.k = Fintype.card 𝔰.κ := rfl
    rw [cardκ]
    field_simp [(volU_pos _).ne', Real.pi_ne_zero]

/-- For `1 ≤ R`, the box of families of entries above the diagonal of a `j × j` complex matrix, all
of norm at most `R`, has volume at most `(2 R) ^ (2 j ^ 2)`. -/
private lemma volume_upperEntries_closedBall_le {j : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    volume (Set.pi ⊤ fun _ : {p : Fin j × Fin j // p.1 < p.2} ↦ Metric.closedBall (0 : ℂ) R) ≤
      ENNReal.ofReal ((2 * R) ^ (2 * j ^ 2)) := by
  -- The box is a product of at most `j ^ 2` discs of area `π R ^ 2 ≤ (2 * R) ^ 2`.
  have h_disc : R ^ 2 * Real.pi ≤ (2 * R) ^ 2 := by nlinarith [Real.pi_le_four, sq_nonneg R]
  have h_card : Fintype.card {p : Fin j × Fin j // p.1 < p.2} ≤ j ^ 2 :=
    (Fintype.card_subtype_le _).trans (by simp [sq])
  suffices h_pow : (R ^ 2 * Real.pi) ^ Fintype.card {p : Fin j × Fin j // p.1 < p.2} ≤
      ((2 * R) ^ 2) ^ j ^ 2 by
    simpa (disch := finiteness) [volume_pi, pow_mul, ← ENNReal.toReal_le_toReal] using h_pow
  grw [h_disc, pow_le_pow_right₀ (by nlinarith) h_card]

/-- Let w, φ ≥ 0 be measurable on G₁, w left `besselS`-invariant, ∫_{𝐔⁰} φ(uy)du ≤ K for all y,
and the frame matrix of s ∈ 𝐔 have entries ≤ R (R ≥ 1) whenever φ(y), φ(sy) ≠ 0. Then ∫φw ≤
K(2R)^{2(ϱ+1)²}∫_{𝐔∖G₁}w. -/
lemma lintegral_mul_le_of_frameMatrix_le {𝔰 : Shape} {w φ : 𝔰.G₁ → _} {K R} (hw : Measurable w)
  (hφ : Measurable φ) (hwU : besselS.FixesLeft w) (h : ∀ y, ∫⁻ u, φ (u * y) ∂𝔰.besselHaar₀ ≤
  K) (hR : ∀ y, φ y ≠ 0 → ∀ s ∈ besselU, φ (s * y) ≠ 0 → ∀ a b, ‖frameMatrix s a b‖ ≤ R) (h1 : 1 ≤
  R) : ∫⁻ y, φ y * w y ≤ K * .ofReal ((2 * R) ^ (2 * 𝔰.n ^ 2)) * ∫⁻ y, w y ∂besselQuotMeasure := by
  -- Unfold along `besselU`; it suffices to bound the integral of `φ (s * y)` over `s ∈ besselU`.
  -- Write `s = u * liftUnitri x * u₀` with `u ∈ besselU0` and `φ (u₀ * y) ≠ 0`: the integral
  -- over `u` is at most `K`, and it vanishes unless all coordinates of `x` have norm at most `R`.
  let box : Set (UpperEntries 𝔰.n) := .pi ⊤ fun _ ↦ Metric.closedBall 0 R
  have inner_le (y : 𝔰.G₁) : ∫⁻ u : (𝔰.middleGram (1 : ℂ)).besselU, φ (u * y) ∂𝔰.besselHaar ≤
      K * .ofReal ((2 * R) ^ (2 * 𝔰.n ^ 2)) := by
    by_cases! hφy : ∀ u : (𝔰.middleGram (1 : ℂ)).besselU, φ (u * y) = 0
    · simp [hφy]
    obtain ⟨u₀, hu₀⟩ := hφy
    -- Outside the box the integrand vanishes, by `hR` at `u₀ * y`.
    have h_zero (x : UpperEntries 𝔰.n) (hx : x ∉ box) (u : (𝔰.middleGram (1 : ℂ)).besselU0) :
        φ (u * (liftUnitri x * (u₀ * y))) = 0 := by
      refine by_contra fun hu ↦ hx fun ⟨(a, b), hab⟩ _ ↦ ?_
      obtain ⟨hu_mem, hu_frame⟩ := mem_besselU0_iff.1 u.prop
      have h_entry : ‖frameMatrix (u * liftUnitri x : 𝔰.G₁) a b‖ ≤ R :=
        hR _ hu₀ _ (mul_mem hu_mem (liftUnitri_mem_besselU x)) (by rwa [mul_assoc]) a b
      have h_frame : frameMatrix (u * liftUnitri x : 𝔰.G₁) = unitriMatrix x := by
        simp [frameMatrix_mul, liftUnitri_mem_besselU, hu_frame]
      simpa [h_frame, unitriMatrix, hab] using h_entry
    calc
      _ = ∫⁻ x, ∫⁻ u, φ (u.val * (liftUnitri x * (u₀.val * y))) ∂𝔰.besselHaar₀ := by
        rw [← lintegral_mul_right_eq_self (μ := 𝔰.besselHaar)
          (fun u : besselU ↦ φ (u.val * y)) u₀, Shape.besselHaar,
          lintegral_map (by fun_prop) (by fun_prop), lintegral_prod _ (by fun_prop)]
        simp [mul_assoc]
      _ = ∫⁻ x in box, ∫⁻ u, φ (u.val * (liftUnitri x * (u₀.val * y))) ∂𝔰.besselHaar₀ :=
        (setLIntegral_eq_of_support_subset <|
          Function.support_subset_iff'.2 fun x hx ↦ by simp [h_zero x hx]).symm
      _ ≤ K * volume box := by grw [h, setLIntegral_const]
      _ ≤ _ := mul_le_mul' le_rfl (volume_upperEntries_closedBall_le h1)
  calc _ = ∫⁻ y, ∫⁻ u, φ (u • y) * w (u • y) ∂𝔰.besselHaar ∂besselQuotMeasure :=
      (lintegral_orbitMeasure_lintegral (ν := 𝔰.besselHaar)
        (μ := (volume : Measure 𝔰.G₁)) (hφ.mul hw)).symm
    -- The weight `w` is left invariant, so it leaves the inner integral.
    _ = ∫⁻ y, (∫⁻ u, φ (u.val * y) ∂𝔰.besselHaar) * w y ∂besselQuotMeasure := by
      simp (disch := fun_prop) only [← lintegral_mul_const]
      simp [Subgroup.smul_def, smul_eq_mul, SetLike.coe_mem, mem_unitriGroup_of_mem_besselU, hwU]
    _ ≤ _ := by
      have p : ∫⁻ y, (K * .ofReal ((2 * R) ^ (2 * 𝔰.n ^ 2))) * w y ∂besselQuotMeasure =
          K * .ofReal ((2 * R) ^ (2 * 𝔰.n ^ 2)) * ∫⁻ y, w y ∂besselQuotMeasure :=
        lintegral_const_mul _ hw
      rw [← p]
      exact lintegral_mono fun y ↦ mul_le_mul' (inner_le y) le_rfl

open Complex ComplexOrder Fintype Matrix Metric Real Set Norms.L2Operator

/-- The lower bound of the chart density controls the integrals over the two fixer factors. -/
private lemma lintegral_fixerChart_le {𝔰 : Shape} {c : ℝ} (hc : 0 < c)
    {Q : Set 𝔰.FrameMat} (hQ : MeasurableSet Q) (openQ : Q ⊆ 𝔰.openCell)
    (disc : ∀ Z ∈ Q, c ≤ gramDiscReal Z) {w : 𝔰.G₁ → ℝ≥0∞}
    (invariant : besselS.FixesLeft w)
    {χ : 𝔰.G₁ → ℝ≥0∞} (mχ : Measurable χ)
    (cutoff : ∀ g : 𝔰.G₁, ∫⁻ u : besselU0, χ (u.val * g) ∂𝔰.besselHaar₀ = 1)
    (k : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    ∫⁻ Z in Q, ∫⁻ ω : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × besselU0,
      w (gramSection Z * (ω.2.val * embedH ω.1)⁻¹) ∂
        (ENNReal.ofReal (𝔰.openCellConst * c ^ (𝔰.k - 1)) • volume.prod 𝔰.besselHaar₀) ≤
    ∫⁻ Z in 𝔰.openCell, ENNReal.ofReal (𝔰.openCellConst * gramDiscReal Z ^ (𝔰.k - 1)) *
      ∫⁻ h, ∫⁻ v, ∫⁻ u,
        ((realFrameGram ⁻¹' Q).indicator χ *
          w) (u.val * (embedH k * (gramSection Z * (v.val * embedH h)⁻¹)))
          ∂𝔰.besselHaar₀ ∂𝔰.besselHaar₀ := by
  refine le_trans ?_ (lintegral_mono_set openQ)
  apply setLIntegral_mono' hQ
  intro Z hZ
  have fiber (h : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (v : besselU0) :
      (∫⁻ u : besselU0, ((realFrameGram ⁻¹' Q).indicator χ * w)
        (u.val * (embedH k * (gramSection Z * (v.val * embedH h)⁻¹))) ∂𝔰.besselHaar₀) =
        w (gramSection Z * (v.val * embedH h)⁻¹) := by
    let g : 𝔰.G₁ := gramSection Z * (v.val * embedH h)⁻¹
    have embedMem (l : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) : embedH l ∈ besselH := by
      simp [embedH]
    have gram (u : besselU0) : realFrameGram (u.val * (embedH k * g)) = Z := by
      have rightMem : (v.val * embedH h)⁻¹ ∈ besselU0 ⊔ besselH :=
        inv_mem (mul_mem (mem_sup_left v.property) (mem_sup_right (embedMem h)))
      rw [(realFrameGram_mul_invariant (s := u.val) (x := embedH k * g)
        (mem_sup_left u.property)).1,
        (realFrameGram_mul_invariant (s := embedH k) (x := g)
          (mem_sup_right (embedMem k))).1]
      unfold g
      rw [(realFrameGram_mul_invariant (x := gramSection Z) rightMem).2,
        realFrameGram_gramSection (openQ hZ)]
    have same (u : besselU0) : w (u.val * (embedH k * g)) = w g := by
      rw [invariant _ (besselU0_sup_besselH_le_besselS (mem_sup_left u.property)),
        invariant _ (besselU0_sup_besselH_le_besselS (mem_sup_right (embedMem k)))]
    have pointwise (u : besselU0) : ((realFrameGram ⁻¹' Q).indicator χ * w)
        (u.val * (embedH k * g)) = χ (u.val * (embedH k * g)) * w g := by
      change (realFrameGram ⁻¹' Q).indicator χ _ * w _ = _
      rw [indicator_of_mem (mem_preimage.2 (gram u ▸ hZ)), same u]
    change (∫⁻ u : besselU0, ((realFrameGram ⁻¹' Q).indicator χ * w)
      (u.val * (embedH k * g)) ∂𝔰.besselHaar₀) = w g
    simp_rw [pointwise]
    rw [lintegral_mul_const (μ := 𝔰.besselHaar₀) _ (by fun_prop), cutoff, one_mul]
  simp_rw [fiber]
  rw [lintegral_smul_measure, smul_eq_mul]
  grw [MeasureTheory.lintegral_prod_le]
  gcongr
  · exact 𝔰.openCellConst_pos.le
  · exact disc Z hZ

/-- Let F satisfy `HasSchurBound` with constants P ≥ 8r, D; let 𝐠 ≥ c > 0 and `IsBoundedInCell`
(bound P) hold within P⁻⁶ of Z; let φ be measurable, integrable, zero where ‖y‖ > P²⁰. Then
c_G c^{k−1} ∫∫ ‖∫ φ(y)F(γ_Z(uh)⁻¹y) dy‖² dh du ≤ P^{2000(ϱ+1)²} D ∫|φ|², over h ∈ U(κ), u ∈
𝐔⁰, ‖u‖ ≤ P²⁰. -/
lemma lintegral_gramSection_integral_le {𝔰 : Shape} {I} [Fintype I] {P c : ℝ} {D rep F}
  {Z : 𝔰.FrameMat} (hP : 8 * 𝔰.r ≤ P) (hV : HasSchurBound (I := I) F rep P D) (hc : 0 < c) (B : ∀
    {y}, y ∈ ball Z (P ^ 6)⁻¹ → c
  ≤ gramDiscReal y ∧ IsBoundedInCell y P) {φ : _ → ℂ} (hφ : Measurable φ) (hi : Integrable φ) (hφ' :
  ∀ y, φ y ≠ 0 → ‖y.val.val‖ ≤ P ^ 20) : ∫⁻ ω in {ω | ‖ω.2.val.val.val‖ ≤ P ^ 20}, ‖∫ y,
  φ y • F (gramSection
  Z * (ω.2.val * embedH ω.1)⁻¹ * y)‖ₑ ^ 2 ∂ENNReal.ofReal (𝔰.openCellConst * c ^ (𝔰.k - 1)) •
  volume.prod 𝔰.besselHaar₀ ≤ .ofReal (P ^ (2000 * 𝔰.n ^ 2)) * D * ∫⁻ y, ‖φ y‖ₑ ^ 2 := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique, Nat.cast_add,
    Nat.cast_one, mul_comm] at hP
  have ⟨h1, h8, _⟩ : 1 ≤ P ∧ 8 ≤ P ∧ |P| = P := by grind
  let e :=
    (basisOneI.smulTower (A := 𝔰.FrameMat) (stdBasis ..)).equivFun.symm.toContinuousLinearEquiv
  obtain ⟨he, he'⟩ : MeasurePreserving (Z + e ·) ∧ ∀ x, ‖e x‖ ≤ _ * (‖x‖ + ‖x‖) := by
    use (HasGaussianIntegral.measurePreserving e.toLinearEquiv ?_).add_left ..,
        fun _ ↦ l2_opNorm_le_of_apply ?_
      <;> simp [e, ite_and, sum_prod_type, stdBasis_eq_single, Matrix.sum_apply, norm_le_pi_norm,
      ← sq, -norm_eq_abs, RCLike.norm_sq_eq_def, norm_add_le_of_le, single_apply]
  choose bg o bi bn _ using fun {y} h ↦ B (ball_half_subset y h (mem_ball_self (by bound)))
  set Q := ball Z _
  have hx {x} (h : x ∈ Icc 0 fun _ ↦ (P ^ 8)⁻¹) : Z + e x ∈ Q := by
    grw [add_mem_ball_iff_norm, he', ← dist_zero_right, dist_le_of_mem_pi_Icc h (by grind)]
    simp [*, field]; nlinarith
  let ψ := List.foldr (fun ((a, b), c, d) ψ y ↦ ψ y * (y⁻¹.val a d * y.val c b / P ^ 40)) φ
  choose _ hψ using (List.rec (by tauto) fun _ _ ⟨h, k⟩ ↦ ⟨h.mul (by fun_prop), fun y ↦
    (norm_mul_le_of_le (k y) le_rfl).trans ((em' (φ y = 0)).elim (by grw [norm_div, norm_mul,
    norm_apply_le_l2_opNorm, norm_apply_le_l2_opNorm, U.norm_inv, hφ' _ ·]; simp [*, field])
    (by simp [·]))⟩ : ∀ i, Measurable (ψ i) ∧ ∀ y, ‖ψ i y‖ ≤ ‖φ y‖)
  have iψ i := hi.mono (by fun_prop) (.of_forall (hψ i)); choose V v hW hd hs using hV
  let T i g y := ψ i y • V (i.map (·.1)) (g * y)
  let K : ℝ≥0∞ := ENNReal.ofReal ((2 * P ^ 2) ^ (2 * 𝔰.n ^ 2)) *
    (ENNReal.ofReal (P ^ (2 * (2 * 𝔰.n ^ 2))) * D * ∫⁻ y, ‖φ y‖ₑ ^ 2)
  refine (lintegral_congr (by simp [T, ψ, v])).trans_le
    ((sobolev_chain (K := K) (Λ := P ^ 112) (ε := (P ^ 8)⁻¹)
      (fun i x (a, b) ↦ ∫ y, T i (gramSection (Z + e x) * (embedH a⁻¹ * b.val⁻¹)) y)
      (by fun_prop) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ h1))
      (ae_restrict_of_forall_mem (measurableSet_le (by fun_prop) measurable_const)
        fun ω h i j x _ k ↦ ?_)
      (fun i hi ↦ ?_)).trans ?_)
  · let p t := Z + e (Function.update x j t)
    let g t := gramSection (p t) * (embedH ω.1⁻¹ * ω.2.val⁻¹)
    choose! A hA' hA using fun {t} (q : p t ∈ Q) ↦ show ∃ A, HasDerivAt (g · |>.val.val) (g t *
        A) t ∧
        ‖P ^ 40 • A‖ ≤ P ^ 112 by
      have ⟨a, b⟩ := norm_sectionMatrix_le (o q) (by positivity) h8 fun _ k ↦
        (B (ball_half_subset _ q k)).2
      refine ⟨_, ((((gramSection_eventuallyEq (o q)).hasFDerivAt_iff.2
        (differentiableAt_sectionMatrix (o q)).hasFDerivAt
        ).comp_hasDerivAt _ ((e.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_update ..)).const_add Z)
        ).mul_const _).congr_deriv (by rw [Units.mul_inv_cancel_left]), ?_⟩
      grw [norm_smul, norm_mul_le, ← Subgroup.coe_inv, U.norm_inv, Subgroup.coe_mul, Units.val_mul,
        norm_mul_le, norm_mul_le, norm_embedH_mul, U.norm_inv, h.out, h.out, coe_gramSection,
        (fderiv ..).le_opNorm, e.coe_coe, he', a, b] <;> simp [Pi.norm_single, *, field]; nlinarith
    have s i j := (hW j).integrable_smul (iψ i)
    refine ⟨_, (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun t y ↦ ∑ l, (P ^ 40 •
      A) l.2.2 l.2.1 • T (l :: i) (g t) y) ((isOpen_ball.preimage (f := p) ?_).mem_nhds
      (hx k)) (.of_forall (by fun_prop)) ?_ ?_ (.of_forall fun y t ↦ (by grw [norm_sum_le,
      norm_smul_le, norm_apply_le_l2_opNorm, hA ·, norm_smul_le, (hW _).bounded.choose_spec])) ?_
      (.of_forall fun y t q ↦ .congr_deriv (.fun_const_smul _ (hd _ (g · * y) (y⁻¹ * A * y) _
      (by simpa [mul_assoc] using (hA' q).mul_const _))) ?_)).2, by
      rename_i t
      let term (l : (𝔰.BesselIndex × 𝔰.BesselIndex) × 𝔰.BesselIndex × 𝔰.BesselIndex)
          (y : 𝔰.G₁) := (P ^ 40 • A (t := t)) l.2.2 l.2.1 • T (l :: i) (g t) y
      have term_integrable l : Integrable (term l) volume :=
        Integrable.smul ((P ^ 40 • A (t := t)) l.2.2 l.2.1)
          (s (l :: i) ((l :: i).map Prod.fst) (g t))
      have expansion : (∫ y, ∑ l, term l y) = ∑ l, ∫ y, term l y :=
        integral_finsetSum (f := term) Finset.univ (fun l _ ↦ term_integrable l)
      change ‖∫ y, ∑ l, term l y‖ ≤ _
      rw [expansion]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      dsimp only [term]
      rw [integral_smul]
      grw [norm_smul_le, norm_apply_le_l2_opNorm, hA (hx k)]⟩ <;> try fun_prop
    simp only [InvMemClass.coe_inv, coe_units_inv, Finset.smul_sum, smul_smul,
      Matrix.smul_apply, real_smul, Complex.ofReal_pow, List.foldr_cons, List.map_cons,
      sum_prod_type, ψ, T]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    congr 1
    generalize List.foldr _ φ i y = weight
    field_simp [(show (P : ℂ) ≠ 0 by exact_mod_cast (one_pos.trans_le h1).ne')]
  · have ⟨χ, mχ, v⟩ := (@isUnimodularHaar_besselHaar₀ 𝔰).out
    simp only [Subgroup.smul_def] at v
    have wordLength : i.length ≤ 2 * 𝔰.n ^ 2 := by
      simpa only [Fintype.card_prod, Fintype.card_fin, pow_two, Shape.n] using hi
    let w (g : 𝔰.G₁) := ‖∫ y, T i g y‖ₑ ^ 2
    let cut := (realFrameGram ⁻¹' Q).indicator χ
    have mw : Measurable w := by unfold w; fun_prop
    have mc : Measurable cut :=
      mχ.indicator (s := realFrameGram ⁻¹' Q)
        (measurableSet_ball.preimage (by fun_prop [frameGram]))
    have inv : besselS.FixesLeft w := by
      intro s hs g
      exact congrArg (fun value : ℝ≥0∞ ↦ value ^ 2)
        ((hW _).enorm_integral_besselS_mul hs (ψ i) g)
    have orbit (g : 𝔰.G₁) : ∫⁻ u : besselU0, χ (u.val * g) ∂𝔰.besselHaar₀ = 1 := v g
    refine (le_lintegral_of_gramSection (f := cut * w) (by fun_prop) fun k ↦ ?_).trans ?_
    · let chart (Y : 𝔰.FrameMat) := ∫⁻ ω : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × besselU0,
          w (gramSection Y * (ω.2.val * embedH ω.1)⁻¹) ∂
            (ENNReal.ofReal (𝔰.openCellConst * c ^ (𝔰.k - 1)) • volume.prod 𝔰.besselHaar₀)
      refine (lintegral_mono (g := fun x ↦ chart (Z + e x)) fun x ↦ ?_).trans
        ((lintegral_mono_set (t := (fun x ↦ Z + e x) ⁻¹' Q) fun _ hx' ↦ hx hx').trans ?_)
      · have inverse (h : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
            embedH h⁻¹ = ((toBesselH 𝔰 1) h)⁻¹ := (toBesselH 𝔰 1).map_inv h
        have shift (ω : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × besselU0) :
            (ω.2.val * embedH ω.1)⁻¹ = ((toBesselH 𝔰 1) ω.1)⁻¹ * ω.2.val⁻¹ :=
          _root_.mul_inv_rev _ _
        dsimp only [chart]
        simp_rw [inverse, shift]
        exact setLIntegral_le_lintegral _ _
      · erw [he.setLIntegral_comp_preimage measurableSet_ball (by unfold chart w; fun_prop)]
        exact lintegral_fixerChart_le hc measurableSet_ball (fun _ ↦ o)
          (fun _ ↦ bg) inv mχ orbit k
    · change ∫⁻ g, cut g * w g ≤ _
      have cutBounding (y : 𝔰.G₁) (hy : cut y ≠ 0) (s : 𝔰.G₁) (hs : s ∈ besselU)
          (hsy : cut (s * y) ≠ 0) (a b : Fin 𝔰.n) : ‖frameMatrix s a b‖ ≤ P ^ 2 := by
        have hyQ : realFrameGram y ∈ Q := mem_preimage.1 (mem_of_indicator_ne_zero hy)
        have hsyQ : realFrameGram (s * y) ∈ Q := mem_preimage.1 (mem_of_indicator_ne_zero hsy)
        have adjoint : realFrameGram y * (realFrameGram (s * y))⁻¹ = (frameMatrix s)ᴴ := by
          simp [realFrameGram_eq_frameMatrix_mul y hs, (o hsyQ).1]
        calc
          _ = ‖(realFrameGram y * (realFrameGram (s * y))⁻¹) b a‖ := by simp [adjoint]
          _ ≤ ‖realFrameGram y * (realFrameGram (s * y))⁻¹‖ := norm_apply_le_l2_opNorm b a
          _ ≤ P ^ 2 := by simpa [pow_two] using norm_mul_le_of_le (bn hyQ) (bi hsyQ)
      have orbitCut (g : 𝔰.G₁) : ∫⁻ u : besselU0, cut (u.val * g) ∂𝔰.besselHaar₀ ≤ 1 :=
        (lintegral_mono fun u ↦ indicator_le_self _ χ _).trans_eq (orbit g)
      refine (lintegral_mul_le_of_frameMatrix_le mw mc inv orbitCut cutBounding
        (one_le_pow₀ h1)).trans ?_
      change _ ≤ K
      dsimp only [K, w, T]
      have schur := hs (i.map Prod.fst) (by simpa only [List.length_map] using wordLength)
        (ψ i) (iψ i)
      grw [one_mul, schur, i.length_map, wordLength, eNorm_le_iff_norm_le.2 (hψ ..)]
  · have rank_le : (𝔰.r : ℝ) ≤ P := by
      have rP : (𝔰.r : ℝ) * 8 ≤ P := by simpa using hP
      linarith [Nat.cast_nonneg (α := ℝ) 𝔰.r]
    have letters : (𝔰.r : ℝ) ^ 4 * P ^ 112 ≤ P ^ 116 := by
      rw [show P ^ 116 = P ^ 4 * P ^ 112 by ring]
      gcongr
    have cost : 2 * P ^ 8 * (1 + ((𝔰.r : ℝ) ^ 4 * P ^ 112) ^ 2) ≤ P ^ 242 := by
      calc
        _ ≤ 2 * P ^ 8 * (1 + (P ^ 116) ^ 2) := by gcongr
        _ ≤ 2 * P ^ 8 * (2 * P ^ 232) := by
          rw [← pow_mul, show 116 * 2 = 232 by decide]
          gcongr
          linarith [one_le_pow₀ h1 (n := 232)]
        _ = 4 * P ^ 240 := by ring
        _ ≤ P ^ 242 := by
          rw [show P ^ 242 = P ^ 2 * P ^ 240 by ring]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have volumeBound : 2 * P ^ 2 ≤ P ^ 3 := by
      calc
        _ ≤ P * P ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [h8] : (2 : ℝ) ≤ P) (sq_nonneg P)
        _ = _ := by ring
    have letters_card :
        (Fintype.card ((𝔰.BesselIndex × 𝔰.BesselIndex) × 𝔰.BesselIndex × 𝔰.BesselIndex) : ℝ) =
          (𝔰.r : ℝ) ^ 4 := by
      simp only [Fintype.card_prod, Nat.cast_mul]
      ring
    have coords_card :
        Fintype.card (Fin 2 × Fin 𝔰.n × Fin 𝔰.n) = 2 * 𝔰.n ^ 2 := by
      simp [pow_two]
    rw [letters_card, coords_card, div_inv_eq_mul]
    calc
      _ ≤ ENNReal.ofReal ((P ^ 242) ^ (2 * 𝔰.n ^ 2)) *
          (ENNReal.ofReal ((P ^ 3) ^ (2 * 𝔰.n ^ 2)) *
            (ENNReal.ofReal (P ^ (2 * (2 * 𝔰.n ^ 2))) * D * ∫⁻ y, ‖φ y‖ₑ ^ 2)) := by
        unfold K
        gcongr
      _ = ENNReal.ofReal (P ^ (494 * 𝔰.n ^ 2)) * D * ∫⁻ y, ‖φ y‖ₑ ^ 2 := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        ring
      _ ≤ _ := by gcongr; omega

end GRH
