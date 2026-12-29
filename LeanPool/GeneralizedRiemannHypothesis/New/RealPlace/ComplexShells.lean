/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.LocalTheorem
public import LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.ComplexGauge

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Summing the local theorem over shells at C; explicit band bound for forms. -/

@[expose] public section

namespace GRH

open scoped WithCStarModule

noncomputable section

open InnerProductSpace MeasureTheory Size Fintype Real Level Shape ENNReal Finset Gauge
  RealPlaceSizes
variable {j s : ℕ} {𝔰 : Shape} {I : Type} [Fintype I] (F : C(𝔰.G₁, EuclideanSpace ℂ I))
  {p q : ℕ → ℂˣ} {ρ L t ε b : ℝ} {rep F₀ n W}

/-- A pair (F₀, F) of a Bessel function and its cut satisfying `IsCutPair` b n, with numerical
conditions: ρ a fixed power of b, |κ| = s + 3(ϱ+1) + 2, and lower bounds on ρ, s, |κ|, ϱ, b. -/
structure IsCutBessel rep ρ s b F₀ n extends IsCutPair b n rep (·.rec F₀ F), RealPlaceSizes 𝔰 ρ s b

namespace IsCutBessel

variable {F} (hF : IsCutBessel F rep ρ s b F₀ n) (hj : j ≤ 𝔰.ϱ)

/-- The number (vol U(k)/vol U(r))/(λ|I|)², with k, r the ranks of X₀ and the whole space, and λ
= `RealPlaceSizes.haarRatio` the ratio of 𝐌 to the Haar measure of G₁. -/
def formConst := volU 𝔰.k / volU 𝔰.r / (hF.haarRatio.toReal * card I) ^ 2

lemma isCut_complexLevel : hF.complexLevel.IsCut F := by
  have h := hF.isBesselFunction .cut
  refine ⟨⟨h.toIsBoundedMeasurable, ?_⟩,
    (_root_.GRH.exists_norm_le_of_besselSize_le <| hF.rho_eq ▸ hF.inCut_of_ne_zero _ ·)⟩
  intro u hu x
  rw [hF.complexLevel_g, inv_one, Units.val_one, one_mul]
  change F (u * x) = wave (simpleRootSum u) • F x
  exact h.map_U u hu x

lemma volumeExponent_eq : hF.complexLevel.volumeExponent =
  s := by simp [Level.volumeExponent, hF.k_eq]

/-- For F satisfying `IsCutBessel`, some L ≥ ρ makes p, q heads of length j for the gauge of size
L, and L^K ≤ R^{(K+6)(2j+1)}·𝐡(p)𝐡(q), 𝐡 = `headWeight` K j, for every R ≥ ρ bounding all
|p₁⋯p_l|, |q₁⋯q_l|, l ≤ j. -/
lemma exists_gauge_isHead j p q K : ∃ L, ∃ h : ρ ≤ L, (hF.gauge h).IsHead j p ∧ (hF.gauge h).IsHead
  j q ∧ ∀ R ≥ ρ, (∀ l ≤ j, ‖(∏ a ∈ range l, p a).val‖ ≤ R ∧ ‖(∏ a ∈ range l, q a).val‖ ≤ R) →
  L ^ K ≤ R ^ ((K + 6) * (2 * j + 1)) * (headWeight K j p * headWeight K j q) := by
  have n {L B R} {x : ℂˣ} (c : L ^ K ≤ B) (h : ‖x.val‖ ≤ R) (hL : 1 ≤ L)
      (hR : 1 ≤ R) : max L ‖x.val‖⁻¹ ^ K ≤ B * (R ^ (K + 6) * dampedPower K ‖x.val‖⁻¹) := by
    let v := ‖x.val‖⁻¹
    have vNonneg : 0 ≤ v := by dsimp [v]; positivity
    have large : max L v ≤ L * max 1 v :=
      max_le (le_mul_of_one_le_right (by positivity) (le_max_left 1 v))
        ((le_max_right 1 v).trans (le_mul_of_one_le_left (by positivity) hL))
    have factor : max 1 v ^ K ≤ R ^ (K + 6) * dampedPower K v := by
      by_cases hv : 1 ≤ v
      · rw [max_eq_right hv, dampedPower, min_eq_left hv, one_pow, mul_one]
        exact le_mul_of_one_le_left (pow_nonneg vNonneg _) (one_le_pow₀ hR)
      · have hv' : v ≤ 1 := le_of_not_ge hv
        rw [max_eq_left hv', one_pow, dampedPower, min_eq_right hv',
          ← pow_add]
        change 1 ≤ R ^ (K + 6) * ‖x.val‖⁻¹ ^ (K + 6)
        rw [← mul_pow, ← one_pow (K + 6)]
        have pos : 0 < ‖x.val‖ := norm_pos_iff.2 x.ne_zero
        exact pow_le_pow_left₀ zero_le_one ((le_mul_inv_iff₀ pos).2 (by simpa using h)) _
    exact (pow_le_pow_left₀ (by positivity) large K).trans
      (by
        rw [mul_pow]
        exact mul_le_mul c factor (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
          ((pow_nonneg (by linarith) _).trans c))
  have head (L : ℝ) (hL : ρ ≤ L) (v : ℕ → ℂˣ) (j : ℕ) :
      (hF.gauge hL).IsHead j v ↔ ∀ l ≤ j, ‖(∏ a ∈ range l, v a).val‖⁻¹ ≤ L := by
    simp only [IsHead, RealPlaceSizes.gauge, Set.mem_ofPred_eq, Units.val_inv_eq_inv_val,
      norm_inv, pow_one]
  have oneLe : 1 ≤ ρ := by linarith [hF.ten_le]
  simp only [head, exists_prop]
  induction j with
  | zero =>
    refine ⟨ρ, le_rfl, ?_, ?_, fun R hR _ ↦ ?_⟩
    · simpa using oneLe
    · simpa using oneLe
    · simp only [headWeight, range_zero, Finset.prod_empty, Nat.mul_zero, zero_add, mul_one]
      exact (pow_le_pow_left₀ (by linarith) hR K).trans
        (pow_le_pow_right₀ (oneLe.trans hR) (by omega))
  | succ j ih =>
    obtain ⟨L, hL, hp, hq, bound⟩ := ih
    let x : ℂˣ := ∏ a ∈ range (j + 1), p a
    let y : ℂˣ := ∏ a ∈ range (j + 1), q a
    let enlarged := max (max L ‖x.val‖⁻¹) ‖y.val‖⁻¹
    have grow : L ≤ enlarged := le_max_of_le_left (le_max_left ..)
    have headP : ∀ l ≤ j + 1, ‖(∏ a ∈ range l, p a).val‖⁻¹ ≤ enlarged := by
      intro l hl
      rcases lt_or_eq_of_le hl with earlier | rfl
      · exact (hp l (Nat.le_of_lt_succ earlier)).trans grow
      · exact le_max_of_le_left (le_max_right ..)
    have headQ : ∀ l ≤ j + 1, ‖(∏ a ∈ range l, q a).val‖⁻¹ ≤ enlarged := by
      intro l hl
      rcases lt_or_eq_of_le hl with earlier | rfl
      · exact (hq l (Nat.le_of_lt_succ earlier)).trans grow
      · exact le_max_right ..
    refine ⟨enlarged, hL.trans grow, headP, headQ, fun R hR limits ↦ ?_⟩
    obtain ⟨hx, hy⟩ := limits (j + 1) le_rfl
    have first := n (x := x) (bound R hR fun l hl ↦ limits l (by omega))
      hx (oneLe.trans hL) (oneLe.trans hR)
    refine (n (x := y) first hy (le_max_of_le_left (oneLe.trans hL)) (oneLe.trans hR)).trans_eq ?_
    simp [headWeight, prod_range_succ, x, y, norm_prod, pow_add]
    ring

private lemma pairing_norm_product_le (hW : Place.IsBessel W 1)
    (hε : ∫⁻ y, ‖W y‖ₑ ^ 2 ∂besselQuotMeasure ≤ .ofReal ε ^ 2 * card I) :
    hF.complexLevel.pairingNorm F F * hF.complexLevel.pairingNorm F W ≤
      (ENNReal.ofReal ε * (hF.haarRatio * card I) ^ 2) ^ 2 := by
  have c := hF.isCut_complexLevel
  obtain ⟨_, _, N, _⟩ := hF.haarRatio_spec
  have invariant {v : (𝔰.middleGram (1 : ℂ)).G → EuclideanSpace ℂ I}
      (hv : Place.IsBessel v 1) : besselU.FixesLeft (fun y ↦ ‖v y‖ₑ ^ 2) := by
    intro u hu x
    change ‖v (u * x)‖ₑ ^ 2 = ‖v x‖ₑ ^ 2
    rw [hv.law u hu x, eNorm_smul, Units.val_one, one_mul]
    change (‖wave (simpleRootSum u)‖ₑ * ‖v x‖ₑ) ^ 2 = ‖v x‖ₑ ^ 2
    simp [← ofReal_norm]
  have measurableF := c.stronglyMeasurable.eNorm.pow_const 2
  have besselF : Place.IsBessel F 1 := by
    simpa only [hF.complexLevel_g, inv_one] using c.toIsBessel
  have product {v : (𝔰.middleGram (1 : ℂ)).G → EuclideanSpace ℂ I}
      (hv : Measurable fun y ↦ ‖v y‖ₑ ^ 2) :
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖F x‖ * ‖v y‖) ^ 2 ∂hF.complexLevel.upperMeasure 0
        ∂hF.complexLevel.upperMeasure 0) =
        (∫⁻ x, ‖F x‖ₑ ^ 2 ∂hF.complexLevel.upperMeasure 0) *
          ∫⁻ y, ‖v y‖ₑ ^ 2 ∂hF.complexLevel.upperMeasure 0 := by
    calc
      _ = ∫⁻ x, ‖F x‖ₑ ^ 2 * (∫⁻ y, ‖v y‖ₑ ^ 2 ∂hF.complexLevel.upperMeasure 0)
          ∂hF.complexLevel.upperMeasure 0 := by
        apply lintegral_congr
        intro x
        calc
          _ = ∫⁻ y, ‖F x‖ₑ ^ 2 * ‖v y‖ₑ ^ 2 ∂hF.complexLevel.upperMeasure 0 := by
            apply lintegral_congr
            intro y
            rw [← ofReal_norm (F x), ← ofReal_norm (v y), ← mul_pow,
              ← ENNReal.ofReal_mul (norm_nonneg _)]
          _ = _ := lintegral_const_mul _ hv
      _ = _ := lintegral_mul_const _ measurableF
  have pairingBound {v : (𝔰.middleGram (1 : ℂ)).G → EuclideanSpace ℂ I}
      (hv : Place.IsBessel v 1) :
      hF.complexLevel.pairingNorm F v ≤
        (hF.haarRatio * ∫⁻ x, ‖F x‖ₑ ^ 2 ∂besselQuotMeasure) *
        (hF.haarRatio * ∫⁻ y, ‖v y‖ₑ ^ 2 ∂besselQuotMeasure) := by
    rw [← N _ measurableF (invariant besselF),
      ← N _ (hv.stronglyMeasurable.eNorm.pow_const 2) (invariant hv),
      ← product (hv.stronglyMeasurable.eNorm.pow_const 2)]
    apply lintegral_mono
    intro x
    apply lintegral_mono
    intro y
    change ‖⟪F x, v y⟫_ℂ‖ₑ ^ 2 ≤ ENNReal.ofReal (‖F x‖ * ‖v y‖) ^ 2
    rw [← ofReal_norm]
    exact pow_le_pow_left (ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)) 2
  grw [pairingBound besselF, pairingBound hW, hε, hF.lintegral_sq_cut_le]
  ring_nf
  rfl

include hj

private lemma exists_floorValues_volume_le {R : ℝ} {hL : ρ ≤ L}
    (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q)
    (hR : ρ ≤ R) (wide : L ^ (10 * 𝔰.n) ≤ R) (hScale : ρ ≤ R ^ (99 * 𝔰.n))
    {x y : 𝔰.G₁} (outside : x ∉ (hF.gauge hScale).positionsOfSize)
    (nonzero : ⟪F y, F (y * x)⟫_ℂ ≠ 0)
    (np : hF.complexLevel.IsNear j ((weylElem j p)⁻¹ * y))
    (nq : hF.complexLevel.IsNear j ((weylElem j q)⁻¹ * (y * x))) :
    ∃ a : Fin 𝔰.ϱ, j ≤ a.val ∧
      volume (hF.complexLevel.floorValues a y x) ≤ volume (Metric.ball (0 : ℂ) R⁻¹) := by
  by_contra! noFloor
  have pos : 0 < R := by linarith [hF.ten_le]
  have firstNonzero : F y ≠ 0 := fun hz ↦ nonzero (by simp [hz])
  have secondNonzero : F (y * x) ≠ 0 := fun hz ↦ nonzero (by simp [hz])
  have c := hF.isCut_complexLevel
  obtain ⟨u, hu, boxU⟩ := c.exists_mul_mem_box firstNonzero
  obtain ⟨v, hv, boxV⟩ := c.exists_mul_mem_box secondNonzero
  have sizeBox := ((hF.gauge hR).hasMatSize_box boxV).sub ((hF.gauge hR).hasMatSize_box boxU)
  have shiftedBox : (hF.gauge hR).HasMatSize 2
      (hF.complexLevel.g⁻¹.val • ((v * (y * x)).val.val - (u * y).val.val)) := by
    simpa only [hF.complexLevel_g, inv_one, Units.val_one, one_smul] using sizeBox
  have wider (_ : j ≠ 0) (w : ℂ) (hw : w ∈ (hF.gauge hL).ofSize (10 * 𝔰.n)) :
      hF.complexLevel.g⁻¹ * w ∈ (hF.gauge hR).ofSize 1 := by
    rw [hF.complexLevel_g, inv_one, Units.val_one, one_mul]
    change ‖w‖ ≤ R ^ 1
    exact (show ‖w‖ ≤ L ^ (10 * 𝔰.n) from hw).trans (by simpa using wide)
  have small a (ha : j ≤ a.val) : ∃ w : ℂˣ, w.val ∈ hF.complexLevel.floorValues a y x ∧
      w⁻¹.val ∈ (hF.gauge hR).ofSize 1 := by
    obtain ⟨w, hw, notIn⟩ := Set.not_subset.1 fun contained ↦
      (noFloor a ha).not_ge (measure_mono contained)
    have bound : R⁻¹ ≤ ‖w‖ := by
      simpa [Metric.mem_ball, dist_zero_right, not_lt] using notIn
    have wpos := (inv_pos.2 pos).trans_le bound
    refine ⟨Units.mk0 w (norm_pos_iff.1 wpos), hw, ?_⟩
    change ‖w⁻¹‖ ≤ R ^ 1
    rw [norm_inv, pow_one, ← inv_inv R]
    exact (inv_le_inv₀ wpos (inv_pos.2 pos)).2 bound
  have size := (hF.gauge hR).hasMatSize_sub_one_of_floorValues (hF.gauge hL)
    hj hp hq wider ⟨u, hu, v, hv, boxU, boxV, shiftedBox⟩ np nq small
  exact outside ⟨⟨⟩, fun i l ↦ by simpa only [RealPlaceSizes.gauge, pow_one] using size i l⟩

/-- Let F be cut, j ≤ ϱ, p, q heads for L ≥ ρ, W Bessel, supported on points near at j, ‖W‖₂² ≤
ε²|I|, ε ≥ 0, t ≥ 1, f ≤ `Level.formMajorant`, and f² ≤ (π^kρ^{24k}t^{−s})²`Gauge.selfNormProduct`
if t > 1. Then `IsCutBessel.formConst`·κ_j∫ f d𝐌 ≤ ΘL^{10⁹(ϱ+1)⁴}ρ^{24k}t^{9.9·10⁶(ϱ+1)³−s}ε, with k
= rank X₀, κ_j = `Level.headDensity`, Θ = `Shape.bandConst`. -/
lemma formConst_mul_lintegral_le [Nonempty I] (hW : Place.IsBessel W 1)
  (hε : ∫⁻ y, ‖W y‖ₑ ^ 2 ∂besselQuotMeasure ≤ .ofReal ε ^ 2 * card I) (ε0 : 0 ≤ ε) {hL : ρ ≤
  L} (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) (hs : ∀ {y}, W y ≠ 0 →
  hF.complexLevel.IsNear j y) {f} (ht : 1 ≤ t) (hf : f ≤ hF.complexLevel.formMajorant j p q F W)
  (h : ∀ {x}, 1 < t → f x ^ 2 ≤ .ofReal ((π * ρ ^ 24) ^ 𝔰.k / t ^ s) ^ 2 *
  (hF.gauge hL).selfNormProduct j p q F W x) : ‖(hF.formConst : ℂ)‖ₑ * (hF.complexLevel.headDensity
  j p q * ∫⁻ x, f x ∂hF.complexLevel.groupMeasure) ≤ .ofReal (𝔰.bandConst * L ^ (10 ^ 9 * 𝔰.n ^ 4) *
  ρ ^ (24 * 𝔰.k) * t ^ (9900000 * 𝔰.n ^ 3) / t ^ s * ε) := by
  obtain ⟨⟨l, _, _⟩ : 2 ≤ L ∧ 1 ≤ ρ ∧ 1 ≤ L, c, _, ⟨ratioNonzero, ratioFinite⟩, -, -, -⟩ :=
    (by bound [hF.ten_le]), hF.isCut_complexLevel, one_le_two.trans two_le_pi, hF.haarRatio_spec
  let T i := t * L ^ (11 * 𝔰.n * i)
  have o i a b (h : a ≤ 11 * 𝔰.n * i * b := by lia) : L ^ a ≤ T i ^ b := by
    grw [h, pow_mul, ← one_mul (L ^ _), ht]
  have g i b := hL.trans (pow_one L ▸ o (.succ i) 1 (.succ b))
  grw [← mul_one (ENNReal.ofReal _), ← setLIntegral_univ, ← Set.iUnion_eq_univ_iff (f := fun i ↦
    (hF.gauge (g i (99 * 𝔰.ϱ + 98))).positionsOfSize).2 fun x ↦
    (pow_unbounded_of_one_lt _ (by linarith)).imp
    fun i e ↦ ⟨⟨⟩, fun _ _ ↦ (norm_apply_le_l2_opNorm ..).trans (e.le.trans ((o _ i _).trans_eq
    (pow_mul ..)))⟩, ← iUnion_disjointed, lintegral_iUnion_le, ← tsum_two_zpow_neg_add_one]
  simp only [← ENNReal.tsum_mul_left, disjointed]
  gcongr 1 with i
  grw [lintegral_positions_le _ _ c hW hj hq (hF.pairing_norm_product_le hW hε)
    sdiff_le (e := .ofReal
    ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) / T i ^ s)) fun x m ↦ ?_]
  · have ratioNe := ENNReal.toReal_ne_zero.2 ⟨ratioNonzero, ratioFinite⟩
    simp (disch := finiteness) only [
      formConst, volU, sphereDensity, add_tsub_cancel_right, one_pow, mul_one,
      Finset.prod_div_distrib, prod_mul_distrib, prod_const, Finset.card_range, card_sum,
      Fintype.card_fin, card_unique, mul_pow, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_prod, Complex.ofReal_natCast, ←
      pow_mul, floorModulus, ne_eq, complexLevel_g, Units.val_one, complexPlace_md_apply,
      eNorm_one, ENNReal.one_rpow, complexPlace_c, ofReal_pow, card_subtype_compl,
      RealPlaceSizes.gauge, fieldLe, Nat.succ_eq_add_one, ofReal_mul, bandConst, Nat.reducePow,
      Int.reduceNeg, ENNReal.zpow_sub, ENNReal.zpow_neg, zpow_ofNat, pow_one, zpow_natCast, ←
      toReal_le_toReal, toReal_mul, toReal_eNorm, Complex.norm_div, Complex.norm_mul, norm_pow,
      Complex.norm_ofNat, norm_prod, Complex.norm_real, norm_eq_abs, abs_of_nonneg,
      RCLike.norm_natCast, toReal_ofReal, toReal_pow, toReal_natCast, toReal_inv, toReal_ofNat,
      ge_iff_le, T]
    simp only [mul_assoc]
    nth_grw 1 [tsub_le_self, l, l, hL, ← hF.mul_cube_lt_s]; ring_nf; gcongr <;> omega
  · by_cases near : i = 0 ∧ 1 < t
    · rcases near with ⟨rfl, near⟩
      grw [h near]; bound
    grw [hf x, formMajorant_sq_le _ c hW hj hp ⟨⟩
      (by grw [hF.gauge.floorMassLe_one ⟨j, by lia⟩ hasFibreBound_floorQuadric ·, volume_le]) (σ :=
      volume (Metric.ball (0 : ℂ) (T i)⁻¹)) (by bound) hs fun z _ a b d ↦ ?_, hF.volumeExponent_eq]
    · gcongr
      simp (disch := finiteness) [RealPlaceSizes.gauge, ← toReal_le_toReal]
      ring_nf
      gcongr <;> grind [RealPlaceSizes]
    · cases i with
      | zero => simp_all [T, ht.antisymm', ← NNReal.coe_lt_one, not_lt_of_ge]
      | succ i =>
        have excluded : x ∉ (hF.gauge (g i (99 * 𝔰.ϱ + 98))).positionsOfSize :=
          fun previous ↦ m.2 ((Finset.le_sup
            (f := fun l ↦ (hF.gauge (g l (99 * 𝔰.ϱ + 98))).positionsOfSize)
            (show i ∈ Iio i.succ from Finset.mem_Iio.2 (Nat.lt_succ_self i))) previous)
        have powerEq : 99 * 𝔰.ϱ + 99 = 99 * 𝔰.n := by simp [Shape.n, Nat.mul_add]
        have scale : ρ ≤ T i.succ ^ (99 * 𝔰.n) := by
          rw [← powerEq]
          exact g i (99 * 𝔰.ϱ + 98)
        exact hF.exists_floorValues_volume_le hj hp hq (by simpa using g i 0)
          (o i.succ _ 1 |>.trans_eq (pow_one _)) scale (by simpa [← powerEq] using excluded) a b d
/-- If F satisfies `IsCutBessel`, j ≤ ϱ and p, q are sequences in ℂ^×, the majorant 𝓘_j⁺
(`Level.formMajorant`, both functions equal to F) has finite integral over G₁ for the measure 𝐌
of the level. -/
lemma lintegral_formMajorant_ne_top [Nonempty I] : ∫⁻ x, hF.complexLevel.formMajorant j p q F F x
  ∂hF.complexLevel.groupMeasure ≠ ∞ := (hF.exists_gauge_isHead j p q 0).elim fun _ ⟨_, a, b, _⟩ z ↦
  (z ▸ hF.formConst_mul_lintegral_le hj hF.isCut_complexLevel.toIsBessel (by
      simp [hF.lintegral_sq_cut_le])
  zero_le_one a b hF.isCut_complexLevel.isNear_of_ne_zero le_rfl le_rfl (by simp)).not_gt
  (by simp [headDensity, formConst, prod_eq_zero_iff, toReal_ne_zero, ne_of_gt, haarRatio_spec])

include hF in
private lemma shell_damped_bound {r H : ℝ} (radius : 0 < r) (large : 1 ≤ L)
    (hH : 0 ≤ H) (head : L ^ (𝔰.n ^ 6) ≤
      (ρ ^ (9 * 𝔰.n)) ^ ((𝔰.n ^ 6 + 6) * (2 * j + 1)) * H) :
    let t := max 1 (ρ ^ 24 * r)
    𝔰.bandConst * L ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
      t ^ (9900000 * 𝔰.n ^ 3) / t ^ s ≤
    𝔰.bandConst * b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7) r⁻¹ * H := by
  obtain ⟨K, hK⟩ := exists_add_of_le hF.pow_seven_le_k
  obtain ⟨N, hN⟩ := exists_add_of_le hF.ten_pow_le_varrho
  let t := max 1 (ρ ^ 24 * r)
  let D := (ρ ^ (9 * 𝔰.n)) ^ ((𝔰.n ^ 6 + 6) * (2 * j + 1))
  change 𝔰.bandConst * L ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
    t ^ (9900000 * 𝔰.n ^ 3) / t ^ s ≤ _
  have oneRho : 1 ≤ ρ := by linarith [hF.ten_le]
  have oneB : 1 ≤ b := one_le_two.trans hF.two_le_b
  have oneT : 1 ≤ t := le_max_left _ _
  have positiveT := zero_lt_one.trans_le oneT
  have bandNonneg : 0 ≤ 𝔰.bandConst := by unfold bandConst volU; positivity
  have exponentL : 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.n ^ 6 := by
    simp only [Shape.n, hN]
    lia
  have exponentT : 9900000 * 𝔰.n ^ 3 + (K + 6) ≤ s := by
    simp only [hF.k_eq, Shape.n, hN] at hK ⊢
    lia
  have powerBound : D * ρ ^ (24 * 𝔰.n ^ 7) ≤ b ^ (2000 * 𝔰.n ^ 9) := by
    dsimp [D]
    simp only [hF.rho_eq, ← pow_mul, ← pow_add]
    apply pow_le_pow_right₀ oneB
    grw [hj]
    simp only [Shape.n, hN]
    lia
  have divBound : ρ ^ 24 / t ≤ r⁻¹ := by
    rw [div_le_iff₀ positiveT, inv_mul_eq_div, le_div_iff₀ radius]
    exact le_max_right _ _
  have invBound : t⁻¹ ≤ min 1 r⁻¹ :=
    le_min (inv_le_one_of_one_le₀ oneT) (inv_anti₀ radius
      ((le_mul_of_one_le_left radius.le (one_le_pow₀ oneRho)).trans (le_max_right _ _)))
  calc
    _ ≤ 𝔰.bandConst * (D * H) * ρ ^ (24 * 𝔰.k) *
        t ^ (9900000 * 𝔰.n ^ 3) / t ^ (9900000 * 𝔰.n ^ 3 + (K + 6)) := by
      grw [exponentL, head, ← exponentT]
    _ = 𝔰.bandConst * (D * ρ ^ (24 * 𝔰.n ^ 7)) *
        ((ρ ^ 24 / t) ^ K * t⁻¹ ^ 6) * H := by
      simp [hK, field, pow_add, div_pow, mul_add, pow_mul]
    _ ≤ 𝔰.bandConst * b ^ (2000 * 𝔰.n ^ 9) * (r⁻¹ ^ K * min 1 r⁻¹ ^ 6) * H := by
      grw [powerBound, divBound, invBound]
    _ = _ := by rw [dampedPower, hK, Nat.add_sub_cancel_left]

omit hj in
include hF in
private lemma floor_gain (y : ℂˣ) (large : 1 ≤ ρ ^ 24 * ‖y.val‖) :
    (complexPlace.c / complexPlace.md y) ^ card {i // i ≠ 𝔰.k₀} ≤
      ENNReal.ofReal ((π * ρ ^ 24) ^ 𝔰.k / (ρ ^ 24 * ‖y.val‖) ^ s) ^ 2 := by
  let m := card {i // i ≠ 𝔰.k₀}
  let r := ‖y.val‖
  have rPositive : 0 < r := y.norm_pos
  have oneRho : 1 ≤ ρ := by linarith [hF.ten_le]
  have kBound : m ≤ 𝔰.k := by simp [m, Shape.k]
  have sBound : s ≤ m := hF.volumeExponent_eq.ge.trans tsub_le_self
  have base : 1 ≤ π * ρ ^ 24 :=
    one_le_mul_of_one_le_of_one_le (one_le_two.trans two_le_pi) (one_le_pow₀ oneRho)
  have ratio : π / r = π * ρ ^ 24 / (ρ ^ 24 * r) := by
    field_simp
  have estimate : (π ^ 2 / r ^ 2) ^ m ≤ ((π * ρ ^ 24) ^ 𝔰.k / (ρ ^ 24 * r) ^ s) ^ 2 := calc
    _ = ((π * ρ ^ 24) ^ m / (ρ ^ 24 * r) ^ m) ^ 2 := by
      rw [← div_pow, ← div_pow, ← ratio, pow_right_comm]
    _ ≤ _ := by gcongr
  rw [complexPlace_c, complexPlace_md_apply]
  change (ENNReal.ofReal (π ^ 2) / ‖y.val‖ₑ ^ 2) ^ m ≤ _
  rw [← ofReal_norm, ← ofReal_pow rPositive.le,
    ← ofReal_div_of_pos (pow_pos rPositive _), ← ofReal_pow (by positivity)]
  rw [← ofReal_pow (by positivity)]
  exact ofReal_le_ofReal estimate

/-- For a cut F, j ≤ ϱ, |ω| ≤ 1: if `Level.formModulus`² ≤ (π/|y|)^{2(k−1)}·`Gauge.selfNormProduct`
at all positions in every gauge with head p, then |`IsCutBessel.formConst`·𝓘_j(p, q; ω)| ≤ Θ
b^{2000n⁹} ℓ_{k−n⁷}(1/|y|) 𝐡(p)𝐡(q), with ℓ = `dampedPower`, 𝐡 = `headWeight` n⁶ j, n = ϱ+1. -/
lemma norm_floorForm_le [Nonempty I]
    (y : ℂˣ) {ω} (hω : ∀ x, ‖ω x‖ ≤ 1) (h : ∀ Γ : Gauge hF.complexLevel,
  Γ.IsHead j p → ∀ {x}, hF.complexLevel.formModulus j p q F x ω ^ 2 ≤
  (complexPlace.c / complexPlace.md y) ^ card {i // i ≠ 𝔰.k₀} * Γ.selfNormProduct j p q F F x) :
  ‖hF.formConst * hF.complexLevel.floorForm j p q F ω‖ ≤ 𝔰.bandConst * b ^ (2000 * 𝔰.n ^ 9) *
  dampedPower (𝔰.k - 𝔰.n ^ 7) ‖y.val‖⁻¹ * (headWeight (𝔰.n ^ 6) j p *
      headWeight (𝔰.n ^ 6) j q) := by
  obtain ⟨L, hL, hp, hq, Z⟩ := hF.exists_gauge_isHead j p q (𝔰.n ^ 6)
  have c := hF.isCut_complexLevel
  have bandNonneg : 0 ≤ 𝔰.bandConst := by unfold bandConst volU; positivity
  have nonnegDamping (k : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ dampedPower k r :=
    mul_nonneg (pow_nonneg hr _) (pow_nonneg (le_min zero_le_one hr) _)
  have headNonneg (x : ℕ → ℂˣ) : 0 ≤ headWeight (𝔰.n ^ 6) j x :=
    prod_nonneg fun _ _ ↦ nonnegDamping _ (inv_nonneg.mpr (norm_nonneg _))
  have dampedNonneg := nonnegDamping (𝔰.k - 𝔰.n ^ 7) (inv_nonneg.mpr y.norm_pos.le)
  have bNonneg := (zero_le_two : (0 : ℝ) ≤ 2).trans hF.two_le_b
  grw [← ofReal_le_ofReal_iff, ofReal_norm, eNorm_mul, enorm_floorForm_le]
  swap
  · exact mul_nonneg (mul_nonneg (mul_nonneg bandNonneg (pow_nonneg bNonneg _)) dampedNonneg)
      (mul_nonneg (headNonneg p) (headNonneg q))
  have rhoLarge : 1 ≤ ρ := by linarith [hF.ten_le]
  have rhoPow : ρ ≤ ρ ^ (9 * 𝔰.n) := by
    simpa using (pow_le_pow_right₀ rhoLarge (show 1 ≤ 9 * 𝔰.n by
      simp only [Shape.n]
      omega))
  obtain z | Z := not_or_of_imp (Z _ rhoPow)
  · have := (formMajorant_sq_le _ c c.toIsBessel hj hp (x := ·) ⟨⟩ (σ := 0) (by tauto) le_top
      c.isNear_of_ne_zero fun _ _ _ u v ↦ z.elim fun l m ↦
        ⟨minors_mem_ofSize hF.gauge.hasMatSize_box hj u
          (c.isNear_of_ne_zero (by aesop)).choose_spec l m,
        minors_mem_ofSize hF.gauge.hasMatSize_box hj v
          (c.isNear_of_ne_zero (by aesop)).choose_spec l m⟩)
    simp_all [hF.volumeExponent_eq, hF.mul_cube_lt_s.ne_zero,
      (c.formModulus_le_formMajorant _).antisymm]
  let t := max 1 (ρ ^ 24 * ‖y.val‖)
  have oneT : 1 ≤ t := le_max_left _ _
  have shellEstimate := hF.shell_damped_bound hj y.norm_pos (by linarith [hF.ten_le, hL])
    (mul_nonneg (headNonneg p) (headNonneg q)) Z
  refine (hF.formConst_mul_lintegral_le (ε := 1) (t := t) hj c.toIsBessel
    (by simp [hF.lintegral_sq_cut_le]) zero_le_one hp hq c.isNear_of_ne_zero oneT
    (fun _ ↦ c.formModulus_le_formMajorant hω) fun m ↦ ?_).trans ?_
  · have scaled : 1 ≤ ρ ^ 24 * ‖y.val‖ := by
      change 1 < max 1 (ρ ^ 24 * ‖y.val‖) at m
      exact ((lt_max_iff.1 m).resolve_left (lt_irrefl _)).le
    rw [show t = ρ ^ 24 * ‖y.val‖ from max_eq_right scaled]
    exact (h _ hp).trans (mul_le_mul' (hF.floor_gain y scaled) le_rfl)
  · simpa only [mul_one, t] using (ofReal_le_ofReal shellEstimate)

end IsCutBessel

end

end GRH
