/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.Balance.TwoOffer
public import LeanPool.FPPFluctuations.Lattice.ScBalShift.Penalties
public import LeanPool.FPPFluctuations.Lattice.ScBalShift.Selection
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.ApTight.Global
import LeanPool.FPPFluctuations.Lattice.ApCells.Size
import LeanPool.FPPFluctuations.Lattice.ApGeom.Width
import LeanPool.FPPFluctuations.Lattice.CorCharge.Uniform
import LeanPool.FPPFluctuations.Lattice.CorMove.Comparison
import LeanPool.FPPFluctuations.Lattice.CorContact.Axis
import LeanPool.FPPFluctuations.Lattice.ScBalShift.Frame
import LeanPool.FPPFluctuations.Lattice.ScBalShift.Minimum
import LeanPool.FPPFluctuations.Lattice.ScPen.Estimates
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPFluctuations.Lattice.PowPinMonge
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Integrated endpoint shifts for the two-offer aperture problem. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem aperture_balance_tail_zero (K : ℝ) :
    Tendsto (fun L : ℝ => ENNReal.ofReal (K / (1 + L) ^ 2)) atTop (𝓝 0) := by
  have hh : Tendsto (fun L : ℝ => K / (1 + L) ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
      (tendsto_atTop_add_const_left _ (1 : ℝ) tendsto_id)
    refine (mul_zero K ▸ h.const_mul K).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply, id_eq]
    rw [Real.rpow_neg (by positivity), Real.rpow_two, div_eq_mul_inv]
  exact ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh

private theorem aperture_balance_tail_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → EReal} (hf : Measurable f) (hnn : ∀ ω, 0 ≤ f ω)
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (ht : ∀ L : ℝ, R ≤ L → P {ω | (L : EReal) < f ω} ≤ ENNReal.ofReal (K / (1 + L) ^ 2)) :
    (∀ᵐ ω ∂P, f ω < ⊤) ∧ Integrable (fun ω => (f ω).toReal) P := by
  have hfin : ∀ᵐ ω ∂P, f ω < ⊤ := by
    rw [ae_iff]
    apply le_antisymm _ zero_le
    apply ge_of_tendsto (aperture_balance_tail_zero K)
    filter_upwards [eventually_ge_atTop R] with L hL
    exact (measure_mono (fun ω hω => (EReal.coe_lt_top L).trans_le (not_lt.mp hω))).trans (ht L hL)
  refine ⟨hfin, (measurable_ereal_toReal.comp hf).aestronglyMeasurable, ?_⟩
  have hfn (ω : Ω) : 0 ≤ (f ω).toReal := EReal.toReal_nonneg (hnn ω)
  simp_rw [HasFiniteIntegral, Real.eNorm_eq_ofReal (hfn _)]
  rw [lintegral_eq_lintegral_meas_lt P (ae_of_all _ hfn) (measurable_ereal_toReal.comp
    hf).aemeasurable]
  let C := K + (1 + R) ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hI : IntegrableOn (fun s : ℝ => C * (s + 1) ^ (-2 : ℝ)) (Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1)
      (by norm_num : -(1 : ℝ) < 0)).const_mul C
  refine (lintegral_mono_ae ?_).trans_lt hI.lintegral_lt_top
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs₀ : 0 < s := hs
  rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv, add_comm s 1]
  by_cases hsR : R ≤ s
  · have hle : P {ω | s < (f ω).toReal} ≤ P {ω | (s : EReal) < f ω} := by
      apply measure_mono_ae
      filter_upwards [hfin] with ω ho hω
      have hb : f ω ≠ ⊥ := (EReal.bot_lt_zero.trans_le (hnn ω)).ne'
      rw [← EReal.coe_toReal ho.ne hb]
      exact EReal.coe_lt_coe_iff.mpr hω
    refine hle.trans ((ht s hsR).trans (ENNReal.ofReal_le_ofReal ?_))
    dsimp only [C]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact (pow_le_pow_left₀ (by positivity) (by linarith only [le_of_not_ge hsR]) 2).trans
      (le_add_of_nonneg_left hK)

private theorem aperture_balance_integrable_shortfall
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (c : ApertureChart) (μ : PtNorm 1)
    (N : ℤ) (H K R : ℝ) (hN₀ : 0 ≤ N) (hN : (N : ℝ) ≤ H * c.length)
    (hK : 0 ≤ K) (hR : 0 ≤ R)
    (ht : ∀ L : ℝ, R ≤ L → P (c.lowChordEvent μ H L (fun _ _ => True)) ≤
      ENNReal.ofReal (K / (1 + L) ^ 2)) :
    ∃ Z : Config 1 → ℝ, Integrable Z P ∧ ∀ᵐ ω ∂P, ∀ i k : ℤ,
      - Z ω - (|(c.coords μ (vtx 0 i)).2| + |(c.coords μ (vtx N k)).2|) / 4 ≤
        c.freeKernel μ N ω i k := by
  let d (i k : ℤ) (ω : Config 1) :=
    - (|(c.coords μ (vtx 0 i)).2| + |(c.coords μ (vtx N k)).2|) / 4 - c.freeKernel μ N ω i k
  let D (ω : Config 1) := max 0 (⨆ i : ℤ, ⨆ k : ℤ, (d i k ω : EReal))
  have hm : Measurable D := by
    apply measurable_const.max
    refine Measurable.iSup fun i => Measurable.iSup fun k => measurable_coe_real_ereal.comp ?_
    apply measurable_const.sub
    unfold ApertureChart.freeKernel ApertureChart.reduced
    exact ((measurable_passageTime _ _).coe_nnreal_real.sub_const _).div_const _
  have hD (ω : Config 1) : 0 ≤ D ω := le_max_left _ _
  obtain ⟨hfin, hint⟩ := aperture_balance_tail_integrable P hm hD hK hR fun L hL =>
    (measure_mono (t := c.lowChordEvent μ H L (fun _ _ => True)) (by
      intro ω hω
      have hx : ¬ D ω ≤ (L : EReal) := not_le.mpr hω
      simp only [D, max_le_iff, EReal.coe_nonneg.mpr (hR.trans hL), true_and, iSup_le_iff,
        EReal.coe_le_coe_iff] at hx
      push Not at hx
      obtain ⟨i, k, hk⟩ := hx
      refine ⟨vtx 0 i, vtx N k, le_rfl, hN₀, hN, trivial, ?_⟩
      have ha := abs_nonneg ((c.coords μ (vtx N k)).2 - (c.coords μ (vtx 0 i)).2)
      change c.freeKernel μ N ω i k < _ - _ / 4 - L
      dsimp only [d] at hk
      change _ ≤ _ at ha
      linarith only [hk, ha])).trans (ht L hL)
  refine ⟨fun ω => (D ω).toReal, hint, ?_⟩
  filter_upwards [hfin] with ω hω i k
  have hb : D ω ≠ ⊥ := (EReal.bot_lt_zero.trans_le (hD ω)).ne'
  have hle : (d i k ω : EReal) ≤ D ω :=
    (le_iSup₂ (f := fun i k : ℤ => (d i k ω : EReal)) i k).trans (le_max_right _ _)
  rw [← EReal.coe_toReal hω.ne hb, EReal.coe_le_coe_iff] at hle
  dsimp only [d] at hle
  linarith only [hle]

private theorem aperture_balance_ratio_zero {q p e : ℕ → ℝ} {C δ : ℝ}
    (hq : ∀ j, 0 ≤ q j) (he : Tendsto e atTop (𝓝 0))
    (hδ : 0 < δ) (h : ∀ᶠ j in atTop, |p j| + q j ≤ C * e j ^ δ) :
    Tendsto q atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h := fun j => C * e j ^ δ)
    tendsto_const_nhds ?_ (.of_forall hq) ?_
  · have hh := ((Real.continuous_rpow_const hδ.le).continuousAt.tendsto.comp he).const_mul C
    simpa only [Real.zero_rpow hδ.ne', mul_zero, Function.comp_apply] using hh
  · exact h.mono fun j hj => (le_add_of_nonneg_left (abs_nonneg _)).trans hj

private theorem aperture_balance_penalty_deriv_bound (M lam : ℝ) (hM : 0 ≤ M) (u : ℝ) :
    |deriv (aperturePenalty M lam) u| ≤ M := by
  have hlip : LipschitzWith M.toNNReal (aperturePenalty M lam) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, Real.coe_toNNReal _ hM] using aperturePenalty_abs_sub_le hM lam x y
  simpa only [Real.norm_eq_abs, Real.coe_toNNReal _ hM] using
    (norm_deriv_le_of_lipschitz (x₀ := u) hlip)

private theorem aperture_balance_frame_avgshift (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (b : ScStripFrame) (N : ℕ) (hN : 2 ≤ N) (φ : Fin 2 → ℝ → ℝ)
    (M D κ C ξ : ℝ) (hM : 1 ≤ M) (hD : 0 ≤ D) (hκ : 0 < κ) (hC : 0 ≤ C) (hξ : 0 < ξ)
    (z : Plane) (Z : Config 1 → ℝ) (hZ : Integrable Z P)
    (hfree : ∀ᵐ ω ∂P, ∀ i k : ℤ, -Z ω - (|b.startHeight μ i| + |b.endHeight μ N k|) / 4 ≤
      b.freeKernel μ 0 N ω i k)
    (hφ : ∀ i u, |u| / 2 ≤ φ i u)
    (hconv : StrictConvexOn ℝ univ (φ 0))
    (hder : ∀ i u, HasDerivAt (φ i) (deriv (φ i) u) u)
    (hderLip : ∀ i u v, |deriv (φ i) u - deriv (φ i) v| ≤ D * |u - v|)
    (hderB : ∀ i u, |deriv (φ i) u| ≤ M)
    (hgap : ∀ (i : Fin 2) u, |(if i = 0 then b.secant μ else -b.secant μ) +
      b.Q / b.width μ * deriv (φ i) u| ≤ μ.val (pt2 0 1) - κ)
    (hcharge : ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N → ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
      corOrderedOffers S T G H (corVertical μ k - κ) →
      (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
      (∫⁻ c : ℝ, ∫⁻ ω, corShiftCharge k N S T G H f c ω ∂P) ≤ ENNReal.ofReal C) :
    let win := scOfferSelect univ (b.twoOfferReal μ N φ ξ z)
    (∀ᵐ ω ∂P, ∀ r : ℝ, let a := win (ω, r)
      b.twoOffer μ N φ ξ r ω z a.1 a.2.1 a.2.2 = b.twoMin μ N φ ξ r ω z) ∧
    |∫ r in (-(M + 1))..(M + 1), ∫ ω, b.shiftGradient μ N φ ξ z (win (ω, r)) ∂P| ≤
      (4 * D * (M + 1) + C / 2 + 1) * (1 / b.width μ + b.width μ / (ξ * b.Q ^ 2)) := by
  let cost := b.twoOfferReal μ N φ ξ z
  change (∀ᵐ ω ∂P, ∀ r : ℝ, _) ∧ _
  constructor
  · filter_upwards [hfree] with ω hω r
    let u := scOfferSelect univ cost (ω, r)
    have hm := sc_offer_select_spec univ cost (ω, r)
      (b.exists_twoOfferReal_minimizer μ N hN φ ξ z (ω, r) (Z ω) hω hφ (mem_univ _))
    exact (b.twoMin_eq_of_minimizer μ N hN φ ξ z (ω, r) u
      (fun t => hm.2 t (mem_univ _))).symm
  · have hF : Integrable (fun u : ℝ≥0 => (u : ℝ)) F := by
      obtain ⟨r, hr, hint⟩ := hexp
      exact integrable_coe_of_exp hr hint
    have hg : ∀ᵐ ω ∂P, ∀ i k : ℤ, ∃ p : (latticeGraph 1).Walk (vtx 0 i) (vtx (N : ℤ) k),
        IsStripWalk 0 N p ∧ p.IsPath ∧ (walkCost ω p : ℝ≥0∞) =
          stripTime 0 N ω (vtx 0 i) (vtx N k) :=
      (ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F
        hzero P hP).mono fun _ he i k =>
          he 0 N (by exact_mod_cast hN) _ _ (sc_tight_start_inStrip N i) (sc_tight_end_inStrip N k)
    let G := b.shiftStart μ (φ 0) (z 0 - ξ)
    let H := b.shiftStart μ (φ 0) (z 0 + ξ)
    let f := b.shiftEnd μ N (φ 1) (z 1)
    have hgap' (i : Fin 2) (u : ℝ) :
        |(if i = 0 then b.secant μ else -b.secant μ) + b.Q / b.width μ * deriv (φ i) u| ≤
          corVertical μ 0 - κ := by
      rw [cor_contact_zero_vertical]
      exact hgap i u
    have hstart (v : ℝ) (i k : ℤ) :
        |b.shiftStart μ (φ 0) v i - b.shiftStart μ (φ 0) v k| ≤
          (corVertical μ 0 - κ) * |(i : ℝ) - k| := by
      have hh := sc_shift_physical_lipschitz (a := 0) (s := v) (hder 0)
        (fun u => by simpa only [ite_true] using hgap' 0 u) (i : ℝ) (k : ℝ)
      simpa only [sub_zero, ScStripFrame.shiftStart, ScStripFrame.startHeight] using hh
    have hf (i k : ℤ) : |f i - f k| ≤ (corVertical μ 0 - κ) * |(i : ℝ) - k| := by
      have hne : (1 : Fin 2) ≠ 0 := by decide
      exact sc_shift_physical_lipschitz (a := b.t * N) (s := z 1) (hder 1)
        (fun u => by simpa only [hne, ite_false] using hgap' 1 u) (i : ℝ) (k : ℝ)
    have hord (m n : ℤ) : StrictMonoOn (fun i => G i - H i) (Icc m n) :=
      (sc_shift_strictMono_offer_diff b μ hconv (hder 0) hξ (z 0)).strictMonoOn _
    have hN₂ : (2 : ℤ) ≤ N := by exact_mod_cast hN
    have hk : |(0 : ℤ)| ≤ 1 := by norm_num
    have hI (n : ℕ) : -(n : ℤ) ≤ n := (neg_nonpos.mpr (Int.natCast_nonneg n)).trans
      (Int.natCast_nonneg n)
    exact b.avgshift_frame μ N hN φ ξ hξ z P Z hZ hfree
      (pow_integrable_stripTime_toReal F hF P hP hN 0 0) hg M D C hM hD hC
      hφ hder hderLip hderB
      (fun n => hcharge 0 N hk hN₂ _ _ G H f
        (Or.inl ⟨_, _, hI n, rfl, rfl, hstart _, hstart _, by rw [Finset.coe_Icc]; exact hord _ _⟩)
          hf)
      (fun σ hσ n => exists_coupling_corBest_le_add_corShiftCharge F hexp hzero P hP μ hμ κ hκ
        0 N (-(n : ℤ)) n σ hk hN₂ (hI n) hσ G H f (hstart _) (hstart _) hf (hord _ _))

/-- The nonnegative strip lengths agree eventually with the original sequence. -/
theorem aperture_balance_length_eventually {P : Measure (Config 1)} {μ : PtNorm 1} {t₀ : ℝ}
    (S : ApertureRecordSeq P μ t₀) (N : ℕ → ℤ) {h : ℝ} (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / S.n j) atTop (𝓝 h)) :
    ∀ᶠ j in atTop, 2 ≤ N j ∧ (N j : ℝ) ≤ (h + 1) * (S.n j : ℝ) := by
  have hn : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp S.strictMono.tendsto_atTop
  filter_upwards [hN.eventually (Ioo_mem_nhds (half_lt_self hh) (lt_add_one h)),
    hn.eventually_ge_atTop (4 / h)] with j hj hnj
  have hj₀ : 0 < (S.n j : ℝ) := by exact_mod_cast (zero_lt_one.trans_le (S.one_le j))
  have hlo := (lt_div_iff₀ hj₀).mp hj.1
  have hhi := (div_lt_iff₀ hj₀).mp hj.2
  have hmul := (div_le_iff₀ hh).mp hnj
  exact ⟨by exact_mod_cast (show (2 : ℝ) ≤ N j by nlinarith only [hlo, hmul]), hhi.le⟩

/-- The averaged unit shift estimate and the measurable winners needed for taking limits. -/
theorem aperture_balance_avgshift (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (N : ℕ → ℤ) (h : ℝ) (hh : 0 < h) (hN : Tendsto (fun j => (N j : ℝ) / S.n j) atTop (𝓝 h))
    (M lam : ℝ) (hM : 1 ≤ M) (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (ξ : ℕ → ℝ) (hξ : ∀ j, 0 < ξ j) :
    ∃ D C : ℝ, 0 < D ∧ 0 < C ∧
      (∀ u, HasDerivAt (aperturePenalty M lam) (deriv (aperturePenalty M lam) u) u) ∧
      (∀ u, |deriv (aperturePenalty M lam) u| ≤ M) ∧
      (∀ u v, |deriv (aperturePenalty M lam) u - deriv (aperturePenalty M lam) v| ≤ D * |u - v|) ∧
      ∀ᶠ j in atTop, ∀ z : Plane,
        let b := S.balanceFrame hQ j
        let φ := b.penalty μ (.symm M) lam
        let win := scOfferSelect univ (b.twoOfferReal μ (N j).toNat φ (ξ j) z)
        (∀ᵐ ω ∂P, ∀ r : ℝ, let a := win (ω, r)
          (S.chart hQ j).twoOffer μ (N j) M lam (ξ j) r ω z a.1 a.2.1 a.2.2 =
            (S.chart hQ j).twoMin μ (N j) M lam (ξ j) r ω z) ∧
        |∫ r in (-(M + 1))..(M + 1), ∫ ω,
          b.shiftGradient μ (N j).toNat φ (ξ j) z (win (ω, r)) ∂P| ≤
            C * (1 / b.width μ + b.width μ / (ξ j * b.Q ^ 2)) := by
  let b := S.balanceFrame hQ
  let c := S.chart hQ
  obtain ⟨C₀, _, hsize⟩ := apertureRecord_sizes_of_bounds F hexp
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨_, _, ht, _, _, hu, _, hsmall, _⟩ := hsize S hQ
  have he : Tendsto (fun j => |(c j).slope - t₀| + (c j).widthSlope μ) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, zero_add] using (ht.sub_const t₀).abs.add hu
  have hwidth (j : ℕ) : (b j).width μ = (c j).width μ := aperture_balance_width S hQ j
  have hwu : Tendsto (fun j => (b j).width μ / (b j).n) atTop (𝓝 0) := by
    refine hu.congr fun j => ?_
    rw [hwidth]
    change (c j).widthSlope μ = (c j).width μ / (c j).length
    unfold ApertureChart.width
    exact (mul_div_cancel_left₀ _ (c j).length_pos.ne').symm
  have hratio : Tendsto (fun j => (b j).Q / (b j).width μ) atTop (𝓝 0) := by
    simp only [hwidth]
    exact aperture_balance_ratio_zero (fun j => div_nonneg (c j).Q_pos.le ((c j).width_pos μ).le)
      he (by linarith only [hδ]) (hsmall.mono fun _ hj => hj.2)
  have htb (j : ℕ) : |(b j).t| ≤ 2 := by
    change |(S.y j : ℝ) / S.n j| ≤ 2
    have hj : 0 < (S.n j : ℝ) := (c j).length_pos
    rw [abs_div, abs_of_pos hj, div_le_iff₀ hj]
    exact S.abs_y_le j
  obtain ⟨κ, _, D, hκ, _, hD, hpen⟩ := sc_penalty_estimates μ
    (strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ) b htb hwu
    0 hratio (.symm M) lam hlam hlam₁ ⟨hM, rfl⟩
  obtain ⟨j₀, hp₀⟩ := hpen.exists
  have hder (u : ℝ) : HasDerivAt (aperturePenalty M lam) (deriv (aperturePenalty M lam) u) u :=
    ((hp₀ 0).2.1 u).2.1
  have hderLip (u v : ℝ) : |deriv (aperturePenalty M lam) u - deriv (aperturePenalty M lam) v| ≤
      D * |u - v| := (hp₀ 0).2.2 u v
  have hderB := aperture_balance_penalty_deriv_bound M lam (zero_le_one.trans hM)
  obtain ⟨C, hC, hcharge⟩ := corShiftCharge_lintegral_le F hexp hatom P hP μ hμ κ hκ
  obtain ⟨K, R, hK, hR, htail⟩ := apertureRecord_lowChordEvent_tail F hexp hatom P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ (h + 1) (by positivity)
  refine ⟨D, 4 * D * (M + 1) + C / 2 + 1, hD, by positivity, hder, hderB, hderLip, ?_⟩
  filter_upwards [hpen, htail, aperture_balance_length_eventually S N hh hN] with j hp htj hNj
  intro z
  let n := (N j).toNat
  have hn : (n : ℤ) = N j := Int.toNat_of_nonneg (by omega)
  have hn₂ : 2 ≤ n := by exact_mod_cast (hn ▸ hNj.1 : (2 : ℤ) ≤ n)
  obtain ⟨Z, hZ, hshort⟩ := aperture_balance_integrable_shortfall P (c j) μ (N j) (h + 1) K R
    (by omega) hNj.2 hK (zero_le_one.trans hR) htj
  have hfree : ∀ᵐ ω ∂P, ∀ i k : ℤ,
      - Z ω - (|(b j).startHeight μ i| + |(b j).endHeight μ n k|) / 4 ≤
        (b j).freeKernel μ 0 n ω i k := by
    simpa only [b, aperture_balance_freeKernel, aperture_balance_startHeight,
      aperture_balance_endHeight, hn] using hshort
  let φ := (b j).penalty μ (.symm M) lam
  have havg := aperture_balance_frame_avgshift F hexp (zero_atom_lt_bondCriticalProb_of_minWeight
    hatom) P hP μ hμ (b j) n hn₂ φ
    M D κ C (ξ j) hM hD.le hκ hC.le (hξ j) z Z hZ hfree (fun i u => ((hp i).2.1 u).1)
    (hp 0).1 (fun _ => hder) (fun _ => hderLip) (fun _ => hderB)
    (fun i u => ((hp i).2.1 u).2.2.2) hcharge
  refine ⟨?_, havg.2⟩
  simpa only [b, φ, aperture_balance_twoOffer, aperture_balance_twoMin, hn] using havg.1

end FPPLattice
