/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import LeanPool.FPPFluctuations.Curvature.Brownian.Crude.Group
import LeanPool.FPPFluctuations.Curvature.Brownian.Crude.Lag
import LeanPool.FPPFluctuations.Curvature.Brownian.Crude.Moments
import LeanPool.FPPFluctuations.Curvature.Brownian.Layer.Geometry
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval

/-! Uniform normalized group moments and truncation of the lag integral (pl:3044–3053). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace FPPCurvature
open CurvatureVariance FPPLattice

private theorem crude_layer_widths {ζ : ℝ} (hζ : 0 < ζ) (hζ' : ζ < 1 / 100)
    {k m : ℕ} (hk : 1 ≤ k) (hm : respLayers ζ k ≤ m) (hm' : m < 2 * respLayers ζ k) :
    1 ≤ m ∧ (k : ℝ) ^ 20 ≤ (m : ℝ) * (k : ℝ) ^ 19 ∧
      (m : ℝ) * (k : ℝ) ^ 19 ≤ 4 * ((k : ℝ) ^ 20) ^ (2 : ℝ) := by
  let n := (k : ℝ) ^ 20
  let l := (k : ℝ) ^ 19
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hn : 1 ≤ n := one_le_pow₀ hk'
  have hl : 0 < l := pow_pos (zero_lt_one.trans_le hk') _
  have hln : l ≤ n := pow_le_pow_right₀ hk' (by norm_num)
  let x := n ^ (1 + ζ) / l
  have hx : 0 < x := by dsimp only [x]; positivity
  change ⌈x⌉₊ ≤ m at hm
  change m < 2 * ⌈x⌉₊ at hm'
  have hxlo : x ≤ (m : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast hm)
  have hxhi : (m : ℝ) < 2 * (x + 1) :=
    (show (m : ℝ) < 2 * (⌈x⌉₊ : ℝ) by exact_mod_cast hm').trans
      (mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one hx.le) (by norm_num))
  have hlow : n ^ (1 + ζ) ≤ (m : ℝ) * l := (div_le_iff₀ hl).mp hxlo
  have hhigh : (m : ℝ) * l < 2 * (n ^ (1 + ζ) + l) := by
    have he : x * l = n ^ (1 + ζ) := div_mul_cancel₀ _ hl.ne'
    have h := mul_lt_mul_of_pos_right hxhi hl
    nlinarith only [h, he]
  have hnlo : n ≤ n ^ (1 + ζ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn
      (show 1 ≤ 1 + ζ by linarith)
  have hnhi : n ^ (1 + ζ) ≤ n ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hn₂ : n ≤ n ^ (2 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1 : ℝ) ≤ 2)
  exact ⟨(Nat.one_le_ceil_iff.mpr hx).trans hm, hnlo.trans hlow, by
    linarith only [hhigh, hnhi, hln.trans hn₂]⟩

private theorem crude_card_int_interval {R : ℝ} (hR : 0 ≤ R) {I : Finset ℤ}
    (hI : ∀ y ∈ I, |(y : ℝ)| ≤ R) : (I.card : ℝ) ≤ 2 * R + 1 := by
  let a := ⌊R⌋
  have ha : 0 ≤ a := Int.floor_nonneg.mpr hR
  have hsub : I ⊆ Finset.Icc (-a) a := by
    intro y hy
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hI y hy)
    refine Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr hhi⟩
    have hn : -y ≤ a := Int.le_floor.mpr (by rw [Int.cast_neg]; linarith)
    omega
  have hcard : (I.card : ℤ) ≤ 2 * a + 1 := by
    have h := Int.card_Icc_of_le (a := -a) (b := a) (by omega)
    have hle : (I.card : ℤ) ≤ ((Finset.Icc (-a) a).card : ℤ) := by
      exact_mod_cast Finset.card_le_card hsub
    omega
  have hcard' : (I.card : ℝ) ≤ 2 * (a : ℝ) + 1 := by exact_mod_cast hcard
  exact hcard'.trans (by linarith only [Int.floor_le R])

private theorem crude_scaleW_le {n K : ℝ} (hn : 1 ≤ n) (hK : 0 < K) (μ : PtNorm 1) (t : ℝ)
    (ht : scaleR μ 1 t ≤ K) : scaleW μ n t ≤ n * K ^ 2 := by
  have hr := scaleR_le_sqrt_mul μ zero_lt_one hn t
  rw [div_one] at hr
  have h := hr.trans (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg n))
  have hpos := (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hn) t).1
  change scaleR μ n t ^ 2 ≤ n * K ^ 2
  calc
    _ ≤ (Real.sqrt n * K) ^ 2 := (sq_le_sq₀ hpos.le (by positivity)).mpr h
    _ = _ := by rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hn)]

private theorem crude_card_times_exp {a K c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (μ : PtNorm 1) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, 0 < K → scaleR μ 1 t ≤ K →
      ∀ N : ℝ, (k : ℝ) ^ 20 ≤ N → ∀ I : Finset ℤ,
        (∀ y ∈ I, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ a * scaleW μ ((k : ℝ) ^ 20) t) →
        (I.card : ℝ) * Real.exp (-(c * N)) ≤ 1 := by
  have hev := ((isLittleO_rpow_exp_pos_mul_atTop (a + 1) hc).const_mul_left
    (2 * K ^ 2 + 1)).eventuallyLE
  have hpow : Tendsto (fun k : ℕ => (k : ℝ) ^ 20) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (20 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (hpow.eventually hev)
  refine ⟨max 1 k₁, fun k hk t hK ht N hN I hI => ?_⟩
  let n := (k : ℝ) ^ 20
  have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast (le_max_left 1 k₁).trans hk)
  have hW := crude_scaleW_le hn hK μ t ht
  have hcard := crude_card_int_interval (I := I)
    (show 0 ≤ n ^ a * scaleW μ n t by unfold scaleW; positivity) hI
  have hpoly : (I.card : ℝ) ≤ (2 * K ^ 2 + 1) * n ^ (a + 1) := by
    have hmul := mul_le_mul_of_nonneg_left hW (Real.rpow_nonneg (zero_le_one.trans hn) a)
    have he : n ^ (a + 1) = n ^ a * n := by
      rw [Real.rpow_add (zero_lt_one.trans_le hn), Real.rpow_one]
    have hn' : 1 ≤ n ^ (a + 1) := Real.one_le_rpow hn (by linarith)
    change (I.card : ℝ) ≤ 2 * (n ^ a * scaleW μ n t) + 1 at hcard
    nlinarith only [hcard, hmul, he, hn']
  have hb := hk₁ k ((le_max_right 1 k₁).trans hk)
  change ‖(2 * K ^ 2 + 1) * n ^ (a + 1)‖ ≤ ‖Real.exp (c * n)‖ at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos
    _)] at hb
  calc
    _ ≤ Real.exp (c * n) * Real.exp (-(c * N)) := mul_le_mul_of_nonneg_right
      (hpoly.trans hb) (Real.exp_nonneg _)
    _ = Real.exp (c * n + -(c * N)) := (Real.exp_add _ _).symm
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left hN hc.le])

/-- h:crude (pl:3045–3047) and the truncation of the lag integral (pl:3052–3053), for normalized
prices. -/
theorem groupValue_crude_of_useful_of_inputs
    (h_layeredProfile_lower_tail_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
      UsefulLaw F → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
      IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ x : ℝ, |x| ≤ 1 → ∀ m : ℕ, 1 ≤ m → ∀ y : ℤ, ∀ v : ℝ, 0 ≤ v →
        P {ω | (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal <
            -(C * ((m : ℝ) * (k : ℝ) ^ 19) + v)} ≤
          ENNReal.ofReal (C * Real.exp (-(c * ((m : ℝ) * (k : ℝ) ^ 19 + v)))))
    (h_scaleU_le_rpow_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
      UsefulLaw F → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
      IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 →
      scaleR μ 1 t ≤ C ∧ ∀ s : ℝ, 1 ≤ s → scaleU μ s t ≤ C * s ^ (-γ))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (ζ a : ℝ) (hζ : 0 < ζ) (hζ' : ζ < 1 / 100) (ha : 0 < a) :
    (∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ I : Finset ℤ, I.Nonempty →
      (∀ y ∈ I, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ a * scaleW μ ((k : ℝ) ^ 20) t) →
      ∀ f : ℤ → ℝ, (∀ y ∈ I, 0 ≤ f y) → (∃ y ∈ I, f y = 0) → ∀ s : ℤ, s = 0 ∨ s = respShift μ k t →
        Integrable (fun ω => |groupValue (k ^ 19) m (respTilt μ k t x) I f s ω| ^ r) P ∧
        ∫ ω, |groupValue (k ^ 19) m (respTilt μ k t x) I f s ω| ^ r ∂P ≤
          (C * ((m : ℝ) * (k : ℝ) ^ 19)) ^ r) ∧
    (∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ IA IB : Finset ℤ, IA.Nonempty → IB.Nonempty →
      (∀ y ∈ IA ∪ IB, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ a * scaleW μ ((k : ℝ) ^ 20) t) →
      ∀ fA fB : ℤ → ℝ, (∀ y ∈ IA, 0 ≤ fA y) → (∃ y ∈ IA, fA y = 0) →
      (∀ y ∈ IB, 0 ≤ fB y) → (∃ y ∈ IB, fB y = 0) →
      let q := respTilt μ k t x
      let L := k ^ 19
      IntegrableOn (fun c => |(∫ ω, min (groupValue L m q IA fA 0 ω) (groupValue L m q IB fB 0 ω +
      c) ∂P) -
          (∫ ω, min (groupValue L m q IA fA (respShift μ k t) ω) (groupValue L m q IB fB 0 ω + c)
          ∂P)|) {c | ((k : ℝ) ^ 20) ^ (4 : ℝ) / 2 < |c|} ∧
      ∫ c in {c | ((k : ℝ) ^ 20) ^ (4 : ℝ) / 2 < |c|},
          |(∫ ω, min (groupValue L m q IA fA 0 ω) (groupValue L m q IB fB 0 ω + c) ∂P) -
            (∫ ω, min (groupValue L m q IA fA (respShift μ k t) ω) (groupValue L m q IB fB 0 ω + c)
            ∂P)| ≤
        C * ((k : ℝ) ^ 20) ^ (-D)) := by
  obtain ⟨c, A, hc, hA, k₁, htail⟩ := h_layeredProfile_lower_tail_of_useful F hU P hP μ hμ
  obtain ⟨_, K, _, hK, hscales⟩ := h_scaleU_le_rpow_of_useful F hU P hP μ hμ
  obtain ⟨k₂, hcard⟩ := crude_card_times_exp (K := K) ha hc μ
  let k₀ := max 1 (max k₁ k₂)
  have hk_nat {k : ℕ} (hk : k₀ ≤ k) : 1 ≤ k := (le_max_left _ _).trans hk
  have hmom (r : ℝ) (hr : 1 ≤ r) :
      ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
        ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
        ∀ I : Finset ℤ,
        (∀ y ∈ I, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ a * scaleW μ ((k : ℝ) ^ 20) t) →
        ∀ f : ℤ → ℝ, (∀ y ∈ I, 0 ≤ f y) → (∃ y ∈ I, f y = 0) → ∀ s : ℤ,
        Integrable (fun ω => |groupValue (k ^ 19) m (respTilt μ k t x) I f s ω| ^ r) P ∧
        ∫ ω, |groupValue (k ^ 19) m (respTilt μ k t x) I f s ω| ^ r ∂P ≤
          (C * ((m : ℝ) * (k : ℝ) ^ 19)) ^ r := by
    obtain ⟨C, hC, h⟩ := crude_groupValue_moments_of_tail F hU P hP hc hA hr
    refine ⟨C, hC, fun k hk t ht m hm hm' x hx I hI f hf hf₀ s => ?_⟩
    have h1 := (le_max_left k₁ k₂).trans ((le_max_right 1 (max k₁ k₂)).trans hk)
    have h2 := (le_max_right k₁ k₂).trans ((le_max_right 1 (max k₁ k₂)).trans hk)
    obtain ⟨hmpos, hN, _⟩ := crude_layer_widths hζ hζ' (hk_nat hk) hm hm'
    have hq₁ := (hscales t (ht.trans (by norm_num))).1
    have ht' := htail k h1 t ht x hx m hmpos
    have hc' := hcard k h2 t hK hq₁ _ hN I hI
    have hL : 1 ≤ k ^ 19 := one_le_pow₀ (hk_nat hk)
    simpa only [Nat.cast_pow] using h hL hmpos (respTilt μ k t x) I f s hf hf₀
      (by simpa only [Nat.cast_pow] using hc') (by simpa only [Nat.cast_pow] using ht')
  constructor
  · intro r hr
    obtain ⟨C, hC, h⟩ := hmom r hr
    exact ⟨C, hC, k₀, fun k hk t ht m hm hm' x hx I _ hI f hf hf₀ s _ =>
      h k hk t ht m hm hm' x hx I hI f hf hf₀ s⟩
  · intro D hD
    let r := D + 8
    have hr : 2 ≤ r := by dsimp only [r]; linarith
    obtain ⟨C, hC, h⟩ := hmom r (one_le_two.trans hr)
    let B₀ := 2 * (1 / 2 : ℝ) ^ (2 - r) * (4 * 2 ^ r * (4 * C) ^ r)
    have hB₀ : 0 < B₀ := by dsimp only [B₀]; positivity
    refine ⟨B₀, hB₀, k₀, ?_⟩
    intro k hk t ht m hm hm' x hx IA IB _ _ hI fA fB hfA hfA₀ hfB hfB₀
    let q := respTilt μ k t x
    let L := k ^ 19
    let d := respShift μ k t
    let n := (k : ℝ) ^ 20
    let N := (m : ℝ) * (k : ℝ) ^ 19
    let b := n ^ (4 : ℝ) / 2
    let U := groupValue L m q IA fA 0
    let U' := groupValue L m q IA fA d
    let V := groupValue L m q IB fB 0
    obtain ⟨_, hNlo, hNhi⟩ := crude_layer_widths hζ hζ' (hk_nat hk) hm hm'
    have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast hk_nat hk)
    have hb : 0 < b := by dsimp only [b]; positivity
    have hU₀ := h k hk t ht m hm hm' x hx IA
      (fun y hy => hI y (Finset.mem_union.mpr (Or.inl hy))) fA hfA hfA₀ 0
    have hU₁ := h k hk t ht m hm hm' x hx IA
      (fun y hy => hI y (Finset.mem_union.mpr (Or.inl hy))) fA hfA hfA₀ d
    have hV₀ := h k hk t ht m hm hm' x hx IB
      (fun y hy => hI y (Finset.mem_union.mpr (Or.inr hy))) fB hfB hfB₀ 0
    have hmU : Measurable U := measurable_groupValue L m q IA fA 0
    have hmU' : Measurable U' := measurable_groupValue L m q IA fA d
    have hmV : Measurable V := measurable_groupValue L m q IB fB 0
    have hiU := crude_integrable_of_rpow hmU (one_le_two.trans hr) hU₀.1
    have hiU' := crude_integrable_of_rpow hmU' (one_le_two.trans hr) hU₁.1
    have hiV := crude_integrable_of_rpow hmV (one_le_two.trans hr) hV₀.1
    obtain ⟨hΔ, hΔI⟩ := crude_integrable_sub_rpow hmU hmV (zero_le_two.trans hr) hU₀.1 hV₀.1
    obtain ⟨hΔ', hΔI'⟩ := crude_integrable_sub_rpow hmU' hmV (zero_le_two.trans hr) hU₁.1 hV₀.1
    have hsq (X : Config 1 → ℝ) (hX : Measurable X) (hi : Integrable (fun ω => |X ω| ^ r) P) :
        Integrable (fun ω => X ω ^ 2) P := by
      simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs] using
        crude_integrable_rpow_le hX zero_le_two hr hi
    have hL : 1 ≤ L := one_le_pow₀ (hk_nat hk)
    have hmap := layeredProfile_map_translate (m := m) hP hL q (-(d : ℤ))
    have hmean : ∫ ω, U' ω ∂P = ∫ ω, U ω ∂P :=
      crude_groupValue_mean_eq IA fA d (by simpa only [sub_eq_add_neg] using hmap)
    obtain ⟨hi, htail⟩ := crude_integral_abs_lag_tail hiU hiU' hiV hmean (hmU.sub hmV) (hmU'.sub
    hmV)
      (hsq _ (hmU.sub hmV) hΔ) (hsq _ (hmU'.sub hmV) hΔ') hr hb hΔ hΔ'
    refine ⟨hi, htail.trans ?_⟩
    have hpow : (C * N) ^ r ≤ (4 * C) ^ r * n ^ (2 * r) := by
      have hN₀ : 0 ≤ N := zero_le_one.trans (hn.trans hNlo)
      refine (Real.rpow_le_rpow (mul_nonneg hC.le hN₀)
        (show C * N ≤ 4 * C * n ^ (2 : ℝ) by nlinarith only [mul_le_mul_of_nonneg_left hNhi hC.le])
        (zero_le_two.trans hr)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (zero_le_one.trans hn)]
    have hsum : (∫ ω, |U ω - V ω| ^ r ∂P) + (∫ ω, |U' ω - V ω| ^ r ∂P) ≤
        (4 * 2 ^ r * (4 * C) ^ r) * n ^ (2 * r) := by
      have h₀ := hU₀.2.trans hpow
      have h₁ := hU₁.2.trans hpow
      have h₂ := hV₀.2.trans hpow
      change ∫ ω, |U ω| ^ r ∂P ≤ _ at h₀
      change ∫ ω, |U' ω| ^ r ∂P ≤ _ at h₁
      change ∫ ω, |V ω| ^ r ∂P ≤ _ at h₂
      have htwo : 0 ≤ (2 : ℝ) ^ r := by positivity
      nlinarith only [hΔI, hΔI', mul_le_mul_of_nonneg_left (add_le_add h₀ h₂) htwo,
        mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) htwo]
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
    have hbe : b = (1 / 2) * n ^ (4 : ℝ) := by dsimp only [b]; ring
    rw [hbe, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (zero_le_one.trans hn)]
    calc
      _ = B₀ * n ^ (4 * (2 - r) + 2 * r) := by
        rw [Real.rpow_add (zero_lt_one.trans_le hn)]
        dsimp only [B₀]
        ring
      _ ≤ B₀ * n ^ (-D) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn (by dsimp only [r]; linarith)) hB₀.le

end FPPCurvature
