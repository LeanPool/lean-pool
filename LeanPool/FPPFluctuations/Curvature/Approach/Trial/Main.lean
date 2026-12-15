/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Algebra.Order.Round
import LeanPool.FPPFluctuations.Curvature.Approach.Trial.Confinement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-! A uniformly positive probability of a confined negative-cost layered crossing (pl:3844–3849). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

private theorem trial_rounding {t h : ℝ} {a y : ℤ} (hy : |(y : ℝ) - h - t * a| ≤ 1) :
    |y - round (t * a + h)| ≤ (2 : ℤ) := by
  have hr := abs_sub_round (t * a + h)
  have he : |(y : ℝ) - (round (t * a + h) : ℝ)| ≤ 2 := by
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp hy).1, (abs_le.mp hy).2, (abs_le.mp hr).1,
      (abs_le.mp hr).2]
  exact_mod_cast he

private theorem trial_chord_bound {L : ℕ} {a b y w : ℤ} {t h : ℝ} (ht : |t| ≤ 5 / 4)
    (hx : |lineOffset t h (cutSite L a y)| ≤ 1)
    (hy : |lineOffset t h (cutSite L b w)| ≤ 1) (hl : (3 : ℝ) ≤ (b - a) * L) :
    |((w - y : ℤ) : ℝ)| ≤ 2 * ((b - a) * L) := by
  change |(y : ℝ) - h - t * (↑(a * (L : ℤ)) : ℝ)| ≤ 1 at hx
  change |(w : ℝ) - h - t * (↑(b * (L : ℤ)) : ℝ)| ≤ 1 at hy
  push_cast at hx hy ⊢
  have hl₀ : (0 : ℝ) ≤ (b - a) * L := by linarith
  have ht' : |t * ((b - a) * L)| ≤ (5 / 4) * ((b - a) * L) := by
    rw [abs_mul, abs_of_nonneg hl₀]
    exact mul_le_mul_of_nonneg_right ht hl₀
  apply abs_le.mpr
  constructor <;> nlinarith only [(abs_le.mp hx).1, (abs_le.mp hx).2,
    (abs_le.mp hy).1, (abs_le.mp hy).2, (abs_le.mp ht').1, (abs_le.mp ht').2, hl]

private theorem trial_length_powers {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hmax : ((m * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ)) :
    (k : ℝ) ^ 4 ≤ ((m * k ^ 19 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ∧
      (m : ℝ) * ((k : ℝ) ^ 19) ^ (1 / 64 : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) ≤ k := by positivity
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL : (1 : ℝ) ≤ (k : ℝ) ^ 19 := one_le_pow₀ hk₁
  push_cast at hmax ⊢
  constructor
  · have hsmall : (k : ℝ) ^ 19 ≤ (m : ℝ) * (k : ℝ) ^ 19 := le_mul_of_one_le_left (by positivity) hm₁
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hsmall (by norm_num))
    rw [← Real.rpow_natCast_mul hk₀, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hk₁ (by norm_num)
  · have hm' : (m : ℝ) ≤ 4 * (k : ℝ) ^ (6 / 5 : ℝ) := by
      have hmdiv := (le_div_iff₀ (zero_lt_one.trans_le hL)).mpr hmax
      rw [← Real.rpow_natCast_mul hk₀, mul_div_assoc, ← Real.rpow_natCast,
        ← Real.rpow_sub (zero_lt_one.trans_le hk₁)] at hmdiv
      convert hmdiv using 2
      norm_num
    calc
      _ ≤ (4 * (k : ℝ) ^ (6 / 5 : ℝ)) * ((k : ℝ) ^ 19) ^ (1 / 64 : ℝ) :=
        mul_le_mul_of_nonneg_right hm' (by positivity)
      _ = 4 * (k : ℝ) ^ (6 / 5 + 19 * (1 / 64) : ℝ) := by
        rw [← Real.rpow_natCast_mul hk₀, mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hk₁)]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hk₁ (by norm_num)) (by norm_num)

private theorem trial_small_tail {c C θ δ : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hδ : 0 < δ) :
    ∃ D : ℝ, ∀ s ≥ D, C * Real.exp (-(c * s ^ θ)) ≤ δ := by
  have hlim := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_rpow_atTop hθ).const_mul_atTop hc)).const_mul C
  have hlim' : Tendsto (fun s : ℝ => C * Real.exp (-(c * s ^ θ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using hlim
  exact eventually_atTop.mp (hlim'.eventually (eventually_le_nhds hδ))

private theorem trial_measure_subtract (P : Measure (Config 1)) (A B G : Set (Config 1))
    {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hA : ENNReal.ofReal (c + δ) ≤ P A)
    (hB : P B ≤ ENNReal.ofReal δ) (hsub : A \ B ⊆ G) :
    ENNReal.ofReal c ≤ P G := by
  have hcover : P A ≤ P (A \ B) + P B :=
    tsub_le_iff_right.mp (le_measure_sdiff (μ := P))
  have hmass := (hA.trans hcover).trans (add_le_add (measure_mono hsub) hB)
  rw [ENNReal.ofReal_add hc hδ] at hmass
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hmass

private theorem trial_walk_exists (μ : PtNorm 1) (t : ℝ) {L : ℕ} {a b y w : ℤ}
    (ω : Config 1) {Q E η : ℝ} (hQ : 0 < Q) (hη : 0 < η) (hE : 0 ≤ E)
    (hbudget : E ≤ (η / 4) * Q)
    (hfree : (passageTime ω (cutSite L a y) (cutSite L b w) : ℝ) -
      tangentLine μ t (deriv (slopeCost μ) t) (cutSite L b w - cutSite L a y) < -(η * Q))
    (hrepair : layeredTime L a b ω y w ≤
      ((passageTime ω (cutSite L a y) (cutSite L b w) : ℝ≥0) : ℝ≥0∞) + ENNReal.ofReal E) :
    ∃ π : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w),
      IsLayeredWalk L a b π ∧ reducedCost μ t (deriv (slopeCost μ) t) ω π < -((η / 2) * Q) := by
  let T := passageTime ω (cutSite L a y) (cutSite L b w)
  let ℓ := tangentLine μ t (deriv (slopeCost μ) t) (cutSite L b w - cutSite L a y)
  let cap := ℓ - (η / 2) * Q
  have hηQ := mul_pos hη hQ
  change (T : ℝ) - ℓ < -(η * Q) at hfree
  have hcap : (T : ℝ) + E < cap := by dsimp [cap]; linarith only [hfree, hbudget, hηQ]
  have hcap₀ : 0 < cap := (add_nonneg T.coe_nonneg hE).trans_lt hcap
  -- Extract the walk below a finite threshold in the extended order.
  have hlt : layeredTime L a b ω y w < ENNReal.ofReal cap := hrepair.trans_lt (by
    change (T : ℝ≥0∞) + ENNReal.ofReal E < _
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add T.coe_nonneg hE]
    exact (ENNReal.ofReal_lt_ofReal_iff hcap₀).mpr hcap)
  unfold layeredTime at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨π, hπ, hπcost⟩ := hlt
  refine ⟨π, hπ, ?_⟩
  rw [← ENNReal.ofReal_coe_nnreal] at hπcost
  have hπcost' := (ENNReal.ofReal_lt_ofReal_iff hcap₀).mp hπcost
  change (walkCost ω π : ℝ) - ℓ < _
  dsimp [cap] at hπcost'
  linarith only [hπcost']

/-- The layered trial estimate (pl:3844–3849), conditional on the published free trial,
layer repair, interval frequency, and scale growth estimates. -/
theorem layered_trial_of_useful_of_inputs
    (h_profile_trial_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
          (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s → ∀ a : ℤ, ∀ h : ℝ,
            ENNReal.ofReal c ≤ P {ω |
              (stripTime a (a + s) ω (vtx a (round (t * a + h))) (vtx (a + s) (round (t * (a + s) +
              h)))).toReal -
                tangentLine μ t (deriv (slopeCost μ) t)
                  (vtx (a + s) (round (t * (a + s) + h)) - vtx a (round (t * a + h))) <
                -(c * scaleR μ s t)}) ∧
          ∀ R : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s → ∀ a : ℤ,
            ∀ h : ℝ, ∀ x y : Vertex 1, |x.1 - a| ≤ R → |x.2 0 - round (t * a + h)| ≤ R →
              |y.1 - (a + s)| ≤ R → |y.2 0 - round (t * (a + s) + h)| ≤ R →
              ENNReal.ofReal c ≤ P {ω | (passageTime ω x y : ℝ) -
                tangentLine μ t (deriv (slopeCost μ) t) (y - x) < -(c * scaleR μ s t)})
    (h_layeredTime_sub_passageTime_le_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A : ℝ) (_hA : 1 ≤ A),
          ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
            ∀ i j : ℤ, i < j →
            ((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19 ≤ A * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
            ∀ y w : ℤ, |((w - y : ℤ) : ℝ)| ≤ 2 * (((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19) →
              (∀ ω, layeredTime (k ^ 19) i j ω y w < ⊤) ∧
              (∀ ω, ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ≥0) : ℝ≥0∞) ≤
                layeredTime (k ^ 19) i j ω y w) ∧
              P {ω | ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ≥0) : ℝ≥0∞) +
                    ENNReal.ofReal (C * ((j - i : ℤ) : ℝ) * ((k : ℝ) ^ 19) ^ (1 / 64 : ℝ)) <
                  layeredTime (k ^ 19) i j ω y w} ≤
                ENNReal.ofReal (C * Real.exp (-(c * ((k : ℝ) ^ 20) ^ θ))))
    (h_intervalZ_tail_and_freq : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
          ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
          ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
            (∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
              ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 :
              ℝ)) → ∀ h : ℝ,
                Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε) ∧
                (∀ ω ω' : Config 1, (∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer ((k ^ 19)) i e)
                →
                    ω e = ω' e) →
                  intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω =
                    intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω') ∧
                ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε
                Cε ω} ≤
                  ENNReal.ofReal (C * Real.exp (-c * s ^ κ))) ∧
            ∀ lam : ℝ, 0 < lam → ∀ lam₁ lam₂ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 →
              ∀ δ₀ D : ℝ, 0 < δ₀ → 0 < D → ∃ Z C : ℝ, 1 ≤ Z ∧ 0 < C ∧ ∃ k₀ : ℕ,
                ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
                  P {ω | ∃ i₀ y₀ : ℤ, |i₀ * ((k : ℤ) ^ 19)| ≤ (k ^ 20 : ℤ) ^ 3 ∧ |y₀| ≤ (k ^ 20 : ℤ)
                  ^ 3 ∧
                    δ₀ * (radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).card <
                      (((radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).filter fun j =>
                        ENNReal.ofReal Z < shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 *
                        ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)))
                          c₁ uStar ε Cε lam i₀ ((2 : ℝ) ^ j * (k ^ 19)) ω).card : ℝ)} ≤
                    ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights
          P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
          ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
            c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ m : ℕ, 1 ≤ m → ((m * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ (κ : ℤ) (h : ℝ) (y₀ y₁ : ℤ), |lineOffset t h (cutSite (k ^ 19) κ y₀)| ≤ 1 →
        |lineOffset t h (cutSite (k ^ 19) (κ + m) y₁)| ≤ 1 →
        ENNReal.ofReal c₁ ≤ P {ω | ∃ π : (latticeGraph 1).Walk (cutSite (k ^ 19) κ y₀)
            (cutSite (k ^ 19) (κ + m) y₁),
          IsLayeredWalk (k ^ 19) κ (κ + m) π ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ -(c₁ * scaleR μ (m * k ^ 19 : ℕ) t) ∧
          ∀ v ∈ π.support, |lineOffset t h v| ≤ C₁ * scaleW μ (m * k ^ 19 : ℕ) t} := by
  obtain ⟨η, hη, N, hfree⟩ := (h_profile_trial_of_useful F hU P hP μ hμ).2 2
  obtain ⟨cr, Cr, θ, hcr, hCr, hθ, kr, _hk2, hrepair⟩ :=
    h_layeredTime_sub_passageTime_le_of_useful F hU P hP μ hμ 1 le_rfl
  obtain ⟨g, hg, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨c, u, hc, _, _, hchoose⟩ := h_intervalZ_tail_and_freq F hU P hP μ hμ
  obtain ⟨C, hC, htail⟩ := hchoose (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Ct, ct, α, _, hct, hα, kt, htest⟩ := (htail C le_rfl).1
  obtain ⟨Z, hZ⟩ := trial_small_tail (C := Ct) hct hα (show 0 < η / 4 by positivity)
  let z := max 1 Z
  have hz : 0 ≤ z := zero_le_one.trans (le_max_left ..)
  obtain ⟨B, hB, hconfine⟩ := trial_exists_confinement hc hC hz
  obtain ⟨Dr, hDr⟩ := trial_small_tail (C := Cr) hcr hθ (show 0 < η / 4 by positivity)
  have hp (p : ℕ) (hp : p ≠ 0) : Tendsto (fun k : ℕ => (k : ℝ) ^ p) atTop atTop :=
    (tendsto_pow_atTop hp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨ks, hks⟩ := eventually_atTop.mp ((hp 2 (by decide)).eventually_ge_atTop (16 * Cr / (η *
  g)))
  obtain ⟨kw, hkw⟩ := eventually_atTop.mp ((hp 4 (by decide)).eventually_ge_atTop (1 / g))
  obtain ⟨ke, hke⟩ := eventually_atTop.mp ((hp 20 (by decide)).eventually_ge_atTop Dr)
  let k₀ := max 3 (max N (max kr (max kt (max ks (max kw ke)))))
  refine ⟨η / 2, B, by positivity, hB, k₀, ?_⟩
  intro k hk t ht m hm hmax a h y w hx hy
  have h3 : 3 ≤ k := by dsimp [k₀] at hk; omega
  have hNk : N ≤ k := by dsimp [k₀] at hk; omega
  have hkr : kr ≤ k := by dsimp [k₀] at hk; omega
  have hkt : kt ≤ k := by dsimp [k₀] at hk; omega
  have hks' : ks ≤ k := by dsimp [k₀] at hk; omega
  have hkw' : kw ≤ k := by dsimp [k₀] at hk; omega
  have hke' : ke ≤ k := by dsimp [k₀] at hk; omega
  let L : ℕ := k ^ 19
  let s : ℕ := m * L
  let b : ℤ := a + m
  let x := cutSite L a y
  let y' := cutSite L b w
  let Q := scaleR μ s t
  let E := Cr * (m : ℝ) * ((k : ℝ) ^ 19) ^ (1 / 64 : ℝ)
  have hk₁ : 1 ≤ k := by omega
  have hkL : k ≤ L := by
    dsimp [L]
    simpa only [pow_one] using (pow_le_pow_right₀ hk₁ (show 1 ≤ (19 : ℕ) by decide))
  have hLs : L ≤ s := le_mul_of_one_le_left (Nat.zero_le _) hm
  have hL : 1 ≤ L := hk₁.trans hkL
  have hs : 1 ≤ s := hL.trans hLs
  have hab : a < b := by dsimp [b]; omega
  have hlen : (b - a) * (L : ℝ) = (s : ℝ) := by
    dsimp [b, s]
    push_cast
    ring
  have hlen' : ((b - a : ℤ) : ℝ) * (k : ℝ) ^ 19 = (s : ℝ) := by
    push_cast
    simpa only [L, Nat.cast_pow] using hlen
  have hmax' : (s : ℝ) ≤ 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) := by
    change (s : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) at hmax
    rw [Nat.cast_pow] at hmax
    convert hmax using 2
    norm_num
  have hchord := trial_chord_bound ht hx hy (show (3 : ℝ) ≤ (b - a) * L by
    rw [hlen]; exact_mod_cast h3.trans (hkL.trans hLs))
  have ⟨hql, hel⟩ := trial_length_powers hk₁ hm hmax
  have hgl := (hgrowth t ht 1 s le_rfl (by exact_mod_cast hs)).2.2
  have hQk : g * (k : ℝ) ^ 4 ≤ Q := (mul_le_mul_of_nonneg_left hql hg.le).trans hgl
  have hQ1 : 1 ≤ Q := by
    have hh := (div_le_iff₀ hg).mp (hkw k hkw')
    exact (by simpa only [mul_comm] using hh : 1 ≤ g * (k : ℝ) ^ 4).trans hQk
  have hQ : 0 < Q := zero_lt_one.trans_le hQ1
  have hW : 1 ≤ scaleW μ s t := by
    change 1 ≤ Q ^ 2
    exact one_le_pow₀ hQ1
  -- The repair cost grows at most quadratically in k, while Q grows at least quartically.
  have hbudget : E ≤ (η / 4) * Q := by
    have hquad : 16 * Cr ≤ (k : ℝ) ^ 2 * (η * g) :=
      (div_le_iff₀ (mul_pos hη hg)).mp (hks k hks')
    calc
      E ≤ Cr * (4 * (k : ℝ) ^ 2) := by
        dsimp [E]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hel hCr.le
      _ ≤ (η / 4) * (g * (k : ℝ) ^ 4) := by
        nlinarith only [mul_le_mul_of_nonneg_right hquad (sq_nonneg (k : ℝ))]
      _ ≤ _ := mul_le_mul_of_nonneg_left hQk (by positivity)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hround₀ := trial_rounding (t := t) (h := h) (a := a * L) (y := y) hx
  have hround₁ := trial_rounding (t := t) (h := h) (a := b * L) (y := w) hy
  have hcol : a * (L : ℤ) + (s : ℤ) = b * L := by
    dsimp [s, b]
    ring
  let A := {ω | (passageTime ω x y' : ℝ) -
    tangentLine μ t (deriv (slopeCost μ) t) (y' - x) < -(η * Q)}
  let BadRepair := {ω | ((passageTime ω x y' : ℝ≥0) : ℝ≥0∞) + ENNReal.ofReal E <
    layeredTime L a b ω y w}
  let BadRange := {ω | ENNReal.ofReal z < intervalZ μ t h L a b c u (1 / 2) C ω}
  have hA : ENNReal.ofReal η ≤ P A := by
    apply hfree t ht s (hNk.trans (hkL.trans hLs)) (a * L) h x y'
    · change |a * (L : ℤ) - a * L| ≤ 2
      norm_num
    · exact hround₀
    · change |b * (L : ℤ) - (a * L + s)| ≤ 2
      rw [hcol]
      norm_num
    · have hcolReal : (↑(a * (L : ℤ)) : ℝ) + (s : ℝ) = (↑(b * (L : ℤ)) : ℝ) := by
        exact_mod_cast hcol
      rw [hcolReal]
      exact hround₁
  have hR : P BadRepair ≤ ENNReal.ofReal (η / 4) := by
    have hr := (hrepair k hkr a b hab (by rw [hlen', one_mul]; exact hmax') y w (by
      rw [hlen']; rwa [hlen] at hchord)).2.2
    rw [show ((b - a : ℤ) : ℝ) = m by dsimp [b]; push_cast; ring] at hr
    exact hr.trans (ENNReal.ofReal_le_ofReal (hDr _ (hke k hke')))
  have hT : P BadRange ≤ ENNReal.ofReal (η / 4) := by
    have hlength : ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) := by
      rw [← Int.cast_sub, hlen']
      exact hmax'.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    have hh := (htest k hkt t ht a b hab hlength h).2.2 z hz
    exact hh.trans (ENNReal.ofReal_le_ofReal (by
      rw [neg_mul]
      exact hZ z (le_max_right ..)))
  -- Both exceptional events cost at most a quarter of the free trial bound.
  apply trial_measure_subtract P A (BadRepair ∪ BadRange) _ (by positivity)
    (show 0 ≤ η / 2 by positivity)
  · rwa [add_halves]
  · refine (measure_union_le _ _).trans ((add_le_add hR hT).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [show η / 4 + η / 4 = η / 2 by ring]
  · intro ω hω
    have hωr : ω ∉ BadRepair := fun hh => hω.2 (Or.inl hh)
    have hωt : ω ∉ BadRange := fun hh => hω.2 (Or.inr hh)
    obtain ⟨π, hπ, hp⟩ := trial_walk_exists μ t ω hQ hη hE hbudget hω.1 (le_of_not_gt hωr)
    have htests := intervalTests_of_intervalZ_le μ t h L hL a b hab c u (1 / 2) C hC.le ω z
      (le_of_not_gt hωt)
    have hp₀ : reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ 0 :=
      hp.le.trans (neg_nonpos.mpr (mul_nonneg (by positivity) hQ.le))
    have hw := hconfine μ t h L hL a b hab u (1 / 2) ω htests
      (by rwa [hlen]) (by rwa [hlen]) y w π hπ hx hy hp₀
    refine ⟨π, hπ, hp.le, fun v hv => ?_⟩
    simpa only [hlen] using hw v hv

end FPPCurvature
