/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.Generic
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.ShellGeometry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Prod

/-! The interval-tail and shell-frequency bounds with shared constants (pl:3571–3590, 3650–3660). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem freq_iIndepFun_of_local {ι : Type*}
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (E : ι → Set (Edge 1)) (hdisj : ∀ i j e, e ∈ E i → e ∈ E j → i = j)
    (W : ι → Config 1 → ℝ) (hm : ∀ i, Measurable (W i))
    (hlocal : ∀ i ω ω', (∀ e ∈ E i, ω e = ω' e) → W i ω = W i ω') :
    iIndepFun W P := by
  let edge : (i : ι) × E i → Edge 1 := fun q => q.2
  have hinj : Function.Injective edge := by
    rintro ⟨i, e⟩ ⟨j, f⟩ h
    have hef : e.val = f.val := h
    have hij := hdisj i j e.val e.property (hef.symm ▸ f.property)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext hef)
  have hflat : Measurable (fun (ω : Config 1) q => ω (edge q)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  let restrict (ω : Config 1) (i : ι) (e : E i) := ω e
  have hrestrict (i : ι) : Measurable (fun ω => restrict ω i) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hInd : iIndepFun (fun i ω => restrict ω i) P := by
    rw [CurvatureVariance.Infra.FPP.IsIIDWeights.eq_infinitePi hP,
      iIndepFun_iff_map_fun_eq_infinitePi_map hrestrict]
    change (Measure.infinitePi fun _ : Edge 1 => F).map
      ((MeasurableEquiv.piCurry (fun (i : ι) (_ : E i) => ℝ≥0)) ∘ (fun ω q => ω (edge q))) =
      Measure.infinitePi (fun i => (Measure.infinitePi fun _ : Edge 1 => F).map
        (fun ω (e : E i) => ω e.val))
    rw [← Measure.map_map (MeasurableEquiv.measurable _) hflat,
      Measure.map_infinitePi_infinitePi_of_inj hinj,
      Measure.infinitePi_map_piCurry (fun (i : ι) (_ : E i) => F)]
    congr 1
    funext i
    exact (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Edge 1 => F)
      (f := fun e : E i => e.val) Subtype.val_injective).symm
  let extend (i : ι) (v : E i → ℝ≥0) : Config 1 :=
    open scoped Classical in
    fun e => if he : e ∈ E i then v ⟨e, he⟩ else 0
  have hextend (i : ι) : Measurable (extend i) := by
    apply measurable_pi_iff.mpr
    intro e
    by_cases h : e ∈ E i
    · simpa only [extend, dite_eq_left h] using measurable_pi_apply (a := (⟨e, h⟩ : E i))
    · simpa only [extend, dite_eq_right h] using (measurable_const (a := (0 : ℝ≥0)))
  have heq : W = fun i => (W i ∘ extend i) ∘ (fun ω => restrict ω i) := by
    funext i ω
    apply hlocal
    intro e he
    simp [extend, restrict, he]
  rw [heq]
  exact hInd.comp _ fun i => (hm i).comp (hextend i)

private theorem freq_ae_ne_top {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {C c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (W : Ω → ℝ≥0∞)
    (htail : ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < W ω} ≤
      ENNReal.ofReal (C * Real.exp (-c * s ^ κ))) : ∀ᵐ ω ∂P, W ω ≠ ⊤ := by
  simp only [ae_iff, not_ne_iff]
  have hdecay : Tendsto (fun s : ℝ => C * Real.exp (-c * s ^ κ)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp ((tendsto_rpow_atTop hκ).const_mul_atTop_of_neg
      (neg_neg_of_pos hc))
    simpa only [mul_zero, Function.comp_apply] using h.const_mul C
  have hlim := ENNReal.tendsto_ofReal hdecay
  rw [ENNReal.ofReal_zero] at hlim
  apply le_antisymm _ bot_le
  exact ge_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have hsubset : {ω | W ω = ⊤} ⊆ {ω | ENNReal.ofReal s < W ω} := by
      intro ω hω
      change W ω = ⊤ at hω
      change ENNReal.ofReal s < W ω
      rw [hω]
      exact ENNReal.ofReal_lt_top
    exact (measure_mono hsubset).trans (htail s hs))

private theorem freq_shell_exceed {Z s r lam : ℝ} (hs : 0 < s) (hr : 0 < r)
    {w : ℝ≥0∞} (hw : w ≠ ⊤)
    (h : ENNReal.ofReal Z < w * ENNReal.ofReal (chiRatio s r ^ (-lam))) :
    Z * chiRatio s r ^ lam < w.toReal := by
  have hχ : 0 < chiRatio s r := (div_pos hs hr).trans_le (le_max_left _ _)
  by_contra! hle
  have hprod := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hχ.le (-lam))
  rw [mul_assoc, ← Real.rpow_add hχ, add_neg_cancel, Real.rpow_zero, mul_one] at hprod
  apply h.not_ge
  rw [← ENNReal.ofReal_toReal hw, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hprod

private theorem freq_site_union {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : ℕ) {L : ℤ} (hL : 1 ≤ L)
    (E : ℤ → ℤ → Set Ω) (D C : ℝ) (hC : 0 < C) (hn : 1 ≤ n)
    (hE : ∀ i y, P (E i y) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(D + 6)))) :
    P {ω | ∃ i y : ℤ, |i * L| ≤ (n : ℤ) ^ 3 ∧ |y| ≤ (n : ℤ) ^ 3 ∧ ω ∈ E i y} ≤
      ENNReal.ofReal ((9 * C) * (n : ℝ) ^ (-D)) := by
  let B : Finset ℤ := Finset.Icc (-((n : ℤ) ^ 3)) ((n : ℤ) ^ 3)
  let S := B ×ˢ B
  have hcover : {ω | ∃ i y : ℤ, |i * L| ≤ (n : ℤ) ^ 3 ∧ |y| ≤ (n : ℤ) ^ 3 ∧ ω ∈ E i y}
      ⊆ ⋃ q ∈ S, E q.1 q.2 := by
    rintro ω ⟨i, y, hi, hy, hω⟩
    have hii : |i| ≤ (n : ℤ) ^ 3 := by
      rw [abs_mul, abs_of_nonneg (by omega : 0 ≤ L)] at hi
      exact (le_mul_of_one_le_right (abs_nonneg i) hL).trans hi
    have hmem : (i, y) ∈ S := Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr (abs_le.mp hii), Finset.mem_Icc.mpr (abs_le.mp hy)⟩
    exact Set.mem_iUnion.mpr ⟨(i, y), Set.mem_iUnion.mpr ⟨hmem, hω⟩⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hcardB : (B.card : ℝ) = 2 * (n : ℝ) ^ 3 + 1 := by
    have hnon : -((n : ℤ) ^ 3) ≤ (n : ℤ) ^ 3 + 1 := by
      have h : 0 ≤ (n : ℤ) ^ 3 := by positivity
      omega
    have hz : (B.card : ℤ) = (n : ℤ) ^ 3 + 1 - -((n : ℤ) ^ 3) := Int.card_Icc_of_le _ _ hnon
    have hh := congrArg (fun x : ℤ => (x : ℝ)) hz
    push_cast at hh
    linarith only [hh]
  have hcard : (S.card : ℝ) ≤ 9 * (n : ℝ) ^ 6 := by
    have h := one_le_pow₀ (n := 3) hnR
    have hb : (B.card : ℝ) ≤ 3 * (n : ℝ) ^ 3 := by linarith only [hcardB, h]
    dsimp [S]
    rw [Finset.card_product, Nat.cast_mul, ← pow_two]
    convert pow_le_pow_left₀ (Nat.cast_nonneg B.card) hb 2 using 1
    ring
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le S _).trans ?_)
  calc
    _ ≤ ∑ _ ∈ S, ENNReal.ofReal (C * (n : ℝ) ^ (-(D + 6))) :=
      Finset.sum_le_sum fun q _ => hE q.1 q.2
    _ = ENNReal.ofReal ((S.card : ℝ) * (C * (n : ℝ) ^ (-(D + 6)))) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((9 * C) * (n : ℝ) ^ (-D)) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ 9 * (n : ℝ) ^ 6 * (C * (n : ℝ) ^ (-(D + 6))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by
          rw [← Real.rpow_natCast]
          calc
            _ = (9 * C) * ((n : ℝ) ^ (6 : ℝ) * (n : ℝ) ^ (-(D + 6))) := by norm_num; ring
            _ = _ := by rw [← Real.rpow_add hnpos]; congr 2; ring

/-- **Lemma l:one** (pl:3571–3590) and **Lemma l:freq** (pl:3650–3660), with shared constants. -/
theorem intervalZ_tail_and_freq_of_inputs
    (h_intervalZ_tail : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
      ∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
        ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
          ∀ h : ℝ,
          Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε) ∧
          (∀ ω ω' : Config 1, (∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer ((k ^ 19)) i e) →
              ω e = ω' e) →
            intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω =
              intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω') ∧
          ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε
            ω} ≤
            ENNReal.ofReal (C * Real.exp (-c * s ^ κ)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
      (∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
        ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
          ∀ h : ℝ,
          Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε) ∧
          (∀ ω ω' : Config 1, (∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer ((k ^ 19)) i e) →
              ω e = ω' e) →
            intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω =
              intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω') ∧
          ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε
            ω} ≤
            ENNReal.ofReal (C * Real.exp (-c * s ^ κ))) ∧
      ∀ lam : ℝ, 0 < lam → ∀ lam₁ lam₂ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 →
        ∀ δ₀ D : ℝ, 0 < δ₀ → 0 < D → ∃ Z C : ℝ, 1 ≤ Z ∧ 0 < C ∧ ∃ k₀ : ℕ,
          ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
            P {ω | ∃ i₀ y₀ : ℤ, |i₀ * ((k : ℤ) ^ 19)| ≤ (k ^ 20 : ℤ) ^ 3 ∧ |y₀| ≤ (k ^ 20 : ℤ) ^ 3 ∧
              δ₀ * (radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).card <
                (((radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).filter fun j =>
                  ENNReal.ofReal Z < shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k :
                    ℝ) ^ 20) ^ (101 / 100 : ℝ)))
                    c₁ uStar ε Cε lam i₀ ((2 : ℝ) ^ j * (k ^ 19)) ω).card : ℝ)} ≤
              ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) := by
  obtain ⟨c₁, uStar, hc₁, huStar, huStar', hε⟩ := h_intervalZ_tail F hU P hP μ hμ
  refine ⟨c₁, uStar, hc₁, huStar, huStar', fun ε hε₁ hε₂ => ?_⟩
  obtain ⟨Cε₀, hCε₀, hCε⟩ := hε ε hε₁ hε₂
  refine ⟨Cε₀, hCε₀, fun Cε hCe => ⟨hCε Cε hCe, ?_⟩⟩
  obtain ⟨C, c, κ, hC, hc, hκ, kt, htail⟩ := hCε Cε hCe
  intro lam hlam lam₁ lam₂ h₁ h₁₂ h₂ δ₀ D hδ₀ hD
  obtain ⟨a, ha, kr, hradii⟩ := freq_radiiExps_card_ge lam₁ lam₂ h₁ h₁₂ h₂
  have hA : 0 < 12 / Real.log 2 := div_pos (by norm_num) (Real.log_pos (by norm_num))
  obtain ⟨Z, C', hZ, hC', hgeneric⟩ := measure_frac_exceed_le (Ω := Config 1)
    C c κ lam (12 / Real.log 2) a hC hc hκ hlam hA ha δ₀ (D + 6) hδ₀ (by positivity)
  refine ⟨Z, 9 * C', hZ, by positivity, max 2 (max kt kr), fun k hk t ht => ?_⟩
  have hk₂ : 2 ≤ k := (le_max_left _ _).trans hk
  have hkt : kt ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hkr : kr ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  let n : ℕ := k ^ 20
  let L : ℕ := k ^ 19
  let N := 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)
  let S := shellIntervals (shellCount L N)
  let R := radiiExps n L lam₁ lam₂
  have hn₂ : 2 ≤ n := hk₂.trans (Nat.le_self_pow (by decide) _)
  have hL : 1 ≤ L := one_le_pow₀ (by omega : 1 ≤ k)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hLN : (L : ℝ) ≤ N := by
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hkp : (1 : ℝ) ≤ (k : ℝ) ^ 20 := one_le_pow₀ hkR
    dsimp [L, N]
    push_cast
    calc
      _ ≤ (k : ℝ) ^ 20 := pow_le_pow_right₀ hkR (by decide)
      _ ≤ ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one ((k : ℝ) ^ 20)]
        exact Real.rpow_le_rpow_of_exponent_le hkp (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)
  let E (i y : ℤ) := {ω : Config 1 | δ₀ * R.card <
    ((R.filter fun j => ENNReal.ofReal Z <
      shellZ μ t (y - t * (i * L)) L N c₁ uStar ε Cε lam i ((2 : ℝ) ^ j * L) ω).card : ℝ)}
  have hsite (i y : ℤ) : P (E i y) ≤ ENNReal.ofReal (C' * (n : ℝ) ^ (-(D + 6))) := by
    let W (I : S) := intervalZ μ t (y - t * (i * L)) L
      (i + I.val.1) (i + I.val.2) c₁ uStar ε Cε
    let V (I : S) (ω : Config 1) := (W I ω).toReal
    let s (I : S) := ((I.val.2 : ℝ) - I.val.1) * L
    let edges (I : S) : Set (Edge 1) :=
      {e | ∃ l : ℤ, i + I.val.1 ≤ l ∧ l < i + I.val.2 ∧ InLayer L l e}
    have hs (I : S) : 0 < s I := by
      have hh := (freq_shellIntervals_length hLN I.property).1
      exact mul_pos (sub_pos.mpr (by exact_mod_cast hh)) hLpos
    have hW (I : S) : Measurable (W I) ∧
        (∀ ω ω', (∀ e ∈ edges I, ω e = ω' e) → W I ω = W I ω') ∧
        ∀ x : ℝ, 0 ≤ x → P {ω | ENNReal.ofReal x < W I ω} ≤
          ENNReal.ofReal (C * Real.exp (-c * x ^ κ)) := by
      obtain ⟨hlt, hle⟩ := freq_shellIntervals_length hLN I.property
      have hN : 0 ≤ N := hLpos.le.trans hLN
      apply htail k hkt t ht _ _ (by omega)
      have hlen : ((i : ℝ) + I.val.2 - ((i : ℝ) + I.val.1)) * L ≤ 2 * N := by
        rw [show (i : ℝ) + I.val.2 - ((i : ℝ) + I.val.1) = (I.val.2 : ℝ) - I.val.1 by ring]
        linarith only [hle, hN]
      simpa only [Int.cast_add, L, N, Nat.cast_pow] using hlen
    have hdisj (I J : S) (e : Edge 1) (heI : e ∈ edges I) (heJ : e ∈ edges J) : I = J := by
      by_contra hne
      have hsep := freq_shellIntervals_disjoint I.property J.property
        (fun h => hne (Subtype.ext h))
      obtain ⟨l, hl₁, hl₂, hl⟩ := heI
      obtain ⟨m, hm₁, hm₂, hm⟩ := heJ
      have hlm : l = m := hl.2.symm.trans hm.2
      rcases hsep with h | h <;> omega
    have hV (I : S) : Measurable (V I) := (hW I).1.ennreal_toReal
    have hVI := freq_iIndepFun_of_local F P hP edges hdisj V hV
      (fun I ω ω' he => congrArg ENNReal.toReal ((hW I).2.1 ω ω' he))
    have hfin : ∀ᵐ ω ∂P, ∀ I : S, W I ω ≠ ⊤ :=
      ae_all_iff.mpr fun I => freq_ae_ne_top P hc hκ (W I) (hW I).2.2
    have htailV (I : S) (x : ℝ) (hx : 0 ≤ x) :
        P {ω | x < V I ω} ≤ ENNReal.ofReal (C * Real.exp (-c * x ^ κ)) := by
      refine (measure_mono_ae ?_).trans ((hW I).2.2 x hx)
      filter_upwards [hfin] with ω hω hxω
      rw [← ENNReal.ofReal_toReal (hω I)]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx).mpr hxω
    have hS : ((Finset.univ : Finset S).card : ℝ) ≤ (12 / Real.log 2) * Real.log n := by
      simpa only [Finset.card_univ, Fintype.card_coe] using freq_shellIntervals_card_le hk₂
    refine (measure_mono_ae ?_).trans
      (hgeneric n hn₂ L hL (Finset.univ : Finset S) s R hS (hradii k hkr)
        (fun I _ => hs I) P V hV hVI (fun I _ => htailV I))
    filter_upwards [hfin] with ω hω hbad
    apply lt_of_lt_of_le hbad
    have hsub : (R.filter fun j => ENNReal.ofReal Z <
        shellZ μ t (y - t * (i * L)) L N c₁ uStar ε Cε lam i ((2 : ℝ) ^ j * L) ω) ⊆
        R.filter fun j => ∃ I ∈ (Finset.univ : Finset S),
          Z * chiRatio (s I) ((2 : ℝ) ^ j * L) ^ lam < V I ω := by
      intro j hj
      obtain ⟨hjR, hjZ⟩ := Finset.mem_filter.mp hj
      rw [shellZ, Finset.lt_sup_iff] at hjZ
      obtain ⟨I, hI, hIbad⟩ := hjZ
      let J : S := ⟨I, hI⟩
      exact Finset.mem_filter.mpr ⟨hjR, J, Finset.mem_univ _, freq_shell_exceed (hs J)
        (by positivity) (hω J) hIbad⟩
    exact Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hh := freq_site_union P n (L := (k : ℤ) ^ 19)
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))) E D C' hC' (by omega) hsite
  simpa only [E, R, n, L, N, Nat.cast_pow, Set.mem_ofPred_eq] using hh

end FPPCurvature
