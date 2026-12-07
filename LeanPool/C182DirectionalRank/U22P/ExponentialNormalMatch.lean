/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.NormalExponentialRate

/-! The scalar common target is exponentially reproducible on a positive
linear-in-R number of normal directions. The bound concerns the positive
half-line of the normal coordinate; it does not claim an exactly cropped
pocket, a tensorized transverse space or the exterior of a sphere. -/

@[expose] public section
noncomputable section
namespace U22P
open Filter MeasureTheory Set U22V.Laguerre
open scoped Topology
theorem smallParameters {K b ρ : ℝ} (hK : 0 < K) (hρ : 0 < ρ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), normalExponent K b p.1 ρ p.2 < 0 := by
  have d : 0<dStep K := by unfold dStep radiusStep; positivity
  have q : 0<qStep K := by unfold qStep; positivity
  have q1 : qStep K < 1 := inv_lt_one_of_one_lt₀ (by linarith : 1<1+dStep K)
  have neg := Real.log_neg q q1
  have cont : Continuous (fun p : ℝ × ℝ => normalExponent K b p.1 ρ p.2) := by
    unfold normalExponent; fun_prop
  exact cont.continuousAt.eventually_lt continuousAt_const (by
    simp only [normalExponent, mul_zero, zero_mul, zero_div, add_zero, zero_add,
        zero_pow (by decide : 2≠0)]
    exact mul_neg_of_pos_of_neg (by positivity) neg)

theorem exponentialNormalMatch {K b δ ρ η σ : ℝ} (hK : 1 + |σ| ≤ K) (hb : 0 < b)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hη : 0 ≤ η) (hneg : normalExponent K b δ ρ η < 0) :
    ∃ γ : ℝ, 0<γ ∧ ∀ᶠ R : ℝ in atTop, ∀ c : Fin (⌊δ*R⌋₊+1) → ℂ,
      let k := 2*b*R
      (∫ x in Ioi (0:ℝ), Real.exp (-R*(x+b)^2)*‖lagResidual c σ (k*η) ⌊ρ*R⌋₊ (k*x)‖^2) ≤
        (Real.exp (-γ*R))^2 * ∫ x in Ioc η (η+window ⌊δ*R⌋₊/k),
          Real.exp (-R*(x+b)^2)*‖packet c (k*(x-η))‖^2 := by
  let E := normalExponent K b δ ρ η
  let γ := -E/4
  have hγ : 0<γ := by unfold γ E; linarith
  have hk : 0<K := by linarith [abs_nonneg σ]
  have ht := normalRateLimit hk hb hδ hρ.le hη
  have ht' := ht.eventually (gt_mem_nhds (show E < -2*γ by dsimp [γ,E]; linarith))
  refine ⟨γ,hγ,?_⟩
  filter_upwards [ht', eventually_gt_atTop (0:ℝ)] with R hRsmall hR
  intro c
  let n := ⌊δ*R⌋₊
  let N := ⌊ρ*R⌋₊
  let Y := 2*b*R*η
  let e := 2*R*b*η + R*(η+window n/(2*b*R))^2
  have hsmall := (div_lt_iff₀ hR).mp hRsmall
  change Real.log (tailC K n N Y)+2*R*b*η+R*(_)^2-Real.log (3/4) < -2*γ*R at hsmall
  have hlog : Real.log (tailC K n N Y) ≤ (-2*γ*R) + (-e) + Real.log (3/4) := by dsimp [e]; linarith
  have d : 0 < radiusStep K := by unfold radiusStep; positivity
  have q : 0 < (1+radiusStep K)⁻¹ := by positivity
  have q' : (1+radiusStep K)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have den : 0 < 1-((1+radiusStep K)⁻¹)^2 := by
    nlinarith [mul_pos (sub_pos.mpr q') (add_pos q zero_lt_one)]
  have pos : 0 < tailC K n N Y := by unfold tailC; positivity
  have ex := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log pos,Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<3/4)] at ex
  apply oneSidedRelative c N hR hb hη hK
  have hpow : (Real.exp (-γ*R))^2 = Real.exp (-2*γ*R) := by rw [sq,←Real.exp_add]; congr 1; ring
  rw [hpow]
  have eq : Real.exp (-R*b^2-2*R*b*η-R*(η+window
      n/(2*b*R))^2) = Real.exp (-R*b^2)*Real.exp (-e) := by
    rw [←Real.exp_add]; congr 1; dsimp [e]; ring
  change Real.exp (-R*b^2)*tailC K n N Y ≤ Real.exp (-2*γ*R)*(Real.exp (-R*b^2-2*R*b*η-R*(η+window
      n/(2*b*R))^2)*(3/4))
  rw [eq]
  nlinarith only [mul_nonneg (Real.exp_pos (-R*b^2)).le (sub_nonneg.mpr ex)]

end U22P
