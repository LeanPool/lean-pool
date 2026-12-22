/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Dirichlet
public import LeanPool.LiYau.Interface

/-!
# Multiplication on the continuous core, Lemma `lem:Lipschitz-calculus`(b)

The compatibility conditions identify the abstract local domain and energy
density with the given form (Section 2, before and after `eq:Gamma-calculus`).
The product rule is applied only to bounded functions.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {G : EnergyStructure X}

/-- Identification of the two existing descriptions of the same form.
The last clause is zero extension of compactly supported local elements. -/
def Compatible (G : EnergyStructure X) (D : FormData G.μ F) : Prop :=
  (∀ a f, ⇑(D.j a) =ᵐ[G.μ] f → G.Floc univ f ∧ Integrable (G.Γ f) G.μ ∧
    D.energy a a = ∫ x, G.Γ f x ∂G.μ) ∧
  ∀ f, Continuous f → HasCompactSupport f → G.Floc univ f →
    ∃ a, ⇑(D.j a) =ᵐ[G.μ] f

variable {D : FormData G.μ F} {φ : X → ℝ} {M : ℝ} {k : ℝ≥0}

omit [MetricSpace X] in
lemma sq_L2 {μ : Measure X} (a : Lp ℝ 2 μ) {f : X → ℝ} (ha : ⇑a =ᵐ[μ] f) :
    Integrable (fun x => f x ^ 2) μ ∧ (∫ x, f x ^ 2 ∂μ) = ‖a‖^2 := by
  have he : (fun x => inner ℝ (a x) (a x)) =ᵐ[μ] (fun x => f x ^ 2) := by
    filter_upwards [ha] with x hx
    simp [hx]
  exact ⟨(L2.integrable_inner a a).congr he,
    (integral_congr_ae he.symm).trans
      ((L2.inner_def a a).symm.trans (real_inner_self_eq_norm_sq a))⟩

lemma product_L2 (hm : ∀ x, |φ x| ≤ M) {a b : F}
    (hb : ∀ᵐ x ∂G.μ, D.j b x = φ x * D.j a x) :
    ‖D.j b‖^2 ≤ M^2 * ‖D.j a‖^2 := by
  obtain ⟨hi,he⟩ := sq_L2 (D.j b) EventuallyEq.rfl
  obtain ⟨hi',he'⟩ := sq_L2 (D.j a) EventuallyEq.rfl
  rw [← he,← he',← integral_const_mul]
  apply integral_mono_ae hi (hi'.const_mul _)
  filter_upwards [hb] with x hx
  rw [hx,mul_pow,← sq_abs (φ x)]
  gcongr
  exact hm x

lemma graph_product_bound (hd : D.IsDirichlet) (hm : ∀ x, |φ x| ≤ M) {a b : F}
    (hb : ∀ᵐ x ∂G.μ, D.j b x = φ x * D.j a x)
    (he : D.energy b b ≤ 2 * M ^ 2 * D.energy a a + 2 * (k : ℝ) ^ 2 * ‖D.j a‖ ^ 2) :
    ‖b‖ ≤ Real.sqrt (2 * M ^ 2 + 2 * (k : ℝ) ^ 2) * ‖a‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),hd.graph,hd.graph]
  nlinarith only [product_L2 hm hb,he,mul_nonneg (sq_nonneg M) (sq_nonneg ‖D.j a‖),
    mul_nonneg (sq_nonneg (k:ℝ)) (hd.nonneg a)]

lemma Compatible.core_energy (hc : Compatible G D) (hl : LipschitzWith k φ)
    (hm : ∀ x, |φ x| ≤ M) {a b : F} {f : X → ℝ} (hf : ∃ B, ∀ x, |f x| ≤ B)
    (ha : ⇑(D.j a) =ᵐ[G.μ] f) (hb : ⇑(D.j b) =ᵐ[G.μ] (fun x => φ x * f x)) :
    D.energy b b ≤ 2*M^2*D.energy a a + 2*(k:ℝ)^2*‖D.j a‖^2 := by
  obtain ⟨hφ,hk⟩ := G.lipschitz isOpen_univ hl.lipschitzOnWith
  rw [Measure.restrict_univ] at hk
  obtain ⟨hfa,hi,he⟩ := hc.1 a _ ha
  obtain ⟨_,hi',he'⟩ := hc.1 b _ hb
  obtain ⟨hf2,hf2'⟩ := sq_L2 _ ha
  rw [he,he',← hf2',← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul _) (hf2.const_mul _)]
  apply integral_mono_ae hi' ((hi.const_mul _).add (hf2.const_mul _))
  filter_upwards [hk,(G.wc_mul φ f hφ hfa ⟨M,hm⟩ hf).2] with x hx hp
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hm x) 2)
    (G.Γ_nonneg f x)
  rw [sq_abs] at h1
  have h2 := mul_le_mul_of_nonneg_left hx (sq_nonneg (f x))
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hp 2
  rw [Real.sq_sqrt (G.Γ_nonneg _ _)] at h3
  have h4 := sq_nonneg (|φ x| * Real.sqrt (G.Γ f x) - |f x| * Real.sqrt (G.Γ φ x))
  have h5 : G.Γ (fun z => φ z * f z) x ≤
      2*(|φ x| * Real.sqrt (G.Γ f x))^2 + 2*(|f x| * Real.sqrt (G.Γ φ x))^2 := by
    linarith only [h3,h4]
  simp only [mul_pow,sq_abs,Real.sq_sqrt (G.Γ_nonneg _ _)] at h5
  dsimp only [Pi.add_apply]
  linarith only [h1,h2,h5]

lemma Compatible.core_product (hc : Compatible G D) (hl : LipschitzWith k φ)
    (hm : ∀ x, |φ x| ≤ M) {a : F} {f : X → ℝ} (h : Continuous f)
    (hs : HasCompactSupport f) (ha : ⇑(D.j a) =ᵐ[G.μ] f) :
    ∃ b : F, ⇑(D.j b) =ᵐ[G.μ] (fun x => φ x * f x) := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous h
  exact hc.2 _ (hl.continuous.mul h) hs.mul_left
    (G.wc_mul φ f (G.lipschitz isOpen_univ hl.lipschitzOnWith).1
      (hc.1 a _ ha).1 ⟨M,hm⟩ ⟨B,fun x => by simpa using hB x⟩).1

end LiYau.FormData
