/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Multiplier
public import LeanPool.LiYau.Oscillation

/-! # Local logarithmic chain rule from the global chain inequalities -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal

namespace LiYau.FormData

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {G : EnergyStructure X}

private lemma global_log {f : X → ℝ} (hc : Continuous f) (hp : ∀ x, 0 < f x)
    (hf : G.Floc univ f) :
    ∀ᵐ x ∂G.μ, G.Γ (fun z => Real.log (f z)) x = (f x)⁻¹^2 * G.Γ f x := by
  obtain ⟨hl,hu⟩ := G.wc_chain Real.log (fun r => r⁻¹) (Ioi 0) f isOpen_Ioi hp
    (fun _ h => Real.hasDerivAt_log (ne_of_gt h))
    (continuousOn_id.inv₀ (fun _ h => ne_of_gt h)) hc hf
  have he := (G.wc_chain Real.exp Real.exp univ (fun z => Real.log (f z)) isOpen_univ
    (fun _ => mem_univ _) (fun r _ => Real.hasDerivAt_exp r) Real.continuous_exp.continuousOn
    (hc.log (fun z => (hp z).ne')) hl).2
  simp only [Real.exp_log (hp _)] at he
  filter_upwards [hu,he] with x h1 h2
  refine le_antisymm h1 ?_
  rw [inv_pow,inv_mul_eq_div,div_le_iff₀ (pow_pos (hp x) 2),mul_comm]
  exact h2

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData G.μ F} [BorelSpace X]

lemma Compatible.local_log (hc : Compatible G D) (hd : D.IsDirichlet)
    {V U : Set X} (hv : IsOpen V) (hu : IsOpen U)
    {χ : X → ℝ} {k : ℝ≥0} (hl : LipschitzWith k χ) (hs : tsupport χ ⊆ U)
    (hm : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (h1 : ∀ x ∈ V, χ x = 1)
    {u : X → ℝ} (hcu : ContinuousOn u U) (hp : ∀ x ∈ U, 0 < u x)
    {a : F} (ha : ⇑(D.j a) =ᵐ[G.μ.restrict U] u) :
    ∀ᵐ x ∂G.μ.restrict V, G.Γ (fun z => Real.log (u z)) x =
      (u x)⁻¹^2 * G.Γ (D.j a) x := by
  have hz (x : X) (h : x ∉ U) : χ x = 0 := by
    by_contra hn
    exact h (hs (subset_closure hn))
  obtain ⟨L,hL,_⟩ := hc.multiplier hd hl (M := 1)
    (fun x => by rw [abs_of_nonneg (hm x).1]; exact (hm x).2)
  have he : ⇑(D.j (L a)) =ᵐ[G.μ] (fun x => χ x * u x) := by
    filter_upwards [hL a,(ae_restrict_iff' hu.measurableSet).mp ha] with x hx hx'
    by_cases h : x ∈ U
    · rw [hx,hx' h]
    simp [hx,hz x h]
  have hcont : Continuous (fun x => χ x * u x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases h : x ∈ tsupport χ
    · exact hl.continuous.continuousAt.mul (hcu.continuousAt (hu.mem_nhds (hs h)))
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds h] with z h'
    have hz' : χ z = 0 := by
      by_contra hn
      exact h' (subset_closure hn)
    simp [hz']
  let g := fun x => χ x * u x + (1 - χ x)
  have hg : G.Floc univ g := by
    have hh := G.tk_lin 1 (-1) (G.lipschitz isOpen_univ
      (show LipschitzWith 0 (fun _ : X => (1:ℝ)) from LipschitzWith.const _).lipschitzOnWith).1
      (G.lipschitz isOpen_univ hl.lipschitzOnWith).1
    simpa [g,sub_eq_add_neg] using G.tk_lin 1 1 (hc.1 _ _ he).1 hh
  have hgp (x : X) : 0 < g x := by
    unfold g
    by_cases h : x ∈ U
    · by_cases h' : χ x = 0
      · simp [h']
      exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne (hm x).1 (Ne.symm h')) (hp x h))
        (sub_nonneg.mpr (hm x).2)
    simp [hz x h]
  have hgl := global_log (hcont.add (continuous_const.sub hl.continuous)) hgp hg
  have heq (x : X) (h : x ∈ V) : g x = u x := by simp [g,h1 x h]
  filter_upwards [ae_restrict_mem hv.measurableSet,ae_restrict_of_ae hgl,
    G.Γ_local (fun z => Real.log (u z)) (fun z => Real.log (g z)) V hv
      (fun z h => by rw [heq z h]),
    G.Γ_local g (fun z => χ z * u z) V hv (fun z h => by simp [heq z h,h1 z h]),
    ae_restrict_of_ae (G.Γ_congr _ _ he.symm),
    ae_restrict_of_ae (G.Γ_congr _ _ (hL a)),
    G.Γ_local (fun z => χ z * D.j a z) (D.j a) V hv (fun z h => by simp [h1 z h])]
    with x hx h2 h3 h4 h5 h6 h7
  change G.Γ (fun z => Real.log (g z)) x = (g x)⁻¹^2 * G.Γ g x at h2
  rw [h3,h2,heq x hx,h4,h5,h6,h7]

end LiYau.FormData
