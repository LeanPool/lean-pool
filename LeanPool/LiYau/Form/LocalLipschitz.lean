/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GammaAbsolute

/-! # Lipschitz composition on a patch of bounded values -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

open scoped NNReal
variable {u : F} {f : X → ℝ} {M : ℝ} {k : ℝ≥0} {φ : ℝ → ℝ} {V : Set X}

theorem formGamma_lipschitz (l : LipschitzWith k φ) (p : 0 < (k : ℝ))
    (b : ∀ᵐ x ∂μ, |D.j u x| ≤ M) :
    ∃ w : F, (∀ᵐ x ∂μ, D.j w x = φ (D.j u x) - φ 0) ∧
      ∀ᵐ x ∂μ, h.formGamma d w x ≤ (k:ℝ)^2 * h.formGamma d u x := by
  let ψ := fun x => (φ x - φ 0) / (k:ℝ)
  have z : ψ 0 = 0 := by simp [ψ]
  have r : LipschitzWith 1 ψ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [ψ,Real.dist_eq,NNReal.coe_one,one_mul,← sub_div,sub_sub_sub_cancel_right,
      abs_div,abs_of_pos p,div_le_iff₀ p]
    simpa [Real.dist_eq,mul_comm] using l.dist_le_mul x y
  obtain ⟨v,e,_⟩ := h.normal_contraction ψ z r u
  refine ⟨(k:ℝ) • v,?_,?_⟩
  · filter_upwards [rep_smul e (k:ℝ)] with x he
    rw [he,Function.comp_apply]
    unfold ψ
    field_simp
  filter_upwards [h.formGamma_smul d v (k:ℝ),h.formGamma_contraction d r z b e] with x hx he
  rw [hx]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

theorem localGamma_lipschitz {S : Set ℝ} (o : IsOpen V) (hf : D.LocalDomain V f)
    (b : ∀ x ∈ V, |f x| ≤ M) (l : LipschitzOnWith k φ S) (p : 0 < (k : ℝ))
    (i : MapsTo f V S) :
    D.LocalDomain V (φ ∘ f) ∧ ∀ᵐ x ∂μ.restrict V,
      h.localGamma d (φ ∘ f) x ≤ (k:ℝ)^2 * h.localGamma d f x := by
  obtain ⟨g,lg,eg⟩ := l.extend_real
  have t (x : X) (hx : x ∈ V) : ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ a w : F,
      (∀ᵐ y ∂μ, y ∈ U → D.j a y = f y) ∧
      (∀ᵐ y ∂μ, y ∈ U → D.j w y = (φ ∘ f) y + -g 0) ∧
      ∀ᵐ y ∂μ, h.formGamma d w y ≤ (k:ℝ)^2 * h.formGamma d a y := by
    obtain ⟨W,j,m,v,e⟩ := hf x hx
    obtain ⟨a,r,_⟩ := h.bounded_clip v ((abs_nonneg _).trans (b x hx))
    obtain ⟨w,hw,q⟩ := h.formGamma_lipschitz d lg p (r.mono fun _ hy => hy.1)
    have z : ∀ᵐ y ∂μ, y ∈ W ∩ V → D.j a y = f y := by
      filter_upwards [r,e] with y hy he hn
      exact (hy.2 (by rw [he hn.1]; exact b y hn.2)).trans (he hn.1)
    refine ⟨W ∩ V,j.inter o,⟨m,hx⟩,a,w,z,?_,q⟩
    filter_upwards [hw,z] with y hy he hn
    rw [hy,he hn,Function.comp_apply,eg (i hn.2),sub_eq_add_neg]
  constructor
  · have a : D.LocalDomain V (fun y => (φ ∘ f) y + -g 0) := by
      intro x hx
      obtain ⟨U,op,m,_,w,_,e,_⟩ := t x hx
      exact ⟨U,op,m,w,e⟩
    simpa [Function.comp_def] using a.linear (h.local_const V (g 0)) 1 1
  apply patch_ae
  intro x hx
  obtain ⟨U,op,m,a,w,e,q,z⟩ := t x hx
  refine ⟨U,op,m,?_⟩
  filter_upwards [h.localGamma_rep d op e,h.localGamma_patch d op q,ae_restrict_of_ae z]
    with y he hq hz
  rwa [he,hq]

end
end LiYau.FormData.IsDirichlet
