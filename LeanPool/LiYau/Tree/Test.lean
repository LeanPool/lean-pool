/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Radial
public import LeanPool.LiYau.Tree.BandBound

/-! # Testing harmonicity by a smooth weighted reciprocal -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}
open FormData.IsDirichlet
variable {F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)


open Band
variable {f χ : X → ℝ} {a b : F} {U : Set X} {ε δ : ℝ}


theorem test_energy (c : Continuous f) (n : ∀ x, 0 ≤ f x) (e : ⇑(D.j a) =ᵐ[μ] f)
    (l : ∀ v, D.Test U v → D.energy a v = 0)
    (q : Continuous χ) (k : HasCompactSupport χ) (s : tsupport χ ⊆ U)
    (j : ⇑(D.j b) =ᵐ[μ] χ) (α : ℝ) (p : 0 < ε) (r : 0 < δ) :
    ∃ B, Integrable B μ ∧ (∫ x, B x ∂μ) = 4 * D.energy b b ∧
      ∀ᵐ x ∂μ, δ * χ x ^ 2 * h.localGamma d (angle α ε δ ∘ f) x ≤ B x := by
  let V := fun x => χ x ^ 2 * test α ε δ (f x)
  have i (x) : f x ∈ Ioi (-ε) := (neg_lt_zero.mpr p).trans_le (n x)
  have g : D.LocalDomain univ f := .of_global e
  have y : D.LocalDomain univ χ := .of_global j
  have ct : Continuous (test α ε δ ∘ f) := continuous_iff_continuousAt.mpr fun x =>
    (test_deriv α ε δ (i x)).continuousAt.comp c.continuousAt
  have t := (h.localGamma_chain d isOpen_Ioi i (fun _ => test_deriv α ε δ)
    (testD_cont α ε δ r) c g).1
  obtain ⟨u,du⟩ := h.localBilin_square d g y q
  obtain ⟨v,dv⟩ := h.localBilin_product d g u t (q.pow 2) ct
  have w : tsupport V ⊆ tsupport χ := by
    apply closure_mono
    intro x hx z
    exact hx (by simp [V,z])
  have kv : HasCompactSupport V := k.of_isClosed_subset (isClosed_tsupport V) w
  obtain ⟨z,hz⟩ := h.compact_support_lift v ((q.pow 2).mul ct) kv (subset_univ _)
  change ⇑(D.j z) =ᵐ[μ] V at hz
  have m : D.Test U z := by
    refine ⟨tsupport V,kv,w.trans s,?_⟩
    filter_upwards [hz] with x hx h'
    exact hx.trans (image_eq_zero_of_notMem_tsupport h')
  obtain ⟨b₁,b₂⟩ := h.localBilin_mass d e hz
  obtain ⟨j₁,j₂⟩ := h.localGamma_energy d j
  refine ⟨fun x => h.localBilin d f V x + 4*h.localGamma d χ x,
    b₁.add (j₁.const_mul _),?_,?_⟩
  · dsimp only; rw [integral_add b₁ (j₁.const_mul _),integral_const_mul,b₂,l z m,zero_add,j₂]
  have z₁ := h.localBilin_chain d g g isOpen_Ioi i (fun _ => test_deriv α ε δ)
    (testD_cont α ε δ r) c
  have z₂ := (h.localGamma_chain d isOpen_Ioi i (fun _ => angle_deriv α ε δ)
    (angleD_cont α ε δ r) c g).2
  filter_upwards [du,dv,z₁,z₂,h.localBilin_self d g,h.localBilin_cs d f χ]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  have cs := h₆.trans_eq (mul_comm _ _)
  rw [h₁,h₃,h₅] at h₂
  refine (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ δ * χ x ^ 2)).trans ?_
  have G := estimate α ε δ r (χ x) (h.localGamma_nonneg d f x)
    (h.localGamma_nonneg d χ x) cs (u := f x)
  change h.localBilin d f V x = _ at h₂
  rw [h₂]
  simp only [Function.comp_apply] at *
  linarith

end Tree
end
end LiYau
