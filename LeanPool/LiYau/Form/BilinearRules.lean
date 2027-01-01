/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Bilinear

/-! # Bilinear identities and recovery of the original energy -/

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


variable {f g v : X → ℝ}

theorem localBilin_mass {u w : F} (a : ⇑(D.j u) =ᵐ[μ] f) (b : ⇑(D.j w) =ᵐ[μ] g) :
    Integrable (h.localBilin d f g) μ ∧ ∫ x, h.localBilin d f g x ∂μ = D.energy u w := by
  obtain ⟨i,p⟩ := h.localGamma_energy d a
  obtain ⟨j,q⟩ := h.localGamma_energy d b
  obtain ⟨k,r⟩ := h.localGamma_energy d (rep_add a b)
  rw [funext (h.localBilin_eq d (.of_global a) (.of_global b))]
  refine ⟨((k.sub i).sub j).div_const _,?_⟩
  erw [integral_div,integral_sub (k.sub i) j,integral_sub k i,← r,← p,← q]
  rw [map_add D.energy]
  change ((D.energy u (u+w) + D.energy w (u+w)) - _ - _) / 2 = _
  rw [map_add,map_add,h.symm w u]
  ring

theorem localGamma_para (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ g) :
    ∀ᵐ x ∂μ, h.localGamma d (f+g) x + h.localGamma d (f-g) x =
      2*h.localGamma d f x + 2*h.localGamma d g x := by
  have t := h.localGamma_quad d hf hg (-1)
  simp only [Measure.restrict_univ,neg_one_mul,← sub_eq_add_neg] at t
  filter_upwards [t] with x hx
  change h.localGamma d (fun y => f y + g y) x + h.localGamma d (fun y => f y - g y) x = _
  linarith

theorem localBilin_add (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ g)
    (hv : D.LocalDomain univ v) :
    ∀ᵐ x ∂μ, h.localBilin d f (g+v) x = h.localBilin d f g x + h.localBilin d f v x := by
  have a : D.LocalDomain univ (f+g) := by simpa [Pi.add_def] using hf.linear hg 1 1
  have b : D.LocalDomain univ (f-v) := by
    simpa [Pi.add_def,Pi.neg_def,sub_eq_add_neg] using hf.linear hv 1 (-1)
  have c : D.LocalDomain univ (g+v) := by simpa [Pi.add_def] using hg.linear hv 1 1
  filter_upwards [h.localGamma_para d a hv,h.localGamma_para d b hg,
    h.localGamma_para d hf c,h.localGamma_para d hf hv] with x A B C E
  rw [show f-v+g = f+g-v by abel,show f-v-g = f-(g+v) by abel] at B
  rw [add_assoc f g v] at A
  rw [h.localBilin_eq d hf c,h.localBilin_eq d hf hg,h.localBilin_eq d hf hv]
  simp only [Pi.add_def] at *
  linarith

theorem localBilin_smul (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ g) (a : ℝ) :
    ∀ᵐ x ∂μ, h.localBilin d f (fun y => a*g y) x = a * h.localBilin d f g x := by
  obtain ⟨i,j⟩ := h.localGamma_smul d hg a
  have t := h.localGamma_quad d hf hg a
  rw [Measure.restrict_univ] at j t
  filter_upwards [j,t] with x hx he
  rw [h.localBilin_eq d hf i,h.localBilin_eq d hf hg,hx,he]
  ring

theorem localBilin_self (hf : D.LocalDomain univ f) :
    h.localBilin d f f =ᵐ[μ] h.localGamma d f := by
  have t := (h.localGamma_smul d hf 2).2
  rw [Measure.restrict_univ] at t
  filter_upwards [t] with x hx
  rw [h.localBilin_eq d hf hf,show (fun y => f y + f y) = (fun y => 2*f y) by
    ext; rw [two_mul],hx]
  ring

end
end LiYau.FormData.IsDirichlet
