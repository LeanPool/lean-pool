/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Planetary.Averaging.Finite

/-!
# Rectangular averaging: the finite iteration over a complex base set

`aniso_avg` is the finite averaging iteration of `KAM.Planetary.nfb` over the complex base set
`Dc` (a closed polydisc of radii `r_j - r_*` about an arbitrary complex centre), with the
quadratic first-step bound of `stepP:p11:aa-quad`. Both averaging paths use the same schedule
over a complex base set.
-/

@[expose] public noncomputable section

open Set Metric MeasureTheory Real

namespace KAM.Planetary

open KAM.Weighted KAM.Canonical KAM.NormalForm

variable {a b : ℕ}

/-- Joint witnesses of the finite iteration over `Dc`: all clauses of `nfb`, with the quadratic
bound of `g - f̂₀` of `stepP:p11:aa-quad`. -/
theorem p11_nfb_core {Dc : Set (Fin (a + b) → ℂ)} {r sbar s K α₁ α₂ E : ℝ}
    {h : (Fin (a + b) → ℂ) → ℂ} {f : CHam (a + b)}
    (H : P11AvgHyp Dc r sbar s K α₁ α₂ E h f) :
    ∃ (Ψ : CPhase (a + b) → CPhase (a + b)) (g : (Fin (a + b) → ℂ) → ℂ) (fs : CHam (a + b)),
      let V := Dom (a + b) Dc (r / 2) (sbar + s / 6)
      DifferentiableOn ℂ Ψ V ∧ Set.InjOn Ψ V ∧
      MapsTo Ψ V (Dom (a + b) Dc r (sbar + s)) ∧
      (∀ z ∈ V, ∀ u v, symplFormC (fderiv ℂ Ψ z u) (fderiv ℂ Ψ z v) = symplFormC u v) ∧
      (∀ z ∈ V, ∀ k : Fin (a + b) → ℤ,
        Ψ (z + ((fun i => (k i : ℂ)), 0)) = Ψ z + ((fun i => (k i : ℂ)), 0)) ∧
      (∀ x : Phase (a + b), KAM.realInclusion₂ (a + b) x ∈ V →
        Ψ (KAM.realInclusion₂ (a + b) x) ∈ range (KAM.realInclusion₂ (a + b))) ∧
      DifferentiableOn ℂ g (polyNbhd Dc (r / 2)) ∧
      RealOn V (fun z => g z.2) ∧ RealOn V fs ∧
      (∀ z ∈ V, h (Ψ z).2 + f (Ψ z) = h z.2 + g z.2 + fs z) ∧
      WBound Dc (r / 2) (sbar + s / 6)
        (fun z : CPhase (a + b) => g z.2 - coeff f z.2 0) (E / (2 * π * K * s)) ∧
      WBound Dc (r / 2) (sbar + s / 6)
        (fun z : CPhase (a + b) => g z.2 - coeff f z.2 0) (128 * E ^ 2 / (2 * π * α₂ * r * s)) ∧
      InClass Dc (r / 2) (sbar + s / 6) fs ∧
      WBound Dc (r / 2) (sbar + s / 6) fs (exp (-(2 * π * K * s) / 6) * E) ∧
      ∀ z ∈ V,
        (2 * π * α₁) * s * ‖firstBlock (b := b) ((Ψ z).2 - z.2)‖ ≤ 3 * E ∧
        (2 * π * α₂) * s * ‖lastBlock (a := a) ((Ψ z).2 - z.2)‖ ≤ 3 * E ∧
        (2 * π * α₂) * r * ‖(Ψ z).1 - z.1‖ ≤ 9 * E := by
  obtain ⟨c, ε, m, hS, hr, hs, hR, hSS, hε, ⟨hsum, hsumq⟩, hd1, hd2, hd3⟩ :=
    p11_goodSched_of_avg H
  have hπ := Real.pi_pos
  have hK := H.K_pos
  have hs0 := H.s_pos
  have hE := H.E_nonneg
  have hα₂ := H.α₂_pos
  have hr0 := H.r_pos
  have hsc : ∀ i ≤ m, StepConc Dc c K α₁ α₂ h f ε i := fun i hi =>
    step_conc hS hi fun j hj => inv_all hS (m + 1) le_rfl j (by omega)
  have hVsub : Dom (a + b) Dc (r / 2) (sbar + s / 6) ⊆ Sched.U Dc c (m + 1) :=
    Dom_mono hR hSS
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := finite_struct hS hsc
  have hid := finite_ident hS hsc
  have hdisp := finite_disp_scaled hS hsc hr0 hs0 hd1 hd2 hd3
  obtain ⟨t1, t2⟩ := gen_tail hS
  have hcls := (hsc m le_rfl).cls
  refine ⟨c.Ψ Dc K h f m, c.gI Dc K h f m, c.F Dc K h f (m + 1), ?_⟩
  refine ⟨s1.mono hVsub, s2.mono hVsub, ?_, fun z hz => s4 z (hVsub hz), fun z hz k =>
    s5 k z (hVsub hz), fun x hx => s6 x (hVsub hx), ?_, fun x hx => gI_real hS hsc x (hVsub hx),
    fun x hx => (hsc m le_rfl).real_F x (hVsub hx), fun z hz => ?_, ?_, ?_, ?_, ?_,
    fun z hz => ?_⟩
  · rw [hr, hs] at s3; exact s3.mono_left hVsub
  · exact (gI_differentiable hS).mono (polyNbhd_mono hR)
  · rw [hid z (hVsub hz), G_eq_gI hS z (hVsub hz)]
  · exact t2.mono hR hSS hsum
  · exact t2.mono hR hSS hsumq
  · exact ⟨hcls.differentiableOn.mono (Dom_mono hR hSS),
      fun j z hz => hcls.periodic j z (Dom_mono hR hSS hz)⟩
  · exact (hsc m le_rfl).bound.mono hR hSS hε
  · exact hdisp z (hVsub hz)

end KAM.Planetary

end
