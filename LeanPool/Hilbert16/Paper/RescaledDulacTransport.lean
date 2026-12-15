/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Paper.RescaledDulacPassage
public import LeanPool.Hilbert16.Paper.ScalarSmoothStrip

/-! # Transport of the rescaled Dulac exit to physical axis sections
Source: corrected manuscript draft Lemma 2.3 (published as Lemma 7.1) and PROOF_ROUTE.md §2 item
4. -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Hilbert16

/-- The physical exit expressed using the concrete normalized remainder.
Source: PROOF_ROUTE.md §2 item 4. On positive passage inputs the exit identity
in `RescaledDulacPassage` identifies this expression with the actual orbit endpoint. -/
def RescaledDulacPassage.physicalExit {m : ℕ}
    {A : (Fin m → ℝ) → (ℝ × ℝ) → ℝ} {P : Set (Fin m → ℝ)}
    {Ω : Set ((Fin m → ℝ) × (ℝ × ℝ))} {nuMin : ℝ}
    {N : AxisNormalization.Data A P Ω nuMin} {r eta : ℝ}
    (Q : RescaledDulacPassage A P Ω nuMin N r eta) (p : Fin m → ℝ) (t : ℝ) : ℝ :=
  N.uChart.inverse p (N.uChart.forward p r *
    (N.vChart.forward p t / N.vChart.forward p r) ^ A p (0, 0) *
      (1 + Q.error p (N.vChart.forward p t / N.vChart.forward p r)))

/-- Axis charts preserve the weighted expansion, including joint derivative continuity.
Source: PROOF_ROUTE.md §2 item 4; manuscript §2.4, lines 265–274.
Proof: take a strip radius smaller than r and both chart radii. On P the denominator
Psi(p,r) is positive. Division of the smooth incoming chart by this nonzero function
is smooth on the parameter strip, even when P has empty interior. The outgoing inverse
chart is smooth there too. Their derivatives at zero are respectively 1/Psi(p,r) and 1.
Use these functions, coefficient Phi(p,r), and the supplied normalized error to build
TransportData. Its exponent bounds and continuity are supplied, and its error bound
is exactly Q.error_bound. Apply the scalar clause of regular_section_transport.
The transported map is definitionally physicalExit, and the outgoing offset vanishes
by the inverse chart identity at zero. All differentiability, continuity, weighted
error and coefficient-ratio conclusions are fields of WeightedTransport. The chosen
strip radius also ensures the final input interval is strictly below r. -/
theorem rescaled_dulac_transport {m : ℕ}
    (A : (Fin m → ℝ) → (ℝ × ℝ) → ℝ) (P : Set (Fin m → ℝ)) (hP : IsCompact P)
    (Ω : Set ((Fin m → ℝ) × (ℝ × ℝ))) (nuMin nuMax : ℝ)
    (N : AxisNormalization.Data A P Ω nuMin)
    (hmin : 0 < nuMin)
    (hnu : ∀ p ∈ P, nuMin ≤ A p (0, 0) ∧ A p (0, 0) ≤ nuMax)
    (hcont : ContinuousOn (fun p ↦ A p (0, 0)) P)
    (r eta : ℝ) (hr : 0 < r) (hrin : r < N.inputRadius)
    (heta : 0 < eta) (heta_one : eta < 1) (heta_min : eta < nuMin)
    (hsections : ∀ p ∈ P, 0 < N.uChart.forward p r ∧ 0 < N.vChart.forward p r)
    (Q : RescaledDulacPassage A P Ω nuMin N r eta) :
    ∃ (t₀ K : ℝ) (C : (Fin m → ℝ) → ℝ),
      t₀ < r ∧ 0 < t₀ ∧ 0 < eta ∧ 0 < K ∧
      ContinuousOn (fun _ : Fin m → ℝ ↦ (0 : ℝ)) P ∧ ContinuousOn C P ∧
      (∀ p ∈ P, 0 < C p) ∧
      (∀ p ∈ P, DifferentiableOn ℝ (Q.physicalExit p) (Ioo 0 t₀)) ∧
      ContinuousOn (fun z ↦ Q.physicalExit z.1 z.2) (P ×ˢ Ioo 0 t₀) ∧
      ContinuousOn (fun z ↦ deriv (Q.physicalExit z.1) z.2) (P ×ˢ Ioo 0 t₀) ∧
      (∃ e : (Fin m → ℝ) → ℝ → ℝ,
        (∀ p ∈ P, DifferentiableOn ℝ (e p) (Ioo 0 t₀)) ∧
        ContinuousOn (fun z ↦ e z.1 z.2) (P ×ˢ Ioo 0 t₀) ∧
        ContinuousOn (fun z ↦ deriv (e z.1) z.2) (P ×ˢ Ioo 0 t₀) ∧
        (∀ p ∈ P, ∀ t ∈ Ioo 0 t₀,
          Q.physicalExit p t = 0 + C p * t ^ A p (0, 0) * (1 + e p t)) ∧
        (∀ p ∈ P, ∀ t ∈ Ioo 0 t₀,
          |e p t| + t * |deriv (e p) t| ≤ K * t ^ eta)) ∧
      (∀ p₀ ∈ P,
        Tendsto (fun z : (Fin m → ℝ) × (Fin m → ℝ) ↦ C z.1 / C z.2)
          (𝓝[P ×ˢ P] (p₀, p₀)) (𝓝 1)) := by
  let R := min r (min N.inputRadius N.outputRadius)
  have hR : 0 < R := lt_min hr (lt_min N.inputRadius_pos N.outputRadius_pos)
  have hRi : R ≤ N.inputRadius := (min_le_right _ _).trans (min_le_left _ _)
  have hRo : R ≤ N.outputRadius := (min_le_right _ _).trans (min_le_right _ _)
  have hsubi : Ioo (-R) R ⊆ Ioo (-N.inputRadius) N.inputRadius :=
    fun _ hx ↦ ⟨(neg_le_neg hRi).trans_lt hx.1, hx.2.trans_le hRi⟩
  have hsubo : Ioo (-R) R ⊆ Ioo (-N.outputRadius) N.outputRadius :=
    fun _ hx ↦ ⟨(neg_le_neg hRo).trans_lt hx.1, hx.2.trans_le hRo⟩
  have hrmem : r ∈ Ioo (-N.inputRadius) N.inputRadius :=
    ⟨(neg_neg_of_pos N.inputRadius_pos).trans hr, hrin⟩
  let V₀ := fun p ↦ N.vChart.forward p r
  have hVs : ContDiffOn ℝ ∞ V₀ P :=
    N.vChart.forward_smooth.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun p hp ↦ ⟨N.parameters_contains hp, hrmem⟩)
  have hUs : ContinuousOn (fun p ↦ N.uChart.forward p r) P :=
    (N.uChart.forward_smooth.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun p hp ↦ ⟨N.parameters_contains hp, hrmem⟩)).continuousOn
  let incoming := fun p t ↦ N.vChart.forward p t / V₀ p
  have hsub : P ×ˢ Ioo (-R) R ⊆ N.parameters ×ˢ Ioo (-N.inputRadius) N.inputRadius :=
    fun _ hz ↦ ⟨N.parameters_contains hz.1, hsubi hz.2⟩
  have hin : ContDiffOn ℝ ∞ (fun z ↦ incoming z.1 z.2) (P ×ˢ Ioo (-R) R) :=
    (N.vChart.forward_smooth.mono hsub).div
      (hVs.comp (s := P ×ˢ Ioo (-R) R) contDiffOn_fst (fun _ hz ↦ hz.1))
      (fun z hz ↦ (hsections z.1 hz.1).2.ne')
  have hout : ContDiffOn ℝ ∞ (fun z ↦ N.uChart.inverse z.1 z.2)
      (P ×ˢ Ioo (-R) R) :=
    N.uChart.inverse_smooth.mono (fun z hz ↦
      ⟨N.parameters_contains hz.1, hsubo hz.2⟩)
  have hind (p) (hp : p ∈ P) : deriv (incoming p) 0 = 1 / V₀ p := by
    rw [show incoming p = fun t ↦ N.vChart.forward p t / V₀ p from rfl,
      deriv_div_const, N.vChart.forward_deriv_zero p (N.parameters_contains hp)]
  let B : RegularSectionTransport.TransportData m := {
    parameters := P
    parameters_compact := hP
    nu := fun p ↦ A p (0, 0)
    coeff := fun p ↦ N.uChart.forward p r
    nu_continuous := hcont
    coeff_continuous := hUs
    coeff_pos := fun p hp ↦ (hsections p hp).1
    nuMin := nuMin
    nuMax := nuMax
    nu_min_pos := hmin
    nu_bounds := hnu
    t₀ := 1
    t₀_pos := zero_lt_one
    eta := eta
    eta_pos := heta
    eta_lt_one := heta_one
    eta_lt_nu := heta_min
    K := Q.K
    K_nonneg := Q.K_pos.le
    error := Q.error
    error_differentiable := Q.error_differentiable
    error_bound := Q.error_bound
    radius := R
    radius_pos := hR
    incoming := incoming
    outgoing := N.uChart.inverse
    incoming_c2 := RegularSectionTransport.scalarC2On_of_contDiffOn P R incoming hin
    outgoing_c2 := RegularSectionTransport.scalarC2On_of_contDiffOn P R _ hout
    incoming_zero := fun p hp ↦ by
      dsimp [incoming]
      rw [N.vChart.forward_zero p (N.parameters_contains hp), zero_div]
    incoming_deriv_pos := fun p hp ↦ by rw [hind p hp]; exact one_div_pos.mpr (hsections p hp).2
    outgoing_deriv_pos := fun p hp ↦ by
      rw [N.uChart.inverse_deriv_zero p (N.parameters_contains hp)]; exact zero_lt_one }
  obtain ⟨W⟩ := RegularSectionTransport.regular_section_transport.2 m B
  obtain ⟨hec, hedc, hmc, hmdc⟩ := W.continuity Q.error_continuous Q.error_deriv_continuous
  refine ⟨W.t₁, W.K₁, B.kappa, W.t₁_lt.trans_le (min_le_left _ _),
    W.t₁_pos, heta, W.K₁_pos, continuousOn_const, W.kappa_continuous,
    W.kappa_pos, W.map_differentiable, hmc, hmdc,
    ⟨W.error, W.error_differentiable, hec, hedc, ?_, W.error_bound⟩, W.coefficient_ratio⟩
  intro p hp t ht
  have h := W.expansion p hp t ht
  change Q.physicalExit p t = N.uChart.inverse p 0 +
    B.kappa p * t ^ A p (0, 0) * (1 + W.error p t) at h
  rwa [N.uChart.inverse_zero p (N.parameters_contains hp)] at h

end Hilbert16
