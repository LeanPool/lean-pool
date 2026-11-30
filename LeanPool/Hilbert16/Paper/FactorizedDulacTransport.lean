/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Paper.ScalarSmoothStrip
public import Mathlib.Topology.Order.Compact

/-!
# Transporting an assembled Dulac expansion

Source: manuscript §2.4, lines 269–274; PROOF_ROUTE.md, Section 2, items 4–5.
This bridge uses only the scalar clause of regular_section_transport.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16
open RegularSectionTransport

/-- A raw weighted expansion is preserved by all supplied smooth oriented section maps.
Source: G09F proof step 5 and G09E scalar transport. Compactness bounds the continuous
exponent above. Smoothness on a parameter strip supplies ScalarC2On, without assuming
that the compact parameter set has interior. Package the given error in TransportData
and apply the scalar clause of G09E. On its positive domain the packaged corner agrees
with D, hence so do the composed maps and their derivatives. The domain, coefficient,
weighted bound and continuity conclusions are precisely those of WeightedTransport.
Empty parameter sets are allowed because compact images are bounded even when empty. -/
theorem factorized_dulac_scalar_transport {m : ℕ}
    (P : Set (Fin m → ℝ)) (hP : IsCompact P) (nu C : (Fin m → ℝ) → ℝ)
    (D : (Fin m → ℝ) → ℝ → ℝ) (t₀ nu_min eta K : ℝ)
    (hnu : ContinuousOn nu P) (hmin : 0 < nu_min)
    (hbound : ∀ p ∈ P, nu_min ≤ nu p) (heta_one : eta < 1)
    (heta_nu : eta < nu_min) :
    let expansion := fun (delta C : (Fin m → ℝ) → ℝ)
      (R : (Fin m → ℝ) → ℝ → ℝ) (a η K : ℝ) ↦
      0 < a ∧ 0 < η ∧ 0 < K ∧ ContinuousOn delta P ∧ ContinuousOn C P ∧
      (∀ p ∈ P, 0 < C p) ∧
      (∀ p ∈ P, DifferentiableOn ℝ (R p) (Ioo 0 a)) ∧
      ContinuousOn (fun z ↦ R z.1 z.2) (P ×ˢ Ioo 0 a) ∧
      ContinuousOn (fun z ↦ deriv (R z.1) z.2) (P ×ˢ Ioo 0 a) ∧
      (∃ e : (Fin m → ℝ) → ℝ → ℝ,
        (∀ p ∈ P, DifferentiableOn ℝ (e p) (Ioo 0 a)) ∧
        ContinuousOn (fun z ↦ e z.1 z.2) (P ×ˢ Ioo 0 a) ∧
        ContinuousOn (fun z ↦ deriv (e z.1) z.2) (P ×ˢ Ioo 0 a) ∧
        (∀ p ∈ P, ∀ t ∈ Ioo 0 a,
          R p t = delta p + C p * t ^ (nu p) * (1 + e p t)) ∧
        (∀ p ∈ P, ∀ t ∈ Ioo 0 a, |e p t| + t * |deriv (e p) t| ≤ K * t ^ η)) ∧
      (∀ p₀ ∈ P,
        Tendsto (fun z : (Fin m → ℝ) × (Fin m → ℝ) ↦ C z.1 / C z.2)
          (𝓝[P ×ˢ P] (p₀, p₀)) (𝓝 1))
    expansion (fun _ ↦ 0) C D t₀ eta K →
    ∀ (R : ℝ) (incoming outgoing : (Fin m → ℝ) → ℝ → ℝ), 0 < R →
        ContDiffOn ℝ ∞ (fun z ↦ incoming z.1 z.2) (P ×ˢ Ioo (-R) R) →
        ContDiffOn ℝ ∞ (fun z ↦ outgoing z.1 z.2) (P ×ˢ Ioo (-R) R) →
        (∀ p ∈ P, incoming p 0 = 0) →
        (∀ p ∈ P, 0 < deriv (incoming p) 0) →
        (∀ p ∈ P, 0 < deriv (outgoing p) 0) →
        ∃ t₁ K₁ : ℝ, t₁ ≤ t₀ ∧ t₁ < R ∧
          (∀ p ∈ P, ∀ t ∈ Ioo 0 t₁,
            incoming p t ∈ Ioo 0 t₀ ∧ D p (incoming p t) ∈ Ioo 0 R) ∧
          expansion (fun p ↦ outgoing p 0)
            (fun p ↦ deriv (outgoing p) 0 * C p * (deriv (incoming p) 0) ^ (nu p))
            (fun p t ↦ outgoing p (D p (incoming p t))) t₁ eta K₁ := by
  dsimp only
  intro hbase R incoming outgoing hR hin hout hzero hinpos houtpos
  rcases hbase with ⟨ht₀, heta, hK, _, hC, hCpos, _, _, _,
    ⟨e, heDiff, heCont, heDerivCont, heEq, heBound⟩, _⟩
  obtain ⟨nu_max, hmax⟩ := hP.bddAbove_image hnu
  let A : TransportData m :=
    { parameters := P
      parameters_compact := hP
      nu := nu
      coeff := C
      nu_continuous := hnu
      coeff_continuous := hC
      coeff_pos := hCpos
      nuMin := nu_min
      nuMax := nu_max
      nu_min_pos := hmin
      nu_bounds := fun p hp ↦ ⟨hbound p hp, hmax (mem_image_of_mem nu hp)⟩
      t₀ := t₀
      t₀_pos := ht₀
      eta := eta
      eta_pos := heta
      eta_lt_one := heta_one
      eta_lt_nu := heta_nu
      K := K
      K_nonneg := hK.le
      error := e
      error_differentiable := heDiff
      error_bound := heBound
      radius := R
      radius_pos := hR
      incoming := incoming
      outgoing := outgoing
      incoming_c2 := scalarC2On_of_contDiffOn P R incoming hin
      outgoing_c2 := scalarC2On_of_contDiffOn P R outgoing hout
      incoming_zero := hzero
      incoming_deriv_pos := hinpos
      outgoing_deriv_pos := houtpos }
  obtain ⟨B⟩ := regular_section_transport.2 m A
  have hcorner (p) (hp : p ∈ P) (t) (ht : t ∈ Ioo 0 t₀) :
      D p t = A.corner p t := by
    simpa only [TransportData.corner, A, zero_add] using heEq p hp t ht
  have heq (p) (hp : p ∈ P) :
      EqOn (fun t ↦ outgoing p (D p (incoming p t))) (A.transported p) (Ioo 0 B.t₁) := by
    intro t ht
    change outgoing p (D p (incoming p t)) = outgoing p (A.corner p (incoming p t))
    rw [hcorner p hp _ (B.domain_valid p hp t ht).1]
  have hderiv (p) (hp : p ∈ P) (t) (ht : t ∈ Ioo 0 B.t₁) :
      deriv (fun t ↦ outgoing p (D p (incoming p t))) t = deriv (A.transported p) t :=
    Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (heq p hp))
  obtain ⟨he₁, he₁', hmap, hmap'⟩ := B.continuity heCont heDerivCont
  refine ⟨B.t₁, B.K₁, B.t₁_le, B.t₁_lt, ?_, B.t₁_pos, heta, B.K₁_pos,
    B.delta_continuous, B.kappa_continuous, B.kappa_pos, ?_, ?_, ?_,
    ⟨B.error, B.error_differentiable, he₁, he₁', ?_, B.error_bound⟩,
    B.coefficient_ratio⟩
  · intro p hp t ht
    obtain ⟨hinput, houtput⟩ := B.domain_valid p hp t ht
    exact ⟨hinput, (hcorner p hp _ hinput).symm ▸ houtput⟩
  · intro p hp
    exact (B.map_differentiable p hp).congr (heq p hp)
  · exact hmap.congr (fun z hz ↦ heq z.1 hz.1 hz.2)
  · exact hmap'.congr (fun z hz ↦ hderiv z.1 hz.1 z.2 hz.2)
  · intro p hp t ht
    exact (heq p hp ht).trans (B.expansion p hp t ht)

end Hilbert16
