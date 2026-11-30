/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.BoundedScalarClock
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Positive changes of time for one actual orbit

Source: `Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 236–249, `dt₀ = h_T dt`.
This separates the scalar clock and trajectory calculus from parameter smoothness.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Hilbert16

/-- The actual integral clock and its inverse preserve the oriented orbit on J.
Source: G06A_PositiveTimeChange, proof steps 1–5. This is a predicate on explicit
maps, with no existence assertion. The ordinary inverse derivative refers to the
C¹ extension supplied by the bounded scalar clock construction. -/
structure PositiveOrbitClock {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (J : Set ℝ) (V : E → E) (h : E → ℝ) (m M : ℝ)
    (eta : ℝ → E) (psi : ℝ → ℝ) : Prop where
  primitive_zero : (∫ u in (0 : ℝ)..0, (h (eta u))⁻¹) = 0
  inverse_zero : psi 0 = 0
  inverse_smooth : ContDiff ℝ 1 psi
  primitive_strictMono : StrictMonoOn (fun s ↦ ∫ u in (0 : ℝ)..s, (h (eta u))⁻¹) J
  primitive_bij : BijOn (fun s ↦ ∫ u in (0 : ℝ)..s, (h (eta u))⁻¹) J J
  inverse_strictMono : StrictMonoOn psi J
  inverse_bij : BijOn psi J J
  left_inv : ∀ s ∈ J, psi (∫ u in (0 : ℝ)..s, (h (eta u))⁻¹) = s
  right_inv : ∀ t ∈ J, (∫ u in (0 : ℝ)..psi t, (h (eta u))⁻¹) = t
  primitive_deriv : ∀ s ∈ J,
    HasDerivWithinAt (fun s ↦ ∫ u in (0 : ℝ)..s, (h (eta u))⁻¹) (h (eta s))⁻¹ J s
  inverse_deriv : ∀ t ∈ J, HasDerivAt psi (h (eta (psi t))) t
  primitive_bounds : ∀ s₁ ∈ J, ∀ s₂ ∈ J,
    |s₂ - s₁| / M ≤ |(∫ u in (0 : ℝ)..s₂, (h (eta u))⁻¹) -
      (∫ u in (0 : ℝ)..s₁, (h (eta u))⁻¹)| ∧
    |(∫ u in (0 : ℝ)..s₂, (h (eta u))⁻¹) -
      (∫ u in (0 : ℝ)..s₁, (h (eta u))⁻¹)| ≤ |s₂ - s₁| / m
  inverse_bounds : ∀ t₁ ∈ J, ∀ t₂ ∈ J,
    m * |t₂ - t₁| ≤ |psi t₂ - psi t₁| ∧ |psi t₂ - psi t₁| ≤ M * |t₂ - t₁|
  orbit : IsIntegralCurveOn (eta ∘ psi) (fun _ z ↦ h z • V z) J
  maps : MapsTo (eta ∘ psi) J C
  initial : (eta ∘ psi) 0 = eta 0
  image : (eta ∘ psi) '' J = eta '' J
  anchor : ∀ s ∈ J, (eta ∘ psi) (∫ u in (0 : ℝ)..s, (h (eta u))⁻¹) = eta s
  roundtrip : ∀ t ∈ J, (∫ u in (0 : ℝ)..t, h (eta (psi u))) = psi t
  hits : ∀ S : Set E, BijOn (fun s ↦ ∫ u in (0 : ℝ)..s, (h (eta u))⁻¹)
    {s | s ∈ J ∧ eta s ∈ S} {t | t ∈ J ∧ eta (psi t) ∈ S}
  intervals : ∀ s₁ ∈ J, ∀ s₂ ∈ J,
    BijOn (fun s ↦ ∫ u in (0 : ℝ)..s, (h (eta u))⁻¹) (Icc s₁ s₂)
      (Icc (∫ u in (0 : ℝ)..s₁, (h (eta u))⁻¹)
        (∫ u in (0 : ℝ)..s₂, (h (eta u))⁻¹))
  ends : ∀ L : Filter ℝ,
    ((L = atTop ∧ Ici 0 ⊆ J) ∨ (L = atBot ∧ Iic 0 ⊆ J)) →
    Tendsto (fun s ↦ ∫ u in (0 : ℝ)..s, (h (eta u))⁻¹) L L ∧ Tendsto psi L L ∧
    ∀ (B : E → E) (z : E),
      (Tendsto (fun t ↦ B (eta (psi t))) L (𝓝 z) ↔ Tendsto (fun s ↦ B (eta s)) L (𝓝 z))

/-- A bounded positive speed change gives the actual reparametrized orbit.
Source: §2.3, lines 236–249; G06A proof steps 1–5.

Proof: Apply boundedScalarClock to the continuous density 1/h(eta), between
1/M and 1/m. Its inverse has derivative h(eta(psi)). The within-set chain rule
therefore gives the hV orbit. The inverse identities give its initial point,
image, and the bijection of hit-time sets. Monotonicity gives the bijection of
each closed subinterval, using the inverse for surjectivity. Apply the fundamental
theorem of calculus to the C¹ inverse on the segment between zero and t; its
derivative is h(eta(psi)) there, giving the exact round-trip integral. At each
available infinite end, compose limits with the direct and inverse clocks and
use their inverse identities eventually on J. This also works for discontinuous
observables, since no limit is passed through the observable itself. -/
theorem positiveTimeChangeOrbit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (J : Set ℝ) (hJ : J = univ ∨ J = Ici 0 ∨ J = Iic 0)
    (V : E → E) (h : E → ℝ) (hh : ContinuousOn h C)
    (m M : ℝ) (hm : 0 < m) (hbounds : ∀ z ∈ C, m ≤ h z ∧ h z ≤ M)
    (eta : ℝ → E) (heta : IsIntegralCurveOn eta (fun _ ↦ V) J)
    (hetaC : MapsTo eta J C) : ∃ psi, PositiveOrbitClock C J V h m M eta psi := by
  have hzero : (0 : ℝ) ∈ J := by rcases hJ with rfl | rfl | rfl <;> simp
  have hord : OrdConnected J := by rcases hJ with rfl | rfl | rfl <;> infer_instance
  have hp (s) (hs : s ∈ J) : 0 < h (eta s) := lt_of_lt_of_le hm (hbounds _ (hetaC hs)).1
  have hM : 0 < M := lt_of_lt_of_le (hp 0 hzero) (hbounds _ (hetaC hzero)).2
  have hw : ContinuousOn (fun s ↦ (h (eta s))⁻¹) J :=
    (hh.comp heta.continuousOn hetaC).inv₀ (fun s hs ↦ (hp s hs).ne')
  obtain ⟨hz, hc, hmono, hbij, hd, _, hb, _, _, _, _, _, _, _, _, _, _, htop, hbot,
    psi, hpz, hpc, hpm, _, hpb, _, _, _, _, hpd, hright, hleft, hbounds', hptop, hpbot⟩ :=
    boundedScalarClock J hJ (fun s ↦ (h (eta s))⁻¹) hw M⁻¹ m⁻¹ (inv_pos.mpr hM)
      (fun s hs ↦ ⟨(inv_le_inv₀ hM (hp s hs)).mpr (hbounds _ (hetaC hs)).2,
        (inv_le_inv₀ (hp s hs) hm).mpr (hbounds _ (hetaC hs)).1⟩)
  let theta : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, (h (eta u))⁻¹
  have hpd' (t) (ht : t ∈ J) : HasDerivAt psi (h (eta (psi t))) t := by
    simpa only [inv_inv] using hpd t ht
  have hx : IsIntegralCurveOn (eta ∘ psi) (fun _ z ↦ h z • V z) J := by
    intro t ht
    exact (heta (psi t) (hpb.mapsTo ht)).scomp t (hpd' t ht).hasDerivWithinAt hpb.mapsTo
  have hxC : MapsTo (eta ∘ psi) J C := hetaC.comp hpb.mapsTo
  have hanchor (s) (hs : s ∈ J) : eta (psi (theta s)) = eta s := by rw [hleft s hs]
  refine ⟨psi, hz, hpz, hpc, hmono, hbij, (hpm.strictMonoOn J), hpb, hleft, hright, hd,
    hpd', ?_, ?_, hx, hxC, ?_, ?_, hanchor, ?_, ?_, ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂
    simpa only [div_eq_mul_inv, mul_comm] using hb s₁ hs₁ s₂ hs₂
  · intro t₁ _ t₂ _
    simpa only [div_inv_eq_mul, mul_comm] using hbounds' t₁ t₂
  · simp only [Function.comp_apply, hpz]
  · rw [Set.image_comp, hpb.image_eq]
  · intro t ht
    have hseg : uIcc (0 : ℝ) t ⊆ J := hord.uIcc_subset hzero ht
    have hint : IntervalIntegrable (fun u ↦ h (eta (psi u))) MeasureTheory.volume 0 t :=
      ((hh.comp hx.continuousOn hxC).mono hseg).intervalIntegrable
    simpa only [hpz, sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hpd' s (hseg hs)) hint
  · intro S
    refine ⟨?_, hbij.injOn.mono (fun _ hs ↦ hs.1), ?_⟩
    · intro s hs
      exact ⟨hbij.mapsTo hs.1, by simpa only [hleft s hs.1] using hs.2⟩
    · intro t ht
      refine ⟨psi t, ⟨hpb.mapsTo ht.1, ht.2⟩, hright t ht.1⟩
  · intro s₁ hs₁ s₂ hs₂
    have hsub : Icc s₁ s₂ ⊆ J := hord.out hs₁ hs₂
    refine ⟨?_, hbij.injOn.mono hsub, ?_⟩
    · intro s hs
      exact ⟨hmono.monotoneOn hs₁ (hsub hs) hs.1,
        hmono.monotoneOn (hsub hs) hs₂ hs.2⟩
    · intro t ht
      have htJ : t ∈ J := hord.out (hbij.mapsTo hs₁) (hbij.mapsTo hs₂) ht
      refine ⟨psi t, ⟨?_, ?_⟩, hright t htJ⟩
      · simpa only [hleft s₁ hs₁] using hpm.monotone ht.1
      · simpa only [hleft s₂ hs₂] using hpm.monotone ht.2
  · intro L hL
    have hends : Tendsto theta L L ∧ Tendsto psi L L ∧ ∀ᶠ s in L, s ∈ J := by
      rcases hL with ⟨rfl, hJ'⟩ | ⟨rfl, hJ'⟩
      · exact ⟨htop hJ', hptop, (eventually_ge_atTop 0).mono hJ'⟩
      · exact ⟨hbot hJ', hpbot, (eventually_le_atBot 0).mono hJ'⟩
    refine ⟨hends.1, hends.2.1, ?_⟩
    intro B z
    constructor
    · intro hlim
      have heq : (fun s ↦ B (eta (psi (theta s)))) =ᶠ[L] (fun s ↦ B (eta s)) :=
        hends.2.2.mono (fun s hs ↦ congrArg B (hanchor s hs))
      exact (hlim.comp hends.1).congr' heq
    · intro hlim
      exact hlim.comp hends.2.1

end Hilbert16
