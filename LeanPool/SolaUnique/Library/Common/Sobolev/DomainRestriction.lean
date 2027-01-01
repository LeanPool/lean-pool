/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs

/-!
# Restriction to open subsets
-/

public section

namespace PLaplace

section

open MeasureTheory
open Filter

/-- Restriction `Lᴾ(μ) → Lᴾ(μ|_s)`, with the target measure given up to equality. -/
theorem exists_Lp_restrict {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {P : ENNReal} [Fact (1 ≤ P)] {μ ν : Measure α} (s : Set α)
    (h : μ.restrict s = ν) : ∃ L : Lp F P μ →L[ℝ] Lp F P ν, ∀ f, ⇑(L f) =ᵐ[ν] f := by
  subst h
  exact ⟨LpToLpRestrictCLM α F ℝ μ P s, fun f => LpToLpRestrictCLM_coeFn ℝ s f⟩

/-- A weak gradient on `U` restricts to a weak gradient on an open `V ⊆ U`, up to a.e.
modification on `V`. -/
theorem hasWeakGradient_restrict {n : ℕ} {U V : TopologicalSpace.Opens (Fin n → ℝ)}
    (hVU : (V : Set (Fin n → ℝ)) ⊆ U) {u u₀ : (Fin n → ℝ) → ℝ}
    {G G₀ : (Fin n → ℝ) → (Fin n → ℝ)} (h : HasWeakGradient U u₀ G₀)
    (hu : u =ᵐ[volume.restrict (V : Set (Fin n → ℝ))] u₀)
    (hG : ∀ᵐ x ∂volume.restrict (V : Set (Fin n → ℝ)), ∀ i, G x i = G₀ x i) :
    HasWeakGradient V u G := by
  intro i φ hφ hc hs
  obtain ⟨h1, h2, h3⟩ := h i φ hφ hc (hs.trans hVU)
  have e1 : (fun x => u x * fderiv ℝ φ x (Pi.single i 1))
      =ᵐ[volume.restrict (V : Set (Fin n → ℝ))]
      fun x => u₀ x * fderiv ℝ φ x (Pi.single i 1) := by
    filter_upwards [hu] with x hx
    rw [hx]
  have e2 : (fun x => G x i * φ x) =ᵐ[volume.restrict (V : Set (Fin n → ℝ))]
      fun x => G₀ x i * φ x := by
    filter_upwards [hG] with x hx
    rw [hx i]
  have z1 : ∀ x, x ∉ (V : Set (Fin n → ℝ)) → u₀ x * fderiv ℝ φ x (Pi.single i 1) = 0 := by
    intro x hx
    have : x ∉ tsupport (fderiv ℝ φ) := fun h' => hx (hs (tsupport_fderiv_subset ℝ h'))
    simp [image_eq_zero_of_notMem_tsupport this]
  have z2 : ∀ x, x ∉ (V : Set (Fin n → ℝ)) → G₀ x i * φ x = 0 := by
    intro x hx
    have : x ∉ tsupport φ := fun h' => hx (hs h')
    simp [image_eq_zero_of_notMem_tsupport this]
  have z1' : ∀ x, x ∉ (U : Set (Fin n → ℝ)) → u₀ x * fderiv ℝ φ x (Pi.single i 1) = 0 :=
    fun x hx => z1 x fun h' => hx (hVU h')
  have z2' : ∀ x, x ∉ (U : Set (Fin n → ℝ)) → G₀ x i * φ x = 0 :=
    fun x hx => z2 x fun h' => hx (hVU h')
  refine ⟨Integrable.congr (IntegrableOn.mono_set h1 hVU) e1.symm,
    Integrable.congr (IntegrableOn.mono_set h2 hVU) e2.symm, ?_⟩
  rw [integral_congr_ae e1, integral_congr_ae e2,
    setIntegral_eq_integral_of_forall_compl_eq_zero z1,
    setIntegral_eq_integral_of_forall_compl_eq_zero z2,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero z1',
    ← setIntegral_eq_integral_of_forall_compl_eq_zero z2', h3]

/-- Restriction `W^{1,r}(U) → W^{1,r}(V)` for open `V ⊆ U`. -/
theorem exists_sobolev_restrict {n : ℕ} {U V : TopologicalSpace.Opens (Fin n → ℝ)}
    (hVU : (V : Set (Fin n → ℝ)) ⊆ U) (r : ℝ) [Fact (1 ≤ r)] :
    ∃ ρ : SobolevSpace U r →L[ℝ] SobolevSpace V r,
      ∀ w, (ρ w).value =ᵐ[volume.restrict (V : Set (Fin n → ℝ))] w.value := by
  have hμ : (volume.restrict (U : Set (Fin n → ℝ))).restrict (V : Set (Fin n → ℝ)) =
      volume.restrict (V : Set (Fin n → ℝ)) := by
    rw [Measure.restrict_restrict V.isOpen.measurableSet, Set.inter_eq_left.2 hVU]
  obtain ⟨L₁, hL₁⟩ := exists_Lp_restrict (F := ℝ) (P := ENNReal.ofReal r) _ hμ
  obtain ⟨L₂, hL₂⟩ :=
    exists_Lp_restrict (F := EuclideanSpace ℝ (Fin n)) (P := ENNReal.ofReal r) _ hμ
  let Φ := (WithLp.prodContinuousLinearEquiv (ENNReal.ofReal r) ℝ _ _).symm.toContinuousLinearMap
    ∘L (L₁.prodMap L₂) ∘L
      (WithLp.prodContinuousLinearEquiv (ENNReal.ofReal r) ℝ _ _).toContinuousLinearMap
  have hmem : ∀ w : SobolevSpace U r,
      (Φ ∘L (sobolevSubmodule U r).subtypeL) w ∈ sobolevSubmodule V r := by
    intro w
    change HasWeakGradient V (⇑(L₁ w.value)) (fun x i => (L₂ w.grad) x i)
    refine hasWeakGradient_restrict (u₀ := ⇑w.value) (G₀ := fun x i => w.grad x i)
      hVU w.property (hL₁ _) ?_
    filter_upwards [hL₂ w.grad] with x hx i
    rw [hx]
  exact ⟨(Φ ∘L (sobolevSubmodule U r).subtypeL).codRestrict _ hmem, fun w => hL₁ _⟩

end


open MeasureTheory Filter in
/-- A global Sobolev jet restricts to a local Sobolev jet on every open subdomain. -/
theorem memSobolevLoc_of_restrict {n : ℕ} {Ω Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {s : ℝ} {hs : 1 ≤ s} {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hv : MemSobolev Ω s hs v G) (hQ : Q ≤ Ω) : MemSobolevLoc Q s hs v G := by
  refine ⟨fun V _ hV => hv.1.mono_measure ?_, fun V _ hV => hv.2.1.mono_measure ?_,
    hasWeakGradient_restrict hQ hv.2.2 EventuallyEq.rfl (Eventually.of_forall fun _ _ => rfl)⟩
  all_goals exact Measure.restrict_mono (subset_closure.trans (hV.trans hQ)) le_rfl
end PLaplace

end
