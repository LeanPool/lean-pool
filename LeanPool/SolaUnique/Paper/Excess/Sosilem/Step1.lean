/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.Sosilem.BallDomain
public import LeanPool.SolaUnique.Paper.Excess.EnergylemPieces
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.EnergySolutions
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! # Sosilem: Step1 -/

public section

open MeasureTheory Filter Topology TopologicalSpace
open scoped ContDiff

namespace PLaplace.Paper

section Pairing

variable {n : ℕ} {B : Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]

local notation "W" => SobolevSpace B p
local notation "V" => (zeroTraceSubspace B p : Type _)
local notation "mB" => volume.restrict (B : Set (Fin n → ℝ))

private theorem smooth_test_eqOn {φ ψ : (Fin n → ℝ) → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (h : φ =ᵐ[mB] ψ) :
    Set.EqOn φ ψ B :=
  fun x hx => le_antisymm
    (le_of_ae_le B.isOpen hφ.continuousOn hψ.continuousOn (h.mono fun _ eq => eq.le) x hx)
    (le_of_ae_le B.isOpen hψ.continuousOn hφ.continuousOn (h.mono fun _ eq => eq.ge) x hx)

private theorem test_integrable {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {g : X → (Fin n → ℝ)} (hg : Measurable g)
    {φ : (Fin n → ℝ) → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (φ ∘ g) ν := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ
  exact Integrable.of_bound (hφ.measurable.comp hg).aestronglyMeasurable C
    (Eventually.of_forall fun x => hC (g x))

private theorem same_sobolev_value {v w : W} (h : v.value =ᵐ[mB] w.value) : v = w := by
  apply Subtype.ext
  exact WithLp.ofLp_injective _ (Prod.ext (Lp.ext h) (Lp.ext (sobolev_grad_ae_eq h)))

private theorem pairing_of_energy (hB : Bornology.IsBounded (B : Set (Fin n → ℝ)))
    (hBL : IsLipschitzDomain (B : Set (Fin n → ℝ)))
    (κ : SignedMeasure B) (hκ : IsEnergyMeasure .dirichlet B hB p κ) :
    ∃ L : V →L[ℝ] ℝ, IsEnergyPairing .dirichlet B hB hBL p κ L := by
  classical
  let S := Submodule.span ℝ (smoothSobolevTests B p)
  have hS : S ≤ zeroTraceSubspace B p := Submodule.le_topologicalClosure _
  let incl : S →ₗ[ℝ] V := Submodule.inclusion hS
  have repr (w : S) : ∃ φ : (Fin n → ℝ) → ℝ,
      Problem.dirichlet.IsSmoothTest B φ ∧ (w : W).value =ᵐ[mB] φ := by
    obtain ⟨φ, hφ, hc, hs, hv, _⟩ := span_smoothSobolevTests_subset w.property
    exact ⟨φ, ⟨hφ, hc, hs⟩, hv⟩
  choose φ hφ hv using repr
  have hEq (w : S) {ψ : (Fin n → ℝ) → ℝ} (hψ : Continuous ψ)
      (hw : (w : W).value =ᵐ[mB] ψ) :
      (fun x : B => φ w x) = fun x : B => ψ x :=
    funext fun x => smooth_test_eqOn (hφ w).1.continuous hψ
      ((hv w).symm.trans hw) x.property
  obtain ⟨C, hC⟩ := hκ
  have hI (w : S) := hC (φ w) (hφ w)
  have hint (w : S) : κ.Integrable (fun x : B => φ w x) := (hI w).choose_spec.2.1
  let ℓ : S →ₗ[ℝ] ℝ :=
    { toFun := fun w => ∫ᵛ x, φ w (x : Fin n → ℝ) ∂<•κ
      map_add' := fun u v => by
        have h : (fun x : B => φ (u + v) x) = fun x : B => φ u x + φ v x := by
          apply hEq _ ((hφ u).1.continuous.add (hφ v).1.continuous)
          rw [show ((u + v : S) : W).value = (u : W).value + (v : W).value from rfl]
          exact (Lp.coeFn_add _ _).trans ((hv u).add (hv v))
        rw [h]
        exact VectorMeasure.integral_add (hint u) (hint v)
      map_smul' := fun c u => by
        have h : (fun x : B => φ (c • u) x) = fun x : B => c • φ u x := by
          apply hEq _ ((hφ u).1.continuous.const_smul c)
          rw [show ((c • u : S) : W).value = c • (u : W).value from rfl]
          exact (Lp.coeFn_smul _ _).trans ((hv u).const_smul c)
        rw [h]
        change (∫ᵛ x, (c • (fun x : B => φ u x)) x ∂<•κ) = c • ∫ᵛ x, φ u (x : Fin n → ℝ) ∂<•κ
        exact VectorMeasure.integral_smul (f := fun x : B => φ u x) (μ := κ)
          (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip c }
  have hb (w : S) : ‖ℓ w‖ ≤ C * ‖w‖ := by
    obtain ⟨v, hval, _, hi⟩ := hI w
    have e : v = (w : W) := same_sobolev_value (hval.trans (hv w).symm)
    rw [e] at hi
    exact hi
  let ℓ' := ℓ.mkContinuous C hb
  obtain ⟨g, hg, _⟩ := exists_extension_norm_eq S ℓ'
  refine ⟨g.comp (zeroTraceSubspace B p).subtypeL, fun ψ hψ => ?_⟩
  obtain ⟨w, hw, hd⟩ := exists_sobolev_of_smooth_compactSupport (Ω := B) (r := p) hψ.1 hψ.2.1
  let wS : S := ⟨w, Submodule.subset_span ⟨ψ, hψ.1, hψ.2.1, hψ.2.2, hw, hd⟩⟩
  refine ⟨incl wS, hw, ?_, ?_⟩
  · change κ.Integrable (fun x : B => ψ x)
    rw [← hEq wS hψ.1.continuous hw]
    exact hint wS
  · change g (wS : W) = _
    rw [hg wS]
    change (∫ᵛ x, φ wS (x : Fin n → ℝ) ∂<•κ) = ∫ᵛ x, ψ ((x : B) : Fin n → ℝ) ∂<•κ
    rw [hEq wS hψ.1.continuous hw]

private theorem pairing_value (hB : Bornology.IsBounded (B : Set (Fin n → ℝ)))
    (hBL : IsLipschitzDomain (B : Set (Fin n → ℝ)))
    {κ : SignedMeasure B} {L : V →L[ℝ] ℝ}
    (h : IsEnergyPairing .dirichlet B hB hBL p κ L)
    {φ : (Fin n → ℝ) → ℝ} (hφ : Problem.dirichlet.IsSmoothTest B φ)
    (w : V) (hw : (w : W).value =ᵐ[mB] φ) :
    κ.Integrable (fun x : B => φ x) ∧ L w = ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•κ := by
  obtain ⟨v, hv, hi, he⟩ := h φ hφ
  have hvw : (v : W) = (w : W) := same_sobolev_value (hv.trans hw.symm)
  exact ⟨hi, (congrArg L (Subtype.ext hvw)).symm.trans he⟩

private theorem energy_of_pairing (hB : Bornology.IsBounded (B : Set (Fin n → ℝ)))
    (hBL : IsLipschitzDomain (B : Set (Fin n → ℝ)))
    {κ : SignedMeasure B} {L : V →L[ℝ] ℝ}
    (h : IsEnergyPairing .dirichlet B hB hBL p κ L) :
    IsEnergyMeasure .dirichlet B hB p κ := by
  refine ⟨‖L‖, fun φ hφ => ?_⟩
  obtain ⟨w, hw, hi, he⟩ := h φ hφ
  refine ⟨w, hw, hi, ?_⟩
  let z : V := w
  have he' : L z = ∫ᵛ x, φ ((x : B) : Fin n → ℝ) ∂<•κ := he
  change |∫ᵛ x, φ ((x : B) : Fin n → ℝ) ∂<•κ| ≤ ‖L‖ * ‖z‖
  rw [← he', ← Real.norm_eq_abs]
  let iV : NormedSpace ℝ V := inferInstance
  exact @ContinuousLinearMap.le_opNorm ℝ ℝ V ℝ _ _ _ _ iV _ _ _ L z

private theorem sub_pairing (hB : Bornology.IsBounded (B : Set (Fin n → ℝ)))
    (hBL : IsLipschitzDomain (B : Set (Fin n → ℝ)))
    {κ κ' : SignedMeasure B} {L L' : V →L[ℝ] ℝ}
    (h : IsEnergyPairing .dirichlet B hB hBL p κ L)
    (h' : IsEnergyPairing .dirichlet B hB hBL p κ' L') :
    IsEnergyPairing .dirichlet B hB hBL p (κ - κ') (L - L') := by
  intro φ hφ
  obtain ⟨w, hw, hi, he⟩ := h φ hφ
  obtain ⟨hi', he'⟩ := pairing_value hB hBL h' hφ w hw
  let z : V := w
  have hi₀ : κ.Integrable (fun x : B => φ x) := hi
  have he₀ : L z = ∫ᵛ x, φ ((x : B) : Fin n → ℝ) ∂<•κ := he
  refine ⟨w, hw, hi₀.sub_vectorMeasure hi', ?_⟩
  change (L - L') z = ∫ᵛ x, φ ((x : B) : Fin n → ℝ) ∂<•(κ - κ')
  rw [sub_apply, he₀, he', VectorMeasure.integral_sub_vectorMeasure hi₀ hi']

end Pairing

section Pieces

variable {n : ℕ} {B : Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]

private theorem piece_energy (hB : Bornology.IsBounded (B : Set (Fin n → ℝ)))
    (Z : ↥(zeroTraceSubspace B p) →ₗᵢ[ℝ] SobolevSpace (⊤ : Opens (Fin n → ℝ)) p)
    (hZ : ∀ w : zeroTraceSubspace B p, ⇑(Z w).value =ᵐ[volume]
      (B : Set (Fin n → ℝ)).indicator ⇑(w : SobolevSpace B p).value)
    {ϖ σ : Measure B} [IsFiniteMeasure ϖ] [IsFiniteMeasure σ] (hϖσ : ϖ ≤ σ)
    (E : Set (Fin n → ℝ)) (hE : MeasurableSet E) (C : ℝ)
    (hC : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ w : SobolevSpace (⊤ : Opens (Fin n → ℝ)) p, w.value =ᵐ[volume] φ →
        ∫ x in E, |φ x| ∂σ.map Subtype.val ≤ C * ‖w‖) :
    IsEnergyMeasure .dirichlet B hB p (ϖ.restrict (Subtype.val ⁻¹' E)).toSignedMeasure := by
  refine ⟨C, fun φ hφ => ?_⟩
  obtain ⟨w, hw₀, hw, _⟩ :=
    exists_zeroTrace_of_smooth_compactSupport B p φ hφ.1 hφ.2.1 hφ.2.2
  let w₀ : zeroTraceSubspace B p := ⟨w, hw₀⟩
  have hz : (Z w₀).value =ᵐ[volume] φ := by
    refine (hZ w₀).trans ?_
    have hw' := (ae_restrict_iff' B.isOpen.measurableSet).1 hw
    filter_upwards [hw'] with x hx
    by_cases hxB : x ∈ (B : Set (Fin n → ℝ))
    · rw [Set.indicator_of_mem hxB]
      exact hx hxB
    · rw [Set.indicator_of_notMem hxB, image_eq_zero_of_notMem_tsupport (fun h => hxB (hφ.2.2 h))]
  have hi : Integrable (fun x : B => φ x) (ϖ.restrict (Subtype.val ⁻¹' E)) :=
    test_integrable (ν := ϖ.restrict (Subtype.val ⁻¹' E)) measurable_subtype_coe hφ.1.continuous
        hφ.2.1
  let m := ϖ.restrict (Subtype.val ⁻¹' E)
  have hi' : m.toSignedMeasure.Integrable (fun x : B => φ x) := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact hi
  refine ⟨w, hw, hi', ?_⟩
  change |∫ᵛ x, φ ((x : B) : Fin n → ℝ) ∂<•m.toSignedMeasure| ≤ C * ‖w‖
  rw [VectorMeasure.integral_toSignedMeasure]
  calc
    |∫ x : B, φ x ∂ϖ.restrict (Subtype.val ⁻¹' E)| ≤
        ∫ x : B, |φ x| ∂ϖ.restrict (Subtype.val ⁻¹' E) := abs_integral_le_integral_abs
    _ ≤ ∫ x : B, |φ x| ∂σ.restrict (Subtype.val ⁻¹' E) :=
      integral_mono_measure (Measure.restrict_mono Set.Subset.rfl hϖσ)
        (Eventually.of_forall fun _ => abs_nonneg _)
        (test_integrable (ν := σ.restrict (Subtype.val ⁻¹' E)) measurable_subtype_coe
          hφ.1.continuous hφ.2.1).abs
    _ = ∫ x in E, |φ x| ∂σ.map Subtype.val := by
      exact (setIntegral_map hE hφ.1.continuous.abs.measurable.aestronglyMeasurable
        measurable_subtype_coe.aemeasurable).symm
    _ ≤ C * ‖Z w₀‖ := hC φ hφ.1 hφ.2.1 (Z w₀) hz
    _ = C * ‖w‖ := by rw [Z.norm_map]; rfl

end Pieces

section Comparison

variable {n : ℕ} {B : Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]

local notation "W" => SobolevSpace B p
local notation "V" => (zeroTraceSubspace B p : Type _)
local notation "mB" => volume.restrict (B : Set (Fin n → ℝ))

private theorem original_pairing
    (hB : Bornology.IsBounded (B : Set (Fin n → ℝ)))
    (hBL : IsLipschitzDomain (B : Set (Fin n → ℝ)))
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (Y : W) (F : (Fin n → ℝ) → (Fin n → ℝ))
    (ϖp ϖm : Measure B) [IsFiniteMeasure ϖp] [IsFiniteMeasure ϖm]
    (LY LF : V →L[ℝ] ℝ)
    (hy : ∀ φ : V, ∫ x, dot (b x (WithLp.ofLp (Y.grad x)))
        (WithLp.ofLp ((φ : W).grad x)) ∂mB = LY φ)
    (hf : ∀ φ : V, ∫ x, dot (F x) (WithLp.ofLp ((φ : W).grad x)) ∂mB = LF φ)
    (heq : ∀ φ : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest B φ →
      ∫ x, dot (b x (WithLp.ofLp (Y.grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1)) ∂mB =
        (∫ x : B, φ x ∂ϖp) - (∫ x : B, φ x ∂ϖm) -
          ∫ x, dot (F x) (fun i => fderiv ℝ φ x (Pi.single i 1)) ∂mB) :
    IsEnergyPairing .dirichlet B hB hBL p (ϖp.toSignedMeasure - ϖm.toSignedMeasure) (LY + LF) := by
  intro φ hφ
  obtain ⟨w, hw₀, hw, hd⟩ :=
    exists_zeroTrace_of_smooth_compactSupport B p φ hφ.1 hφ.2.1 hφ.2.2
  let z : V := ⟨w, hw₀⟩
  have hint (σ : Measure B) [IsFiniteMeasure σ] :
      σ.toSignedMeasure.Integrable (fun x : B => φ x) := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact test_integrable measurable_subtype_coe hφ.1.continuous hφ.2.1
  refine ⟨z, hw, (hint ϖp).sub_vectorMeasure (hint ϖm), ?_⟩
  change LY z + LF z = ∫ᵛ x, φ ((x : B) : Fin n → ℝ) ∂<•(ϖp.toSignedMeasure - ϖm.toSignedMeasure)
  rw [← hy z, ← hf z,
    integral_congr_ae (hd.mono fun _ eq => congrArg (dot _) eq),
    integral_congr_ae (hd.mono fun _ eq => congrArg (dot _) eq)]
  rw [VectorMeasure.integral_sub_vectorMeasure (hint ϖp) (hint ϖm),
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure, heq φ hφ]
  ring

private theorem original_duals (hB : Bornology.IsBounded (B : Set (Fin n → ℝ)))
    (hBL : IsLipschitzDomain (B : Set (Fin n → ℝ))) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure B p hp hpn ν Λ b)
    (Y : W) (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hF : MemLp F (ENNReal.ofReal (conjExponent n p hp hpn)) mB)
    (ϖp ϖm : Measure B) [IsFiniteMeasure ϖp] [IsFiniteMeasure ϖm]
    (heq : ∀ φ : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest B φ →
      ∫ x, dot (b x (WithLp.ofLp (Y.grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1)) ∂mB =
        (∫ x : B, φ x ∂ϖp) - (∫ x : B, φ x ∂ϖm) -
          ∫ x, dot (F x) (fun i => fderiv ℝ φ x (Pi.single i 1)) ∂mB) :
    ∃ L LF : V →L[ℝ] ℝ,
      IsEnergyPairing .dirichlet B hB hBL p (ϖp.toSignedMeasure - ϖm.toSignedMeasure) L ∧
      (∀ φ : V,
        let f := fun x => dot (F x) (WithLp.ofLp ((φ : W).grad x))
        Integrable f mB ∧ ∫ x, f x ∂mB = LF φ) ∧
      ∀ φ : V,
        let f := fun x => dot (b x (WithLp.ofLp (Y.grad x))) (WithLp.ofLp ((φ : W).grad x))
        Integrable f mB ∧ ∫ x, f x ∂mB = (L - LF) φ := by
  have hp₁ : 1 < p := one_lt_two.trans hp
  obtain ⟨LY, hLY⟩ := exists_dual_of_flux hp₁ hb.1
    (zero_lt_one.trans_le hb.2.2.2.1)
    (MemLp.zero : MemLp (0 : (Fin n → ℝ) → ℝ) (ENNReal.ofReal (p / (p - 1))) mB)
    (by filter_upwards [hb.2.2.2.2] with x hx
        exact ⟨le_rfl, fun z => by simpa only [Pi.zero_apply, add_zero] using (hx z z z).1⟩) Y
  obtain ⟨LF, hLF⟩ := exists_dual_of_vectorField hp₁ F hF.aestronglyMeasurable (memLp_len hF)
  have hL := original_pairing hB hBL Y F ϖp ϖm LY LF (fun φ => (hLY φ).2) (fun φ => (hLF φ).2) heq
  refine ⟨LY + LF, LF, hL, hLF, fun φ => ⟨(hLY φ).1, ?_⟩⟩
  rw [(hLY φ).2]
  change LY φ = LY φ + LF φ - LF φ
  abel

private theorem pieces_limits
    (ϖp ϖm : Measure B) [IsFiniteMeasure ϖp] [IsFiniteMeasure ϖm]
    (E : ℕ → Set B) (hEm : ∀ m, MeasurableSet (E m)) (hE : Monotone E)
    (hfull : (ϖp + ϖm) (⋃ m, E m)ᶜ = 0)
    (A : Set B) (hA : MeasurableSet A) :
    (∀ m, (SignedMeasure.totalVariation ((ϖp.toSignedMeasure - ϖm.toSignedMeasure) -
        ((ϖp.restrict (E m)).toSignedMeasure - (ϖm.restrict (E m)).toSignedMeasure))).real
            Set.univ ≤ (ϖp + ϖm).real (E m)ᶜ) ∧
    Tendsto (fun m => (SignedMeasure.totalVariation ((ϖp.toSignedMeasure - ϖm.toSignedMeasure) -
        ((ϖp.restrict (E m)).toSignedMeasure - (ϖm.restrict (E m)).toSignedMeasure))).real
            Set.univ) atTop (𝓝 0) ∧
    Tendsto (fun m => (ϖp.restrict (E m)).real A) atTop (𝓝 (ϖp.real A)) := by
  have hTV (m : ℕ) : (SignedMeasure.totalVariation ((ϖp.toSignedMeasure - ϖm.toSignedMeasure) -
        ((ϖp.restrict (E m)).toSignedMeasure - (ϖm.restrict (E m)).toSignedMeasure))).real
            Set.univ ≤ (ϖp + ϖm).real (E m)ᶜ := by
    have split (σ : Measure B) [IsFiniteMeasure σ] :
        σ.toSignedMeasure = (σ.restrict (E m)).toSignedMeasure +
          (σ.restrict (E m)ᶜ).toSignedMeasure :=
      (Measure.toSignedMeasure_congr (Measure.restrict_add_restrict_compl (hEm m))).symm.trans
        (Measure.toSignedMeasure_add _ _)
    have hR : (ϖp.toSignedMeasure - ϖm.toSignedMeasure) -
        ((ϖp.restrict (E m)).toSignedMeasure - (ϖm.restrict (E m)).toSignedMeasure) =
        (ϖp.restrict (E m)ᶜ).toSignedMeasure - (ϖm.restrict (E m)ᶜ).toSignedMeasure := by
      nth_rw 1 [split ϖp, split ϖm]
      abel
    rw [hR, SignedMeasure.totalVariation_eq_variation, Measure.real, Measure.real]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    have h := VectorMeasure.variation_sub_le
      (μ := (ϖp.restrict (E m)ᶜ).toSignedMeasure) (ν := (ϖm.restrict (E m)ᶜ).toSignedMeasure)
    simp only [Measure.variation_toSignedMeasure] at h
    simpa only [add_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      using h Set.univ
  have hc : Tendsto (fun m => (ϖp + ϖm).real (E m)ᶜ) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := ϖp + ϖm) (s := fun m => (E m)ᶜ)
      (fun m => (hEm m).compl.nullMeasurableSet) (fun i j hij =>
        Set.compl_subset_compl.mpr (hE hij))
      ⟨0, measure_ne_top _ _⟩
    rw [← Set.compl_iUnion, hfull] at h
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  have hA' : (⋃ m, A ∩ E m) ⊆ A := Set.iUnion_subset fun _ => Set.inter_subset_left
  have hAeq : ϖp (⋃ m, A ∩ E m) = ϖp A := by
    apply measure_eq_measure_of_null_sdiff hA'
    have hnull : ϖp (⋃ m, E m)ᶜ = 0 :=
      le_antisymm (((show ϖp ≤ ϖp + ϖm from Measure.le_add_right le_rfl) _).trans_eq hfull) bot_le
    exact measure_mono_null (by
      intro x hx hx'
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx'
      exact hx.2 (Set.mem_iUnion.mpr ⟨m, hx.1, hm⟩)) hnull
  refine ⟨hTV, squeeze_zero (fun _ => ENNReal.toReal_nonneg) hTV hc, ?_⟩
  have h := tendsto_measure_iUnion_atTop (μ := ϖp)
    (fun i j hij => Set.inter_subset_inter_right A (hE hij))
  rw [hAeq] at h
  have ht := (ENNReal.continuousAt_toReal (measure_ne_top ϖp A)).tendsto.comp h
  change Tendsto (fun m => (ϖp (A ∩ E m)).toReal) atTop (𝓝 ((ϖp A).toReal)) at ht
  simpa only [Measure.real, Measure.restrict_apply hA] using ht

end Comparison

private theorem energy_pieces_exhaustion {n : ℕ} {B : Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < n) (hB : Bornology.IsBounded (B : Set (Fin n → ℝ)))
    (ϖp ϖm : Measure B) [IsFiniteMeasure ϖp] [IsFiniteMeasure ϖm]
    (hdp : ∀ E : Set B, MeasurableSet E → IsPolar p (Subtype.val '' E) → ϖp E = 0)
    (hdm : ∀ E : Set B, MeasurableSet E → IsPolar p (Subtype.val '' E) → ϖm E = 0) :
    ∃ E : ℕ → Set (Fin n → ℝ), (∀ m, MeasurableSet (E m)) ∧ Monotone E ∧
      ((ϖp + ϖm).map Subtype.val) (⋃ m, E m)ᶜ = 0 ∧
      (ϖp + ϖm) (⋃ m, (Subtype.val : B → Fin n → ℝ) ⁻¹' E m)ᶜ = 0 ∧
      ∀ m, IsEnergyMeasure .dirichlet B hB p (ϖp.restrict (Subtype.val ⁻¹' E m)).toSignedMeasure ∧
        IsEnergyMeasure .dirichlet B hB p (ϖm.restrict (Subtype.val ⁻¹' E m)).toSignedMeasure := by
  let σ := ϖp + ϖm
  have hσ : ∀ T : Set (Fin n → ℝ), MeasurableSet T → IsPolar p T →
      (σ.map Subtype.val) T = 0 := by
    intro T hT hpol
    rw [Measure.map_apply measurable_subtype_coe hT, add_apply]
    have hpol' : IsPolar p (Subtype.val '' ((Subtype.val : B → Fin n → ℝ) ⁻¹' T)) :=
      isPolar_mono (Set.image_preimage_subset _ _) hpol
    rw [hdp _ (hT.preimage measurable_subtype_coe) hpol',
      hdm _ (hT.preimage measurable_subtype_coe) hpol', add_zero]
  let : IsFiniteMeasure (σ.map Subtype.val) := Measure.isFiniteMeasure_map σ Subtype.val
  obtain ⟨E, C, hEm, hE, hfull, hC⟩ := energylem_pieces p hp hpn (σ.map Subtype.val) hσ
  let E' (m : ℕ) := (Subtype.val : B → Fin n → ℝ) ⁻¹' E m
  obtain ⟨Z, hZ⟩ := exists_zeroExtension B p
  have hEp (m : ℕ) : IsEnergyMeasure .dirichlet B hB p (ϖp.restrict (E' m)).toSignedMeasure :=
    piece_energy hB Z (fun w => (hZ w).1) (Measure.le_add_right le_rfl) (E m) (hEm m) (C m) (hC m)
  have hEmm (m : ℕ) : IsEnergyMeasure .dirichlet B hB p (ϖm.restrict (E' m)).toSignedMeasure :=
    piece_energy hB Z (fun w => (hZ w).1) (Measure.le_add_left le_rfl) (E m) (hEm m) (C m) (hC m)
  have hfull' := (Measure.map_apply (μ := σ) measurable_subtype_coe (MeasurableSet.iUnion
      hEm).compl).symm.trans hfull
  rw [Set.preimage_compl, Set.preimage_iUnion] at hfull'
  exact ⟨E, hEm, hE, hfull, hfull', fun m => ⟨hEp m, hEmm m⟩⟩

private theorem exhaustion_with_limits {n : ℕ} (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < n) (x₀ : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (ϖp ϖm : Measure (euclidBall x₀ r)) [IsFiniteMeasure ϖp] [IsFiniteMeasure ϖm]
    (hdp : ∀ E : Set (euclidBall x₀ r), MeasurableSet E → IsPolar p (Subtype.val '' E) → ϖp E = 0)
    (hdm : ∀ E : Set (euclidBall x₀ r), MeasurableSet E → IsPolar p (Subtype.val '' E) → ϖm E = 0) :
    let B := euclidBall x₀ r
    let A : Set B := Subtype.val ⁻¹' (euclidBall x₀ (r / 16) : Set (Fin n → ℝ))
    ∃ E : ℕ → Set (Fin n → ℝ), (∀ m, MeasurableSet (E m)) ∧ Monotone E ∧
      ((ϖp + ϖm).map Subtype.val) (⋃ m, E m)ᶜ = 0 ∧
      let E' m := (Subtype.val : B → Fin n → ℝ) ⁻¹' E m
      let κp m := ϖp.restrict (E' m)
      let κm m := ϖm.restrict (E' m)
      let R m := (ϖp.toSignedMeasure - ϖm.toSignedMeasure) -
        ((κp m).toSignedMeasure - (κm m).toSignedMeasure)
      (∀ m, IsBallEnergyMeasure x₀ r hr p (κp m).toSignedMeasure ∧
        IsBallEnergyMeasure x₀ r hr p (κm m).toSignedMeasure) ∧
      (∀ m, (R m).totalVariation.real Set.univ ≤ (ϖp + ϖm).real (E' m)ᶜ) ∧
      Tendsto (fun m => (R m).totalVariation.real Set.univ) atTop (𝓝 0) ∧
      Tendsto (fun m => (κp m).real A) atTop (𝓝 (ϖp.real A)) := by
  intro B A
  have hB := Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ r)
  obtain ⟨E, hEm, hE, hfull, hfull', hPieces⟩ :=
    energy_pieces_exhaustion (B := B) hp hpn hB ϖp ϖm hdp hdm
  let E' m := (Subtype.val : B → Fin n → ℝ) ⁻¹' E m
  have hEm' (m : ℕ) : MeasurableSet (E' m) := (hEm m).preimage measurable_subtype_coe
  have hmE' : Monotone E' := fun i j hij => Set.preimage_mono (hE hij)
  have hA : MeasurableSet A :=
    (euclidBall x₀ (r / 16)).isOpen.measurableSet.preimage measurable_subtype_coe
  exact ⟨E, hEm, hE, hfull, hPieces, pieces_limits (B := B) ϖp ϖm E' hEm' hmE' hfull' A hA⟩

private theorem comparison_after_exhaustion {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    {B : Opens (Fin n → ℝ)}
    (hB : Bornology.IsBounded (B : Set (Fin n → ℝ))) (hBL : IsLipschitzDomain (B : Set (Fin n → ℝ)))
    (ϖp ϖm : Measure B) [IsFiniteMeasure ϖp] [IsFiniteMeasure ϖm] (E' : ℕ → Set B)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    let W := SobolevSpace B p
    let V := ↥(zeroTraceSubspace B p)
    let mB := volume.restrict (B : Set (Fin n → ℝ))
    let κ := ϖp.toSignedMeasure - ϖm.toSignedMeasure
    let κp m := ϖp.restrict (E' m)
    let κm m := ϖm.restrict (E' m)
    let res m := κ - ((κp m).toSignedMeasure - (κm m).toSignedMeasure)
    let solves (L : V →L[ℝ] ℝ) (U : W) :=
      ∀ φ : V,
        let f := fun x => dot (b x (WithLp.ofLp (U.grad x))) (WithLp.ofLp ((φ : W).grad x))
        Integrable f mB ∧ ∫ x, f x ∂mB = L φ
    (∀ G : V →L[ℝ] ℝ, ∃! U : W, U ∈ zeroTraceSubspace B p ∧ solves G U) →
    (∀ m, IsEnergyMeasure .dirichlet B hB p (κp m).toSignedMeasure ∧
      IsEnergyMeasure .dirichlet B hB p (κm m).toSignedMeasure) →
    ∀ (L LF : V →L[ℝ] ℝ), IsEnergyPairing .dirichlet B hB hBL p κ L →
      (∀ m, IsEnergyMeasure .dirichlet B hB p (res m)) ∧
      ∃ (Lp Lm : ℕ → V →L[ℝ] ℝ) (w' w'' : V) (w v : ℕ → V),
        (∀ m, IsEnergyPairing .dirichlet B hB hBL p (κp m).toSignedMeasure (Lp m) ∧
          IsEnergyPairing .dirichlet B hB hBL p (κm m).toSignedMeasure (Lm m) ∧
          IsEnergyPairing .dirichlet B hB hBL p (res m) (L - (Lp m - Lm m))) ∧
        solves (L - LF) w' ∧ solves L w'' ∧
        ∀ m, solves (Lp m - Lm m) (w m) ∧ solves (Lp m) (v m) := by
  classical
  intro W V mB κ κp κm res solves hSolve hPieces L LF hL
  choose Lp hpPair using fun m => pairing_of_energy hB hBL _ (hPieces m).1
  choose Lm hmPair using fun m => pairing_of_energy hB hBL _ (hPieces m).2
  have hR m := sub_pairing hB hBL hL (sub_pairing hB hBL (hpPair m) (hmPair m))
  have sol (G : V →L[ℝ] ℝ) : ∃ U : V, solves G U := by
    obtain ⟨U, hU, hEq⟩ := (hSolve G).exists
    exact ⟨⟨U, hU⟩, hEq⟩
  obtain ⟨w', hw'⟩ := sol (L - LF)
  obtain ⟨w'', hw''⟩ := sol L
  choose w hw using fun m => sol (Lp m - Lm m)
  choose v hv using fun m => sol (Lp m)
  exact ⟨(fun m => energy_of_pairing hB hBL (hR m)), Lp, Lm, w', w'', w, v,
    (fun m => ⟨hpPair m, hmPair m, hR m⟩), hw', hw'', fun m => ⟨hw m, hv m⟩⟩

private theorem comparisons_on_ball {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν
    Λ : ℝ)
    (x₀ : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure (euclidBall x₀ r) p hp hpn ν Λ b)
    (Y : SobolevSpace (euclidBall x₀ r) p)
    (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hF : MemLp F (ENNReal.ofReal (conjExponent n p hp hpn))
      (volume.restrict (euclidBall x₀ r : Set (Fin n → ℝ))))
    (ϖp ϖm : Measure (euclidBall x₀ r)) [IsFiniteMeasure ϖp] [IsFiniteMeasure ϖm]
    (heq : ∀ φ : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest (euclidBall x₀ r) φ →
      ∫ x in (euclidBall x₀ r : Set (Fin n → ℝ)), dot (b x (WithLp.ofLp (Y.grad x)))
        (fun i => fderiv ℝ φ x (Pi.single i 1)) =
      (∫ x, φ (x : Fin n → ℝ) ∂ϖp) - (∫ x, φ (x : Fin n → ℝ) ∂ϖm) -
        ∫ x in (euclidBall x₀ r : Set (Fin n → ℝ)), dot (F x) (fun i => fderiv ℝ φ x (Pi.single
            i 1)))
    (E' : ℕ → Set (euclidBall x₀ r))
    (hPieces : ∀ m, IsBallEnergyMeasure x₀ r hr p (ϖp.restrict (E' m)).toSignedMeasure ∧
      IsBallEnergyMeasure x₀ r hr p (ϖm.restrict (E' m)).toSignedMeasure) :
    let B := euclidBall x₀ r
    let hB := Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ r)
    let W := SobolevSpace B p
    let V := ↥(zeroTraceSubspace B p)
    let mB := volume.restrict (B : Set (Fin n → ℝ))
    let κ := ϖp.toSignedMeasure - ϖm.toSignedMeasure
    let κp m := ϖp.restrict (E' m)
    let κm m := ϖm.restrict (E' m)
    let res m := κ - ((κp m).toSignedMeasure - (κm m).toSignedMeasure)
    let solves (L : V →L[ℝ] ℝ) (U : W) :=
      ∀ φ : V,
        let f := fun x => dot (b x (WithLp.ofLp (U.grad x)))
          (WithLp.ofLp ((φ : W).grad x))
        Integrable f mB ∧ ∫ x, f x ∂mB = L φ
    IsBallEnergyMeasure x₀ r hr p κ ∧ (∀ m, IsBallEnergyMeasure x₀ r hr p (res m)) ∧
    ∃ (hBL : IsLipschitzDomain (B : Set (Fin n → ℝ))) (L LF : V →L[ℝ] ℝ)
      (Lp Lm : ℕ → V →L[ℝ] ℝ) (w' w'' : V) (w v : ℕ → V),
        IsEnergyPairing .dirichlet B hB hBL p κ L ∧
        (∀ m, IsEnergyPairing .dirichlet B hB hBL p (κp m).toSignedMeasure (Lp m) ∧
          IsEnergyPairing .dirichlet B hB hBL p (κm m).toSignedMeasure (Lm m) ∧
          IsEnergyPairing .dirichlet B hB hBL p (res m) (L - (Lp m - Lm m))) ∧
        (∀ φ : V,
        let f := fun x => dot (F x) (WithLp.ofLp ((φ : W).grad x))
        Integrable f mB ∧ ∫ x, f x ∂mB = LF φ) ∧
        solves (L - LF) Y ∧ solves (L - LF) w' ∧ solves L w'' ∧
        (∀ m, solves (Lp m - Lm m) (w m) ∧ solves (Lp m) (v m)) := by
  intro B hB W V mB κ κp κm res solves
  obtain ⟨hSolve, _, hBL, _⟩ := sosilem.ball_domain x₀ r hr p hp hpn ν Λ b hb
  obtain ⟨L, LF, hL, hLF, hY⟩ := original_duals hB hBL hp hpn ν Λ b hb Y F hF ϖp ϖm heq
  have hSolved := comparison_after_exhaustion hB hBL ϖp ϖm E' b hSolve hPieces L LF hL
  obtain ⟨hRes, Lp, Lm, w', w'', w, v, hPair, hw', hw'', hwv⟩ := hSolved
  exact ⟨energy_of_pairing hB hBL hL, hRes, hBL, L, LF, Lp, Lm, w', w'', w, v,
    hL, hPair, hLF, hY, hw', hw'', hwv⟩

/-- `sosilem#step1`: one exhaustion of the sum of the source and sink
gives energy pieces with vanishing residual variation. The four zero-trace comparison solutions
use the indicated measure pairings and the load `-F` in the first equation. -/
theorem sosilem.step1 {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ)
    (x₀ : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure (euclidBall x₀ r) p hp hpn ν Λ b)
    (Y : SobolevSpace (euclidBall x₀ r) p)
    (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hF : MemLp F (ENNReal.ofReal (conjExponent n p hp hpn))
      (volume.restrict (euclidBall x₀ r : Set (Fin n → ℝ))))
    (ϖp ϖm : Measure (euclidBall x₀ r)) [IsFiniteMeasure ϖp] [IsFiniteMeasure ϖm]
    (heq : ∀ φ : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest (euclidBall x₀ r) φ →
      ∫ x in (euclidBall x₀ r : Set (Fin n → ℝ)), dot (b x (WithLp.ofLp (Y.grad x)))
        (fun i => fderiv ℝ φ x (Pi.single i 1)) =
      (∫ x, φ (x : Fin n → ℝ) ∂ϖp) - (∫ x, φ (x : Fin n → ℝ) ∂ϖm) -
        ∫ x in (euclidBall x₀ r : Set (Fin n → ℝ)), dot (F x) (fun i => fderiv ℝ φ x (Pi.single
            i 1)))
    (hdp : ∀ E : Set (euclidBall x₀ r), MeasurableSet E → IsPolar p (Subtype.val '' E) → ϖp E = 0)
    (hdm : ∀ E : Set (euclidBall x₀ r), MeasurableSet E → IsPolar p (Subtype.val '' E) → ϖm E = 0) :
    let B := euclidBall x₀ r
    let hB := Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ r)
    let W := SobolevSpace B p
    let V := ↥(zeroTraceSubspace B p)
    let mB := volume.restrict (B : Set (Fin n → ℝ))
    let σ := ϖp + ϖm
    let κ := ϖp.toSignedMeasure - ϖm.toSignedMeasure
    let A : Set B := Subtype.val ⁻¹' (euclidBall x₀ (r / 16) : Set (Fin n → ℝ))
    let solves (L : V →L[ℝ] ℝ) (U : W) :=
      ∀ φ : V,
        let f := fun x => dot (b x (WithLp.ofLp (U.grad x)))
          (WithLp.ofLp ((φ : W).grad x))
        Integrable f mB ∧ ∫ x, f x ∂mB = L φ
    IsBallEnergyMeasure x₀ r hr p κ ∧
    ∃ (E : ℕ → Set (Fin n → ℝ)), (∀ m, MeasurableSet (E m)) ∧ Monotone E ∧
      (σ.map Subtype.val) (⋃ m, E m)ᶜ = 0 ∧
      let E' (m : ℕ) := (Subtype.val : B → Fin n → ℝ) ⁻¹' E m
      let κp (m : ℕ) := ϖp.restrict (E' m)
      let κm (m : ℕ) := ϖm.restrict (E' m)
      let res (m : ℕ) := κ - ((κp m).toSignedMeasure - (κm m).toSignedMeasure)
      (∀ m, IsBallEnergyMeasure x₀ r hr p (κp m).toSignedMeasure ∧
        IsBallEnergyMeasure x₀ r hr p (κm m).toSignedMeasure ∧
        IsBallEnergyMeasure x₀ r hr p (res m)) ∧
      (∀ m, (res m).totalVariation.real Set.univ ≤ σ.real (E' m)ᶜ) ∧
      Tendsto (fun m => (res m).totalVariation.real Set.univ) atTop (𝓝 0) ∧
      Tendsto (fun m => (κp m).real A) atTop (𝓝 (ϖp.real A)) ∧
      ∃ (hBL : IsLipschitzDomain (B : Set (Fin n → ℝ))) (L LF : V →L[ℝ] ℝ)
        (Lp Lm : ℕ → V →L[ℝ] ℝ) (w' w'' : V) (w v : ℕ → V),
        IsEnergyPairing .dirichlet B hB hBL p κ L ∧
        (∀ m, IsEnergyPairing .dirichlet B hB hBL p (κp m).toSignedMeasure (Lp m) ∧
          IsEnergyPairing .dirichlet B hB hBL p (κm m).toSignedMeasure (Lm m) ∧
          IsEnergyPairing .dirichlet B hB hBL p (res m) (L - (Lp m - Lm m))) ∧
        (∀ φ : V,
        let f := fun x => dot (F x) (WithLp.ofLp ((φ : W).grad x))
        Integrable f mB ∧ ∫ x, f x ∂mB = LF φ) ∧
        solves (L - LF) Y ∧ solves (L - LF) w' ∧ solves L w'' ∧
        (∀ m, solves (Lp m - Lm m) (w m) ∧ solves (Lp m) (v m)) := by
  intro B hB W V mB σ κ A solves
  obtain ⟨E, hEm, hE, hfull, hPieces, hLimits⟩ := exhaustion_with_limits p hp hpn x₀ r hr ϖp ϖm
      hdp hdm
  let E' m := (Subtype.val : B → Fin n → ℝ) ⁻¹' E m
  have h := comparisons_on_ball p hp hpn ν Λ x₀ r hr b hb Y F hF ϖp ϖm heq E' hPieces
  refine ⟨h.1, E, hEm, hE, hfull, ?_, hLimits.1, hLimits.2.1, hLimits.2.2, h.2.2⟩
  exact fun m => ⟨(hPieces m).1, (hPieces m).2, h.2.1 m⟩

end PLaplace.Paper

end
