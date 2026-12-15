/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187LongitudinalProjector

/-! # Additive form projection -/

@[expose] public section

open Filter MeasureTheory

namespace C187.PassB

noncomputable section

variable {N M : ℕ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M
local notation "G" => SpeciesPermutations N M

private theorem relabelLongitudinal_relabel (p q : G) (x : X) :
    relabelLongitudinal q (relabel p x) =
      relabel p (relabelLongitudinal (p⁻¹ * q * p) x) := by
  rw [relabel_relabelLongitudinal]
  congr 2
  group

private theorem projector_preserves_sector {u : State}
    (hu : ∀ p : G, (⇑u ∘ relabel p) =ᵐ[volume] fun x ↦ permutationSign p * u x)
    (p : G) :
    (⇑(longitudinalProjector u) ∘ relabel p) =ᵐ[volume]
      fun x ↦ permutationSign p * longitudinalProjector u x := by
  have ha := longitudinalProjector_ae (ae_eq_refl (⇑u))
  have hp := (relabel p).measurePreserving.quasiMeasurePreserving.ae_eq_comp ha
  have hsector (q : G) := (relabelLongitudinal (p⁻¹ * q * p)).measurePreserving
    |>.quasiMeasurePreserving.ae_eq_comp (hu p)
  filter_upwards [ha, hp, ae_all_iff.2 hsector] with x hx hpx hs
  have hsign (q : G) : permutationSign (p⁻¹ * q * p) = permutationSign q := by
    rw [longitudinalSign_mul, longitudinalSign_mul, longitudinalSign_inv]
    nlinarith [congrArg (· * permutationSign q) (longitudinalSign_sq p)]
  have hsum : (∑ q : G, permutationSign q * u (relabelLongitudinal q (relabel p x))) =
      permutationSign p * ∑ q : G, permutationSign q * u (relabelLongitudinal q x) := by
    calc
      _ = ∑ q : G, permutationSign p *
          (permutationSign (p⁻¹ * q * p) * u (relabelLongitudinal (p⁻¹ * q * p) x)) := by
        apply Finset.sum_congr rfl
        intro q _
        have hq := hs q
        change u (relabel p (relabelLongitudinal (p⁻¹ * q * p) x)) =
          permutationSign p * u (relabelLongitudinal (p⁻¹ * q * p) x) at hq
        rw [relabelLongitudinal_relabel, hq, hsign]
        ring
      _ = ∑ q : G, permutationSign p * (permutationSign q * u (relabelLongitudinal q x)) :=
        Fintype.sum_equiv ((Equiv.mulLeft p⁻¹).trans (Equiv.mulRight p)) _ _ fun _ ↦ rfl
      _ = _ := (Finset.mul_sum ..).symm
  change longitudinalProjector u (relabel p x) = _ at hpx
  change longitudinalProjector u (relabel p x) = _
  rw [hpx, hx]
  simp only [Function.comp_apply, longitudinalProjectorRep, hsum]
  ring

variable {ωx ωy : ℝ} {F H : ℝ → ℝ}
local notation "w" => (fun z : KatoPlane ↦ F (Prod.fst z) + H (Prod.snd z))
local notation "U" => (oscillatorWeight (N := N) (M := M) ωx ωy)
local notation "V" => (configurationPairWeight (N := N) (M := M) w)

private theorem longitudinalAction_ambient (hF : ∀ z, F (-z) = F z) {u : State}
    (hu : AmbientEnergy U V u) (p : G) : AmbientEnergy U V (longitudinalAction p u) := by
  apply ambientEnergy_reindex (longitudinalIndex p⁻¹) _ _ hu
  · intro x
    change U ((relabelLongitudinal p⁻¹).symm x) = U x
    rw [relabelLongitudinal_inv, LinearIsometryEquiv.symm_symm]
    exact oscillatorWeight_relabelLongitudinal ωx ωy p x
  · intro x
    change V ((relabelLongitudinal p⁻¹).symm x) = V x
    rw [relabelLongitudinal_inv, LinearIsometryEquiv.symm_symm]
    exact additivePairWeight_relabelLongitudinal (H := H) hF p x

private theorem longitudinalAction_form_isometry (g : ℝ) (hF : ∀ z, F (-z) = F z)
    {u v : State} (hu : HasL2WeakPartials u) (hv : HasL2WeakPartials v) (p : G) :
    physicalForm ωx ωy g w (longitudinalAction p u) (longitudinalAction p v) =
      physicalForm ωx ωy g w u v := by
  apply weightedSchrodingerForm_reindex (longitudinalIndex p⁻¹) g _ _ hu hv
  · intro x
    change U ((relabelLongitudinal p⁻¹).symm x) = U x
    rw [relabelLongitudinal_inv, LinearIsometryEquiv.symm_symm]
    exact oscillatorWeight_relabelLongitudinal ωx ωy p x
  · intro x
    change V ((relabelLongitudinal p⁻¹).symm x) = V x
    rw [relabelLongitudinal_inv, LinearIsometryEquiv.symm_symm]
    exact additivePairWeight_relabelLongitudinal (H := H) hF p x

/-- The signed longitudinal average acts inside the exact physical form domain. -/
theorem longitudinalProjector_mem_physicalFormDomain (hFm : Measurable F) (hHm : Measurable H)
    (hF : ∀ z, F (-z) = F z) {u : State}
    (hu : u ∈ physicalFormDomain ωx ωy w) :
    longitudinalProjector u ∈ physicalFormDomain ωx ωy w := by
  have hu' : AmbientEnergy U V u := ⟨hu.1, hu.2.1, hu.2.2.1⟩
  let A := ambientEnergySubmodule U V (continuous_oscillatorWeight ωx ωy).aemeasurable
    (measurable_configurationPairWeight ((hFm.comp measurable_fst).add
      (hHm.comp measurable_snd))).aemeasurable
  have havg : longitudinalProjector u ∈ A := by
    rw [longitudinalProjector_apply]
    exact A.smul_mem _ (A.sum_mem fun p _ ↦ A.smul_mem _ (longitudinalAction_ambient hF hu' p))
  exact ⟨havg.1, havg.2.1, havg.2.2, projector_preserves_sector hu.2.2.2⟩

private theorem projected_left_formula (g : ℝ) (hFm : Measurable F) (hHm : Measurable H)
    (hF : ∀ z, F (-z) = F z) {u v : State}
    (hu : AmbientEnergy U V u) (hv : AmbientEnergy U V v) :
    physicalForm ωx ωy g w (longitudinalProjector u) v =
      longitudinalScale N M * ∑ p : G, permutationSign p *
        physicalForm ωx ωy g w (longitudinalAction p u) v := by
  have hU : AEMeasurable U volume := (continuous_oscillatorWeight ωx ωy).aemeasurable
  have hV : AEMeasurable V volume :=
    (measurable_configurationPairWeight ((hFm.comp measurable_fst).add
        (hHm.comp measurable_snd))).aemeasurable
  let S := ambientEnergySubmodule U V hU hV
  have hA (p : G) : permutationSign p • longitudinalAction p u ∈ S :=
    S.smul_mem _ (longitudinalAction_ambient hF hu p)
  have hsum : AmbientEnergy U V (∑ p : G, permutationSign p • longitudinalAction p u) :=
    S.sum_mem fun p _ ↦ hA p
  unfold physicalForm
  rw [longitudinalProjector_apply, weightedSchrodingerForm_smul_left g _ hsum.1,
    weightedSchrodingerForm_finset_left g hU hV _ _ (fun p _ ↦ hA p) hv]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ weightedSchrodingerForm_smul_left g _
    (longitudinalAction_ambient hF hu p).1

theorem longitudinalProjector_commutes_physicalForm (g : ℝ)
    (hFm : Measurable F) (hHm : Measurable H) (hF : ∀ z, F (-z) = F z)
    {u v : State} (hu : u ∈ physicalFormDomain ωx ωy w)
    (hv : v ∈ physicalFormDomain ωx ωy w) :
    physicalForm ωx ωy g w (longitudinalProjector u) v =
      physicalForm ωx ωy g w u (longitudinalProjector v) := by
  have hu' : AmbientEnergy U V u := ⟨hu.1, hu.2.1, hu.2.2.1⟩
  have hv' : AmbientEnergy U V v := ⟨hv.1, hv.2.1, hv.2.2.1⟩
  have hswap (a b : State) : physicalForm ωx ωy g w a b = physicalForm ωx ωy g w b a :=
    weightedSchrodingerForm_symm U V g a b
  have hi (p : G) : physicalForm ωx ωy g w (longitudinalAction p u) v =
      physicalForm ωx ωy g w (longitudinalAction p⁻¹ v) u := by
    conv_lhs => rw [← longitudinalAction_inv p v]
    rw [longitudinalAction_form_isometry g hF hu.1 (longitudinalAction_ambient hF hv' p⁻¹).1, hswap]
  rw [projected_left_formula g hFm hHm hF hu' hv', hswap u (longitudinalProjector v),
    projected_left_formula g hFm hHm hF hv' hu']
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun p ↦ ?_
  change permutationSign p * physicalForm ωx ωy g w (longitudinalAction p u) v =
    permutationSign p⁻¹ * physicalForm ωx ωy g w (longitudinalAction p⁻¹ v) u
  rw [hi, longitudinalSign_inv]

end
end C187.PassB
