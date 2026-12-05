/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187ClosedPhysicalForm
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The physical form domain represented by a closed real Hilbert submodule. -/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}

theorem zero_mem_oscillatorGraph (ωx ωy : ℝ) :
    (0 : OscillatorGraphSpace N M) ∈ oscillatorGraph ωx ωy := by
  have hzero : (⇑(0 : ConfigurationL2 N M)) =ᵐ[volume] 0 := Lp.coeFn_zero ℝ 2 volume
  refine ⟨?_, ?_, ?_⟩
  · intro i φ _ _
    change (∫ x, (0 : ConfigurationL2 N M) x * fderiv ℝ φ x (EuclideanSpace.basisFun _ ℝ i)) =
      -(∫ x, (0 : ConfigurationL2 N M) x * φ x)
    have hz (g : Configuration N M → ℝ) : ∫ x, (0 : ConfigurationL2 N M) x * g x = 0 := by
      calc
        _ = ∫ _ : Configuration N M, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [hzero] with x hx
          change (0 : ConfigurationL2 N M) x = 0 at hx
          rw [hx, zero_mul]
        _ = 0 := by simp
    rw [hz, hz, neg_zero]
  · filter_upwards [hzero] with x hx
    change (0 : ConfigurationL2 N M) x =
      Real.sqrt (oscillatorWeight ωx ωy x) * (0 : ConfigurationL2 N M) x
    rw [hx]
    simp
  · intro p
    filter_upwards [hzero, (relabel p).measurePreserving.quasiMeasurePreserving.ae_eq_comp hzero]
      with x hx hp
    change (0 : ConfigurationL2 N M) (relabel p x) = 0 at hp
    change (0 : ConfigurationL2 N M) (relabel p x) = permutationSign p * (0 : ConfigurationL2 N M) x
    rw [hx, hp]
    simp

theorem smul_mem_oscillatorGraph {ωx ωy : ℝ} {z : OscillatorGraphSpace N M}
    (a : ℝ) (hz : z ∈ oscillatorGraph ωx ωy) : a • z ∈ oscillatorGraph ωx ωy := by
  have hstate := Lp.coeFn_smul a z.1
  have hpair (u : ConfigurationL2 N M) (f : Configuration N M → ℝ) :
      (∫ x, (a • u) x * f x) = a * (∫ x, u x * f x) := by
    rw [← integral_const_mul]
    exact integral_congr_ae ((Lp.coeFn_smul a u).mono fun x hx ↦ by
      change (a • u) x = a * u x at hx
      dsimp
      rw [hx, mul_assoc])
  refine ⟨?_, ?_, ?_⟩
  · intro i φ hφ hc
    change (∫ x, (a • z.1) x * fderiv ℝ φ x (EuclideanSpace.basisFun _ ℝ i)) =
      -(∫ x, (a • z.2.1 i) x * φ x)
    rw [hpair, hpair, hz.1 i φ hφ hc, mul_neg]
  · filter_upwards [hstate, Lp.coeFn_smul a z.2.2, hz.2.1] with x hs hw hp
    change (a • z.2.2) x = a * z.2.2 x at hw
    change (a • z.1) x = a * z.1 x at hs
    change (a • z.2.2) x = Real.sqrt (oscillatorWeight ωx ωy x) * (a • z.1) x
    rw [hw, hs, hp]
    ring
  · intro p
    filter_upwards [hstate, (relabel p).measurePreserving.quasiMeasurePreserving.ae_eq_comp hstate,
      hz.2.2 p] with x hx hp hsign
    change (a • z.1) (relabel p x) = a * z.1 (relabel p x) at hp
    change (a • z.1) x = a * z.1 x at hx
    change (a • z.1) (relabel p x) = permutationSign p * (a • z.1) x
    rw [hx, hp, hsign]
    ring

/-- The oscillator graph seen as a real linear subspace of its ambient tuple space. -/
noncomputable def oscillatorGraphSubmodule (ωx ωy : ℝ) :
    Submodule ℝ (OscillatorGraphSpace N M) where
  carrier := oscillatorGraph ωx ωy
  zero_mem' := zero_mem_oscillatorGraph _ _
  add_mem' := by
    intro z y hz hy
    simpa only [neg_one_smul, sub_neg_eq_add] using
      sub_mem_oscillatorGraph hz (smul_mem_oscillatorGraph (-1) hy)
  smul_mem' := fun a _ hz ↦ smul_mem_oscillatorGraph a hz

/-- The L² direct-sum ambient space with the state, finite gradient, and
square-root trap multiplier as components. -/
noncomputable abbrev OscillatorHilbertSpace (N M : ℕ) :=
  WithLp 2 (ConfigurationL2 N M ×
    WithLp 2 (PiLp 2 (fun _ : Fin (N + M) × Fin 2 ↦ ConfigurationL2 N M) × ConfigurationL2 N M))

/-- Read the physical data of the direct-sum Hilbert space in the existing product graph. -/
noncomputable def oscillatorHilbertData (N M : ℕ) :
    OscillatorHilbertSpace N M →L[ℝ] OscillatorGraphSpace N M where
  toFun z := (z.fst, (z.snd.fst.ofLp, z.snd.snd))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    let L := ConfigurationL2 N M
    let D := PiLp 2 (fun _ : Fin (N + M) × Fin 2 ↦ L)
    have hf : Continuous (fun z : OscillatorHilbertSpace N M ↦ z.fst) :=
      WithLp.continuous_fst 2 L (WithLp 2 (D × L))
    have hs : Continuous (fun z : OscillatorHilbertSpace N M ↦ z.snd) :=
      WithLp.continuous_snd 2 L (WithLp 2 (D × L))
    have hg : Continuous (fun z : OscillatorHilbertSpace N M ↦ z.snd.fst.ofLp) :=
      (PiLp.continuous_ofLp 2 _).comp ((WithLp.continuous_fst 2 D L).comp hs)
    have ht : Continuous (fun z : OscillatorHilbertSpace N M ↦ z.snd.snd) :=
      (WithLp.continuous_snd 2 D L).comp hs
    exact hf.prodMk (hg.prodMk ht)

@[simp] theorem oscillatorHilbertData_fst (z : OscillatorHilbertSpace N M) :
    (oscillatorHilbertData N M z).1 = z.fst := rfl

@[simp] theorem oscillatorHilbertData_grad (z : OscillatorHilbertSpace N M) (i : Fin (N + M) ×
    Fin 2) :
    (oscillatorHilbertData N M z).2.1 i = z.snd.fst i := rfl

@[simp] theorem oscillatorHilbertData_trap (z : OscillatorHilbertSpace N M) :
    (oscillatorHilbertData N M z).2.2 = z.snd.snd := rfl

/-- The real Hilbert space of weak derivatives and finite harmonic energy in
the separate antisymmetric sector. -/
noncomputable def oscillatorHilbertGraph (N M : ℕ) (ωx ωy : ℝ) :
    Submodule ℝ (OscillatorHilbertSpace N M) :=
  (oscillatorGraphSubmodule ωx ωy).comap (oscillatorHilbertData N M).toLinearMap

theorem isClosed_oscillatorHilbertGraph (ωx ωy : ℝ) :
    IsClosed (oscillatorHilbertGraph N M ωx ωy : Set (OscillatorHilbertSpace N M)) :=
  IsClosed.preimage (oscillatorHilbertData N M).continuous (isClosed_oscillatorGraph ωx ωy)

noncomputable instance completeSpace_oscillatorHilbertGraph (ωx ωy : ℝ) :
    CompleteSpace (oscillatorHilbertGraph N M ωx ωy) :=
  (isClosed_oscillatorHilbertGraph ωx ωy).completeSpace_coe

/-- The state projection used to read actual L² weak solutions. -/
noncomputable def oscillatorHilbertState (N M : ℕ) (ωx ωy : ℝ) :
    oscillatorHilbertGraph N M ωx ωy →L[ℝ] ConfigurationL2 N M :=
  (WithLp.fstL 2 ℝ _ _).comp (oscillatorHilbertGraph N M ωx ωy).subtypeL

@[simp] theorem oscillatorHilbertState_apply {ωx ωy : ℝ} (z : oscillatorHilbertGraph N M ωx ωy) :
    oscillatorHilbertState N M ωx ωy z = z.val.fst := rfl

theorem oscillatorHilbertState_mem_formDomain {ωx ωy : ℝ} {w : KatoPlane → ℝ}
    (hrel : PhysicalRelativePairBound N M w) (z : oscillatorHilbertGraph N M ωx ωy) :
    oscillatorHilbertState N M ωx ωy z ∈ physicalFormDomain ωx ωy w := by
  rw [physicalFormDomain_eq_oscillatorFormDomain hrel]
  exact mem_oscillatorFormDomain_iff.mpr ⟨oscillatorHilbertData N M z, z.property, rfl⟩

theorem exists_oscillatorHilbertState_eq {ωx ωy : ℝ} {w : KatoPlane → ℝ}
    (hrel : PhysicalRelativePairBound N M w) {u : ConfigurationL2 N M}
    (hu : u ∈ physicalFormDomain ωx ωy w) :
    ∃ z : oscillatorHilbertGraph N M ωx ωy, oscillatorHilbertState N M ωx ωy z = u := by
  rw [physicalFormDomain_eq_oscillatorFormDomain hrel] at hu
  obtain ⟨z, hz, rfl⟩ := mem_oscillatorFormDomain_iff.mp hu
  exact ⟨⟨WithLp.toLp 2 (z.1, WithLp.toLp 2 (WithLp.toLp 2 z.2.1, z.2.2)), hz⟩, rfl⟩

theorem oscillatorHilbertData_norm_comparison (z : OscillatorHilbertSpace N M) :
    oscillatorGraphEnergy (oscillatorHilbertData N M z) ≤ ‖z‖ ^ 2 ∧
      ‖z‖ ^ 2 ≤ 2 * oscillatorGraphEnergy (oscillatorHilbertData N M z) := by
  unfold oscillatorGraphEnergy
  rw [WithLp.prod_norm_sq_eq_of_L2 z, WithLp.prod_norm_sq_eq_of_L2 z.snd, PiLp.norm_sq_eq_of_L2]
  simp only [oscillatorHilbertData_fst, oscillatorHilbertData_grad, oscillatorHilbertData_trap]
  have hgrad : 0 ≤ ∑ i, ‖z.snd.fst i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor <;> linarith only [hgrad, sq_nonneg ‖z.fst‖, sq_nonneg ‖z.snd.snd‖]

end C187.PassB

end
