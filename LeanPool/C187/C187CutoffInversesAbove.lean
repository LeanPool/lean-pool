/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BoundedCutoffForms
public import LeanPool.C187.C187NativeMassAbove

/-! The exact joint trap and pair cutoffs admit weak inverses at one common shift. -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}

local notation "G₀" => oscillatorHilbertGraph N M 0 0
local notation "J₀" => oscillatorHilbertState N M 0 0
local notation "State" => ConfigurationL2 N M
local notation "Bilin" => G₀ →L[ℝ] G₀ →L[ℝ] ℝ

/-- Literal physical readback of the jointly clipped graph form. -/
def jointCutoffGraphPair (ωx ωy g : ℝ) (w : KatoPlane → ℝ) (s : ℝ) (n : ℕ)
    (B : Bilin) : Prop :=
  ∀ x y, B x y =
    (1 / 2 : ℝ) * (∑ i : Fin (N + M) × Fin 2,
      ⟪weakGraphDerivative i x, weakGraphDerivative i y⟫_ℝ) +
    (∫ a, signedTrapPairCutoff (oscillatorWeight ωx ωy)
      (configurationPairWeight w) g n a * J₀ x a * J₀ y a) + s * ⟪J₀ x, J₀ y⟫_ℝ

private theorem jointCutoff_base {w : KatoPlane → ℝ} (hw : Measurable w)
    (hrel : PhysicalRelativePairBound N M w) (ωx ωy g : ℝ) :
    ∃ s₀ > (0 : ℝ), ∀ n : ℕ, ∃ B : Bilin,
      (∀ x y, B x y = B y x) ∧
      (∀ x, (1 / 4 : ℝ) * ‖x‖ * ‖x‖ ≤ B x x) ∧
      jointCutoffGraphPair ωx ωy g w s₀ n B :=
  @exists_uniform_boundedCutoffMassForms N M w hw hrel ωx ωy g

private theorem jointCutoff_shift
    {w : KatoPlane → ℝ} {ωx ωy g s₀ s : ℝ} {n : ℕ} {B : Bilin}
    (hRead : jointCutoffGraphPair ωx ωy g w s₀ n B) (hSym : ∀ x y, B x y = B y x)
    (hLower : ∀ x, (1 / 4 : ℝ) * ‖x‖ * ‖x‖ ≤ B x x) (hs : s₀ ≤ s) :
    ∃ (C : Bilin) (S : State →L[ℝ] G₀),
      jointCutoffGraphPair ωx ωy g w s n C ∧
      (∀ x y, C x y = C y x) ∧
      (∀ x, (1 / 4 : ℝ) * ‖x‖ * ‖x‖ ≤ C x x) ∧
      (∀ f y, C (S f) y = ⟪f, J₀ y⟫_ℝ) := by
  have hq : 0 ≤ s - s₀ := sub_nonneg.mpr hs
  have hMassExists := @exists_native_cutoff_mass_inverse N M 0 0 B hLower hSym (s - s₀) hq
  refine hMassExists.elim fun C hC => hC.elim fun S h => ?_
  refine ⟨C, S, ?_, h.2.1, h.2.2.1, h.2.2.2⟩
  have hMass := h.1
  intro x y
  let L : ℝ := ⟪J₀ x, J₀ y⟫_ℝ
  let P : ℝ := (1 / 2 : ℝ) * (∑ i : Fin (N + M) × Fin 2,
    ⟪weakGraphDerivative i x, weakGraphDerivative i y⟫_ℝ) +
    (∫ a, signedTrapPairCutoff (oscillatorWeight ωx ωy)
      (configurationPairWeight w) g n a * J₀ x a * J₀ y a)
  change C x y = P + s * L
  calc
    _ = B x y + (s - s₀) * L := hMass x y
    _ = (P + s₀ * L) + (s - s₀) * L := congrArg (· + (s - s₀) * L) (hRead x y)
    _ = _ := by ring

theorem exists_jointCutoffInverse_above {w : KatoPlane → ℝ} (hw : Measurable w)
    (hrel : PhysicalRelativePairBound N M w) (ωx ωy g : ℝ) :
    ∃ s₀ > (0 : ℝ), ∀ s ≥ s₀, ∃ (C : ℕ → Bilin) (S : ℕ → State →L[ℝ] G₀),
      (∀ n, jointCutoffGraphPair ωx ωy g w s n (C n)) ∧
      (∀ n x y, C n x y = C n y x) ∧
      (∀ n x, (1 / 4 : ℝ) * ‖x‖ * ‖x‖ ≤ C n x x) ∧
      (∀ n f y, C n (S n f) y = ⟪f, J₀ y⟫_ℝ) := by
  have hBaseExist := @jointCutoff_base N M w hw hrel ωx ωy g
  rcases hBaseExist with ⟨s₀, hs₀, hBase⟩
  refine ⟨s₀, hs₀, fun s hs => ?_⟩
  have hEach (n : ℕ) : ∃ (C : Bilin) (S : State →L[ℝ] G₀),
      jointCutoffGraphPair ωx ωy g w s n C ∧
      (∀ x y, C x y = C y x) ∧
      (∀ x, (1 / 4 : ℝ) * ‖x‖ * ‖x‖ ≤ C x x) ∧
      (∀ f y, C (S f) y = ⟪f, J₀ y⟫_ℝ) := by
    refine (hBase n).elim (fun B h => ?_)
    exact @jointCutoff_shift N M w ωx ωy g s₀ s n B h.2.2 h.1 h.2.1 hs
  choose C S hRead hSym hLower hSol using hEach
  exact ⟨C, S, hRead, hSym, hLower, hSol⟩

end C187.PassB
