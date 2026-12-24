/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.Amplitude
public import LeanPool.AtiyahSinger.Analysis.MixedJetContinuity

/-!
# Mixed jets of continuous smooth families

Public module ID: M0799.

Joint continuity of full jets in the spatial and frequency variables implies
continuity of the original mixed amplitude derivatives.
Fixed continuous-linear restrictions of jets and permutations of
product coordinates preserve the same family. No derivative in the external
topological parameter is taken.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Set Topology
open scoped ContDiff


/-- Joint full-jet continuity implies continuity of every original mixed amplitude derivative. -/
theorem continuous_amplitudeDerivative_of_continuous_jets
    {T : Type*} [TopologicalSpace T] {n r s : ℕ}
    (a : T → AmplitudeFunction n r s)
    (ha : ∀ t, ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦ a t z.1.1 z.1.2 z.2))
    (hjets : ∀ l : ℕ, Continuous
      (fun p : T × ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
          EuclideanSpace ℝ (Fin n)) ↦ iteratedFDeriv ℝ l
        (fun z ↦ a p.1 z.1.1 z.1.2 z.2) p.2)) (i j k : ℕ) :
    Continuous
      (fun p : T × ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        EuclideanSpace ℝ (Fin n)) ↦ amplitudeDerivative (a p.1) i j k p.2.1.1 p.2.1.2 p.2.2) := by
  let X := EuclideanSpace ℝ (Fin n)
  let f (t : T) (z : (X × X) × X) := a t z.1.1 z.1.2 z.2
  let f₁ (t : T) (z : (X × X) × X) := iteratedFDeriv ℝ k (fun ξ ↦ f t (z.1, ξ)) z.2
  have hf : HasContinuousJetFamily f := ⟨ha, hjets⟩
  have h₁ : HasContinuousJetFamily f₁ := hf.partialDerivative k
  let P₁ : ((X × X) × X) →L[ℝ] ((X × X) × X) := {
    toFun := fun z ↦ ((z.1.1, z.2), z.1.2)
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl
    cont := by fun_prop }
  have hp₁ := h₁.comp P₁
  let f₂ (t : T) (z : (X × X) × X) :=
    iteratedFDeriv ℝ j (fun y ↦ f₁ t (P₁ (z.1, y))) z.2
  have h₂ : HasContinuousJetFamily f₂ := hp₁.partialDerivative j
  let P₂ : ((X × X) × X) →L[ℝ] ((X × X) × X) := {
    toFun := fun z ↦ ((z.2, z.1.1), z.1.2)
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl
    cont := by fun_prop }
  have hp₂ := h₂.comp P₂
  let f₃ (t : T) (z : (X × X) × X) :=
    iteratedFDeriv ℝ i (fun x ↦ f₂ t (P₂ (z.1, x))) z.2
  have h₃ : HasContinuousJetFamily f₃ := hp₂.partialDerivative i
  have hc' := h₃.continuous
  exact hc'.comp (continuous_fst.prodMk
    ((continuous_snd.snd.prodMk continuous_snd.fst.snd).prodMk continuous_snd.fst.fst))

end AtiyahSinger
