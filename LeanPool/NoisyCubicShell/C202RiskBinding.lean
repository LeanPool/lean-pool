/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.C202ThermalBinding
public import LeanPool.NoisyCubicShell.U1.CubicSelectedThreshold

/-! # Risk Binding -/

public section

namespace C202
open Filter
open scoped Topology


theorem sum_with_complete_carriers (α : Type*) (i j : Fintype α) (f g : α → ℝ)
    (h : ∀ a, f a = g a) :
    @Finset.sum α ℝ _ (@Finset.univ α i) f = @Finset.sum α ℝ _ (@Finset.univ α j) g :=
  by
  refine Finset.sum_congr ?_ (fun a _ => h a)
  apply Finset.ext
  intro a
  exact ⟨fun _ => @Finset.mem_univ α j a, fun _ => @Finset.mem_univ α i a⟩

theorem decisionRisk_eq_native (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)
    (D : Word R → Bit) : decisionRisk R u δ D = U1.Chi.cubicHaarDecisionRisk R u hu hs δ D :=
  by
  classical
  unfold decisionRisk U1.Chi.cubicHaarDecisionRisk U1.Chi.selectedPhysicalRisk
    U1.OpenFace.bitRisk U1.OpenFace.finiteEventMass
  refine sum_with_complete_carriers _ _ _ _ _ ?_
  intro a
  have hm := heat_eq_native u hu hs (fun p : ↥(packet R) => p.val) a.1
  change
    (if D (detectedWord R a.1 a.2.1 a.2.2) ≠ targetBit R a.1 a.2.1 then latentMass R u δ a
      else 0) =
      _
  unfold latentMass
  rw [hm]
  split <;> split <;>
    first
    | rfl
    | contradiction

theorem bayesRisk_eq_native (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ) :
    bayesRisk R u δ = U1.Chi.cubicSelectedHaarRisk R u hu hs δ :=
  by
  unfold bayesRisk
  apply IsLeast.csInf_eq
  let D :=
    U1.Chi.selectedBestRule Subtype.val (U1.Chi.cubicPacketCenter R)
      (U1.Chi.cubicPacketShell R) u hu hs δ
      (U1.Chi.cubicHaarMass (U1.Chi.cubicPredictionPacket R))
      (U1.Chi.cubicHaarExtend (U1.Chi.cubicPredictionPacket R))
  refine ⟨⟨D, decisionRisk_eq_native R u hu hs δ D⟩, ?_⟩
  rintro _ ⟨d, rfl⟩
  rw [decisionRisk_eq_native R u hu hs]
  exact U1.Chi.selectedBestRule_min _ _ _ _ _ _ _ _ _ d

theorem magnetization_eq_native (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) :
    magnetization u = U1.Chi.selectedMagnetization u hu hs := by
  classical
  unfold magnetization U1.Chi.selectedMagnetization U1.OpenFace.fExpectation
  apply Finset.sum_congr rfl
  intro v _
  rw [heat_eq_native u hu hs]
  rfl

theorem admissible_eq_native (R : ℕ) (u e : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) :
    admissible R u e = U1.Chi.admissibleSquaredBias R u hu hs e :=
  by
  unfold admissible U1.Chi.admissibleSquaredBias
  simp only [bayesRisk_eq_native R u hu hs]

end C202
