/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143PalomarModel
public import LeanPool.BoseHubbardRootIdentification.C143TheoremOne

/-! Exact cap and limit binding from the standalone observation surface to C143. -/

@[expose] public section

noncomputable section
namespace C143Palomar

open Filter
open scoped BigOperators Matrix Matrix.Norms.Operator

universe u

namespace NativeBridge

open AbPhLean.C143PhysicalHistory
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Finiteness of the standalone cutoff basis used in the observation bridge. -/
local instance (Q : ℕ) : Fintype (C143Palomar.Occ V Q) := by
  classical
  change Fintype {m : Option V → Fin (Q + 1) // ∑ i : Option V, (m i).val ≤ Q}
  exact Subtype.fintype _

/-- Finiteness of the native cutoff basis used in the observation bridge. -/
local instance (Q : ℕ) : Fintype (AbPhLean.C143ActualFiniteFock.Occ V Q) := by
  classical
  change Fintype {m : Option V → Fin (Q + 1) // ∑ i : Option V, (m i).val ≤ Q}
  exact Subtype.fintype _

/-- Translate the three native setting tags into the standalone model. -/
def setting : AbPhLean.C143ActualPermittedAdjointWords.Setting → Setting
  | .k0 => .k0
  | .k1 => .k1
  | .k2 => .k2

/-- Translate the native setting word in its existing chronological order. -/
def word (w : AbPhLean.C143ActualPermittedAdjointWords.Word) : Word := w.map setting

/-- Transport the duration vector along the length equality of the translated word. -/
def times {w : AbPhLean.C143ActualPermittedAdjointWords.Word}
    (t : Fin w.length → ℝ) : Fin (word w).length → ℝ :=
  fun i => t (Fin.cast (by simp [word]) i)

private theorem propagator_eq_native (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (w : AbPhLean.C143ActualPermittedAdjointWords.Word) (t : Fin w.length → ℝ) :
    propagator (settingMatrix Q G J U) (word w) (times t) =
      AbPhLean.C143ActualFiniteFockJets.propagator
        (AbPhLean.C143ActualFiniteFock.settingMatrix Q G J U) w t := by
  induction w with
  | nil => with_unfolding_all rfl
  | cons k w ih =>
    have hTail :
        (fun i : Fin (word w).length => times (w := k :: w) t i.succ) =
          times (w := w) (fun i => t i.succ) := by
      rfl
    let head : Fin (word (k :: w)).length := ⟨0, by simp [word]⟩
    change
      propagator (settingMatrix Q G J U) (word w)
          (fun i : Fin (word w).length => times (w := k :: w) t i.succ) *
        segment (settingMatrix Q G J U (setting k)) (times (w := k :: w) t head) =
      AbPhLean.C143ActualFiniteFockJets.propagator
          (AbPhLean.C143ActualFiniteFock.settingMatrix Q G J U) w (fun i => t i.succ) *
        AbPhLean.C143ActualFiniteFockJets.segment
          (AbPhLean.C143ActualFiniteFock.settingMatrix Q G J U k) (t 0)
    rw [hTail, ih]
    cases k <;> with_unfolding_all rfl

/-- The two independently written capped observations evaluate the same matrix. -/
theorem finiteObservation_eq_native (Q B : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (w : AbPhLean.C143ActualPermittedAdjointWords.Word) (useP : Bool) (t : Fin w.length → ℝ) :
    finiteObservation Q B G J U (word w) useP (times t) =
      AbPhLean.C143ActualFiniteFockJets.signal Q G J U w
        (AbPhLean.C143UncappedReconstruction.finiteReadout (V := V) Q B useP)
        (fun i => J * t i) := by
  have hTime : (fun i => J * times t i) = times (w := w) (fun i => J * t i) := rfl
  unfold finiteObservation AbPhLean.C143ActualFiniteFockJets.signal
  rw [hTime, propagator_eq_native]
  cases useP <;> with_unfolding_all rfl

/-- The cap-limit values in the surface are the literal bounded root measurements. -/
theorem observation_eq_native (B : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 < J) (hU : 0 < U) (w : AbPhLean.C143ActualPermittedAdjointWords.Word)
    (useP : Bool) (t : Fin w.length → ℝ) :
    observation B G J U (word w) useP (times t) =
      literalSignal J U hJ.le hU G B w useP t := by
  have h := finiteObservation_tendsto_literal B G J U hJ hU w useP t
  unfold observation
  exact (h.congr' (Eventually.of_forall fun Q =>
    (finiteObservation_eq_native Q B G J U w useP t).symm)).limUnder_eq

end NativeBridge

/-- The global two-bounded-readout implication, stated on the standalone model. -/
theorem rooted_isomorphism_of_readout_equality
    {V : Type u} [Fintype V] (G G' : SimpleGraph (Option V))
    (hG : G.Connected) (hG' : G'.Connected) (J U : ℝ)
    (hJ : 0 < J) (hU : 0 < U) (hEqual : GlobalReadoutEquality G G' J U) :
    Nonempty (RootedIso G G') := by
  apply AbPhLean.C143TheoremOne.rootedIso_of_equal_observations G G' hG hG' J U hJ hU
  intro B hB w useP t ht
  have hMeasures := hEqual B hB (NativeBridge.word w) useP (NativeBridge.times t)
    (fun i => ht (Fin.cast (by simp [NativeBridge.word]) i))
  rw [NativeBridge.observation_eq_native B G J U hJ hU w useP t,
    NativeBridge.observation_eq_native B G' J U hJ hU w useP t] at hMeasures
  exact congrArg (fun z : ℂ => (z.re : ℂ)) hMeasures

end C143Palomar
