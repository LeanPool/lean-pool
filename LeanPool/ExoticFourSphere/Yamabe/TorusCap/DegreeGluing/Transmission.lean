/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DegreeGluing.Definitions
public import LeanPool.ExoticFourSphere.Yamabe.Localization.ExteriorConditions
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Cigar.TransmissionIdentities

/-! Translating guarded solutions between the transmission and localization problems. -/

namespace ExoticFourSphere

public section
noncomputable section

namespace Yamabe.TorusCap.DegreeGluing
open Manifolds Monopole Gauge Cigar

theorem mem_txSol_iff {E C : InteriorProblem traceAction} {t : TorusAngles} {h : ℝ}
    {U : Set (E.Configurations × C.Configurations)} {z : E.Configurations × C.Configurations} :
    z ∈ transmissionSolutions t E C h U ↔
      z ∈ U ∧ E.equation z.1 = 0 ∧ C.equation z.2 = 0 ∧ transmissionRow t h (E.traceMap z.1,
        C.traceMap z.2) = 0 := by
  change z ∈ U ∧ ((E.equation z.1, C.equation z.2), transmissionRow t h (E.traceMap z.1,
    C.traceMap z.2)) = ((0, 0), 0) ↔ _
  rw [Prod.mk.injEq, Prod.mk.injEq, and_assoc]

variable {s : CountTransfer} {e : FramedBundle s.exterior Tor3 SpinGaugeGroup} [Fact
  (e.bundle.Regular ⊤)]
variable {ρ : ℝ} {t : TorusAngles}

theorem admitted_iff {x : (outside s e).Configurations} :
    (outsideData s e ρ).Admitted t x ↔ Localization.Seam.ExteriorSolution s e ρ t x := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₁, h₂, h₃, h₄⟩
  · intro h
    exact ⟨h.memAlcove, h.strictBounds, h.sol, h.seam⟩

theorem transmission_iff {p : Slope} {h : ℝ}
    {z : (outside s e).Configurations × (capAt p t).Configurations}
    (hh : h ∈ Set.Icc 0 1) :
    z ∈ transmissionSolutions t (outside s e) (capAt p t) h (transmissionDomain s e ρ p t) ↔
      Localization.Seam.TransmissionSolution s e ρ p t h z.1 z.2 := by
  rw [mem_txSol_iff, transmissionRow_eq_zero]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨hh, h₁, h₂, h₃, h₄⟩
  · intro h
    exact ⟨h.strictBounds, h.solvesExterior, h.solvesCap, h.seam⟩

end Yamabe.TorusCap.DegreeGluing

end

end

end ExoticFourSphere
