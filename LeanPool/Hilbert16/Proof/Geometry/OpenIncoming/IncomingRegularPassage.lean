/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.OpenIncoming.Geometry

/-! # Uncentered incoming regular passage data

Source: §2.4, lines 269–280. These are properties of an actual regular passage,
before identifying its moving zero or its orientation. Existence is a separate theorem.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff

namespace Hilbert16.HostCyclicPassage.OpenIncoming
open HostSourceFamily
open Hilbert16Target (Plane)

/-- A smooth scalar passage in the retained physical section coordinate, with
actual supported trajectories. Source: §2.4, lines 269–280. This structure does
not assert that the supplied stable hit maps to zero or that the derivative is
positive. Its data contain no postponed definitions. -/
structure IncomingRegularPassage {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D₀ : HostSectionGaps.Data d T} (G : Geometry D₀) (k : Edge s) where
  /-- Parameter set on which the construction and its identities hold. -/
  parameters : Set (Parameters s)
  /-- Positive coordinate radius of the local chart or passage. -/
  radius : ℝ
  /-- Section map in the source and target coordinates. -/
  map : Parameters s → ℝ → ℝ
  parameters_open : IsOpen parameters
  zero_mem : (0 : Parameters s) ∈ parameters
  parameters_sub : parameters ⊆ G.D.parameters
  radius_pos : 0 < radius
  radius_lt : radius < (G.D.localData (previous k)).crossSection.radius
  smooth : ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ map z.1 z.2)
    (parameters ×ˢ Ioo (-radius) radius)
  map_zero : map 0 0 = 0
  deriv_ne_zero : deriv (map 0) 0 ≠ 0
  trajectory : ∀ p ∈ parameters, ∀ x ∈ Ioo (-radius) radius,
    ∃ (time : ℝ) (path : ℝ → Plane), 0 < time ∧
      IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 time) ∧
      path 0 = (G.D.localData (previous k)).crossSection.parametrization x ∧
      path time = G.H k p (G.u k, map p x) ∧
      ∀ t ∈ Icc 0 time, path t ∈ G.N.incoming k

end Hilbert16.HostCyclicPassage.OpenIncoming
