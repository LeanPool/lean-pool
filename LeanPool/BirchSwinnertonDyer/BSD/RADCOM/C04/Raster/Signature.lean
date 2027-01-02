/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Raster.Listed
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.FA.Diagram
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Jet.Launch
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.World

/-!
# First diagram service
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open Jet FA Filter

/-- First tapes for one triple. -/
structure Scene where
  /-- The curve of the scene. -/
  E : Curve
  /-- The triple of positive integers fixed for the scene. -/
  p : Triple
  /-- The sequence of first tapes. -/
  T : ℕ → First
  valid (n) : (T n).Valid
  /-- The number of copies at each index `n`, entering the weight formula. -/
  copies : ℕ → ℕ
  weight (n i) :
    (T n).M.val i = (Tape.n i * p.R)^p.g * p.W * Module.finrank ℚ (T n).K * copies n
  /-- The stage of the packet field used at each index. -/
  stage : ℕ → ℕ
  field (n) : (T n).K = E.packetField (stage n)
  stage_top : Tendsto stage atTop atTop
  big_top : Tendsto (fun n => (T n).big) atTop atTop

/-- A page for each system of the scene, indexed by `n`. -/
abbrev Scene.Pages (s : Scene) := ∀ n, Page (s.T n) s.E (Fin s.p.g)

/-- Initial pages with the first diagram conclusion in any outer ultralimit. -/
def Success (s : Scene) (P : s.Pages) (t : Tariff s.E) : Prop :=
  (∀ n, (P n).Initial s.p.W s.p.R (s.stage n)) ∧
  ∀ {Ω : Type} (U : Ultrafilter Ω) (k n : Ω → ℕ),
    Tendsto k U atTop →
    (∀ f : ℕ → ℕ, ∀ᶠ i in U, f (k i) ≤ n i) →
    ∀ X : First.World U (fun i => s.T (n i)) (fun i => (P (n i)).dim) s.p.W,
      ∃ D : Diagram s.E X.L,
        D.Valid s.p X.cost X.delta
          (Listed (fun m => (P m).tuner s.p.W s.p.R) s.p.W k n X.cone) t

/-- For every price constant there are valid tariffs such that every scene priced by it admits
successful pages. -/
class FirstDiagramThm : Prop where
  success {C : ℝ} (hC : 0 < C) :
    ∃ t : ∀ E, Tariff E, (∀ E, (t E).Valid) ∧
    ∀ s : Scene, (∀ n, (s.T n).Price C) →
      ∃ P : s.Pages, Success s P (t s.E)

end OAI.NumberTheory.BSD.RADCOM.C04.Raster
