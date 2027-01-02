/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.ProductiveService
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.LiftAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Graph.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Window.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.SepStable
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Gaussian.Focus
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Graph.Stable
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Window.Preserve
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.RescaleCost
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Transverse
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.ResetProof

/-! # Stability of productive structures -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR Ent G

variable {P : Type} {ν : P → ℝ}
variable (K : Type) [Field K] (v : P → K → ℝ) (active : P → Prop) (D₀ : ℕ → ℕ)

theorem Productive.stable : Stable (ν := ν) (Productive K v active D₀) :=
  let w := WindowsService.stable (ν := ν)
  let s := Sep.stable (ν := ν) (D₀ := D₀)
  let g := Graph.Service.stable (ν := ν) K v active
  {
    trim h := ⟨w.trim h.windows, s.trim h.sep, g.trim h.graph⟩
    focus h t := ⟨w.focus h.windows t, s.focus h.sep t, g.focus h.graph t⟩
    scaled h c p := ⟨w.scaled h.windows c p, s.scaled h.sep c p, g.scaled h.graph c p⟩
    ultra u _ T h :=
      ⟨w.ultra u T (fun i => (h i).windows),
        s.ultra u T (fun i => (h i).sep), g.ultra u T (fun i => (h i).graph)⟩
    dup h _ := ⟨w.dup h.windows, s.dup h.sep, g.dup h.graph⟩
    reset h := ⟨w.reset h.windows, s.reset h.sep, g.reset h.graph⟩
  }

instance produce : ProductiveService where
  builder {_ ν} s K _ v active D₀ := by
    refine LiftAPI.builder s (Productive.stable K v active D₀) ?_
    intro T h _
    have hs := Productive.stable (ν := ν) K v active D₀
    exact ⟨hs.trim (hs.reset (hs.dup h)), WindowsService.finishable h.windows⟩
  cycle s K _ v active D₀ all := by
    apply LiftAPI.cycle
    intro ι u _ n hn T h
    exact ⟨WindowsService.stable.ultra u T (fun i => (h i).windows),
      Sep.stable.ultra u T (fun i => (h i).sep),
      Graph.Service.ultra u (fun i => (h i).graph) (fun p _ => hn.eventually (all p))⟩

end OAI.NumberTheory.BSD.RADCOM.C02
