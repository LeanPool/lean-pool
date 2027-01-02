/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Frame.Ops
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Label.SheetDefs
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Disintegration of frames -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SF

open Filter MeasureTheory Set Sheet
open scoped Topology ENNReal

/-- The joint label, natural in ready frames, in any copy cloud. -/
structure Disintegration (T : Tower) (C : Sheet) [C.Length] [C.Ranked] [C.Linear KB]
    [C.Tensor] where
  /-- The joint label of a frame in the cloud of the copy set `c`. -/
  label (c : Set ℕ) (F : Frame T C) : Label (F.obj 0).End Sample
  ent {c} {F : Frame T C} : F.Ready (cloud c) → ∀ s,
    F.Ent (cloud c) F ((label c F).proj s)
  intertwines {c} {F G : Frame T C} {f} : F.Ready (cloud c) → G.Ready (cloud c) →
    F.Ent (cloud c) G f → (label c F).Intertwines (label c G) f
  integrable {c} {F : Frame T C} : F.Ready (cloud c) → ∀ W,
    Integrable (fun s : Sample ↦ s.v W) (label c F).law
  integral {c} {F : Frame T C} {W} : F.Ready (cloud c) → Good (cloud c) W →
    ∫ s : Sample, s.v W ∂(label c F).law = F.r W
  realized {c} {F : Frame T C} {s : Sample} : F.Ready (cloud c) →
    s ∈ (label c F).law.support → s.Realized T C (cloud c)
  pure {c} {F : Frame T C} : F.Pure (cloud c) →
    label c F = .const _ (F.sample (cloud c))
  trim {c c'} {F : Frame T C} : F.Ready (cloud c) → c' ⊆ c →
    label c' F = (label c F).map (fun s ↦ s.trim (cloud c'))
  recopy {c} {F : Frame T C} : F.Ready (cloud c) → ∀ g : Equiv.Perm ℕ,
    (label (g ⁻¹' c) (F.recopy g)).Same ((label c F).map (fun s ↦ s.recopy g))
  tensor {c} {F : Frame T C} : F.Ready (cloud c) → ∀ X,
    label c (F.tensor X) = (label c F).tensorRight X
  /-- Splitting auxiliary; independent of the label. -/
  split {Ω} {F : Frame T C} {e} : F.Ready Ω → F.Ent Ω F e → e ⊚ e = e →
    ∃ (G : Frame T C) (i p : C.Arr), G.Ready Ω ∧
      G.Ent Ω F i ∧ F.Ent Ω G p ∧ p ⊚ i = (G.obj 0).id ∧ i ⊚ p = e

end OAI.NumberTheory.BSD.RADCOM.SF
