/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.API
import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Arithmetic
import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Prices
import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Strip
import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Volume
import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Reduction
import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Comparison
import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Bridge.PF
import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Apply.Arch

/-!
# Aggregate proof

See Guide (T) and Guide (TSystem).
-/

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open NumberField

open scoped Classical in
/-- Assemble a system from exact and thermal prices. -/
def make {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    {H : ExactPrice Site K} (τ : ∀ {t : ℝ} (ht : 0 < t), Thermal H big ht) : System K where
  H := H
  localLaw := fun v => fun ht => (τ ht).localLaw v
  good := fun v => fun ht =>
    Law.good_of_backing _ (fun _ hp => ⟨((τ ht).compatible v _ hp).backing⟩)
      (fun hv hs => (τ ht).stationary_score v hv hs)
  upper_score_fin := fun v => fun hv => fun ht => fun hvw => fun _ => fun T =>
    (τ ht).upper_score_fin v hv hvw _ T
  upper_fin := fun _ => fun hv => fun ht => fun hg => (τ ht).upper_fin hv hg
  upper_inf := fun _ => fun hv => fun ht => fun hg => (τ ht).upper_inf hv (big_dense _ hv) hg
  pf := fun ht => fun r => fun hS => fun hg => fun hs => fun hi => fun tile =>
    (τ ht).pf r hS hg hs hi tile
  realized ht := ⟨τ ht, fun _ => Law.matches_prob _⟩

open scoped Classical in
instance systems : SystemAPI where
  exists_system K _ _ _ := by
    obtain ⟨H, p⟩ := extended K Site (by rw [Width.finrank_site]; decide)
    exact ⟨make (H := H) (fun ht => (p _ ht).some)⟩

open scoped Classical in
/-- Price theorems and full toolkit, unconditional. -/
public instance api : API where
  toTargetAPI := ⟨arithmetic, extended⟩
  toSystemAPI := systems
  toWidthAPI := inferInstance
  toScoreAPI := inferInstance
  toGetsAPI := inferInstance
  toVolAPI := inferInstance
  toStripAPI := inferInstance
  toReductionAPI := inferInstance
  toFeeAPI := inferInstance

end OAI.NumberTheory.HeckeWeil.T
