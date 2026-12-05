/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Chambers.LabelFacts
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.SlopeLabels
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Chambers.Chamber

/-!
# Slope: Slope Facts
-/

namespace ExoticFourSphere

public section
namespace Yamabe.TorusCap.Slope
open Yamabe.Monopole Yamabe.TorusCap.Chambers

theorem labels_subset (p : Slope) : p.labels ⊆ grid := by
  cases p with
  | old => exact labels₂_subset
  | new => exact labels₃_subset

theorem labels_subset_alcove (p : Slope) : p.labels ⊆ alcove :=
  fun _ h => (p.labels_subset h).1

theorem finite_labels (p : Slope) : p.labels.Finite :=
  finite_grid.subset p.labels_subset

theorem labels_nonempty (p : Slope) : p.labels.Nonempty := by
  cases p with
  | old => exact ⟨_, active₂_mem⟩
  | new => exact ⟨_, active₃_mem⟩

theorem res_labels {p : Slope} {t : TorusAngles} (ht : t ∈ p.labels) : t.res = ∅ := by
  cases p with
  | old => exact res_labels₂ ht
  | new => exact res_labels₃ ht

end Yamabe.TorusCap.Slope

end

end ExoticFourSphere
