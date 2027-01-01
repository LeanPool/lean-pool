/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.UzB
public import LeanPool.MandelbrotLocalConnectivity.CoverA

/-!
# `CoverFacts.PlaneUnif` is proved

`planeUnif`: a plane domain that omits two points has a holomorphic universal covering by the unit
disk, in the form `Cusp.Univ`. No hypotheses.
-/

public section

open Set Metric

namespace MLC.Uz

lemma DCov.univ {Y : Set ℂ} {P : ℂ → ℂ} (h : DCov (ball 0 1) P Y) : Cusp.Univ Y P :=
  ⟨h.diff, h.maps, h.der, h.lift⟩

/-- **Uniformization of plane domains.** -/
theorem planeUnif : CoverFacts.PlaneUnif := fun _ hY hYc hYn => by
  obtain ⟨y, hy⟩ := hYc.nonempty
  obtain ⟨P, -, h⟩ := exists_dcov hY hYn hy
  exact ⟨P, h.univ⟩

end MLC.Uz
