/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.ArrowProof
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.CutProof
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.FormComplete
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.FractionProof
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.PlaceProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Tasks
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Envelope.Tasks
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Chart.CohDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.FreeReplacement
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.RawProof
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.TiltProof
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.BundleProof
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Component
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Envelope.ChartTheory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Envelope.Exists
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.FreeProvider
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! Limit construction service. -/

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet
universe u

variable {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W : ι → Coh} [∀ i, (W i).Core] {V : Coh}

/-- The core structure on the target of an ultralimit. -/
abbrev Ultra.core (L : Ultra U W V) [V.Strict] [V.Metric] [V.G.FreeShape] : V.Core where
  free := inferInstance
  toTiltCompat := L.tiltCompat

namespace Limit

variable [FreeUl U] [V.Core]
theorem complete (L : Ultra U W V) : Complete L := by
  have := L.bundleLaws
  have := Ultra.fractionTheory L
  have := Ultra.cutTheory L
  have := Ultra.ArrowProofs.arrowTheory L
  have := Ultra.PlaceProofs.placeTheory L
  have := Ultra.formTheory L
  exact { formComplete := this, torComplete := V.torComplete }

public instance theory :
    Theory.{u} where
  complete := complete
  exists_over U _ W _ _ _ _ _ _ _ _ _ _ _ _ g _ _ _ _ _ := by
    obtain ⟨O, _, _, P, h⟩ := Ultra.over g
    exact ⟨O, Ultra.core {g := g, Pass := P, passLaw := h}, P, h⟩
  exists_limit U _ W _ := by
    obtain ⟨V, _, _, _, ⟨L⟩⟩ := Ultra.exists_ultra U W
    have := L.core
    exact ⟨V, this, ⟨{complete L with toUltra := L}⟩⟩

end Limit
end OAI.NumberTheory.BSD.RADCOM.Coh
