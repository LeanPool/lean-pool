/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.BareTheory
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Extension.Slide.Add
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Extension.Slide.Boost
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Extension.Slide.Sat
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Envelope.ChartTheory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
SlideTheory service.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Coh Filter Topology
namespace Diag
universe u

section
variable {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {G : QGroup} {F : W.Strong V} {L : Joint U V D}
  {Φ : CoreAction W G} [Φ.Optimal]

variable [FreeUl U] [Pack.Theory.{u}]

theorem mul_seed {P Q : Pack F L} {t : Seed F L G} {c d B C}
    (h : Bare Φ c P B) (k : t.Shows Φ d Q C) :
    Bare Φ (c+d) (P*Q) (B*C) := by
  obtain ⟨s, hs⟩ := h.exists_slide
  exact (hs.boost k).bare

theorem bare_seed {t : Seed F L G} {c P B} (k : t.Shows Φ c P B) : Bare Φ c P B := by
  have h : Bare Φ 0 (1 : Pack F L) 1 := Pack.NL.one.bare_blank
  simpa only [zero_add, one_mul] using mul_seed h k

end

public instance provideSlide [Pack.Theory.{u}] : SlideTheory.{u} where
  ops _ _ _ _ _ _ := {
    plus := Slide.Shows.addDiag
    sat h hw w := ⟨h.bare_pre hw w, h.bare_post hw w⟩
    of_isom h n f e := h.isoDiag n f e
    move h k := h.moveDiag k
    bare := bare_seed
    mul_seed := mul_seed
  }

end Diag

end OAI.NumberTheory.BSD.RADCOM
