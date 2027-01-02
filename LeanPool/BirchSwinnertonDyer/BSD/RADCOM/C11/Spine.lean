/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Stage
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Installer
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.GuardService
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Cal.Stage
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.BToC
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.CToE
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Palette.Provider
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Build.Root
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Cal.Main
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Couple.Provider
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Ferry.Bridge
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.GradeStep.Main
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Guarding.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Palette.Provide

/-! # Spine of the C11 argument -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Diag Filter

instance stage :
    Stage where
  realize {_} hG {_ _ _} _ _ _ _ _ _ {_} _ hs {u} _ {_} δ _ _
      {_ _} _ {_} _ _ r {a β} ha hb {_} hA hg := by
    have hu := FreeUl.le_atTop u
    obtain ⟨S, s, P, _, hv, hst, hg', hp⟩ :=
      AtoB.produce hu (r.worldGuard_valid β) (hA.mono hu) hg
    obtain ⟨hu', D, _, _, _, _, M, N, ν, R, r', _, _, hr, _, _, hf⟩ :=
      Installer.install r u
    refine ⟨_, _, hu', D, inferInstance, inferInstance, N,
      inferInstance, inferInstance, r', ?_⟩
    obtain ⟨w, hw, m, hm, hpad⟩ := BToC.exists_step hG hs hu hr hf hv hst hg'
    obtain ⟨l, hl⟩ := GradeStepTheorem.exists_label hu hv hw
    obtain ⟨A, p, Q, hq⟩ := OpStepTheorem.exists_op hu hv hw hp hl
    have : NeZero (4*a) := ⟨by omega⟩
    obtain ⟨e, he⟩ := CToE.exists_frames hu hv hw hl hq ha hb (Fintype.card_fin (4*a))
    obtain ⟨b, t, hb, ht, hn⟩ := PaletteProvider.palette hw.cen hm hpad (Fin (4*a))
    exact Ferry.Bridge.realize hq.rich he hb ht hn

end OAI.NumberTheory.BSD.RADCOM.C11
