/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.SepCasting
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.SepCast
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.SepMix
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralLinear
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.CutProof
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Recognition
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.ScoreProof

/-!
# Clear witness lifts to neutral separation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open OAI.NumberTheory.HeckeWeil AR G Sheet

theorem ClearHas.has {W : Coh} [W.Strict] [W.C.Linear ℚ] [W.G.Linear ℚ]
    {r : Request} (h : ClearHas r W) : Has r W.N := by
  let : W.νη.StrictAdd := inferInstanceAs (W.η.comp W.NIncl).StrictAdd
  obtain ⟨B, x, hb, h, hx⟩ := h
  let A := B.narrow hb
  let R := (row A r.D).total
  have hr : R.widen = (row B r.D).total := W.NIncl.ob_stack _ (fun _ => W.NIncl.dom_all _)
  refine CatMeets.lift ⟨inferInstance⟩ ⟨inferInstance⟩ (W.νη.link A) (y := x) ?_ ?_
  · rw [W.νη.tgt_link (W.νη.dom_all _)]
    exact hx
  · intro i
    obtain ⟨U,hu,e⟩ := (W.clear_iff_νη R (x i)).mp (hr.symm ▸ h i)
    have hlink : W.νη.link R = rowLink (W.νη.link A) r.D :=
      W.νη.link_stack _ (fun _ => W.νη.dom_all _)
    refine ⟨U, ?_⟩
    rw [← hlink, W.νη.link_cut (W.νη.dom_all R) hu, e]

instance casting_proof : Casting where
  catSep h s r hr := (h.clear_aux rowBridge s r hr).has

end OAI.NumberTheory.BSD.RADCOM.Sep
