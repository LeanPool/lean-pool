/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Compare.SheetSig
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Compare.GradeSig
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Compare.Move
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Graded.EmbedTransfer
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Compare.Grade

/-!
# Applying graded comparison to a Sheet filtration
-/

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Sheet Set OAI.NumberTheory.HeckeWeil.AR

public instance provideCompareSheet : CompareSheet where
  gradeFil := by
    intro C _ _ _ γ inst _ f d h vis vis' β c q hb hc hd hh rd rh hv he hv' s
    have dr := (filters_iff hc d).mp rd
    have hr := (filters_iff hc h).mp rh
    have base {a : Deg C.Cut ℝ} (ha : a.Law)
        (r : (a.comap Subtype.val).ChainReg hc.fchain) :
        (a.comap (fun x : Iic f.base.full => x.val)).EBase := by
      refine ⟨ha.comap _ rfl (fun _ _ => rfl) (fun _ _ => rfl), ?_⟩
      rcases hc.fchain.edge_top with t | ⟨i,t⟩
      · rw [t]; exact ha.bot
      · rw [t]; exact r.hi i
    have vs : Subtype.val ⁻¹' vis' ⊆ hc.embed '' hc.fchain.grOn (Subtype.val ⁻¹' vis) := by
      intro x hx
      obtain ⟨w,v⟩ := hv' x hx x.property
      exact ⟨hc.pullGr x, v, Subtype.ext (hc.embed_pullGr_of_split w)⟩
    rw [show inst = hc.fchain.finite from Subsingleton.elim ..]
    exact fun {_ _ _} => Compare.transfer_one
      (q.grade_charge hb (base hd dr) (base hh hr) dr hr
        (fun x => hv x) (fun x => he x) s)
      (gradeFil_transfer_charge hc d s)
      (gradeFil_transfer_charge hc h s)
      vs

end OAI.NumberTheory.BSD.RADCOM.Deg
