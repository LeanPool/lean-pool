/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Stage.Variation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Var.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Site.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.PreRaw.Gateway
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.RunOK
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Assembly.Beta
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Match.Request
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FullScale

/-! # Assembly service class -/

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet C11

/-- The hypothesis that a kit with sites and suitable laws, mapped to a suitable sheet by `Φ`,
admits the requested assembly. -/
public class Assembly : Prop where
  request (s : Kit)
      [s.N.Linear KB] [s.N.Complete] [s.N.FullScale]
      [s.Law] [s.FirstVar] [s.Recovery] [s.EndpointLaw] [s.Var]
      (hs : s.HasSites)
      {G : Sheet}
      [G.Ab] [G.Tensor] [G.Rectangle] [G.Biexact] [G.Length] [G.Complete]
      [G.ProductLength] [G.Linear KB]
      (Φ : s.N.Map G)
      [Φ.Total] [Φ.PP] [Φ.Sym] [Φ.LengthPreserving] [Φ.Linear KB]
      (gd : Guard G)
      (h : ∀ r : Root s, ∃ (S : Slots Φ) (E : SlotEval r Φ),
        S.Law ∧ E.Natural S ∧ E.RunOK S ∧ S.Gateway s.beta gd)
      {ε : ℝ} (hε : 0 < ε) :
    StageA.Request G s.N s.beta ε gd

end OAI.NumberTheory.BSD.RADCOM.C10
