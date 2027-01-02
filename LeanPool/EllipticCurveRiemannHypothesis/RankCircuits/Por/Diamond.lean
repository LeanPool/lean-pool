/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Por.Split

/-! # The diamond inequality for splits and rebates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo

open HX

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC}
variable {B A R D Q L V E : C.Obj} {P : Board G}
variable {b : Body P B} {a : Body P A} {r : Body P R} {q : Body P Q}
         {l : Body P L} {v : Body P V}
variable {f : B ⟶ₕ A} {g : A ⟶ₕ D} {m : B ⟶ₕ L} {n : L ⟶ₕ E}

lemma diamond (s : Split b a r f) (h : Rebate a g q)
    (k : Bridge b l m) (z : Rebate l n v)
    (le : (g.comp f).ker ≤ (n.comp m).ker) (i) :
    l.energy i - v.energy i ≤ₐ[P.prec] b.energy i - r.energy i - q.energy i := by
  have d : l.energy i + r.energy i + q.energy i ≤ₐ[P.prec] b.energy i + v.energy i := by
    apply ((l.fluidity.add r.fluidity).add q.fluidity).le (b.fluidity.add v.fluidity)
    intro p j t u
    trop [s.head.refund_lower g p j t u,k.refund_upper n p j t u,
      s.rebate p j t u,h p j t u,z p j t u,b.refund_mono le p j t u]
  trop

end OAI.NumberTheory.RankCircuits.Por
