/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.VMark.Ops
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.VMark.MaskPEC

/-!
# Masked events with a vertical spectator

The cut on diagonal widths depends directly on packets, res and masks;
therefore behaves well with tensoring a neutral through vertically, even
as marker actions change.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseV
open Cones

/-- The property that masked event kernels are compatible between two marker phases sharing a
vertical spectator. -/
class SpectatorTheory : Prop where
  masked {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] {P : GoodSet} [W.RRegular P]
    {G} {v : PhaseV T W P G} {G'} {v' : PhaseV T W P G'}
    {y z c c' K K'}
    (hv : v.Valid y c K) (hv' : v'.Valid y c' K')
    (hm : v.Masks y) (hm' : v'.Masks y)
    (good : ∀ p ∈ P, T.E.Good p) (room : VMark.Room .E y z)
    {m : Pairing T.E.dyadic} {B} {e : Event}
    (pair : m.Valid y z) (signed : m.Signed) (he : e.Valid B m.s)
    {A C : HMat ℕ} (ha : A.DP y) (hc : C.DP z)
    {w} {U : Set (Z G)} {U' : Set (Z G')}
    (hU : MeasurableSet U) (hU' : MeasurableSet U')
    (N : W.N.Ob)
    (hq : v'.q = v.q.right N)
    (proj : v'.proj A B w U' = v.proj A B w U * (W.νη.ob N).id) :
    ((v.q.gS A B w).id * (W.νη.ob N).swap (W.η.ob (W.horiz T.E C))).map
      (v'.maskedKer z B w m e U' (A+C)) =
      v.maskedKer z B w m e U (A+C) * (W.νη.ob N).full

end OAI.NumberTheory.BSD.RADCOM.PhaseV
