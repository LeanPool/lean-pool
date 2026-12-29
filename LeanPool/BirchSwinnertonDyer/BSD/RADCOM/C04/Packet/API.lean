/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.Transport
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Wall.MarkBasic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Flat.Consequences

/-!
# Derived API for transport
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.PacketRF
open Sheet Arr

variable {W U : Coh} {P : GoodSet} {E : Curve} {s : Finset ℕ} {c c' K : ℝ} {T : Tower}

lemma Core.typed [W.Zonal] [W.RRegular P] {q : PacketRF W P E} (h : q.Core s c) :
    q.Typed s :=
  ⟨h.wall.laws.typed, h.le⟩

section Agreement
variable [W.Here] [W.RRegular P] {q q' q'' : PacketRF W P E} {f k : HMat ℕ → (W.R P).Arr}

lemma Agree.refl (q : PacketRF W P E) (s) : q.Agree s q :=
  ⟨.refl .., by intros; rfl⟩

lemma Agree.symm (h : q.Agree s q') : q'.Agree s q :=
  ⟨h.wall.symm, fun a v _ _ _ _ => (h.cut a v ..).symm⟩

lemma Agree.trans (h : q.Agree s q') (i : q'.Agree s q'') : q.Agree s q'' :=
  ⟨h.wall.trans i.wall, fun a v _ _ _ _ => (h.cut a v ..).trans (i.cut a v ..)⟩

lemma Agree.typed (h : q.Agree s q') (t : q.Typed s) : q'.Typed s where
  wall := h.wall.typed (WallDom.axes_closed ..) t.wall
  le a v B w g b := by
    rw [← h.cut a v]
    unfold gS S rf
    rw [← h.wall.X a]
    exact t.le a v ..

lemma Agree.iso (h : q.Agree s q') (t : q.Typed s) :
    q.Iso s q' (fun A => (q.X A).id) where
  wall := h.wall.iso t.wall
  cut_eq a v B w g b := by
    rw [Map.arr_idT, Ob.map_id, ← h.cut a v]
    exact inf_eq_left.mpr (t.le a v ..)

lemma Iso.refl (t : q.Typed s) : q.Iso s q (fun A => (q.X A).id) :=
  (Agree.refl ..).iso t

lemma Iso.congr (i : q.Iso s q' f)
    (e : ∀ ⦃A⦄, (WallDom.rat s).Valid A → f A = k A) : q.Iso s q' k where
  wall := i.wall.congr (WallDom.axes_closed ..) e
  cut_eq a v B w g b := by rw [← e a, i.cut_eq a v]

lemma Iso.trans (i : q.Iso s q' f) (j : q'.Iso s q'' k) :
    q.Iso s q'' (fun A => k A ⊚ f A) where
  wall := i.wall.trans j.wall
  cut_eq a v B w g b := by
    rw [Map.arr_compT _ ((i.wall.on a).tgt.trans (j.wall.on a).src.symm),
      map_comp, i.cut_eq a v, j.cut_eq a v]

lemma Iso.symm (i : q.Iso s q' f) (t : q.Typed s) (t' : q'.Typed s) :
    q'.Iso s q (fun A => (f A).inv) where
  wall := i.wall.symm (WallDom.axes_closed ..) t.wall t'.wall
  cut_eq a v B w g b := by
    rw [← i.cut_eq a v, ← map_comp, ← Map.arr_compT _ (by wt), (i.wall.iso a).inv_comp,
      (i.wall.on a).src, Map.arr_idT, Ob.map_id]
    exact inf_eq_left.mpr (t.le a v ..)

end Agreement

variable [W.Coords] [W.RRegular P]
  {q q' : PacketRF W P E} {f : HMat ℕ → (W.R P).Arr}
  {G D} {m m' : MarkMap T (W.R P)}

variable [U.Coords] [U.RRegular P]
  (F : W.Strong U) [F.Coords]

end OAI.NumberTheory.BSD.RADCOM.PacketRF
