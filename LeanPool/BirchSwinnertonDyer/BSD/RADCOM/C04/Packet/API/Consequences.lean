/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.Transport
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Wall.MarkBasic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.API
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Proof.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.TransportProof

/-! # Consequences of `Transport` -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.PacketRF
open Sheet Arr

variable {W U : Coh} {P : GoodSet} {E : Curve} {s : Finset ℕ} {c c' K : ℝ} {T : Tower}

variable [W.Coords] [W.RRegular P]
  {q q' : PacketRF W P E} {f : HMat ℕ → (W.R P).Arr}
  {G D} {m m' : MarkMap T (W.R P)}

lemma Full.iso (h : q.Full s c K) (t : q'.Typed s) (i : q.Iso s q' f) :
    q'.Full s c K where
  toBasic := h.toBasic.iso t i
  K_nonneg := h.K_nonneg
  priceBound _ r := (h.price_iso t i r).le.trans (h.priceBound r)

lemma Agree.basic (e : q.Agree s q') (h : q.Basic s c) : q'.Basic s c :=
  h.iso (e.typed h.typed) (e.iso h.typed)

lemma Agree.full (e : q.Agree s q') (h : q.Full s c K) : q'.Full s c K :=
  h.iso (e.typed h.typed) (e.iso h.typed)

lemma Agree.price (e : q.Agree s q') (h : q.Basic s c) {r : PRTest E} (hr : r.Valid s) :
    q'.price s r = q.price s r :=
  h.price_iso (e.typed h.typed) (e.iso h.typed) hr

lemma Agree.markedOn [T.BasicLaws] (e : q.Agree s q') (a : m.Agree (.rat s) G m')
    (p : (WallDom.rat s).MarkClosed G) (t : q.Typed s) (h : q.MarkedOn s G D m) :
    q'.MarkedOn s G D m' :=
  h.iso p t (e.typed t) (e.iso t) (a.typed p e.wall h.laws.typed) (a.intertwine h.laws.typed)

lemma Full.plus (h : q.Full s c K) (h' : q'.Full s c' K) :
    (q.plus q').Full s (c + c') K where
  toBasic := h.toBasic.plus h'.toBasic
  K_nonneg := h.K_nonneg
  priceBound _ r := by
    rw [h.price_plus h'.toBasic r, add_mul]
    exact add_le_add (h.priceBound r) (h'.priceBound r)

lemma Full.right (h : q.Full s c K) (Y : W.N.Ob) :
    (q.right Y).Full s (c * Y.rk) K where
  toBasic := h.toBasic.right Y
  K_nonneg := h.K_nonneg
  priceBound _ r := by
    rw [h.price_right Y r, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (h.priceBound r) Y.rk_nonneg

variable [U.Coords] [U.RRegular P]
  (F : W.Strong U) [F.Coords]

lemma Basic.map (h : q.Basic s c) : (q.map F).Basic s c :=
  (Transport.basic_map_iff F h.typed).mpr h

lemma MarkedOn.map [T.BasicLaws] (h : q.MarkedOn s G D m)
    (p : (WallDom.rat s).MarkClosed G) (t : q.Typed s) :
    (q.map F).MarkedOn s G D (m.map (F.rf P)) :=
  (Transport.mark_map_iff F p t h.laws.typed).mpr h

lemma Iso.map (i : q.Iso s q' f) (t : q.Typed s) (t' : q'.Typed s) :
    (q.map F).Iso s (q'.map F) (fun A => (F.rf P).arr (f A)) :=
  (Transport.iso_map_iff F t t' (fun _ a => i.wall.on a)).mpr i

lemma Full.map (h : q.Full s c K) : (q.map F).Full s c K where
  toBasic := h.toBasic.map F
  K_nonneg := h.K_nonneg
  priceBound _ r := (h.price_map F r).le.trans (h.priceBound r)

lemma full_map_iff (t : q.Typed s) : (q.map F).Full s c K ↔ q.Full s c K := by
  refine ⟨fun h => ?_, Full.map F⟩
  have b := (Transport.basic_map_iff F t).mp h.toBasic
  exact ⟨b, h.K_nonneg, fun _ r => (b.price_map F r).ge.trans (h.priceBound r)⟩

end OAI.NumberTheory.BSD.RADCOM.PacketRF
