/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Press.Context
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Press.Reads

/-! # Menu windows on worlds -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow

/-- The world `w` windows the context `c`: some menu is priced by the world's table, fits `c`, and
every slot of `c` is keyed by an item of the menu. -/
def Window (F : Frame) (c : Ctx F.C.tokens.Sym) (w : Oracle.World) :=
  ∃ m : F.toPalette.Menu, Inv.Palette.Prices F.extra m (F.reader.table w) ∧
    m.fits c.toSlotList ∧
    (∀ i, ∃ t ∈ m.keys, c.slot i = .key t)

theorem Window.db {F : Frame} {c} {w} (h : Window F c w) :
    Db.Local (F.reader.table w) c (F.s.M : ℝ)⁻¹ :=
  let ⟨_,p,e,_⟩ := h
  p.supports c e

variable {z : Input} {c : Stage z}

/-- The internal form of `Window F c w` for the stage `c` and worlds `w`. -/
@[internal] def window (c : Stage z) (w : Oracle.Worlds) := ★[F := z.f](Window F c w)

theorem Stage.Sound.pure (h : c.Sound) :
    ★[F := z.f](∀ i, ∃ t, F.toPalette.Good t ∧ c.slot i = .key t) := by
  have e (i : c.idx) : ∃ t : Tok z, t.Good ∧ c.atSlot i = t.slot := by
    obtain ⟨t,u,v⟩ := h.awake i; exact ⟨t,u.good,v⟩
  standardize with e; exact e

theorem Stage.Sound.size (h : c.Sound) :
    ★[F := z.f](Fintype.card c.I ≤ F.s.M ∧ c.toSlotList.size ≤ F.s.M ^ 5) := by
  have a : (hcard c.idx : ℝˢ) ≤ z.M := by trop [h.small.mod]
  have b : z.M ≤ z.M ^ 5 := by trop
  fqstd with a b
  rw [Nat.card_eq_fintype_card] at a
  constructor
  · exact_mod_cast a
  · unfold SlotList.size; exact_mod_cast a.trans b

/-- Can ask for this context to have menu-local price laws. -/
theorem Stage.Sound.on (h : c.Sound) : On z (window c) := by
  unfold On
  std_named [F := z.f, p := h.pure, s := h.size]
  classical
  choose t g e using p
  let m : F.toPalette.Menu :=
    { keys := Finset.univ.image t
      card := Finset.card_image_le.trans (by simpa using s.1)
      good := fun x hx => by
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
        exact g i }
  have mem i : t i ∈ m.keys := Finset.mem_image_of_mem t (Finset.mem_univ i)
  refine ⟨.menu m,trivial,fun w hw => ⟨m,hw,⟨s.2,fun i => ?_⟩,fun i => ⟨_,mem i,e i⟩⟩⟩
  rw [e]
  exact .inl (mem i)

end OAI.NumberTheory.EllipticRank.Press
