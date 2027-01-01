/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Mill
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Flux.Rich

/-! # Paint pools and dyes -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

/-- Internal eligibility lists. -/
@[internal] def Book (z : FQ.Input) : NSA.Obj.{0} := ★[F := z.f](F.C.Key → Prop)

/-- Richness data from Stage Broad; used for Cash quotations and prediction. -/
structure Pool (z : FQ.Input) where
  /-- The book of the input `z`, required to be rich. -/
  book : Book z
  rich : ★[F := z.f](Inv.Palette.Rich F.extra book)
  [small : z.G.Small z.Ω]

/-- PP recipe from an ore and two outlet maps. -/
structure Dye (F : FQ.Frame) (B : Shape F.g) where
  /-- The source shape of the dye. -/
  src : Shape F.g
  /-- The bundle of `F.C` over the source shape. -/
  batch : Bundle F.C src
  /-- The target shape of the lock. -/
  trap : Shape F.g
  /-- The output map from the source shape to `B`. -/
  out : src.Hom B
  /-- The lock map from the source shape to the trap shape. -/
  lock : src.Hom trap

/-- The dye `d` is allowed by `book`: every slot key of its batch satisfies `book`. -/
def Dye.Allowed {F : FQ.Frame} {B : Shape F.g} (d : Dye F B) (book : F.C.Key → Prop) :=
  ∀ i, book (d.batch.l.slot i)

/-- Raw PP recipes without the constraints of `Paint`. -/
@[internal] def Raw (z : FQ.Input) (B : z.shapes) : NSA.Obj.{1} :=
  ★[F := z.f](Dye F B)

namespace Pool

/-- PP (positive-primitive) recipe in bounds: ore with lock constraint and output. -/
structure Paint (r : Pool z) (B : z.Reg) where
  /-- The source register of the recipe. -/
  src : z.Reg
  /-- The ore on the source register. -/
  batch : z.Ore src
  /-- The register that is the target of the lock. -/
  trap : z.Reg
  /-- The output map from `src` to `B`. -/
  out : z.Map src B
  /-- The lock constraint map from `src` to `trap`. -/
  lock : z.Map src trap
  fine : z.Fine batch
  allowed : ★[book := r.book](∀ i, book (batch.l.slot i))

variable {r : Pool z} {B : z.Reg}

namespace Paint

/-- The internal raw dye built from the source, batch, trap, output and lock of the paint `d`. -/
@[internal] def raw (d : r.Paint B) : Raw z B.val :=
  ★[a := d.src.val, x := d.batch, C := d.trap.val, f := d.out, g := d.lock](Dye.mk a x C f g)

instance : Law (r.Paint B)
    ((internalSpace Dyn.{1}).prod ((internalSpace Dyn.{1}).prod ((internalSpace Dyn.{1}).prod
      ((internalSpace Dyn.{0}).prod (internalSpace Dyn.{0}))))) :=
  Law.pull (β := (Σ src : z.Reg, Σ _ : z.Ore src, Σ trap : z.Reg, z.Map src B × z.Map src trap))
    (fun d => ⟨d.src,d.batch,d.trap,d.out,d.lock⟩)

instance : AllLegal (r.Paint B) :=
  ⟨fun d i => ⟨legal_all d.src i,legal_all d.batch i,legal_all d.trap i,
               legal_all d.out i,legal_all d.lock i⟩⟩

@[legal] theorem legal_mk : Legal (@Paint.mk z r) := by
  legal_intro T B hB a ha x hx C hC f hf g hg ok ho fine hfi
  exact ⟨ha,hx,hC,hf,hg⟩

@[legal] theorem legal_src : Legal (@src z r) := by
  legal_intro T B hB d h; exact h.1

@[legal] theorem legal_batch : Legal (@batch z r) := by
  legal_intro T B hB d h; exact h.2.1

@[legal] theorem legal_trap : Legal (@trap z r) := by
  legal_intro T B hB d h; exact h.2.2.1

@[legal] theorem legal_out : Legal (@out z r) := by
  legal_intro T B hB d h; exact h.2.2.2.1

@[legal] theorem legal_lock : Legal (@lock z r) := by
  legal_intro T B hB d h; exact h.2.2.2.2

@[legal] theorem legal_raw : Legal (@raw z r) := by unfold raw; legal

/-- Zone realized by this recipe. -/
def read (d : r.Paint B) (m : Mill z) : m.C.Zone B :=
  ((m.useOre d.batch d.fine).ker d.lock).image d.out

@[legal] theorem legal_read (m : Mill z) : Legal (fun B (d : r.Paint B) => d.read m) := by
  unfold read; legal

end Paint

/-- Prediction contract: on raw PP data even globally (not just as a legal function). -/
def Prediction (m : Mill z) (r : Pool z) : Prop :=
  ∃ p : ★[F := z.f]((B : Shape F.g) → Dye F B → ℝ),
    ∀ (B : z.Reg) (d : r.Paint B),
      let a : ℝˢ := ★[b := B.val,d := d.raw](p b d)
      z.G.Mod a ∧
      m.ht (d.read m) ≤ z.G.res a ∧ z.G.res a ≤ (1+m.δ) * m.ht (d.read m)

end Pool

end OAI.NumberTheory.EllipticRank.Flux
