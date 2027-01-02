/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Radio.Waveband
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Masks and blinding of horns -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pairShape FQ.Input.many

namespace Run
variable (z : Run)

/-- The type `IPred z.feed.loc` of masks. -/
abbrev Mask := IPred z.feed.loc

variable {p : HPrime}

/-- This cell's place (given p retained). -/
@[internal] def morse (hp : z.cfg.Has p) (c : z.cfg.Cell p) : z.feed.loc :=
  ℙᵃ(P.emb hp c.v)

variable (hp : z.cfg.Has p)

lemma morse_exists (f : IPred (z.cfg.k.fin p)) :
    ∃ m : z.Mask, ∀ c, c ∈ z.cfg.placeFlag f ↔ z.morse hp c ∈ m := by
  dstd with hp
  refine ⟨fun i => ∃ v, f v ∧ P.emb hp v = i, fun c => ?_⟩
  refine ⟨fun h => ⟨_,h,rfl⟩, ?_⟩
  rintro ⟨v,h,e⟩
  exact (P.emb hp).injective e ▸ h

variable {R U : z.feed.sig.Wire}

/-- The horn obtained by blinding `u` with the mask `m`, namely `z.feed.blind u m`. -/
abbrev blind (u : z.Horn U) (m : z.Mask) := z.feed.blind u m

lemma wave_mask {x : z.Pool R} (D : z.specimen p x)
    {r : z.Horn R} {u : z.Horn U} {g : z.Via R U}
    {m : z.Mask} {a : z.Call r} (e : z.Relay g a (z.blind u m))
    (s : z.Sees D a) (h : z.morse hp (z.cell D) ∈ m)
    (f : z.Wand U) :
    z.wave D (f.comp g) ∈ₗ z.cfg.sea := by
  dstd with hp e s h; exact F.wave_mask D hp e s h f

open Filter
variable {z} {o : Obs z.G}

lemma Session.Access.blind {b d : z.Session p o} {g}
    (k : b.Access d g) {m} (h : d.Silent (z.blind d.horn m))
    (f : z.Wand d.port) :
    ∀ᶠ D in b.filter, z.morse hp (z.cell D) ∈ m →
      z.wave D (f.comp g) ∈ₗ z.cfg.sea := by
  obtain ⟨a,v,e,s⟩ := k.listen (FQ.Input.valid_blind m)
  exact (b.sees_silent v (s.mpr h)).mono fun D saw seen =>
    z.wave_mask hp D e saw seen f

end Run

end OAI.NumberTheory.EllipticRank.Casting
