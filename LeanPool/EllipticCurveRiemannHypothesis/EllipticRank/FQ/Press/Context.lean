/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.RSumMore
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Good

/-! # Tokens, slots, modes and stages -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow

/-- The internal sum object `I ⊕ J`. -/
@[internal] def sumObj (I J : Obj) : Obj := ★(I ⊕ J)

theorem small_sum {I J : Obj} {G : Scale} (hi : G.Small I) (hj : G.Small J) :
    G.Small (sumObj I J) := by
  have a := hi.finite
  have b := hj.finite
  have c : HFinite (sumObj I J) := by standardize with a b; infer_instance
  refine .of_mod (fin := c) ?_
  · have : (hcard (sumObj I J) : ℝˢ) = (hcard I : ℝˢ) + hcard J := by
      standardize with a b; simp
    rw [this]
    exact hi.mod.add hj.mod

variable (z : Input)
/-- The internal object of tokens of the frame's catalog. -/
@[internal] def toks : Obj.{0} := ★[F := z.f](F.C.Tok)
/-- The tokens of `z`, as a type. -/
abbrev Tok : Type := toks z
/-- The internal object of slots of the frame's token bundles. -/
@[internal] def slots : Obj.{0} := ★[F := z.f](F.C.tokens.Slot)
/-- The slots of `z`, as a type. -/
abbrev Slot : Type := slots z
/-- The internal object of modes, `Option F.K.V`. -/
@[internal] def modes : Obj.{0} := ★[F := z.f](Option F.K.V)
/-- The modes of `z`, as a type. -/
abbrev Mode : Type := modes z
/-- The cold mode, `none`. -/
@[internal] def cold : Mode z := ★(none)
/-- The hot mode at location `v`, `some v`. -/
@[internal] def hot (v : z.loc) : Mode z := ★(some v)
/-- The internal object of contexts over the token symbols. -/
@[internal] def contexts : Obj.{1} := ★[F := z.f](Ctx F.C.tokens.Sym)

/-- Symbolic context after transfer. -/
abbrev Stage : Type 1 := contexts z

variable {z}
/-- The depth of the token `t`, as a real number. -/
@[internal] def Tok.depth (t : Tok z) : ℝˢ := ★((t.depth : ℝ))
/-- The volume of the shape of the token `t`. -/
@[internal] def Tok.size (t : Tok z) : ℝˢ := ★(t.shape.vol)
/-- The token `t` fits within `F.s.M`. -/
@[internal] def Tok.Fits (t : Tok z) := ★[F := z.f](t.Fits F.s.M)
/-- The token `t` is good for the frame's palette. -/
@[internal] def Tok.Good (t : Tok z) := ★[F := z.f](F.toPalette.Good t)
/-- The slot keyed by the token `t`. -/
@[internal] def Tok.slot (t : Tok z) : Slot z := ★(.key t)

/-- Eligible at working scale (`size` means volume; `fits` checks tree). -/
structure Tok.Active (t : Tok z) : Prop where
  depth : t.depth ≼ z.A
  size : z.G.Mod t.size
  fits : t.Fits

theorem Tok.Active.good {t : Tok z} (h : t.Active) : t.Good := by
  have l : t.depth ≤ z.J := by trop [h.depth]
  std_named [s := h.fits] with l
  exact ⟨s, by exact_mod_cast l⟩

/-- The slot `s` is awake: it is the slot of some active token. -/
def Slot.Awake (s : Slot z) := ∃ t : Tok z, t.Active ∧ s = t.slot

namespace Stage

/-- The internal index object of the stage `c`. -/
@[internal] def idx (c : Stage z) : Obj.{0} := ★(c.I)
instance (c : Stage z) : HFinite c.idx := by standardize; infer_instance

/-- The internal alphabet object of the stage `c`. -/
@[internal] def alphabet (c : Stage z) : Obj.{0} := ★(c.Ω)
/-- The slot of the stage `c` at index `i`. -/
@[internal] def atSlot (c : Stage z) (i : c.idx) : Slot z := ★(c.slot i)

/-- Working-size context of active tokens (no auxiliary slots). -/
structure Sound (c : Stage z) : Prop where
  small : z.G.Small c.idx
  awake : ∀ i, (c.atSlot i).Awake

variable {I : Obj.{0}}
/-- The stage with the single slot `s`. -/
@[internal] def single (s : Slot z) : Stage z := ★(.single _ s)
/-- The product stage of `c` and `d`. -/
@[internal] def prod (c d : Stage z) : Stage z := ★(c.prod d)
/-- The product stage of the internal family of stages `c` over a finite index set. -/
@[internal] def pi [h : HFinite I] (c : I ⟶ᵢ contexts z) : Stage z :=
  ★(letI := @Fintype.ofFinite I h; Ctx.pi c)

theorem Sound.prod {c d : Stage z} (hc : c.Sound) (hd : d.Sound) :
    (c.prod d).Sound := by
  constructor
  · rw [show (c.prod d).idx = sumObj c.idx d.idx from by standardize; rfl]
    exact small_sum hc.small hd.small
  · intro i
    have : (∃ j, (c.prod d).atSlot i = c.atSlot j) ∨
        (∃ j, (c.prod d).atSlot i = d.atSlot j) := by
      standardize
      cases i
      · exact .inl ⟨_,rfl⟩
      · exact .inr ⟨_,rfl⟩
    rcases this with ⟨j,e⟩ | ⟨j,e⟩
    · rw [e]; exact hc.awake _
    · rw [e]; exact hd.awake _

theorem sound_single {s : Slot z} (h : s.Awake) : (single s).Sound := by
  constructor
  · rw [show (single s).idx = fixed Unit from by standardize; rfl]
    infer_instance
  · intro i
    rwa [show (single s).atSlot i = s from by standardize; rfl]

theorem Sound.pi [HFinite I] [z.G.Small I] {c : I ⟶ᵢ contexts z} (h : ∀ i, Sound (c i)) :
    (pi c).Sound := by
  let B : I ⟶ᵢ fixed (Type) := ★(fun i => (c i).I)
  have : ∀ i, z.G.Small (B i) := fun i => by
    rw [show B i = idx (c i) from by standardize; rfl]
    exact (h i).small
  constructor
  · rw [show (Stage.pi c).idx = ISigma B from by standardize; rfl]
    infer_instance
  · intro i
    obtain ⟨j,k,e⟩ : ∃ j k, (Stage.pi c).atSlot i = atSlot (c j) k := by
      standardize; exact ⟨i.1,i.2,rfl⟩
    rw [e]; exact (h j).awake k

end Stage
end OAI.NumberTheory.EllipticRank.Press
