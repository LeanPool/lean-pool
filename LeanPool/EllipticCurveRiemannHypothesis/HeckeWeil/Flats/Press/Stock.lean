/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Press.Stage

/-! Active stock: decode a row from public graph/exponent/etc + private metadata words. -/

@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

variable {c : Scale}

namespace Format

variable (f : Format c)

open scoped Classical in
/-- Gate code. -/
@[oom_inline] abbrev Code := Bits f.codeBits

open scoped Classical in
/-- Position type. -/
@[oom_inline] abbrev Pos := f.B × f.X

open scoped Classical in
/-- Private metadata by position. -/
@[oom_inline] abbrev File := f.Pos → Word c

end Format

open scoped Classical in
/-- Static memory and codec. -/
structure Stock (f : Format c) where
  /-- The placement of the bases `f.B` used by the stock. -/
  p : Placement c f.B
  /-- The bit offsets used to pack one metadata word per lane of `f.X`. -/
  o : Offset c f.X
  /-- The map compressing a word to a gate code. -/
  short : Word c → f.Code
  /-- The map decoding a gate code into a gate. -/
  decode : f.Code → Gate f.D f.J

open scoped Classical in
/-- Exponent range during iteration (bounds are deliberately loose). -/
@[oom_hint] def radius (c : Scale) := c.E * c.H ^ 20

variable (f : Format c)

open scoped Classical in
/-- Public data (not including explicit width tables). -/
structure Header where
  /-- The public graph of the header. -/
  graph : f.Graph
  /-- The public line data of the header. -/
  lines : f.Lines
  /-- The signed exponent of the header, bounded by `radius c`. -/
  exponent : Signed (radius c)

derive_bus Header f only finite

variable {f : Format c}

namespace Stock

variable (s : Stock f)

open scoped Classical in
/-- Tape for the file. -/
def tape := s.p.tape s.o

open scoped Classical in
/-- Decode gate via short code. -/
def gate (w : Word c) := s.decode (s.short w)

open scoped Classical in
/-- Decode row (wiring public, widths from private file). -/
def row (a : Header f) (b : f.File) : f.Row :=
  ⟨a.graph, s.gate ∘ b⟩

open scoped Classical in
/-- Invariant during iteration. -/
structure Valid (weight : Weight) (limit : ℕ) (a : Header f) (b : f.File) : Prop where
  thin : a.lines.Thin
  good : (s.row a b).web.Good
  small : (s.row a b).Small
  load z : (s.row a b).web.load z ≤ f.loadCap
  safe : (s.row a b).web.potential weight ≤ limit

open scoped Classical in
/-- Dyadically weighted row. -/
def value (a : Header f) (b : f.File) (x : c.Exterior) : ℚ :=
  2 ^ a.exponent.val * ((s.row a b).eval (a.lines.ext (air x)) : ℚ)

open scoped Classical in
/-- Header-file stage with potential target. -/
abbrev stage (weight : Weight) (limit : ℕ) : Stage c where
  Public := Header f
  Local := f.File
  view := s.tape.get
  ok := s.Valid weight limit
  value := s.value

namespace Valid

variable {s : Stock f} {weight : Weight} {limit : ℕ} {a : Header f} {b : f.File}

open scoped Classical in
lemma W (h : s.Valid weight limit a b) : (s.row a b).web.W ≤ limit := by
  exact_mod_cast ((s.row a b).web.potential_ge weight).trans h.safe

open scoped Classical in
/-- Large absolute exponent: can discard using magnitude bound and integrality. -/
lemma far (h : s.Valid weight limit a b) (x : c.Exterior)
    (e : aim c + limit ≤ a.exponent.val.natAbs) :
    Near (aim c) (s.value a b x) 0 := by
  refine Near.far _ (Coeff.mono ⟨⟨_, rfl⟩, ?_⟩ h.W) e
  exact_mod_cast (s.row a b).abs_eval_le h.small _

end Valid
end Stock

open scoped Classical in
/-- Any metadata with a small type can occupy one word. -/
lemma file_encode {A : Type} [Finite A] (h : Nat.clog 2 (Nat.card A) ≤ word c) :
    Nonempty (A ↪ Word c) := by
  let := Fintype.ofFinite A
  exact Function.Embedding.nonempty_of_card_le (by oom)

open scoped Classical in
/-- Word allocation in this format. -/
def spacing (f : Format c) : Offset c f.X := offset (by oom)

open scoped Classical in
lemma place {B : Type} [Finite B] (n) (room : n < c.p)
    (small : Nat.card B ≤ c.E / c.H * c.p ^ 4) :
    ∃ p : Placement c B, p.start = floorAt c n :=
  placement _ (by oom) (by oom)

open scoped Classical in
/-- Install a given gate description type as long as it fits the code budget. File placed in
a given slot. -/
lemma Stock.create (f : Format c) (n : ℕ) (room : n < c.p) {A : Type} [Finite A]
    (read : A → Gate f.D f.J) (small : Nat.clog 2 (Nat.card A) ≤ f.codeBits) :
    ∃ (s : Stock f) (write : A ↪ Word c),
      s.p.start = floorAt c n ∧ ∀ a, s.gate (write a) = read a := by
  let := Fintype.ofFinite A
  obtain ⟨p, hp⟩ := place (B := f.B) n room (by oom)
  obtain ⟨k⟩ : Nonempty (A ↪ f.Code) := Function.Embedding.nonempty_of_card_le (by oom)
  obtain ⟨w⟩ := file_encode (A := f.Code) (c := c) (by oom)
  let d := Function.extend k read (fun _ => ⟨fun _ => 0, fun _ _ => 0⟩)
  refine ⟨⟨p, spacing f, Function.invFun w, d⟩, k.trans w, hp, fun a => ?_⟩
  change d (Function.invFun w (w (k a))) = _
  rw [Function.leftInverse_invFun w.injective]
  exact k.injective.extend_apply ..

open scoped Classical in
lemma prod_yes {I : Type} [Fintype I] (P : I → Prop) :
    ∏ i, yes (P i) = yes (∀ i, P i) := by
  by_cases h : ∀ i, P i
  · simp [yes, h]
  rw [show yes (∀ i, P i) = 0 from ite_eq_right h]
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

open scoped Classical in
lemma cast_bitSign (P : Prop) : (bitSign P : ℚ) = yes P := by
  by_cases h : P <;> simp [bitSign, yes, h]

end OAI.NumberTheory.HeckeWeil.Flats.Press
