/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Play.Fits

/-! # Cells, weights and names -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab

/-- The natural number `QN 503600000`, the bound on cell values. -/
@[scoped trop_unfold] abbrev cap := QN 503600000

/-- Integer coefficient (|·| ≤ cap) or special variance instruction. -/
abbrev Cell := HFin (cap+cap+1+1)

/-- The internal variance cell, the last cell. -/
@[internal] def variance : Cell := ★(Fin.last _)
/-- The internal integer `c.val - cap` encoded by the cell `c`. -/
@[internal] def val (c : Cell) : ℤˢ := ★[cap := cap]((c.val : ℤ) - cap)

/-- The internal cell encoding the integer `x` clamped to `[-cap, cap]`. -/
@[internal] def entr (x : ℤˢ) : Cell :=
  ★[cap := cap](⟨min (x+cap).toNat (cap+cap), by omega⟩)

theorem val_le (c) : |val c| ≤ (cap : ℤˢ) + 1 := by standardize; rw [abs_le]; omega
theorem val_entr {x} (h : |x| ≤ (cap : ℤˢ)) : val (entr x) = x := by
  standardize with h; rw [abs_le] at h; dsimp; omega
@[simp] theorem entr_ne (x) : entr x ≠ variance := by
  standardize; simp only [Fin.last, Fin.mk.injEq]; omega

/-- Instructions (one for each index). -/
abbrev Page := Bank ⟶ᵢ Cell
/-- The finite type `HFin (N + 1)` of end positions. -/
abbrev EndPos := HFin (N+1)
/-- Which bank, program and prefix end position. -/
abbrev Row := Bit ×ᵢ Page ×ᵢ EndPos

/-- The type `Bank ⟶ᵢ fixed ℤ` of integer weight vectors on the bank. -/
abbrev Weights := Bank ⟶ᵢ fixed ℤ
/-- The proposition that every weight `v i` has absolute value at most `cap`. -/
def Valid (v : Weights) : Prop := ∀ i, |v i| ≤ (cap : ℤˢ)

/-- Program of coefficients (intended Valid). -/
@[internal] def linear (v : Weights) : Page :=
    ★[k := cap](fun i => ⟨min (v i+k).toNat (k+k), by omega⟩)

@[simp] theorem linear_apply (v i) : linear v i = entr (v i) := by standardize; rfl

/-- Program all variance. -/
@[internal] def spread : Page := ★[v := variance](fun _ => v)
@[simp] theorem spread_apply (i) : spread i = variance := by standardize; rfl

/-- The internal end position `min n N`, the number `n` clamped to `N`. -/
@[internal] def endPos (n : ℕˢ) : EndPos :=
  ★[k := N](⟨min n k, by omega⟩)

theorem fits_page : Fits Page := (.of (by xtrop +cash) : Fits Cell).arr (by trop)

theorem fits_row : Fits Row := fits_bit.prod (fits_page.prod (.of (by xtrop +cash)))

scoped instance : HFinite Page := by standardize; infer_instance
scoped instance : Testable Row := fits_row.test

/-- Index every token (base pages or computed pages). Some duplication permitted. -/
abbrev Name := Bit ×ᵢ Reads ×ᵢ Row
/-- Name with sign bit. -/
abbrev Tok := Name ×ᵢ Bit

/-- The value `base (ifst (isnd t))` if the name `t` has sign `plus`, and `path (isnd (isnd t))`
otherwise. -/
def route (β : Type*) (base : Reads → β) (path : Row → β) (t : Name) : β :=
  open Classical in if ifst t = plus then base (ifst (isnd t)) else path (isnd (isnd t))

/-- The name of the read set `r`: the pair `(plus, r, live, spread, endPos 0)`. -/
def readName (r : Reads) : Name :=
  ipair plus (ipair r (ipair live (ipair spread (endPos 0))))

/-- The name of the path with bit `b`, page `q` and length `t`, with sign `minus` and empty reads.
-/
def pathName (b : Bit) (q : Page) (t : ℕˢ) : Name :=
  ipair minus (ipair ∅ (ipair b (ipair q (endPos t))))

@[legal] theorem legal_read : Legal readName := by unfold readName; legal
@[legal] theorem legal_path : Legal pathName := by unfold pathName; legal

theorem fits_tok : Fits Tok := (fits_bit.prod (fits_reads.prod fits_row)).prod fits_bit
scoped instance : Testable Tok := fits_tok.test

end OAI.NumberTheory.RankCircuits.XTR.Player
