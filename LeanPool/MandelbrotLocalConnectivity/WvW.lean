/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WvV

/-!
# Waves, E6: the two sides of the place `j` and the region outside the two rays of `X₂`

`R` = the region outside the obstacle `SS = f^i (P_0)` and the two rays `X₂`, `j = 1` or `j = 2`.

* **`ws_out`**: the open outer sector `Ws … i j` is in `R`;
* **`off_out`**: a point off `Gs … i j` and off `SS` is in `R` or on the ray `X₂.1`.
-/

public section

open Set Filter Topology Metric Complex

namespace MLC.Wv
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg MLC.PBw MLC.Wd MLC.Tun
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)

variable {c : ℂ} {l i : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {y y' : ℕ → ℂ} {K : ℕ → Set ℂ} {x : ℕ → ℂ}

/-- **off the inner sector and the obstacle: the region or the ray `X₂.1`** -/
theorem off_out (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l) (C : Chn c l n t t' y K x)
    (hi : i < n l) {X₂ : ℝ × ℝ} (h1 : 2 ^ i * hh (t l) (n l) (t (l + 1)) ≤ X₂.1)
    (h2 : X₂.2 ≤ 2 ^ i * hh (t l) (n l) (t' (l + 1))) {z z' : ℂ}
    (R : Rg2 c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z z' X₂.1 X₂.2) {j : ℕ}
    (hj : j = 1 ∨ j = 2) {w : ℂ} (hw : w ∉ Gs c l n t t' x i j)
    (hS : w ∉ (f c)^[i] '' Ob c l n t t' K x (l + 1) 0) :
    w ∈ Rgn c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z' z (X₂.2 - 1) X₂.1 ∨
      ∃ s > 0, w = Rb c X₂.1 s :=
  by
  rcases hj with rfl | rfl
  · have h3 : w ≠ (f c)^[i] (x 1) := fun h => hS (h ▸ x1_ss S hl C)
    rcases ((x2_ord S hl C hi h2).1.trans h1).lt_or_eq with h | h
    · exact Or.inl (outside S hl C hi h1 h2 R hw h3 (Or.inl h))
    by_cases h4 : w ∈ ry (Rb c) ((f c)^[i] (x 1)) (e1 l n t t' i 1)
    · rcases h4 with h4 | ⟨s, hs, rfl⟩
      · exact absurd h4 h3
      · exact Or.inr ⟨s, hs, by rw [h]⟩
    · exact Or.inl (outside S hl C hi h1 h2 R hw h3 (Or.inr h4))
  · exact Or.inl (outside₂ S hl C hi h1 h2 R hw)

end MLC.Wv
