/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcZ
public import LeanPool.MandelbrotLocalConnectivity.NcZA
public import LeanPool.MandelbrotLocalConnectivity.PnQ

/-!
# `Wd.AL` from `FirstOut`

`notes-review/AL-blueprint-C.md`, section 3. The markings are `Pn.marks_all` (T14), `NoCross` is
`noCross`. The only statement left is `FirstOut`, for any tower: `FirstEx`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Nc
open MLC.StarRot MLC.Prim MLC.Funnel MLC.Surf MLC.CanonProof MLC.Tw MLC.Fl MLC.Pn MLC.Wd

/-- `FirstOut` for any tower -/
def FirstEx : Prop :=
  ∀ (p q : ℕ) [NeZero p] [NeZero q] (c : ℂ) (r : ℝ → ℝ → ℂ) (K : Pt p q → Set ℂ)
    (a : ZMod p → ℂ) (θ : Pt p q → ℝ) (Z I : Set ℂ) (U : ℕ → Set ℂ)
    (C L : ℕ → ZMod p → Set ℂ) (fs is : ℕ → ℂ → ℂ) (Θs : ℕ → ℂ → ℂ) (h : ZMod p → ℝ)
    (P : ZMod p → ℂ → ℂ) (D : Canon (U 0) (C 0) (fun i => 1 / h i) 53) (E : D.Quads h P)
    (A : Fin D.m → CanonProof.Arc P h) (W : Twr c r K a θ Z U C fs is Θs D E A)
    (b q₁ t₀ N : ℕ) (G : Set (Fin D.m × ℝ)) (l : Fin D.m × ℝ → ℝ → ℂ),
    Little U C L fs is →
      Strs c r a θ Z I b q₁ t₀ →
        Lvl c r a θ Z I (Θs 0) (L 0) →
          Gd W N G l → FirstOut r a θ Z I U C fs is Θs A W.hp N G l

theorem geo_of_first (hF : FirstEx) : Geo₂ :=
  fun p q _ _ c r K a θ Z I U C L fs is Θs h P D E A W b q₁ t₀ N G l h1 h2 h3 h4 =>
  ⟨noCross W, hF p q c r K a θ Z I U C L fs is Θs h P D E A W b q₁ t₀ N G l h1 h2 h3 h4⟩

/-- **`AL`**, for all bases `J` -/
theorem al_of_first (hF : FirstEx) : Wd.AL := al_all marks_all (geo_of_first hF)
end MLC.Nc
