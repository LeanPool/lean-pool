/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.ObservationSelection

/-!
# Cycle balance and binary adaptive selection

The one-head cycle criterion and the semantic and witness theorems for two-head
selectors in *Selection-based multi-head Kamae–Weiss*, §§2.5, 2.11 and 3.14.
-/

@[expose] public section



namespace Agafonov.Algthermo
open Filter Multihead
noncomputable section

/-- Dimension one at every positive finite head count. -/
def AllHeadNormal {b : ℕ} (x : ℕ → Fin b) : Prop :=
  ∀ h : ℕ, 0 < h → DimensionNormal h x

/-- A closed communicating class of the finite labeled transition graph. -/
def ClosedLetterClass {α Q : Type} (step : Q → α → Q) (C : Finset Q) : Prop :=
  C.Nonempty ∧ (∀ q ∈ C, ∀ a, step q a ∈ C) ∧
    ∀ q ∈ C, ∀ r ∈ C, ∃ w : List α, w.foldl step q = r

/-- Every reachable terminal class with a positive selection rate has one
common selection ratio on all of its nonempty closed walks. A terminal class
has positive stationary selection rate iff it contains a retained state. -/
def SelectorCycleBalance {q : ℕ} (S : Selector (Fin 2) (Fin q)) : Prop :=
  ∀ C : Finset (Fin q), ClosedLetterClass S.step C →
    (∃ w, S.run S.start w ∈ C) → (∃ s ∈ C, S.keep s = true) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ C, ∀ w : List (Fin 2), w ≠ [] → S.run s w = s →
      ((S.select s w).length : ℝ) = δ * w.length

/-- Positive-density output of one head, with selection determined before the current read. -/
def OneHeadPreserves {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (X Y : (ℕ → Fin 2) → Prop) : Prop :=
  ∀ x, X x →
    let P := fun n => S.keep (S.run S.start (prefixList x n)) = true
    PositiveDensity P → Y (output x P)

/-- Characterization of one-head selectors preserving all finite levels, and
preservation of individual-randomness levels under the same cycle condition. -/
def SelectorCycleStatement : Prop :=
  ∀ (q : ℕ) (S : Selector (Fin 2) (Fin q)),
    let balanced := SelectorCycleBalance S
    (balanced ↔ ∀ r : ℕ, 0 < r → OneHeadPreserves S (DimensionNormal r) (DimensionNormal r)) ∧
    (balanced ↔ OneHeadPreserves S AllHeadNormal (DimensionNormal 2)) ∧
    (balanced ↔ ∀ x, IsNormal x →
      let P := fun n => S.keep (S.run S.start (prefixList x n)) = true
      PositiveDensity P → BoundedDiscrepancy P) ∧
    (balanced → ∀ r : ℕ, 0 < r → OneHeadPreserves S (AdaptiveRandom r) (AdaptiveRandom r))

/-- Pre-read flags in the physical run of the two-head selector. -/
def adaptiveFlag {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (x : ℕ → Fin 2) (n : ℕ) : Prop :=
  R.accepts (R.run x n).1 = true

/-- Every proper input of kind X has output of kind Y. -/
def TwoHeadPreserves {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (X Y : (ℕ → Fin 2) → Prop) : Prop :=
  ∀ x, X x → PositiveDensity (adaptiveFlag R x) → Y (output x (adaptiveFlag R x))

/-- The five equivalent semantic conditions for a binary two-head selector. -/
def SemanticSelectionStatement : Prop :=
  ∀ (q : ℕ) (R : SelectionRule 2 1 (Fin q)),
    let preserves := TwoHeadPreserves R AllHeadNormal (DimensionNormal 2)
    let bounded := fun (X : (ℕ → Fin 2) → Prop) =>
      ∀ x, X x → PositiveDensity (adaptiveFlag R x) → BoundedDiscrepancy (adaptiveFlag R x)
    (preserves ↔ bounded AllHeadNormal) ∧
    (preserves ↔ bounded (DimensionNormal 2)) ∧
    (preserves ↔ ∀ r : ℕ, 0 < r → TwoHeadPreserves R (DimensionNormal (2*r)) (DimensionNormal r)) ∧
    (preserves ↔ TwoHeadPreserves R AllHeadNormal AllHeadNormal)

/-- State and scanned tail letter in the adaptive free graph. The second fresh
letter is ignored when the driver stops. -/
def freeSelectorStep {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (z : Fin q × Fin 2)
    (a : Fin 2 × Fin 2) : Fin q × Fin 2 :=
  let s := R.step z.1 (fun _ => z.2, a.1)
  (s.1, if s.2 0 then a.2 else z.2)

/-- Both runs eventually stop at the same cell, both have the same eventual
gap, or both enter the same graph-closed class with a common linear bound on
tail position and gap. The constant depends only on the class and the driver. -/
def SameSelectorMotion {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (ε : Finset (Fin q × Fin 2) → ℝ) (x y : ℕ → Fin 2) : Prop :=
  let p := fun z n => (R.run z n).2 0
  (∃ j : ℕ, ∀ᶠ n in atTop, p x n = j ∧ p y n = j) ∨
  (∃ g : ℕ, ∀ᶠ n in atTop, n - p x n = g ∧ n - p y n = g) ∨
  ∃ C : Finset (Fin q × Fin 2), ClosedLetterClass (freeSelectorStep R) C ∧
    0 < ε C ∧ ε C ≤ 1 / 2 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ z ∈ ({x,y} : Set (ℕ → Fin 2)), ((R.run z n).1, z (p z n)) ∈ C ∧
        ε C * n ≤ p z n ∧ ε C * n ≤ (n - p z n : ℕ)

/-- A proper run violating bounded discrepancy produces a witness with any
specified prefix, preserving the movement case of the original run. -/
def SelectionWitnessStatement : Prop :=
  ∀ (q : ℕ) (R : SelectionRule 2 1 (Fin q)), ∃ ε : Finset (Fin q × Fin 2) → ℝ,
    ∀ x, DimensionNormal 2 x → PositiveDensity (adaptiveFlag R x) →
      ¬ BoundedDiscrepancy (adaptiveFlag R x) → ∀ n : ℕ, ∃ y,
      prefixList y n = prefixList x n ∧ AllHeadNormal y ∧
      PositiveDensity (adaptiveFlag R y) ∧
      adim 2 {output y (adaptiveFlag R y)} < 1 ∧ ¬ AdaptiveRandom 2 (output y (adaptiveFlag R y)) ∧
      ¬ BoundedDiscrepancy (adaptiveFlag R y) ∧ SameSelectorMotion R ε x y

end
end Agafonov.Algthermo
