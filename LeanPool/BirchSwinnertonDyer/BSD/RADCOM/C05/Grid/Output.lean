/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Balanced
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Split
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.ShapeColor

/-!
# Output of grid extraction

We take a common ultraproduct extension and find good grids at arbitrarily
large pair counts, with positive fixed score bound (on the first two pairs, after
standard freezing) and bounded deficit on the face freeing the first pair.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

variable {k : Kinds} {T : Tower} {C : Sheet} [C.Linear KB] [C.Length]

/-- Good rational grid. -/
structure Grid.Good (W : Grid T C) (s : Shape k) (P : HMat ℕ) (m : ℝ) : Prop
    extends W.IsGrid s false m where
  full {F} : s.IsFace F → F.Ortho P → W.Full s false m F
  cofinal (hm : 0 < m) (c : Bool) {A : HMat ℕ} :
    s.Valid false A → 0 < s.cap ∅ A →
    ∀ ε > (0 : ℝ), ∃ B : HMat ℕ,
      s.Valid false B ∧ 0 < s.cap ∅ B ∧
      B.onSet (k ⁻¹' {!c}) = A.onSet (k ⁻¹' {!c}) ∧
      1 - ε ≤ W.ratio s m ∅ B

variable [C.Tensor]

/-- Good rational padded grid. -/
structure PadGrid.Good (W : PadGrid T C) (s : Shape k) (P : HMat ℕ)
    (p : Finset ℕ) (Y : PadGrid T C) (m : ℝ) : Prop extends W.Split s false p Y where
  good {a} : a ⊆ p → (W.grid a).Good (s + k.coord a) P m

/-- Chosen standard point. -/
def Shape.std (s : Shape k) : Face :=
  Classical.epsilon (fun F => s.Point F ∧ F.cost = s.I)

/-- Existence, for arbitrarily large pair counts, of good grids with a uniformly positive score and
deficit control. -/
def GridOutput (k : Kinds) (p : Pairs) (Y : PadGrid T C) : Prop :=
  ∃ S : ScoreTest, S.Balanced (k.coord (p.axes 2)) ∧
    ∃ ε > (0 : ℝ), ∃ B : ℝ, ∀ N : ℕ, ∃ n ≥ N,
      ∃ W : PadGrid T C,
        W.Good (k.coord (p.axes n)) (p.form n) p.pad Y 1 ∧
        ε ≤ S.eval ((W.grid ∅).freeze (k.coord (p.axes n \ p.axes 2)).std 0) 1 ∧
        ∀ A : HMat ℕ, (k.coord (p.axes n)).Valid false A →
          (W.grid ∅).deficit (k.coord (p.axes n)) 1 (k.coord (p.axes n \ p.axes 1)).std A ≤ B

end OAI.NumberTheory.BSD.RADCOM.C05
