/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Split.Descent
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Split.Duel
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Here
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Defs

/-!
# Internal stages of splitting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet MeasureTheory TopologicalSpace Filter
open scoped Topology

variable {W : Coh} {G : Type} [MeasurableSpace G] [Group G] {o : Root W G}

/-- The events witnessing splitting are retained. -/
def Shore.Kept (s : Shore o) : Prop :=
  ∃ R : Retention s.B, R.Good ∧ ∀ E, R.Keep o.A (s.U.cut E)

/-- Cuts for exact descent can be retained. -/
def CopyRetained (W : Coh) : Prop :=
  ∀ (P B : W.C.Ob) (y : W.G.Cut), W.Neutral P → Spectator B → W.Clear (P*B) y →
    y * (gen B).full = gcyl B P B y →
    ∃ R : Retention B, R.Good ∧ R.Keep P y

/-- The existence of the retention statements needed for splitting: retained copies and retained
events at a base duel. -/
class KeepTheory : Prop where
  copy {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat] : CopyRetained W
  events {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat]
    {G : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
    {o : Root W G} {d : Duel o} (h : d.Base) : d.l.Kept

/-- The property that, given retention returns, every valid kept shore solves its root. -/
class BackTheory : Prop where
  split {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat] (ret : ReturnsRetained W)
    {G : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
    {o : Root W G} {s : Shore o} (hs : s.Valid) (hk : s.Kept) : o.Solved

/-- Compactness for `W`: limits for descent problems and for sequences of valid duels with slopes
tending to `1`. -/
structure Compactness (W : Coh) : Prop where
  desc : DescLimits W
  duel {G : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
    {o : Root W G} (w : ℕ → Duel o) (hw : ∀ n, (w n).Valid)
    (hl : Tendsto (fun n => W.slope (w n).l.B) atTop (𝓝 1))
    (hr : Tendsto (fun n => W.slope (w n).r.B) atTop (𝓝 1)) :
    ∃ d : Duel o, d.Valid ∧ W.slope d.l.B = 1 ∧ W.slope d.r.B = 1 ∧
      ∃ f : Filter ℕ, f.NeBot ∧ f ≤ atTop ∧
        Tendsto (fun n => o.game.prob (w n)) f (𝓝 (o.game.prob d))

/-- The property that every suitable category `W` satisfies `Compactness`. -/
class CompactTheory : Prop where
  compact (W : Coh) [W.Here] [W.Dense] [W.Trimmed] [W.Scaled] [W.Monster] :
    Compactness W

/-- The property that suitable categories admit base duels. -/
class BaseTheory : Prop where
  base {W : Coh} [W.Here] [W.Dense] [W.Trimmed] [W.Scaled] [W.Monster]
    {G : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
    {o : Root W G} (ho : o.Valid) : ∃ d : Duel o, d.Base

/-- Splitting generation for `W`: quantitative descent holds and every valid root is solved. -/
structure SplitGen (W : Coh) : Prop where
  descent : QuantDesc W
  split {G : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
    {o : Root W G} : o.Valid → o.Solved

/-- The property that every suitable category `W` satisfies `SplitGen`. -/
class GenTheory : Prop where
  splitGen (W : Coh) [W.Here] [W.Dense] [W.Trimmed] [W.Scaled] [W.Monster] :
    SplitGen W

end OAI.NumberTheory.BSD.RADCOM.Split
