/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Native
public import LeanPool.OrdinaryChowla.Minimax.Schedule
public import LeanPool.OrdinaryChowla.Direct.Roster
public import LeanPool.OrdinaryChowla.Direct.Target

/-! # The catalogue from a fixed roster of native models

A source uses the indicated roster if every nonzero word on it comes
from an observable whose entire orbit family is also in the source.
The witness class itself may use any geometry within the complexity bound.
-/

@[expose] public section
noncomputable section

namespace Chowla.Minimax
open Direct Wave

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff Roster.fin

variable {s : ℕ} {q : ℝ} (B : Roster s q) (A : Source)

/-- Words from observables on one geometry whose whole orbit family lies in the source. -/
def listed (i : B.I) : Set (ℤ → ℂ) :=
  {u | ∃ a : (B.space i).Observable q, (∀ t, Geometry.word a t ∈ A.tests) ∧
    ∃ g : (B.space i).Orbit, Geometry.word a g = u}

theorem listed_model (i : B.I) :
    (track (B.space i)).SourceModel A (Real.exp q) (listed B A i) := by
  rintro _ ⟨a, ha, g, rfl⟩
  refine ⟨a.val.observable, track_regular _ a, ⟨g, track_word _ a g⟩, ?_⟩
  intro t
  exact ⟨Geometry.word a t, ha t, track_word _ a t⟩

/-- The roster accounts for every nonzero source test. -/
def Uses : Prop := ∀ u ∈ A.tests, u ≠ 0 → ∃ i, u ∈ listed B A i

/-- Catalogue obtained from a roster representing all the nonzero tests. -/
def catalogue (hu : Uses B A) : Catalogue A where
  ι := B.I
  space i := track (B.space i)
  words := listed B A
  lip := Real.exp q
  nonneg := (Real.exp_pos _).le
  cover := hu
  represents := listed_model B A

theorem modeled : Modeled NativeWord admitted := track_tests

theorem admitted_nested : Nested admitted := by
  rintro k p r h _ ⟨d, D, hD, rfl⟩
  exact ⟨d, D, hD.mono _ h, rfl⟩

/-- Product comparisons are needed only for a fixed number of extra
dimensions. The dimension of the witness product is unrestricted. -/
def Comparisons (s : ℕ) (q : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, BundleComparison k s ⌈q⌉₊ C q

theorem schedule (hu : Uses B A) (h : Comparisons s q) :
    (catalogue B A hu).Schedule admitted := by
  intro k hk
  obtain ⟨C, d, hd, hc⟩ := h k hk
  refine ⟨d, C, hd, ?_⟩
  intro r m hr hm p P H₀ H T h₁ h₂ h₃ h₄ h₅ h₆ h₇ R hR i
  have hi : B.dim i ≤ ⌈q⌉₊ := Nat.cast_le.mp ((B.bound i).1.trans (Nat.le_ceil _))
  exact hc hr hm P H₀ H T h₁ h₂ h₃ h₄ h₅ h₆ h₇ R hR hi (B.space i) (B.bound i)

theorem lifts_of_roster (hu : Uses B A) (h : Comparisons s q) :
    SmallLift A.system NativeWord ∧ LargeLift A.system NativeWord := by
  let C := catalogue B A hu
  have hc := schedule B A hu h
  exact ⟨C.small_lift modeled (C.small_geometry admitted_nested hc),
    C.large_lift modeled (C.large_geometry admitted_nested hc)⟩

theorem estimates_of_roster (hs : 1 ≤ s) (hA : Direct.SourceBounds s A) (hu : Uses B A)
    (hi : InverseFamily NativeWord) (h : Comparisons s q) :
    SmallApprox A.system ∧
      ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → Raise.LargeApprox A.system c :=
  (catalogue B A hu).estimates hs hA hi (by
    intro k p r _ hpr f hf
    exact hf.mono hpr)
    modeled admitted_nested (schedule B A hu h)

end Chowla.Minimax
