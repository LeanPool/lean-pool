/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Large
public import LeanPool.OrdinaryChowla.Witness.Source

/-! # The two cost-preserving approximations for a fixed source

The geometric inputs concern only the sparse test class. The wave
family used for the answer is the original one, at the original cost.
-/

@[expose] public section
noncomputable section

namespace Chowla.Minimax
open Wave Raise

variable {s : ℕ} {A : Source} {G : TestFamily}

/-- Control the whole walk at any sufficiently small power of log log log H. -/
theorem large_approx (hs : 1 ≤ s) (hA : Direct.SourceBounds s A)
    (hinv : InverseFamily G)
    (hmono : ∀ k : ℕ, ∀ {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ f, G k q f → G k r f)
    (hlift : LargeLift A.system G) :
    ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → LargeApprox A.system c := by
  obtain ⟨C, hC, hw⟩ := Chowla.Witness.source_mono hA hs hinv hmono
  refine large_approx_of_witness (s := s + 1) (by omega) hC hinv.bound ?_ hlift
  intro B H j P z hz he hb hP hcap
  exact hw (j := j) hz rfl he hb hP hcap

theorem approximations (hs : 1 ≤ s) (hA : Direct.SourceBounds s A)
    (hinv : InverseFamily G)
    (hmono : ∀ k : ℕ, ∀ {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ f, G k q f → G k r f)
    (hsmall : SmallLift A.system G) (hlarge : LargeLift A.system G) :
    SmallApprox A.system ∧
      ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → LargeApprox A.system c :=
  ⟨small_approx hs hA hinv hsmall, large_approx hs hA hinv hmono hlarge⟩

end Chowla.Minimax
