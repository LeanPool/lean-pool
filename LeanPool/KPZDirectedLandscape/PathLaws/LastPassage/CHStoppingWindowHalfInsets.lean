/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHStoppingDomainSupport
import Mathlib.Tactic

/-! # CH stopping window half insets -/

@[expose] public section
open Set
namespace PathLaws.DL

/-- For a barrier on `[-A,A]`, Lemma 5.5's supporting-line estimate at
`K = 4M` puts the unshifted Corwin–Hammond support points in half-unit
endpoint intervals. These intervals satisfy the author-approved separation
hypothesis for Proposition 5.6. The window between the support points shifted
inward by one contains `[-(A-2), A-2]` (Corwin–Hammond, Proposition 3.5). -/
theorem ch_support_windows_separated_for_regularization
    {A M : ℝ} (hA : 2 < A) (hM : 0 < M) (hab : -A ≤ A)
    (f : C(Icc (-A) A, ℝ))
    (hupper : ∀ t, f t ≤ M)
    (ha : -M ≤ f ⟨-A, le_rfl, hab⟩)
    (hb : -M ≤ f ⟨A, hab, le_rfl⟩) :
    (leftSupport hab f (4 * M) : ℝ) ∈ Icc (-A) (-A + 1 / 2) ∧
    (rightSupport hab f (4 * M) : ℝ) ∈ Icc (A - 1 / 2) A ∧
    (-A + 1 / 2) + 3 ≤ A - 1 / 2 ∧
    Icc (-(A - 2)) (A - 2) ⊆
      Icc ((leftSupport hab f (4 * M) : ℝ) + 1)
        ((rightSupport hab f (4 * M) : ℝ) - 1) := by
  -- Lemma 5.5 supplies both endpoint insets at the larger slope 4M.
  have hInsets := support_insets (M := M) (K := 4 * M) hab f
    (by positivity) hupper ha hb
  -- Positivity of M reduces the inset width 2M/(4M) to one half.
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hwidth : 2 * M / (4 * M) = 1 / 2 := by
    field_simp [hM0]
    ring
  rw [hwidth] at hInsets
  rcases hInsets with ⟨hleftLower, hleftUpper, hrightLower, hrightUpper⟩
  have hleft : (leftSupport hab f (4 * M) : ℝ) ∈ Icc (-A) (-A + 1 / 2) :=
    ⟨hleftLower, hleftUpper⟩
  have hright : (rightSupport hab f (4 * M) : ℝ) ∈ Icc (A - 1 / 2) A :=
    ⟨hrightLower, hrightUpper⟩
  refine ⟨hleft, hright, by linarith, ?_⟩
  -- The half-unit support insets imply the two required bounds on the core.
  intro x hx
  rw [mem_Icc] at hx ⊢
  rcases hx with ⟨hxlo, hxhi⟩
  constructor
  · linarith
  · linarith

/-- Specializing the half-unit endpoint intervals and shifted-window
containment to `A = T + 2` gives the deterministic step used in the
Proposition 3.5 application, for every positive target radius `T`
(Corwin–Hammond, Proposition 3.5, using Lemma 5.5). -/
theorem ch_support_windows_separated_for_regularization_at_add_two
    {T M : ℝ} (hT : 0 < T) (hM : 0 < M)
    (f : C(Icc (-(T + 2)) (T + 2), ℝ))
    (hupper : ∀ t, f t ≤ M)
    (ha : -M ≤ f ⟨-(T + 2), le_rfl, by linarith⟩)
    (hb : -M ≤ f ⟨T + 2, by linarith, le_rfl⟩) :
    (leftSupport (show -(T + 2) ≤ T + 2 by linarith) f (4 * M) : ℝ) ∈
        Icc (-(T + 2)) (-(T + 2) + 1 / 2) ∧
    (rightSupport (show -(T + 2) ≤ T + 2 by linarith) f (4 * M) : ℝ) ∈
        Icc ((T + 2) - 1 / 2) (T + 2) ∧
    (-(T + 2) + 1 / 2) + 3 ≤ (T + 2) - 1 / 2 ∧
    Icc (-((T + 2) - 2)) ((T + 2) - 2) ⊆
      Icc ((leftSupport (show -(T + 2) ≤ T + 2 by linarith) f (4 * M) : ℝ) + 1)
        ((rightSupport (show -(T + 2) ≤ T + 2 by linarith) f (4 * M) : ℝ) - 1) := by
  -- The positive target radius makes the symmetric interval wider than two.
  exact ch_support_windows_separated_for_regularization (A := T + 2)
    (by linarith) hM (by linarith) f hupper ha hb

end PathLaws.DL
