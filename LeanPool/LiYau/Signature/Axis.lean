/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.WeightedAll
public import LeanPool.LiYau.Varying.JetCriterion

/-! # Truncated word coordinates and their horizontal fields -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Signature
noncomputable section
open VectorForm
variable {ι : Type*} [Fintype ι] {N k : ℕ}

abbrev Axis (ι : Type*) (N : ℕ) := Σ j : Fin N, Fin (j.val+1) → ι

local notation "Z" => (Axis ι N → ℝ)

def level (u : Axis ι N) := u.1.val + 1

def read (N : ℕ) : {k : ℕ} → (Fin k → ι) → (Axis ι N → ℝ) → ℝ
  | 0, _, _ => 1
  | k+1, w, z => if h : k < N then z ⟨⟨k,h⟩,w⟩ else 0

theorem smooth_read (N : ℕ) (w : Fin k → ι) : ContDiff ℝ ∞ (read N w) := by
  cases k with
  | zero => exact contDiff_const (c:=(1:ℝ))
  | succ k =>
    by_cases h : k < N
    · rw [show read N w = fun z => z ⟨⟨k,h⟩,w⟩ by funext z; simp [read,h]]
      exact contDiff_apply ℝ (fun _ => ℝ) _
    rw [show read N w = fun _ => 0 by funext z; simp [read,h]]
    exact contDiff_const

open scoped Classical in
def generator (i : ι) (z : Z) (u : Axis ι N) :=
  if u.2 0 = i then read N (Fin.tail u.2) z else 0

theorem smooth_generator (i : ι) : ContDiff ℝ ∞ (generator (N:=N) i) := by
  classical
  apply contDiff_pi.mpr
  intro u
  by_cases e : u.2 0 = i
  · simp only [generator,e,ite_true]
    exact smooth_read _ _
  simp only [generator,e,ite_false]
  exact contDiff_const

def fields (i : ι) : VectorForm.Field 𝓘(ℝ,Axis ι N → ℝ) (Z) :=
  ⟨generator i,contMDiff_vectorSpace_iff_contDiff.mpr (smooth_generator i)⟩

end
end LiYau.Signature
