/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Probability.HasLaw
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Grid
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.ParametrizedWalk
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConcatenatedWalkAux

/-!
# Concatenation of local walks into a parametrized walk

Source: Part V, Section 9.5 ("Adjacent parametrizations join at a shared vertex occurrence. Compact
parameter intervals meet
finitely many finite walks."). Generic and deterministic, no Section 9 object. A bi-infinite
sequence of finite lattice walks
`Γ m : v m → v (m + 1)` (the selected block walks) with nominal clocks `θ_m : [0, len Γ_m] → ℝ`
(continuous, nondecreasing, strictly
increasing in total, joining continuously, with limits `±∞`: the paper's nominal parameter
`t + (u' - t - s)(m_*(v) - m_*(0))/(m_*(1) - m_*(0)) + s v` is such a clock) is the concatenation
`p` of a `ParametrizedWalk`: after a
re-indexation by an integer `k` (the Core normalization: index `0` is the first vertex occurrence of
nonnegative nominal level) the
`i`-th vertex of the piece `m` is the vertex number `idx m + i + k` of `p`, with `idx` the
cumulative lengths (`idx 0 = 0`,
`idx (m + 1) = idx m + len Γ_m`), and the nominal clock of `p` at the occurrence coordinate `idx m +
k + y` is `θ_m y`.
Proof: define the vertex sequence and the clock piecewise; the pieces have length at least `1` (the
clock increases), so `idx` is
unbounded in both directions and the closed intervals `[idx m, idx (m + 1)]` cover `ℝ` locally
finitely; continuity at the junctions is `hjoin`;
the three limit/finiteness conditions of `ParametrizedWalk` follow from monotonicity and the limits;
the normalization chooses `k`.
No dependence on other lemmas; used by `blockRoadA`, which feeds it the Section 9 block walks
(`blockWalk`, `Core/BlockWalk.lean`).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.Strict.Improvement

/-- A bi-infinite chain of finite lattice walks with nominal clocks concatenates to a parametrized
walk (Part V, Section 9.5).
-/
theorem concatenatedWalk_exists
    (v : ℤ → ℤ × ℤ) (Γ : ∀ m : ℤ, grid.Walk (v m) (v (m + 1))) (idx : ℤ → ℤ)
    (hidx0 : idx 0 = 0) (hidx : ∀ m, idx (m + 1) = idx m + ((Γ m).length : ℤ))
    (θ : ℤ → ℝ → ℝ)
    (hcont : ∀ m, ContinuousOn (θ m) (Icc (0 : ℝ) ((Γ m).length : ℝ)))
    (hmono : ∀ m, MonotoneOn (θ m) (Icc (0 : ℝ) ((Γ m).length : ℝ)))
    (hjoin : ∀ m, θ m ((Γ m).length : ℝ) = θ (m + 1) 0)
    (hpos : ∀ m, θ m 0 < θ m ((Γ m).length : ℝ))
    (hup : Tendsto (fun m : ℤ => θ m 0) atTop atTop)
    (hdown : Tendsto (fun m : ℤ => θ m 0) atBot atBot) :
    ∃ (p : ParametrizedWalk) (k : ℤ),
      (∀ (m : ℤ) (i : ℕ), i ≤ (Γ m).length → p.val.1 (idx m + (i : ℤ) + k) = (Γ m).getVert i) ∧
      ∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((Γ m).length : ℝ) → p.val.2 (((idx m + k : ℤ) : ℝ) + y) =
        θ m y := by
  classical
  let l := ConcatenatedWalkAux.lengths v Γ θ hpos
  have hl (m : ℤ) : (l m : ℕ) = (Γ m).length := rfl
  have hs : ∀ m, Roads.blockStart l m = idx m :=
    ConcatenatedWalkAux.starts_eq l idx hidx0 hidx
  have hj (m : ℤ) : θ m (l m : ℝ) = θ (m + 1) 0 := hjoin m
  have hc (m : ℤ) : ContinuousOn (θ m) (Icc (0 : ℝ) (l m : ℝ)) := hcont m
  have hm (m : ℤ) : MonotoneOn (θ m) (Icc (0 : ℝ) (l m : ℝ)) := hmono m
  have hp (m : ℤ) : θ m 0 < θ m (l m : ℝ) := hpos m
  let F : C(ℝ, ℝ) := ⟨ConcatenatedWalkAux.clock l θ,
    ConcatenatedWalkAux.clock_continuous l θ hc hj⟩
  have hf : Monotone F := ConcatenatedWalkAux.clock_monotone l θ hm hj hp
  have hlo (b : ℝ) : ∃ i : ℤ, F i < b := by
    obtain ⟨m, hm⟩ := (hdown.eventually (eventually_le_atBot (b - 1))).exists
    refine ⟨Roads.blockStart l m, ?_⟩
    change ConcatenatedWalkAux.clock l θ (Roads.blockStart l m) < b
    rw [ConcatenatedWalkAux.clock_start l θ hj]
    linarith only [hm]
  have hhi (b : ℝ) : ∃ i : ℤ, b < F i := by
    obtain ⟨m, hm⟩ := (hup.eventually (eventually_ge_atTop (b + 1))).exists
    refine ⟨Roads.blockStart l m, ?_⟩
    change b < ConcatenatedWalkAux.clock l θ (Roads.blockStart l m)
    rw [ConcatenatedWalkAux.clock_start l θ hj]
    linarith only [hm]
  obtain ⟨p, k, hv, ht⟩ := ConcatenatedWalkAux.normalize
    (ConcatenatedWalkAux.vertex v Γ l) F (ConcatenatedWalkAux.vertex_adj v Γ l hl) hf hlo hhi
  refine ⟨p, k, ?_, ?_⟩
  · intro m i hi
    rw [hv, ← hs m, ConcatenatedWalkAux.vertex_on_interval v Γ l hl m _ ?_]
    · rw [add_sub_cancel_left, Int.toNat_natCast]
    · rw [Roads.blockStart_add_one]
      have hi' : (i : ℤ) ≤ l m := by exact_mod_cast hi
      constructor <;> omega
  · intro m y hy0 hy1
    have he : (((idx m + k : ℤ) : ℝ) + y) = ((idx m : ℝ) + y) + (k : ℝ) := by
      push_cast
      ring
    rw [he, ht]
    change ConcatenatedWalkAux.clock l θ ((idx m : ℝ) + y) = θ m y
    rw [← hs m, ConcatenatedWalkAux.clock_on_interval l θ hj m _ ?_]
    · rw [add_sub_cancel_left]
    · rw [Roads.blockStart_add_one]
      push_cast
      have hy1' : y ≤ (l m : ℝ) := hy1
      constructor <;> linarith only [hy0, hy1']

end AhlbergHoffman.Strict.Improvement
