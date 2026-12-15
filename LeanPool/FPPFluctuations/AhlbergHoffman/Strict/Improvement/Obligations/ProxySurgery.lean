/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BondSumLe
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ProxySurgeryAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WalkCostBypassLe

/-!
# Converting a capped minimizer to a raw path

Source: Part V, Section 2, deterministic. For every configuration `ω`, `R = |z|₁ ≥ 1`, `k ≥ 10`, `K
= kR` and
`M > 0`: `boundedMinimum ω 0 z (521 K) ≤ boundedMinimum (min(ω_e, M)) 0 z K + B`, where `B` is the
sum, over the bonds
with base end `u` (the lower-left endpoint: horizontal `{u, u+(1,0)}` or vertical `{u, u+(0,1)}`)
and `|u|₁ ≤ K`, of
`1{ω_e > M} · c_e` with `c_e = (W_e - M)₊` if `u` is within `ℓ^∞` distance `65` of `0` or of `z`,
and
`c_e = (S_e - M)₊` otherwise (`detourCost`, `minPerimeterCost`; subtraction in `ℝ≥0` is the positive
part).

Proof: `γ` := the capped minimizer
(`boundedMinimizer_spec` for the configuration `min(ω_e, M)`; a simple path of at most `K` steps
exists as `|z|₁ ≤ K`),
`F = walkCost cap γ = boundedMinimum cap 0 z K`; choose for each dart `i` of `γ` its base and
orientation `β i`
(`gridAdj_iff`). By strong induction on `len γ - j` build `W₁ : 0 → γ(j)` with `Φ_j(W₁) ≤ F + C`,
`len W₁ ≤ j + 520 s`, `s ≤ j` and `C ≤ ∑_{i<j} g(β i)`, where `g(u, o)` is the summand of `B`: at
index `j` apply
`surgery_step_light` if the bond is light, `surgery_step_detour` if it is heavy and its base is
within `65` of a
terminal, `surgery_step_far` otherwise; the charge of the step is `g(β j)` (or `0`), so `C' = C +
g(β j) ≤ ∑_{i<j'} g(β i)`.
At `j = len γ` we get a walk `W : 0 → z` with `walkCost ω W ≤ F + ∑_{i<len γ} g(β i)` (as `γ.drop
(len γ)` is empty), at most
`len γ + 520 len γ ≤ 521 K` steps, and `∑ g(β i) ≤ B` by `bond_sum_le`. Finally `W.bypass` is a
simple path of at most
`521 K` steps costing at most as much (`walkCost_bypass_le`), so it competes for `boundedMinimum ω 0
z (521 K)`.
Uses: `ring_arc` (through `surgery_step_far`), `walkCost_bypass_le`, `surgery_step_light`,
`surgery_step_detour`, `surgery_step_far`, `bond_sum_le`.
Used by `cappedMinimum_passage` and `proxy_path`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The surgery bound: a raw path of at most `521 K` steps costs at most the capped minimum plus `B`
(Part V, Section 2).
-/
theorem proxy_surgery
    (ω : Config) (k : ℕ) (hk : 10 ≤ k) (R : ℕ) (_hR : 1 ≤ R) (z : ℤ × ℤ)
    (hz : z.1.natAbs + z.2.natAbs = R) (K : ℕ) (hK : K = k * R) (M : ℝ≥0) (_hM : 0 < M) :
    boundedMinimum ω 0 z (521 * K) ≤
      boundedMinimum (fun e => min (ω e) M) 0 z K +
        ((∑ x ∈ ((Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K).filter
              (fun u : ℤ × ℤ => u.1.natAbs + u.2.natAbs ≤ K)) ×ˢ (Finset.univ : Finset Bool),
            if M < ω (cond x.2 (vEdge x.1) (hEdge x.1)) then
              (if (|x.1.1| ≤ 65 ∧ |x.1.2| ≤ 65) ∨ (|x.1.1 - z.1| ≤ 65 ∧ |x.1.2 - z.2| ≤ 65) then
                detourCost ω x.1 x.2 - M
              else minPerimeterCost ω x.1 - M)
            else 0 : ℝ≥0) : ℝ≥0∞) := by
  have hRK : R ≤ K := by
    rw [hK]
    exact Nat.le_mul_of_pos_left R (by omega)
  have hne : (boundedPaths 0 z K).Nonempty :=
    boundedPaths_nonempty (by simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]; omega)
  -- the capped minimizer `γ`
  obtain ⟨γ, -, ⟨hγpath, hγlen⟩, hmin⟩ :=
    exists_boundedMinimizer (ω := fun e => min (ω e) M) hne
  obtain ⟨β, hβ⟩ := ProxySurgeryAux.exists_bondChoice γ
  -- the converted walk, paid at raw weights
  obtain ⟨W, hWlen, hWcost⟩ := ProxySurgeryAux.exists_converted_walk ω M z γ β hβ
  have hsum := bond_sum_le (ProxySurgeryAux.bondCharge ω M z) z γ hγpath K hγlen β hβ
  -- loop erasure keeps it a competitor for the raw minimum
  have hcomp : W.bypass ∈ boundedPaths 0 z (521 * K) :=
    ⟨W.bypass_isPath, (SimpleGraph.Walk.length_bypass_le_length W).trans (by omega)⟩
  calc boundedMinimum ω 0 z (521 * K) ≤ ((walkCost ω W.bypass : ℝ≥0) : ℝ≥0∞) :=
        boundedMinimum_le_walkCost ω hcomp
    _ ≤ ((walkCost ω W : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast walkCost_bypass_le ω W
    _ ≤ ((walkCost (fun e => min (ω e) M) γ : ℝ≥0) : ℝ≥0∞) +
        ((∑ i ∈ Finset.range γ.length, ProxySurgeryAux.bondCharge ω M z (β i) : ℝ≥0) : ℝ≥0∞) :=
        hWcost
    _ ≤ _ := by
        rw [hmin]
        exact add_le_add_right (by exact_mod_cast hsum) _

end AhlbergHoffman.Strict.Improvement
