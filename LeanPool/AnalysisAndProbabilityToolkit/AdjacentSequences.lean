/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Adjacent sequences converge to the same limit

Two sequences `u` and `v` are *adjacent* when `u` is monotone, `v` is antitone and `v - u`
tends to zero. Then `u i ≤ v i` for every `i`, and `u` and `v` converge to the same limit. The
proof bounds `u` above by `v i₀`, takes `l = ⨆ i, u i` (`tendsto_atTop_ciSup`) and writes
`v = (v - u) + u`. The statements are multiplicative (`v / u → 1`), with additive versions, in a
conditionally complete linearly ordered commutative group with the order topology, for a
directed nonempty index type; they apply directly to real sequences.

## Main statements

* `Monotone.le_of_antitone_of_tendsto_sub`: if `u` is monotone, `v` is antitone and
  `v - u → 0`, then `u i ≤ v i` for all `i`.
* `Monotone.exists_tendsto_of_antitone_of_tendsto_sub`: under the same hypotheses, `u` and `v`
  converge to a common limit.
* `Monotone.le_of_antitone_of_tendsto_div`, `Monotone.exists_tendsto_of_antitone_of_tendsto_div`:
  the multiplicative versions, with `v / u → 1`.
-/

public section

open Set Filter
open scoped Topology

variable {ι H : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  [ConditionallyCompleteLinearOrder H] [CommGroup H] [IsOrderedMonoid H] [TopologicalSpace H]
  [OrderTopology H] {u v : ι → H}

@[to_additive]
theorem Monotone.le_of_antitone_of_tendsto_div (hu : Monotone u) (hv : Antitone v)
    (h : Tendsto (v / u) atTop (𝓝 1)) (i : ι) : u i ≤ v i := by
  rw [← one_le_div']
  exact _root_.le_of_tendsto h <| eventually_atTop.2 ⟨i, fun j hj ↦ div_le_div'' (hv hj) (hu hj)⟩

@[to_additive]
theorem Monotone.exists_tendsto_of_antitone_of_tendsto_div (hu : Monotone u) (hv : Antitone v)
    (h : Tendsto (v / u) atTop (𝓝 1)) :
    ∃ l, Tendsto u atTop (𝓝 l) ∧ Tendsto v atTop (𝓝 l) := by
  have hle := hu.le_of_antitone_of_tendsto_div hv h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hbdd : BddAbove (range u) := by
    refine ⟨v i₀, forall_mem_range.2 fun i ↦ ?_⟩
    obtain ⟨j, hij, hi₀j⟩ := exists_ge_ge i i₀
    exact (hu hij).trans ((hle j).trans (hv hi₀j))
  have hu' := tendsto_atTop_ciSup hu hbdd
  exact ⟨_, hu', by simpa using h.mul hu'⟩
