/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.MovingC3Harmonics

public import Mathlib.Topology.Sequences

/-! # The two actual C.3 rate regimes are exhaustive after subselection -/

@[expose] public section

noncomputable section
open Filter Set
open scoped Topology

namespace C153.MovingC3
open C153.FastPairC6 C153.ThreeStateC1

/-- The signed harmonic imbalance divided by the square root of harmonic mass. -/
def relativeImbalance (m : PhysicalThree) : ℝ := imbalance m/Real.sqrt (harmonicMass m)

theorem abs_relativeImbalance (m : PhysicalThree) :
    |relativeImbalance m| = |imbalance m|/Real.sqrt (harmonicMass m) := by
  rw [relativeImbalance,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The actual rate sequence has a tail-preserving reindexing with either
a diverging absolute relative imbalance and fixed sign, or a convergent
signed relative imbalance. No switch of normalization at fixed k is used. -/
theorem moving_regime_reindex (m : ℕ → PhysicalThree) :
    (∃ (f : ℕ → ℕ) (ε : ℝ), Tendsto f atTop atTop ∧ (ε = 1 ∨ ε = -1) ∧
      Tendsto (fun k => |imbalance (m (f k))| / Real.sqrt (harmonicMass (m (f k)))) atTop atTop ∧
      ∀ᶠ k in atTop, imbalance (m (f k)) = ε * |imbalance (m (f k))|) ∨
    (∃ (f : ℕ → ℕ) (b : ℝ), Tendsto f atTop atTop ∧
      Tendsto (fun k => imbalance (m (f k))/Real.sqrt (harmonicMass (m (f k)))) atTop (𝓝 b)) := by
  let q := fun k => relativeImbalance (m k)
  by_cases hB : ∃ B : ℝ, ∀ᶠ k in atTop, |q k| ≤ B
  · obtain ⟨B,h⟩ := hB
    have h' : ∃ᶠ k in atTop, q k ∈ Icc (-B) B :=
      h.frequently.mono fun _ hk => abs_le.mp hk
    obtain ⟨b,_,f,hf,hl⟩ := (isCompact_Icc (a := -B) (b := B)).tendsto_subseq' h'
    exact Or.inr ⟨f,b,hf.tendsto_atTop,hl⟩
  · have hN (N : ℕ) : ∃ k, N ≤ k ∧ (N : ℝ) ≤ |q k| := by
      by_contra hfail
      apply hB
      refine ⟨N,?_⟩
      filter_upwards [eventually_ge_atTop N] with k hk
      exact (lt_of_not_ge (fun hq => hfail ⟨k,hk,hq⟩)).le
    choose f hf hq using hN
    have hf' : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
    have hLarge : Tendsto (fun k => |imbalance (m (f k))|/Real.sqrt (harmonicMass (m (f k))))
      atTop atTop := by
      have hl : Tendsto (fun k => |q (f k)|) atTop atTop := tendsto_atTop_mono hq
        tendsto_natCast_atTop_atTop
      simpa only [q,abs_relativeImbalance] using hl
    by_cases hpos : ∃ᶠ k in atTop, 0 ≤ imbalance (m (f k))
    · have hg (N : ℕ) : ∃ k, N ≤ k ∧ 0 ≤ imbalance (m (f k)) := by
        obtain ⟨k,hs,hk⟩ := (hpos.and_eventually (eventually_ge_atTop N)).exists
        exact ⟨k,hk,hs⟩
      choose g hg hsign using hg
      have hg' : Tendsto g atTop atTop := tendsto_atTop_mono hg tendsto_id
      refine Or.inl ⟨f ∘ g,1,hf'.comp hg',Or.inl rfl,hLarge.comp hg',?_⟩
      exact Eventually.of_forall fun k => by
        rw [Function.comp_apply,one_mul,abs_of_nonneg (hsign k)]
    · refine Or.inl ⟨f,-1,hf',Or.inr rfl,hLarge,?_⟩
      exact (not_frequently.mp hpos).mono fun k hk => by
        rw [abs_of_neg (lt_of_not_ge hk),neg_one_mul,neg_neg]

end C153.MovingC3
