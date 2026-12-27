/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.VanDerWaalsCriticalInterface.Basic
public import LeanPool.VanDerWaalsCriticalInterface.Interval

/-! # Van der Waals critical interface: falsification

No single critical readout across systems returns
width, by explicit witness pairs. Readouts outside
the feasible ranges, disjoint recovered intervals,
and recovered-width mismatch between systems kill a
common width exactly, with errors included.
Mismatch kills, no refit. Candidate model only.
-/

namespace LeanPool.VanDerWaalsCriticalInterface

public section

theorem degeneracy_obstruction :
    (¬ ∃ f : Rat → Rat, ∀ b sigma : Rat,
        f (critV b sigma) = sigma)
      ∧ (¬ ∃ f : Rat → Rat,
          ∀ a b R sigma : Rat, 0 < a → 0 < b → 0 < R →
            0 ≤ sigma → f (critT a b R sigma) = sigma)
      ∧ (¬ ∃ f : Rat → Rat,
          ∀ a b sigma : Rat, 0 < a → 0 < b → 0 ≤ sigma →
            f (critP a b sigma) = sigma) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have h1 := hf 1 1
    have h2 := hf 2 0
    unfold critV at h1 h2
    grind
  · rintro ⟨f, hf⟩
    have h1 := hf 27 1 1 1 (by grind) (by grind) (by grind)
      (by grind)
    have h2 := hf 27 2 1 0 (by grind) (by grind) (by grind)
      (by grind)
    unfold critT at h1 h2
    grind
  · rintro ⟨f, hf⟩
    have h1 := hf 27 1 1 (by grind) (by grind) (by grind)
    have h2 := hf 27 2 0 (by grind) (by grind) (by grind)
    unfold critP at h1 h2
    grind

theorem falsification_kill_criteria
    {a b R a2 b2 R2 t v p lo1 hi1 lo2 hi2 : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (ha2 : 0 < a2) (hb2 : 0 < b2)
    (hR2 : 0 < R2) (hlo1 : 0 < lo1) (hlo2 : 0 < lo2) :
    (sharpT a b R < t →
        ∀ sigma : Rat, 0 ≤ sigma → critT a b R sigma ≠ t)
      ∧ (v < 3 * b →
          ∀ sigma : Rat, 0 ≤ sigma → critV b sigma ≠ v)
      ∧ (sharpP a b < p →
          ∀ sigma : Rat, 0 ≤ sigma → critP a b sigma ≠ p)
      ∧ (∀ sigma : Rat, 0 ≤ sigma →
          critP a b sigma * critV b sigma
            / (R * critT a b R sigma) = 3 / 8)
      ∧ (recSigmaT a b R lo1 < loBoundT a2 b2 R2 hi2 →
          ∀ sigma : Rat, 0 ≤ sigma →
            ¬ (lo1 ≤ critT a b R sigma
              ∧ critT a b R sigma ≤ hi1
              ∧ lo2 ≤ critT a2 b2 R2 sigma
              ∧ critT a2 b2 R2 sigma ≤ hi2))
      ∧ (∀ t1 t2 sigma : Rat, 0 ≤ sigma →
          critT a b R sigma = t1 →
          critT a2 b2 R2 sigma = t2 →
          recSigmaT a b R t1 = recSigmaT a2 b2 R2 t2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ht sigma hs heq
    have h1 := critT_le_sharpT ha hb hR hs
    grind
  · intro hv sigma hs heq
    unfold critV at heq
    grind
  · intro hp sigma hs heq
    have h1 := critP_le_sharpP ha hb hs
    grind
  · intro sigma hs
    exact invariant_three_eighths ha hb hR hs
  · intro hdis
    exact interval_disjoint_falsifies ha hb hR ha2 hb2 hR2
      hlo1 hlo2 hdis
  · intro t1 t2 sigma hs h1 h2
    rw [← h1, ← h2, recSigmaT_critT ha hb hR hs,
      recSigmaT_critT ha2 hb2 hR2 hs]

theorem capstone_van_der_waals_critical_interface
    {a b R T V sigma : Rat} (ha : 0 < a) (hb : 0 < b)
    (hR : 0 < R) (hT : 0 < T) (hs : 0 ≤ sigma)
    (hV : b + sigma < V) (hsharp : T < sharpT a b R) :
    0 < critSigma a b R T
      ∧ critP a b sigma * critV b sigma
          / (R * critT a b R sigma) = 3 / 8
      ∧ redP a b R T V sigma
          = redLaw (redT a b R T sigma) (redV b V sigma)
      ∧ recSigmaV b (critV b sigma) = sigma
      ∧ recSigmaT a b R (critT a b R sigma) = sigma
      ∧ (T < critT a b R sigma ↔ sigma < critSigma a b R T)
      ∧ (critT a b R sigma < T ↔ critSigma a b R T < sigma)
      ∧ spinBound 1 = 1
      ∧ (¬ ∃ f : Rat → Rat, ∀ b sigma : Rat,
          f (critV b sigma) = sigma) := by
  exact ⟨(critSigma_pos_iff ha hb hR hT).mpr hsharp,
    invariant_three_eighths ha hb hR hs,
    reduced_law ha hb hR hs hV, recSigmaV_critV,
    recSigmaT_critT ha hb hR hs,
    subcritical_iff ha hb hR hT hs,
    supercritical_iff ha hb hR hT hs, spin_bound_at_one,
    degeneracy_obstruction.1⟩
