/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.UniversalBlock
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.PhaseMass
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.ResetGambler

/-!
# Universal phase weights realized by a reset gambler

At every full horizon the phase mixture incurs only the block-code regret,
the cost of uncovered letters and the logarithm of the number of phases.

This construction supports the Lutz–Nandakumar–Pulari entropy formulas
in Theorem 5.1, as used in §3 of *Partition functions of finite-state
energies and loss of normality*.
-/

@[expose] public section


namespace Agafonov.Algthermo
open scoped BigOperators
noncomputable section

/-- The fixed full-block law on the alphabet of length-m words. -/
def phaseBlockLaw (b m k : ℕ) : (Fin k→Fin m→Fin b)→ℝ :=
  universalBlockMass k

private theorem phaseBlockLaw_pos {b m k : ℕ} (hb : 0 < b) (w : Fin k → Fin m → Fin b) :
    0<phaseBlockLaw b m k w := by
  let : Nonempty (Fin m→Fin b) := ⟨fun _=>⟨0,hb⟩⟩
  exact universalBlockMass_pos k w

private theorem phaseBlockLaw_sum {b m k : ℕ} (hb : 0 < b) :
    ∑ w,phaseBlockLaw b m k w=1 := by
  let : Nonempty (Fin m→Fin b) := ⟨fun _=>⟨0,hb⟩⟩
  exact sum_universalBlockMass k k

private theorem phaseBlockLaw_rational {b m k : ℕ} (w : Fin k → Fin m → Fin b) :
    ∃ r : ℚ, (r:ℝ)=phaseBlockLaw b m k w :=
  universalBlockMass_rational k w

/-- Cylinder masses obtained by averaging the universal block code over all phases. -/
def universalPhaseMass (b m k : ℕ) : List (Fin b)→ℝ :=
  phaseCylinder (phaseBlockLaw b m k)

theorem universalPhaseMass_pos {b m k : ℕ} (hb : 0 < b) (hm : 0 < m)
    (w : List (Fin b)) (inside : w.length ≤ phaseHorizon m k) :
    0<universalPhaseMass b m k w :=
  phaseCylinder_pos hb hm _ (phaseBlockLaw_pos hb) w inside

theorem universalPhaseMass_consistent {b m k : ℕ}
    (q : List (Fin b)) (inside : q.length < phaseHorizon m k) :
    (∑ a,universalPhaseMass b m k (q++[a]))=universalPhaseMass b m k q :=
  phaseCylinder_consistent _ q inside

/-- The universal phase code assigns mass one to the empty word. -/
theorem universalPhaseMass_empty {b m k : ℕ} (hb : 0 < b) (hm : 0 < m) :
    universalPhaseMass b m k []=1 :=
  phaseCylinder_empty hb hm _ (phaseBlockLaw_sum hb)

private theorem universalPhaseMass_rational {b m k : ℕ} (w : List (Fin b)) :
    ∃ r : ℚ, (r:ℝ)=universalPhaseMass b m k w :=
  phaseCylinder_rational _ phaseBlockLaw_rational w

/-- The one fixed rational gambler used on successive full chunks. -/
def universalPhaseGambler {b m k : ℕ} (hb : 0 < b) (hm : 0 < m) (hk : 0 < k) :
    WeightedGambler (LetterDistribution.uniform b hb)
      (ResetMemory (Fin b) (phaseHorizon m k)) :=
  resetGambler hb (Nat.lt_of_lt_of_le (Nat.mul_pos hk hm) (Nat.le_add_right _ _))
    (universalPhaseMass b m k) (universalPhaseMass_pos hb hm)
    (universalPhaseMass_consistent)

/-- The universal phase gambler uses rational wagers. -/
theorem universalPhaseGambler_rational {b m k : ℕ} (hb : 0 < b) (hm : 0 < m) (hk : 0 < k) :
    (universalPhaseGambler hb hm hk).RationalWagers :=
  resetGambler_rational _ _ _ _ _ (fun w _=>universalPhaseMass_rational w)

/-- The universal phase gambler has strictly positive multipliers. -/
theorem universalPhaseGambler_positive {b m k : ℕ} (hb : 0 < b) (hm : 0 < m) (hk : 0 < k) :
    (universalPhaseGambler hb hm hk).Positive :=
  resetGambler_positive _ _ _ _ _

/-- Resetting realizes the product of universal phase masses on complete chunks and the remaining
  tail. -/
theorem universalPhaseGambler_chunks {b m k : ℕ} (hb : 0 < b) (hm : 0 < m) (hk : 0 < k)
    (chunks : List (List (Fin b)))
    (full : ∀ w ∈ chunks, w.length = phaseHorizon m k)
    (tail : List (Fin b)) (short : tail.length ≤ phaseHorizon m k) :
    let G := universalPhaseGambler hb hm hk
    Real.log (stateWordLaw G G.start (chunks.flatten++tail)) =
      (chunks.map (fun w => Real.log (universalPhaseMass b m k w))).sum +
        Real.log (universalPhaseMass b m k tail) :=
  resetGambler_chunk_log _ _ _ _ _ (universalPhaseMass_empty hb hm) chunks full tail short

/-- Log likelihood is bounded below by the empirical score of any one
phase. The same cost applies to every phase, so one can average them. -/
theorem universalPhaseMass_log_ge {b m k : ℕ} (hb : 0 < b) (hm : 0 < m) (hk : 0 < k)
    (phase : Fin m) (w : Fin (phaseHorizon m k) → Fin b) :
    let obs := observedProb (commonPhaseBlocks phase w)
    (k:ℝ)*(∑ a,obs a * Real.log (obs a)) -
      (Fintype.card (Fin m→Fin b):ℝ)*(1+Real.log (k+1:ℕ)) -
      ((m-1:ℕ):ℝ)*Real.log (b:ℝ) - Real.log (m:ℝ) ≤
        Real.log (universalPhaseMass b m k (List.ofFn w)) := by
  let : Nonempty (Fin m→Fin b) := ⟨fun _=>⟨0,hb⟩⟩
  have U := universalBlockMass_entropy_bound (commonPhaseBlocks phase w) hk
  have M := phaseMixture_log_ge hb hm (phaseBlockLaw b m k) (phaseBlockLaw_pos hb) phase w
  unfold universalPhaseMass
  rw [phaseCylinder_full]
  exact (sub_le_sub_right (sub_le_sub_right U _) _).trans M


end
end Agafonov.Algthermo
