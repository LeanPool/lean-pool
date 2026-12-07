/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.BlockFamilyDefs
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.ChunkEntropy
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.PrefixUpper
public import Mathlib.Data.List.Nodup

/-! # The exact empirical law of the phase sample
This construction supports the Lutz–Nandakumar–Pulari entropy formulas
in Theorem 5.1, as used in §3 of *Partition functions of finite-state
energies and loss of normality*.
-/

@[expose] public section



namespace Agafonov.Algthermo
open scoped BigOperators
noncomputable section

private theorem sliding_count_filter {A : Type*} [DecidableEq A]
    (x : ℕ → A) (N n : ℕ) (w : Fin n → A) :
    wordCount x (List.ofFn w) N =
      ((Finset.range N).filter fun i => (fun j : Fin n => x (i + j.val)) = w).card := by
  simp only [wordCount, prefixList, List.length_ofFn, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext i
  simp only [List.toFinset_filter, Finset.mem_filter, List.mem_toFinset, List.mem_range,
    Finset.mem_range, decide_eq_true_eq, List.ofFn_inj]
  tauto

/-- The observations in Fin N are exactly the pinned all-starts sample. -/
theorem observedProb_eq_empiricalLaw {A : Type*} [DecidableEq A]
    (x : ℕ → A) (N m : ℕ) (w : Fin m → A) :
    observedProb (fun i : Fin N => fun j : Fin m => x (i.val+j.val)) w =
      empiricalLaw x N m w := by
  unfold observedProb observedCount empiricalLaw
  rw [sliding_count_filter]
  congr 2
  change ((Finset.univ : Finset (Fin N)).filter (fun i => (fun j : Fin m =>
    x (i.val+j.val)) = w)).card =
    ((Finset.range N).filter fun i => (fun j : Fin m => x (i+j.val)) = w).card
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,(Finset.mem_filter.mp hi).2⟩
  · intro a _ b _ he
    exact Fin.ext he
  · intro i hi
    have hg := Finset.mem_filter.mp hi
    exact ⟨⟨i,Finset.mem_range.mp hg.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg.2⟩,rfl⟩

private theorem phaseObservation_eq {b m k N : ℕ}
    (hm : 0 < m) (x : ℕ → Fin b) (q : Fin (N / phaseHorizon m k)) (r : Fin m) :
    phaseObservation hm (show k*m ≤ phaseHorizon m k from Nat.le_add_right _ _)
      (Nat.div_mul_le_self N (phaseHorizon m k))
      (fun i : Fin N => fun j : Fin m => x (i.val+j.val)) q r =
    commonPhaseBlocks r (fun i => x (q.val*phaseHorizon m k+i.val)) := by
  funext i j
  rw [commonPhaseBlocks_eq]
  unfold phaseObservation
  dsimp only
  rw [phaseBucketEquiv_apply]
  congr 1
  omega

/-- Entropy pooling on the literal sliding-start sample for every chosen
number of blocks per chunk. -/
theorem phase_empirical_pool {b m : ℕ} (hm : 0 < m) (x : ℕ → Fin b)
    (k N : ℕ) (hN : 0 < N) :
    -(N : ℝ) * (-(∑ w : Fin m → Fin b, empiricalLaw x N m w *
      Real.log (empiricalLaw x N m w))) / (m : ℝ) ≤
    (k : ℝ)/(m : ℝ) *
      (∑ j : Fin (N/phaseHorizon m k),∑ r : Fin m,phaseLocalScore (k:=k) x j r) := by
  have h := observed_phase_log_pool (C:=N/phaseHorizon m k) (K:=phaseHorizon m k)
    (k:=k) (m:=m) (N:=N) hm (Nat.le_add_right _ _) (Nat.div_mul_le_self _ _) hN
    (fun i : Fin N => fun j : Fin m => x (i.val+j.val))
  simp only [observedProb_eq_empiricalLaw, phaseObservation_eq hm x] at h
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have H := mul_le_mul_of_nonneg_left h (div_nonneg hn.le hm'.le)
  calc
    _ = (N : ℝ) / (m : ℝ) *
        (∑ w : Fin m → Fin b, empiricalLaw x N m w * Real.log (empiricalLaw x N m w)) := by
      ring
    _ ≤ _ := H.trans_eq (by
      simp only [phaseLocalScore]
      field_simp [hn.ne', hm'.ne'])

/-- The actual universal phase gambler has the entropy lower bound
at every positive cutoff, for the literal overlapping empirical law. -/
theorem phase_gale_empirical_lower {b m k : ℕ} (hb : 0 < b) (hm : 0 < m) (hk : 0 < k)
    (x : ℕ → Fin b) (s : ℝ) :
    let H := fun N => -(∑ w : Fin m → Fin b, empiricalLaw x N m w *
      Real.log (empiricalLaw x N m w))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      let G := universalPhaseGambler hb hm hk
      s * Real.log (b : ℝ) - H N / (m : ℝ) -
        phaseCodeCost b m k / (phaseHorizon m k : ℝ) - C / (N : ℝ) ≤
        Real.log (G.galeValue s G.start (prefixList x N)) / (N : ℝ) := by
  dsimp only
  apply phaseGaleLog_lower_pooled hb hm hk x s
  exact fun N hN => phase_empirical_pool hm x k N hN

end
end Agafonov.Algthermo
