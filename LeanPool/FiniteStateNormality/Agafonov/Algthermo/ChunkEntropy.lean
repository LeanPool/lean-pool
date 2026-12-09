/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.ChunkPartition
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.PooledEntropy
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.UniversalBlock

/-!
# Pooling all covered phases of a long sample

Every complete chunk contributes all m phases. The observations near
chunk edges and in the incomplete tail stay in the global sample.

This construction supports the Lutz–Nandakumar–Pulari entropy formulas
in Theorem 5.1, as used in §3 of *Partition functions of finite-state
energies and loss of normality*.
-/

@[expose] public section



namespace Agafonov.Algthermo

open scoped BigOperators

noncomputable section

/-- The observation at a specified chunk, phase and block position. -/
def phaseObservation {C K k m N : ℕ} {A : Type*}
    (hm : 0 < m) (hJK : k * m ≤ K) (hCN : C * K ≤ N)
    (x : Fin N → A) (q : Fin C) (r : Fin m) (i : Fin k) : A :=
  x (phaseBucketEquiv hm hJK hCN q r i).val

private theorem phase_sample_reindex {C K k m N : ℕ} {A : Type*}
    [DecidableEq A] (hm : 0 < m) (hJK : k * m ≤ K) (hCN : C * K ≤ N)
    (x : Fin N → A) (q : Fin C) (r : Fin m) (a : A) :
    finiteSampleLaw (Finset.univ.filter (fun i =>
      phaseBucket (C:=C) (K:=K) (J:=k*m) (m:=m) i = some (q,r))) x a =
      observedProb (phaseObservation hm hJK hCN x q r) a := by
  let S := (Finset.univ : Finset (Fin N)).filter (fun i =>
    phaseBucket (C:=C) (K:=K) (J:=k*m) (m:=m) i = some (q,r))
  let e := (phaseBucketEquiv hm hJK hCN q r).trans
    (Equiv.subtypeEquivRight (fun i => show _ ↔ i ∈ S from
      (by simp [S])))
  have h := finiteSampleLaw_reindex S e x a
  rw [← h]
  change finiteSampleLaw Finset.univ (phaseObservation hm hJK hCN x q r) a = _
  simp only [finiteSampleLaw, observedProb, observedCount, Finset.card_univ, Fintype.card_fin]

private theorem phase_weight {C K k m N : ℕ} (hm : 0 < m) (hJK : k * m ≤ K)
    (hCN : C * K ≤ N) (q : Fin C) (r : Fin m) :
    finiteSampleLaw (Finset.univ : Finset (Fin N))
      (phaseBucket (C:=C) (K:=K) (J:=k*m) (m:=m)) (some (q,r)) =
      (k : ℝ)/(N : ℝ) := by
  let S := (Finset.univ : Finset (Fin N)).filter (fun i =>
    phaseBucket (C:=C) (K:=K) (J:=k*m) (m:=m) i = some (q,r))
  let e := (phaseBucketEquiv hm hJK hCN q r).trans
    (Equiv.subtypeEquivRight (fun i => show _ ↔ i ∈ S from
      (by simp [S])))
  have hc : k = S.card :=
    (Fintype.card_fin k).symm.trans ((Fintype.card_congr e).trans (Fintype.card_coe S))
  unfold finiteSampleLaw
  rw [Finset.card_univ, Fintype.card_fin]
  have eS : ((Finset.univ : Finset (Fin N)).filter (fun i =>
      phaseBucket (C:=C) (K:=K) (J:=k*m) (m:=m) i = some (q,r))).card = S.card := by
    congr 1
  calc
    _ = (S.card : ℝ) / (N : ℝ) := congrArg (fun a : ℕ => (a : ℝ) / (N : ℝ)) eS
    _ = _ := congrArg (fun a : ℕ => (a : ℝ) / (N : ℝ)) hc.symm

/-- The pooled local log-score controls the global log-score. The
uncovered-start bucket has a nonpositive log-score and can be dropped. -/
theorem observed_phase_log_pool {C K k m N : ℕ} {A : Type*}
    [Fintype A] [DecidableEq A] (hm : 0 < m) (hJK : k * m ≤ K)
    (hCN : C * K ≤ N) (hN : 0 < N) (x : Fin N → A) :
    (∑ a, observedProb x a * Real.log (observedProb x a)) ≤
      (k : ℝ)/(N : ℝ) * (∑ q : Fin C, ∑ r : Fin m,
        ∑ a, observedProb (phaseObservation hm hJK hCN x q r) a *
          Real.log (observedProb (phaseObservation hm hJK hCN x q r) a)) := by
  let bucket := phaseBucket (C:=C) (K:=K) (J:=k*m) (m:=m) (N:=N)
  let U : Finset (Fin N) := Finset.univ
  let P := fun j => finiteSampleLaw (U.filter fun i => bucket i = j) x
  have h := finiteSampleLaw_log_pool U bucket x ⟨⟨0,hN⟩,Finset.mem_univ _⟩
  have hn : finiteSampleLaw U bucket none * (∑ a, P none a * Real.log (P none a)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (finiteSampleLaw_nonnegative U bucket _)
    apply Finset.sum_nonpos
    intro a _
    have nonneg := finiteSampleLaw_nonnegative (U.filter fun i => bucket i = none) x a
    apply mul_nonpos_of_nonneg_of_nonpos nonneg
    apply Real.log_nonpos nonneg
    apply div_le_one_of_le₀
    · exact_mod_cast Finset.card_filter_le _ _
    · exact Nat.cast_nonneg _
  simp only [Fintype.sum_option] at h
  have h' : (∑ a, finiteSampleLaw U x a * Real.log (finiteSampleLaw U x a)) ≤
      ∑ j : Fin C × Fin m, finiteSampleLaw U bucket (some j) *
        (∑ a, P (some j) a * Real.log (P (some j) a)) :=
    h.trans (add_le_of_nonpos_left hn)
  have hw (q : Fin C) (r : Fin m) : finiteSampleLaw U bucket (some (q,r)) =
      (k : ℝ)/(N : ℝ) := phase_weight hm hJK hCN q r
  have hs (q : Fin C) (r : Fin m) (a : A) :
      P (some (q,r)) a = observedProb (phaseObservation hm hJK hCN x q r) a :=
    phase_sample_reindex hm hJK hCN x q r a
  rw [Fintype.sum_prod_type] at h'
  simp_rw [hw,hs,← Finset.mul_sum] at h'
  simpa only [U, finiteSampleLaw, observedProb, observedCount, Finset.card_univ,
    Fintype.card_fin] using h'

end
end Agafonov.Algthermo
