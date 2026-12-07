/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Fintype.Prod

/-!
# Covered sliding starts in complete chunks

The first k*m starts in each complete chunk are partitioned by their
residue modulo m. All later starts can be assigned to one omitted bucket.

This construction supports the Lutz–Nandakumar–Pulari entropy formulas
in Theorem 5.1, as used in §3 of *Partition functions of finite-state
energies and loss of normality*.
-/

@[expose] public section


namespace Agafonov.Algthermo

/-- A covered start is a chunk index and its internal start position. -/
def coveredStart {C K J N : ℕ} (hJK : J ≤ K) (hCN : C * K ≤ N)
    (p : Fin C × Fin J) : Fin N :=
  ⟨p.1.val*K+p.2.val, by
    have h₁ : p.1.val+1 ≤ C := p.1.isLt
    have h₂ : p.2.val < K := p.2.isLt.trans_le hJK
    have h₃ := Nat.mul_le_mul_right K h₁
    rw [Nat.add_mul, Nat.one_mul] at h₃
    omega⟩

/-- Division and remainder recover a covered start's chunk and internal position. -/
theorem coveredStart_div_mod {C K J N : ℕ} (hK : 0 < K) (hJK : J ≤ K)
    (hCN : C * K ≤ N) (p : Fin C × Fin J) :
    ((coveredStart hJK hCN p : ℕ)/K, (coveredStart hJK hCN p : ℕ)%K) =
      (p.1.val, p.2.val) := by
  change ((p.1.val*K+p.2.val)/K, (p.1.val*K+p.2.val)%K) = _
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt (p.2.isLt.trans_le hJK), Nat.mod_eq_of_lt (p.2.isLt.trans_le hJK),
    Nat.zero_add]

/-- Different chunk-position pairs give different covered starts. -/
theorem coveredStart_injective {C K J N : ℕ} (hK : 0 < K) (hJK : J ≤ K)
    (hCN : C * K ≤ N) :
    Function.Injective (coveredStart hJK hCN) := by
  intro p q e
  have E := (coveredStart_div_mod hK hJK hCN p).symm.trans
    ((congrArg (fun i : Fin N => (i.val/K, i.val%K)) e).trans
      (coveredStart_div_mod hK hJK hCN q))
  exact Prod.ext (Fin.ext (congrArg Prod.fst E)) (Fin.ext (congrArg Prod.snd E))

/-- Only covered starts have a chunk and phase label; the other starts
are kept in the global observation law as an extra bucket. -/
def phaseBucket {C K J m N : ℕ} (i : Fin N) : Option (Fin C × Fin m) :=
  if h : i.val/K < C ∧ i.val%K < J ∧ 0 < m then
    some (⟨i.val/K,h.1⟩, ⟨i.val%K%m, Nat.mod_lt _ h.2.2⟩)
  else none

/-- A covered start belongs to its chunk and residue-class bucket. -/
theorem phaseBucket_covered {C K J m N : ℕ} (hK : 0 < K) (hm : 0 < m) (hJK : J ≤ K)
    (hCN : C * K ≤ N) (p : Fin C × Fin J) :
    phaseBucket (C:=C) (K:=K) (J:=J) (m:=m) (coveredStart hJK hCN p) =
      some (p.1, ⟨p.2.val%m,Nat.mod_lt _ hm⟩) := by
  unfold phaseBucket
  have H := coveredStart_div_mod hK hJK hCN p
  have l : (coveredStart hJK hCN p).val / K = p.1.val := congrArg Prod.fst H
  have r : (coveredStart hJK hCN p).val % K = p.2.val := congrArg Prod.snd H
  have hh : (coveredStart hJK hCN p).val / K < C ∧
      (coveredStart hJK hCN p).val % K < J ∧ 0 < m :=
    ⟨l.symm ▸ p.1.isLt,r.symm ▸ p.2.isLt,hm⟩
  rw [dite_eq_left hh]
  exact congrArg some (Prod.ext (Fin.ext l) (Fin.ext (congrArg (· % m) r)))

/-- Membership in a phase bucket implies membership in a covered chunk. -/
theorem covered_of_phaseBucket {C K J m N : ℕ} (hJK : J ≤ K) (hCN : C * K ≤ N)
    (i : Fin N) (j : Fin C × Fin m)
    (h : phaseBucket (C := C) (K := K) (J := J) (m := m) i = some j) :
    ∃ p : Fin C × Fin J, coveredStart hJK hCN p = i ∧ p.1 = j.1 ∧ p.2.val%m = j.2.val := by
  unfold phaseBucket at h
  split at h
  · rename_i hi
    have E := Option.some.inj h
    refine ⟨(⟨i.val/K,hi.1⟩,⟨i.val%K,hi.2.1⟩), Fin.ext ?_, ?_, ?_⟩
    · exact Nat.div_add_mod' i.val K
    · exact congrArg Prod.fst E
    · exact congrArg (fun p : Fin C × Fin m => p.2.val) E
  · cases h

/-- Within a complete chunk, one phase bucket consists of exactly the k
disjoint complete-block starting positions. -/
noncomputable def phaseBucketEquiv {C K k m N : ℕ} (hm : 0 < m)
    (hJK : k * m ≤ K) (hCN : C * K ≤ N) (chunk : Fin C) (phase : Fin m) :
    Fin k ≃ {i : Fin N // phaseBucket (C:=C) (K:=K) (J:=k*m) (m:=m) i =
      some (chunk,phase)} := by
  have slotBound (j : Fin k) : j.val*m + phase.val < k*m := by
    have h := Nat.mul_le_mul_right m (show j.val+1 ≤ k from j.isLt)
    rw [Nat.add_mul, Nat.one_mul] at h
    omega
  have key (j : Fin k) : (j.val*m+phase.val) % m = phase.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt phase.isLt]
  let p (j : Fin k) : Fin C × Fin (k*m) := (chunk, ⟨_, slotBound j⟩)
  let f (j : Fin k) : {i : Fin N // phaseBucket (C:=C) (K:=K) (J:=k*m) (m:=m) i =
      some (chunk,phase)} :=
    ⟨coveredStart hJK hCN (p j),by
      have hp := phaseBucket_covered (hm.trans_le (Nat.le_trans
        (Nat.le_mul_of_pos_left m (Nat.zero_lt_of_lt j.isLt)) hJK)) hm hJK hCN (p j)
      exact hp.trans (congrArg some (Prod.ext rfl (Fin.ext (key j))))⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b e
    have hK : 0 < K := (Nat.mul_pos (Nat.zero_lt_of_lt a.isLt) hm).trans_le hJK
    have hs := coveredStart_injective hK hJK hCN (congrArg Subtype.val e)
    apply Fin.ext
    have h := congrArg (fun v : Fin C × Fin (k*m) => v.2.val / m) hs
    change (a.val*m+phase.val)/m=(b.val*m+phase.val)/m at h
    simpa only [Nat.add_comm _ phase.val, Nat.add_mul_div_right _ _ hm,
      Nat.div_eq_of_lt phase.isLt, Nat.zero_add] using h
  · intro i
    obtain ⟨⟨q,j⟩, hq, eqc, eqr⟩ := covered_of_phaseBucket hJK hCN i.val
      (chunk,phase) i.property
    change q=chunk at eqc
    change j.val%m=phase.val at eqr
    subst q
    let a : Fin k := ⟨j.val/m,(Nat.div_lt_iff_lt_mul hm).mpr j.isLt⟩
    have ha : a.val*m+phase.val = j.val := by
      rw [← eqr, Nat.mul_comm]
      exact Nat.div_add_mod _ _
    refine ⟨a, Subtype.ext ?_⟩
    have hp : p a = (chunk,j) := Prod.ext rfl (Fin.ext ha)
    exact (congrArg (coveredStart hJK hCN) hp).trans hq

/-- The phase-bucket equivalence sends a block position to its absolute sample index. -/
theorem phaseBucketEquiv_apply {C K k m N : ℕ} (hm : 0 < m)
    (hJK : k * m ≤ K) (hCN : C * K ≤ N) (chunk : Fin C) (phase : Fin m) (j : Fin k) :
    (phaseBucketEquiv hm hJK hCN chunk phase j).val.val =
      chunk.val*K + (j.val*m+phase.val) := rfl

end Agafonov.Algthermo
