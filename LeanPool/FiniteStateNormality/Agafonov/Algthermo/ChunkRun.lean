/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.UniversalPhase

/-!
# Exact chunk decomposition of a finite tape word

The actual gambler resets between complete chunks. One residual chunk
contributes a uniformly bounded loss at every cutoff.

This construction supports the Lutz–Nandakumar–Pulari entropy formulas
in Theorem 5.1, as used in §3 of *Partition functions of finite-state
energies and loss of normality*.
-/

@[expose] public section


namespace Agafonov.Algthermo
open scoped BigOperators
noncomputable section

/-- The code chunk at absolute index j. -/
def codeChunk {A : Type*} (x : ℕ → A) (K j : ℕ) : List A :=
  prefixList (fun a=>x (j*K+a)) K

/-- Every complete code chunk has the prescribed chunk length. -/
theorem codeChunk_length {A : Type*} (x : ℕ → A) (K j : ℕ) :
    (codeChunk x K j).length=K := by simp [codeChunk,prefixList]

private theorem codeChunk_succ {A : Type*} (x : ℕ → A) (K j : ℕ) :
    codeChunk x K (j+1)=codeChunk (fun n=>x (K+n)) K j := by
  unfold codeChunk
  congr 1
  funext i
  congr 1
  rw [Nat.succ_mul]
  omega

/-- Concatenating the first complete chunks gives the corresponding tape word. -/
theorem codeChunks_flatten {A : Type*} (x : ℕ → A) (K q : ℕ) :
    (List.ofFn (fun j : Fin q=>codeChunk x K j.val)).flatten=prefixList x (q*K) := by
  induction q generalizing x with
  | zero => simp [prefixList]
  | succ q ih =>
    rw [List.ofFn_succ,List.flatten_cons,Nat.succ_mul,Nat.add_comm (q*K) K,prefix_add]
    have T : (fun j : Fin q=>codeChunk x K j.succ.val) =
        (fun j : Fin q=>codeChunk (fun n=>x (K+n)) K j.val) := by
      funext j
      exact codeChunk_succ x K j.val
    rw [T,ih]
    simp [codeChunk]

/-- Quotient and remainder give precisely the word at cutoff N. -/
theorem cutoff_chunk_decomposition {A : Type*} (x : ℕ → A) (K N : ℕ) :
    prefixList x N =
      (List.ofFn (fun j : Fin (N/K)=>codeChunk x K j.val)).flatten ++
        prefixList (fun n=>x ((N/K)*K+n)) (N%K) := by
  have E : (N/K)*K+N%K=N := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod N K
  rw [codeChunks_flatten,← prefix_add,E]

private theorem phaseGaleLog_eq {b m k : ℕ} (hb : 0 < b) (hm : 0 < m) (hk : 0 < k)
    (s : ℝ) (w : List (Fin b)) :
    let G := universalPhaseGambler hb hm hk
    Real.log (G.galeValue s G.start w) =
      s*(w.length:ℝ)*Real.log (b:ℝ)+Real.log (stateWordLaw G G.start w) := by
  unfold universalPhaseGambler
  exact resetGambler_gale_log _ _ _ _ _ _ _ _

/-- One fixed constant absorbs the residual at all cutoff lengths.
The sum counts complete chunks, hence has exactly N/K terms. -/
theorem phaseGaleLog_lower_chunks {b m k : ℕ} (hb : 0 < b) (hm : 0 < m) (hk : 0 < k)
    (x : ℕ → Fin b) (s : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ N : ℕ,
      let K := phaseHorizon m k
      let G := universalPhaseGambler hb hm hk
      s*(N:ℝ)*Real.log (b:ℝ) +
        (∑ j : Fin (N/K), Real.log (universalPhaseMass b m k (codeChunk x K j.val))) - C ≤
          Real.log (G.galeValue s G.start (prefixList x N)) := by
  let K := phaseHorizon m k
  have Kpos : 0<K := Nat.lt_of_lt_of_le (Nat.mul_pos hk hm) (Nat.le_add_right _ _)
  obtain ⟨C,C0,Cbound⟩ := exists_reset_tail_log_bound (K:=K) (universalPhaseMass b m k)
  refine ⟨C,C0,?_⟩
  intro N
  let G := universalPhaseGambler hb hm hk
  let words := List.ofFn (fun j : Fin (N/K)=>codeChunk x K j.val)
  let tail := prefixList (fun n=>x ((N/K)*K+n)) (N%K)
  have whole : prefixList x N=words.flatten++tail := cutoff_chunk_decomposition x K N
  have full : ∀ w∈words,w.length=K := by
    intro w h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact codeChunk_length x K j.val
  have tailShort : tail.length≤K := by
    have R := Nat.le_of_lt (Nat.mod_lt N Kpos)
    simpa [tail,prefixList] using R
  have Word := universalPhaseGambler_chunks hb hm hk words full tail tailShort
  rw [← whole] at Word
  have ChunkSum :
      (words.map (fun w => Real.log (universalPhaseMass b m k w))).sum =
        ∑ j : Fin (N/K), Real.log (universalPhaseMass b m k (codeChunk x K j.val)) := by
    dsimp only [words]
    rw [List.map_ofFn,List.sum_ofFn]
    rfl
  rw [ChunkSum] at Word
  change s*(N:ℝ)*Real.log (b:ℝ) +
    (∑ j : Fin (N/K), Real.log (universalPhaseMass b m k (codeChunk x K j.val))) - C ≤
      Real.log (G.galeValue s G.start (prefixList x N))
  rw [phaseGaleLog_eq hb hm hk s,Word]
  have len : (prefixList x N).length=N := by simp [prefixList]
  rw [len,← add_assoc]
  rw [sub_eq_add_neg]; exact add_le_add_right (Cbound tail tailShort) _


end
end Agafonov.Algthermo
