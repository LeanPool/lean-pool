/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Stability.PatternBits
public import Mathlib.Data.Finset.Max

/-! Passing from the cyclic labellings of small patterns to the canonical
representatives used in the hypothesis. -/

@[expose] public section

namespace EN.Stability

open scoped BigOperators

private theorem pairIndex_comm {a : ℕ} (i j : Fin a) :
    LabelledPattern.pairIndex i j = LabelledPattern.pairIndex j i := by
  simp [LabelledPattern.pairIndex, min_comm, max_comm]

private theorem labeledAdj_comm {a : ℕ} (T : LabelledPattern a) (i j : Fin a) :
    T.adjacent i j = T.adjacent j i := by
  by_cases h : i = j
  · simp [h]
  · have hij : (i != j) = true := bne_iff_ne.mpr h
    have hji : (j != i) = true := bne_iff_ne.mpr (Ne.symm h)
    simp [LabelledPattern.adjacent, hij, hji, pairIndex_comm (i := i)]

private theorem labeledAdj_diag {a : ℕ} (T : LabelledPattern a) (i : Fin a) :
    T.adjacent i i = false := by simp [LabelledPattern.adjacent]

/-- The relabelled active graph, carrying along the repeated mark and leaves. -/
def relabelMarkedPattern {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (σ : Equiv.Perm (Fin (n.val + 2))) : LabelledPattern (n.val + 2) :=
  let x := σ T.firstMark.1
  let y := σ T.firstMark.2
  let mark := if x < y then (x, y) else (y, x)
  ⟨encodeMask (fun i j => T.adjacent (σ.symm i) (σ.symm j)),
    mark, mark, fun i => T.leaves (σ.symm i)⟩

theorem relabelMarkedPattern_adj {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (σ : Equiv.Perm (Fin (n.val + 2))) (i j : Fin (n.val + 2)) :
    (relabelMarkedPattern T σ).adjacent (σ i) (σ j) = T.adjacent i j := by
  change ((σ i != σ j) && (encodeMask (fun k l => T.adjacent (σ.symm k) (σ.symm l))).val.testBit
    (LabelledPattern.pairIndex (σ i) (σ j))) = T.adjacent i j
  rw [encodeMask_correct _ (fun k l => labeledAdj_comm T (σ.symm k) (σ.symm l))
    (fun k => labeledAdj_diag T (σ.symm k))]
  simp

private theorem sum_symmetric {a : ℕ} (f : Fin a → Fin a → ℕ)
    (hcomm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    2 * (∑ i, ∑ j, if i < j then f i j else 0) = ∑ i, ∑ j, f i j := by
  have hswap :
      (∑ i, ∑ j, if j < i then f i j else 0) = ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hcomm i j]
  rw [two_mul]
  nth_rw 2 [← hswap]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, hij.not_gt]
  · simp [hdiag]
  · simp [hji, hji.not_gt]

/-- The graph masks in two labellings agree when the composite relabelling agrees. -/
private theorem key_mask_relabel {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (σ τ : Equiv.Perm (Fin (n.val + 2))) :
    (∑ i, ∑ j,
        if i < j ∧ (relabelMarkedPattern T σ).adjacent i j = true then
          2 ^ LabelledPattern.pairIndex (τ i) (τ j) else 0) =
      ∑ i, ∑ j, if i < j ∧ T.adjacent i j = true then
        2 ^ LabelledPattern.pairIndex ((σ.trans τ) i) ((σ.trans τ) j) else 0 := by
  let R := relabelMarkedPattern T σ
  let f (i j : Fin (n.val + 2)) : ℕ :=
    if R.adjacent i j = true then 2 ^ LabelledPattern.pairIndex (τ i) (τ j) else 0
  let g (i j : Fin (n.val + 2)) : ℕ :=
    if T.adjacent i j = true then 2 ^ LabelledPattern.pairIndex ((σ.trans τ) i) ((σ.trans τ) j)
      else 0
  simp only [ite_and]
  change (∑ i, ∑ j, if i < j then f i j else 0) = ∑ i, ∑ j, if i < j then g i j else 0
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [sum_symmetric f (fun i j => by simp only [f, labeledAdj_comm R i j, pairIndex_comm (τ i) (τ
    j)])
    (fun i => by simp [f, labeledAdj_diag]),
    sum_symmetric g (fun i j => by simp only [g, labeledAdj_comm T i j,
      pairIndex_comm ((σ.trans τ) i) ((σ.trans τ) j)]) (fun i => by simp [g, labeledAdj_diag])]
  symm
  apply Fintype.sum_equiv σ
  intro i
  apply Fintype.sum_equiv σ
  intro j
  simp [f, g, R, relabelMarkedPattern_adj]

theorem key_relabel {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (hmark : T.secondMark = T.firstMark) (σ τ : Equiv.Perm (Fin (n.val + 2))) :
    (relabelMarkedPattern T σ).key τ = T.key (σ.trans τ) := by
  unfold LabelledPattern.key
  rw [key_mask_relabel]
  simp only [hmark, min_self, max_self]
  have hm :
      LabelledPattern.pairIndex (τ (relabelMarkedPattern T σ).firstMark.1)
        (τ (relabelMarkedPattern T σ).firstMark.2) =
      LabelledPattern.pairIndex ((σ.trans τ) T.firstMark.1) ((σ.trans τ) T.firstMark.2) := by
    unfold relabelMarkedPattern
    dsimp only [Equiv.trans_apply]
    split
    · rfl
    · exact pairIndex_comm _ _
  have hm' : (relabelMarkedPattern T σ).secondMark = (relabelMarkedPattern T σ).firstMark := rfl
  simp only [hm', min_self, max_self, hm]
  rfl

theorem activeConnected_relabel {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (σ : Equiv.Perm (Fin (n.val + 2))) (h : T.activeConnected) :
    (relabelMarkedPattern T σ).activeConnected := by
  intro S hn hu
  let S' := S.map σ.symm.toEmbedding
  have hnot : S' ≠ Finset.univ := by
    intro he
    apply hu
    have hh := congrArg (Finset.map σ.toEmbedding) he
    simpa [S', Finset.map_map] using hh
  have hmem (i : Fin (n.val + 2)) : i ∈ S' ↔ σ i ∈ S := by
    simp [S']
  obtain ⟨i, hi, j, hj, hadj⟩ := h S' hn.map hnot
  exact ⟨σ i, (hmem i).mp hi, σ j, fun hh => hj ((hmem j).mpr hh), by
    rw [relabelMarkedPattern_adj]; exact hadj⟩

/-- A connected, double-marked labelled graph within the position bound
has a canonical representative. The relabelling preserves all its active
edges and leaf counts and sends the mark to the unordered canonical mark. -/
theorem exists_pattern_relabel {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (hmark : T.secondMark = T.firstMark) (hconn : T.activeConnected)
    (hedge : T.adjacent T.firstMark.1 T.firstMark.2 = true)
    (hsize : n.val + 2 + (∑ i, (T.leaves i).val) ≤ 7) :
    ∃ (K : Pattern) (σ : Fin (n.val + 2) ≃ K.Active),
      (∀ i j, T.adjacent i j = K.data.adjacent (σ i) (σ j)) ∧
      (∀ i, T.leaves i = K.data.leaves (σ i)) ∧
      ((σ T.firstMark.1, σ T.firstMark.2) = K.data.firstMark ∨
        (σ T.firstMark.2, σ T.firstMark.1) = K.data.firstMark) ∧
      K.data.secondMark = K.data.firstMark := by
  classical
  let univ : Finset (Equiv.Perm (Fin (n.val + 2))) := Finset.univ
  obtain ⟨σ, _, hmin⟩ := Finset.exists_min_image univ T.key
    ⟨Equiv.refl _, Finset.mem_univ _⟩
  let R := relabelMarkedPattern T σ
  have hrep : R.secondMark = R.firstMark := rfl
  have hneq : σ T.firstMark.1 ≠ σ T.firstMark.2 := by
    intro he
    simp [σ.injective he, labeledAdj_diag] at hedge
  have hsorted : R.firstMark.1 < R.firstMark.2 := by
    unfold R relabelMarkedPattern
    dsimp only
    split
    · assumption
    · exact lt_of_le_of_ne (le_of_not_gt ‹¬_›) hneq.symm
  have hRelabel :
      (σ T.firstMark.1, σ T.firstMark.2) = R.firstMark ∨
        (σ T.firstMark.2, σ T.firstMark.1) = R.firstMark := by
    unfold R relabelMarkedPattern
    dsimp only
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hadj : R.adjacent R.firstMark.1 R.firstMark.2 = true := by
    rcases hRelabel with h | h
    · rw [← h, relabelMarkedPattern_adj]
      exact hedge
    · rw [← h, relabelMarkedPattern_adj, labeledAdj_comm T]
      exact hedge
  have hs : (∑ i, (R.leaves i).val) = ∑ i, (T.leaves i).val :=
    (σ.symm.sum_comp fun i => (T.leaves i).val)
  have hv : R.valid := by
    refine ⟨by rwa [hs], activeConnected_relabel T σ hconn, hsorted, hadj,
      ?_, ?_, ?_, ?_⟩
    · simpa only [hrep] using hsorted
    · simpa only [hrep] using hadj
    · rw [hrep]
    · intro τ
      change (relabelMarkedPattern T σ).key (Equiv.refl _) ≤ (relabelMarkedPattern T σ).key τ
      rw [key_relabel T hmark, key_relabel T hmark, Equiv.trans_refl]
      exact hmin _ (Finset.mem_univ _)
  refine ⟨⟨⟨n, R⟩, hv⟩, σ, fun i j => (relabelMarkedPattern_adj T σ i j).symm, ?_, hRelabel, hrep⟩
  intro i
  change T.leaves i = T.leaves (σ.symm (σ i))
  rw [σ.symm_apply_apply]

/-- The finite cut characterization of connectedness used for the active graph. -/
def ConnectedAdj {n : ℕ} (adj : Fin n → Fin n → Bool) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    ∃ i ∈ S, ∃ j : Fin n, j ∉ S ∧ adj i j = true

instance {n : ℕ} (adj : Fin n → Fin n → Bool) : Decidable (ConnectedAdj adj) := by
  unfold ConnectedAdj
  infer_instance

theorem connectedAdj_extend {n : ℕ} {adj : Fin n → Fin n → Bool} (hc : ConnectedAdj adj)
    {sig : Fin n → Bool} (hs : ∃ i, sig i = true) : ConnectedAdj (extendAdj adj sig) := by
  intro S hn hProper
  let old := (Finset.univ : Finset (Fin n)).filter fun i => i.castSucc ∈ S
  have hmem (i : Fin n) : i ∈ old ↔ i.castSucc ∈ S := by simp [old]
  obtain ⟨i₀, hi₀⟩ := hs
  by_cases hlast : Fin.last n ∈ S
  · by_cases hOld : old.Nonempty
    · have hNotAll : old ≠ Finset.univ := by
        intro hAll
        apply hProper
        apply Finset.eq_univ_of_forall
        intro i
        induction i using Fin.lastCases with
        | last => exact hlast
        | cast i => exact (hmem i).mp (hAll ▸ Finset.mem_univ i)
      obtain ⟨i, hi, j, hj, hij⟩ := hc old hOld hNotAll
      exact ⟨i.castSucc, (hmem i).mp hi, j.castSucc, fun h => hj ((hmem j).mpr h),
        by simpa [extendAdj] using hij⟩
    · exact ⟨Fin.last n, hlast, i₀.castSucc,
        fun h => hOld ⟨i₀, (hmem i₀).mpr h⟩, by simpa [extendAdj] using hi₀⟩
  · by_cases hOld : old = Finset.univ
    · exact ⟨i₀.castSucc, (hmem i₀).mp (hOld ▸ Finset.mem_univ i₀),
        Fin.last n, hlast, by simpa [extendAdj] using hi₀⟩
    · obtain ⟨v, hv⟩ := hn
      have hNonempty : old.Nonempty := by
        induction v using Fin.lastCases with
        | last => exact (hlast hv).elim
        | cast v => exact ⟨v, (hmem v).mpr hv⟩
      obtain ⟨i, hi, j, hj, hij⟩ := hc old hNonempty hOld
      exact ⟨i.castSucc, (hmem i).mp hi, j.castSucc, fun h => hj ((hmem j).mpr h),
        by simpa [extendAdj] using hij⟩

/-- Encode and canonically relabel a connected, loopless symmetric active graph
with a repeated mark and no inactive leaves. -/
theorem exists_pattern_of_activeAdj (n : Fin 6)
    (adj : Fin (n.val + 2) → Fin (n.val + 2) → Bool)
    (hs : ∀ i j, adj i j = adj j i) (hl : ∀ i, adj i i = false)
    (hc : ConnectedAdj adj) (mark : Fin (n.val + 2) × Fin (n.val + 2))
    (he : adj mark.1 mark.2 = true) :
    ∃ (K : Pattern) (σ : Fin (n.val + 2) ≃ K.Active),
      (∀ i j, adj i j = K.data.adjacent (σ i) (σ j)) ∧
      (∀ i, K.data.leaves i = 0) ∧
      ((σ mark.1, σ mark.2) = K.data.firstMark ∨
        (σ mark.2, σ mark.1) = K.data.firstMark) ∧
      K.data.secondMark = K.data.firstMark := by
  let T : LabelledPattern (n.val + 2) := ⟨encodeMask adj, mark, mark, fun _ => 0⟩
  have hadj (i j) : T.adjacent i j = adj i j := encodeMask_correct adj hs hl i j
  have hT : T.activeConnected := by
    unfold LabelledPattern.activeConnected
    simp_rw [hadj]
    exact hc
  have hsize : n.val + 2 + (∑ i, (T.leaves i).val) ≤ 7 := by
    have hn := n.isLt
    simp [T]
    omega
  obtain ⟨K, σ, hadj', hleaf, hm, hr⟩ :=
    exists_pattern_relabel T rfl hT ((hadj _ _).trans he) hsize
  refine ⟨K, σ, fun i j => (hadj i j).symm.trans (hadj' i j), ?_, hm, hr⟩
  intro i
  simpa only [σ.apply_symm_apply] using (hleaf (σ.symm i)).symm

end EN.Stability
