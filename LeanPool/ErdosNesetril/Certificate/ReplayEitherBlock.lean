/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayContributionSupport

/-! A gluing verified in either orientation gives the same matrix entry
and uses only canonical pattern keys. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

theorem replayBlock_nonneg_either {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (block : CertificateBlock) (root : TypeKey) [Nonempty (Fin root.size)]
    (flags : (i : Fin block.flags.size) →
      RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize))
    (q : Fin block.flags.size → Fin block.flags.size → ℚ)
    (keys : Fin block.flags.size → Fin block.flags.size → List PatternKey)
    (hq : ∀ i j, q i j = replaySquareCoefficient block i.val j.val)
    (hkeys : ∀ i j, i ≤ j → q i j ≠ 0 →
      (flags i).replayGluing (flags j) = some (keys i j) ∨
        (flags j).replayGluing (flags i) = some (keys i j))
    (hweights : ∀ s ∈ block.squares.toList, 0 ≤ s.weight)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayBlockTable q (reflectUpperKeys keys)) (fun K => tK K H w D) := by
  rw [evaluate_replayBlockTable]
  let g (i j : Fin block.flags.size) := RootedFlag.labelledGluingDensity H w D (flags i) (flags j)
  have hpsd : (Matrix.of g).PosSemidef :=
    RootedFlag.densityMatrix_posSemidef _ H w D flags hD hmax hw
  have hsymm (i j) : g j i = g i j := by
    have he := congrArg (fun A : Matrix (Fin block.flags.size) (Fin block.flags.size) ℝ => A i j)
      hpsd.isHermitian
    simpa using he
  have hqComm (i j) : q i j = q j i := by
    rw [hq, hq, replaySquareCoefficient_comm]
  have hupper (i j) (hij : i ≤ j) (hijq : q i j ≠ 0) :
      evaluate (gluingKeysTable (keys i j)) (fun K => tK K H w D) = g i j := by
    rcases hkeys i j hij hijq with h | h
    · obtain ⟨ps, hps, hval⟩ := RootedFlag.replayGluing_density H w D _ _ _ h
      rw [← hps, evaluate_gluingKeysTable, hval]
    · obtain ⟨ps, hps, hval⟩ := RootedFlag.replayGluing_density H w D _ _ _ h
      rw [← hps, evaluate_gluingKeysTable, hval]
      exact hsymm i j
  have hentry (i j) :
      (q i j : ℝ) * evaluate (gluingKeysTable (reflectUpperKeys keys i j)) (fun K => tK K H w D) =
        (q i j : ℝ) * g i j := by
    by_cases hz : q i j = 0
    · simp [hz]
    by_cases hij : i ≤ j
    · rw [reflectUpperKeys, ite_eq_left hij, hupper i j hij hz]
    · have hji : j ≤ i := le_of_not_ge hij
      rw [reflectUpperKeys, ite_eq_right hij, hupper j i hji (hqComm i j ▸ hz), hsymm i j]
  simp_rw [hentry, hq, replaySquareCoefficient_eq]
  exact squareTable_nonneg block _ hpsd hweights

theorem replayBlockTerms_canonical_either (block : CertificateBlock) (root : TypeKey)
    (flags : (i : Fin block.flags.size) →
      RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize))
    (q : Fin block.flags.size → Fin block.flags.size → ℚ)
    (keys : Fin block.flags.size → Fin block.flags.size → List PatternKey)
    (hq : ∀ i j, q i j = replaySquareCoefficient block i.val j.val)
    (hkeys : ∀ i j, i ≤ j → q i j ≠ 0 →
      (flags i).replayGluing (flags j) = some (keys i j) ∨
        (flags j).replayGluing (flags i) = some (keys i j)) :
    ReplayCanonicalSupport (replayBlockTerms q (reflectUpperKeys keys)) := by
  have hc (i j) (hij : i ≤ j) (hijq : q i j ≠ 0) (k) (hk : k ∈ keys i j) :
      ∃ K : Pattern, serialize K = k := by
    rcases hkeys i j hij hijq with h | h <;>
      exact RootedFlag.replayGluing_canonical _ _ _ h _ hk
  apply ReplayCanonicalSupport.of_nonzero_rows
  intro a ha hn
  unfold replayBlockTerms at ha
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ha
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
  by_cases h : i ≤ j
  · rw [reflectUpperKeys, ite_eq_left h] at hk
    exact hc i j h hn k hk
  · rw [reflectUpperKeys, ite_eq_right h] at hk
    have hcomm : q j i = q i j := by rw [hq, hq, replaySquareCoefficient_comm]
    exact hc j i (le_of_not_ge h) (hcomm ▸ hn) k hk

end EN.Certificate
