/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayBlock

/-! For a symmetric square block, only its nonzero upper-triangular gluing
entries need witnesses. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

theorem replaySquareCoefficient_comm (block : CertificateBlock) (i j : ℕ) :
    replaySquareCoefficient block i j = replaySquareCoefficient block j i := by
  unfold replaySquareCoefficient
  congr 1
  apply List.map_congr_left
  intro sq _
  congr 1
  apply List.map_congr_left
  intro v _
  ring

/-- Reflect the upper triangle across its diagonal. -/
def reflectUpperKeys {n : ℕ} (keys : Fin n → Fin n → List PatternKey)
    (i j : Fin n) : List PatternKey :=
  if i ≤ j then keys i j else keys j i

theorem replayBlock_nonneg_upper {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (block : CertificateBlock) (root : TypeKey) [Nonempty (Fin root.size)]
    (flags : (i : Fin block.flags.size) →
      RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize))
    (q : Fin block.flags.size → Fin block.flags.size → ℚ)
    (keys : Fin block.flags.size → Fin block.flags.size → List PatternKey)
    (hq : ∀ i j, q i j = replaySquareCoefficient block i.val j.val)
    (hkeys : ∀ i j, i ≤ j → q i j ≠ 0 →
      (flags i).replayGluing (flags j) = some (keys i j))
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
    obtain ⟨ps, hps, hval⟩ := RootedFlag.replayGluing_density H w D _ _ _ (hkeys i j hij hijq)
    rw [← hps, evaluate_gluingKeysTable, hval]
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

end EN.Certificate
