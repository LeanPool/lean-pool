/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalForm
public import LeanPool.C187.C187HarmonicConfigurationKernel
public import LeanPool.C187.C187PhysicalCutoffPathSign
public import Mathlib.Algebra.BigOperators.Fin

/-! Partition the literal all-pair insertion by the two populations
before evaluating the two seam contractions. -/

@[expose] public section

namespace C187.PassB

theorem configurationPairWeight_population_split {N M : ℕ}
    (w : KatoPlane → ℝ) (x : Configuration N M) :
    let P := labeledPairs (N+M)
    let v (p : Fin (N+M) × Fin (N+M)) := w (labeledPositions x p.1 - labeledPositions x p.2)
    configurationPairWeight w x =
      ∑ p ∈ P.filter (fun p => p.2.val < N), v p
      + ∑ p ∈ P.filter (fun p => p.1.val < N ∧ N ≤ p.2.val), v p
      + ∑ p ∈ P.filter (fun p => N ≤ p.1.val), v p := by
  dsimp only [configurationPairWeight, pairPotential]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hOrder : p.1.val < p.2.val := by
    change p.1 < p.2
    simpa only [labeledPairs, Finset.mem_filter, Finset.mem_univ, true_and] using hp
  by_cases hFirst : p.1.val < N
  · by_cases hSecond : p.2.val < N
    · simp [hFirst, hSecond, not_le.mpr hSecond, not_le.mpr hFirst]
    · simp [hFirst, hSecond, le_of_not_gt hSecond, not_le.mpr hFirst]
  · have hSecond : ¬ p.2.val < N := fun h => hFirst (hOrder.trans h)
    simp [hFirst, hSecond, le_of_not_gt hFirst]

theorem configurationPairWeight_cross_population_sum {N M : ℕ}
    (w : KatoPlane → ℝ) (x : Configuration N M) :
    (∑ p ∈ (labeledPairs (N+M)).filter (fun p => p.1.val < N ∧ N ≤ p.2.val),
      w (labeledPositions x p.1 - labeledPositions x p.2)) =
    ∑ p : Fin N × Fin M, w (labeledPositions x (Fin.castAdd M p.1) -
      labeledPositions x (Fin.natAdd N p.2)) := by
  let e : Fin N × Fin M ↪ Fin (N+M) × Fin (N+M) :=
    ⟨fun p => (Fin.castAdd M p.1, Fin.natAdd N p.2), by
      intro i j h
      apply Prod.ext <;> apply Fin.ext
      · exact congrArg (fun p : Fin (N+M) × Fin (N+M) => p.1.val) h
      · have he := congrArg (fun p : Fin (N+M) × Fin (N+M) => p.2.val) h
        change N+i.2.val = N+j.2.val at he
        omega⟩
  have hP : (labeledPairs (N+M)).filter (fun p => p.1.val < N ∧ N ≤ p.2.val) =
      Finset.univ.map e := by
    ext p
    constructor
    · intro hp
      obtain ⟨_, hi, hj⟩ := Finset.mem_filter.mp hp
      let a : Fin N := ⟨p.1.val, hi⟩
      let b : Fin M := ⟨p.2.val-N, by have h := p.2.isLt; omega⟩
      refine Finset.mem_map.mpr ⟨(a,b), Finset.mem_univ _, ?_⟩
      apply Prod.ext <;> apply Fin.ext
      · rfl
      · change N + (p.2.val-N) = p.2.val
        omega
    · intro hp
      obtain ⟨⟨i,j⟩, _, rfl⟩ := Finset.mem_map.mp hp
      apply Finset.mem_filter.mpr
      change (Fin.castAdd M i, Fin.natAdd N j) ∈ labeledPairs (N+M) ∧ i.val < N ∧ N ≤ N+j.val
      refine ⟨?_, i.isLt, by omega⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, (show i.val < N+j.val by omega)⟩
  rw [hP, Finset.sum_map]
  rfl

theorem configurationHarmonicMehler_population_factorization {N M : ℕ} (ωx ωy t : ℝ)
    (x y : Configuration N M) :
    configurationHarmonicMehler ωx ωy t x y =
      (∏ i : Fin N, ∏ j : Fin 2, harmonicMehlerAxis (hermiteAxisFrequency ωx ωy j) t
        (x (Fin.castAdd M i,j)) (y (Fin.castAdd M i,j))) *
      (∏ i : Fin M, ∏ j : Fin 2, harmonicMehlerAxis (hermiteAxisFrequency ωx ωy j) t
        (x (Fin.natAdd N i,j)) (y (Fin.natAdd N i,j))) := by
  unfold configurationHarmonicMehler configurationAxisProductKernel
  rw [Fintype.prod_prod_type, Fin.prod_univ_add]

theorem measurePreserving_configuration_population_split {N M : ℕ} :
    MeasureTheory.MeasurePreserving (fun x : Configuration N M =>
      ((fun i : Fin N => labeledPositions x (Fin.castAdd M i)),
        (fun j : Fin M => labeledPositions x (Fin.natAdd N j)))) := by
  open MeasureTheory in
  have hReindex := volume_measurePreserving_piCongrLeft
    (fun _ : Fin N ⊕ Fin M => KatoPlane) (finSumFinEquiv : Fin N ⊕ Fin M ≃ Fin (N+M)).symm
  open MeasureTheory in
  have hProduct := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : Fin N ⊕ Fin M => KatoPlane)
  let e : Fin N ⊕ Fin M ≃ Fin (N+M) := finSumFinEquiv
  have hE (x : Configuration N M) (q : Fin N ⊕ Fin M) :
      MeasurableEquiv.piCongrLeft (fun _ => KatoPlane) e.symm (labeledPositions x) q =
        labeledPositions x (e q) := by
    simpa only [e.symm_apply_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => KatoPlane)
          (labeledPositions x) (e q)
  have hm := hProduct.comp (hReindex.comp (measurePreserving_labeledPositions (N := N) (M := M)))
  convert hm using 1
  funext x
  apply Prod.ext
  · funext i
    exact (hE x (.inl i)).symm
  · funext j
    exact (hE x (.inr j)).symm

end C187.PassB
