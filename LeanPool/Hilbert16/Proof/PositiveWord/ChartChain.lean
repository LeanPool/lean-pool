/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord.OpenNeighborhood
public import LeanPool.Hilbert16.Proof.PositiveWord.AppendLegality
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-! # Word representations along a finite chain of charts

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, lines 336–360.
Consecutive legal transitions give every pairwise transition on the actual chart targets.
-/

@[expose] public section

namespace Hilbert16.PositiveWord

open Set

/-- Compose consecutive forward and backward word representations along a finite chart chain.

Source: §3.3, lines 336–360. Induct on the endpoint index, appending the next transition
in traversal order and prepending its inverse. The chart inverse laws identify the
intermediate images, so legality holds on the moving targets. Composing the inverse
prefix for `j` with the forward prefix for `i` gives the requested pairwise transition.
The identity initial chart identifies its target with the common source. The resulting
forward word agrees with each chart on the open source, so the positive derivative
of a legal word is also the derivative of that chart. Empty chains are included.
-/
theorem chart_chain_words (P : ℕ) (U : Set ℝ) (hU : IsOpen U) (hUpos : U ⊆ Ioi 0)
    (F : ℕ → OpenPartialHomeomorph ℝ ℝ)
    (hsource : ∀ i ≤ P, (F i).source = U)
    (hzero : EqOn (fun z ↦ F 0 z) id U)
    (hnext : ∀ i < P, ∃ W Z : PositiveWord,
      W.LegalOn (F i).target ∧ Z.LegalOn (F (i + 1)).target ∧
      EqOn W.eval (fun z ↦ F (i + 1) ((F i).symm z)) (F i).target ∧
      EqOn Z.eval (fun z ↦ F i ((F (i + 1)).symm z)) (F (i + 1)).target) :
    (∀ i ≤ P, ∀ z ∈ U, 0 < deriv (fun x ↦ F i x) z) ∧
    (∀ i ≤ P, ∀ j ≤ P, ∃ W Z : PositiveWord,
      W.LegalOn (F j).target ∧ Z.LegalOn (F i).target ∧
      EqOn W.eval (fun z ↦ F i ((F j).symm z)) (F j).target ∧
      EqOn Z.eval (fun z ↦ F j ((F i).symm z)) (F i).target) := by
  have hzero' (z : ℝ) (hz : z ∈ U) : F 0 z = z := hzero hz
  have hback (i : ℕ) (hi : i ≤ P) {z : ℝ} (hz : z ∈ (F i).target) :
      (F i).symm z ∈ U := by
    rw [← hsource i hi]
    exact (F i).map_target hz
  have hforw (i : ℕ) (hi : i ≤ P) {z : ℝ} (hz : z ∈ U) : F i z ∈ (F i).target := by
    apply (F i).map_source
    rwa [hsource i hi]
  have hinv (i : ℕ) (hi : i ≤ P) {z : ℝ} (hz : z ∈ U) : (F i).symm (F i z) = z := by
    apply (F i).left_inv
    rwa [hsource i hi]
  have hprefix (i : ℕ) (hi : i ≤ P) : ∃ W Z : PositiveWord,
      W.LegalOn U ∧ Z.LegalOn (F i).target ∧
      EqOn W.eval (fun z ↦ F i z) U ∧
      EqOn Z.eval (fun z ↦ (F i).symm z) (F i).target := by
    induction i with
    | zero =>
      have ht : (F 0).target ⊆ U := by
        intro z hz
        rw [← (F 0).right_inv hz, hzero' _ (hback 0 (by omega) hz)]
        exact hback 0 (by omega) hz
      refine ⟨[], [], ?_, ?_, ?_, ?_⟩
      · intro z hz k hk
        simpa [prefixEval, eval] using hUpos hz
      · intro z hz k hk
        simpa [prefixEval, eval] using hUpos (ht hz)
      · intro z hz
        exact (hzero hz).symm
      · intro z hz
        have hz' := (F 0).right_inv hz
        rw [hzero' _ (hback 0 (by omega) hz)] at hz'
        exact hz'.symm
    | succ i ih =>
      obtain ⟨W, Z, hW, hZ, heW, heZ⟩ := ih (by omega)
      obtain ⟨T, G, hT, hG, heT, heG⟩ := hnext i (by omega)
      have hWT : W.eval '' U ⊆ (F i).target := by
        rintro y ⟨z, hz, rfl⟩
        rw [heW hz]
        exact hforw i (by omega) hz
      have hGZ : G.eval '' (F (i + 1)).target ⊆ (F i).target := by
        rintro y ⟨z, hz, rfl⟩
        rw [heG hz]
        exact hforw i (by omega) (hback (i + 1) hi hz)
      refine ⟨W ++ T, G ++ Z, hW.append (hT.mono hWT), hG.append (hZ.mono hGZ), ?_, ?_⟩
      · intro z hz
        rw [eval_append, heW hz, heT (hforw i (by omega) hz)]
        exact congrArg (F (i + 1)) (hinv i (by omega) hz)
      · intro z hz
        rw [eval_append, heG hz, heZ (hforw i (by omega) (hback (i + 1) hi hz))]
        exact hinv i (by omega) (hback (i + 1) hi hz)
  constructor
  · intro i hi z hz
    obtain ⟨W, Z, hW, _, heW, _⟩ := hprefix i hi
    obtain ⟨V, _, hUV, _, _, _, hd⟩ := exists_open_legal_neighborhood W U hW
    rw [← heW.deriv hU hz]
    exact (hd z (hUV hz)).2
  · intro i hi j hj
    obtain ⟨Wi, Zi, hWi, hZi, heWi, heZi⟩ := hprefix i hi
    obtain ⟨Wj, Zj, hWj, hZj, heWj, heZj⟩ := hprefix j hj
    have hZiU : Zi.eval '' (F i).target ⊆ U := by
      rintro z ⟨y, hy, rfl⟩
      rw [heZi hy]
      exact hback i hi hy
    have hZjU : Zj.eval '' (F j).target ⊆ U := by
      rintro z ⟨y, hy, rfl⟩
      rw [heZj hy]
      exact hback j hj hy
    refine ⟨Zj ++ Wi, Zi ++ Wj, hZj.append (hWi.mono hZjU),
      hZi.append (hWj.mono hZiU), ?_, ?_⟩
    · intro z hz
      rw [eval_append, heZj hz, heWi (hback j hj hz)]
    · intro z hz
      rw [eval_append, heZi hz, heWj (hback i hi hz)]

end Hilbert16.PositiveWord
