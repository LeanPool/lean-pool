/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.FoldingWordEvaluation
public import LeanPool.Hilbert16.Proof.PowerFlowInverse

/-!
# Inversion of the explicitly represented interleaving

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, lines 359–378.
Node `C09_FoldingWordInverseEvaluation`. The transition words are assumed to represent
the inverse state changes only on their actual targets. `LegalPrefix` supplies every
domain membership needed for cancellation. No self-map or global inverse is assumed.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.FoldingWordAccounting

/-- The reverse word undoes a legal interleaving.
Source §3.3, lines 359–378. Induct on the number of transitions. Undo the final
outer flow by positive power cancellation, then apply the inverse transition on
the next state's target. The partial homeomorphism identities recover the preceding
prefix, where the induction hypothesis applies. At length zero only the flow remains. -/
theorem backward_eval_interleaved (h P : ℕ) (c : ℕ → ℝ)
    (F : ℕ → OpenPartialHomeomorph ℝ ℝ) (T : ℕ → PositiveWord)
    (hT : ∀ i < P, Set.EqOn (T i).eval
      (fun x ↦ F i ((F (i + 1)).symm x)) (F (i + 1)).target)
    (u z : ℝ) (hlegal : ChainVariation.LegalPrefix h c F u z P) :
    ((backward h c 0 ((List.range P).map T)).word u).eval
      (ChainVariation.interleavedPrefix h c F u z P) = z := by
  induction P with
  | zero =>
    simpa only [List.range_zero, List.map_nil, backward, flow_eval,
      ChainVariation.interleavedPrefix] using
      (ChainVariation.powerFlow_inverse h (c 0) u z hlegal.2.1 hlegal.2.2.1).2.2
  | succ P ih =>
    have hprev := ih (fun i hi ↦ hT i (by omega)) hlegal.1
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      backward_snoc_eval, List.length_map, List.length_range, Nat.zero_add]
    rw [ChainVariation.interleavedPrefix,
      (ChainVariation.powerFlow_inverse h (c (P + 1)) u _
        hlegal.2.2.2.1 hlegal.2.2.2.2.1).2.2,
      hT P (by omega) ((F (P + 1)).map_source hlegal.2.2.1)]
    dsimp only
    rw [(F (P + 1)).left_inv hlegal.2.2.1, (F P).right_inv hlegal.2.1]
    exact hprev

/-- Inverse evaluation for the original finite transition list, without padding.
Source §3.3, lines 369–378. Enumerate its valid indices and apply the preceding result;
the default empty word is never used. -/
theorem backward_eval_interleaved_list (h : ℕ) (Ts : List PositiveWord) (c : ℕ → ℝ)
    (F : ℕ → OpenPartialHomeomorph ℝ ℝ)
    (hT : ∀ i < Ts.length, Set.EqOn (Ts[i]?.getD []).eval
      (fun x ↦ F i ((F (i + 1)).symm x)) (F (i + 1)).target)
    (u z : ℝ) (hlegal : ChainVariation.LegalPrefix h c F u z Ts.length) :
    ((backward h c 0 Ts).word u).eval
      (ChainVariation.interleavedPrefix h c F u z Ts.length) = z := by
  have he : (List.range Ts.length).map (fun i ↦ Ts[i]?.getD []) = Ts := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [List.getElem?_eq_getElem hj]
  simpa only [he] using
    backward_eval_interleaved h Ts.length c F (fun i ↦ Ts[i]?.getD []) hT u z hlegal

/-- Both inverse equations on a legal input set and its actual moving image.
Source §1.1, lines 61–78 and §3.3, line 378. The left equation is the list theorem.
For the right equation write an image point as H(z) and use the left equation at z. -/
theorem backward_eval_interleaved_image (h : ℕ) (Ts : List PositiveWord) (c : ℕ → ℝ)
    (F : ℕ → OpenPartialHomeomorph ℝ ℝ)
    (hT : ∀ i < Ts.length, Set.EqOn (Ts[i]?.getD []).eval
      (fun x ↦ F i ((F (i + 1)).symm x)) (F (i + 1)).target)
    (u : ℝ) (W : Set ℝ)
    (hlegal : ∀ z ∈ W, ChainVariation.LegalPrefix h c F u z Ts.length) :
    let H := fun z ↦ ChainVariation.interleavedPrefix h c F u z Ts.length
    let G := ((backward h c 0 Ts).word u).eval
    Set.EqOn (fun z ↦ G (H z)) id W ∧
      Set.EqOn (fun y ↦ H (G y)) id (H '' W) := by
  dsimp only
  have hinv (z : ℝ) (hz : z ∈ W) :=
    backward_eval_interleaved_list h Ts c F hT u z (hlegal z hz)
  refine ⟨hinv, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  dsimp only
  rw [hinv z hz]
  rfl

end Hilbert16.FoldingWordAccounting
