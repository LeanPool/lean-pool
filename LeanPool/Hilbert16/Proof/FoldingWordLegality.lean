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
public import LeanPool.Hilbert16.Proof.PositiveWord.AppendLegality
public import LeanPool.Hilbert16.Proof.ExactPowerFlows

/-! # Prefix legality of the concrete interleaved words

Source: `Hilbert16_PowerLowerBound_Proof.tex`, §3.3, lines 330 and 359–378.
The transition hypotheses are on the actual chart targets. These proofs check
every atom of both words, including the inverse flow on the moving final image.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.FoldingWordAccounting

/-- The outer family uses exactly the two atoms of the existing exact flow.
Source: §3.3, line 330. Their coefficient data agree definitionally. -/
theorem flow_word (h : ℕ) (c u : ℝ) : (flow h c).word u =
    ExactPowerFlows.word h c u := rfl

/-- The input and radicand inequalities give all three positive prefixes of a flow.
Source: §3.3, line 330, with the legal-word convention of §1.1. -/
theorem flow_legal (h : ℕ) (c u x : ℝ) (hx : 0 < x)
    (hr : 0 < ChainVariation.radicand h c u x) :
    ((flow h c).word u).LegalOn {x} := by
  rw [flow_word, ExactPowerFlows.word_legalOn]
  exact Set.singleton_subset_iff.mpr ⟨hx, hr⟩

/-- The positive-prefix condition for the abstract chain implies legality of its
actual forward word. Source: §3.3, lines 359–371. Induct by appending a transition.
The previous output is in the current target, where that transition is legal and
agrees with the chart change. The final flow is legal by the next radicand condition. -/
theorem forward_legal_interleaved (h P : ℕ) (c : ℕ → ℝ)
    (F : ℕ → OpenPartialHomeomorph ℝ ℝ) (T : ℕ → PositiveWord)
    (hT : ∀ i < P, (T i).LegalOn (F i).target ∧ Set.EqOn (T i).eval
      (fun x ↦ F (i + 1) ((F i).symm x)) (F i).target)
    (u z : ℝ) (hl : ChainVariation.LegalPrefix h c F u z P) :
    ((forward h c 0 ((List.range P).map T)).word u).LegalOn {z} := by
  induction P with
  | zero => exact flow_legal h (c 0) u z hl.2.1 hl.2.2.1
  | succ P ih =>
    have hprev := ih (fun i hi ↦ hT i (by omega)) hl.1
    have he := forward_eval_interleaved h P c F T
      (fun i hi ↦ (hT i (by omega)).2) u z hl.1
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      forward_snoc]
    simp only [PositiveWordFamily.word, List.map_append]
    apply PositiveWord.LegalOn.append
    · apply hprev.append
      change ((constantFamily (T P)).word u).LegalOn
        (((forward h c 0 ((List.range P).map T)).word u).eval '' {z})
      rw [constant_word, Set.image_singleton, he]
      exact (hT P (by omega)).1.mono (Set.singleton_subset_iff.mpr hl.2.1)
    · simp only [Set.image_singleton, PositiveWord.eval_append]
      change ((flow h (c (0 + ((List.range P).map T).length + 1))).word u).LegalOn
        {((constantFamily (T P)).word u).eval
          (((forward h c 0 ((List.range P).map T)).word u).eval z)}
      rw [List.length_map, List.length_range, Nat.zero_add, constant_word, he,
        (hT P (by omega)).2 hl.2.1]
      exact flow_legal h (c (P + 1)) u _ hl.2.2.2.1 hl.2.2.2.2.1

/-- The concrete inverse word is legal at the actual forward output.
Source: §3.3, lines 369–378. Undo the last outer flow first; its inverse radicand
is positive and it returns the input of that flow. The inverse transition is legal
on the next chart target and returns the preceding prefix by the chart identities.
Then apply induction. No forward image is assumed to stay in the original source. -/
theorem backward_legal_interleaved (h P : ℕ) (c : ℕ → ℝ)
    (F : ℕ → OpenPartialHomeomorph ℝ ℝ) (T : ℕ → PositiveWord)
    (hT : ∀ i < P, (T i).LegalOn (F (i + 1)).target ∧ Set.EqOn (T i).eval
      (fun x ↦ F i ((F (i + 1)).symm x)) (F (i + 1)).target)
    (u z : ℝ) (hl : ChainVariation.LegalPrefix h c F u z P) :
    ((backward h c 0 ((List.range P).map T)).word u).LegalOn
      {ChainVariation.interleavedPrefix h c F u z P} := by
  induction P with
  | zero =>
    have hf := ChainVariation.powerFlow_inverse h (c 0) u z hl.2.1 hl.2.2.1
    exact flow_legal h (-c 0) u _ hf.1 hf.2.1
  | succ P ih =>
    have hprev := ih (fun i hi ↦ hT i (by omega)) hl.1
    have hf := ChainVariation.powerFlow_inverse h (c (P + 1)) u _
      hl.2.2.2.1 hl.2.2.2.2.1
    have hymem := (F (P + 1)).map_source hl.2.2.1
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      backward_snoc]
    simp only [List.length_map, List.length_range, Nat.zero_add,
      PositiveWordFamily.word, List.map_append]
    apply PositiveWord.LegalOn.append
    · apply (flow_legal h (-c (P + 1)) u _ hf.1 hf.2.1).append
      change ((constantFamily (T P)).word u).LegalOn
        (((flow h (-c (P + 1))).word u).eval ''
          {ChainVariation.interleavedPrefix h c F u z (P + 1)})
      rw [constant_word, Set.image_singleton, flow_eval,
        ChainVariation.interleavedPrefix, hf.2.2]
      exact (hT P (by omega)).1.mono (Set.singleton_subset_iff.mpr hymem)
    · simp only [Set.image_singleton, PositiveWord.eval_append]
      change ((backward h c 0 ((List.range P).map T)).word u).LegalOn
        {((constantFamily (T P)).word u).eval
          (((flow h (-c (P + 1))).word u).eval
            (ChainVariation.interleavedPrefix h c F u z (P + 1)))}
      rw [constant_word, flow_eval, ChainVariation.interleavedPrefix, hf.2.2,
        (hT P (by omega)).2 hymem]
      dsimp only
      rw [(F (P + 1)).left_inv hl.2.2.1, (F P).right_inv hl.2.1]
      exact hprev

/-- Forward legality for any actual transition list, including the empty list.
Source: §3.3, lines 359–371. Enumerate the in-bounds entries and apply the indexed theorem. -/
theorem forward_legal_interleaved_list (h : ℕ) (Ts : List PositiveWord) (c : ℕ → ℝ)
    (F : ℕ → OpenPartialHomeomorph ℝ ℝ)
    (hT : ∀ i < Ts.length, (Ts[i]?.getD []).LegalOn (F i).target ∧
      Set.EqOn (Ts[i]?.getD []).eval
        (fun x ↦ F (i + 1) ((F i).symm x)) (F i).target)
    (u z : ℝ) (hl : ChainVariation.LegalPrefix h c F u z Ts.length) :
    ((forward h c 0 Ts).word u).LegalOn {z} := by
  have he : (List.range Ts.length).map (fun i ↦ Ts[i]?.getD []) = Ts := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [List.getElem?_eq_getElem hj]
  simpa only [he] using
    forward_legal_interleaved h Ts.length c F (fun i ↦ Ts[i]?.getD []) hT u z hl

/-- Inverse legality on the moving forward image for any actual inverse-transition list.
Source: §3.3, lines 369–378. The indexed theorem applies after exact list enumeration. -/
theorem backward_legal_interleaved_list (h : ℕ) (Ts : List PositiveWord) (c : ℕ → ℝ)
    (F : ℕ → OpenPartialHomeomorph ℝ ℝ)
    (hT : ∀ i < Ts.length, (Ts[i]?.getD []).LegalOn (F (i + 1)).target ∧
      Set.EqOn (Ts[i]?.getD []).eval
        (fun x ↦ F i ((F (i + 1)).symm x)) (F (i + 1)).target)
    (u z : ℝ) (hl : ChainVariation.LegalPrefix h c F u z Ts.length) :
    ((backward h c 0 Ts).word u).LegalOn
      {ChainVariation.interleavedPrefix h c F u z Ts.length} := by
  have he : (List.range Ts.length).map (fun i ↦ Ts[i]?.getD []) = Ts := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [List.getElem?_eq_getElem hj]
  simpa only [he] using
    backward_legal_interleaved h Ts.length c F (fun i ↦ Ts[i]?.getD []) hT u z hl

end Hilbert16.FoldingWordAccounting
