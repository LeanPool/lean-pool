/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanNearChamberInversion
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanFutureTruncation
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanRootWordChoice

/-! # Pitman near chamber limit -/

@[expose] public section

open scoped NNReal

namespace PathLaws.DL

private theorem nearChamber_Q_append {n : ℕ} (u v : List ℕ)
    (σ : Equiv.Perm (Fin n)) (f : Fin n → NonnegativePath) :
    futureWordQAction σ (u ++ v) f =
      futureWordQAction σ u (futureWordQAction ((futureWordFinSwaps n u).trans σ) v f) := by
  -- Accumulate the prefix swaps before evaluating the suffix action.
  induction u generalizing σ with
  | nil => simp only [List.nil_append, futureWordQAction, futureWordFinSwaps, Equiv.refl_trans]
  | cons i u ih =>
    by_cases hi : i + 1 < n
    · simp only [List.cons_append, futureWordQAction, dite_eq_left hi,
        futureWordFinSwaps, Equiv.trans_assoc, ih]
    · simp [futureWordQAction, futureWordFinSwaps, futureWordFinSwap, hi, ih]

private theorem nearChamber_rev_trans_rev (n : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin n)).trans Fin.revPerm = Equiv.refl _ := by
  -- Reflecting both endpoints twice restores the original labels.
  exact Equiv.ext Fin.rev_rev

private theorem mirror_endpoints {n i : ℕ} (hi : i + 1 < n) :
    let m := n - 2 - i
    ∃ hm : m + 1 < n,
      Fin.revPerm (⟨m, by dsimp [m]; omega⟩ : Fin n) = ⟨i + 1, hi⟩ ∧
      Fin.revPerm (⟨m + 1, hm⟩ : Fin n) = ⟨i, by omega⟩ := by
  -- Reflection sends the lower mirrored endpoint to the upper original one.
  dsimp
  refine ⟨by omega, Fin.ext ?_, Fin.ext ?_⟩
  · change n - (n - 2 - i + 1) = i + 1
    omega
  · change n - (n - 2 - i + 1 + 1) = i
    omega

private theorem mirror_swap {n i : ℕ} (hi : i + 1 < n) :
    ((futureWordFinSwap n (n - 2 - i)).trans Fin.revPerm).trans
      (futureWordFinSwap n i) = Fin.revPerm := by
  -- Conjugating by reversal reflects the adjacent pair and cancels the original swap.
  obtain ⟨hm, hp, hq⟩ := mirror_endpoints hi
  simp only [futureWordFinSwap, dite_eq_left hi, dite_eq_left hm]
  have h := Equiv.symm_trans_swap_trans
    (⟨n - 2 - i, by omega⟩ : Fin n) ⟨n - 2 - i + 1, hm⟩ Fin.revPerm
  rw [hp, hq, Equiv.swap_comm (⟨i + 1, hi⟩ : Fin n) ⟨i, by omega⟩] at h
  apply Equiv.ext
  intro x
  have hx := Equiv.congr_fun h (Fin.revPerm x)
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at hx
  simp only [Equiv.trans_apply, hx, Equiv.swap_apply_self]

private theorem mirror_reverse_action {n : ℕ} (w : List ℕ)
    (hw : ∀ i ∈ w, i + 1 < n) (σ : Equiv.Perm (Fin n))
    (f : Fin n → NonnegativePath) :
    let v := w.reverse.map (fun i => n - 2 - i)
    let τ := Fin.revPerm.trans ((futureWordFinSwaps n w).trans σ)
    (futureWordFinSwaps n v).trans τ = Fin.revPerm.trans σ ∧
      futureWordQAction τ v f = futureWordReverseQAction σ w f := by
  -- Read the reflected tail first in the word, then identify the last root using reversal.
  induction w generalizing σ f with
  | nil =>
    simp [futureWordFinSwaps, futureWordQAction, futureWordReverseQAction]
  | cons i w ih =>
    have hi := hw i List.mem_cons_self
    obtain ⟨hm, hp, hq⟩ := mirror_endpoints hi
    have ht := ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))
      ((futureWordFinSwap n i).trans σ)
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      futureWordFinSwaps, Equiv.trans_assoc]
    constructor
    · rw [futureWordFinSwaps_append, Equiv.trans_assoc, (ht f).1]
      simp only [futureWordFinSwaps, Equiv.refl_trans, ← Equiv.trans_assoc, mirror_swap hi]
    · rw [nearChamber_Q_append, (ht f).1]
      simp only [futureWordQAction, dite_eq_left hm, Equiv.trans_apply, hp, hq,
        futureWordFinSwap, dite_eq_left hi, Equiv.swap_apply_right, Equiv.swap_apply_left,
        futureWordReverseQAction]
      simpa only [futureWordFinSwap, dite_eq_left hi] using (ht _).2

private theorem mirror_reverse_positive {n : ℕ} (w : List ℕ)
    (hw : RootWordPositive n w) (hvalid : ∀ i ∈ w, i + 1 < n)
    (hcomplete : futureWordFinSwaps n w = Fin.revPerm) :
    RootWordPositive n (w.reverse.map (fun i => n - 2 - i)) := by
  -- Split the reflected word at the root under consideration.
  intro u v m he
  obtain ⟨b, c, hrev, hb, hc⟩ := List.map_eq_append_iff.mp he
  obtain ⟨i, d, rfl, rfl, _⟩ := List.map_eq_cons_iff.mp hc
  have hsplit : w = d.reverse ++ i :: b.reverse := by
    simpa only [List.reverse_append, List.reverse_cons, List.reverse_reverse,
      List.append_assoc, List.singleton_append] using congrArg List.reverse hrev
  obtain ⟨hi, hinc⟩ := hw d.reverse b.reverse i hsplit
  obtain ⟨hm, hp, hq⟩ := mirror_endpoints hi
  -- The mirrored prefix is the original prefix through the swap composed with reversal.
  let σ := (futureWordFinSwap n i).trans (futureWordFinSwaps n d.reverse)
  have ht := (mirror_reverse_action b.reverse
    (fun j hj => hvalid j (by rw [hsplit]; simp [hj])) σ
    (fun _ => (0 : NonnegativePath))).1
  have hσ : (futureWordFinSwaps n b.reverse).trans σ = Fin.revPerm := by
    rw [hsplit, futureWordFinSwaps_append, futureWordFinSwaps, Equiv.trans_assoc] at hcomplete
    exact hcomplete
  rw [hσ, nearChamber_rev_trans_rev, Equiv.trans_refl,
    List.reverse_reverse, hb] at ht
  refine ⟨hm, ?_⟩
  rw [ht]
  simpa only [Equiv.trans_apply, hp, hq, σ, futureWordFinSwap, dite_eq_left hi,
    Equiv.swap_apply_right, Equiv.swap_apply_left] using hinc

/-- BBO §5.4, Lemma 5.3: inverse root order gives the canonical Q action
by futureWordQAction_eq and pitmanWordAction_eq_canonical_of_positive. -/
theorem futureWordReverseQAction_eq_canonical {n : ℕ} (f : Fin n → NonnegativePath)
    (hf : ∀ j, f j 0 = 0) :
    futureWordReverseQAction (Equiv.refl _) (pitmanCanonicalWord n).reverse f =
      futureWordQAction (Equiv.refl _) (pitmanCanonicalWord n).reverse f := by
  let w := (pitmanCanonicalWord n).reverse
  let v := w.reverse.map (fun i => n - 2 - i)
  have hw : RootWordPositive n w := futureWordFinSwaps_canonical_positive n
  have hc : futureWordFinSwaps n w = Fin.revPerm := futureWordFinSwaps_canonical_reverse n
  have hv : ∀ i ∈ w, i + 1 < n :=
    fun i hi => mem_pitmanCanonicalWord_valid (List.mem_reverse.mp hi)
  -- Both words are complete and ascending, so their ordinary Pitman actions agree.
  have he := mirror_reverse_action w hv (Equiv.refl _) f
  dsimp only at he
  rw [hc, Equiv.trans_refl, nearChamber_rev_trans_rev,
    Equiv.trans_refl] at he
  have hpos : RootWordPositive n v := mirror_reverse_positive w hw hv hc
  change futureWordReverseQAction (Equiv.refl _) w f = futureWordQAction (Equiv.refl _) w f
  rw [← he.2, (futureWordQAction_eq v (Equiv.refl _) f hf).1,
    (futureWordQAction_eq w (Equiv.refl _) f hf).1]
  have hvc : futureWordFinSwaps n v = Fin.revPerm := he.1
  simp only [Equiv.refl_symm, Equiv.trans_refl, hvc, hc]
  let g := futureWordPermute (Fin.revPerm : Equiv.Perm (Fin n)) f
  have hg : ∀ j, g j 0 = 0 := fun j => hf _
  exact congrArg (futureWordPermute (Equiv.refl _))
    ((pitmanWordAction_eq_canonical_of_positive hpos hvc g hg).trans
      (pitmanWordAction_eq_canonical_of_positive hw hc g hg).symm)

/-- An auxiliary deterministic estimate for the small-shift passage in the
proof of BBO Theorem 5.6, derived from the §5.3 root formulas and Lemma 5.5:
a zero-start input with descending slopes
and chamber defect at most δ has canonical Q-after-D error bounded by a
rank-dependent multiple of δ, uniformly on every compact prefix. -/
theorem canonicalFutureWord_near_chamber_bound (n : ℕ)
    (f : Fin (n + 1) → NonnegativePath) (μ : Fin (n + 1) → ℝ)
    (hμ : StrictAnti μ) (hz : ∀ j, f j 0 = 0)
    (hs : ∀ ε > 0, ∃ b : ℝ≥0, ∀ j t, b ≤ t →
      |f j t - μ j * (t : ℝ)| ≤ ε * (t : ℝ))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnear : ∀ i j : Fin (n + 1), i ≤ j → ∀ t, f j t ≤ f i t + δ)
    (a : ℝ≥0) :
    ∀ j t, t ≤ a →
      |futureWordQAction (Equiv.refl _) (pitmanCanonicalWord (n + 1)).reverse
        (futureWordDInfiniteStage f μ hμ hz hs [] (pitmanCanonicalWord (n + 1)).reverse rfl).val
        j t - f j t| ≤
        ((3 : ℝ) ^ (pitmanCanonicalWord (n + 1)).length *
          (∑ k : Fin (n + 1), rootCoordinateWeight k) *
          ((4 : ℝ) ^ (pitmanCanonicalWord (n + 1)).length + 1)) * δ := by
  -- Retain the compact prefix in an exact finite truncation of the infinite D stage.
  let w := (pitmanCanonicalWord (n + 1)).reverse
  let g := futureWordDInfiniteStage f μ hμ hz hs [] w rfl
  obtain ⟨B, hB⟩ := futureWordDAction_canonical_truncation f μ hμ hz hs a
  let T := max a B
  let G := futureWordDAction T (Equiv.refl _) w f
  have hG : ∀ j t, t ≤ a → g.val j t = G j t := hB T (le_max_right _ _)
  -- Q depends only on the retained prefix, by its compact estimate at zero error.
  have hQ := futureWordReverseQAction_compact_bound w (Equiv.refl _) g.val G a
    (δ := 0) le_rfl (fun j t ht => by rw [hG j t ht, sub_self, abs_zero])
  rw [← futureWordReverseQAction_eq_canonical g.val g.property.1]
  intro j t ht
  have he : futureWordReverseQAction (Equiv.refl _) w g.val j t =
      futureWordReverseQAction (Equiv.refl _) w G j t := by
    have h := hQ j t ht
    rw [mul_zero] at h
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  change |futureWordReverseQAction (Equiv.refl _) w g.val j t - f j t| ≤ _
  rw [he]
  -- Apply the finite inversion estimate and bound its centering sum by chamber defect.
  have hfinite := futureWordReverseQAction_DAction_bound w (Equiv.refl _) T f hz
    j t (ht.trans (le_max_left _ _))
  have hshift := canonicalFutureWordTotalShift_le_near_chamber n T f hz δ hδ
    (fun i k hik s _ => hnear i k hik s)
  refine hfinite.trans ((mul_le_mul_of_nonneg_left hshift (by positivity)).trans_eq ?_)
  simp only [w, List.length_reverse]
  ring

end PathLaws.DL

end
