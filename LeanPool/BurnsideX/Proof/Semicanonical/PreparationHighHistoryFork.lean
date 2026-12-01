/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PreparationCommonBoundedFork

/-! # A preparation and another sufficiently high history meet below mu -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The second history need not carry preparation cuts. Its actual turns
remain above the seam threshold, so the preparation's dominant occurrence
forces the common prefix until a bounded word is reached. -/
theorem exists_bounded_fork_of_preparation_and_high_history
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ η μ θ : ℚ) (hκ : 125 ≤ κ) (hμ : κ + 46 + 1 / 2 ≤ μ)
    (hterminal : η + 46 ≤ μ) (hθ : κ + 15 ≤ θ)
    (hη : θ ≤ η + 46) (hcontinue : η + 46 ≤ (n : ℚ) - 46) (hκη : κ ≤ η)
    {A B p q X C L Q R U V : FreeGroup (Fin m)}
    (hA : ¬HasLargeRankPower n s κ A) (hB : ¬HasLargeRankPower n s κ B)
    (h : RankPreparedProductHypotheses m n s η A B p q X C L Q R U V)
    (G : ℕ → FreeGroup (Fin m)) (M : ℕ)
    (hstart : rankCanonicalForm n (s - 1) (A * B) = G 0)
    (hM : ¬HasLargeRankPower n s μ (G M))
    (hstepG : ∀ i, i < M → IsRankTurnAtLeast n s θ (G i) (G (i + 1))) :
    ∃ Z : FreeGroup (Fin m), Z ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s μ Z ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 139) Z C ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 139) Z (G M) := by
  have hθprep (N k : ℕ) : θ ≤ (if k + 1 < N then (n : ℚ) - 46 else η + 46) := by
    split_ifs <;> linarith only [hcontinue, hη]
  have hκstep (N k : ℕ) : κ + 46 ≤ (if k + 1 < N then (n : ℚ) - 46 else η + 46) := by
    split_ifs <;> linarith only [hcontinue, hκη]
  obtain ⟨N, F, P, Mid, S, hF₀, _hP₀, _hS₀, hFN, _hPN, _hMN, _hSN,
    hstates, hfree, hsteps⟩ := h.selected_run
  obtain ⟨e₁, e₂, e₃, hreal⟩ := h.old_triangle
  obtain ⟨_htri, hleft, hright, _hred, _hword⟩ :=
    (triangleRealizes_iff n (s - 1) A B p q X e₁ e₂ e₃).mp hreal
  have hpA : p.toWord <+: A.toWord :=
    ⟨e₁.toWord ++ X.toWord, by simpa only [List.append_assoc] using hleft.symm⟩
  have hqB : q.toWord <:+ B.toWord := ⟨X⁻¹.toWord ++ e₂.toWord, hright.symm⟩
  have hN : ¬HasLargeRankPower n s μ (F N) := by
    rw [hFN]
    exact fun hlarge => h.bounded (hlarge.mono_threshold hterminal)
  obtain ⟨k, hk, hkG, heq, hsmall⟩ := exists_common_stopping_index F G N M
    (fun W => ¬HasLargeRankPower n s μ W) (hF₀.trans hstart) hN hM (by
      intro i hi hiG hbad heq
      have hlarge : HasLargeRankPower n s μ (F i) := Classical.not_not.mp hbad
      obtain ⟨_hcan, _hword, hprefix, hsuffix, _hmiddle⟩ := hstates i (by omega)
      have hP := not_hasLargeRankPower_of_infix hA (hprefix.trans hpA).isInfix
      have hS := not_hasLargeRankPower_of_infix hB (hsuffix.trans hqB).isInfix
      have hother := hstepG i hiG
      rw [← heq] at hother
      exact (hsteps i hi).target_eq_of_large_source_and_turn_above_seam_allowance hm hn hbound hs
          hprev κ μ
        _ θ (by linarith only [hκ]) hμ (hκstep N i) hθ
        hother hP hS (hfree i hi) hlarge)
  have hpath : Relation.ReflTransGen (IsRankTurnAtLeast n s 139) (F k) (F N) :=
    reflTransGen_of_finite_history F N (fun i hi =>
      (hsteps i hi).measured.mono_threshold
        (by have := hθprep N i; linarith only [this, hκ, hθ])) k hk
  have hpathG : Relation.ReflTransGen (IsRankTurnAtLeast n s 139) (G k) (G M) :=
    reflTransGen_of_finite_history G M (fun i hi =>
      (hstepG i hi).mono_threshold (by linarith only [hκ, hθ])) k hkG
  exact ⟨F k, (hstates k hk).1, hsmall, by simpa only [hFN] using hpath,
    by simpa only [← heq] using hpathG⟩

end BurnsideX.Proof
