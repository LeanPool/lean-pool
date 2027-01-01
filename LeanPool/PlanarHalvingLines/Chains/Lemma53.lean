/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Chains.ChainsFamilies

/-! # A mass comparison for chain families in rectangles -/

@[expose] public section

namespace Halving.Chains.Chain

open Finset Halving.Flags

section Generic

variable {V : Type*}

open Classical in
theorem sum_msum_le {ι : Type*} (K : Finset ι) (fam : List (ℝ × List V)) (Q : ι → V → Prop)
    (h0 : ∀ p ∈ fam, 0 ≤ p.1)
    (h2 : ∀ p ∈ fam, (K.filter fun k => ∃ P ∈ p.2, Q k P).card ≤ 2) :
    ∑ k ∈ K, msum fam (Q k) ≤ 2 * wsum fam := by
  unfold msum wsum
  induction fam with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib]
    have hx : ∑ k ∈ K, (if ∃ P ∈ x.2, Q k P then x.1 else 0) ≤ 2 * x.1 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (h0 x List.mem_cons_self)
      exact_mod_cast h2 x List.mem_cons_self
    have ht := ih (fun p hp => h0 p (List.mem_cons_of_mem _ hp))
      (fun p hp => h2 p (List.mem_cons_of_mem _ hp))
    linarith
end Generic

section Main

variable {N : ℕ} (F : FlagSetup N)

theorem B'_nonneg (I : Set ℝ) (U : Finset (Fin N)) : 0 ≤ F.B' I U := by
  rw [B'_eq]
  apply sum_nonneg; intro i _; positivity

theorem Bm_nonneg (I : Set ℝ) (U : Finset (Fin N)) : 0 ≤ F.Bm I U := by
  unfold StepSys.Bm; positivity

theorem r_nonneg (I : Set ℝ) (U : Finset (Fin N)) : 0 ≤ F.r I U := by
  unfold FlagSetup.r
  have := B'_nonneg F I U; have := Bm_nonneg F I U
  have : (0 : ℝ) ≤ ((F.active I ∩ U).card : ℝ) / N := by positivity
  linarith

open Classical in
theorem main_eq5_3 {I : Set ℝ} (hI : I.OrdConnected) {sI θ : ℝ}
    (hθ : ∀ s ∈ I, sI ≤ s ∧ s ≤ sI + θ) (U : Finset (Fin N)) :
    ∃ fam : List (ℝ × List (Fin N)), Good U (chRel F sI θ) fam ∧ wsum fam ≤ 3 * F.r I U ∧
      ∀ X Y : Set ℝ, X.OrdConnected → Y.OrdConnected →
        F.r I (U.filter (rect F sI X Y)) ≤ 3 * msum fam (rect F sI X Y) := by
  obtain ⟨fA, gA, wA, mA⟩ := famA F I U (chRel F sI θ)
  obtain ⟨fBx, gBx, wBx, mBx⟩ := famBx F I U (chRel F sI θ)
  obtain ⟨fBm, gBm, wBm, mBm⟩ := famBm F hI hθ U
  obtain ⟨fCx, gCx, wCx, mCx⟩ := famCx F I U (chRel F sI θ)
  obtain ⟨fCm, gCm, wCm, mCm⟩ := famCm F hI hθ U
  refine ⟨fA ++ fBx ++ fBm ++ fCx ++ fCm, ((((gA.append gBx).append gBm).append gCx).append gCm),
    ?_, ?_⟩
  · simp only [wsum_append]
    unfold FlagSetup.r
    have := B'_nonneg F I U; have := Bm_nonneg F I U
    have : (0 : ℝ) ≤ ((F.active I ∩ U).card : ℝ) / N := by positivity
    linarith
  · intro X Y hX hY
    simp only [msum_append]
    have hA := mA (rect F sI X Y)
    have hBx := mBx (rect F sI X Y)
    have hBm := mBm X Y hX hY
    have hCx := mCx (rect F sI X Y)
    have hCm := mCm X Y hX hY
    have hB := Bm_filter_le F I U (rect F sI X Y)
    have hB' := B'_filter_le F I U (rect F sI X Y)
    have n1 := msum_nonneg (fun p hp => (gA p hp).1) (rect F sI X Y)
    have n2 := msum_nonneg (fun p hp => (gBx p hp).1) (rect F sI X Y)
    have n3 := msum_nonneg (fun p hp => (gBm p hp).1) (rect F sI X Y)
    have n4 := msum_nonneg (fun p hp => (gCx p hp).1) (rect F sI X Y)
    have n5 := msum_nonneg (fun p hp => (gCm p hp).1) (rect F sI X Y)
    unfold FlagSetup.r
    linarith

theorem chRel_trans {sI θ : ℝ} {a b c : Fin N} (h₁ : chRel F sI θ a b) (h₂ : chRel F sI θ b c) :
    chRel F sI θ a c :=
  ⟨h₁.1.trans h₂.1, by linarith [h₁.2.1, h₂.2.1], by linarith [h₁.2.2, h₂.2.2]⟩

theorem pw_any {α : Type*} {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R →
    ∀ a ∈ l, ∀ b ∈ l, a = b ∨ R a b ∨ R b a
  | [], _, a, ha, _, _ => by simp at ha
  | x :: t, h, a, ha, b, hb => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · left; rfl
    · right; left; exact h.1 b hb'
    · right; right; exact h.1 a ha'
    · exact pw_any h.2 a ha' b hb'

theorem chain_pw {sI θ : ℝ} {l : List (Fin N)} (hl : l.IsChain (chRel F sI θ)) :
    ∀ P ∈ l, ∀ Q ∈ l, F.x P ≤ F.x Q →
      0 ≤ (F.y Q - sI * F.x Q) - (F.y P - sI * F.x P) ∧
        (F.y Q - sI * F.x Q) - (F.y P - sI * F.x P) ≤ θ * (F.x Q - F.x P) := by
  have : Trans (chRel F sI θ) (chRel F sI θ) (chRel F sI θ) := ⟨chRel_trans F⟩
  have hp := List.isChain_iff_pairwise.1 hl
  intro P hP Q hQ hx
  rcases pw_any hp P hP Q hQ with rfl | h | h
  · simp
  · exact ⟨h.2.1, h.2.2⟩
  · exact absurd h.1 (not_lt.2 hx)

theorem card_le_two {S : Finset ℤ} (h : ∀ a ∈ S, ∀ b ∈ S, b ≤ a + 1) : S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · set a := S.min' hS
    have hsub : S ⊆ {a, a + 1} := by
      intro b hb
      have h1 := S.min'_le b hb
      have h2 := h a (S.min'_mem hS) b hb
      simp only [mem_insert, mem_singleton]
      omega
    exact le_trans (card_le_card hsub) (le_trans (card_insert_le _ _) (by simp))

end Main

open Classical in
theorem chains_eq5_3 :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (F : Halving.Flags.FlagSetup N) (I : Set ℝ), I.OrdConnected →
      ∀ (sI θ : ℝ), (∀ s ∈ I, sI ≤ s ∧ s ≤ sI + θ) → ∀ (U : Finset (Fin N)),
      ∃ (κ : Type) (_ : Fintype κ) (w : κ → ℝ) (ch : κ → List (Fin N)),
        (∀ k, 0 ≤ w k) ∧ (∑ k, w k ≤ C * F.r I U) ∧ (∀ k, ∀ P ∈ ch k, P ∈ U) ∧
        (∀ k, List.IsChain (fun P Q => F.x P < F.x Q ∧
            0 ≤ (F.y Q - sI * F.x Q) - (F.y P - sI * F.x P) ∧
            (F.y Q - sI * F.x Q) - (F.y P - sI * F.x P) ≤ θ * (F.x Q - F.x P)) (ch k)) ∧
        (∀ X Y : Set ℝ, X.OrdConnected → Y.OrdConnected →
          F.r I (U.filter fun P => F.x P ∈ X ∧ F.y P - sI * F.x P ∈ Y) ≤
            C * ∑ k, if (∃ P ∈ ch k, F.x P ∈ X ∧ F.y P - sI * F.x P ∈ Y) then w k else 0) := by
  refine ⟨3, by norm_num, fun N F I hI sI θ hθ U => ?_⟩
  obtain ⟨fam, hgood, hw, hcov⟩ := main_eq5_3 F hI hθ U
  refine ⟨Fin fam.length, inferInstance, fun k => fam[k.val].1, fun k => fam[k.val].2,
    fun k => (hgood _ (List.getElem_mem _)).1, ?_,
        fun k P hP => (hgood _ (List.getElem_mem _)).2.1 P hP,
    fun k => (hgood _ (List.getElem_mem _)).2.2, ?_⟩
  · rw [Fin.sum_univ_fun_getElem fam Prod.fst]; exact hw
  · intro X Y hX hY
    have e1 : (U.filter fun P => F.x P ∈ X ∧ F.y P - sI * F.x P ∈ Y) =
        U.filter (rect F sI X Y) := by
      ext P; simp [rect]
    rw [e1]
    refine le_trans (hcov X Y hX hY) (le_of_eq ?_)
    congr 1
    unfold msum
    rw [← Fin.sum_univ_fun_getElem]
    apply sum_congr rfl
    intro k _
    by_cases h : ∃ P ∈ fam[k.val].2, F.x P ∈ X ∧ F.y P - sI * F.x P ∈ Y
    · rw [ite_eq_left h, ite_eq_left (show ∃ P ∈ fam[k.val].2, rect F sI X Y P from h)]
    · rw [ite_eq_right h, ite_eq_right (show ¬ ∃ P ∈ fam[k.val].2, rect F sI X Y P from h)]

open Classical in
theorem chains_eq5_3_pw :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (F : Halving.Flags.FlagSetup N) (I : Set ℝ), I.OrdConnected →
      ∀ (sI θ : ℝ), (∀ s ∈ I, sI ≤ s ∧ s ≤ sI + θ) → ∀ (U : Finset (Fin N)),
      ∃ (κ : Type) (_ : Fintype κ) (w : κ → ℝ) (ch : κ → List (Fin N)),
        (∀ k, 0 ≤ w k) ∧ (∑ k, w k ≤ C * F.r I U) ∧ (∀ k, ∀ P ∈ ch k, P ∈ U) ∧
        (∀ k, List.IsChain (fun P Q => F.x P < F.x Q ∧
            0 ≤ (F.y Q - sI * F.x Q) - (F.y P - sI * F.x P) ∧
            (F.y Q - sI * F.x Q) - (F.y P - sI * F.x P) ≤ θ * (F.x Q - F.x P)) (ch k)) ∧
        (∀ k, ∀ P ∈ ch k, ∀ Q ∈ ch k, F.x P ≤ F.x Q →
            0 ≤ (F.y Q - sI * F.x Q) - (F.y P - sI * F.x P) ∧
            (F.y Q - sI * F.x Q) - (F.y P - sI * F.x P) ≤ θ * (F.x Q - F.x P)) ∧
        (∀ X Y : Set ℝ, X.OrdConnected → Y.OrdConnected →
          F.r I (U.filter fun P => F.x P ∈ X ∧ F.y P - sI * F.x P ∈ Y) ≤
            C * ∑ k, if (∃ P ∈ ch k, F.x P ∈ X ∧ F.y P - sI * F.x P ∈ Y) then w k else 0) := by
  obtain ⟨C, hC, h⟩ := chains_eq5_3
  refine ⟨C, hC, fun N F I hI sI θ hθ U => ?_⟩
  obtain ⟨κ, hκ, w, ch, h1, h2, h3, h4, h5⟩ := h N F I hI sI θ hθ U
  exact ⟨κ, hκ, w, ch, h1, h2, h3, h4, fun k => chain_pw F (h4 k), h5⟩
open Classical in
theorem chains_eq5_4 :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (N : ℕ) (F : Halving.Flags.FlagSetup N) (I : Set ℝ), I.OrdConnected →
      ∀ (sI θ : ℝ), (∀ s ∈ I, sI ≤ s ∧ s ≤ sI + θ) → ∀ (U : Finset (Fin N)) (x0 ρ : ℝ),
      (∀ P ∈ U, x0 ≤ F.x P ∧ F.x P ≤ x0 + ρ) → ∀ A : ℝ, 1 ≤ A → 0 < θ * ρ →
      ∀ (c0 : ℝ) (K : Finset ℤ),
        ∑ k ∈ K, F.r I (U.filter fun P => F.y P - sI * F.x P ∈
            Set.Ico (c0 + (k : ℝ) * (A * θ * ρ)) (c0 + ((k : ℝ) + 1) * (A * θ * ρ))) ≤
          C' * F.r I U := by
  refine ⟨18, by norm_num, fun N F I hI sI θ hθ U x0 ρ hU A hA hθρ c0 K => ?_⟩
  obtain ⟨fam, hgood, hw, hcov⟩ := main_eq5_3 F hI hθ U
  set h := A * θ * ρ with hh
  have hpos : 0 < h := by rw [hh, mul_assoc]; nlinarith
  let Yk : ℤ → Set ℝ := fun k => Set.Ico (c0 + (k : ℝ) * h) (c0 + ((k : ℝ) + 1) * h)
  have hY : ∀ k, (Yk k).OrdConnected := fun k => Set.ordConnected_Ico
  have e1 : ∀ k : ℤ, (U.filter fun P => F.y P - sI * F.x P ∈ Yk k) =
      U.filter (rect F sI Set.univ (Yk k)) := by
    intro k; ext P; simp [rect]
  have step1 : ∑ k ∈ K, F.r I (U.filter fun P => F.y P - sI * F.x P ∈ Yk k) ≤
      ∑ k ∈ K, 3 * msum fam (rect F sI Set.univ (Yk k)) := by
    apply sum_le_sum; intro k _
    rw [e1]; exact hcov _ _ Set.ordConnected_univ (hY k)
  have hmeet := sum_msum_le K fam (fun k => rect F sI Set.univ (Yk k))
    (fun p hp => (hgood p hp).1) (by
      intro p hp
      obtain ⟨hp0, hpU, hpc⟩ := hgood p hp
      apply card_le_two
      intro a ha b hb
      simp only [mem_filter] at ha hb
      obtain ⟨-, P, hP, -, hPa⟩ := ha
      obtain ⟨-, Q, hQ, -, hQb⟩ := hb
      by_contra hlt
      push Not at hlt
      have hab : (a : ℝ) + 2 ≤ b := by exact_mod_cast (show a + 2 ≤ b by omega)
      simp only [Yk, Set.mem_Ico] at hPa hQb
      have hgap : h < (F.y Q - sI * F.x Q) - (F.y P - sI * F.x P) := by nlinarith
      have hxP := hU P (hpU P hP)
      have hxQ := hU Q (hpU Q hQ)
      rcases le_total (F.x P) (F.x Q) with hx | hx
      · obtain ⟨h1, h2⟩ := chain_pw F hpc P hP Q hQ hx
        rcases eq_or_lt_of_le hx with hx' | hx'
        · have : θ * (F.x Q - F.x P) = 0 := by rw [hx']; ring
          linarith
        · have hθ0 : 0 ≤ θ := by
            by_contra hneg; push Not at hneg
            have : θ * (F.x Q - F.x P) < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
            linarith
          have : θ * (F.x Q - F.x P) ≤ θ * ρ := mul_le_mul_of_nonneg_left (by linarith) hθ0
          have : θ * ρ ≤ h := by rw [hh, mul_assoc]; nlinarith
          linarith
      · obtain ⟨h1, -⟩ := chain_pw F hpc Q hQ P hP hx
        linarith)
  calc ∑ k ∈ K, F.r I (U.filter fun P => F.y P - sI * F.x P ∈
          Set.Ico (c0 + (k : ℝ) * h) (c0 + ((k : ℝ) + 1) * h))
      ≤ ∑ k ∈ K, 3 * msum fam (rect F sI Set.univ (Yk k)) := step1
    _ = 3 * ∑ k ∈ K, msum fam (rect F sI Set.univ (Yk k)) := by rw [mul_sum]
    _ ≤ 3 * (2 * wsum fam) := mul_le_mul_of_nonneg_left hmeet (by norm_num)
    _ ≤ 18 * F.r I U := by linarith

end Halving.Chains.Chain
