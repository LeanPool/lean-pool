/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Primitive

/-!
# Word: FourPiecePowerMerging

Tightened 165-period four-piece rotation window and power-merging estimate
building directly on pinned upstream `ART.Word.Smoothing` and `ART.Primitive`.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- At an actual cyclic cut, extend the rotated period by the suffix of the
first piece. This five-piece window excludes 165 copies, and its final
full four-piece cycle excludes 120 copies. -/
theorem exists_four_piece_rotation_window {α : Type*}
    (a E W₁ D W₂ P Q : List α)
    (hE : ¬(List.replicate 15 a).flatten <:+: E)
    (hW₁ : ¬(List.replicate 45 a).flatten <:+: W₁)
    (hD : ¬(List.replicate 15 a).flatten <:+: D)
    (hW₂ : ¬(List.replicate 45 a).flatten <:+: W₂)
    (hsplit : P ++ Q = E ++ W₁ ++ D ++ W₂) :
    ∃ X Z : List α, Q ++ P = X ++ Z ∧
      ¬(List.replicate 165 a).flatten <:+: (X ++ Z) ++ X ∧
      ¬(List.replicate 120 a).flatten <:+: Z ++ X := by
  have atPiece (X Y A B C F : List α) (p q s t : ℕ)
      (hF : ¬(List.replicate p a).flatten <:+: F)
      (hA : ¬(List.replicate q a).flatten <:+: A)
      (hB : ¬(List.replicate s a).flatten <:+: B)
      (hC : ¬(List.replicate t a).flatten <:+: C)
      (hPiece : F = Y ++ X) (hCycleSum : q + s + t + p = 120)
      (hWindowSum : p + 120 ≤ 165) :
      ¬(List.replicate 165 a).flatten <:+: (X ++ (A ++ B ++ C ++ Y)) ++ X ∧
        ¬(List.replicate 120 a).flatten <:+: (A ++ B ++ C ++ Y) ++ X := by
    have hFour := not_replicate_infix_append a (A ++ B ++ C) F (q + s + t) p
      (not_replicate_infix_append a (A ++ B) C (q + s) t
        (not_replicate_infix_append a A B q s hA hB) hC) hF
    have hCycle : ¬(List.replicate 120 a).flatten <:+: (A ++ B ++ C ++ Y) ++ X := by
      simpa only [hCycleSum, hPiece, List.append_assoc] using hFour
    have hX : ¬(List.replicate p a).flatten <:+: X :=
      fun h => hF (h.trans (show X <:+ F from ⟨Y, hPiece.symm⟩).isInfix)
    have hWindow := not_replicate_infix_append a X ((A ++ B ++ C ++ Y) ++ X) p 120 hX hCycle
    refine ⟨?_, hCycle⟩
    intro h
    exact hWindow ((flatten_replicate_prefix a hWindowSum).isInfix.trans
      (by simpa only [List.append_assoc] using h))
  have hsplit₁ : E ++ (W₁ ++ (D ++ W₂)) = P ++ Q := by
    simpa only [List.append_assoc] using hsplit.symm
  rcases List.append_eq_append_iff.mp hsplit₁ with
    ⟨J₁, hP, htail₁⟩ | ⟨J, hEword, hQ⟩
  · rcases List.append_eq_append_iff.mp htail₁ with
      ⟨J₂, hJ₁, htail₂⟩ | ⟨J, hW₁word, hQ⟩
    · rcases List.append_eq_append_iff.mp htail₂ with
        ⟨J₃, hJ₂, hW₂word⟩ | ⟨J, hDword, hQ⟩
      · refine ⟨Q, E ++ W₁ ++ D ++ J₃, ?_, ?_⟩
        · simp only [hP, hJ₁, hJ₂, List.append_assoc]
        · exact atPiece Q J₃ E W₁ D W₂ 45 15 45 15
            hW₂ hE hW₁ hD hW₂word rfl le_rfl
      · refine ⟨J, W₂ ++ E ++ W₁ ++ J₂, ?_, ?_⟩
        · simp only [hP, hJ₁, hQ, List.append_assoc]
        · exact atPiece J J₂ W₂ E W₁ D 15 45 15 45
            hD hW₂ hE hW₁ hDword rfl (Nat.le_add_right 135 30)
    · refine ⟨J, D ++ W₂ ++ E ++ J₁, ?_, ?_⟩
      · simp only [hP, hQ, List.append_assoc]
      · exact atPiece J J₁ D W₂ E W₁ 45 15 45 15
          hW₁ hD hW₂ hE hW₁word rfl le_rfl
  · refine ⟨J, W₁ ++ D ++ W₂ ++ P, ?_, ?_⟩
    · simp only [hQ, List.append_assoc]
    · exact atPiece J P W₁ D W₂ E 15 45 15 45
        hE hW₁ hD hW₂ hEword rfl (Nat.le_add_right 135 30)

/-- The merging-of-powers estimate in the form needed for normal-closure
arguments. Four alternating 15/45-free pieces cannot acquire a 165-th power
under repetition unless their period is conjugate to a power of its base. -/
theorem isConj_pow_of_four_piece_power_infix_165 {m : ℕ} (b c : FreeGroup (Fin m))
    (hbcyc : FreeGroup.IsCyclicallyReduced b.toWord)
    (hccyc : FreeGroup.IsCyclicallyReduced c.toWord) (hc : IsPrimitive c)
    (E W₁ D W₂ : List (Fin m × Bool)) (hword : b.toWord = E ++ W₁ ++ D ++ W₂)
    (hE : ¬(List.replicate 15 c.toWord).flatten <:+: E)
    (hW₁ : ¬(List.replicate 45 c.toWord).flatten <:+: W₁)
    (hD : ¬(List.replicate 15 c.toWord).flatten <:+: D)
    (hW₂ : ¬(List.replicate 45 c.toWord).flatten <:+: W₂)
    (N : ℕ) (hinfix : (List.replicate 165 c.toWord).flatten <:+:
      (List.replicate N b.toWord).flatten) : ∃ s : ℕ, IsConj b (c ^ s) := by
  let test := (List.replicate 165 c.toWord).flatten
  obtain ⟨P, Q, hcut, hprefix⟩ :=
    exists_cyclic_cut_of_replicate_infix b.toWord test N hinfix
  obtain ⟨X, Z, hrot, hWindow, hCycle⟩ :=
    exists_four_piece_rotation_window c.toWord E W₁ D W₂ P Q
      hE hW₁ hD hW₂ (hcut.symm.trans hword)
  let k := max (N + 1) 165
  have htest : test <+: (List.replicate k (Q ++ P)).flatten :=
    hprefix.trans (flatten_replicate_prefix _ (Nat.le_max_left _ _))
  let window := (X ++ Z) ++ X
  have htwo : window <+: (List.replicate 2 (Q ++ P)).flatten := by
    refine ⟨Z, ?_⟩
    simp only [window, hrot, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc]
  have h2k : 2 ≤ k := (Nat.le_add_right 2 163).trans (Nat.le_max_right _ _)
  have hwindow : window <+: (List.replicate k (Q ++ P)).flatten :=
    htwo.trans (flatten_replicate_prefix _ h2k)
  have hLongWindow : window.length < test.length := by
    apply lt_of_not_ge
    intro hfit
    exact hWindow (List.prefix_of_prefix_length_le htest hwindow hfit).isInfix
  have hFullCycle : Z ++ X <:+: test := by
    have htail : Z ++ X <:+ window := ⟨X, by simp only [window, List.append_assoc]⟩
    exact htail.isInfix.trans
      (List.prefix_of_prefix_length_le hwindow htest hLongWindow.le).isInfix
  have hCycleShort : (Z ++ X).length < 121 * c.toWord.length := by
    apply lt_of_not_ge
    intro hLong
    exact hCycle (replicate_infix_of_long_factor c.toWord 120 165 (Z ++ X) hFullCycle hLong)
  have hCycleLength : (Z ++ X).length = (Q ++ P).length := by
    rw [hrot, List.length_append, List.length_append, Nat.add_comm]
  have hrotcyc := cyclicallyReduced_append_comm P Q (by rw [← hcut]; exact hbcyc)
  let x := FreeGroup.mk (Q ++ P)
  have hxword : x.toWord = Q ++ P := by
    rw [FreeGroup.toWord_mk, hrotcyc.isReduced.reduce_eq]
  have hxcyc : FreeGroup.IsCyclicallyReduced x.toWord := hxword.symm ▸ hrotcyc
  have hcx : test <+: (x ^ k).toWord := by
    rw [word_pow_of_cyclicallyReduced x hxcyc k, hxword]
    exact htest
  have hcy : test <+: (c ^ k).toWord := by
    rw [word_pow_of_cyclicallyReduced c hccyc k]
    exact flatten_replicate_prefix _ (Nat.le_max_right _ _)
  have hlen : x.toWord.length + c.toWord.length - Nat.gcd x.toWord.length c.toWord.length ≤
      test.length := by
    calc
      _ ≤ x.toWord.length + c.toWord.length := Nat.sub_le _ _
      _ = (Z ++ X).length + c.toWord.length := by rw [hxword, hCycleLength]
      _ ≤ 121 * c.toWord.length + c.toWord.length :=
        (Nat.add_lt_add_right hCycleShort _).le
      _ = 122 * c.toWord.length := (Nat.succ_mul 121 _).symm
      _ ≤ 165 * c.toWord.length := Nat.mul_le_mul_right _ (Nat.le_add_right 122 43)
      _ = test.length := by
        simp only [test, List.length_flatten, List.map_replicate, List.sum_replicate,
          nsmul_eq_mul, Nat.cast_id]
  obtain ⟨s, hxs⟩ := eq_pow_of_common_prefix_primitive x c hxcyc hccyc hc k
    ((Nat.succ_pos N).trans_le (Nat.le_max_left _ _)) test hcx hcy hlen
  have hrotate : b.toWord.rotate P.length = Q ++ P := by
    rw [hcut, List.rotate_append_length_eq]
  have hconj : IsConj b x := by
    simpa only [hrotate, FreeGroup.mk_toWord] using mk_rotate_isConj b.toWord P.length
  exact ⟨s, hxs ▸ hconj⟩

/-- Every nontrivial free-group element has a primitive positive-power root.
Proper roots strictly decrease reduced-word length, so this proof uses strong
induction and introduces no implementation of a primitive-root selector. -/
theorem exists_primitive_root {m : ℕ} (x : FreeGroup (Fin m)) (hx : x ≠ 1) :
    ∃ a : FreeGroup (Fin m), ∃ k : ℕ, IsPrimitive a ∧ 0 < k ∧ x = a ^ k := by
  classical
  suffices h : ∀ L, ∀ x : FreeGroup (Fin m), x.toWord.length = L → x ≠ 1 →
      ∃ a : FreeGroup (Fin m), ∃ k : ℕ, IsPrimitive a ∧ 0 < k ∧ x = a ^ k by
    exact h _ x rfl hx
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro x hlen hx
    by_cases hprim : IsPrimitive x
    · exact ⟨x, 1, hprim, Nat.zero_lt_one, (pow_one x).symm⟩
    · have hnot : ¬∀ y : FreeGroup (Fin m), ∀ k : ℕ, 2 ≤ k → y ^ k ≠ x :=
        fun hproper => hprim ((isPrimitive_iff x).mpr hproper)
      simp only [not_forall, not_not] at hnot
      obtain ⟨y, k, hk, hpow⟩ := hnot
      have hy : y ≠ 1 := by
        intro hy
        apply hx
        rw [← hpow, hy, one_pow]
      have hshort : y.toWord.length < L := by
        rw [← hlen, ← hpow]
        exact length_lt_length_pow y hy k hk
      obtain ⟨a, l, ha, hl, hyroot⟩ := ih y.toWord.length hshort y rfl hy
      refine ⟨a, l * k, ha, Nat.mul_pos hl (by omega), ?_⟩
      calc
        x = y ^ k := hpow.symm
        _ = (a ^ l) ^ k := by rw [hyroot]
        _ = a ^ (l * k) := (pow_mul a l k).symm

/-- A word of length one is primitive in the paper's non-power sense. Any
proper root would have positive length strictly less than one. -/
theorem isPrimitive_of_length_eq_one {m : ℕ} (a : FreeGroup (Fin m))
    (hlen : a.toWord.length = 1) : IsPrimitive a := by
  apply (isPrimitive_iff a).mpr
  intro y k hk hpow
  have hy : y ≠ 1 := by
    intro hy
    have ha : a = 1 := by rw [← hpow, hy, one_pow]
    rw [ha, FreeGroup.toWord_one, List.length_nil] at hlen
    omega
  have hshort := length_lt_length_pow y hy k hk
  rw [hpow, hlen] at hshort
  have hylen : y.toWord.length = 0 := by omega
  exact hy (FreeGroup.toWord_eq_nil_iff.mp (List.length_eq_zero_iff.mp hylen))

end BurnsideX.Proof
