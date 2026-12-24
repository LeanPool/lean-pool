/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.Descent
public import LeanPool.OrdinaryChowla.Transport.Costs

/-! # A single cap and an arbitrary accuracy for all trajectories -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3 Filter
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Law Chowla.Sieve

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {H D P T W X c m A R : ℕ} {N : ℝ}

lemma Controlled.enlarge {G : Subgroup (Orbit F.realification)}
    (h : Controlled (progression F.realification) G (Quality F e N D)
      (Quality F e (P * N) A) (Quality F e N R) P (T * X) c m)
    (hx : 0 < X) (ha : A ≤ X) (hr : R ≤ X) (hc : c ≤ X) (hm : m ≤ X) :
    Controlled (progression F.realification) G (Quality F e N D)
      (Quality F e (P * N) X) (Quality F e N X) P T 1 X := by
  intro g
  obtain ⟨E, hE, he, S, hS, hs, hrow⟩ := h g
  refine ⟨E, hE, ?_, S, hS.trans hm, ?_, ?_⟩
  · rw [one_mul]
    apply Nat.le_of_mul_le_mul_left _ hx
    rw [← mul_assoc, mul_comm X T]
    exact he.trans (Nat.mul_le_mul_right _ hc)
  · intro z hz
    exact ⟨(hs z hz).1.mono ha, (hs z hz).2⟩
  · intro p hp he b a r har hg
    obtain ⟨z, hz, hl, hr', ht⟩ := hrow p hp he b a r har hg
    exact ⟨z, hz, hl, hr', ht.mono hr⟩

variable [Fintype ι] {C K : ℕ}

theorem Target.factor_of_operations (A : Target F) (hs : 1 ≤ s) (hH : 1 ≤ H)
    (hF : ∀ j, Spanned e H (F.layer j)) (hA : ∀ j, Spanned e H (A.space j))
    (h : Operations F e (productCap C K (Fintype.card ι) H))
    (hr : ∀ j : ℕ, 0 < j → j ≤ s → Recurs j P (T * X) W)
    (hx : 0 < X) (he : envelope s C K (Fintype.card ι) H D ≤ X)
    (hN : 1 ≤ N) (hw : W < P) (hsmall : ((2 : ℝ) ^ s + 1) * W * (X : ℝ) ^ 2 < N) :
    Controlled (progression F.realification) A.real.group
      (Quality F e N D) (Quality F e (P * N) X) (Quality F e N X) P T 1 X := by
  simp only [envelope, max_le_iff] at he
  refine (A.descent hs hH hF hA h hr hN hw ?_).enlarge hx he.1.2 he.2.1
    he.2.2.1 he.2.2.2
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr he.1.1) _) (by positivity)) hsmall

/-- Natural number cap obtained by rounding up the exponential budget. -/
def cap (B : ℕ) (p : ℝ) := ⌈Real.exp ((p + B) ^ B)⌉₊

lemma cap_pos (B : ℕ) (p : ℝ) : 0 < cap B p := Nat.ceil_pos.mpr (Real.exp_pos _)

theorem uniform_room (s C K : ℕ) :
    ∃ B w : ℕ, 2 ≤ B ∧ 0 < w ∧ ∀ᶠ T : ℕ in atTop,
      ∀ u : ℝ, 0 ≤ u → ∀ d H D : ℕ, (d : ℝ) ≤ u →
      (H : ℝ) ≤ Real.exp u → (D : ℝ) ≤ Real.exp u →
      ∀ P : ℕ, 2 ^ ((T * cap B u) ^ w) ≤ P →
        envelope s C K d H D ≤ cap B u ∧ (T * cap B u) ^ w < P ∧
        ∀ j, 0 < j → j ≤ s → Recurs j P (T * cap B u) ((T * cap B u) ^ w) := by
  obtain ⟨w, hw, hrec⟩ := prime_recurrence_uniform s
  obtain ⟨B, hB, hcost⟩ := envelope_bound s C K
  obtain ⟨T₀, h₀⟩ := eventually_atTop.mp hrec
  refine ⟨B, w, hB, hw, ?_⟩
  filter_upwards [eventually_ge_atTop T₀] with T hT
  intro u hu d H D hd hh hb P hp
  have hcap : envelope s C K d H D ≤ cap B u :=
    Nat.cast_le.mp ((hcost u hu d H D hd hh hb).trans (Nat.le_ceil _))
  exact ⟨hcap, Nat.lt_two_pow_self.trans_le hp,
    h₀ _ (hT.trans (Nat.le_mul_of_pos_right _ (cap_pos B u))) P hp⟩

end Chowla.Transport
