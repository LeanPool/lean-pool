/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SqrtCountSmall
public import Mathlib.Data.Nat.Choose.Bounds

/-! Orientation averaging on short arcs. The averaging argument uses natural
cardinalities throughout. An orientation can be assigned arbitrarily at
every coordinate outside the original support. -/

@[expose] public section

noncomputable section
namespace Twist.RootGap
open Lower

variable {n : ℕ} [NeZero n]

open scoped Classical in
private def turn (x : ZMod n) : ℝ := (x.val : ℝ) / n

open scoped Classical in
private def arc (τ : ℝ) (x : ZMod n) : Prop :=
  turn x ≤ 1 / 4 - τ ∨ turn (-x) < τ

open scoped Classical in
private def oriented (τ : ℝ) (b : Bool) (x : ZMod n) : Prop :=
  if b then arc τ x else arc τ (-x)

open scoped Classical in
private theorem val_quarter {x : ZMod n} (hx : turn x < 1 / 4) :
    4 * x.val < n := by
  rw [turn, div_lt_iff₀ (show (0 : ℝ) < n by exact_mod_cast NeZero.pos n)] at hx
  exact_mod_cast (show (4 : ℝ) * x.val < n by linarith)

open scoped Classical in
private theorem close_start {x y : ZMod n} (hx : turn x < 1 / 4) (hy : turn y < 1 / 4) :
    rho (x - y) < 1 / 4 := by
  exact close_box (Fin.ext ((Nat.div_eq_of_lt (val_quarter hx)).trans
    (Nat.div_eq_of_lt (val_quarter hy)).symm))

open scoped Classical in
private theorem close_cross {τ : ℝ} {x y : ZMod n}
    (hx : turn x ≤ 1 / 4 - τ) (hy : turn (-y) < τ) :
    rho (x - y) < 1 / 4 := by
  apply rho_lt_quarter
  apply val_quarter
  have h : turn (x - y) ≤ turn x + turn (-y) := by
    rw [sub_eq_add_neg, turn, turn, turn, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast ZMod.val_add_le x (-y)
  linarith

open scoped Classical in
private theorem close_arc {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < 1 / 8) {x y : ZMod n}
    (hx : arc τ x) (hy : arc τ y) : rho (x - y) < 1 / 4 := by
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact close_start (by linarith) (by linarith)
  · exact close_cross hx hy
  · rw [← rho_neg, neg_sub]
    exact close_cross hy hx
  · rw [show x - y = -y - -x by abel]
    exact close_start (by linarith) (by linarith)

open scoped Classical in
private theorem close_oriented {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < 1 / 8) {b : Bool}
    {x y : ZMod n} (hx : oriented τ b x) (hy : oriented τ b y) :
    rho (x - y) < 1 / 4 := by
  cases b
  · rw [← rho_neg, show - (x - y) = -x - -y by abel]
    exact close_arc hτ0 hτ hx hy
  · exact close_arc hτ0 hτ hx hy

open scoped Classical in
private theorem turn_rho (x : ZMod n) : turn x = rho x ∨ turn (-x) = rho x := by
  by_cases h : x.val ≤ n - x.val
  · left
    rw [turn, rho, min_eq_left h]
  · right
    have hx : x ≠ 0 := by intro he; subst x; simp at h
    rw [turn, rho, min_eq_right (le_of_not_ge h), ZMod.neg_val, ite_eq_right hx]

open scoped Classical in
private theorem central_arc {τ : ℝ} (hτ : τ < 1 / 8) {x : ZMod n}
    (h : rho x < τ) : arc τ x := by
  rcases turn_rho x with he|he
  · left; linarith
  · right; linarith

open scoped Classical in
private theorem central_oriented {τ : ℝ} (hτ : τ < 1 / 8) {x : ZMod n}
    (h : rho x < τ) (b : Bool) : oriented τ b x := by
  cases b
  · exact central_arc hτ (show rho (-x) < τ by rw [rho_neg]; exact h)
  · exact central_arc hτ h

open scoped Classical in
private theorem orientable {τ : ℝ} {x : ZMod n} (h : rho x ≤ 1 / 4 - τ) :
    ∃ b, oriented τ b x := by
  rcases turn_rho x with he|he
  · exact ⟨true, show arc τ x from Or.inl (he.trans_le h)⟩
  · exact ⟨false, show arc τ (-x) from Or.inl (he.trans_le h)⟩

open scoped Classical in
private def fits (s : Finset (ZMod n)) (τ : ℝ) (ω : ↥s → Bool) (y : ZMod n) : Prop :=
  ∀ a : ↥s, a.val ∉ missed s τ y → oriented τ (ω a) (y * a.val)

open scoped Classical in
private def works (s : Finset (ZMod n)) (τ : ℝ) (Q h : ℕ) (ω : ↥s → Bool)
    (k : ZMod n) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ (missed s τ ((q : ZMod n) * k)).card = h ∧
    fits s τ ω ((q : ZMod n) * k)

open scoped Classical in
private theorem many_orientations {s : Finset (ZMod n)} {σ τ : ℝ} {Q q j h : ℕ}
    (hτ : τ < 1 / 8) (hσ : σ * Q ≤ τ) (hq : 1 ≤ q) (hqQ : q ≤ Q)
    {k : ZMod n} (hj : (support s σ k).card = j)
    (hh : (missed s τ ((q : ZMod n) * k)).card = h) :
    2 ^ (s.card - j) ≤ (Finset.univ.filter fun ω => works s τ Q h ω k).card := by
  let y := (q : ZMod n) * k
  have hchoices (i : ↥s) : ∃ b, i.val ∉ missed s τ y → oriented τ b (y * i.val) := by
    by_cases hi : i.val ∈ missed s τ y
    · exact ⟨false, fun hn => (hn hi).elim⟩
    have hle : rho (y * i.val) ≤ 1 / 4 - τ :=
      le_of_not_gt fun hgt => hi (Finset.mem_filter.mpr ⟨i.property, hgt⟩)
    obtain ⟨b, hb⟩ := orientable hle
    exact ⟨b, fun _ => hb⟩
  choose b hb using hchoices
  let F := s \ support s σ k
  have hs : support s σ k ⊆ s := Finset.filter_subset _ _
  have hc : (Finset.univ : Finset (↥F → Bool)).card = 2 ^ (s.card - j) := by
    have hcF : F.card = s.card - j := by rw [← hj]; exact Finset.card_sdiff_of_subset hs
    simp [hcF]
  let extend (u : ↥F → Bool) (i : ↥s) :=
    if hmem : i.val ∈ F then u ⟨i.val, hmem⟩ else b i
  rw [← hc]
  apply Finset.card_le_card_of_injOn extend
  · intro u _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, hqQ, hh, ?_⟩
    intro i hi
    by_cases hmem : i.val ∈ F
    · have hout := (Finset.mem_sdiff.mp hmem).2
      exact central_oriented hτ (rho_mul_off hσ hq hqQ i.property hout) _
    · simpa only [extend, dite_eq_right hmem] using hb i hi
  · intro u _ v _ he
    funext i
    have hi := (Finset.mem_sdiff.mp i.property).1
    have hi' := congrFun he ⟨i.val, hi⟩
    simpa only [extend, dite_eq_left i.property] using hi'

open scoped Classical in
/-- With orientations, multiplier and missed coordinates fixed, the quarter
intervals of the missed coordinates determine the image. One extra quotient
digit chooses its preimage. -/
private theorem fixed_set {s : Finset (ZMod n)} (hs : Separated s)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < 1 / 8) (ω : ↥s → Bool) {q : ℕ}
    (hq : 1 ≤ q) (H : Finset (ZMod n)) :
    (Finset.univ.filter fun k : ZMod n => missed s τ ((q : ZMod n) * k) = H ∧
      fits s τ ω ((q : ZMod n) * k)).card ≤ q * 4 ^ H.card := by
  let tag (k : ZMod n) := (fiberDigit hq k, fun i : ↥H => box ((q : ZMod n) * k * i.val))
  have hc : (Finset.univ : Finset (Fin q × (↥H → Fin 4))).card = q * 4 ^ H.card := by
    simp
  refine le_trans (b := (Finset.univ : Finset (Fin q × (↥H → Fin 4))).card) ?_ hc.le
  apply Finset.card_le_card_of_injOn tag (fun _ _ => Finset.mem_univ _)
  intro x hx y hy he
  obtain ⟨hx, hfx⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨hy, hfy⟩ := (Finset.mem_filter.mp hy).2
  refine fiberDigit_injective hq ?_ (congrArg Prod.fst he)
  by_contra hn
  obtain ⟨a, ha, hlarge⟩ := hs _ (sub_ne_zero.mpr hn)
  rw [sub_mul] at hlarge
  apply not_lt.mpr hlarge
  by_cases hm : a ∈ H
  · exact close_box (congrFun (congrArg Prod.snd he) ⟨a, hm⟩)
  · exact close_oriented hτ0 hτ (hfx ⟨a, ha⟩ (by simpa only [hx] using hm))
      (hfy ⟨a, ha⟩ (by simpa only [hy] using hm))

open scoped Classical in
private theorem fixed_multiplier {s : Finset (ZMod n)} (hs : Separated s)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < 1 / 8) (ω : ↥s → Bool) {q : ℕ}
    (hq : 1 ≤ q) (h : ℕ) :
    (Finset.univ.filter fun k : ZMod n => (missed s τ ((q : ZMod n) * k)).card = h ∧
      fits s τ ω ((q : ZMod n) * k)).card ≤ q * 4 ^ h * s.card ^ h := by
  let f (H : Finset (ZMod n)) := Finset.univ.filter fun k : ZMod n =>
    missed s τ ((q : ZMod n) * k) = H ∧ fits s τ ω ((q : ZMod n) * k)
  have hsub : (Finset.univ.filter fun k : ZMod n =>
      (missed s τ ((q : ZMod n) * k)).card = h ∧ fits s τ ω ((q : ZMod n) * k)) ⊆
      (s.powersetCard h).biUnion f := by
    intro k hk
    obtain ⟨hm, hf⟩ := (Finset.mem_filter.mp hk).2
    exact Finset.mem_biUnion.mpr ⟨missed s τ ((q : ZMod n) * k),
      Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hf⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ H ∈ s.powersetCard h, (f H).card := Finset.card_biUnion_le
    _ ≤ ∑ _H ∈ s.powersetCard h, q * 4 ^ h := Finset.sum_le_sum fun H hH => by
      simpa only [(Finset.mem_powersetCard.mp hH).2] using fixed_set hs hτ0 hτ ω hq H
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)

open scoped Classical in
private theorem fixed_orientation {s : Finset (ZMod n)} (hs : Separated s)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < 1 / 8) (ω : ↥s → Bool) (Q h : ℕ)
    (A : Finset (ZMod n)) :
    (A.filter fun k => works s τ Q h ω k).card ≤ Q ^ 2 * 4 ^ h * s.card ^ h := by
  let f (q : ℕ) := Finset.univ.filter fun k : ZMod n =>
    (missed s τ ((q : ZMod n) * k)).card = h ∧ fits s τ ω ((q : ZMod n) * k)
  have hsub : (A.filter fun k => works s τ Q h ω k) ⊆ (Finset.Icc 1 Q).biUnion f := by
    intro k hk
    obtain ⟨q, hq, hqQ, hm, hf⟩ := (Finset.mem_filter.mp hk).2
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq, hqQ⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, hf⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, (f q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, Q * 4 ^ h * s.card ^ h := Finset.sum_le_sum fun q hq => by
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hq
      exact (fixed_multiplier hs hτ0 hτ ω hl h).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu))
    _ = _ := by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
      ring

open scoped Classical in
/-- Compression by multiplication. Every mode can choose its own multiplier,
and the missed coordinate set may vary from one mode to another. -/
theorem count_compressed {s : Finset (ZMod n)} (hs : Separated s)
    {σ τ : ℝ} {Q j h : ℕ} (hτ0 : 0 < τ) (hτ : τ < 1 / 8) (hσ : σ * Q ≤ τ)
    (A : Finset (ZMod n)) (hj : ∀ k ∈ A, (support s σ k).card = j)
    (hh : ∀ k ∈ A, ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ (missed s τ ((q : ZMod n) * k)).card = h) :
    A.card ≤ 2 ^ j * Q ^ 2 * 4 ^ h * s.card ^ h := by
  have htotal : A.card * 2 ^ (s.card - j) ≤ 2 ^ s.card * (Q ^ 2 * 4 ^ h * s.card ^ h) := by
    calc
      _ = ∑ _k ∈ A, 2 ^ (s.card - j) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ k ∈ A, (Finset.univ.filter fun ω => works s τ Q h ω k).card :=
        Finset.sum_le_sum fun k hk => by
          obtain ⟨q, hq, hqQ, hmiss⟩ := hh k hk
          exact many_orientations hτ hσ hq hqQ (hj k hk) hmiss
      _ = ∑ k ∈ A, ∑ ω : ↥s → Bool, if works s τ Q h ω k then (1 : ℕ) else 0 := by
        simp only [Finset.sum_boole, Nat.cast_id]
      _ = ∑ ω : ↥s → Bool, ∑ k ∈ A, if works s τ Q h ω k then (1 : ℕ) else 0 :=
        Finset.sum_comm
      _ = ∑ ω : ↥s → Bool, (A.filter fun k => works s τ Q h ω k).card := by
        simp only [Finset.sum_boole, Nat.cast_id]
      _ ≤ ∑ _ω : ↥s → Bool, Q ^ 2 * 4 ^ h * s.card ^ h := Finset.sum_le_sum fun ω _ =>
        fixed_orientation hs hτ0 hτ ω Q h A
      _ = _ := by simp
  by_cases ha : A.Nonempty
  · obtain ⟨k, hk⟩ := ha
    have hjle : j ≤ s.card := by
      rw [← hj k hk]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hp : 0 < (2 : ℕ) ^ (s.card - j) := by positivity
    apply Nat.le_of_mul_le_mul_right _ hp
    refine htotal.trans (le_of_eq ?_)
    rw [show (2 : ℕ) ^ s.card = 2 ^ j * 2 ^ (s.card - j) by rw [← pow_add, Nat.add_sub_of_le hjle]]
    ring
  · simp [Finset.not_nonempty_iff_eq_empty.mp ha]

end Twist.RootGap
