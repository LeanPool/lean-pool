/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.SpecificLimits.Basic
meta import Mathlib.Tactic.FunProp
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Ring

/-! # Two explicit periodic angles near a preperiodic angle

notes-review/Fibers-proof.md, Section 7, Lemma 7: only arithmetic. `t < t'`, `n ≥ 2`, `ε = (t' -
t)/2^n`. `br false`, `br true` are the inverse branches of `2^n` from `[t, t']` onto `[t, t + ε]`,
`[t' - ε, t']`; `wd q` is their composition along the word `q`.
Let `a = wd q (t + ε)`. For large `N` the fixed points `s` of `wd (q 0 1^N)` and `s'` of `wd (q 1
0^N)` satisfy `t < s < a < s' < t'`, `s` is near `a`, and the orbits of `s`, `s'` under `2^n` are
described by the pairs `(X, X')` of a relation `S` (`Orbs`):
no point of them is in `(s, s')`, and at each step the two points are, in the sense needed for the
diameter `a/2, (a+1)/2`, on the same side. -/

@[expose] public section

open Set Filter Topology

noncomputable section
namespace MLC.Fbr

variable {n N : ℕ} {t t' a s s' x y : ℝ} {b : Bool} {q d : List Bool}

/-- the two inverse branches of `2^n` on `[t, t']` -/
def br (n : ℕ) (t t' : ℝ) (b : Bool) (x : ℝ) : ℝ :=
  if b then t' - (t' - x) / 2 ^ n else t + (x - t) / 2 ^ n

/-- the composition of the branches along a word -/
def wd (n : ℕ) (t t' : ℝ) (q : List Bool) (x : ℝ) : ℝ := q.foldr (br n t t') x

lemma br_true (x : ℝ) : br n t t' true x = t' - (t' - x) / 2 ^ n := rfl
lemma br_false (x : ℝ) : br n t t' false x = t + (x - t) / 2 ^ n := rfl
lemma wd_nil (x : ℝ) : wd n t t' [] x = x := rfl
lemma wd_cons (b : Bool) (q : List Bool) (x : ℝ) :
    wd n t t' (b :: q) x = br n t t' b (wd n t t' q x) :=
  rfl
lemma wd_append (d q : List Bool) (x : ℝ) :
    wd n t t' (d ++ q) x = wd n t t' d (wd n t t' q x) :=
  List.foldr_append

lemma br_sub (b : Bool) (x y : ℝ) : br n t t' b y - br n t t' b x = (y - x) / 2 ^ n := by
  cases b <;> simp only [br_true, br_false] <;> ring

lemma br_lt (b : Bool) (h : x < y) : br n t t' b x < br n t t' b y := by
  have := br_sub (n := n) (t := t) (t' := t') b x y
  have h1 : 0 < (y - x) / 2 ^ n := div_pos (by linarith) (by positivity)
  linarith

lemma br_le (b : Bool) (h : x ≤ y) : br n t t' b x ≤ br n t t' b y :=
  h.eq_or_lt.elim (fun e => by rw [e]) fun h => (br_lt b h).le

lemma wd_sub (q : List Bool) (x y : ℝ) :
    wd n t t' q y - wd n t t' q x = (y - x) / (2 ^ n) ^ q.length := by
  induction q with
  | nil => simp [wd_nil]
  | cons b q ih => rw [wd_cons, wd_cons, br_sub, ih, List.length_cons, pow_succ, div_div]

lemma wd_lt (q : List Bool) (h : x < y) : wd n t t' q x < wd n t t' q y := by
  have := wd_sub (n := n) (t := t) (t' := t') q x y
  have h1 : 0 < (y - x) / (2 ^ n) ^ q.length := div_pos (by linarith) (by positivity)
  linarith

lemma wd_cont (q : List Bool) : Continuous (wd n t t' q) := by
  induction q with
  | nil => exact continuous_id
  | cons b q ih =>
    have : wd n t t' (b :: q) = fun x => br n t t' b (wd n t t' q x) := rfl
    rw [this]; cases b <;> simp only [br_true, br_false] <;> fun_prop

/-- the assumptions on the arc -/
structure Ar (n : ℕ) (t t' : ℝ) : Prop where
  two : 2 ≤ n
  lt : t < t'

namespace Ar
variable (A : Ar n t t')
include A

lemma eps : 0 < (t' - t) / 2 ^ n ∧ t + (t' - t) / 2 ^ n < t' - (t' - t) / 2 ^ n :=
  by
  have h1 := A.lt
  have h4 : (4 : ℝ) ≤ 2 ^ n := by
    calc
      (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two A.two
  have h2 : 0 < (t' - t) / 2 ^ n := div_pos (by linarith) (by positivity)
  have h3 : 4 * ((t' - t) / 2 ^ n) ≤ t' - t := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  exact ⟨h2, by linarith⟩

omit A in
lemma ff (h : x ∈ Icc t t') : br n t t' false x ∈ Icc t (t + (t' - t) / 2 ^ n) := by
  have h1 := br_le (n := n) (t := t) (t' := t') false h.1
  have h2 := br_le (n := n) (t := t) (t' := t') false h.2
  simp only [br_false, sub_self, zero_div, add_zero] at h1 h2 ⊢
  exact ⟨h1, h2⟩

omit A in
lemma tt (h : x ∈ Icc t t') : br n t t' true x ∈ Icc (t' - (t' - t) / 2 ^ n) t' := by
  have h1 := br_le (n := n) (t := t) (t' := t') true h.1
  have h2 := br_le (n := n) (t := t) (t' := t') true h.2
  simp only [br_true, sub_self, zero_div, sub_zero] at h1 h2 ⊢
  exact ⟨h1, h2⟩

omit A in
lemma ff' (h : x ∈ Ioo t t') : br n t t' false x ∈ Ioo t (t + (t' - t) / 2 ^ n) := by
  have h1 := br_lt (n := n) (t := t) (t' := t') false h.1
  have h2 := br_lt (n := n) (t := t) (t' := t') false h.2
  simp only [br_false, sub_self, zero_div, add_zero] at h1 h2 ⊢
  exact ⟨h1, h2⟩

omit A in
lemma tt' (h : x ∈ Ioo t t') : br n t t' true x ∈ Ioo (t' - (t' - t) / 2 ^ n) t' := by
  have h1 := br_lt (n := n) (t := t) (t' := t') true h.1
  have h2 := br_lt (n := n) (t := t) (t' := t') true h.2
  simp only [br_true, sub_self, zero_div, sub_zero] at h1 h2 ⊢
  exact ⟨h1, h2⟩

lemma wd_icc (q : List Bool) (h : x ∈ Icc t t') : wd n t t' q x ∈ Icc t t' := by
  obtain ⟨e1, e2⟩ := A.eps
  induction q with
  | nil => exact h
  | cons b q ih =>
    rw [wd_cons]; cases b
    · have := ff (n := n) ih; exact ⟨this.1, by linarith [this.2]⟩
    · have := tt (n := n) ih; exact ⟨by linarith [this.1], this.2⟩

lemma wd_ioo (q : List Bool) (h : x ∈ Ioo t t') : wd n t t' q x ∈ Ioo t t' := by
  obtain ⟨e1, e2⟩ := A.eps
  induction q with
  | nil => exact h
  | cons b q ih =>
    rw [wd_cons]; cases b
    · have := ff' (n := n) ih; exact ⟨this.1, by linarith [this.2]⟩
    · have := tt' (n := n) ih; exact ⟨by linarith [this.1], this.2⟩

omit A in
lemma up (h : x ≤ t') : x ≤ br n t t' true x := by
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  rw [br_true]; have : (t' - x) / 2 ^ n ≤ t' - x := div_le_self (by linarith) h1
  linarith

omit A in
lemma down (h : t ≤ x) : br n t t' false x ≤ x := by
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  rw [br_false]; have : (x - t) / 2 ^ n ≤ x - t := div_le_self (by linarith) h1
  linarith

/-- the ends of the first gap -/
lemma ends : t + (t' - t) / 2 ^ n ∈ Ioo t t' ∧ t' - (t' - t) / 2 ^ n ∈ Ioo t t' := by
  obtain ⟨e1, e2⟩ := A.eps
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **The gaps of two words of different length are disjoint.** -/
lemma gap :
    ∀ (q d : List Bool),
      d.length < q.length →
        wd n t t' d (t' - (t' - t) / 2 ^ n) < wd n t t' q (t + (t' - t) / 2 ^ n) ∨
          wd n t t' q (t' - (t' - t) / 2 ^ n) < wd n t t' d (t + (t' - t) / 2 ^ n) :=
  by
  obtain ⟨e1, e2⟩ := A.eps
  obtain ⟨m1, m2⟩ := A.ends
  intro q
  induction q with
  | nil => intro d h; simp at h
  | cons b q ih =>
    intro d h
    rcases d with _ | ⟨b', d⟩
    · cases b
      · exact Or.inr (ff' (n := n) (A.wd_ioo q m2)).2
      · exact Or.inl (tt' (n := n) (A.wd_ioo q m1)).1
    · simp only [wd_cons]
      cases b <;> cases b'
      · exact (ih d (by simpa using h)).imp (br_lt _) (br_lt _)
      · right
        have h1 := (ff' (n := n) (A.wd_ioo q m2)).2
        have h2 := (tt' (n := n) (A.wd_ioo d m1)).1
        linarith
      · left
        have h1 := (ff' (n := n) (A.wd_ioo d m2)).2
        have h2 := (tt' (n := n) (A.wd_ioo q m1)).1
        linarith
      · exact (ih d (by simpa using h)).imp (br_lt _) (br_lt _)

lemma low (q : List Bool) :
    br n t t' false (wd n t t' q (t' - (t' - t) / 2 ^ n)) <
      wd n t t' q (t + (t' - t) / 2 ^ n) :=
  by
  obtain ⟨e1, e2⟩ := A.eps
  obtain ⟨m1, m2⟩ := A.ends
  induction q with
  | nil => exact (ff' (n := n) m2).2
  | cons b q ih =>
    cases b
    · exact br_lt _ ih
    · have h1 := (ff' (n := n) (A.wd_ioo (true :: q) m2)).2
      have h2 := (tt' (n := n) (A.wd_ioo q m1)).1
      rw [wd_cons true q (t + _)]; linarith

lemma high (q : List Bool) :
    wd n t t' q (t' - (t' - t) / 2 ^ n) <
      br n t t' true (wd n t t' q (t + (t' - t) / 2 ^ n)) :=
  by
  obtain ⟨e1, e2⟩ := A.eps
  obtain ⟨m1, m2⟩ := A.ends
  induction q with
  | nil => exact (tt' (n := n) m1).1
  | cons b q ih =>
    cases b
    · have h1 := (tt' (n := n) (A.wd_ioo (false :: q) m1)).1
      have h2 := (ff' (n := n) (A.wd_ioo q m2)).2
      rw [wd_cons false q (t' - _)]; linarith
    · exact br_lt true ih

omit A in
lemma rep_up (h : x ∈ Icc t t') (k : ℕ) :
    br n t t' true x ≤ wd n t t' (List.replicate (k + 1) true) x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [List.replicate_succ, wd_cons]
    exact br_le _ ((up (n := n) h.2).trans ih)

omit A in
lemma rep_down (h : x ∈ Icc t t') (k : ℕ) :
    wd n t t' (List.replicate (k + 1) false) x ≤ br n t t' false x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [List.replicate_succ, wd_cons]
    exact br_le _ (ih.trans (down (n := n) h.1))

omit A in
lemma rep_top (k : ℕ) : wd n t t' (List.replicate k true) t' = t' := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, wd_cons, ih, br_true]; simp

omit A in
lemma rep_bot (k : ℕ) : wd n t t' (List.replicate k false) t = t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, wd_cons, ih, br_false]; simp

/-- each word has a fixed point -/
lemma exists_fix (q : List Bool) : ∃ s ∈ Icc t t', wd n t t' q s = s :=
  exists_mem_Icc_isFixedPt_of_mapsTo (wd_cont q).continuousOn A.lt.le fun _ h => A.wd_icc q h

end Ar

/--
**The orbits of `s`, `s'` under `2^n`**, in pairs `(X, X')`: each pair is given by the next one
`(Z, Z')` and two branches; no point is in `(s, s')`; the condition on the branches says that
`2^(n-1) X`, `2^(n-1) X'` are on the same side of the diameter `a/2, (a+1)/2`.
-/
def Orbs (n : ℕ) (t t' a s s' : ℝ) (S : ℝ → ℝ → Prop) : Prop :=
  S s s' ∧
    ∀ X X',
      S X X' →
        (X ∈ Ioo t t' ∧ X' ∈ Ioo t t') ∧
          (X ∉ Ioo s s' ∧ X' ∉ Ioo s s') ∧
            ∃ b b' Z Z',
              S Z Z' ∧
                X = br n t t' b Z ∧
                  X' = br n t t' b' Z' ∧ Z ≠ a ∧ Z' ≠ a ∧ (b = b' ↔ (Z < a ↔ Z' < a))

/-- the relation for the words `q 0 1^N`, `q 1 0^N` -/
def Sq (n : ℕ) (t t' : ℝ) (q : List Bool) (N : ℕ) (s s' X X' : ℝ) : Prop :=
  (∃ d,
      d <:+ q ∧
        X = wd n t t' d (br n t t' false (wd n t t' (List.replicate N true) s)) ∧
          X' = wd n t t' d (br n t t' true (wd n t t' (List.replicate N false) s'))) ∨
    ∃ h,
      h < N ∧
        X = wd n t t' (List.replicate (h + 1) true) s ∧
          X' = wd n t t' (List.replicate (h + 1) false) s'

/-- **Lemma 7**, the arithmetic part. -/
theorem lemma7 (A : Ar n t t') (q : List Bool) {η : ℝ} (hη : 0 < η) : ∃ (N : ℕ) (s s' : ℝ),
    0 < N ∧ wd n t t' (q ++ false :: List.replicate N true) s = s ∧ wd n t t' (q ++ true ::
    List.replicate N false) s' = s' ∧
    (t < s ∧ s < wd n t t' q (t + (t' - t) / 2 ^ n) ∧ wd n t t' q (t + (t' - t) / 2 ^ n)
        < s' ∧ s' < t') ∧ wd n t t' q (t + (t' - t) / 2 ^ n) - s < η ∧ Orbs n t t' (wd n t t' q (t
        + (t' - t) / 2 ^ n)) s s' (Sq n t t' q N s s') := by
  obtain ⟨e1, e2⟩ := A.eps
  obtain ⟨m1, m2⟩ := A.ends
  set u := t + (t' - t) / 2 ^ n with hu
  set v := t' - (t' - t) / 2 ^ n with hv
  set a := wd n t t' q u with ha
  set a' := wd n t t' q v with ha'
  have haI := A.wd_ioo q m1
  have hbT : br n t t' false t' = u := by rw [br_false]
  have hbB : br n t t' true t = v := by rw [br_true]
  -- the smallness
  have pos : ∀ {x y : ℝ}, x < y → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), x + 2 * ρ < y := fun {x y} h => by
    have : Tendsto (fun ρ : ℝ => x + 2 * ρ) (𝓝 0) (𝓝 (x + 2 * 0)) := (by fun_prop : Continuous fun
        ρ : ℝ => x + 2 * ρ).tendsto 0
    rw [mul_zero, add_zero] at this
    exact nhdsWithin_le_nhds (this.eventually (gt_mem_nhds h))
  have hfin : {d : List Bool | d <:+ q}.Finite := by
    refine (List.finite_toSet q.tails).subset fun d hd => ?_
    exact (List.mem_tails d q).2 hd
  have g1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ d ∈ {d : List Bool | d <:+ q}, d.length < q.length → wd n t t'
      d v + 2 * ρ < a ∨ a' + 2 * ρ < wd n t t' d u :=
    (Filter.eventually_all_finite hfin).2 fun d _ => by
      by_cases h : d.length < q.length
      · rcases A.gap q d h with h1 | h1
        · exact (pos h1).mono fun ρ h2 _ => Or.inl h2
        · exact (pos h1).mono fun ρ h2 _ => Or.inr h2
      · exact Eventually.of_forall fun ρ h' => absurd h' h
  obtain ⟨ρ₀, ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hρ₀⟩⟩ := ((((((g1.and (pos (A.low q))).and (pos
      (A.high q))).and (pos haI.2)).and (pos haI.1)).and (pos hη)).and self_mem_nhdsWithin).exists
  have hρ₀ : 0 < ρ₀ := hρ₀
  have hB1 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two (by have := A.two; omega)
  have hB0 : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℕ, 0 < N ∧ (t' - t) / (2 ^ n) ^ N < ρ₀ := by
    have : Tendsto (fun N : ℕ => (t' - t) / (2 ^ n) ^ N) atTop (𝓝 0) :=
        (tendsto_pow_atTop_atTop_of_one_lt hB1).const_div_atTop _
    obtain ⟨N, h7, h8⟩ := ((this.eventually (gt_mem_nhds hρ₀)).and (eventually_gt_atTop 0)).exists
    exact ⟨N, h8, h7⟩
  obtain ⟨s, hs, hsf⟩ := A.exists_fix (q ++ false :: List.replicate N true)
  obtain ⟨s', hs', hsf'⟩ := A.exists_fix (q ++ true :: List.replicate N false)
  set ζ := wd n t t' (List.replicate N true) s with hζ
  set ζ' := wd n t t' (List.replicate N false) s' with hζ'
  have es : s = wd n t t' q (br n t t' false ζ) := by rw [wd_append, wd_cons] at hsf; exact hsf.symm
  have es' : s' = wd n t t' q (br n t t' true ζ') := by rw [wd_append, wd_cons] at hsf'; exact
      hsf'.symm
  have hζI := A.wd_icc (List.replicate N true) hs
  have hζI' := A.wd_icc (List.replicate N false) hs'
  -- `s < t'`, `t < s'`
  have k1 : s < t' := by
    rw [es]
    have h7 := (Ar.ff (n := n) hζI).2
    exact (wd_lt q (h7.trans_lt e2)).trans (A.wd_ioo q m2).2
  have k2 : t < s' := by
    rw [es']
    have h7 := (Ar.tt (n := n) hζI').1
    exact (A.wd_ioo q m1).1.trans (wd_lt q (e2.trans_le h7))
  have hBN : (1 : ℝ) ≤ (2 ^ n) ^ N := one_le_pow₀ hB1.le
  -- `ζ` is near `t'`, `ζ'` near `t`
  have z1 : t' - ζ = (t' - s) / (2 ^ n) ^ N := by
    have := wd_sub (n := n) (t := t) (t' := t') (List.replicate N true) s t'
    rwa [Ar.rep_top, List.length_replicate] at this
  have z1' : ζ' - t = (s' - t) / (2 ^ n) ^ N := by
    have := wd_sub (n := n) (t := t) (t' := t') (List.replicate N false) t s'
    rwa [Ar.rep_bot, List.length_replicate] at this
  have z2 : 0 < t' - ζ := by rw [z1]; exact div_pos (by linarith) (by positivity)
  have z2' : 0 < ζ' - t := by rw [z1']; exact div_pos (by linarith) (by positivity)
  have z3 : t' - ζ < ρ₀ := by rw [z1]; exact (div_le_div_of_nonneg_right (by linarith [hs.1])
      (by positivity)).trans_lt hN
  have z3' : ζ' - t < ρ₀ := by rw [z1']; exact (div_le_div_of_nonneg_right (by linarith [hs'.2])
      (by positivity)).trans_lt hN
  -- the points of the first kind are near the ends of the gaps
  have near : ∀ d : List Bool, wd n t t' d (br n t t' false ζ) < wd n t t' d u ∧ wd n t t' d u <
      wd n t t' d (br n t t' false ζ) + ρ₀ := fun d => by
    have h7 : br n t t' false ζ < u := by rw [← hbT]; exact br_lt _ (by linarith)
    refine ⟨wd_lt d h7, ?_⟩
    have h8 := wd_sub (n := n) (t := t) (t' := t') d (br n t t' false ζ) u
    have h9 : u - br n t t' false ζ = (t' - ζ) / 2 ^ n := by rw [← hbT, br_sub]
    have h10 : (t' - ζ) / 2 ^ n ≤ t' - ζ := div_le_self z2.le hB1.le
    have h11 : (u - br n t t' false ζ) / (2 ^ n) ^ d.length ≤ u - br n t t' false ζ :=
        div_le_self (by linarith) (one_le_pow₀ hB1.le)
    linarith
  have near' : ∀ d : List Bool, wd n t t' d v < wd n t t' d (br n t t' true ζ') ∧ wd n t t' d (br
      n t t' true ζ') < wd n t t' d v + ρ₀ := fun d => by
    have h7 : v < br n t t' true ζ' := by rw [← hbB]; exact br_lt _ (by linarith)
    refine ⟨wd_lt d h7, ?_⟩
    have h8 := wd_sub (n := n) (t := t) (t' := t') d v (br n t t' true ζ')
    have h9 : br n t t' true ζ' - v = (ζ' - t) / 2 ^ n := by rw [← hbB, br_sub]
    have h10 : (ζ' - t) / 2 ^ n ≤ ζ' - t := div_le_self z2'.le hB1.le
    have h11 : (br n t t' true ζ' - v) / (2 ^ n) ^ d.length ≤ br n t t' true ζ' - v :=
        div_le_self (by linarith) (one_le_pow₀ hB1.le)
    linarith
  have s1 := near q; have s1' := near' q
  rw [← es] at s1; rw [← es'] at s1'
  have huv : ∀ d : List Bool, wd n t t' d u < wd n t t' d v := fun d => wd_lt d e2
  have haa : a < a' := huv q
  have sa : s < a := s1.1
  have sa' : a < s' := haa.trans s1'.1
  -- `t < s`, `s' < t'`
  have k3 : t < s := by linarith [h5, s1.2]
  have k3' : s' < t' := by
    have h7 := (Ar.tt' (n := n) (A.wd_ioo q m1)).2; linarith [s1'.2]
  -- the points of the second kind
  have up1 : s' < br n t t' true s := by
    have h7 := br_sub (n := n) (t := t) (t' := t') true s a
    have h8 : (a - s) / 2 ^ n ≤ a - s := div_le_self (by linarith) hB1.le
    linarith [s1.2, s1'.2]
  have dn1 : br n t t' false s' < s := by
    have h7 := br_sub (n := n) (t := t) (t' := t') false a' s'
    have h8 : (s' - a') / 2 ^ n ≤ s' - a' := div_le_self (by linarith [s1'.1]) hB1.le
    linarith [s1.2, s1'.2]
  -- the proper suffixes
  have pr : ∀ d : List Bool, d <:+ q → d.length < q.length → (wd n t t' d (br n t t' true ζ')
      < s ∧ wd n t t' d (br n t t' false ζ) < s) ∨ s' < wd n t t' d (br n t t' false ζ)
      ∧ s' < wd n t t' d (br n t t' true ζ') := fun d hd hl => by
    have n1 := near d; have n2 := near' d; have n3 := huv d
    rcases h1 d hd hl with h7 | h7
    · left; constructor <;> linarith [s1.2]
    · right; constructor <;> linarith [s1'.2]
  have hsI : s ∈ Ioo t t' := ⟨k3, k1⟩
  have hsI' : s' ∈ Ioo t t' := ⟨k2, k3'⟩
  have hζO := A.wd_ioo (List.replicate N true) hsI
  have hζO' := A.wd_ioo (List.replicate N false) hsI'
  have full : ∀ d : List Bool, d <:+ q → ¬ d.length < q.length → d = q := fun d hd h =>
      hd.eq_of_length (le_antisymm hd.length_le (not_lt.1 h))
  refine ⟨N, s, s', hN0, hsf, hsf', ⟨k3, sa, sa', k3'⟩, by linarith [s1.2], Or.inl ⟨q,
      List.suffix_rfl, es, es'⟩, ?_⟩
  rintro X X' (⟨d, hd, rfl, rfl⟩ | ⟨h, hh, rfl, rfl⟩)
  · have hfalse := Ar.ff' (n := n) hζO
    have htrue := Ar.tt' (n := n) hζO'
    have w1 : br n t t' false ζ ∈ Ioo t t' := ⟨hfalse.1, by linarith [hfalse.2]⟩
    have w2 : br n t t' true ζ' ∈ Ioo t t' := ⟨by linarith [htrue.1], htrue.2⟩
    refine ⟨⟨A.wd_ioo d w1, A.wd_ioo d w2⟩, ?_, ?_⟩
    · by_cases hl : d.length < q.length
      · rcases pr d hd hl with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · exact ⟨fun h => by linarith [h.1], fun h => by linarith [h.1]⟩
        · exact ⟨fun h => by linarith [h.2], fun h => by linarith [h.2]⟩
      · rw [full d hd hl, ← es, ← es']
        exact ⟨fun h => lt_irrefl _ h.1, fun h => lt_irrefl _ h.2⟩
    · rcases d with _ | ⟨b, d⟩
      · refine ⟨false, true, ζ, ζ', Or.inr ⟨N - 1, by omega, by rw [Nat.sub_add_cancel hN0],
          by rw [Nat.sub_add_cancel hN0]⟩, rfl, rfl, ?_, ?_, ?_⟩
        · intro h; linarith
        · intro h; linarith
        · constructor
          · intro h; cases h
          · intro h; exact absurd (h.2 (by linarith)) (by linarith)
      · have hd' : d <:+ q := (List.suffix_cons b d).trans hd
        have hl : d.length < q.length := by have := hd.length_le; rw
                [List.length_cons] at this; omega
        refine ⟨b, b, _, _, Or.inl ⟨d, hd', rfl, rfl⟩, rfl, rfl, ?_⟩
        rcases pr d hd' hl with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · exact ⟨by linarith, by linarith, fun _ => ⟨fun _ => by linarith, fun _ => by linarith⟩,
            fun _ => rfl⟩
        · exact ⟨by linarith, by linarith, fun _ => ⟨fun h => by linarith, fun h => by linarith⟩,
            fun _ => rfl⟩
  · have c1 := Ar.rep_up (n := n) hs h
    have c2 := Ar.rep_down (n := n) hs' h
    refine ⟨⟨A.wd_ioo _ hsI, A.wd_ioo _ hsI'⟩, ⟨fun h => by linarith [h.2], fun h => by linarith
        [h.1]⟩, ?_⟩
    rcases h with _ | h
    · refine ⟨true, false, s, s', Or.inl ⟨q, List.suffix_rfl, es, es'⟩, rfl, rfl, sa.ne, sa'.ne',
        ?_⟩
      constructor
      · intro h; cases h
      · intro h; exact absurd (h.1 sa) (by linarith)
    · have c3 := Ar.rep_up (n := n) hs h
      have c4 := Ar.rep_down (n := n) hs' h
      refine ⟨true, false, _, _, Or.inr ⟨h, by omega, rfl, rfl⟩, rfl, rfl, by linarith,
          by linarith, ?_⟩
      constructor
      · intro h; cases h
      · intro h; exact absurd (h.2 (by linarith)) (by linarith)

end MLC.Fbr
