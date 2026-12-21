/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Checks

/-!
# Instability on dyadic circulants

Pairing cosine and sine test directions avoids Fourier orthogonality. The
sum of the two forms reduces to a sum over signed jumps. On dyadic jumps
the doubled angle at one jump is the angle at the next, modulo a turn.
-/

@[expose] public section

noncomputable section
namespace Twist

section Mode

variable {n : ℕ} [NeZero n]

/-- The Hessian multiplier for perturbation frequency k about twist p. -/
def modeSum (T : Finset (ZMod n)) (p k : ZMod n) : ℝ :=
  ∑ a ∈ (circulant T).neighborFinset 0,
    Real.cos (twist p a) * (1 - Real.cos (twist k a))

private theorem jump_sum (T : Finset (ZMod n)) (u : ZMod n) (f : ZMod n → ℝ) :
    (∑ v ∈ (circulant T).neighborFinset u, f (u - v)) =
      ∑ a ∈ (circulant T).neighborFinset 0, f a := by
  refine Finset.sum_bij (fun v _ => u - v) ?_ ?_ ?_ (fun v _ => rfl)
  · intro v hv
    rw [mem_jumps, neg_sub]
    rw [SimpleGraph.mem_neighborFinset, circulant, SimpleGraph.fromRel_adj] at hv
    exact ⟨sub_ne_zero.mpr hv.1, hv.2.symm⟩
  · intro v _ w _ h
    exact sub_right_inj.mp h
  · intro a ha
    rw [mem_jumps] at ha
    refine ⟨u - a, ?_, sub_sub_cancel u a⟩
    rw [SimpleGraph.mem_neighborFinset, circulant, SimpleGraph.fromRel_adj,
      sub_sub_cancel, sub_right_comm, sub_self, zero_sub]
    exact ⟨fun e => ha.1 (by simpa using congrArg (fun z => u - z) e.symm), ha.2.symm⟩

private theorem chord (a b : ℝ) :
    (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      2 * (1 - Real.cos (a - b)) := by
  rw [Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq b

/-- The cosine and sine directions together give n times the mode sum. -/
theorem form_cos_add_form_sin (T : Finset (ZMod n)) (p k : ZMod n) :
    form (circulant T) (twist p) (fun u => Real.cos (twist k u)) +
    form (circulant T) (twist p) (fun u => Real.sin (twist k u)) =
      (n : ℝ) * modeSum T p k := by
  unfold form
  rw [← add_div, ← Finset.sum_add_distrib]
  suffices h : (∑ u, ((∑ v ∈ (circulant T).neighborFinset u,
      Real.cos (twist p u - twist p v) * (Real.cos (twist k u) - Real.cos (twist k v)) ^ 2) +
      ∑ v ∈ (circulant T).neighborFinset u,
      Real.cos (twist p u - twist p v) * (Real.sin (twist k u) - Real.sin (twist k v)) ^ 2)) =
      ∑ _u : ZMod n, 2 * modeSum T p k by
    rw [h, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  apply Finset.sum_congr rfl
  intro u _
  unfold modeSum
  rw [← jump_sum _ u, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [← mul_add, chord, cos_diff, cos_diff]
  ring

/-- A negative mode gives a genuine negative direction orthogonal to constants. -/
theorem negative_direction_of_mode {T : Finset (ZMod n)} {p k : ZMod n}
    (h : modeSum T p k < 0) :
    ∃ x : ZMod n → ℝ, x ≠ 0 ∧ ∑ u, x u = 0 ∧ form (circulant T) (twist p) x < 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hs := (form_cos_add_form_sin T p k).trans_lt (mul_neg_of_pos_of_neg hn h)
  obtain ⟨y, hy⟩ : ∃ y : ZMod n → ℝ, form (circulant T) (twist p) y < 0 := by
    by_contra! hc
    exact (not_lt_of_ge (add_nonneg (hc _) (hc _))) hs
  let c := (∑ v, y v) / (n : ℝ)
  let x := fun u => y u - c
  have hx : form (circulant T) (twist p) x < 0 := by
    simpa only [form, x, sub_sub_sub_cancel_right] using hy
  refine ⟨x, ?_, ?_, hx⟩
  · intro he
    simp [he, form] at hx
  · simp only [x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, c, mul_div_cancel₀ _ hn.ne', sub_self]

end Mode

section Graph

variable {m : ℕ}

private theorem dyadic_val {a : ZMod (2 ^ (m + 1))} (ha : a ∈ dyadic (m + 1)) :
    0 < a.val ∧ a.val ≤ 2 ^ m := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  have h := Finset.mem_range.mp hi
  rw [ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) h)]
  exact ⟨by positivity, Nat.pow_le_pow_right (by decide) (by omega)⟩

private theorem dyadic_jumps (m : ℕ) :
    (circulant (dyadic (m + 1))).neighborFinset 0 =
      dyadic (m + 1) ∪ (dyadic (m + 1)).image Neg.neg := by
  ext a
  rw [mem_jumps, Finset.mem_union]
  have hn (b : ZMod (2 ^ (m + 1))) (hb : b ∈ dyadic (m + 1)) : b ≠ 0 :=
    fun e => (dyadic_val hb).1.ne' ((ZMod.val_eq_zero b).mpr e)
  constructor
  · rintro ⟨_, h | h⟩
    · exact Or.inr (Finset.mem_image.mpr ⟨-a, h, neg_neg a⟩)
    · exact Or.inl h
  · rintro (h | h)
    · exact ⟨hn a h, Or.inr h⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
      exact ⟨neg_ne_zero.mpr (hn _ hb), Or.inl (by rwa [neg_neg])⟩

private theorem dyadic_inter (m : ℕ) :
    dyadic (m + 1) ∩ (dyadic (m + 1)).image Neg.neg = {((2 ^ m : ℕ) : ZMod (2 ^ (m + 1)))} := by
  let a := ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1)))
  have ha : a ∈ dyadic (m + 1) := Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩
  have hva : a.val = 2 ^ m :=
    ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hneg (b : ZMod (2 ^ (m + 1))) (hb : 0 < b.val) :
      (-b).val = 2 ^ m * 2 - b.val := by
    rw [ZMod.neg_val, ite_eq_right (mt (ZMod.val_eq_zero b).mpr hb.ne')]
    exact congrArg (fun t : ℕ => t - b.val) (pow_succ (2 : ℕ) m)
  ext b
  rw [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨hb, hb'⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb'
    have hc' := dyadic_val hc
    have hv := (dyadic_val hb).2
    change - c = a
    apply ZMod.val_injective
    rw [hneg c hc'.1] at hv ⊢
    omega
  · rintro rfl
    refine ⟨ha, Finset.mem_image.mpr ⟨a, ha, ?_⟩⟩
    change - a = a
    apply ZMod.val_injective
    rw [hneg a (dyadic_val ha).1, hva]
    omega

theorem dyadic_degree (hm : 1 ≤ m) (u : ZMod (2 ^ m)) :
    (circulant (dyadic m)).degree u = 2 * m - 1 := by
  cases m with
  | zero => omega
  | succ m =>
    rw [degree_eq_zero_vertex, ← SimpleGraph.card_neighborFinset_eq_degree, dyadic_jumps]
    have h := Finset.card_union_add_card_inter (dyadic (m + 1)) ((dyadic (m + 1)).image Neg.neg)
    rw [dyadic_inter, Finset.card_singleton, Finset.card_image_of_injective _ neg_injective,
      dyadic_card] at h
    omega

theorem dyadic_connected (hm : 1 ≤ m) : (circulant (dyadic m)).Connected := by
  have hn : 1 < (2 : ℕ) ^ m := one_lt_pow₀ (by decide) (by omega)
  let : Fact (1 < (2 : ℕ) ^ m) := ⟨hn⟩
  let : NeZero (1 : ZMod (2 ^ m)) := ⟨one_ne_zero⟩
  apply connected_of_one
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, by simp⟩

end Graph

section Telescope

variable {n : ℕ} [NeZero n]

private def gap (p : ZMod n) (i : ℕ) : ℝ :=
  1 - Real.cos (twist p ((2 ^ i : ℕ) : ZMod n))

private theorem gap_pos {p : ZMod n} (hp : p ≠ 0) : 0 < gap p 0 := by
  obtain ⟨h₁, h₂, _⟩ := nonzero_twist hp
  have hs := Real.sin_pos_of_pos_of_lt_pi (x := twist p 1 / 2) (by linarith) (by linarith)
  have h := Real.cos_two_mul (twist p 1 / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  simp only [gap, pow_zero, Nat.cast_one]
  nlinarith [Real.sin_sq_add_cos_sq (twist p 1 / 2)]

private def term (p a : ZMod n) : ℝ :=
  Real.cos (twist p a) * (1 - Real.cos (twist p a))

private theorem double_term (p : ZMod n) (i : ℕ) :
    2 * term p ((2 ^ i : ℕ) : ZMod n) = gap p (i + 1) - gap p i - gap p i := by
  have hd (a : ZMod n) : Real.cos (twist p (a + a)) = 2 * Real.cos (twist p a) ^ 2 - 1 := by
    have hs : Real.sin (twist p (-a)) = -Real.sin (twist p a) := by
      simpa [twist, angle] using (sin_diff p 0 a).symm
    rw [← sub_neg_eq_add, ← cos_diff, Real.cos_sub, cos_neg_jump, hs]
    nlinarith [Real.sin_sq_add_cos_sq (twist p a)]
  unfold gap term
  rw [pow_succ, mul_two, Nat.cast_add, hd]
  ring

private theorem telescope (p : ZMod n) (m : ℕ) :
    2 * (∑ i ∈ Finset.range m, term p ((2 ^ i : ℕ) : ZMod n)) =
      gap p m - gap p 0 - ∑ i ∈ Finset.range m, gap p i := by
  rw [Finset.mul_sum]
  simp_rw [double_term]
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub]

/-- The r=p Hessian multiplier is strictly negative, including for n=2. -/
theorem dyadic_mode_negative {m : ℕ} (hm : 1 ≤ m) {p : ZMod (2 ^ m)} (hp : p ≠ 0) :
    modeSum (dyadic m) p p < 0 := by
  cases m with
  | zero => omega
  | succ m =>
    let T := dyadic (m + 1)
    have h := Finset.sum_union_inter (s₁ := T) (s₂ := T.image Neg.neg) (f := term p)
    have hsym : (∑ a ∈ T.image Neg.neg, term p a) = ∑ a ∈ T, term p a := by
      rw [Finset.sum_image neg_injective.injOn]
      simp only [term, cos_neg_jump]
    have hsum : (∑ a ∈ T, term p a) = ∑ i ∈ Finset.range (m + 1), term p (↑(2 ^ i : ℕ)) := by
      apply Finset.sum_image
      apply Finset.card_image_iff.mp
      rw [Finset.card_range]
      exact dyadic_card (m + 1)
    rw [hsym, hsum, ← two_mul, telescope, Finset.sum_range_succ] at h
    unfold T at h
    rw [← dyadic_jumps, dyadic_inter, Finset.sum_singleton] at h
    have hlast : gap p (m + 1) = 0 := by
      simp [gap, twist, angle]
    have hnon : 0 ≤ ∑ i ∈ Finset.range m, gap p i :=
      Finset.sum_nonneg fun i _ => sub_nonneg.mpr (Real.cos_le_one _)
    change (∑ a ∈ (circulant (dyadic (m + 1))).neighborFinset 0, term p a) < 0
    linarith only [h, hlast, hnon, double_term p m, gap_pos hp]

end Telescope

theorem dyadic_negative_direction {m : ℕ} (hm : 1 ≤ m)
    {p : ZMod (2 ^ m)} (hp : p ≠ 0) :
    ∃ x : ZMod (2 ^ m) → ℝ, x ≠ 0 ∧ ∑ u, x u = 0 ∧
      form (circulant (dyadic m)) (twist p) x < 0 :=
  negative_direction_of_mode (dyadic_mode_negative hm hp)

theorem dyadic_unstable {m : ℕ} (hm : 1 ≤ m) {p : ZMod (2 ^ m)} (hp : p ≠ 0) :
    ¬ Stable (dyadic m) p := by
  obtain ⟨x, hx, hsum, hneg⟩ := dyadic_negative_direction hm hp
  exact fun hs => (not_lt_of_ge hneg.le) (hs x hx hsum)

/-- The dyadic example, with its degree and connectivity stated explicitly. -/
theorem dyadic_family {m : ℕ} (hm : 1 ≤ m) :
    (circulant (dyadic m)).Connected ∧
    (∀ u, (circulant (dyadic m)).degree u = 2 * m - 1) ∧
    ∀ p : ZMod (2 ^ m), p ≠ 0 → ¬ Stable (dyadic m) p :=
  ⟨dyadic_connected hm, dyadic_degree hm, fun _ hp => dyadic_unstable hm hp⟩

/-- Degrees of connected simple circulants with no stable nonzero twist.
Allowing 0 in T has no effect, since the graph always discards loops. -/
def noStableDegrees (n : ℕ) [NeZero n] : Set ℕ :=
  {d | ∃ T : Finset (ZMod n), (circulant T).Connected ∧
    (circulant T).degree 0 = d ∧ ∀ p, p ≠ 0 → ¬ Stable T p}

/-- Minimum degree in this class, using the natural-number infimum.
The bounds below establish nonemptiness where needed. -/
def minNoStableDegree (n : ℕ) [NeZero n] : ℕ := sInf (noStableDegrees n)

theorem lower_minNoStableDegree {n : ℕ} [NeZero n] (h : (noStableDegrees n).Nonempty) :
    ⌈Real.logb 2 (n : ℝ)⌉₊ ≤ minNoStableDegree n := by
  obtain ⟨T, hc, hd, hs⟩ := Nat.sInf_mem h
  apply Nat.ceil_le.mpr
  unfold minNoStableDegree
  rw [← hd]
  by_contra! hlt
  obtain ⟨p, hp, hstable⟩ := exists_stable_log hc hlt
  exact hs p hp hstable

theorem dyadic_min_bounds {m : ℕ} (hm : 1 ≤ m) :
    ⌈Real.logb 2 (Nat.cast ((2 : ℕ) ^ m) : ℝ)⌉₊ ≤ minNoStableDegree (2 ^ m) ∧
    minNoStableDegree (2 ^ m) ≤ 2 * m - 1 := by
  have h : 2 * m - 1 ∈ noStableDegrees (2 ^ m) :=
    ⟨dyadic m, dyadic_connected hm, dyadic_degree hm 0, fun _ hp => dyadic_unstable hm hp⟩
  exact ⟨lower_minNoStableDegree ⟨_, h⟩, Nat.sInf_le h⟩

theorem dyadic_min_bounds_nat {m : ℕ} (hm : 1 ≤ m) :
    m ≤ minNoStableDegree (2 ^ m) ∧ minNoStableDegree (2 ^ m) ≤ 2 * m - 1 := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, Nat.ceil_natCast] using
    dyadic_min_bounds hm

end Twist
