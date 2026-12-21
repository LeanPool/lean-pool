/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Ternary
public import LeanPool.SparseCirculantTwists.Minimum

/-!
# A logarithmic upper bound for every order

Take the powers of two strictly below n, folding opposite jumps implicitly
in the simple graph. The doubling telescope ends in a possibly nonzero
gap. Two consecutive gaps dominate this last gap once a quarter turn is
reached. If the last jump is a duplicate, truncate the telescope instead.
-/

@[expose] public section

noncomputable section
namespace Twist

/-- The first m powers of two as jumps modulo n. -/
def binaryPrefix (n m : ℕ) : Finset (ZMod n) :=
  (Finset.range m).image fun i => ((2 ^ i : ℕ) : ZMod n)

namespace BinaryBound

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

omit [NeZero n] in
private theorem gap_nonneg (p : ZMod n) (i : ℕ) : 0 ≤ gap p i :=
  sub_nonneg.mpr (Real.cos_le_one _)

private theorem gap_next (p : ZMod n) (i : ℕ) :
    gap p (i + 1) = 2 - 2 * Real.cos (twist p ((2 ^ i : ℕ) : ZMod n)) ^ 2 := by
  have hd (a : ZMod n) : Real.cos (twist p (a + a)) = 2 * Real.cos (twist p a) ^ 2 - 1 := by
    have hs : Real.sin (twist p (-a)) = -Real.sin (twist p a) := by
      simpa [twist, angle] using (sin_diff p 0 a).symm
    rw [← sub_neg_eq_add, ← cos_diff, Real.cos_sub, cos_neg_jump, hs]
    nlinarith [Real.sin_sq_add_cos_sq (twist p a)]
  unfold gap
  rw [pow_succ, mul_two, Nat.cast_add, hd]
  ring

private theorem telescope {m : ℕ} (p : ZMod n)
    (hlt : ∀ i < m, (2 : ℕ) ^ i < n) (hsep : ∀ a ∈ binaryPrefix n m, -a ∉ binaryPrefix n m) :
    modeSum (binaryPrefix n m) p p =
      gap p m - gap p 0 - ∑ i ∈ Finset.range m, gap p i := by
  let T := binaryPrefix n m
  have hinj : Set.InjOn (fun i : ℕ => ((2 ^ i : ℕ) : ZMod n)) (Finset.range m) := by
    intro i hi j hj h
    have he := congrArg ZMod.val h
    dsimp only at he
    rw [ZMod.val_natCast_of_lt (hlt i (Finset.mem_range.mp hi)),
      ZMod.val_natCast_of_lt (hlt j (Finset.mem_range.mp hj))] at he
    exact (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective he
  have hs : Disjoint T (T.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨b, h, rfl⟩ := Finset.mem_image.mp hb
    exact hsep _ h ha
  have hj : (circulant T).neighborFinset 0 = T ∪ T.image Neg.neg := by
    ext a
    rw [mem_jumps, Finset.mem_union]
    constructor
    · rintro ⟨_, h | h⟩
      · exact Or.inr (Finset.mem_image.mpr ⟨-a, h, neg_neg a⟩)
      · exact Or.inl h
    · have hn (b : ZMod n) (hb : b ∈ T) : b ≠ 0 := by
        intro e
        exact hsep b hb (by rwa [e, neg_zero, ← e])
      rintro (h | h)
      · exact ⟨hn _ h, Or.inr h⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
        exact ⟨neg_ne_zero.mpr (hn _ hb), Or.inl (by rwa [neg_neg])⟩
  change modeSum T p p = _
  rw [modeSum, hj, Finset.sum_union hs, Finset.sum_image neg_injective.injOn]
  simp only [cos_neg_jump, T, binaryPrefix, Finset.sum_image hinj, ← two_mul]
  have hterm (i : ℕ) :
      2 * (Real.cos (twist p ((2 ^ i : ℕ) : ZMod n)) *
        (1 - Real.cos (twist p ((2 ^ i : ℕ) : ZMod n)))) =
        gap p (i + 1) - gap p i - gap p i := by
    rw [gap_next]
    unfold gap
    ring
  rw [Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub]

/-- Fold the frequency to [1,n/2] and stop the doubling at its first quarter turn. -/
private theorem crossing {m : ℕ} (hu : n < 2 ^ (m + 1)) {p : ZMod n} (hp : p ≠ 0) :
    ∃ i < m, Real.cos (twist p ((2 ^ i : ℕ) : ZMod n)) ≤ 0 := by
  have h1 : 0 < p.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero p).mp hp)
  have h2 := p.val_lt
  cases m with
  | zero => norm_num at hu; omega
  | succ r =>
    have aux (q : ZMod n) (hpos : 0 < q.val) (hhalf : 2 * q.val ≤ n) :
        ∃ i < r + 1, Real.cos (twist q ((2 ^ i : ℕ) : ZMod n)) ≤ 0 := by
      have htop : n ≤ 4 * (q.val * 2 ^ r) := by
        have hh := Nat.mul_le_mul_right ((2 : ℕ) ^ r) (show 1 ≤ q.val from hpos)
        rw [one_mul] at hh
        rw [pow_succ, pow_succ] at hu
        omega
      have h : ∃ i : ℕ, n ≤ 4 * (q.val * 2 ^ i) := ⟨r, htop⟩
      have first := Nat.find_spec h
      have hi := Nat.find_min' h htop
      have last : 2 * (q.val * 2 ^ (Nat.find h)) ≤ n := by
        cases he : Nat.find h with
        | zero => simpa using hhalf
        | succ j =>
          have hh := Nat.find_min h (m := j) (by omega)
          rw [pow_succ, ← mul_assoc q.val]
          omega
      refine ⟨Nat.find h, by omega, ?_⟩
      let x := q.val * 2 ^ (Nat.find h)
      have he : q * ((2 ^ Nat.find h : ℕ) : ZMod n) = (x : ZMod n) := by
        simp [x]
      have hlt : x < n := by unfold x; omega
      have hlo : (n : ℝ) ≤ 4 * (x : ℝ) := by exact_mod_cast first
      have hhi : 2 * (x : ℝ) ≤ n := by exact_mod_cast last
      have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
      unfold twist angle
      rw [he, ZMod.val_natCast_of_lt hlt, ← Real.cos_pi_div_two]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      · rw [div_le_iff₀ hn]
        nlinarith only [mul_le_mul_of_nonneg_left hhi Real.pi_pos.le]
      · rw [le_div_iff₀ hn]
        nlinarith only [mul_le_mul_of_nonneg_left hlo Real.pi_pos.le]
    by_cases hhalf : 2 * p.val ≤ n
    · exact aux p h1 hhalf
    · have hv := ZMod.neg_val p
      rw [ite_eq_right hp] at hv
      obtain ⟨i, hi, hcos⟩ := aux (-p) (by omega) (by omega)
      refine ⟨i, hi, ?_⟩
      rw [← cos_neg_jump]
      simpa only [twist, neg_mul, mul_neg] using hcos

/-- Once a cosine is nonpositive, two consecutive gaps sum to at least two. -/
private theorem two_gaps {m : ℕ} (hu : n < 2 ^ (m + 1)) {p : ZMod n} (hp : p ≠ 0) :
    gap p (m + 1) ≤ ∑ j ∈ Finset.range (m + 1), gap p j := by
  obtain ⟨i, hi, hc⟩ := crossing hu hp
  have h : gap p i + gap p (i + 1) ≥ 2 := by
    rw [gap_next]
    unfold gap
    have h₀ := Real.neg_one_le_cos (twist p ((2 ^ i : ℕ) : ZMod n))
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h₀)]
  have hsub : ({i, i + 1} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro j hj
    simp at hj ⊢
    omega
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j _ _ => gap_nonneg p j)
  rw [Finset.sum_insert (by simp), Finset.sum_singleton] at hs
  exact le_trans (sub_le_iff_le_add.mpr
    (by linarith only [Real.neg_one_le_cos (twist p ((2 ^ (m + 1) : ℕ) : ZMod n))] :
      (1 : ℝ) ≤ 2 + Real.cos (twist p ((2 ^ (m + 1) : ℕ) : ZMod n)))) (h.trans hs)

omit [NeZero n] in
private theorem prefix_small {m : ℕ} (hl : 2 ^ m < n)
    {a : ZMod n} (ha : a ∈ binaryPrefix n m) : a ≠ 0 ∧ 2 * a.val ≤ 2 ^ m := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  have hi' := Finset.mem_range.mp hi
  have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show i + 1 ≤ m from hi')
  rw [pow_succ] at h
  have hp : 0 < (2 : ℕ) ^ i := by positivity
  rw [Ne, ← ZMod.val_eq_zero, ZMod.val_natCast_of_lt (show 2 ^ i < n by omega)]
  omega

private theorem prefix_sep {m : ℕ} (hl : 2 ^ m < n)
    (a : ZMod n) (ha : a ∈ binaryPrefix n m) : -a ∉ binaryPrefix n m := by
  intro hn
  obtain ⟨hne, hv⟩ := prefix_small hl ha
  have h := (prefix_small hl hn).2
  rw [ZMod.neg_val, ite_eq_right hne] at h
  omega

private theorem redundant {T : Finset (ZMod n)} {a : ZMod n} (ha : -a ∈ T) (p : ZMod n) :
    modeSum (insert a T) p p = modeSum T p p := by
  have h : (circulant (insert a T)).neighborFinset 0 = (circulant T).neighborFinset 0 := by
    ext x
    simp only [mem_jumps, Finset.mem_insert]
    constructor
    · rintro ⟨hx, (h|h)|(h|h)⟩
      · rw [← neg_eq_iff_eq_neg.mp (show - x = a from h)] at ha
        exact ⟨hx, Or.inr ha⟩
      · exact ⟨hx, Or.inl h⟩
      · exact ⟨hx, Or.inl (h.symm ▸ ha)⟩
      · exact ⟨hx, Or.inr h⟩
    · tauto
  rw [modeSum, h, modeSum]

/-- The two strict inequalities exclude powers of two, so no jump is antipodal. -/
private theorem inside {m : ℕ} (hl : 2 ^ m < n) (hu : n < 2 ^ (m + 1))
    {p : ZMod n} (hp : p ≠ 0) : modeSum (binaryPrefix n (m + 1)) p p < 0 := by
  let a := ((2 ^ m : ℕ) : ZMod n)
  have hlt (i : ℕ) (hi : i < m + 1) : 2 ^ i < n :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : i ≤ m)) hl
  have hins : binaryPrefix n (m + 1) = insert a (binaryPrefix n m) := by
    rw [binaryPrefix, Finset.range_add_one, Finset.image_insert]
    rfl
  -- If the last jump repeats an earlier pair, its gap already appears in the sum.
  by_cases hc : -a ∈ binaryPrefix n m
  · rw [hins, redundant hc, telescope p (fun i hi => hlt i (by omega)) (prefix_sep hl)]
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hc
    have hg : gap p i = gap p m := by
      rw [gap, he, cos_neg_jump]
      rfl
    have hv := Finset.single_le_sum (f := gap p)
      (fun j _ => gap_nonneg p j) hi
    linarith only [hv, hg, gap_pos hp]
  · have hneq : -a ≠ a := by
      have hval : a.val = 2 ^ m := ZMod.val_natCast_of_lt hl
      have hn : a ≠ 0 := by rw [Ne, ← ZMod.val_eq_zero, hval]; positivity
      intro e
      have hv := congrArg ZMod.val e
      rw [ZMod.neg_val, ite_eq_right hn, hval] at hv
      rw [pow_succ] at hu
      omega
    have hsep (b : ZMod n) (hb : b ∈ binaryPrefix n (m + 1)) :
        -b ∉ binaryPrefix n (m + 1) := by
      rw [hins, Finset.mem_insert] at hb ⊢
      rintro (he|he)
      · rcases hb with rfl|hb
        · exact hneq he
        · exact hc ((neg_eq_iff_eq_neg.mp he) ▸ hb)
      · rcases hb with rfl|hb
        · exact hc he
        · exact prefix_sep hl _ hb he
    rw [telescope p hlt hsep]
    linarith only [gap_pos hp, two_gaps hu hp]

end BinaryBound
/-- A dyadic progression truncated just before the first power reaching n. -/
def binaryJumps (n : ℕ) : Finset (ZMod n) :=
  binaryPrefix n ⌈Real.logb 2 (n : ℝ)⌉₊

section Result

variable {n : ℕ} [NeZero n]

/-- The mode k = p is strictly negative for every nonzero twist, for all n ≥ 2. -/
theorem binary_mode_negative (hn : 2 ≤ n) {p : ZMod n} (hp : p ≠ 0) :
    modeSum (binaryJumps n) p p < 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hl : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n from hn))
  have hu : n ≤ 2 ^ ⌈Real.logb 2 (n : ℝ)⌉₊ := by
    have h := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hn').mp
      (Nat.le_ceil (Real.logb 2 (n : ℝ)))
    rw [Real.rpow_natCast] at h
    exact_mod_cast h
  unfold binaryJumps
  cases he : ⌈Real.logb 2 (n : ℝ)⌉₊ with
  | zero =>
    rw [he] at hu
    norm_num at hu
    omega
  | succ m =>
    rw [he] at hu
    rcases hu.eq_or_lt with e | h
    · subst n
      exact dyadic_mode_negative (m := m + 1) (by omega) hp
    · have lt : (m : ℝ) < Real.logb 2 n := by
        have hceil := Nat.ceil_lt_add_one hl.le
        rw [he, Nat.cast_succ] at hceil
        linarith
      exact BinaryBound.inside (pow_two_lt_of_lt_logb lt) h hp

theorem binary_negative_direction (hn : 2 ≤ n) {p : ZMod n} (hp : p ≠ 0) :
    ∃ x : ZMod n → ℝ, x ≠ 0 ∧ ∑ u, x u = 0 ∧
      form (circulant (binaryJumps n)) (twist p) x < 0 :=
  negative_direction_of_mode (binary_mode_negative hn hp)

/-- Every order has a connected simple circulant with degree at most
twice the ceiling of its base - two logarithm and only unstable nonzero twists. -/
theorem binary_family (hn : 2 ≤ n) :
    (circulant (binaryJumps n)).Connected ∧
    (∀ u, (circulant (binaryJumps n)).degree u ≤ 2 * ⌈Real.logb 2 (n : ℝ)⌉₊) ∧
    ∀ p : ZMod n, p ≠ 0 → ¬ Stable (binaryJumps n) p := by
  constructor
  · let : Fact (1 < n) := ⟨hn⟩
    let : NeZero (1 : ZMod n) := ⟨one_ne_zero⟩
    apply connected_of_one
    have hlog : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n from hn))
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.ceil_pos.mpr hlog), by simp⟩
  constructor
  · intro u
    rw [degree_eq_zero_vertex]
    refine (degree_bound _).trans (Nat.mul_le_mul_left _ ?_)
    unfold binaryJumps binaryPrefix
    exact le_trans Finset.card_image_le (Finset.card_range _).le
  · intro p hp hs
    obtain ⟨x, hx, hz, hneg⟩ := binary_negative_direction hn hp
    exact (not_lt_of_ge hneg.le) (hs x hx hz)

theorem all_order_min_bounds (hn : 2 ≤ n) :
    ⌈Real.logb 2 (n : ℝ)⌉₊ ≤ minNoStableDegree n ∧
    minNoStableDegree n ≤ 2 * ⌈Real.logb 2 (n : ℝ)⌉₊ := by
  obtain ⟨hc, hd, hs⟩ := binary_family hn
  have h : (circulant (binaryJumps n)).degree 0 ∈ noStableDegrees n :=
    ⟨binaryJumps n, hc, rfl, hs⟩
  exact ⟨lower_minNoStableDegree ⟨_, h⟩, (Nat.sInf_le h).trans (hd 0)⟩

end Result

private theorem binary_eventually (y : ℝ) (hy : 2 < y) :
    ∀ᶠ n in Filter.atTop, degreeLogRatio n ≤ y := by
  have ht : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hlarge := ht.eventually (Filter.eventually_ge_atTop (2 / (y - 2)))
  filter_upwards [hlarge, Filter.eventually_ge_atTop (2 : ℕ)] with n h hn
  let : NeZero n := ⟨by omega⟩
  rw [degreeLogRatio, dite_eq_right (NeZero.ne n)]
  have hlog : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n from hn))
  have hu : (minNoStableDegree n : ℝ) ≤ 2 * (⌈Real.logb 2 (n : ℝ)⌉₊ : ℝ) := by
    exact_mod_cast (all_order_min_bounds hn).2
  have hb : 2 ≤ Real.logb 2 (n : ℝ) * (y - 2) :=
    (div_le_iff₀ (by linarith : 0 < y - 2)).mp h
  apply (div_le_iff₀ hlog).mpr
  nlinarith only [hu, hb, Nat.ceil_lt_add_one hlog.le]

/-- The upper limit is controlled along all orders, including primes. -/
theorem limsup_degreeLogRatio :
    Filter.limsup degreeLogRatio Filter.atTop ≤ 2 := by
  have h₀ (n : ℕ) : 0 ≤ degreeLogRatio n := by
    unfold degreeLogRatio
    split
    · exact le_rfl
    · rename_i h
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      exact div_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) hn)
  exact (Filter.limsup_le_iff' (Filter.isCoboundedUnder_le_of_le _ h₀)
    (Filter.isBoundedUnder_of_eventually_le (binary_eventually 3 (by norm_num)))).mpr
    binary_eventually

end Twist
