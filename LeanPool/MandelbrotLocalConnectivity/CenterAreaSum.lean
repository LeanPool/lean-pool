/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CenterArea

/-! # (6.7) of [Jas26b]: the sum over all pieces of all arms -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate UpperHalfPlane ENNReal

namespace MLC.FinOrb

/-- `log 2 / (2 π)`: the internal modulus is `1/2` there -/
noncomputable def s₀ : ℝ := Real.log 2 / (2 * π)

lemma s₀_pos : 0 < s₀ := by
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2); unfold s₀; positivity

lemma s₀_le : s₀ ≤ 1 / 8 := by
  unfold s₀
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.log_two_lt_d9, Real.pi_gt_three]

/-- the middle of the `j`-th piece -/
noncomputable def mid (j : ℕ) : ℝ := s₀ / 2 ^ j / √2

lemma mid_pos (j : ℕ) : 0 < mid j := by have := s₀_pos; unfold mid; positivity

lemma dist_ii {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : dist (ii s) (ii t) = |Real.log (s / t)| := by
  rw [UpperHalfPlane.dist_of_re_eq, ii_im hs, ii_im ht, Real.dist_eq, Real.log_div hs.ne' ht.ne']
  rw [← UpperHalfPlane.coe_re, ← UpperHalfPlane.coe_re, coe_ii hs, coe_ii ht]; simp

lemma dist_mid (j : ℕ) :
    dist (ii (s₀ / 2 ^ j)) (ii (mid j)) ≤ Real.log 2 / 2 ∧
      dist (ii (s₀ / 2 ^ (j + 1))) (ii (mid j)) ≤ Real.log 2 / 2 :=
  by
  have h0 := s₀_pos
  have h2 : (0 : ℝ) < √2 := by positivity
  have h2' : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog : Real.log √2 = Real.log 2 / 2 := Real.log_sqrt (by norm_num)
  constructor
  · rw [dist_ii (by positivity) (mid_pos j)]
    have : s₀ / 2 ^ j / mid j = √2 := by unfold mid; field_simp
    rw [this, hlog, abs_of_pos (by positivity)]
  · rw [dist_ii (by positivity) (mid_pos j)]
    have : s₀ / 2 ^ (j + 1) / mid j = (√2)⁻¹ := by
      unfold mid; rw [pow_succ]; field_simp; nlinarith
    rw [this, Real.log_inv, hlog, abs_neg, abs_of_pos (by positivity)]

/-- the disks lie in the strip `|Re z| < 1/2` -/
lemma re_lt {j : ℕ} {z : ℍ} (hz : dist z (ii (mid j)) < 1) : |z.re| < 1 / 2 :=
  by
  have hm := mid_pos j
  have h1 := UpperHalfPlane.dist_coe_le z (ii (mid j))
  have hmle : mid j ≤ 1 / 8 := by
    unfold mid
    have h2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
    refine
      (div_le_self (by have := s₀_pos; positivity) h2).trans
        ((div_le_self s₀_pos.le (one_le_pow₀ (by norm_num))).trans s₀_le)
  have h2 : Real.exp (dist z (ii (mid j))) ≤ 2.7182818286 :=
    (Real.exp_le_exp.2 hz.le).trans Real.exp_one_lt_d9.le
  rw [ii_im hm, dist_eq_norm] at h1
  have h3 := (abs_re_le_norm ((z : ℂ) - ii (mid j))).trans h1
  rw [sub_re, coe_ii hm] at h3
  simp only [UpperHalfPlane.coe_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, zero_mul,
    sub_zero, mul_zero] at h3
  have h4 : mid j * (Real.exp (dist z (ii (mid j))) - 1) ≤ 1 / 8 * 1.7182818286 :=
    mul_le_mul hmle (by linarith)
      (by have := Real.one_le_exp (dist_nonneg (x := z) (y := ii (mid j))); linarith)
      (by norm_num)
  have h5 : mid j * (Real.exp (dist z (ii (mid j))) - 1) ≤ 1 / 4 := h4.trans (by norm_num)
  refine lt_of_le_of_lt (le_trans ?_ h5) (by norm_num)
  convert h3 using 2

/-- disks of the same parity are disjoint -/
lemma sep {i j : ℕ} (hij : i + 2 ≤ j) {z : ℍ} (h1 : dist z (ii (mid i)) < 1 / 4)
    (h2 : dist z (ii (mid j)) < 1 / 4) : False :=
  by
  have h3 : dist (ii (mid i)) (ii (mid j)) < 1 / 2 := by
    have := dist_triangle_left (ii (mid i)) (ii (mid j)) z; linarith
  rw [dist_ii (mid_pos i) (mid_pos j)] at h3
  have h4 : mid i / mid j = 2 ^ (j - i) :=
    by
    have h0 := s₀_pos
    have h5 : (2 : ℝ) ^ j = 2 ^ (j - i) * 2 ^ i := by rw [← pow_add]; congr 1; omega
    unfold mid; rw [h5]; field_simp
  rw [h4, Real.log_pow] at h3
  have h5 := (le_abs_self _).trans_lt h3
  have h6 : (2 : ℝ) ≤ ((j - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ j - i)
  nlinarith [Real.log_two_gt_d9]

/-- **(6.7)** -/
theorem area_sum (hGB : GaussBonnet) :
    ∃ C : ℝ,
      1 ≤ C ∧
        ∀ (S : Finset ℂ) (n : ℕ),
          S.card = n →
            2 ≤ n →
              ∀ p : ℍ → ℂ,
                Cov ((S : Set ℂ)ᶜ) p →
                  ∀ (B : ℕ → ℂ → ℂ) (M : ℕ → ℍ → ℍ),
                    (∀ i, Hol (up (M i))) →
                      (∀ i, ∀ z : ℍ, p (M i z) = B i (ee z)) →
                        (∀ i, InjOn (B i) (ball 0 1)) →
                          (∀ i < n,
                              ∀ i' < n,
                                i ≠ i' → Disjoint (B i '' ball 0 1) (B i' '' ball 0 1)) →
                            ∀ J : ℕ,
                              ∑ i ∈ Finset.range n,
                                  ∑ j ∈ Finset.range J,
                                    dist (M i (ii (s₀ / 2 ^ j)))
                                        (M i (ii (s₀ / 2 ^ (j + 1)))) ^
                                      2 ≤
                                C * n :=
  by
  refine
    ⟨16 * π * 10 ^ 9, by nlinarith [Real.pi_gt_three],
      fun S n hS hn p hp B M hM hpM hB hdis J => ?_⟩
      -- the covering is injective on the pieces
  have hinj :
    ∀ i < n,
      ∀ i' < n,
        ∀ j j' : ℕ,
          ∀ z z' : ℍ,
            dist z (ii (mid j)) < 1 →
              dist z' (ii (mid j')) < 1 → p (M i z) = p (M i' z') → i = i' ∧ z = z' :=
    by
    intro i hi i' hi' j j' z z' hz hz' h
    rw [hpM, hpM] at h
    have h1 : i = i' := by
      by_contra hne
      exact
        Set.disjoint_left.1 (hdis i hi i' hi' hne) ⟨_, ee_mem z, rfl⟩ ⟨_, ee_mem z', h.symm⟩
    subst h1
    refine ⟨rfl, ?_⟩
    obtain ⟨m, hm⟩ := ee_eq_iff.1 (hB i (ee_mem z) (ee_mem z') h)
    have h2 := abs_lt.1 (re_lt hz); have h3 := abs_lt.1 (re_lt hz')
    have h4 := congrArg Complex.re hm
    simp only [UpperHalfPlane.coe_re, add_re, intCast_re] at h4
    have h5 : (m : ℝ) < 1 := by linarith [h2.1, h2.2, h3.1, h3.2]
    have h6 : (-1 : ℝ) < m := by linarith [h2.1, h2.2, h3.1, h3.2]
    have h7 : m = 0 := by
      have a : m < 1 := by exact_mod_cast h5
      have b : -1 < m := by exact_mod_cast h6
      omega
    rw [h7] at hm; exact UpperHalfPlane.ext (by simpa using hm)
  have hlt : ∀ ζ z : ℍ, z ∈ ball ζ (1 / 4) → dist z ζ < 1 := fun ζ z hz =>
    (mem_ball.1 hz).trans (by norm_num)
  set A : ℕ × ℕ → Set ℍ := fun q => M q.1 '' ball (ii (mid q.2)) (1 / 4) with hA
  have hAm : ∀ q : ℕ × ℕ, q.1 < n → MeasurableSet (A q) := fun q hq =>
    measurableSet_ball.image_of_continuousOn_injOn (hM q.1).upc.continuousOn
      fun z hz z' hz' h =>
      (hinj q.1 hq q.1 hq q.2 q.2 z z' (hlt _ _ hz) (hlt _ _ hz') (by rw [h])).2
        -- one parity
  have hpar :
    ∀ b : ℕ,
      ∑ q ∈ (Finset.range n ×ˢ Finset.range J).filter (fun q => q.2 % 2 = b), volume (A q) ≤
        ENNReal.ofReal (2 * π * (n - 1)) :=
    fun b =>
    by
    have hmemq :
      ∀ q ∈ (Finset.range n ×ˢ Finset.range J).filter (fun q => q.2 % 2 = b),
        q.1 < n ∧ q.2 % 2 = b :=
      fun q hq => by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        exact ⟨hq.1.1, hq.2⟩
    have huniq :
      ∀ q ∈ (Finset.range n ×ˢ Finset.range J).filter (fun q => q.2 % 2 = b),
        ∀ q' ∈ (Finset.range n ×ˢ Finset.range J).filter (fun q => q.2 % 2 = b),
          ∀ x ∈ A q, ∀ x' ∈ A q', p x = p x' → q = q' ∧ x = x' :=
      by
      rintro ⟨i, j⟩ hq ⟨i', j'⟩ hq' _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ h
      obtain ⟨h1, h2⟩ := hmemq _ hq
      obtain ⟨h3, h4⟩ := hmemq _ hq'
      obtain ⟨rfl, rfl⟩ := hinj i h1 i' h3 j j' z z' (hlt _ _ hz) (hlt _ _ hz') h
      refine ⟨?_, rfl⟩
      have : j = j' := by
        by_contra hne
        simp only at h2 h4
        rcases Nat.lt_or_gt_of_ne hne with h5 | h5
        · exact sep (i := j) (j := j') (by omega) hz hz'
        · exact sep (i := j') (j := j) (by omega) hz' hz
      rw [this]
    rw [←
      measure_biUnion_finset
        (fun q hq q' hq' hne =>
          Set.disjoint_left.2 fun x hx hx' => hne (huniq q hq q' hq' x hx x hx' rfl).1)
        fun q hq => hAm q (hmemq q hq).1]
    refine
      le_trans
        (hGB S (by omega) p hp _
          (Finset.measurableSet_biUnion _ fun q hq => hAm q (hmemq q hq).1)
          fun x hx x' hx' h => ?_)
        (by rw [hS])
    simp only [mem_iUnion] at hx hx'
    obtain ⟨q, hq, hx⟩ := hx
    obtain ⟨q', hq', hx'⟩ := hx'
    exact
      (huniq q hq q' hq' x hx x' hx' h).2
        -- each term
  have hterm :
    ∀ q : ℕ × ℕ,
      q.1 < n →
        ENNReal.ofReal
            (dist (M q.1 (ii (s₀ / 2 ^ q.2))) (M q.1 (ii (s₀ / 2 ^ (q.2 + 1)))) ^ 2 /
              (4 * 10 ^ 9)) ≤
          volume (A q) :=
    by
    rintro ⟨i, j⟩ hi
    have hi1 : InjOn (M i) (ball (ii (mid j)) 1) := fun z hz z' hz' h =>
      (hinj i hi i hi j j z z' hz hz' (by rw [h])).2
    have h1 := piece (hM i) hi1 (dist_mid j).1
    have h2 := piece (hM i) hi1 (dist_mid j).2
    set d₁ := dist (M i (ii (s₀ / 2 ^ j))) (M i (ii (mid j)))
    set d₂ := dist (M i (ii (s₀ / 2 ^ (j + 1)))) (M i (ii (mid j)))
    have h3 : dist (M i (ii (s₀ / 2 ^ j))) (M i (ii (s₀ / 2 ^ (j + 1)))) ≤ d₁ + d₂ :=
      dist_triangle_right _ _ _
    have hd1 : 0 ≤ d₁ := dist_nonneg
    have hd2 : 0 ≤ d₂ := dist_nonneg
    have h4 :
      dist (M i (ii (s₀ / 2 ^ j))) (M i (ii (s₀ / 2 ^ (j + 1)))) ^ 2 / (4 * 10 ^ 9) ≤
        max (d₁ ^ 2 / 10 ^ 9) (d₂ ^ 2 / 10 ^ 9) :=
      by
      have h5 := pow_le_pow_left₀ dist_nonneg h3 2
      rcases le_total d₁ d₂ with h | h
      · refine le_max_of_le_right ?_
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
      · refine le_max_of_le_left ?_
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
    refine (ENNReal.ofReal_le_ofReal h4).trans ?_
    rw [ENNReal.ofReal_max]; exact max_le h1 h2
  have htot :
    ∑ q ∈ Finset.range n ×ˢ Finset.range J, volume (A q) ≤ ENNReal.ofReal (4 * π * n) :=
    by
    have h1 :
      ∑ q ∈ Finset.range n ×ˢ Finset.range J, volume (A q) =
        ∑ q ∈ (Finset.range n ×ˢ Finset.range J).filter (fun q => q.2 % 2 = 0),
            volume (A q) +
          ∑ q ∈ (Finset.range n ×ˢ Finset.range J).filter (fun q => q.2 % 2 = 1),
            volume (A q) :=
      by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun q : ℕ × ℕ => q.2 % 2 = 0)]
      congr 2; ext q; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega
    rw [h1]
    refine (add_le_add (hpar 0) (hpar 1)).trans ?_
    have hn1 : (0 : ℝ) ≤ n - 1 :=
      by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos])
  rw [←
    Finset.sum_product' (f := fun i j =>
      dist (M i (ii (s₀ / 2 ^ j))) (M i (ii (s₀ / 2 ^ (j + 1)))) ^ 2)]
  have h1 :
    ENNReal.ofReal
        (∑ q ∈ Finset.range n ×ˢ Finset.range J,
          dist (M q.1 (ii (s₀ / 2 ^ q.2))) (M q.1 (ii (s₀ / 2 ^ (q.2 + 1)))) ^ 2 /
            (4 * 10 ^ 9)) ≤
      ENNReal.ofReal (4 * π * n) :=
    by
    rw [ENNReal.ofReal_sum_of_nonneg fun q _ => by positivity]
    refine (Finset.sum_le_sum fun q hq => hterm q ?_).trans htot
    rw [Finset.mem_product, Finset.mem_range] at hq; exact hq.1
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), ← Finset.sum_div,
    div_le_iff₀ (by norm_num)] at h1
  linarith

end MLC.FinOrb
