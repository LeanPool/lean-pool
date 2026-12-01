/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Inequalities.Lyapunov.Balancing

/-!
# Lyapunov's inequality

For variables `xᵢ = X i`, `i ∈ s`, weights `wᵢ ≥ 0`, `W = ∑ᵢ wᵢ`, the weighted power sums
`P_k = ∑ᵢ wᵢ xᵢ^k` (so `P_0 = W`), and `r ≤ q ≤ p`:

* **Lyapunov's inequality** (`SoS.Derives.lyapunov`):
  `{xᵢ ≥ 0} ⊢ P_q^{p-r} ≤ P_p^{q-r} P_r^{p-q}`, in degree `q (p - r)`, with at most two hypotheses
  in each term of the proof, one if `q (p - r)` is odd, and size
  `2 (p - q) (q - r) (p - r) W^{p-r}`. For
  `r = 0` and `q = 1` it is the weighted power mean inequality `(∑ᵢ wᵢ xᵢ)^p ≤ W^{p-1} ∑ᵢ wᵢ xᵢ^p`
  (`SoS.Derives.pow_mean_of_nonneg`).
* **Even endpoints** (`SoS.Derives.lyapunov_of_even`): for even `r` and `p`, the same inequality
  with no hypotheses, `⊢ P_q^{p-r} ≤ P_p^{q-r} P_r^{p-q}`, in the same degree and size.

These counts are optimal when two weights are positive and `r < q < p` (see the Tightness
appendix).

**Proof.** The proof balances products of power sums, keeping the sum of their indices and moving
them towards `q` (`SoS.Lyapunov.balance_single`, `SoS.Lyapunov.balance_pairs` in
`SumOfSquares/Toolkit/Inequalities/Lyapunov/Balancing.lean`), by the moves of
`SumOfSquares/Toolkit/Inequalities/Lyapunov/Moves.lean`. If `p - r` is odd, one index
`j ∈ {r, p}` stays unpaired, `P_p^{q-r} P_r^{p-q} = P_j ∏ P_i²`, and the moves have
`2 - j mod 2` hypotheses in each term of the proof, where `j ≡ q (mod 2)`. If `p - r` is even, all
indices
are paired, after `P_r P_p ≥ P_{(r+p)/2}²` when `q - r` is odd, and the moves have two. The
potential `(j - q)² + 2 ∑ (i - q)²` starts at `(p - q)(q - r)(p - r)` and decreases by at least
`2` with every move, of size at most twice the decrease times `W^{p-r}`. For even `r` and `p`, the
first inequality for `⌊q/2⌋` and `⌈q/2⌉` in the variables `xᵢ²`, where the hypotheses are squares,
and `P_{q-1} P_{q+1} ≥ P_q²` for odd `q` give the second.

## References

* [P. E. Frenkel and P. Horváth, *Minkowski's inequality and sums of squares*][FH14]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace Lyapunov

variable {ι : Type*}

/-! ### Lyapunov's inequality -/

/-- The statement of Lyapunov's inequality for `q = r + a` and `p = r + a + b`. -/
private def Stmt (s : Finset ι) (w : ι → ℝ) (r a b : ℕ) : Prop :=
  Derives (sys s) ((r + a) * (a + b)) (2 - (r + a) * (a + b) % 2)
    (2 * ((b * a * (a + b) : ℕ) : ℝ) * (∑ i ∈ s, w i) ^ (a + b))
    (powerSum s w (r + a + b) ^ a * powerSum s w r ^ b - powerSum s w (r + a) ^ (a + b))

private theorem sum_replicate_add (m n x y : ℕ) :
    (Multiset.replicate m x + Multiset.replicate n y).sum = m * x + n * y := by
  simp [Multiset.sum_replicate]

private theorem card_replicate_add (m n x y : ℕ) :
    (Multiset.replicate m x + Multiset.replicate n y).card = m + n := by
  simp

private theorem potS_replicate_add (k j m n x y : ℕ) :
    potS k j (Multiset.replicate m x + Multiset.replicate n y) =
      ((j : ℤ) - k) ^ 2 + 2 * (m * ((x : ℤ) - k) ^ 2 + n * ((y : ℤ) - k) ^ 2) := by
  simp [potS, Multiset.map_replicate, Multiset.sum_replicate]

private theorem potP_replicate_add (k m n x y : ℕ) :
    potP k (Multiset.replicate m x + Multiset.replicate n y) =
      m * ((x : ℤ) - k) ^ 2 + n * ((y : ℤ) - k) ^ 2 := by
  simp [potP, Multiset.map_replicate, Multiset.sum_replicate]

/-- `(x y) mod 2 = x mod 2` for odd `y`. -/
private theorem mul_mod_two_of_odd {x y : ℕ} (hy : y % 2 = 1) : x * y % 2 = x % 2 := by
  rw [Nat.mul_mod, hy, mul_one, Nat.mod_mod]

/-- `(x y) mod 2 = 0` for even `y`. -/
private theorem mul_mod_two_of_even {x y : ℕ} (hy : y % 2 = 0) : x * y % 2 = 0 := by
  rw [Nat.mul_mod, hy, mul_zero, Nat.zero_mod]

/-- Odd `q - r`, even `p - q`: the unpaired index `p`. -/
private theorem stmt_odd_even (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (r a b : ℕ) :
    Stmt s w r (2 * a + 1) (2 * b) := by
  unfold Stmt
  set L := Multiset.replicate a (r + (2 * a + 1) + 2 * b) + Multiset.replicate b r with hL
  have hsum : r + (2 * a + 1) + 2 * b + 2 * L.sum = (2 * L.card + 1) * (r + (2 * a + 1)) := by
    rw [hL, sum_replicate_add, card_replicate_add]
    ring
  have h := balance_single s hw (r + (2 * a + 1)) _ _ L (Int.self_le_toNat _) hsum
  have hpot : (potS (r + (2 * a + 1)) (r + (2 * a + 1) + 2 * b) L : ℝ) =
      ((2 * b * (2 * a + 1) * (2 * a + 1 + 2 * b) : ℕ) : ℝ) := by
    rw [hL, potS_replicate_add]
    push_cast
    ring
  rw [hsum, hL, card_replicate_add, ← hL, hpot] at h
  refine (((h.mono_degree (le_of_eq (by ring))).mono_width (le_of_eq ?_)).mono_size
    (le_of_eq (by ring))).congr ?_
  · rw [mul_mod_two_of_odd (by omega)]
    omega
  · rw [hL, sqProd_add, sqProd_replicate, sqProd_replicate]
    ring

/-- Even `q - r`, odd `p - q`: the unpaired index `r`. -/
private theorem stmt_even_odd (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (r a b : ℕ) :
    Stmt s w r (2 * a) (2 * b + 1) := by
  unfold Stmt
  set L := Multiset.replicate a (r + 2 * a + (2 * b + 1)) + Multiset.replicate b r with hL
  have hsum : r + 2 * L.sum = (2 * L.card + 1) * (r + 2 * a) := by
    rw [hL, sum_replicate_add, card_replicate_add]
    ring
  have h := balance_single s hw (r + 2 * a) _ r L (Int.self_le_toNat _) hsum
  have hpot : (potS (r + 2 * a) r L : ℝ) =
      (((2 * b + 1) * (2 * a) * (2 * a + (2 * b + 1)) : ℕ) : ℝ) := by
    rw [hL, potS_replicate_add]
    push_cast
    ring
  rw [hsum, hL, card_replicate_add, ← hL, hpot] at h
  refine (((h.mono_degree (le_of_eq (by ring))).mono_width (le_of_eq ?_)).mono_size
    (le_of_eq (by ring))).congr ?_
  · rw [mul_mod_two_of_odd (by omega)]
    omega
  · rw [hL, sqProd_add, sqProd_replicate, sqProd_replicate]
    ring

/-- Even `q - r` and `p - q`: all indices paired. -/
private theorem stmt_even_even (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (r a b : ℕ) :
    Stmt s w r (2 * a) (2 * b) := by
  unfold Stmt
  set L := Multiset.replicate a (r + 2 * a + 2 * b) + Multiset.replicate b r with hL
  have hsum : L.sum = L.card * (r + 2 * a) := by
    rw [hL, sum_replicate_add, card_replicate_add]
    ring
  have h := balance_pairs s hw (r + 2 * a) _ L (Int.self_le_toNat _) hsum
  have hpot : 4 * (potP (r + 2 * a) L : ℝ) = 2 * ((2 * b * (2 * a) * (2 * a + 2 * b) : ℕ) : ℝ) := by
    rw [hL, potP_replicate_add]
    push_cast
    ring
  rw [hsum, hL, card_replicate_add, ← hL, hpot] at h
  refine (((h.mono_degree (le_of_eq (by ring))).mono_width (le_of_eq ?_)).mono_size
    (le_of_eq (by ring))).congr ?_
  · rw [mul_mod_two_of_even (by omega)]
  · rw [hL, sqProd_add, sqProd_replicate, sqProd_replicate]
    ring

/-- The size of the case of odd `q - r` and `p - q`. -/
private theorem size_odd_odd (r a b : ℕ) :
    2 * ((a + b + 1 : ℕ) : ℝ) ^ 2 + 4 * ((((r + (a + b + 1) : ℕ) : ℤ) - (r + (2 * a + 1) : ℕ)) ^ 2 +
      (a * (((r + (2 * a + 1) + (2 * b + 1) : ℕ) : ℤ) - (r + (2 * a + 1) : ℕ)) ^ 2 +
        b * (((r : ℕ) : ℤ) - (r + (2 * a + 1) : ℕ)) ^ 2) : ℝ) ≤
      2 * (((2 * b + 1) * (2 * a + 1) * (2 * a + 1 + (2 * b + 1)) : ℕ) : ℝ) := by
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) + b + 1)]

/-- Odd `q - r` and `p - q`: first `P_r P_p ≥ P_{(r+p)/2}²`, then all indices paired. -/
private theorem stmt_odd_odd (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (r a b : ℕ) :
    Stmt s w r (2 * a + 1) (2 * b + 1) := by
  unfold Stmt
  set L₀ := Multiset.replicate a (r + (2 * a + 1) + (2 * b + 1)) + Multiset.replicate b r with hL₀
  have hstep := (derives_endpoints s hw (a + b + 1) r).mul (derives_sqProd s hw L₀)
  have hsum : ((r + (a + b + 1)) ::ₘ L₀).sum =
      ((r + (a + b + 1)) ::ₘ L₀).card * (r + (2 * a + 1)) := by
    rw [Multiset.sum_cons, Multiset.card_cons, hL₀, sum_replicate_add, card_replicate_add]
    ring
  have h := balance_pairs s hw (r + (2 * a + 1)) _ _ (Int.self_le_toNat _) hsum
  rw [Multiset.card_cons, potP_cons, hL₀, card_replicate_add, potP_replicate_add, ← hL₀] at h
  rw [hL₀, card_replicate_add, ← hL₀] at hstep
  have hstep' := hstep.mono_degree (k' := 2 * ((r + (a + b + 1)) ::ₘ L₀).sum) (le_of_eq (by
    rw [Multiset.sum_cons]; ring))
  refine ((((hstep'.add h).mono_degree (le_of_eq ?_)).mono_width (le_of_eq ?_)).mono_size
    ?_).congr ?_
  · rw [hsum, Multiset.card_cons, hL₀, card_replicate_add]
    ring
  · rw [mul_mod_two_of_even (by omega)]
  · have hW := pow_nonneg (sum_nonneg hw) (2 * a + 1 + (2 * b + 1))
    have := mul_le_mul_of_nonneg_right (size_odd_odd r a b) hW
    refine le_of_eq_of_le ?_ this
    push_cast
    ring
  · rw [show r + 2 * (a + b + 1) = r + (2 * a + 1) + (2 * b + 1) by omega, sqProd_cons, hL₀,
      sqProd_add, sqProd_replicate, sqProd_replicate]
    ring

/-- Lyapunov's inequality for `q = r + a` and `p = r + a + b`. -/
private theorem stmt (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (r a b : ℕ) :
    Stmt s w r a b := by
  rcases Nat.even_or_odd' a with ⟨a, rfl | rfl⟩ <;> rcases Nat.even_or_odd' b with ⟨b, rfl | rfl⟩
  · exact stmt_even_even s hw r a b
  · exact stmt_even_odd s hw r a b
  · exact stmt_odd_even s hw r a b
  · exact stmt_odd_odd s hw r a b

/-! ### Even endpoint exponents -/

private theorem aeval_sq_powerSum (s : Finset ι) (w : ι → ℝ) (j : ℕ) :
    aeval (fun i ↦ (X i ^ 2 : MvPolynomial ι ℝ)) (powerSum s w j) = powerSum s w (2 * j) := by
  simp [powerSum, ← pow_mul]

/-- Substituting `xᵢ²` for `xᵢ` turns a proof from `{xᵢ ≥ 0}` into one with no hypotheses in any
of its terms, of twice the degree and the same size. -/
private theorem derives_sq_subst (s : Finset ι) {k q : ℕ} {Z : ℝ} {g : MvPolynomial ι ℝ}
    (h : Derives (sys s) k q Z g) :
    Derives (sys s) (2 * k) 0 Z (aeval (fun i ↦ (X i ^ 2 : MvPolynomial ι ℝ)) g) := by
  have := h.apply (A := sys s) (fun i ↦ X i ^ 2) (e := 2) (L := 1) (c := 1) (d := 0) (q' := 0)
    (fun i ↦ (totalDegree_X_pow i 2).le) le_rfl (fun i ↦ by simp) le_rfl ?_ ?_
  · simpa [mul_comm] using this
  · rintro b ⟨i, -, rfl⟩
    rw [aeval_X]
    exact Derives.of_isSumSq _ (IsSumSq.sq _) (by simp) (by simp)
  · intro b hb
    simp [sys, System.ineqs] at hb

private theorem mod_two_mul_mod_two_le (x y : ℕ) : x % 2 * (y % 2) ≤ 1 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one y with h' | h' <;> simp [h, h']

/-- Even endpoints, even `q`: the square of the inequality for half the indices. -/
private theorem stmt_sq_even (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (r a b : ℕ) :
    Derives (sys s) ((2 * r + 2 * a) * (2 * a + 2 * b)) 0
      (2 * ((2 * b * (2 * a) * (2 * a + 2 * b) : ℕ) : ℝ) * (∑ i ∈ s, w i) ^ (2 * a + 2 * b))
      (powerSum s w (2 * r + 2 * a + 2 * b) ^ (2 * a) * powerSum s w (2 * r) ^ (2 * b) -
        powerSum s w (2 * r + 2 * a) ^ (2 * a + 2 * b)) := by
  have h₁ : Stmt s w r a b := stmt s hw r a b
  have hA := ((derives_powerSum s hw (r + a + b)).pow a).mul ((derives_powerSum s hw r).pow b)
  have hB := (derives_powerSum s hw (r + a)).pow (a + b)
  have := mod_two_mul_mod_two_le a (r + a + b)
  have := mod_two_mul_mod_two_le b r
  have := mod_two_mul_mod_two_le (a + b) (r + a)
  have hAB := ((hA.mono_degree (k' := (r + a) * (a + b)) (le_of_eq (by ring))).mono_width
    (q' := 2) (by omega)).add ((hB.mono_degree (le_of_eq (by ring))).mono_width (q' := 2)
    (by omega))
  have h := derives_sq_subst s (h₁.mul hAB)
  refine (h.mono (le_of_eq (by ring)) ?_).congr ?_
  · have hW := pow_nonneg (sum_nonneg hw) (2 * a + 2 * b)
    have hX : 0 ≤ (a : ℝ) * b * (a + b) * (∑ i ∈ s, w i) ^ (2 * a + 2 * b) := by positivity
    rw [show 2 * ((b * a * (a + b) : ℕ) : ℝ) * (∑ i ∈ s, w i) ^ (a + b) *
        ((∑ i ∈ s, w i) ^ a * (∑ i ∈ s, w i) ^ b + (∑ i ∈ s, w i) ^ (a + b)) =
        4 * ((a : ℝ) * b * (a + b) * (∑ i ∈ s, w i) ^ (2 * a + 2 * b)) by push_cast; ring]
    rw [show 2 * ((2 * b * (2 * a) * (2 * a + 2 * b) : ℕ) : ℝ) * (∑ i ∈ s, w i) ^ (2 * a + 2 * b) =
        16 * ((a : ℝ) * b * (a + b) * (∑ i ∈ s, w i) ^ (2 * a + 2 * b)) by push_cast; ring]
    linarith
  · simp only [map_mul, map_sub, map_add, map_pow, aeval_sq_powerSum]
    rw [show 2 * (r + a + b) = 2 * r + 2 * a + 2 * b by ring, show 2 * (r + a) = 2 * r + 2 * a by
      ring]
    ring


/-- The size of the case of even endpoints and odd `q`. -/
private theorem size_sq_odd {W : ℝ} (hW : 0 ≤ W) (a b : ℕ) :
    2 * ((b + 1) * a * (a + (b + 1)) : ℕ) * W ^ (a + (b + 1)) * (W ^ (a + 1) * W ^ b) +
        W ^ (a + (b + 1)) * (2 * (b * (a + 1) * (a + 1 + b) : ℕ) * W ^ (a + 1 + b)) +
        2 * W ^ (2 * (a + b + 1)) ≤
      2 * ((2 * b + 1) * (2 * a + 1) * (2 * a + 1 + (2 * b + 1)) : ℕ) *
        W ^ (2 * a + 1 + (2 * b + 1)) := by
  have hX := pow_nonneg hW (2 * (a + b + 1))
  have hc : (2 * ((b + 1) * a * (a + b + 1)) + 2 * (b * (a + 1) * (a + b + 1)) + 2 : ℝ) ≤
      2 * ((2 * b + 1) * (2 * a + 1) * (2 * (a + b + 1))) := by
    have ha : (0 : ℝ) ≤ a := a.cast_nonneg
    have hb : (0 : ℝ) ≤ b := b.cast_nonneg
    nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (add_nonneg ha hb)]
  have := mul_le_mul_of_nonneg_right hc hX
  push_cast
  refine le_of_eq_of_le ?_ (this.trans_eq ?_) <;> ring

/-- Even endpoints, odd `q`: the inequalities for `⌊q/2⌋` and `⌈q/2⌉` in the variables `xᵢ²`,
and `P_{q-1} P_{q+1} ≥ P_q²`. -/
private theorem stmt_sq_odd (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (r a b : ℕ) :
    Derives (sys s) ((2 * r + (2 * a + 1)) * (2 * a + 1 + (2 * b + 1))) 0
      (2 * (((2 * b + 1) * (2 * a + 1) * (2 * a + 1 + (2 * b + 1)) : ℕ) : ℝ) *
        (∑ i ∈ s, w i) ^ (2 * a + 1 + (2 * b + 1)))
      (powerSum s w (2 * r + (2 * a + 1) + (2 * b + 1)) ^ (2 * a + 1) *
          powerSum s w (2 * r) ^ (2 * b + 1) -
        powerSum s w (2 * r + (2 * a + 1)) ^ (2 * a + 1 + (2 * b + 1))) := by
  have h₁ : Stmt s w r a (b + 1) := stmt s hw r a (b + 1)
  have h₂ : Stmt s w r (a + 1) b := stmt s hw r (a + 1) b
  unfold Stmt at h₁ h₂
  have hA := ((derives_powerSum s hw (r + (a + 1) + b)).pow (a + 1)).mul
    ((derives_powerSum s hw r).pow b)
  have hB := (derives_powerSum s hw (r + a)).pow (a + (b + 1))
  have := mod_two_mul_mod_two_le (a + 1) (r + (a + 1) + b)
  have := mod_two_mul_mod_two_le b r
  have := mod_two_mul_mod_two_le (a + (b + 1)) (r + a)
  have t₁ := ((h₁.mul hA).mono_degree (k' := (2 * r + 2 * a + 1) * (a + b + 1))
    (le_of_eq (by ring))).mono_width (q' := 4) (by omega)
  have t₂ := ((hB.mul h₂).mono_degree (k' := (2 * r + 2 * a + 1) * (a + b + 1))
    (le_of_eq (by ring))).mono_width (q' := 4) (by omega)
  have hy := derives_sq_subst s (t₁.add t₂)
  -- `P_{2u} P_{2u+2} - P_{2u+1}² ≥ 0` for `u = r + a`, raised to the power `a + b + 1`
  have hgap := isSumSq_gap s hw (r + a) 0
  simp only [mul_zero, add_zero] at hgap
  have hpow := isSumSq_pow_sub_pow (IsSumSq.mul_self (powerSum s w (2 * (r + a) + 1))) hgap
    (a + b + 1)
  have hy₁ := (derives_powerSum s hw (2 * (r + a))).mul (derives_powerSum s hw (2 * (r + a) + 2))
  have hx₁ := (derives_powerSum s hw (2 * (r + a) + 1)).mul
    (derives_powerSum s hw (2 * (r + a) + 1))
  have hgeo := Derives.of_isSumSq (sys s) (q := 0) (k := 2 * ((2 * r + 2 * a + 1) * (a + b + 1)))
    hpow
    ((totalDegree_sub_le_of_le (totalDegree_pow_le_of_le (a + b + 1) hy₁.totalDegree_le)
      (totalDegree_pow_le_of_le (a + b + 1) hx₁.totalDegree_le)).trans
      (max_le (le_of_eq (by ring)) (le_of_eq (by ring))))
    ((coeffNorm1_sub_le_of_le (coeffNorm1_pow_le_of_le hy₁.coeffNorm1_le (a + b + 1))
      (coeffNorm1_pow_le_of_le hx₁.coeffNorm1_le (a + b + 1))).trans
      (le_of_eq (show _ = 2 * (∑ i ∈ s, w i) ^ (2 * (a + b + 1)) by ring)))
  refine ((hy.add hgeo).mono (le_of_eq (by ring))
    (size_sq_odd (sum_nonneg hw) a b)).congr ?_
  simp only [map_mul, map_sub, map_add, map_pow, aeval_sq_powerSum]
  rw [show 2 * (r + a + (b + 1)) = 2 * r + (2 * a + 1) + (2 * b + 1) by ring,
    show 2 * (r + (a + 1) + b) = 2 * r + (2 * a + 1) + (2 * b + 1) by ring,
    show 2 * (r + (a + 1)) = 2 * (r + a) + 2 by ring,
    show 2 * (r + a) + 1 = 2 * r + (2 * a + 1) by ring]
  ring

/-- Lyapunov's inequality for `r = 2 r'`, `q = r + a`, `p = r + a + b`, and even `a + b`, with
no hypotheses in each term of the proof. -/
private theorem stmt_even (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (r a b : ℕ)
    (hab : (a + b) % 2 = 0) :
    Derives (sys s) ((2 * r + a) * (a + b)) 0
      (2 * ((b * a * (a + b) : ℕ) : ℝ) * (∑ i ∈ s, w i) ^ (a + b))
      (powerSum s w (2 * r + a + b) ^ a * powerSum s w (2 * r) ^ b -
        powerSum s w (2 * r + a) ^ (a + b)) := by
  rcases Nat.even_or_odd' a with ⟨a, rfl | rfl⟩ <;> rcases Nat.even_or_odd' b with ⟨b, rfl | rfl⟩
  · exact stmt_sq_even s hw r a b
  · omega
  · omega
  · exact stmt_sq_odd s hw r a b


end Lyapunov

namespace Derives

variable {ι : Type*}

/-- **Lyapunov's inequality** `P_q^{p-r} ≤ P_p^{q-r} P_r^{p-q}` for the weighted power sums
`P_k = ∑ᵢ wᵢ xᵢ^k` of variables `xᵢ = X i`, `i ∈ s`, weights `wᵢ ≥ 0`, `W = ∑ᵢ wᵢ`, and
`r ≤ q ≤ p`: from the hypotheses `xᵢ ≥ 0`, in degree `q (p - r)`, with at most two hypotheses in
each term of the proof, one if `q (p - r)` is odd, and size `2 (p - q) (q - r) (p - r) W^{p-r}`.

Extends Lyapunov's inequality for power sums in [FH14, Theorem 5] (equal weights, with up to `n`
hypotheses in each term of the proof): weights `wᵢ ≥ 0`, at most two hypotheses in each term of the
proof, one in odd degree. -/
theorem lyapunov (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {p q r : ℕ} (hrq : r ≤ q)
    (hqp : q ≤ p) :
    Derives (System.ineqs (X '' (s : Set ι))) (q * (p - r)) (2 - q * (p - r) % 2)
      (2 * ((p - q) * (q - r) * (p - r) : ℕ) * (∑ i ∈ s, w i) ^ (p - r))
      ((∑ i ∈ s, C (w i) * X i ^ p) ^ (q - r) * (∑ i ∈ s, C (w i) * X i ^ r) ^ (p - q) -
        (∑ i ∈ s, C (w i) * X i ^ q) ^ (p - r)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hrq
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hqp
  rw [show r + a + b - r = a + b by omega, show r + a - r = a by omega,
    show r + a + b - (r + a) = b by omega]
  exact Lyapunov.stmt s hw r a b

/-- **Lyapunov's inequality for even endpoints** `P_q^{p-r} ≤ P_p^{q-r} P_r^{p-q}`, for even `r`
and `p`, the weighted power sums `P_k = ∑ᵢ wᵢ xᵢ^k` of variables `xᵢ = X i`, `i ∈ s`, weights
`wᵢ ≥ 0`, `W = ∑ᵢ wᵢ`, and `r ≤ q ≤ p`: with no hypotheses, in degree `q (p - r)` and size
`2 (p - q) (q - r) (p - r) W^{p-r}`.

Extends, for even smallest and largest exponents, Lyapunov's inequality for power sums in [FH14,
Theorem 5] (equal weights): weights `wᵢ ≥ 0`, no hypotheses. -/
theorem lyapunov_of_even (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {p q r : ℕ}
    (hrq : r ≤ q) (hqp : q ≤ p) (hr : Even r) (hp : Even p) :
    Derives (∅ : System ι) (q * (p - r)) 0
      (2 * ((p - q) * (q - r) * (p - r) : ℕ) * (∑ i ∈ s, w i) ^ (p - r))
      ((∑ i ∈ s, C (w i) * X i ^ p) ^ (q - r) * (∑ i ∈ s, C (w i) * X i ^ r) ^ (p - q) -
        (∑ i ∈ s, C (w i) * X i ^ q) ^ (p - r)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hrq
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hqp
  obtain ⟨r, rfl⟩ := hr
  have hab : (a + b) % 2 = 0 := by
    obtain ⟨m, hm⟩ := hp
    omega
  rw [show r + r + a + b - (r + r) = a + b by omega, show r + r + a - (r + r) = a by omega,
    show r + r + a + b - (r + r + a) = b by omega, ← two_mul]
  exact (Lyapunov.stmt_even s hw r a b hab).of_width_zero (by simp [System.ineqs])

end Derives

end SoS
