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

public import LeanPool.SumOfSquares.Toolkit.Inequalities.Lyapunov.Moves

/-!
# Balancing products of power sums

For the weighted power sums `P_j = ∑ᵢ wᵢ xᵢ^j` of variables `xᵢ = X i`, `i ∈ s`, weights
`wᵢ ≥ 0`, `W = ∑ᵢ wᵢ`, from `{xᵢ ≥ 0}`, and a multiset `L` of indices:

* `SoS.Lyapunov.balance_single`: for `j + 2 ∑_{i ∈ L} i = (2|L| + 1) k`,
  `P_j ∏_{i ∈ L} P_i² ≥ P_k^{2|L|+1}`, in degree `j + 2 ∑_{i ∈ L} i`, with `2 - j mod 2`
  hypotheses in each term of the proof, and size `2 V W^{2|L|+1}`, where
  `V = (j - k)² + 2 ∑_{i ∈ L} (i - k)²` (`SoS.Lyapunov.potS`);
* `SoS.Lyapunov.balance_pairs`: for `∑_{i ∈ L} i = |L| k`, `∏_{i ∈ L} P_i² ≥ P_k^{2|L|}`, in
  degree `2 ∑_{i ∈ L} i`, with two hypotheses in each term of the proof, and size `4 V W^{2|L|}`,
  where
  `V = ∑_{i ∈ L} (i - k)²` (`SoS.Lyapunov.potP`).

**Proof.** By induction on the potential `V`. Each move of
`SumOfSquares/Toolkit/Inequalities/Lyapunov/Moves.lean` keeps the sum of the indices and lowers
`V` by at least `2`, with size at most `2` (for pairs, `4`) times the decrease times the power of
`W`. A forward or backward move applies while a paired index is at distance at least `2` from the
unpaired one, a finishing move while both of its neighbours occur, and a pair move while two paired
indices are at distance at least `2`; when none applies, every index is `k`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace Lyapunov

variable {ι : Type*}

/-! ### Balancing with an unpaired index -/

/-- The potential `(j - k)² + 2 ∑_{i ∈ L} (i - k)²`. -/
def potS (k j : ℕ) (L : Multiset ℕ) : ℤ :=
  ((j : ℤ) - k) ^ 2 + 2 * (L.map fun i : ℕ ↦ ((i : ℤ) - k) ^ 2).sum

theorem potS_nonneg (k j : ℕ) (L : Multiset ℕ) : 0 ≤ potS k j L := by
  have : 0 ≤ (L.map fun i : ℕ ↦ ((i : ℤ) - k) ^ 2).sum :=
    Multiset.sum_nonneg fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
      positivity
  unfold potS
  positivity

theorem potS_cons (k j i : ℕ) (L : Multiset ℕ) :
    potS k j (i ::ₘ L) = potS k j L + 2 * ((i : ℤ) - k) ^ 2 := by
  simp only [potS, Multiset.map_cons, Multiset.sum_cons]
  ring

/-- Bounded indices with the mean `a` all equal `a`. -/
theorem eq_of_le_of_sum {L : Multiset ℕ} {a : ℕ} (hle : ∀ i ∈ L, i ≤ a)
    (hs : L.sum = L.card * a) : ∀ i ∈ L, i = a := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons x L ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons, Multiset.mem_cons, forall_eq_or_imp]
      at hle hs ⊢
    have h₁ := Multiset.sum_le_card_nsmul L a hle.2
    rw [smul_eq_mul] at h₁
    have hx : x = a := by nlinarith [hle.1]
    exact ⟨hx, ih hle.2 (by nlinarith)⟩

theorem eq_of_ge_of_sum {L : Multiset ℕ} {a : ℕ} (hge : ∀ i ∈ L, a ≤ i)
    (hs : L.sum = L.card * a) : ∀ i ∈ L, i = a := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons x L ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons, Multiset.mem_cons, forall_eq_or_imp]
      at hge hs ⊢
    have h₁ := Multiset.card_nsmul_le_sum hge.2
    rw [smul_eq_mul] at h₁
    have hx : x = a := by nlinarith [hge.1]
    exact ⟨hx, ih hge.2 (by nlinarith)⟩

/-- When no move applies, the unpaired index and all paired ones equal the mean `k`. -/
theorem single_terminal {k j : ℕ} {L : Multiset ℕ}
    (hsum : j + 2 * L.sum = (2 * L.card + 1) * k) (hF : ∀ i ∈ L, i < j + 2)
    (hB : ∀ i ∈ L, j < i + 2) (hFin : (∃ u ∈ L, u + 1 = j) → j + 1 ∉ L) :
    j = k ∧ ∀ i ∈ L, i = k := by
  by_cases hv : j + 1 ∈ L
  · -- every index is `j` or `j + 1`
    have hge : ∀ i ∈ L, j ≤ i := fun i hi ↦ by
      by_contra h
      exact hFin ⟨i, hi, by have := hB i hi; omega⟩ hv
    have hle : ∀ i ∈ L, i ≤ j + 1 := fun i hi ↦ by have := hF i hi; omega
    have h₁ := Multiset.card_nsmul_le_sum hge
    have h₂ := Multiset.sum_le_card_nsmul L (j + 1) hle
    rw [smul_eq_mul] at h₁ h₂
    have hk₁ : j ≤ k := by nlinarith
    have hk₂ : k ≤ j := by nlinarith
    have hjk : j = k := le_antisymm hk₁ hk₂
    subst hjk
    exact ⟨rfl, eq_of_ge_of_sum hge (by nlinarith)⟩
  · -- every index is `j - 1` or `j`
    have hle : ∀ i ∈ L, i ≤ j := fun i hi ↦ by
      have := hF i hi
      by_contra h
      exact hv (by rwa [show i = j + 1 by omega] at hi)
    have h₁ := Multiset.sum_le_card_nsmul L j hle
    have h₂ : L.card * j ≤ L.sum + L.card := by
      have := Multiset.card_nsmul_le_sum (s := L.map (· + 1)) (a := j) (by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hx
        have := hB i hi
        omega)
      simpa [Multiset.sum_map_add] using this
    rw [smul_eq_mul] at h₁
    have hk₁ : k ≤ j := by nlinarith
    have hk₂ : j ≤ k := by nlinarith
    have hjk : j = k := le_antisymm hk₂ hk₁
    subst hjk
    exact ⟨rfl, eq_of_le_of_sum hle (by nlinarith)⟩

/-- The end of the balancing: `P_k ∏_{i ∈ L} P_i² = P_k^{2|L|+1}` when every `i = k`. -/
theorem single_done (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {k : ℕ}
    {L : Multiset ℕ} (hL : ∀ i ∈ L, i = k) :
    Derives (sys s) (k + 2 * L.sum) (2 - k % 2)
      (2 * (potS k k L : ℝ) * (∑ i ∈ s, w i) ^ (2 * L.card + 1))
      (powerSum s w k * sqProd s w L - powerSum s w k ^ (2 * L.card + 1)) := by
  have e : powerSum s w k * sqProd s w L - powerSum s w k ^ (2 * L.card + 1) = 0 := by
    rw [Multiset.eq_replicate_of_mem hL, sqProd_replicate, Multiset.card_replicate]
    ring
  rw [e]
  exact Derives.zero _ _ _ (mul_nonneg (mul_nonneg zero_le_two
    (Int.cast_nonneg (potS_nonneg k k L))) (pow_nonneg (sum_nonneg hw) _))

/-- The size bound of a move: `a W³ W^{2|R|} ≤ b W^{2(|R|+1)+1}` for `a ≤ b`. -/
theorem move_size_le {W a b : ℝ} (hW : 0 ≤ W) (hab : a ≤ b) (m e : ℕ) :
    a * W ^ e * W ^ (2 * m) ≤ b * W ^ (2 * m + e) := by
  rw [pow_add, mul_assoc, mul_comm (W ^ (2 * m))]
  exact mul_le_mul_of_nonneg_right hab (by positivity)

/-- The forward move on `(j, (j + 2 + d) ::ₘ R)`. -/
theorem move_forward (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (k j d : ℕ)
    (R : Multiset ℕ) :
    potS k (j + 2) ((j + 1 + d) ::ₘ R) + 2 ≤ potS k j ((j + 2 + d) ::ₘ R) ∧
      Derives (sys s) (j + 2 * ((j + 2 + d) ::ₘ R).sum) (2 - j % 2)
        (2 * ((potS k j ((j + 2 + d) ::ₘ R) : ℝ) - potS k (j + 2) ((j + 1 + d) ::ₘ R)) *
          (∑ i ∈ s, w i) ^ (2 * ((j + 2 + d) ::ₘ R).card + 1))
        (powerSum s w j * sqProd s w ((j + 2 + d) ::ₘ R) -
          powerSum s w (j + 2) * sqProd s w ((j + 1 + d) ::ₘ R)) := by
  have hpot : potS k j ((j + 2 + d) ::ₘ R) - potS k (j + 2) ((j + 1 + d) ::ₘ R) = 4 * d + 2 := by
    rw [potS_cons, potS_cons]
    unfold potS
    push_cast
    ring
  have hpotR := congrArg (Int.cast : ℤ → ℝ) hpot
  push_cast at hpotR
  refine ⟨by omega, ?_⟩
  have h := (derives_forward s hw j d).mul (derives_sqProd s hw R)
  rw [Multiset.sum_cons, Multiset.card_cons, hpotR]
  refine ((h.mono (le_of_eq (by ring)) ?_).mono_width (by omega)).congr ?_
  · exact (move_size_le (b := 2 * (4 * (d : ℝ) + 2)) (sum_nonneg hw) (by nlinarith) _ 3).trans
      (le_of_eq (by ring))
  · rw [sqProd_cons, sqProd_cons]
    ring

/-- The backward move on `(i + 2 + d, i ::ₘ R)`. -/
theorem move_backward (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (k i d : ℕ)
    (R : Multiset ℕ) :
    potS k (i + d) ((i + 1) ::ₘ R) + 2 ≤ potS k (i + 2 + d) (i ::ₘ R) ∧
      Derives (sys s) (i + 2 + d + 2 * (i ::ₘ R).sum) (2 - (i + 2 + d) % 2)
        (2 * ((potS k (i + 2 + d) (i ::ₘ R) : ℝ) - potS k (i + d) ((i + 1) ::ₘ R)) *
          (∑ i ∈ s, w i) ^ (2 * (i ::ₘ R).card + 1))
        (powerSum s w (i + 2 + d) * sqProd s w (i ::ₘ R) -
          powerSum s w (i + d) * sqProd s w ((i + 1) ::ₘ R)) := by
  have hpot : potS k (i + 2 + d) (i ::ₘ R) - potS k (i + d) ((i + 1) ::ₘ R) = 4 * d + 2 := by
    rw [potS_cons, potS_cons]
    unfold potS
    push_cast
    ring
  have hpotR := congrArg (Int.cast : ℤ → ℝ) hpot
  push_cast at hpotR
  refine ⟨by omega, ?_⟩
  have h := (derives_backward s hw i d).mul (derives_sqProd s hw R)
  rw [Multiset.sum_cons, Multiset.card_cons, hpotR]
  refine ((h.mono (le_of_eq (by ring)) ?_).mono_width (by omega)).congr ?_
  · exact (move_size_le (b := 2 * (4 * (d : ℝ) + 2)) (sum_nonneg hw) (by nlinarith) _ 3).trans
      (le_of_eq (by ring))
  · rw [sqProd_cons, sqProd_cons]
    ring

/-- The finishing move on `(n + 1, n ::ₘ (n + 2) ::ₘ R)`. -/
theorem move_finish (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (k n : ℕ)
    (R : Multiset ℕ) :
    potS k (n + 1) ((n + 1) ::ₘ (n + 1) ::ₘ R) + 2 ≤ potS k (n + 1) (n ::ₘ (n + 2) ::ₘ R) ∧
      Derives (sys s) (n + 1 + 2 * (n ::ₘ (n + 2) ::ₘ R).sum) (2 - (n + 1) % 2)
        (2 * ((potS k (n + 1) (n ::ₘ (n + 2) ::ₘ R) : ℝ) -
            potS k (n + 1) ((n + 1) ::ₘ (n + 1) ::ₘ R)) *
          (∑ i ∈ s, w i) ^ (2 * (n ::ₘ (n + 2) ::ₘ R).card + 1))
        (powerSum s w (n + 1) * sqProd s w (n ::ₘ (n + 2) ::ₘ R) -
          powerSum s w (n + 1) * sqProd s w ((n + 1) ::ₘ (n + 1) ::ₘ R)) := by
  have hpot : potS k (n + 1) (n ::ₘ (n + 2) ::ₘ R) -
      potS k (n + 1) ((n + 1) ::ₘ (n + 1) ::ₘ R) = 4 := by
    rw [potS_cons, potS_cons, potS_cons, potS_cons]
    push_cast
    ring
  have hpotR := congrArg (Int.cast : ℤ → ℝ) hpot
  push_cast at hpotR
  refine ⟨by omega, ?_⟩
  have h := ((derives_powerSum s hw (n + 1)).mul (derives_finish s hw n)).mul
    (derives_sqProd s hw R)
  rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.card_cons, hpotR]
  refine ((h.mono (le_of_eq (by ring)) (le_of_eq (by ring))).mono_width (by omega)).congr ?_
  rw [sqProd_cons, sqProd_cons, sqProd_cons, sqProd_cons]
  ring

/-- One move of the balancing with an unpaired index, or its end. -/
theorem single_step (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {k j : ℕ}
    {L : Multiset ℕ} (hsum : j + 2 * L.sum = (2 * L.card + 1) * k) :
    (j = k ∧ ∀ i ∈ L, i = k) ∨ ∃ j' L', L'.card = L.card ∧ j' % 2 = j % 2 ∧
      j' + 2 * L'.sum = j + 2 * L.sum ∧ potS k j' L' + 2 ≤ potS k j L ∧
      Derives (sys s) (j + 2 * L.sum) (2 - j % 2)
        (2 * ((potS k j L : ℝ) - potS k j' L') * (∑ i ∈ s, w i) ^ (2 * L.card + 1))
        (powerSum s w j * sqProd s w L - powerSum s w j' * sqProd s w L') := by
  by_cases hF : ∃ i ∈ L, j + 2 ≤ i
  · obtain ⟨i, hi, hji⟩ := hF
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
    obtain ⟨hpot, h⟩ := move_forward s hw k j d R
    exact Or.inr ⟨j + 2, (j + 1 + d) ::ₘ R, by simp, by omega, by simp; omega, hpot, h⟩
  by_cases hB : ∃ i ∈ L, i + 2 ≤ j
  · obtain ⟨i, hi, hij⟩ := hB
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    obtain ⟨hpot, h⟩ := move_backward s hw k i d R
    exact Or.inr ⟨i + d, (i + 1) ::ₘ R, by simp, by omega, by simp; omega, hpot, h⟩
  by_cases hFin : (∃ u ∈ L, u + 1 = j) ∧ j + 1 ∈ L
  · obtain ⟨⟨n, hn, rfl⟩, hv⟩ := hFin
    obtain ⟨R₁, rfl⟩ := Multiset.exists_cons_of_mem hn
    have hv' : n + 2 ∈ R₁ := (Multiset.mem_cons.1 hv).resolve_left (by omega)
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hv'
    obtain ⟨hpot, h⟩ := move_finish s hw k n R
    exact Or.inr ⟨n + 1, (n + 1) ::ₘ (n + 1) ::ₘ R, by simp, rfl, by simp; omega, hpot, h⟩
  push Not at hF hB hFin
  exact Or.inl (single_terminal hsum hF hB hFin)

/-- **Balancing with an unpaired index**: for `j + 2 ∑_{i ∈ L} i = (2|L| + 1) k`,
`P_j ∏_{i ∈ L} P_i² - P_k^{2|L|+1} ≥ 0`, in degree `j + 2 ∑_{i ∈ L} i`, with `2 - j mod 2`
hypotheses in each term of the proof, and size `2 V W^{2|L|+1}`,
`V = (j - k)² + 2 ∑_{i ∈ L} (i - k)²`. -/
theorem balance_single (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (k : ℕ) :
    ∀ (N j : ℕ) (L : Multiset ℕ), potS k j L ≤ N → j + 2 * L.sum = (2 * L.card + 1) * k →
      Derives (sys s) (j + 2 * L.sum) (2 - j % 2)
        (2 * (potS k j L : ℝ) * (∑ i ∈ s, w i) ^ (2 * L.card + 1))
        (powerSum s w j * sqProd s w L - powerSum s w k ^ (2 * L.card + 1)) := by
  intro N
  induction N with
  | zero =>
    intro j L hN hsum
    rcases single_step s hw hsum with ⟨rfl, hL⟩ | ⟨j', L', -, -, -, hpot, -⟩
    · exact single_done s hw hL
    · have := potS_nonneg k j' L'
      omega
  | succ N ih =>
    intro j L hN hsum
    rcases single_step s hw hsum with ⟨rfl, hL⟩ | ⟨j', L', hc, hp, hs, hpot, hmove⟩
    · exact single_done s hw hL
    · have h := ih j' L' (by omega) (by rw [hs, hc]; exact hsum)
      rw [hs, hp, hc] at h
      refine ((hmove.add h).mono_size (le_of_eq (by ring))).congr (by ring)

/-! ### Balancing pairs -/

/-- The potential `∑_{i ∈ L} (i - k)²`. -/
def potP (k : ℕ) (L : Multiset ℕ) : ℤ := (L.map fun i : ℕ ↦ ((i : ℤ) - k) ^ 2).sum

theorem potP_nonneg (k : ℕ) (L : Multiset ℕ) : 0 ≤ potP k L :=
  Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    positivity

theorem potP_cons (k i : ℕ) (L : Multiset ℕ) :
    potP k (i ::ₘ L) = ((i : ℤ) - k) ^ 2 + potP k L := by
  simp [potP]

/-- The pair move on `u ::ₘ (u + 2 + d) ::ₘ R`. -/
theorem move_pair (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (k u d : ℕ)
    (R : Multiset ℕ) :
    potP k ((u + 1) ::ₘ (u + 1 + d) ::ₘ R) + 2 ≤ potP k (u ::ₘ (u + 2 + d) ::ₘ R) ∧
      Derives (sys s) (2 * (u ::ₘ (u + 2 + d) ::ₘ R).sum) 2
        (4 * ((potP k (u ::ₘ (u + 2 + d) ::ₘ R) : ℝ) - potP k ((u + 1) ::ₘ (u + 1 + d) ::ₘ R)) *
          (∑ i ∈ s, w i) ^ (2 * (u ::ₘ (u + 2 + d) ::ₘ R).card))
        (sqProd s w (u ::ₘ (u + 2 + d) ::ₘ R) - sqProd s w ((u + 1) ::ₘ (u + 1 + d) ::ₘ R)) := by
  have hpot : potP k (u ::ₘ (u + 2 + d) ::ₘ R) - potP k ((u + 1) ::ₘ (u + 1 + d) ::ₘ R) =
      2 * d + 2 := by
    rw [potP_cons, potP_cons, potP_cons, potP_cons]
    push_cast
    ring
  have hpotR := congrArg (Int.cast : ℤ → ℝ) hpot
  push_cast at hpotR
  refine ⟨by omega, ?_⟩
  have h := (derives_pair s hw u d).mul (derives_sqProd s hw R)
  rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.card_cons, hpotR]
  refine ((h.mono (le_of_eq (by ring)) ?_).mono_width (by omega)).congr ?_
  · exact (move_size_le (b := 4 * (2 * (d : ℝ) + 2)) (sum_nonneg hw) (by nlinarith) _ 4).trans
      (le_of_eq (by ring))
  · rw [sqProd_cons, sqProd_cons, sqProd_cons, sqProd_cons]
    ring

/-- One move of the balancing of pairs, or its end. -/
theorem pairs_step (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {k : ℕ}
    {L : Multiset ℕ} (hsum : L.sum = L.card * k) :
    (∀ i ∈ L, i = k) ∨ ∃ L', L'.card = L.card ∧ L'.sum = L.sum ∧ potP k L' + 2 ≤ potP k L ∧
      Derives (sys s) (2 * L.sum) 2
        (4 * ((potP k L : ℝ) - potP k L') * (∑ i ∈ s, w i) ^ (2 * L.card))
        (sqProd s w L - sqProd s w L') := by
  by_cases hL : ∀ i ∈ L, i = k
  · exact Or.inl hL
  have hu : ∃ u ∈ L, u < k := by
    by_contra h
    push Not at h
    exact hL (eq_of_ge_of_sum h hsum)
  have hv : ∃ v ∈ L, k < v := by
    by_contra h
    push Not at h
    exact hL (eq_of_le_of_sum h hsum)
  obtain ⟨u, hu, huk⟩ := hu
  obtain ⟨v, hv, hkv⟩ := hv
  obtain ⟨R₁, rfl⟩ := Multiset.exists_cons_of_mem hu
  have hv' : v ∈ R₁ := (Multiset.mem_cons.1 hv).resolve_left (by omega)
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hv'
  obtain ⟨d, rfl⟩ : ∃ d, v = u + 2 + d := ⟨v - u - 2, by omega⟩
  obtain ⟨hpot, h⟩ := move_pair s hw k u d R
  exact Or.inr ⟨(u + 1) ::ₘ (u + 1 + d) ::ₘ R, by simp, by simp; omega, hpot, h⟩

/-- **Balancing pairs**: for `∑_{i ∈ L} i = |L| k`, `∏_{i ∈ L} P_i² - P_k^{2|L|} ≥ 0`, in degree
`2 ∑_{i ∈ L} i`, with two hypotheses in each term of the proof, and size `4 V W^{2|L|}`,
`V = ∑_{i ∈ L} (i - k)²`. -/
theorem balance_pairs (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (k : ℕ) :
    ∀ (N : ℕ) (L : Multiset ℕ), potP k L ≤ N → L.sum = L.card * k →
      Derives (sys s) (2 * L.sum) 2 (4 * (potP k L : ℝ) * (∑ i ∈ s, w i) ^ (2 * L.card))
        (sqProd s w L - powerSum s w k ^ (2 * L.card)) := by
  have hdone : ∀ L : Multiset ℕ, (∀ i ∈ L, i = k) →
      Derives (sys s) (2 * L.sum) 2 (4 * (potP k L : ℝ) * (∑ i ∈ s, w i) ^ (2 * L.card))
        (sqProd s w L - powerSum s w k ^ (2 * L.card)) := fun L hL ↦ by
    have e : sqProd s w L - powerSum s w k ^ (2 * L.card) = 0 := by
      rw [Multiset.eq_replicate_of_mem hL, sqProd_replicate, Multiset.card_replicate, sub_self]
    rw [e]
    exact Derives.zero _ _ _ (mul_nonneg (mul_nonneg zero_le_four
      (Int.cast_nonneg (potP_nonneg k L))) (pow_nonneg (sum_nonneg hw) _))
  intro N
  induction N with
  | zero =>
    intro L hN hsum
    rcases pairs_step s hw hsum with hL | ⟨L', -, -, hpot, -⟩
    · exact hdone L hL
    · have := potP_nonneg k L'
      omega
  | succ N ih =>
    intro L hN hsum
    rcases pairs_step s hw hsum with hL | ⟨L', hc, hs, hpot, hmove⟩
    · exact hdone L hL
    · have h := ih L' (by omega) (by rw [hs, hc]; exact hsum)
      rw [hs, hc] at h
      refine ((hmove.add h).mono_size (le_of_eq (by ring))).congr (by ring)

end Lyapunov

end SoS
