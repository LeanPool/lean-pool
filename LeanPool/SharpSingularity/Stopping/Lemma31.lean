/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Stopping.Event
public import LeanPool.SharpSingularity.Stopping.Sum
public import LeanPool.SharpSingularity.Janson.Regular
public import LeanPool.SharpSingularity.Main

/-!
# No small stopping sets

This is Lemma 3.1 of the earlier manuscript. In degree three it gives the `o(1/n)`
version of (4.5) in the cubic paper. See the project entry module for the source mapping.

For `d ≥ 3` there is `δ₀ > 0` such that for every `0 < δ ≤ δ₀`,
`n^(d-2) · P(G_{n,d} has a stopping set S with 3 ≤ |S| ≤ δ n) → 0`.

The pairing-model probability of a small stopping set is bounded by the union bound of
`prob_hasSmallStopping_le` and the summation estimate `sum_stopTerm_le`, giving
`O(n^{-(d-1)})`; conditioning on simplicity costs only the factor
`1 / P(simple) → e^{(d²-1)/4}`.
-/

@[expose] public section


namespace SharpSingularity

open Finset Filter Topology

theorem denseK_eq_stopK (d u : ℕ) : denseK d u = stopK d u := rfl

theorem pairProb_mono {n d : ℕ} {P Q : Equiv.Perm (Fin n × Fin d) → Prop} (h : ∀ σ, P σ → Q σ) :
    pairProb n d P ≤ pairProb n d Q := by
  classical
  unfold pairProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (monotone_filter_right _ fun σ _ => h σ)

theorem pairProb_nonneg' (n d : ℕ) (P : Equiv.Perm (Fin n × Fin d) → Prop) :
    0 ≤ pairProb n d P := by
  classical
  unfold pairProb
  positivity

/-- The size condition `4 k ≤ n d` of the union bound, for `δ ≤ 1 / (4 (d + 2))`. -/
theorem four_denseK_le {d n : ℕ} (hd : 3 ≤ d) (hn : 4 ≤ n) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / (4 * (d + 2))) :
    ∀ u ∈ Icc 3 ((d + 2) * ⌊δ * n⌋₊ / 2), 4 * denseK d u ≤ n * d := by
  intro u hu
  set t := ⌊δ * n⌋₊
  have hu2 : 2 * u ≤ (d + 2) * t := by
    have := (mem_Icc.mp hu).2
    rw [Nat.le_div_iff_mul_le (by norm_num)] at this
    linarith
  have ht : 4 * ((d + 2) * t) ≤ n := by
    have h1 : (t : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
    have h2 : (4 * ((d + 2) * t) : ℝ) ≤ n := by
      have hd2 : (0 : ℝ) < 4 * (d + 2) := by positivity
      calc (4 * ((d + 2) * t) : ℝ) = (4 * (d + 2)) * t := by ring
        _ ≤ (4 * (d + 2)) * (δ * n) := mul_le_mul_of_nonneg_left h1 hd2.le
        _ = (4 * (d + 2) * δ) * n := by ring
        _ ≤ 1 * n := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            rw [le_div_iff₀ hd2] at hδ
            linarith
        _ = n := one_mul _
    exact_mod_cast h2
  have hmax : max (d - 1) ((d - 2) * u / (d + 2)) ≤ (d - 1) + u := by
    refine max_le (Nat.le_add_right _ _) ((Nat.div_le_of_le_mul ?_).trans (Nat.le_add_left _ _))
    exact Nat.mul_le_mul_right u (by omega : d - 2 ≤ d + 2)
  have hnd : n + 4 * (d - 1) ≤ n * d := by
    have : 4 * (d - 1) ≤ n * (d - 1) := Nat.mul_le_mul_right _ hn
    have e : n * d = n + n * (d - 1) := by
      rw [show n * d = n * (1 + (d - 1)) by congr 1; omega, mul_add, mul_one]
    omega
  unfold denseK
  omega

/-- The pairing probability of a small stopping set is `O(n^{-(d-1)})`. -/
theorem pairProb_hasSmallStopping_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ n : ℕ, 4 ≤ n → Even (n * d) →
      pairProb n d (fun σ => HasSmallStopping (pairGraph σ) ⌊δ * n⌋₊) ≤ C / (n : ℝ) ^ (d - 1) := by
  obtain ⟨δ₁, hδ₁, C, hC⟩ := sum_stopTerm_le d hd
  refine ⟨min δ₁ (1 / (4 * (d + 2))), lt_min hδ₁ (by positivity), C, fun δ hδ hδ₀ n hn hN => ?_⟩
  refine (prob_hasSmallStopping_le hd _ hN
    (four_denseK_le hd hn hδ.le (hδ₀.trans (min_le_right _ _)))).trans ?_
  refine le_trans (le_of_eq (sum_congr rfl fun u _ => ?_))
    (hC δ hδ (hδ₀.trans (min_le_left _ _)) n (by omega))
  unfold stopTerm
  rw [denseK_eq_stopK]
  ring

/-- Small stopping sets have vanishing probability after the stated scaling. -/
theorem stoppingSetBound (d : ℕ) (hd : 3 ≤ d) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → StoppingSetBound d δ := by
  obtain ⟨δ₀, hδ₀, C, hC⟩ := pairProb_hasSmallStopping_le d hd
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ => ?_⟩
  unfold StoppingSetBound
  have hS := tendsto_pairProb_simple d (by omega)
  set L := Real.exp (-(((d : ℝ) ^ 2 - 1) / 4))
  have hL : 0 < L := Real.exp_pos _
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) (evenAtTop d) atTop :=
    tendsto_natCast_atTop_atTop.mono_left inf_le_left
  have hg : Tendsto (fun n : ℕ => C / (n : ℝ) / pairProb n d IsSimplePairing) (evenAtTop d)
      (𝓝 (0 / L)) :=
    (tendsto_const_nhds.div_atTop hn).div hS hL.ne'
  rw [zero_div] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · exact Eventually.of_forall fun n => mul_nonneg (by positivity) (regProb_nonneg _ _ _)
  · have hev : ∀ᶠ n in evenAtTop d, 4 ≤ n ∧ Even (n * d) ∧ 0 < pairProb n d IsSimplePairing :=
      (((eventually_ge_atTop 4).filter_mono inf_le_left).and
        (mem_inf_of_right (mem_principal_self _))).and (hS.eventually (lt_mem_nhds hL))
        |>.mono fun n h => ⟨h.1.1, h.1.2, h.2⟩
    filter_upwards [hev] with n ⟨hn4, hN, hpos⟩
    rw [regProb_eq_pairProb_div]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 := (pairProb_mono (n := n) (d := d)
      (P := fun σ => IsSimplePairing σ ∧ HasSmallStopping (pairGraph σ) ⌊δ * n⌋₊)
      (Q := fun σ => HasSmallStopping (pairGraph σ) ⌊δ * n⌋₊) fun σ h => h.2).trans
      (hC δ hδ hδδ n hn4 hN)
    have hpow : (n : ℝ) ^ (d - 2) * (C / (n : ℝ) ^ (d - 1)) = C / n := by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
      field_simp
    calc (n : ℝ) ^ (d - 2) * (pairProb n d (fun σ => IsSimplePairing σ ∧
          HasSmallStopping (pairGraph σ) ⌊δ * n⌋₊) / pairProb n d IsSimplePairing)
        = ((n : ℝ) ^ (d - 2) * pairProb n d (fun σ => IsSimplePairing σ ∧
            HasSmallStopping (pairGraph σ) ⌊δ * n⌋₊)) / pairProb n d IsSimplePairing := by
          ring
      _ ≤ ((n : ℝ) ^ (d - 2) * (C / (n : ℝ) ^ (d - 1))) / pairProb n d IsSimplePairing := by
          refine div_le_div_of_nonneg_right ?_ hpos.le
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C / n / pairProb n d IsSimplePairing := by rw [hpow]

end SharpSingularity
