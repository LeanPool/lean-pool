/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Witness

/-!
# Theorem 1.1 from the analytic inputs

This file carries out the probabilistic bookkeeping of the proof of Theorem 1.1
given the analytic inputs:

`P(det A = 0) = P(X > 0) + P(det A = 0, X = 0)`,

where the first term is the twin count (Lemma 1.2), and the twin-free singular
event is covered, via the deterministic bound `L_q(A) ≥ φ(q)`, by the union of a
small stopping set (Lemma 3.1), the bad kernel event (5) and `L_q(A) ≥ φ(q)`
(Proposition 1.4 with Markov). Letting `B → ∞` shows that the twin-free
contribution is `o(n^(2-d))`.
-/

@[expose] public section

namespace SharpSingularity

open Filter Topology Finset

theorem regProb_nonneg (n d : ℕ) (P : SimpleGraph (Fin n) → Prop) : 0 ≤ regProb n d P := by
  unfold regProb
  positivity

/-- Splitting off a sub-event: if `Q → P` on regular graphs then
`P(P) = P(Q) + P(P ∧ ¬Q)`. -/
theorem regProb_split {n d : ℕ} {P Q : SimpleGraph (Fin n) → Prop}
    (h : ∀ G ∈ regularGraphs n d, Q G → P G) :
    regProb n d P = regProb n d Q + regProb n d (fun G => P G ∧ ¬ Q G) := by
  classical
  unfold regProb
  rw [← add_div]
  congr 1
  have h1 := Finset.card_filter_add_card_filter_not (s := (regularGraphs n d).filter P) Q
  rw [Finset.filter_filter, Finset.filter_filter] at h1
  have h2 : (regularGraphs n d).filter (fun G => P G ∧ Q G) = (regularGraphs n d).filter Q := by
    ext G
    simp only [Finset.mem_filter]
    exact ⟨fun hG => ⟨hG.1, hG.2.2⟩, fun hG => ⟨hG.1, h G hG.1 hG.2, hG.2⟩⟩
  rw [h2] at h1
  have h3 := congrArg (Nat.cast : ℕ → ℝ) h1.symm
  push_cast at h3
  convert h3 using 3
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Union bound for three events on regular graphs. -/
theorem regProb_le_add3 {n d : ℕ} {P Q₁ Q₂ Q₃ : SimpleGraph (Fin n) → Prop}
    (h : ∀ G ∈ regularGraphs n d, P G → Q₁ G ∨ Q₂ G ∨ Q₃ G) :
    regProb n d P ≤ regProb n d Q₁ + regProb n d Q₂ + regProb n d Q₃ := by
  classical
  unfold regProb
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : (regularGraphs n d).filter P ⊆
      ((regularGraphs n d).filter Q₁ ∪ (regularGraphs n d).filter Q₂) ∪
        (regularGraphs n d).filter Q₃ := by
    intro G hG
    rw [Finset.mem_filter] at hG
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases h G hG.1 hG.2 with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨hG.1, h1⟩)
    · exact Or.inl (Or.inr ⟨hG.1, h2⟩)
    · exact Or.inr ⟨hG.1, h3⟩
  have := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  exact_mod_cast this

/-- The twin-free singular contribution is `o(n^(2-d))`, given Lemma 3.1 and the
witness bounds. -/
theorem twinFree_singular_negligible {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (hδd : δ * d < 1) (hstop : StoppingSetBound d δ) (hwit : WitnessBounds d δ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (d - 2) *
        regProb n d (fun G => IsSingular G ∧ ¬ HasTwins G)) (evenAtTop d) (𝓝 0) := by
  obtain ⟨K, hK⟩ := hwit
  rw [Metric.tendsto_nhds]
  intro ε hε
  set B : ℝ := 1 + 2 * |K| / ε with hBdef
  have hB1 : 1 ≤ B := by
    have : 0 ≤ 2 * |K| / ε := by positivity
    linarith
  have hBpos : 0 < B := by linarith
  have hKB : K / B ^ 2 < ε / 2 := by
    calc K / B ^ 2 ≤ |K| / B ^ 2 := div_le_div_of_nonneg_right (le_abs_self K) (by positivity)
      _ ≤ |K| / B := div_le_div_of_nonneg_left (abs_nonneg K) hBpos (by nlinarith)
      _ < ε / 2 := by
        rw [div_lt_iff₀ hBpos]
        have : ε / 2 * B = ε / 2 + |K| := by
          rw [hBdef]; field_simp
        linarith
  obtain ⟨p, r, cap, hprimes, hbad, hwitB⟩ := hK B hB1
  have e1 := (Metric.tendsto_nhds.mp hstop) (ε / 4) (by positivity)
  have e2 := (Metric.tendsto_nhds.mp hbad) (ε / 4) (by positivity)
  have e3 : ∀ᶠ n : ℕ in evenAtTop d, 1 ≤ n :=
    (eventually_ge_atTop 1).filter_mono inf_le_left
  filter_upwards [e1, e2, e3, hprimes, hwitB] with n h1 h2 h3 hpr hw
  have hdt : d * ⌊δ * n⌋₊ < n := by
    have hfl : (⌊δ * n⌋₊ : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast h3
    have hd0 : (0 : ℝ) ≤ d := by positivity
    have : (d : ℝ) * ⌊δ * n⌋₊ < n := by
      calc (d : ℝ) * ⌊δ * n⌋₊ ≤ d * (δ * n) := mul_le_mul_of_nonneg_left hfl hd0
        _ = (δ * d) * n := by ring
        _ < 1 * n := by apply mul_lt_mul_of_pos_right hδd; linarith
        _ = n := one_mul _
    exact_mod_cast this
  have hub := regProb_le_add3 (n := n) (d := d)
    (P := fun G => IsSingular G ∧ ¬ HasTwins G)
    (Q₁ := fun G => HasSmallStopping G ⌊δ * n⌋₊)
    (Q₂ := fun G => BadKernel G (p n) ⌊δ * n⌋₊ (cap n))
    (Q₃ := fun G => (p n * r n).totient ≤ liftedWitnessCount G (p n) (r n) ⌊δ * n⌋₊ (cap n))
    (fun G hG hPG => by
      by_cases a : HasSmallStopping G ⌊δ * n⌋₊
      · exact Or.inl a
      by_cases b : BadKernel G (p n) ⌊δ * n⌋₊ (cap n)
      · exact Or.inr (Or.inl b)
      exact Or.inr (Or.inr (totient_le_liftedWitnessCount hG hd hpr.1 hpr.2.1 hpr.2.2.2.1
        hpr.2.2.2.2 hdt hPG.1 hPG.2 a b)))
  have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (d - 2) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hnn (regProb_nonneg _ _ _))]
  rw [Real.dist_eq, sub_zero] at h1 h2
  have h1' := (abs_lt.mp h1).2
  have h2' := (abs_lt.mp h2).2
  set a := regProb n d (fun G => HasSmallStopping G ⌊δ * n⌋₊)
  set b := regProb n d (fun G => BadKernel G (p n) ⌊δ * n⌋₊ (cap n))
  set c := regProb n d (fun G => (p n * r n).totient ≤
    liftedWitnessCount G (p n) (r n) ⌊δ * n⌋₊ (cap n))
  calc _ ≤ (n : ℝ) ^ (d - 2) * (a + b + c) := mul_le_mul_of_nonneg_left hub hnn
    _ = (n : ℝ) ^ (d - 2) * a + (n : ℝ) ^ (d - 2) * b + (n : ℝ) ^ (d - 2) * c := by ring
    _ < ε / 4 + ε / 4 + ε / 2 := by linarith
    _ = ε := by ring

/-- **Theorem 1.1, conditional on the analytic inputs.** For every degree `d ≥ 1`, the
twin asymptotic (Lemma 1.2), the stopping-set bound (Lemma 3.1) and the witness bounds
(estimate (5) and Proposition 1.4) imply
`n^(d-2) · P(det A_{n,d} = 0) → d!/2 · ((d-1)/d)^d` along `n d` even. -/
theorem singularityAsymptotic_of_inputs (d : ℕ) (hd : 1 ≤ d) (htwin : TwinAsymptotic d)
    (h : ∃ δ : ℝ, 0 < δ ∧ δ * d < 1 ∧ StoppingSetBound d δ ∧ WitnessBounds d δ) :
    SingularityAsymptotic d := by
  obtain ⟨δ, hδ, hδd, hstop, hwit⟩ := h
  have hg := twinFree_singular_negligible hd hδ hδd hstop hwit
  have hsum := htwin.add hg
  rw [add_zero] at hsum
  refine hsum.congr fun n => ?_
  rw [regProb_split (P := IsSingular) (Q := HasTwins) (fun G _ h => isSingular_of_hasTwins h)]
  ring

theorem twinConst_three : twinConst 3 = 8 / 9 := by
  unfold twinConst; norm_num [Nat.factorial]

end SharpSingularity
