/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Stopping.Lemma31

/-!
# The witness bounds from pairing-model expectations

The hypothesis `WitnessBounds` is stated in the uniform simple-graph model. Here it is
derived from statements in the pairing model, which is where the paper proves them:

* a weight `w = P(G | σ) ∈ [0, 1]` (the conditional probability of the graph-and-tag event
  of Section 6 given the pairing; `w = 1` in degree three) with
  `n^(d-2) E[1 - w] → 0` (estimate (4));
* `n^(d-2) E[#{x ∈ ker_p A : x far from constants, cap exceeded}] → 0` (estimate (5));
* `E[w L_q(A)] ≤ C / q` (the consequence of (3), (6) and (7));
* moduli with `q² ≥ B² n^(d-2)`.

The derivation is Markov's inequality, the transfer `P_simple = P_pair(J ∧ ·) / P_pair(J)`,
`φ(q) ≥ q / 4` and `P_pair(J) → e^{-(d²-1)/4} > 0` (Janson's formula (1)).
-/

@[expose] public section


namespace SharpSingularity

open Finset Filter Topology Matrix

variable {n d : ℕ}

/-! ### Matrix versions of the witness predicates -/

/-- Integer (multigraph) adjacency matrix of a pairing; loops count twice. -/
noncomputable def pairMat (σ : Equiv.Perm (Fin n × Fin d)) : Matrix (Fin n) (Fin n) ℤ :=
  fun u v => (pairAdj σ u v : ℤ)

theorem pairMat_eq_adjMatrix {σ : Equiv.Perm (Fin n × Fin d)} [DecidableRel (pairGraph σ).Adj]
    (hp : IsPairing σ) (hs : IsSimplePairing σ) : pairMat σ = (pairGraph σ).adjMatrix ℤ := by
  ext u v
  rw [pairMat, pairAdj_eq_adj hp hs, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp_all

theorem adjMatrix_eq_map {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (R : Type*) [Ring R] :
    G.adjMatrix R = (G.adjMatrix ℤ).map (Int.cast : ℤ → R) := by
  ext u v
  by_cases h : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply, h]

/-- `IsLiftedWitness` for an arbitrary integer matrix. -/
def IsLiftedWitnessM (A : Matrix (Fin n) (Fin n) ℤ) (p r t cap : ℕ)
    (x : Fin n → ZMod (p * r)) : Prop :=
  (¬ NearConst t (fun i => (x i).cast : Fin n → ZMod p) ∧
      ¬ CapExceeded cap (fun i => (x i).cast : Fin n → ZMod p)) ∧
    ¬ NearConst t (fun i => (x i).cast : Fin n → ZMod r) ∧
    A.map (Int.cast : ℤ → ZMod (p * r)) *ᵥ x = 0 ∧
    ((p * r : ℕ) ^ 2 : ℤ) ∣ ∑ i, ∑ j, A i j * ((x i).val : ℤ) * ((x j).val : ℤ)

/-- The lifted witness count `L_q(A)` for an arbitrary integer matrix. -/
noncomputable def liftedWitnessCountM (A : Matrix (Fin n) (Fin n) ℤ) (p r t cap : ℕ) : ℕ :=
  Nat.card {x : Fin n → ZMod (p * r) // IsLiftedWitnessM A p r t cap x}

/-- The far, cap-exceeding kernel vectors modulo `p` (the summands of (5)). -/
def IsBadKernelVec (A : Matrix (Fin n) (Fin n) ℤ) (p t cap : ℕ) (x : Fin n → ZMod p) : Prop :=
  A.map (Int.cast : ℤ → ZMod p) *ᵥ x = 0 ∧ ¬ NearConst t x ∧ CapExceeded cap x

/-- The number of far, cap-exceeding kernel vectors modulo `p`. -/
noncomputable def badKernelCount (A : Matrix (Fin n) (Fin n) ℤ) (p t cap : ℕ) : ℕ :=
  Nat.card {x : Fin n → ZMod p // IsBadKernelVec A p t cap x}

theorem isLiftedWitness_iff {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (p r t cap : ℕ)
    (x : Fin n → ZMod (p * r)) :
    IsLiftedWitness G p r t cap x ↔ IsLiftedWitnessM (G.adjMatrix ℤ) p r t cap x := by
  classical
  unfold IsLiftedWitness IsLiftedWitnessM
  have h1 : ∀ (R : Type) [Ring R] (i1 i2 : DecidableRel G.Adj),
      (letI := i1; G.adjMatrix R) = (letI := i2; G.adjMatrix R) := by
    intro R _ i1 i2; congr
  rw [h1 (ZMod (p * r)) _ ‹DecidableRel G.Adj›, adjMatrix_eq_map (ZMod (p * r))]
  congr!

theorem badKernel_iff {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (p t cap : ℕ) :
    BadKernel G p t cap ↔ ∃ x, IsBadKernelVec (G.adjMatrix ℤ) p t cap x := by
  classical
  unfold BadKernel IsBadKernelVec
  have h1 : ∀ (R : Type) [Ring R] (i1 i2 : DecidableRel G.Adj),
      (letI := i1; G.adjMatrix R) = (letI := i2; G.adjMatrix R) := by
    intro R _ i1 i2; congr
  rw [h1 (ZMod p) _ ‹DecidableRel G.Adj›, adjMatrix_eq_map (ZMod p)]

/-! ### Expectations in the pairing model -/

/-- Expectation of `f` under the uniform pairing. -/
noncomputable def pairExp (n d : ℕ) (f : Equiv.Perm (Fin n × Fin d) → ℝ) : ℝ :=
  (∑ σ ∈ pairings n d, f σ) / (pairings n d).card

theorem pairExp_add (f g : Equiv.Perm (Fin n × Fin d) → ℝ) :
    pairExp n d (fun σ => f σ + g σ) = pairExp n d f + pairExp n d g := by
  unfold pairExp; rw [sum_add_distrib, add_div]

theorem pairExp_div_const (f : Equiv.Perm (Fin n × Fin d) → ℝ) (c : ℝ) :
    pairExp n d (fun σ => f σ / c) = pairExp n d f / c := by
  unfold pairExp; rw [← sum_div, div_right_comm]

theorem pairExp_nonneg {f : Equiv.Perm (Fin n × Fin d) → ℝ} (h : ∀ σ, 0 ≤ f σ) :
    0 ≤ pairExp n d f := by
  unfold pairExp
  exact div_nonneg (sum_nonneg fun σ _ => h σ) (Nat.cast_nonneg _)

/-- `P(P) ≤ E[g]` whenever `g ≥ 0` and `g ≥ 1` on `P`. -/
theorem pairProb_le_pairExp {P : Equiv.Perm (Fin n × Fin d) → Prop}
    {g : Equiv.Perm (Fin n × Fin d) → ℝ} (hg0 : ∀ σ, 0 ≤ g σ)
    (hg1 : ∀ σ ∈ pairings n d, P σ → 1 ≤ g σ) : pairProb n d P ≤ pairExp n d g := by
  classical
  unfold pairProb pairExp
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc (((pairings n d).filter P).card : ℝ) = ∑ σ ∈ (pairings n d).filter P, (1 : ℝ) := by
        simp
    _ ≤ ∑ σ ∈ (pairings n d).filter P, g σ :=
        sum_le_sum fun σ hσ => hg1 σ (mem_filter.mp hσ).1 (mem_filter.mp hσ).2
    _ ≤ ∑ σ ∈ pairings n d, g σ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun σ _ _ => hg0 σ

/-! ### The reduction -/

/-- **Pairing-model witness bounds** (consequences of Proposition 1.4, (3) and (4)). -/
def PairingWitnessBounds (d : ℕ) (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ B : ℝ, 1 ≤ B → ∃ p r cap : ℕ → ℕ, ∃ w : ∀ n : ℕ, Equiv.Perm (Fin n × Fin d) → ℝ,
    (∀ᶠ n in evenAtTop d, (p n).Prime ∧ (r n).Prime ∧ p n ≠ r n ∧ d < p n ∧ d < r n ∧
        B ^ 2 * (n : ℝ) ^ (d - 2) ≤ ((p n * r n : ℕ) : ℝ) ^ 2) ∧
    (∀ n σ, 0 ≤ w n σ ∧ w n σ ≤ 1) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ (d - 2) * pairExp n d (fun σ => 1 - w n σ))
      (evenAtTop d) (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ (d - 2) *
        pairExp n d (fun σ => (badKernelCount (pairMat σ) (p n) ⌊δ * n⌋₊ (cap n) : ℝ)))
      (evenAtTop d) (𝓝 0) ∧
    ∀ᶠ n in evenAtTop d, pairExp n d (fun σ => w n σ *
        liftedWitnessCountM (pairMat σ) (p n) (r n) ⌊δ * n⌋₊ (cap n)) ≤
      C / ((p n * r n : ℕ) : ℝ)

theorem totient_mul_four_ge {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) :
    p * r ≤ 4 * (p * r).totient := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hr).mpr hpr), Nat.totient_prime hp,
    Nat.totient_prime hr]
  have h1 : p ≤ 2 * (p - 1) := by have := hp.two_le; omega
  have h2 : r ≤ 2 * (r - 1) := by have := hr.two_le; omega
  calc p * r ≤ (2 * (p - 1)) * (2 * (r - 1)) := Nat.mul_le_mul h1 h2
    _ = 4 * ((p - 1) * (r - 1)) := by ring

theorem eventually_pairProb_simple_pos (d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ n in evenAtTop d, Real.exp (-(((d : ℝ) ^ 2 - 1) / 4)) / 2 ≤ pairProb n d IsSimplePairing :=
  (tendsto_pairProb_simple d hd).eventually
    (le_mem_nhds (half_lt_self (Real.exp_pos _)))

/-- **The witness bounds from the pairing model.** -/
theorem witnessBounds_of_pairing (d : ℕ) (hd : 1 ≤ d) (δ : ℝ) (h : PairingWitnessBounds d δ) :
    WitnessBounds d δ := by
  classical
  obtain ⟨C, hC⟩ := h
  set Lm := Real.exp (-(((d : ℝ) ^ 2 - 1) / 4))
  have hLm : 0 < Lm := Real.exp_pos _
  set C' := max C 0
  refine ⟨2 * (4 * C' + 1) / Lm, fun B hB => ?_⟩
  obtain ⟨p, r, cap, w, hev, hw, h1w, hbad, hLq⟩ := hC B hB
  refine ⟨p, r, cap, hev.mono fun n h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, ?_, ?_⟩
  · -- the bad kernel event
    have hS := tendsto_pairProb_simple d hd
    have hlim := hbad.div hS hLm.ne'
    rw [zero_div] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => mul_nonneg (by positivity) (regProb_nonneg _ _ _)) ?_
    filter_upwards [hev, eventually_pairProb_simple_pos d hd] with n hn hpos
    have hpos' : 0 < pairProb n d IsSimplePairing := (half_pos hLm).trans_le hpos
    rw [regProb_eq_pairProb_div, mul_div_assoc']
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hpos'.le
    refine pairProb_le_pairExp (fun σ => Nat.cast_nonneg _) fun σ hσ ⟨hs, hb⟩ => ?_
    have hp := isPairing_of_mem hσ
    have : NeZero (p n) := ⟨hn.1.ne_zero⟩
    obtain ⟨x, hx⟩ := (badKernel_iff _ _ _).mp hb
    rw [← pairMat_eq_adjMatrix hp hs] at hx
    have : 0 < badKernelCount (pairMat σ) (p n) ⌊δ * n⌋₊ (cap n) :=
      Nat.card_pos_iff.mpr ⟨⟨⟨x, hx⟩⟩, inferInstance⟩
    exact_mod_cast this
  · -- Markov's inequality for `L_q`
    have hε : 0 < 1 / B ^ 2 := by positivity
    filter_upwards [hev, hLq, eventually_pairProb_simple_pos d hd,
      h1w.eventually (gt_mem_nhds hε)] with n hn hLqn hpos h1
    obtain ⟨hpP, hrP, hpr, -, -, hq⟩ := hn
    set q : ℕ := p n * r n
    set φ : ℕ := q.totient
    have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.mul_pos hpP.pos hrP.pos
    have hφ4 : (q : ℝ) ≤ 4 * φ := by exact_mod_cast totient_mul_four_ge hpP hrP hpr
    have hφ0 : (0 : ℝ) < φ := by linarith
    have hpos' : 0 < pairProb n d IsSimplePairing := (half_pos hLm).trans_le hpos
    set LM : Equiv.Perm (Fin n × Fin d) → ℝ := fun σ =>
      (liftedWitnessCountM (pairMat σ) (p n) (r n) ⌊δ * n⌋₊ (cap n) : ℝ)
    -- the pairing probability
    have hmark : pairProb n d (fun σ => IsSimplePairing σ ∧
        (p n * r n).totient ≤ liftedWitnessCount (pairGraph σ) (p n) (r n) ⌊δ * n⌋₊ (cap n)) ≤
        pairExp n d (fun σ => 1 - w n σ) + pairExp n d (fun σ => w n σ * LM σ) / φ := by
      rw [← pairExp_div_const, ← pairExp_add]
      refine pairProb_le_pairExp (fun σ => ?_) fun σ hσ ⟨hs, hL⟩ => ?_
      · have := hw n σ
        have : 0 ≤ w n σ * LM σ / φ :=
          div_nonneg (mul_nonneg this.1 (Nat.cast_nonneg _)) hφ0.le
        linarith
      · have hp := isPairing_of_mem hσ
        have hLeq : liftedWitnessCount (pairGraph σ) (p n) (r n) ⌊δ * n⌋₊ (cap n) =
            liftedWitnessCountM (pairMat σ) (p n) (r n) ⌊δ * n⌋₊ (cap n) := by
          unfold liftedWitnessCount liftedWitnessCountM
          rw [pairMat_eq_adjMatrix hp hs]
          exact Nat.card_congr (Equiv.subtypeEquivRight fun x => isLiftedWitness_iff _ _ _ _ x)
        rw [hLeq] at hL
        have hL' : (φ : ℝ) ≤ LM σ := by simp only [φ, q, LM]; exact_mod_cast hL
        have h1 : 1 ≤ LM σ / φ := (one_le_div hφ0).mpr hL'
        have := hw n σ
        rw [mul_div_assoc]
        nlinarith [this.1]
    -- assemble
    have hnpow : (0 : ℝ) ≤ (n : ℝ) ^ (d - 2) := by positivity
    have hE : pairExp n d (fun σ => w n σ * LM σ) / φ ≤ 4 * C' / q ^ 2 := by
      rw [div_le_div_iff₀ hφ0 (by positivity)]
      have h1 : pairExp n d (fun σ => w n σ * LM σ) ≤ C' / q := hLqn.trans
        (div_le_div_of_nonneg_right (le_max_left _ _) hq0.le)
      have hC'0 : 0 ≤ C' := le_max_right _ _
      calc pairExp n d (fun σ => w n σ * LM σ) * (q : ℝ) ^ 2 ≤ C' / q * q ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = C' * q := by field_simp
        _ ≤ C' * (4 * φ) := mul_le_mul_of_nonneg_left hφ4 hC'0
        _ = 4 * C' * φ := by ring
    have hB2 : (n : ℝ) ^ (d - 2) * (4 * C' / q ^ 2) ≤ 4 * C' / B ^ 2 := by
      have hC'0 : 0 ≤ C' := le_max_right _ _
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      calc (n : ℝ) ^ (d - 2) * (4 * C') * B ^ 2 = 4 * C' * (B ^ 2 * (n : ℝ) ^ (d - 2)) := by ring
        _ ≤ 4 * C' * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hq (by positivity)
    rw [regProb_eq_pairProb_div, mul_div_assoc', div_le_iff₀ hpos']
    calc (n : ℝ) ^ (d - 2) * pairProb n d (fun σ => IsSimplePairing σ ∧
          (p n * r n).totient ≤ liftedWitnessCount (pairGraph σ) (p n) (r n) ⌊δ * n⌋₊ (cap n))
        ≤ (n : ℝ) ^ (d - 2) * (pairExp n d (fun σ => 1 - w n σ) +
            pairExp n d (fun σ => w n σ * LM σ) / φ) :=
          mul_le_mul_of_nonneg_left hmark hnpow
      _ ≤ 1 / B ^ 2 + 4 * C' / B ^ 2 := by
          rw [mul_add]
          have := mul_le_mul_of_nonneg_left hE hnpow
          linarith
      _ = (4 * C' + 1) / B ^ 2 := by ring
      _ = 2 * (4 * C' + 1) / Lm / B ^ 2 * (Lm / 2) := by field_simp
      _ ≤ 2 * (4 * C' + 1) / Lm / B ^ 2 * pairProb n d IsSimplePairing :=
          mul_le_mul_of_nonneg_left hpos (by positivity)

end SharpSingularity
