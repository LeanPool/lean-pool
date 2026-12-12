/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Reduction

/-!
# The reduction with `δ` chosen after `B`

The paper fixes `δ > 0` *after* the constant `B` of the moduli `q = pr ≥ B n^{(d-2)/2}`.
`FourierEstimatesB d δ₀` asks, for every `B ≥ 1`, for some `δ ∈ (0, δ₀]` (depending on `B`)
together with the data of Proposition 1.4 at that `δ`; similarly `PairingWitnessBoundsB` and
`WitnessBoundsB`. The constants `C` and `K` do not depend on `δ`, and the stopping-set bound
(Lemma 3.1) holds for all small `δ`, so the reduction of `Main.lean` goes through unchanged.
-/

@[expose] public section


namespace SharpSingularity

open Finset Filter Topology Matrix Complex

/-- `WitnessBounds` with `δ ∈ (0, δ₀]` chosen after `B`. -/
def WitnessBoundsB (d : ℕ) (δ₀ : ℝ) : Prop :=
  ∃ K : ℝ, ∀ B : ℝ, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ p r cap : ℕ → ℕ,
    (∀ᶠ n in evenAtTop d, (p n).Prime ∧ (r n).Prime ∧ p n ≠ r n ∧ d < p n ∧ d < r n) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ (d - 2) *
        regProb n d (fun G => BadKernel G (p n) ⌊δ * n⌋₊ (cap n))) (evenAtTop d) (𝓝 0) ∧
    ∀ᶠ n : ℕ in evenAtTop d, (n : ℝ) ^ (d - 2) * regProb n d
        (fun G => (p n * r n).totient ≤ liftedWitnessCount G (p n) (r n) ⌊δ * n⌋₊ (cap n)) ≤
      K / B ^ 2

/-- `PairingWitnessBounds` with `δ ∈ (0, δ₀]` chosen after `B`. -/
def PairingWitnessBoundsB (d : ℕ) (δ₀ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ B : ℝ, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ p r cap : ℕ → ℕ,
    ∃ w : ∀ n : ℕ, Equiv.Perm (Fin n × Fin d) → ℝ,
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

/-- **Proposition 1.4** (`FourierEstimates`) with `δ ∈ (0, δ₀]` chosen after `B`. -/
def FourierEstimatesB (d : ℕ) (δ₀ : ℝ) : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ p r cap : ℕ → ℕ,
    ∃ w : ∀ n : ℕ, Equiv.Perm (Fin n × Fin d) → ℝ,
    (∀ᶠ n in evenAtTop d, (p n).Prime ∧ (r n).Prime ∧ p n ≠ r n ∧ d < p n ∧ d < r n ∧
        B ^ 2 * (n : ℝ) ^ (d - 2) ≤ ((p n * r n : ℕ) : ℝ) ^ 2 ∧
        ((p n * r n : ℕ) : ℝ) ≤ (n : ℝ) ^ 2) ∧
    (∀ n σ, 0 ≤ w n σ ∧ w n σ ≤ 1) ∧
    (∀ K : ℕ, Tendsto (fun n : ℕ => (n : ℝ) ^ K * pairExp n d (fun σ => 1 - w n σ))
      (evenAtTop d) (𝓝 0)) ∧
    (∀ K : ℕ, Tendsto (fun n : ℕ => (n : ℝ) ^ K *
        pairExp n d (fun σ => (badKernelCount (pairMat σ) (p n) ⌊δ * n⌋₊ (cap n) : ℝ)))
      (evenAtTop d) (𝓝 0)) ∧
    (∀ ε > 0, ∀ᶠ n in evenAtTop d, ∀ [NeZero (p n * r n)],
      ‖fourierForm n d (p n * r n) (gateFun (p n) (r n) ⌊δ * n⌋₊ (cap n))
          (NearConst ⌊δ * n⌋₊) (w n) - 1‖ ≤ ε) ∧
    (∃ c > 0, ∃ C : ℝ, ∀ᶠ n in evenAtTop d, ∀ [NeZero (p n * r n)],
      (∀ k : ZMod (p n * r n), k ≠ 0 →
        ‖twistForm n d (p n * r n) (gateFun (p n) (r n) ⌊δ * n⌋₊ (cap n)) (w n) k‖ ≤
          C * Real.exp (-(c * n))) ∧
      ‖twistForm n d (p n * r n) (gateFun (p n) (r n) ⌊δ * n⌋₊ (cap n)) (w n) 0 -
          fourierForm n d (p n * r n) (gateFun (p n) (r n) ⌊δ * n⌋₊ (cap n))
            (NearConst ⌊δ * n⌋₊) (w n)‖ ≤ C * Real.exp (-(c * n)))

/-- **Proposition 1.4 implies the pairing witness bounds** (δ after B). -/
theorem pairingWitnessBoundsB_of_fourierB (d : ℕ) (δ₀ : ℝ) (h : FourierEstimatesB d δ₀) :
    PairingWitnessBoundsB d δ₀ := by
  classical
  refine ⟨3, fun B hB => ?_⟩
  obtain ⟨δ, hδ, hδle, p, r, cap, w, hev, hw, h4, h5, h6, c, hc, C₀, h7₀⟩ := h B hB
  refine ⟨δ, hδ, hδle, ?_⟩
  set C := max C₀ 0
  have h7 : ∀ᶠ n in evenAtTop d, ∀ [NeZero (p n * r n)],
      (∀ k : ZMod (p n * r n), k ≠ 0 →
        ‖twistForm n d (p n * r n) (gateFun (p n) (r n) ⌊δ * n⌋₊ (cap n)) (w n) k‖ ≤
          C * Real.exp (-(c * n))) ∧
      ‖twistForm n d (p n * r n) (gateFun (p n) (r n) ⌊δ * n⌋₊ (cap n)) (w n) 0 -
          fourierForm n d (p n * r n) (gateFun (p n) (r n) ⌊δ * n⌋₊ (cap n))
            (NearConst ⌊δ * n⌋₊) (w n)‖ ≤ C * Real.exp (-(c * n)) := by
    filter_upwards [h7₀] with n hn _
    exact ⟨fun k hk => (hn.1 k hk).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),
      hn.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
  refine ⟨p, r, cap, w, hev.mono fun n h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1⟩, hw, h4 (d - 2), h5 (d - 2), ?_⟩
  have hexp := (tendsto_poly_mul_exp hc C).mono_left (inf_le_left : evenAtTop d ≤ atTop)
  filter_upwards [hev, h6 1 one_pos, h7, hexp.eventually (ge_mem_nhds one_pos)] with
    n hn h6n h7n hsmall
  obtain ⟨hpP, hrP, -, -, -, -, hqn⟩ := hn
  set q : ℕ := p n * r n with hqdef
  have : NeZero q := ⟨(Nat.mul_pos hpP.pos hrP.pos).ne'⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set g := gateFun (p n) (r n) ⌊δ * n⌋₊ (cap n)
  set T := twistForm n d q g (w n)
  set F := fourierForm n d q g (NearConst ⌊δ * n⌋₊) (w n)
  obtain ⟨h7k, h70⟩ := h7n
  have h6n' := h6n
  -- the expectation as a complex number
  have hid : ((pairExp n d (fun σ => w n σ *
      liftedWitnessCountM (pairMat σ) (p n) (r n) ⌊δ * n⌋₊ (cap n)) : ℝ) : ℂ) =
      (q : ℂ)⁻¹ * ∑ k : ZMod q, T k := by
    rw [pairExp_ofReal]
    have : ∀ σ : Equiv.Perm (Fin n × Fin d), ((w n σ *
        liftedWitnessCountM (pairMat σ) (p n) (r n) ⌊δ * n⌋₊ (cap n) : ℝ) : ℂ) =
        (q : ℂ)⁻¹ * ∑ k : ZMod q, (w n σ : ℂ) * twistSum (pairMat σ) q g k := by
      intro σ
      push_cast
      rw [liftedWitnessCountM_eq, orthogonality, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun k _ => by ring
    simp_rw [this]
    rw [pairExpC_const_mul, pairExpC_sum]
    rfl
  -- bound the sum of the `T_k`
  have hsum : ‖∑ k : ZMod q, T k‖ ≤ 3 := by
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod q))]
    have hT0 : ‖T 0‖ ≤ 2 + C * Real.exp (-(c * n)) := by
      have : ‖F‖ ≤ 2 := by
        have := norm_sub_norm_le F 1
        rw [norm_one] at this
        linarith
      calc ‖T 0‖ = ‖(T 0 - F) + F‖ := by rw [sub_add_cancel]
        _ ≤ ‖T 0 - F‖ + ‖F‖ := norm_add_le _ _
        _ ≤ C * Real.exp (-(c * n)) + 2 := add_le_add h70 this
        _ = 2 + C * Real.exp (-(c * n)) := add_comm _ _
    have hrest : ‖∑ k ∈ univ.erase (0 : ZMod q), T k‖ ≤ (n : ℝ) ^ 2 * (C * Real.exp (-(c * n)))
      := by
      refine (norm_sum_le _ _).trans ?_
      have hle : ∀ k ∈ univ.erase (0 : ZMod q), ‖T k‖ ≤ C * Real.exp (-(c * n)) :=
        fun k hk => h7k k (ne_of_mem_erase hk)
      have hC0 : 0 ≤ C * Real.exp (-(c * n)) :=
        mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
      calc ∑ k ∈ univ.erase (0 : ZMod q), ‖T k‖ ≤ ∑ k ∈ univ.erase (0 : ZMod q),
            C * Real.exp (-(c * n)) := sum_le_sum hle
        _ = ((univ.erase (0 : ZMod q)).card : ℝ) * (C * Real.exp (-(c * n))) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ 2 * (C * Real.exp (-(c * n))) := by
            refine mul_le_mul_of_nonneg_right ?_ hC0
            have : ((univ.erase (0 : ZMod q)).card : ℝ) ≤ q := by
              have := card_erase_le (s := (univ : Finset (ZMod q))) (a := 0)
              rw [card_univ, ZMod.card] at this
              exact_mod_cast this
            exact this.trans hqn
    calc ‖T 0 + ∑ k ∈ univ.erase (0 : ZMod q), T k‖
        ≤ ‖T 0‖ + ‖∑ k ∈ univ.erase (0 : ZMod q), T k‖ := norm_add_le _ _
      _ ≤ 2 + C * Real.exp (-(c * n)) + (n : ℝ) ^ 2 * (C * Real.exp (-(c * n))) :=
          add_le_add hT0 hrest
      _ = 2 + (1 + (n : ℝ) ^ 2) * C * Real.exp (-(c * n)) := by ring
      _ ≤ 3 := by linarith
  -- conclude
  set E := pairExp n d (fun σ => w n σ *
      liftedWitnessCountM (pairMat σ) (p n) (r n) ⌊δ * n⌋₊ (cap n))
  have hE : |E| ≤ 3 / q := by
    have h1 : ‖((E : ℝ) : ℂ)‖ = |E| := Complex.norm_real E
    rw [← h1, hid, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hsum hq0.le
  exact (le_abs_self E).trans hE


/-- **The witness bounds from the pairing model** (δ after B). -/
theorem witnessBoundsB_of_pairingB (d : ℕ) (hd : 1 ≤ d) (δ₀ : ℝ)
    (h : PairingWitnessBoundsB d δ₀) : WitnessBoundsB d δ₀ := by
  classical
  obtain ⟨C, hC⟩ := h
  set Lm := Real.exp (-(((d : ℝ) ^ 2 - 1) / 4))
  have hLm : 0 < Lm := Real.exp_pos _
  set C' := max C 0
  refine ⟨2 * (4 * C' + 1) / Lm, fun B hB => ?_⟩
  obtain ⟨δ, hδ, hδle, p, r, cap, w, hev, hw, h1w, hbad, hLq⟩ := hC B hB
  refine ⟨δ, hδ, hδle, ?_⟩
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


/-- The twin-free singular contribution is `o(n^(2-d))` (δ after B). -/
theorem twinFree_singular_negligibleB {d : ℕ} (hd : 1 ≤ d) {δ₀ : ℝ} (_hδ₀ : 0 < δ₀)
    (hδd₀ : δ₀ * d < 1) (hstop₀ : ∀ δ, 0 < δ → δ ≤ δ₀ → StoppingSetBound d δ)
    (hwit : WitnessBoundsB d δ₀) :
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
  obtain ⟨δ, hδ, hδle, p, r, cap, hprimes, hbad, hwitB⟩ := hK B hB1
  have hstop := hstop₀ δ hδ hδle
  have hδd : δ * d < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hδle (Nat.cast_nonneg d)) hδd₀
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

/-- **Theorem 1.1, conditional on the witness bounds with `δ` chosen after `B`.** -/
theorem singularityAsymptotic_of_witnessB (d : ℕ) (hd : 3 ≤ d)
    (h : ∀ δ₀ : ℝ, 0 < δ₀ → WitnessBoundsB d δ₀) : SingularityAsymptotic d := by
  obtain ⟨δ₀, hδ₀, hS⟩ := stoppingSetBound d hd
  set δ₁ := min δ₀ (1 / (2 * d))
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ (by positivity)
  have hδd : δ₁ * d < 1 := by
    calc δ₁ * d ≤ 1 / (2 * d) * d := mul_le_mul_of_nonneg_right (min_le_right _ _) hd0.le
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hg := twinFree_singular_negligibleB (by omega) hδ₁ hδd
    (fun δ hδ hle => hS δ hδ (hle.trans (min_le_left _ _))) (h δ₁ hδ₁)
  have hsum := (twinAsymptotic d hd).add hg
  rw [add_zero] at hsum
  refine hsum.congr fun n => ?_
  rw [regProb_split (P := IsSingular) (Q := HasTwins) (fun G _ h => isSingular_of_hasTwins h)]
  ring

/-- **Theorem 1.1, conditional on Proposition 1.4 with `δ` chosen after `B`.** -/
theorem singularityAsymptotic_of_fourierB (d : ℕ) (hd : 3 ≤ d)
    (h : ∀ δ₀ : ℝ, 0 < δ₀ → FourierEstimatesB d δ₀) : SingularityAsymptotic d :=
  singularityAsymptotic_of_witnessB d hd fun δ₀ hδ₀ =>
    witnessBoundsB_of_pairingB d (by omega) δ₀ (pairingWitnessBoundsB_of_fourierB d δ₀ (h δ₀ hδ₀))

/-- `FourierEstimates` for all small `δ` implies `FourierEstimatesB`. -/
theorem fourierEstimatesB_of_fourier (d : ℕ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h : FourierEstimates d δ₀) : FourierEstimatesB d δ₀ :=
  fun B hB => ⟨δ₀, hδ₀, le_rfl, h B hB⟩

end SharpSingularity
