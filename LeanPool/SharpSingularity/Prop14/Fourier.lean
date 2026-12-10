/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Prop14.Orthogonality

/-!
# Proposition 1.4 (Fourier estimates) and the witness bounds

The Fourier forms of the paper, as expectations over a uniform pairing `σ`, with a
pairing-dependent weight `w(σ) ∈ [0, 1]` (the paper takes `w = P(G | σ)`, the conditional
probability of its graph-and-tag event given the pairing; any weight in `[0, 1]` is allowed):

* `T_k = q^{-n} ∑_{x,y} g(x) E[w e_q(yᵀAx) e_{q²}(k xᵀAx)]` (`twistForm`);
* `F_q(f, Y; w) = ∑_{y ∈ Y} E[w E_x f(x) e_q(yᵀAx)]` (`fourierForm`), `x` uniform.

`FourierEstimates d δ` is Proposition 1.4 for the moduli of Section 1: estimates (4)–(7).
With the orthogonality identity (3) it implies `PairingWitnessBounds d δ`, hence
`WitnessBounds d δ`.
-/

@[expose] public section


namespace SharpSingularity

open Finset Filter Topology Matrix Complex

variable {n d : ℕ}

/-- Complex expectation under the uniform pairing. -/
noncomputable def pairExpC (n d : ℕ) (f : Equiv.Perm (Fin n × Fin d) → ℂ) : ℂ :=
  (∑ σ ∈ pairings n d, f σ) / (pairings n d).card

/-- The admissibility gate `g(x) = g_p(x_p) 1_{D_r}(x_r)` of (2), `x ∈ (ℤ/prℤ)^n`. -/
def witnessGate (p r t cap : ℕ) (x : Fin n → ZMod (p * r)) : Prop :=
  (¬ NearConst t (fun i => (x i).cast : Fin n → ZMod p) ∧
      ¬ CapExceeded cap (fun i => (x i).cast : Fin n → ZMod p)) ∧
    ¬ NearConst t (fun i => (x i).cast : Fin n → ZMod r)

/-- The gate as a `0/1` function. -/
noncomputable def gateFun (p r t cap : ℕ) (x : Fin n → ZMod (p * r)) : ℂ := by
  classical
  exact if witnessGate p r t cap x then 1 else 0

/-- `T_k` of (3). -/
noncomputable def twistForm (n d q : ℕ) [NeZero q] (g : (Fin n → ZMod q) → ℂ)
    (w : Equiv.Perm (Fin n × Fin d) → ℝ) (k : ZMod q) : ℂ :=
  pairExpC n d fun σ => (w σ : ℂ) * twistSum (pairMat σ) q g k

/-- `F_q(f, Y; w) = ∑_{y ∈ Y} E[w E_x f(x) e_q(yᵀAx)]`. -/
noncomputable def fourierForm (n d q : ℕ) [NeZero q] (f : (Fin n → ZMod q) → ℂ)
    (Y : (Fin n → ZMod q) → Prop) (w : Equiv.Perm (Fin n × Fin d) → ℝ) : ℂ := by
  classical
  exact pairExpC n d fun σ => (w σ : ℂ) * (((q : ℂ) ^ n)⁻¹ *
    ∑ y ∈ univ.filter Y, ∑ x, f x * eM q (y ⬝ᵥ ((pairMat σ).map (Int.cast : ℤ → ZMod q) *ᵥ x)))

/-- **Proposition 1.4** (with the parameter choices of Section 1), as expectations over a
uniform pairing `σ` of the stubs `Fin n × Fin d`: for every `B ≥ 1` there are primes `p ≠ r`
exceeding `d` with `q = pr`, `B² n^(d-2) ≤ q² ≤ n⁴`, caps, and some pairing-dependent weight
`w_n(σ) ∈ [0, 1]`, such that
(4) `E[1 - w] = o(n^{-K})`, (5) `E ∑_{x ∈ ker_p A} g⁺_p(x) = o(n^{-K})` for every `K`,
(6) `F_q(g, N_q; w) = 1 + o(1)`, and
(7) `max_{k ≠ 0} |T_k| + |T_0 - F_q(g, N_q; w)| = O(e^{-cn})`.
Any weight with values in `[0, 1]` is allowed. The paper's weight `w = P(G | σ)` (the
conditional probability of its graph-and-tag event given the pairing) is one choice; the
degree-three proof uses `w ≡ 1`. -/
def FourierEstimates (d : ℕ) (δ : ℝ) : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∃ p r cap : ℕ → ℕ, ∃ w : ∀ n : ℕ, Equiv.Perm (Fin n × Fin d) → ℝ,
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

/-! ### From Proposition 1.4 to the pairing witness bounds -/

theorem pairExp_ofReal (f : Equiv.Perm (Fin n × Fin d) → ℝ) :
    ((pairExp n d f : ℝ) : ℂ) = pairExpC n d (fun σ => (f σ : ℂ)) := by
  unfold pairExp pairExpC
  push_cast
  rfl

theorem pairExpC_sum {ι : Type*} (s : Finset ι) (f : ι → Equiv.Perm (Fin n × Fin d) → ℂ) :
    pairExpC n d (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, pairExpC n d (f i) := by
  unfold pairExpC
  rw [sum_comm, sum_div]

theorem pairExpC_const_mul (c : ℂ) (f : Equiv.Perm (Fin n × Fin d) → ℂ) :
    pairExpC n d (fun σ => c * f σ) = c * pairExpC n d f := by
  unfold pairExpC
  rw [← mul_sum, mul_div_assoc]

/-- `L_q(A)` as a gated kernel sum. -/
theorem liftedWitnessCountM_eq (A : Matrix (Fin n) (Fin n) ℤ) (p r t cap : ℕ)
    [NeZero (p * r)] :
    (liftedWitnessCountM A p r t cap : ℂ) = ∑ x, gateFun p r t cap x *
      (if A.map (Int.cast : ℤ → ZMod (p * r)) *ᵥ x = 0 ∧
        ((p * r : ℕ) : ℤ) ^ 2 ∣ quadForm A x then 1 else 0) := by
  classical
  unfold liftedWitnessCountM
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  push_cast
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  unfold gateFun IsLiftedWitnessM witnessGate quadForm
  split_ifs <;> simp_all

theorem tendsto_poly_mul_exp {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tendsto (fun n : ℕ => (1 + (n : ℝ) ^ 2) * C * Real.exp (-(c * n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp h1
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h1
  have := ((h0.add (h2.div_const (c ^ 2))).const_mul C)
  simp only [zero_div, add_zero, mul_zero] at this
  refine this.congr fun n => ?_
  simp only [Function.comp, pow_zero, one_mul]
  field_simp

/-- **Proposition 1.4 implies the pairing witness bounds**, via (3) and Markov. -/
theorem pairingWitnessBounds_of_fourier (d : ℕ) (δ : ℝ) (h : FourierEstimates d δ) :
    PairingWitnessBounds d δ := by
  classical
  refine ⟨3, fun B hB => ?_⟩
  obtain ⟨p, r, cap, w, hev, hw, h4, h5, h6, c, hc, C₀, h7₀⟩ := h B hB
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

end SharpSingularity
