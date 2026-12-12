/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Conditions
public import LeanPool.YuHalfStability.QStab.Stage2.Coordinate

/-!
# Averaging and dimension induction ((M) Section 9.5, Proposition 9.6)

Given the scalar inequalities (S1)-(S6) (`CellConds c`), Proposition 9.6 ((M) l. 2425-2432) states
that for every
`ρ` in the cell `c` and every increasing Boolean function `f` on any finite cube `ι → Bool`,
`E G((1 + T_ρ f)/2) ≥ ψ(ρ) B̂(E f)`, with strict inequality unless `f` is constant or a dictator.

The inductive step on a splitting coordinate `i` ((M) l. 2434-2536) is factored into three contract
lemmas
around the quadratic-root function `R_x(y, t)` of (M) (9.20):

* `E_G_gt_Rx` ((M) (9.18)-(9.20), l. 2443-2485): Cauchy-Schwarz and the pair inequality (S1) +
linkage (S6) give
  the strict lower bound `E G((1 + T_ρ f)/2) / ψ(ρ) > R_x(y, t)` in terms of the normalized section
  expectations
  `y, t`;
* `Rx_mono` ((M) l. 2489-2503): root monotonicity (S5) implies that `R_x(y, t)` is nondecreasing on
`[0, ∞)²`;
* `Bhat_le_Rx` ((M) l. 2504-2535): profile positivity (S2) and closure (S3) imply
  `R_x(B̂(m + x), B̂(m - x)) ≥ B̂(m)` for `(m, x) ∈ Ω`.

Proposition 9.6 (`prop96`) is then proved in full from these three contracts, Lemma 9.4
(`exists_active_coord_le_bcap`), and the three-coordinate base case (S4).

Paper reference: `refs/M/qstability_below_one_v6.txt` lines 2424-2536.
-/

@[expose] public section

namespace QStab.Sec9

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-! ## The quadratic-root lower bound function `R_x(y, t)` ((M) (9.20), l. 2436-2485) -/

/-- The function `R_x(y, t)` of (M) (9.20) (l. 2436-2485): with `r = D(ρ)`, `k = (r - 1)/L_G`,
`μ' = μ (r + 1)²`, `Q = α y + (1 - α) t`, and `v = x - (k/2)(y - t)`,
`R_x(y, t) = (y + t)/2 + (√(Q² + 4 Λ μ' v²) - Q)/(2 Λ)`. -/
noncomputable def Rx (c : Cell) (ρ x y t : ℝ) : ℝ :=
  let r := Spec.D ρ
  let k := (r - 1) / (LG : ℝ)
  let mup := (c.mu : ℝ) * (r + 1) ^ 2
  let Q := (c.alpha : ℝ) * y + (1 - (c.alpha : ℝ)) * t
  let v := x - (k / 2) * (y - t)
  (y + t) / 2 + (Real.sqrt (Q ^ 2 + 4 * (c.Lam : ℝ) * mup * v ^ 2) - Q) / (2 * (c.Lam : ℝ))

/-! ## Helper lemmas for the inductive step -/

/-- Strict positivity of `E g` when `g z > 0` everywhere. -/
private lemma E_pos_of_ptwise {g : (ι → Bool) → ℝ} (hg : ∀ z, 0 < g z) : 0 < E g := by
  rw [← E_const (ι := ι) 0]
  exact E_lt_of_le_of_lt (fun z => (hg z).le) (fun _ => false) (hg _)

/-- Pointwise parent noise identity: for `δ = (1 - ρ)/2`, `p₀ = (1 + T_ρ f₋)/2`, `p₁ = (1 + T_ρ
f₊)/2`,
`(1 + T_ρ f (update z i true))/2 = p₀ z + (1 - δ)(p₁ z - p₀ z)` and
`(1 + T_ρ f (update z i false))/2 = p₀ z + δ(p₁ z - p₀ z)`. -/
private lemma T_parent_probs (ρ : ℝ) (i : ι) (f : (ι → Bool) → ℝ) (z : ι → Bool) :
    let δ := (1 - ρ) / 2
    let p0 := (1 + T ρ (secMinus i f) z) / 2
    let p1 := (1 + T ρ (secPlus i f) z) / 2
    (1 + T ρ f (Function.update z i true)) / 2 = p0 + (1 - δ) * (p1 - p0) ∧
      (1 + T ρ f (Function.update z i false)) / 2 = p0 + δ * (p1 - p0) := by
  have hS : secS i f = fun w => (1 / 2 : ℝ) * (secPlus i f w + secMinus i f w) := by
    funext w; unfold secS secPlus secMinus; ring
  have hD : secD i f = fun w => (1 / 2 : ℝ) * (secPlus i f w - secMinus i f w) := by
    funext w; unfold secD secPlus secMinus; ring
  have hsub : T ρ (fun w => secPlus i f w - secMinus i f w) z =
      T ρ (secPlus i f) z - T ρ (secMinus i f) z := by
    have e : (fun w => secPlus i f w - secMinus i f w) =
        fun w => secPlus i f w + (-1 : ℝ) * secMinus i f w := by funext w; ring
    rw [e, T_add, T_smul]
    ring
  have hTS : T ρ (secS i f) z = (T ρ (secPlus i f) z + T ρ (secMinus i f) z) / 2 := by
    rw [hS, T_smul, T_add]; ring
  have hTD : T ρ (secD i f) z = (T ρ (secPlus i f) z - T ρ (secMinus i f) z) / 2 := by
    rw [hD, T_smul, hsub]; ring
  dsimp only
  rw [Compression.T_update_true, Compression.T_update_false, hTS, hTD]
  constructor <;> ring

/-- Equation (9.18) ((M) l. 2453-2456):
`E G((1 + T_ρ f)/2) = (E G(p₀) + E G(p₁))/2 + E (pairD δ p₀ p₁)`. -/
private lemma E_G_parent_eq (ρ : ℝ) (i : ι) (f : (ι → Bool) → ℝ) :
    let δ := (1 - ρ) / 2
    let p0 := fun z => (1 + T ρ (secMinus i f) z) / 2
    let p1 := fun z => (1 + T ρ (secPlus i f) z) / 2
    E (fun z => G ((1 + T ρ f z) / 2)) =
      (E (fun z => G (p0 z)) + E (fun z => G (p1 z))) / 2 + E (fun z => pairD δ (p0 z) (p1 z)) := by
  dsimp only
  have h1 := Compression.E_comp_T_eq (fun u => G ((1 + u) / 2)) ρ i f
  have h2 : (fun z => (G ((1 + (T ρ (secS i f) z + ρ * T ρ (secD i f) z)) / 2) +
        G ((1 + (T ρ (secS i f) z - ρ * T ρ (secD i f) z)) / 2)) / 2) =
      fun z => (1 / 2 : ℝ) * (G ((1 + T ρ (secMinus i f) z) / 2) + G ((1 + T ρ (secPlus i f) z) /
        2)) +
        pairD ((1 - ρ) / 2) ((1 + T ρ (secMinus i f) z) / 2) ((1 + T ρ (secPlus i f) z) / 2) := by
    funext z
    have hp := T_parent_probs ρ i f z
    dsimp only at hp
    rw [Compression.T_update_true, Compression.T_update_false] at hp
    rw [hp.1, hp.2]
    unfold pairD
    ring
  rw [h1, h2, E_add, E_smul, E_add]
  ring

open Classical in
/-- Extract `IsActive f i` from `i ∈ activeSet f`. -/
private lemma isActive_of_mem_activeSet {f : (ι → Bool) → ℝ} {i : ι} (hi : i ∈ activeSet f) :
    IsActive f i :=
  (Finset.mem_filter.mp hi).2

/-- Pointwise bounds `0 ≤ p₀(z) < p₁(z) ≤ 1` for an active coordinate `i` of an increasing Boolean
`f`
and `0 < ρ < 1` ((M) l. 2445-2447). -/
private lemma p0_lt_p1_of_active {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {f : (ι → Bool) → ℝ}
    (hB : IsBoolean f) (hmono : Monotone f) {i : ι} (hact : IsActive f i) (z : ι → Bool) :
    0 ≤ (1 + T ρ (secMinus i f) z) / 2 ∧
      (1 + T ρ (secMinus i f) z) / 2 < (1 + T ρ (secPlus i f) z) / 2 ∧
      (1 + T ρ (secPlus i f) z) / 2 ≤ 1 := by
  have hρabs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1.le⟩
  have hbm : IsBounded (secMinus i f) := isBounded_of_isBoolean (isBoolean_secMinus i hB)
  have hbp : IsBounded (secPlus i f) := isBounded_of_isBoolean (isBoolean_secPlus i hB)
  have hTm := abs_le.mp (abs_T_le_one hρabs hbm z)
  have hTp := abs_le.mp (abs_T_le_one hρabs hbp z)
  obtain ⟨w₀, hw₀⟩ := hact
  have hw₀_lt : secMinus i f w₀ < secPlus i f w₀ :=
    lt_of_le_of_ne (secMinus_le_secPlus i hmono w₀) hw₀.symm
  have hdiff_pos : 0 < T ρ (secPlus i f) z - T ρ (secMinus i f) z := by
    unfold T
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_pos' (fun w _ => ?_) ⟨w₀, Finset.mem_univ w₀, ?_⟩
    · rw [← mul_sub]
      refine mul_nonneg (Finset.prod_nonneg fun j _ => ?_) (sub_nonneg.mpr (secMinus_le_secPlus i
        hmono w))
      unfold kfac; split_ifs <;> linarith
    · rw [← mul_sub]
      refine mul_pos (Finset.prod_pos fun j _ => ?_) (sub_pos.mpr hw₀_lt)
      unfold kfac; split_ifs <;> linarith
  refine ⟨by linarith, by linarith, by linarith⟩
where
  isBounded_of_isBoolean {g : (ι → Bool) → ℝ} (hg : IsBoolean g) : IsBounded g :=
    fun x => by rcases hg x with h | h <;> simp [h]

/-- Cauchy-Schwarz inequality in the form used by (M) l. 2465-2468: if `0 < D(z)`, `0 < U(z)`, and
`c₀ * W(z)² < D(z) * U(z)` for every `z`, with `0 < c₀`, then `c₀ * (E W)² < (E D) * (E U)`. -/
private lemma E_mul_E_gt_of_ptwise {c0 : ℝ} (hc0 : 0 < c0) {D U W : (ι → Bool) → ℝ}
    (hD : ∀ z, 0 < D z) (hU : ∀ z, 0 < U z) (hpt : ∀ z, c0 * (W z) ^ 2 < D z * U z) :
    c0 * (E W) ^ 2 < E D * E U := by
  have z0 : ι → Bool := fun _ => false
  have hED : 0 < E D := E_pos_of_ptwise hD
  have hEU : 0 < E U := E_pos_of_ptwise hU
  set A := E D
  set B := E U
  set K := 2 * Real.sqrt (A * B * c0)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hK2 : K ^ 2 = 4 * A * B * c0 := by
    dsimp [K]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hpt_abs : ∀ z, K * |W z| < B * D z + A * U z := by
    intro z
    have hDz := hD z
    have hUz := hU z
    have hRHS_pos : 0 < B * D z + A * U z := by positivity
    have hsq : (K * |W z|) ^ 2 < (B * D z + A * U z) ^ 2 := by
      rw [mul_pow, sq_abs, hK2]
      have h1 : 4 * A * B * (c0 * W z ^ 2) < 4 * A * B * (D z * U z) :=
        mul_lt_mul_of_pos_left (hpt z) (by positivity)
      have h2 : 0 ≤ (B * D z - A * U z) ^ 2 := sq_nonneg _
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hRHS_pos.le hsq
  have hpos : K * E W < 2 * A * B := by
    have h := E_lt_of_le_of_lt (f := fun z => K * W z) (g := fun z => B * D z + A * U z)
      (fun z => (le_mul_of_le_of_nonneg (le_abs_self (W z)) hK0).trans (hpt_abs z).le)
      z0 ((le_mul_of_le_of_nonneg (le_abs_self (W z0)) hK0).trans_lt (hpt_abs z0))
    rw [E_smul, E_add, E_smul, E_smul] at h
    dsimp [A, B] at h ⊢
    linarith
  have hneg : K * (-E W) < 2 * A * B := by
    have h := E_lt_of_le_of_lt (f := fun z => K * (-W z)) (g := fun z => B * D z + A * U z)
      (fun z => (le_mul_of_le_of_nonneg (neg_le_abs (W z)) hK0).trans (hpt_abs z).le)
      z0 ((le_mul_of_le_of_nonneg (neg_le_abs (W z0)) hK0).trans_lt (hpt_abs z0))
    have hEneg : E (fun z => K * (-W z)) = K * (-E W) := by
      have e : (fun z => K * (-W z)) = fun z => (-K) * W z := by funext z; ring
      rw [e, E_smul]; ring
    rw [hEneg, E_add, E_smul, E_smul] at h
    dsimp [A, B] at h ⊢
    linarith
  have habs : K * |E W| < 2 * A * B := by
    rcases le_or_gt 0 (E W) with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h]; exact hneg
  have hsq : (K * |E W|) ^ 2 < (2 * A * B) ^ 2 :=
    pow_lt_pow_left₀ habs (by positivity) (by norm_num)
  rw [mul_pow, sq_abs, hK2] at hsq
  nlinarith [mul_pos hED hEU]
where
  le_mul_of_le_of_nonneg {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
    mul_le_mul_of_nonneg_left h hc

/-- Square-root Lipschitz inequality: for `0 ≤ Q₀ ≤ Q₁` and any `w₀, w₁ : ℝ`,
`√(Q₀² + w₀²) - √(Q₁² + w₁²) ≤ |w₁ - w₀|`. -/
private lemma sqrt_sq_add_sq_sub_le {Q0 Q1 w0 w1 : ℝ} (hQ0 : 0 ≤ Q0) (hQ : Q0 ≤ Q1) :
    Real.sqrt (Q0 ^ 2 + w0 ^ 2) - Real.sqrt (Q1 ^ 2 + w1 ^ 2) ≤ |w1 - w0| := by
  have h1 : Real.sqrt (Q0 ^ 2 + w1 ^ 2) ≤ Real.sqrt (Q1 ^ 2 + w1 ^ 2) := by
    apply Real.sqrt_le_sqrt
    nlinarith
  have h2 : Real.sqrt (Q0 ^ 2 + w0 ^ 2) ≤ Real.sqrt (Q0 ^ 2 + w1 ^ 2) + |w1 - w0| := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (Q0 ^ 2 + w1 ^ 2) + |w1 - w0|)]
    apply Real.sqrt_le_sqrt
    have h3 : |w1| ≤ Real.sqrt (Q0 ^ 2 + w1 ^ 2) := by
      rw [← Real.sqrt_sq (abs_nonneg w1), sq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg Q0])
    have h4 : |w1| * |w1 - w0| ≤ Real.sqrt (Q0 ^ 2 + w1 ^ 2) * |w1 - w0| :=
      mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    have h5 : w1 * (w0 - w1) ≤ |w1| * |w1 - w0| := by
      calc w1 * (w0 - w1) ≤ |w1 * (w0 - w1)| := le_abs_self _
        _ = |w1| * |w1 - w0| := by rw [abs_mul, abs_sub_comm]
    have h6 : (Real.sqrt (Q0 ^ 2 + w1 ^ 2) + |w1 - w0|) ^ 2 =
        Q0 ^ 2 + w1 ^ 2 + (w1 - w0) ^ 2 + 2 * (Real.sqrt (Q0 ^ 2 + w1 ^ 2) * |w1 - w0|) := by
      calc (Real.sqrt (Q0 ^ 2 + w1 ^ 2) + |w1 - w0|) ^ 2
          = Real.sqrt (Q0 ^ 2 + w1 ^ 2) ^ 2 + |w1 - w0| ^ 2 +
              2 * (Real.sqrt (Q0 ^ 2 + w1 ^ 2) * |w1 - w0|) := by ring
        _ = Q0 ^ 2 + w1 ^ 2 + (w1 - w0) ^ 2 + 2 * (Real.sqrt (Q0 ^ 2 + w1 ^ 2) * |w1 - w0|) := by
              rw [Real.sq_sqrt (by positivity), sq_abs]
    nlinarith
  linarith

/-! ## The three steps of the inductive argument ((M) Sec. 9.5, l. 2443-2535) -/

/-- Step 1 ((M) (9.18)-(9.20), l. 2443-2485): for increasing Boolean `f`, an active coordinate `i ∈
activeSet f`,
and `ρ` in the cell `c`, the normalized section expectations
`y = E G((1 + T_ρ f₊)/2) / ψ(ρ)` and `t = E G((1 + T_ρ f₋)/2) / ψ(ρ)` satisfy
`R_x(y, t) < E G((1 + T_ρ f)/2) / ψ(ρ)` (by (S6), (S1), and Cauchy-Schwarz). -/
theorem E_G_gt_Rx {c : Cell} (hs : CellSane c) (hs1 : PairInequality c) (hs6 : LinkageCell c)
    {ρ : ℝ} (hρ : InCell c ρ) {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hmono : Monotone f)
    {i : ι} (hi : i ∈ activeSet f) :
    let y := E (fun z => G ((1 + T ρ (secPlus i f) z) / 2)) / psi ρ
    let t := E (fun z => G ((1 + T ρ (secMinus i f) z) / 2)) / psi ρ
    Rx c ρ (fc f {i}) y t < E (fun z => G ((1 + T ρ f z) / 2)) / psi ρ := by
  have hact : IsActive f i := isActive_of_mem_activeSet hi
  clear hi
  intro y t
  obtain ⟨hr0, hr01, _, hal0, hal1, hLam, hmu, hd0, hd01, hd1⟩ := hs
  obtain ⟨hρ0, hρ1, hDr0, hDr1⟩ := hρ
  obtain ⟨hδ0, hδ1⟩ := hs6 ρ ⟨hρ0, hρ1, hDr0, hDr1⟩
  set δ := (1 - ρ) / 2
  set p0 : (ι → Bool) → ℝ := fun z => (1 + T ρ (secMinus i f) z) / 2
  set p1 : (ι → Bool) → ℝ := fun z => (1 + T ρ (secPlus i f) z) / 2
  set Dz : (ι → Bool) → ℝ := fun z => pairD δ (p0 z) (p1 z)
  set Uz : (ι → Bool) → ℝ := fun z => pairS (c.alpha : ℝ) (p0 z) (p1 z) + (c.Lam : ℝ) * Dz z
  set Wz : (ι → Bool) → ℝ := fun z => pairW (p0 z) (p1 z)
  have hLamR : (0 : ℝ) < (c.Lam : ℝ) := by exact_mod_cast hLam
  have hmuR : (0 : ℝ) < (c.mu : ℝ) := by exact_mod_cast hmu
  have hal0R : (0 : ℝ) < (c.alpha : ℝ) := by exact_mod_cast hal0
  have hal1R : (c.alpha : ℝ) < 1 := by exact_mod_cast hal1
  have hpsi : 0 < psi ρ := psi_pos (by rw [abs_of_pos hρ0]; exact hρ1)
  have hδ_pos : 0 < 4 * δ * (1 - δ) * (c.mu : ℝ) := by
    have h1 : 0 < δ := by dsimp [δ]; linarith
    have h2 : 0 < 1 - δ := by dsimp [δ]; linarith
    positivity
  have hpt : ∀ z, 0 < Dz z ∧ 0 < Uz z ∧ 4 * δ * (1 - δ) * (c.mu : ℝ) * (Wz z) ^ 2 < Dz z * Uz z :=
    by
    intro z
    obtain ⟨hp0, hp01, hp1⟩ := p0_lt_p1_of_active hρ0 hρ1 hB hmono hact z
    obtain ⟨hD_pos, hDS⟩ := hs1 δ (p0 z) (p1 z) hδ0 hδ1 hp0 hp01 hp1
    have hGp0 : 0 ≤ G (p0 z) := G_nonneg hp0 (hp01.le.trans hp1)
    have hGp1 : 0 ≤ G (p1 z) := G_nonneg (hp0.trans hp01.le) hp1
    have hS_nonneg : 0 ≤ pairS (c.alpha : ℝ) (p0 z) (p1 z) := by
      unfold pairS
      have : 0 ≤ 1 - (c.alpha : ℝ) := by linarith
      positivity
    refine ⟨hD_pos, by dsimp [Uz]; positivity, hDS⟩
  have hcs := E_mul_E_gt_of_ptwise hδ_pos (fun z => (hpt z).1) (fun z => (hpt z).2.1)
    (fun z => (hpt z).2.2)
  set r := Spec.D ρ
  set cρ := psi ρ
  set k := (r - 1) / (LG : ℝ)
  set mup := (c.mu : ℝ) * (r + 1) ^ 2
  set e := E Dz / cρ
  set Q := (c.alpha : ℝ) * y + (1 - (c.alpha : ℝ)) * t
  set v := fc f {i} - (k / 2) * (y - t)
  have hcρ_eq : cρ = r - 1 := rfl
  have he_mul : cρ * e = E Dz := mul_div_cancel₀ _ hpsi.ne'
  have hy_mul : cρ * y = E (fun z => G (p1 z)) := mul_div_cancel₀ _ hpsi.ne'
  have ht_mul : cρ * t = E (fun z => G (p0 z)) := mul_div_cancel₀ _ hpsi.ne'
  have hEU : E Uz = cρ * (Q + (c.Lam : ℝ) * e) := by
    have e1 : Uz = fun z => (c.alpha : ℝ) * G (p1 z) + (1 - (c.alpha : ℝ)) * G (p0 z) + (c.Lam : ℝ)
      * Dz z := by
      funext z; dsimp [Uz, pairS]
    rw [e1, E_add, E_add, E_smul, E_smul, E_smul, ← hy_mul, ← ht_mul, ← he_mul]
    dsimp [Q]; ring
  have hEp10 : E (fun z => p1 z - p0 z) = fc f {i} := by
    have e1 : (fun z => p1 z - p0 z) =
        fun z => (1 / 2 : ℝ) * T ρ (secPlus i f) z + (-1 / 2 : ℝ) * T ρ (secMinus i f) z := by
      funext z; dsimp [p1, p0]; ring
    obtain ⟨hEm, hEp⟩ := E_secMinus_and_secPlus i f
    rw [e1, E_add, E_smul, E_smul, E_T, E_T, hEp, hEm]
    ring
  have hg0_eq : (g0 : ℝ) = 2 * (LG : ℝ) := by unfold g0 LG; push_cast; ring
  have hLGR : (0 : ℝ) < (LG : ℝ) := by unfold LG; norm_num
  have hEW : E Wz = v := by
    have e1 : Wz = fun z => (p1 z - p0 z) + (-(1 / (g0 : ℝ))) * G (p1 z) + (1 / (g0 : ℝ)) * G (p0
      z) := by
      funext z; dsimp [Wz, pairW]; ring
    rw [e1, E_add, E_add, E_smul, E_smul, hEp10, ← hy_mul, ← ht_mul]
    dsimp [v, k]
    rw [hg0_eq, ← hcρ_eq]
    field_simp [hLGR.ne']
    ring
  have hs2_eq : 4 * δ * (1 - δ) * (c.mu : ℝ) = cρ ^ 2 * mup := by
    have h1 : 4 * δ * (1 - δ) = 1 - ρ ^ 2 := four_delta_mul_one_sub ρ
    have h2 : (r ^ 2 - 1) ^ 2 = 1 - ρ ^ 2 := by
      dsimp [r]
      rw [sq_D_sub_one, Real.sq_sqrt (by nlinarith)]
    rw [h1, ← h2]
    dsimp [mup, cρ, psi, r]
    ring
  rw [hs2_eq, hEW, ← he_mul, hEU] at hcs
  have heQ : mup * v ^ 2 < e * (Q + (c.Lam : ℝ) * e) := by
    have : cρ ^ 2 * (mup * v ^ 2) < cρ ^ 2 * (e * (Q + (c.Lam : ℝ) * e)) := by
      linear_combination hcs
    exact lt_of_mul_lt_mul_left this (by positivity)
  have hQ_nonneg : 0 ≤ Q := by
    have hy0 : 0 ≤ y := div_nonneg (by
      rw [← E_const (ι := ι) 0]
      exact E_mono fun z => G_nonneg ((p0_lt_p1_of_active hρ0 hρ1 hB hmono hact z).1.trans
        (p0_lt_p1_of_active hρ0 hρ1 hB hmono hact z).2.1.le) (p0_lt_p1_of_active hρ0 hρ1 hB hmono
          hact z).2.2) hpsi.le
    have ht0 : 0 ≤ t := div_nonneg (by
      rw [← E_const (ι := ι) 0]
      exact E_mono fun z => G_nonneg (p0_lt_p1_of_active hρ0 hρ1 hB hmono hact z).1
        ((p0_lt_p1_of_active hρ0 hρ1 hB hmono hact z).2.1.le.trans (p0_lt_p1_of_active hρ0 hρ1 hB
          hmono hact z).2.2)) hpsi.le
    dsimp [Q]
    have : 0 ≤ 1 - (c.alpha : ℝ) := by linarith
    positivity
  have he_pos : 0 < e := div_pos (E_pos_of_ptwise (fun z => (hpt z).1)) hpsi
  have hsqrt_lt : Real.sqrt (Q ^ 2 + 4 * (c.Lam : ℝ) * mup * v ^ 2) < Q + 2 * (c.Lam : ℝ) * e := by
    rw [Real.sqrt_lt' (by positivity)]
    have : 4 * (c.Lam : ℝ) * (mup * v ^ 2) < 4 * (c.Lam : ℝ) * (e * (Q + (c.Lam : ℝ) * e)) :=
      mul_lt_mul_of_pos_left heQ (by positivity)
    linear_combination this
  have hroot_lt : (Real.sqrt (Q ^ 2 + 4 * (c.Lam : ℝ) * mup * v ^ 2) - Q) / (2 * (c.Lam : ℝ)) < e
    := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hparent := E_G_parent_eq ρ i f
  have hparent_div : E (fun z => G ((1 + T ρ f z) / 2)) / cρ = (y + t) / 2 + e := by
    rw [hparent, ← hy_mul, ← ht_mul, ← he_mul]
    field_simp [hpsi.ne']
    ring
  rw [hparent_div]
  unfold Rx
  change (y + t) / 2 + (Real.sqrt (Q ^ 2 + 4 * (c.Lam : ℝ) * mup * v ^ 2) - Q) / (2 * (c.Lam : ℝ)) <
    (y + t) / 2 + e
  linarith [hroot_lt]

/-- Step 2 ((M) l. 2489-2503): under (S5) (`RootMono c`), `R_x(y, t)` is nondecreasing in `(y, t)`
on `[0, ∞)²`. -/
theorem Rx_mono {c : Cell} (hs : CellSane c) (hs5 : RootMono c) {ρ : ℝ} (hρ : InCell c ρ)
    (x : ℝ) {y0 y1 t0 t1 : ℝ} (hy0 : 0 ≤ y0) (hy : y0 ≤ y1) (ht0 : 0 ≤ t0) (ht : t0 ≤ t1) :
    Rx c ρ x y0 t0 ≤ Rx c ρ x y1 t1 := by
  obtain ⟨hr0, _, _, hal0, hal1, hLam, hmu, _, _, _⟩ := hs
  obtain ⟨hρ0, hρ1, hDr0, hDr1⟩ := hρ
  have hLamR : (0 : ℝ) < (c.Lam : ℝ) := by exact_mod_cast hLam
  have hmuR : (0 : ℝ) < (c.mu : ℝ) := by exact_mod_cast hmu
  have hal0R : (0 : ℝ) < (c.alpha : ℝ) := by exact_mod_cast hal0
  have hal1R : (c.alpha : ℝ) < 1 := by exact_mod_cast hal1
  have hr0R : (1 : ℝ) < (c.r0 : ℝ) := by exact_mod_cast hr0
  have hLGR : (0 : ℝ) < (LG : ℝ) := by unfold LG; norm_num
  set r := Spec.D ρ
  set s := r ^ 2 - 1
  have hs0 : 0 ≤ s := by dsimp [s]; nlinarith
  have hs1 : s ≤ (c.r1 : ℝ) ^ 2 - 1 := by dsimp [s]; nlinarith [D_nonneg ρ]
  have hroot := hs5 s hs0 hs1
  set k := (r - 1) / (LG : ℝ)
  set mup := (c.mu : ℝ) * (r + 1) ^ 2
  set Q0 := (c.alpha : ℝ) * y0 + (1 - (c.alpha : ℝ)) * t0
  set Q1 := (c.alpha : ℝ) * y1 + (1 - (c.alpha : ℝ)) * t1
  set v0 := x - (k / 2) * (y0 - t0)
  set v1 := x - (k / 2) * (y1 - t1)
  set γ := 2 * Real.sqrt ((c.Lam : ℝ) * mup)
  set w0 := γ * v0
  set w1 := γ * v1
  have hQ0 : 0 ≤ Q0 := by
    dsimp [Q0]; have : 0 ≤ 1 - (c.alpha : ℝ) := by linarith
    positivity
  have hQ01 : Q0 ≤ Q1 := by
    dsimp [Q0, Q1]; nlinarith
  have hw0_sq : 4 * (c.Lam : ℝ) * mup * v0 ^ 2 = w0 ^ 2 := by
    dsimp [w0, γ]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hw1_sq : 4 * (c.Lam : ℝ) * mup * v1 ^ 2 = w1 ^ 2 := by
    dsimp [w1, γ]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hlip := sqrt_sq_add_sq_sub_le (w0 := w0) (w1 := w1) hQ0 hQ01
  set dy := y1 - y0
  set dt := t1 - t0
  have hdy : 0 ≤ dy := sub_nonneg.mpr hy
  have hdt : 0 ≤ dt := sub_nonneg.mpr ht
  have hk_nonneg : 0 ≤ k := by dsimp [k]; exact div_nonneg (by linarith) hLGR.le
  have hγ_nonneg : 0 ≤ γ := by dsimp [γ]; positivity
  have hw_diff : |w1 - w0| ≤ γ * (k / 2) * (dy + dt) := by
    have e : w1 - w0 = -(γ * (k / 2)) * (dy - dt) := by dsimp [w1, w0, v1, v0, dy, dt]; ring
    rw [e, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hγk : (γ * (k / 2)) / (2 * (c.Lam : ℝ)) =
      (1 / 2) * ((s / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ))) := by
    dsimp [γ, k, mup, s]
    have hr1 : 0 ≤ r + 1 := by linarith
    have hsqrt_split : Real.sqrt ((c.Lam : ℝ) * ((c.mu : ℝ) * (r + 1) ^ 2)) =
        (r + 1) * (c.Lam : ℝ) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ)) := by
      have e : (c.Lam : ℝ) * ((c.mu : ℝ) * (r + 1) ^ 2) =
          ((r + 1) * (c.Lam : ℝ)) ^ 2 * ((c.mu : ℝ) / (c.Lam : ℝ)) := by
        field_simp [hLamR.ne']
      rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hsqrt_split]
    field_simp [hLGR.ne', hLamR.ne']
    ring
  have hQ_diff : Q1 - Q0 ≤ max (c.alpha : ℝ) (1 - (c.alpha : ℝ)) * (dy + dt) := by
    have e : Q1 - Q0 = (c.alpha : ℝ) * dy + (1 - (c.alpha : ℝ)) * dt := by
      dsimp [Q1, Q0, dy, dt]
      ring
    rw [e, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hdy)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hdt)
  have hdiv1 : (Real.sqrt (Q0 ^ 2 + w0 ^ 2) - Real.sqrt (Q1 ^ 2 + w1 ^ 2)) / (2 * (c.Lam : ℝ)) ≤
      (1 / 2) * ((s / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ))) * (dy + dt) := by
    calc (Real.sqrt (Q0 ^ 2 + w0 ^ 2) - Real.sqrt (Q1 ^ 2 + w1 ^ 2)) / (2 * (c.Lam : ℝ))
        ≤ (γ * (k / 2) * (dy + dt)) / (2 * (c.Lam : ℝ)) :=
          div_le_div_of_nonneg_right (hlip.trans hw_diff) (by positivity)
      _ = ((γ * (k / 2)) / (2 * (c.Lam : ℝ))) * (dy + dt) := by ring
      _ = (1 / 2) * ((s / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ))) * (dy + dt) := by rw
        [hγk]
  have hdiv2 : (Q1 - Q0) / (2 * (c.Lam : ℝ)) ≤
      (1 / 2) * (max (c.alpha : ℝ) (1 - (c.alpha : ℝ)) / (c.Lam : ℝ)) * (dy + dt) := by
    calc (Q1 - Q0) / (2 * (c.Lam : ℝ))
        ≤ (max (c.alpha : ℝ) (1 - (c.alpha : ℝ)) * (dy + dt)) / (2 * (c.Lam : ℝ)) :=
          div_le_div_of_nonneg_right hQ_diff (by positivity)
      _ = (1 / 2) * (max (c.alpha : ℝ) (1 - (c.alpha : ℝ)) / (c.Lam : ℝ)) * (dy + dt) := by ring
  have hpos_prod : 0 ≤ (1 / 2) * (1 - max (c.alpha : ℝ) (1 - (c.alpha : ℝ)) / (c.Lam : ℝ) -
      (s / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ))) * (dy + dt) :=
    mul_nonneg (mul_nonneg (by norm_num) hroot.le) (add_nonneg hdy hdt)
  have hcomb : (y0 + t0) / 2 + (Real.sqrt (Q0 ^ 2 + w0 ^ 2) - Q0) / (2 * (c.Lam : ℝ)) ≤
      (y1 + t1) / 2 + (Real.sqrt (Q1 ^ 2 + w1 ^ 2) - Q1) / (2 * (c.Lam : ℝ)) := by
    have hyt : (y1 + t1) / 2 - (y0 + t0) / 2 = (1 / 2) * (dy + dt) := by dsimp [dy, dt]; ring
    linear_combination hdiv1 + hdiv2 + hpos_prod - hyt
  have hRx0 : Rx c ρ x y0 t0 =
      (y0 + t0) / 2 + (Real.sqrt (Q0 ^ 2 + w0 ^ 2) - Q0) / (2 * (c.Lam : ℝ)) := by
    unfold Rx
    dsimp [Q0, v0, k, mup, r]
    rw [hw0_sq]
  have hRx1 : Rx c ρ x y1 t1 =
      (y1 + t1) / 2 + (Real.sqrt (Q1 ^ 2 + w1 ^ 2) - Q1) / (2 * (c.Lam : ℝ)) := by
    unfold Rx
    dsimp [Q1, v1, k, mup, r]
    rw [hw1_sq]
  rw [hRx0, hRx1]
  exact hcomb

/-- Step 3 ((M) l. 2504-2535): under (S2) (`ProfilePos c`) and (S3) (`Closure c`), for `ρ` in `c`
and
`(m, x) ∈ Ω`, `B̂(m) ≤ R_x(B̂(m + x), B̂(m - x))`. -/
theorem Bhat_le_Rx {c : Cell} (hs : CellSane c) (hs2 : ProfilePos c) (hs3 : Closure c)
    {ρ : ℝ} (hρ : InCell c ρ) {m x : ℝ} (hΩ : InOmega m x) :
    Bhat c m ≤ Rx c ρ x (Bhat c (m + x)) (Bhat c (m - x)) := by
  have _ := hs2
  obtain ⟨_, _, _, _, _, hLam, hmu, _, _, _⟩ := hs
  obtain ⟨_, _, hDr0, hDr1⟩ := hρ
  have hLamR : (0 : ℝ) < (c.Lam : ℝ) := by exact_mod_cast hLam
  have hmuR : (0 : ℝ) < (c.mu : ℝ) := by exact_mod_cast hmu
  set r := Spec.D ρ
  set k := (r - 1) / (LG : ℝ)
  set mup := (c.mu : ℝ) * (r + 1) ^ 2
  set y := Bhat c (m + x)
  set t := Bhat c (m - x)
  set Q := (c.alpha : ℝ) * y + (1 - (c.alpha : ℝ)) * t
  set v := x - (k / 2) * (y - t)
  set u := x ^ 2 * Ac c m x
  have havg : (y + t) / 2 = Bhat c m - u := Bhat_avg c m x
  have hdiff : y - t = 2 * x * Cc c m x := Bhat_diff c m x
  have hQ_eq : Q = Bhat c m - u + (2 * (c.alpha : ℝ) - 1) * x * Cc c m x := Bhat_weighted c m x
  have hv_eq : v = x * (1 - k * Cc c m x) := by
    dsimp [v]; rw [hdiff]; ring
  have hclos := hs3 r m x hDr0 hDr1 hΩ
  have hquad : (Q + 2 * (c.Lam : ℝ) * u) ^ 2 ≤ Q ^ 2 + 4 * (c.Lam : ℝ) * mup * v ^ 2 := by
    have h1 : x ^ 2 * closureLHS c m x ≤ x ^ 2 * closureRHS c r m x :=
      mul_le_mul_of_nonneg_left hclos (sq_nonneg x)
    have eL : (Q + 2 * (c.Lam : ℝ) * u) ^ 2 - Q ^ 2 = 4 * (c.Lam : ℝ) * (x ^ 2 * closureLHS c m x)
      := by
      rw [hQ_eq]; dsimp [u, closureLHS]; ring
    have eR : 4 * (c.Lam : ℝ) * mup * v ^ 2 = 4 * (c.Lam : ℝ) * (x ^ 2 * closureRHS c r m x) := by
      rw [hv_eq]; dsimp [mup, k, closureRHS]; ring
    nlinarith
  have hle_sqrt : Q + 2 * (c.Lam : ℝ) * u ≤ Real.sqrt (Q ^ 2 + 4 * (c.Lam : ℝ) * mup * v ^ 2) := by
    rcases le_or_gt (Q + 2 * (c.Lam : ℝ) * u) 0 with hnp | hpos
    · exact hnp.trans (Real.sqrt_nonneg _)
    · rw [Real.le_sqrt hpos.le (by positivity)]
      exact hquad
  have hu_le : u ≤ (Real.sqrt (Q ^ 2 + 4 * (c.Lam : ℝ) * mup * v ^ 2) - Q) / (2 * (c.Lam : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  unfold Rx
  change Bhat c m ≤ (y + t) / 2 + (Real.sqrt (Q ^ 2 + 4 * (c.Lam : ℝ) * mup * v ^ 2) - Q) / (2 *
    (c.Lam : ℝ))
  linarith

/-! ## (M) Proposition 9.6 (l. 2425-2432) -/

/-- Boundedness of mean `|E f| ≤ 1` for a Boolean function `f`. -/
private lemma abs_E_le_one_of_isBoolean {f : (ι → Bool) → ℝ} (hB : IsBoolean f) : |E f| ≤ 1 := by
  have hbd : IsBounded f := fun x => by rcases hB x with h | h <;> simp [h]
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · rw [← E_const (ι := ι) (-1)]
    exact E_mono fun x => (abs_le.mp (hbd x)).1
  · rw [← E_const (ι := ι) 1]
    exact E_mono fun x => (abs_le.mp (hbd x)).2

/-- **(M) Proposition 9.6** (l. 2425-2432): for a cell `c` satisfying `CellConds c`, `ρ` in `c`, and
every
increasing Boolean function `f` on `ι → Bool`,
`ψ(ρ) B̂(E f) ≤ E G((1 + T_ρ f)/2)`, with strict inequality unless `f` is constant or a dictator. -/
theorem prop96 {c : Cell} (hc : CellConds.{u} c) {ρ : ℝ} (hρ : InCell c ρ)
    {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hmono : Monotone f) :
    psi ρ * Bhat c (E f) ≤ E (fun x => G ((1 + T ρ f x) / 2)) ∧
      (¬ IsConst f → ¬ IsDictator f →
        psi ρ * Bhat c (E f) < E (fun x => G ((1 + T ρ f x) / 2))) := by
  have hpsi : 0 < psi ρ := by
    apply psi_pos
    rw [abs_of_pos hρ.1]
    exact hρ.2.1
  suffices H : ∀ n : ℕ, ∀ g : (ι → Bool) → ℝ, (activeSet g).card = n → IsBoolean g → Monotone g →
      psi ρ * Bhat c (E g) ≤ E (fun x => G ((1 + T ρ g x) / 2)) ∧
        (¬ IsConst g → ¬ IsDictator g →
          psi ρ * Bhat c (E g) < E (fun x => G ((1 + T ρ g x) / 2))) from
    H (activeSet f).card f rfl hB hmono
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro g hcard hgB hgmono
    by_cases h3 : n ≤ 3
    · rw [← hcard] at h3
      exact hc.s4 g ρ hρ hgB hgmono h3
    · have h4 : 4 ≤ n := Nat.lt_of_not_ge h3
      rw [← hcard] at h4
      obtain ⟨i, hi, hx0, hxb, hEm, hEp⟩ := exists_active_coord_le_bcap hgB hgmono h4
      obtain ⟨hcard_m, hcard_p⟩ := card_activeSet_sec_lt hi
      rw [hcard] at hcard_m hcard_p
      have ihm := (ih (activeSet (secMinus i g)).card hcard_m (secMinus i g) rfl
        (isBoolean_secMinus i hgB) (monotone_secMinus i hgmono)).1
      have ihp := (ih (activeSet (secPlus i g)).card hcard_p (secPlus i g) rfl
        (isBoolean_secPlus i hgB) (monotone_secPlus i hgmono)).1
      rw [hEm] at ihm
      rw [hEp] at ihp
      have hm_abs : |E g| ≤ 1 := abs_E_le_one_of_isBoolean hgB
      obtain ⟨hΩ, hmp_abs, hmm_abs⟩ := inOmega_of_le_bcap hm_abs hx0.le hxb
      obtain ⟨hmp_lo, hmp_hi⟩ := abs_le.mp hmp_abs
      obtain ⟨hmm_lo, hmm_hi⟩ := abs_le.mp hmm_abs
      have hBp0 : 0 ≤ Bhat c (E g + fc g {i}) := Bhat_nonneg hc.s2 hmp_lo hmp_hi
      have hBm0 : 0 ≤ Bhat c (E g - fc g {i}) := Bhat_nonneg hc.s2 hmm_lo hmm_hi
      set y := E (fun z => G ((1 + T ρ (secPlus i g) z) / 2)) / psi ρ
      set t := E (fun z => G ((1 + T ρ (secMinus i g) z) / 2)) / psi ρ
      have hy : Bhat c (E g + fc g {i}) ≤ y :=
        (le_div_iff₀' hpsi).mpr ihp
      have ht : Bhat c (E g - fc g {i}) ≤ t :=
        (le_div_iff₀' hpsi).mpr ihm
      have hstep1 := E_G_gt_Rx hc.sane hc.s1 hc.s6 hρ hgB hgmono hi
      have hstep2 := Rx_mono hc.sane hc.s5 hρ (fc g {i}) hBp0 hy hBm0 ht
      have hstep3 := Bhat_le_Rx hc.sane hc.s2 hc.s3 hρ hΩ
      have hlt_div : Bhat c (E g) < E (fun z => G ((1 + T ρ g z) / 2)) / psi ρ :=
        (hstep3.trans hstep2).trans_lt hstep1
      have hlt : psi ρ * Bhat c (E g) < E (fun z => G ((1 + T ρ g z) / 2)) :=
        (lt_div_iff₀' hpsi).mp hlt_div
      exact ⟨hlt.le, fun _ _ => hlt⟩

end QStab.Sec9
