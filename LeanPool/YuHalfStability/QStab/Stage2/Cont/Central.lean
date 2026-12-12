/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.
-- Long proofs were split into smaller lemmas.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Edge
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cube
public import LeanPool.YuHalfStability.QStab.Stage1.FourierFacts

/-!
# Section 10.5: the central band at mean zero (Lemmas 10.11–10.14 and Proposition 10.10)

Contracts and assembly proofs for `(M)` Section 10.5 (`refs/M/qstability_below_one_v6.txt`,
l. 3580–3798; `(C)` l. 577–586), conditional only on `ScalarHyp ρ` (and therefore independent
of `CertIface.lean`):
* **Lemma 10.11** (`energy_bound_main`, `energy_bound_10_7`, `energy_bound_10_8`, l. 3590–3628):
  for `g = F(T_ρ f)` with `E(T_ρ f) ≤ K(ρ)`,
  `Var g + H_0(g) + Φ̂(ρ, l(g)) ≤ K(ρ)`, hence `(10.7)` and `(10.8)`.
* **Lemma 10.12** (`split_variance_gain`, l. 3647–3687): `C_0 V_0(ρ, g) ≤ Var g - M(ρ)`, with
  equality only if `|T_ρ f(x)| = ρ` for all `x`.
* **Lemma 10.13** (`mean_bound_pointwise`, `mean_bound`, l. 3690–3701): `|R(ρ, x)| ≤ k_0 |Θ(ρ, x)|`
  on `(-1, 1)` (proved here from `ScalarHyp.KA` and parity), hence `|E g| ≤ k_0 √(V_0(ρ, g))`.
* **Lemma 10.14** (`first_level_spread`, l. 3703–3747): `w_1 - l ≤ W / (2 w_1)` and
  `√W ≤ √V_0 + c(g) √(w_1 H_0)`.
* **Spread absorption** (`absorb_spread`, `(10.10)` l. 3753–3784) and **Proposition 10.10**
  (`prop_10_10`, l. 3581–3583, 3749–3798, proved here without `sorry` from Lemmas 10.11, 10.12,
  `absorb_spread`, and `isDictator_of_abs_T_eq`).
-/

@[expose] public section

namespace QStab.Cont

open Finset Set Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Helper lemmas for expectations on the cube -/

private theorem E_sq_le (X : (ι → Bool) → ℝ) : (E X) ^ 2 ≤ E (fun x => X x ^ 2) := by
  have h := FF.E_mul_sq_le X (fun _ => 1)
  simpa [E_const] using h

private theorem abs_E_le_E_abs (X : (ι → Bool) → ℝ) : |E X| ≤ E (fun x => |X x|) := by
  rw [abs_le]
  refine ⟨?_, E_mono fun x => le_abs_self (X x)⟩
  rw [← FF.E_neg]
  exact E_mono fun x => neg_abs_le (X x)

private theorem E_R_eq_E_F_T {f : (ι → Bool) → ℝ} (hbal : E f = 0) (ρ : ℝ) :
    E (fun x => R ρ (T ρ f x)) = E (fun x => F (T ρ f x)) := by
  have h1 : (fun x => R ρ (T ρ f x)) = fun x => F (T ρ f x) - alpha ρ * T ρ f x := rfl
  rw [h1, FF.E_sub, E_smul, E_T, hbal, mul_zero, sub_zero]

private theorem E_Theta_eq {f : (ι → Bool) → ℝ} (ρ : ℝ) :
    E (fun x => Theta ρ (T ρ f x)) = E (fun x => F (T ρ f x) ^ 2) - M ρ := by
  have h1 : (fun x => Theta ρ (T ρ f x)) = fun x => F (T ρ f x) ^ 2 - M ρ := rfl
  rw [h1, FF.E_sub, E_const]

private theorem E_Theta_sq_eq_V0 {f : (ι → Bool) → ℝ} (ρ : ℝ) :
    E (fun x => Theta ρ (T ρ f x) ^ 2) = V0 ρ (fun x => F (T ρ f x)) := rfl

private theorem E_Z_eq_zero {f : (ι → Bool) → ℝ} {ρ : ℝ}
    (hD : E (fun x => Spec.D (T ρ f x)) = Spec.D ρ) :
    E (fun x => Z ρ (T ρ f x)) = 0 := by
  have h1 : (fun x => Z ρ (T ρ f x)) = fun x => lam ρ * (Spec.D (T ρ f x) - Spec.D ρ) := rfl
  rw [h1, E_smul, FF.E_sub, hD, E_const, sub_self, mul_zero]

private theorem Q_pos_of_abs_ne {ρ x : ℝ} (hs : ScalarHyp ρ) (hx : |x| < 1) (hne : |x| ≠ ρ) :
    0 < Q ρ x := by
  have hmem : |x| ∈ Ico (0 : ℝ) 1 := ⟨abs_nonneg x, hx⟩
  have hpos : 0 < Q ρ |x| := hs.V2 |x| hmem hne
  rcases le_or_gt 0 x with h0 | h0
  · rwa [abs_of_nonneg h0] at hpos
  · rwa [abs_of_neg h0, Q_even ρ hx] at hpos

private theorem Q_nonneg_of_abs_lt_one {ρ x : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hs : ScalarHyp ρ)
    (hx : |x| < 1) : 0 ≤ Q ρ x := by
  by_cases hne : |x| = ρ
  · rcases abs_cases x with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · have h1 : x = ρ := by linarith
      rw [h1]
      exact (Qw_self (varpi ρ) hρ.1.ne').ge
    · have h1 : x = -ρ := by linarith
      rw [h1, Q_even ρ (by rw [abs_of_pos hρ.1]; exact hρ.2)]
      exact (Qw_self (varpi ρ) hρ.1.ne').ge
  · exact (Q_pos_of_abs_ne hs hx hne).le

/-! ## Lemma 10.11: the energy bound (`(M)` l. 3590–3628) -/

/-- `(M)` Lemma 10.11 first claim (l. 3592): for balanced Boolean `f`, `ρ ∈ (0, 1)` satisfying
`ScalarHyp ρ`, and `E(T_ρ f) ≤ K(ρ)`, the transformed function `g = F(T_ρ f)` satisfies
`Var g + H_0(g) + Φ̂(ρ, l(g)) ≤ K(ρ)`. -/
theorem energy_bound_main {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hs : ScalarHyp ρ) (hE : energy (T ρ f) ≤ K ρ) :
    let g := fun x => F (T ρ f x)
    Var g + H0 g + PhiHat ρ (maxL1 g) ≤ K ρ := by
  intro g
  have hd : ∀ x, |T ρ f x| < 1 := abs_T_lt_one hB hbal hρ
  have hcoord : ∀ i : ι, E (fun x => secD i g x ^ 2) +
      E (fun x => PhiHat ρ (secD i g x ^ 2)) ≤
      E (fun x => secD i (T ρ f) x * secD i (fun y => phi (T ρ f y)) x) := by
    intro i
    rw [← E_add]
    exact E_mono (secD_F_sq_add_PhiHat_le hd hs.tangent i)
  have hsum : (∑ i : ι, E (fun x => secD i g x ^ 2)) +
      (∑ i : ι, E (fun x => PhiHat ρ (secD i g x ^ 2))) ≤ energy (T ρ f) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hcoord i
  have h1 : Var g + H0 g ≤ ∑ i : ι, E (fun x => secD i g x ^ 2) :=
    Var_add_H0_le_sum_E_secD_sq g
  have : Nonempty ι := nonempty_of_isBoolean_balanced hB hbal
  obtain ⟨iStar, hiStar⟩ := exists_fc_singleton_sq_eq_maxL1 g
  have h2 : PhiHat ρ (maxL1 g) ≤ ∑ i : ι, E (fun x => PhiHat ρ (secD i g x ^ 2)) := by
    calc PhiHat ρ (maxL1 g)
        = PhiHat ρ (fc g {iStar} ^ 2) := by rw [hiStar]
      _ ≤ PhiHat ρ (E (fun x => secD iStar g x ^ 2)) :=
          PhiHat_mono hs.pstar_nonneg (fc_singleton_sq_le_E_secD_sq iStar g)
      _ ≤ E (fun x => PhiHat ρ (secD iStar g x ^ 2)) :=
          jensen_cube (PhiHat_convexOn ρ) _
      _ ≤ ∑ i : ι, E (fun x => PhiHat ρ (secD i g x ^ 2)) := by
          refine Finset.single_le_sum
            (f := fun i => E (fun x => PhiHat ρ (secD i g x ^ 2))) (fun i _ => ?_)
            (Finset.mem_univ iStar)
          rw [← E_const (ι := ι) 0]
          exact E_mono fun x => PhiHat_nonneg ρ _
  linarith

/-- `(M)` Lemma 10.11 `(10.7)` (l. 3597): `Var g - M(ρ) + H_0(g) ≤ Φ(M(ρ))`. -/
theorem energy_bound_10_7 {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hs : ScalarHyp ρ) (hE : energy (T ρ f) ≤ K ρ) :
    let g := fun x => F (T ρ f x)
    Var g - M ρ + H0 g ≤ PhiM ρ := by
  intro g
  have hm : Var g + H0 g + PhiHat ρ (maxL1 g) ≤ K ρ := energy_bound_main hB hbal hρ hs hE
  have hnn := PhiHat_nonneg ρ (maxL1 g)
  have hK := K_eq_M_add_PhiM ρ
  linarith

/-- `(M)` Lemma 10.11 `(10.8)` (l. 3598):
`(1 + p_*(ρ)) (Var g - M(ρ)) + (1 - p_*(ρ)) H_0(g) - p_*(ρ) (w_1(g) - l(g)) ≤ 0`. -/
theorem energy_bound_10_8 {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hs : ScalarHyp ρ) (hE : energy (T ρ f) ≤ K ρ) :
    let g := fun x => F (T ρ f x)
    (1 + pstar ρ) * (Var g - M ρ) + (1 - pstar ρ) * H0 g - pstar ρ * (W1 g - maxL1 g) ≤ 0 := by
  intro g
  have hm : Var g + H0 g + PhiHat ρ (maxL1 g) ≤ K ρ := energy_bound_main hB hbal hρ hs hE
  have hlin := PhiHat_ge_linear ρ (maxL1 g)
  have hK := K_eq_M_add_PhiM ρ
  have hid : pstar ρ * (maxL1 g - M ρ) =
      pstar ρ * (Var g - M ρ) - pstar ρ * H0 g - pstar ρ * (W1 g - maxL1 g) := by
    unfold H0; ring
  linarith

/-! ## Lemma 10.12: split variance gain (`(M)` l. 3647–3687) -/

/-- `(M)` Lemma 10.12 (Split variance gain, l. 3647–3687): under `ScalarHyp ρ` and the crossing
conditions `E D(T_ρ f) = D(ρ)` and `E(T_ρ f) ≤ K(ρ)`, for `g = F(T_ρ f)` we have
`C_0 V_0(ρ, g) ≤ Var g - M(ρ)`, with equality only if `|T_ρ f(x)| = ρ` for all `x`. -/
theorem split_variance_gain {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hs : ScalarHyp ρ)
    (hD : E (fun x => Spec.D (T ρ f x)) = Spec.D ρ) (hE : energy (T ρ f) ≤ K ρ) :
    let g := fun x => F (T ρ f x)
    (C0 : ℝ) * V0 ρ g ≤ Var g - M ρ ∧
      (Var g - M ρ = (C0 : ℝ) * V0 ρ g → ∀ x, |T ρ f x| = ρ) := by
  intro g
  set d := T ρ f with hd_def
  have hd : ∀ x, |d x| < 1 := abs_T_lt_one hB hbal hρ
  have hER : E (fun x => R ρ (d x)) = E g := E_R_eq_E_F_T hbal ρ
  have hETh : E (fun x => Theta ρ (d x)) = E (fun x => g x ^ 2) - M ρ := E_Theta_eq ρ
  have hEZ : E (fun x => Z ρ (d x)) = 0 := E_Z_eq_zero hD
  have hQ_nn : ∀ x, 0 ≤ Q ρ (d x) := fun x => Q_nonneg_of_abs_lt_one hρ hs (hd x)
  -- Step 1: pointwise bound on P0 and tail probability π ≤ π_0
  let P : (ι → Bool) → Prop := fun x => |d x| < (xstar : ℝ)
  have hP0_pt : ∀ x, (if P x then (0 : ℝ) else 1) * (PhiM ρ / (pi0 : ℝ)) ≤ P0 ρ (d x) := by
    intro x
    by_cases hPx : P x
    · rw [ite_eq_left hPx, zero_mul]
      have hvp : varpi (d x) = (wMain : ℝ) := ite_eq_left hPx
      have hQ := hQ_nn x
      have hid : P0 ρ (d x) = Q ρ (d x) + (C0 : ℝ) * Theta ρ (d x) ^ 2 +
          (beta : ℝ) * R ρ (d x) ^ 2 := by
        unfold P0 Q Qw
        rw [hvp]
        norm_num [wMain, C0, beta]
        ring
      rw [hid]
      have : (0 : ℝ) ≤ (C0 : ℝ) * Theta ρ (d x) ^ 2 := by norm_num [C0]; positivity
      have : (0 : ℝ) ≤ (beta : ℝ) * R ρ (d x) ^ 2 := by norm_num [beta]; positivity
      linarith
    · rw [ite_eq_right hPx, one_mul]
      have hge : (xstar : ℝ) ≤ |d x| := not_lt.mp hPx
      have hV1 := hs.V1 |d x| ⟨hge, hd x⟩
      rcases le_or_gt 0 (d x) with h0 | h0
      · rwa [abs_of_nonneg h0] at hV1
      · rwa [abs_of_neg h0, P0_even ρ (hd x)] at hV1
  have hEP0_le : E (fun x => P0 ρ (d x)) ≤ Var g - M ρ := by
    have h1 : E (fun x => P0 ρ (d x)) =
        E (fun x => Theta ρ (d x)) - E (fun x => R ρ (d x) ^ 2) + E (fun x => Z ρ (d x)) := by
      unfold P0
      rw [FF.E_congr (fun x => by ring : ∀ x, Theta ρ (d x) - R ρ (d x) ^ 2 + Z ρ (d x) =
        (Theta ρ (d x) - R ρ (d x) ^ 2) + Z ρ (d x)), E_add, FF.E_sub]
    have hcs := E_sq_le (fun x => R ρ (d x))
    rw [hER] at hcs
    unfold Var
    linarith
  have h107 := energy_bound_10_7 hB hbal hρ hs hE
  have hH0 := H0_nonneg g
  have hπ : E (fun x => if P x then (0 : ℝ) else 1) ≤ (pi0 : ℝ) := by
    have hle1 : E (fun x => (if P x then (0 : ℝ) else 1) * (PhiM ρ / (pi0 : ℝ))) ≤
        E (fun x => P0 ρ (d x)) := E_mono hP0_pt
    have hle2 : E (fun x => (if P x then (0 : ℝ) else 1) * (PhiM ρ / (pi0 : ℝ))) =
        (PhiM ρ / (pi0 : ℝ)) * E (fun x => if P x then (0 : ℝ) else 1) := by
      rw [← E_smul]
      exact FF.E_congr fun x => mul_comm _ _
    have hPhiM := hs.PhiM_pos
    have hpi0 : (0 : ℝ) < (pi0 : ℝ) := by norm_num [pi0]
    have hdiv : 0 < PhiM ρ / (pi0 : ℝ) := div_pos hPhiM hpi0
    have hle3 : (PhiM ρ / (pi0 : ℝ)) * E (fun x => if P x then (0 : ℝ) else 1) ≤
        (PhiM ρ / (pi0 : ℝ)) * (pi0 : ℝ) := by
      rw [div_mul_cancel₀ _ hpi0.ne']
      dsimp only at h107
      linarith
    exact le_of_mul_le_mul_left hle3 hdiv
  -- Step 2: split Cauchy-Schwarz bound
  have hβ : (0 : ℝ) < (beta : ℝ) := by norm_num [beta]
  have hsplit := weighted_cs_split P (fun x => R ρ (d x)) hβ hπ
  have hvp_eq : ∀ x, (if P x then 1 + (beta : ℝ) else (1 + 1 / (beta : ℝ)) * (pi0 : ℝ)) =
      varpi (d x) := by
    intro x
    unfold varpi P
    split_ifs <;> norm_num [beta, pi0, wMain, wTail]
  have hsplit' : (E g) ^ 2 ≤ E (fun x => varpi (d x) * R ρ (d x) ^ 2) := by
    rw [← hER]
    refine hsplit.trans (le_of_eq (FF.E_congr fun x => by rw [hvp_eq x]))
  -- Step 3: conclude Var g - M ρ ≥ C0 * V0 + E[Q(d)]
  have hQ_decomp : E (fun x => Theta ρ (d x)) - E (fun x => varpi (d x) * R ρ (d x) ^ 2) +
      E (fun x => Z ρ (d x)) = (C0 : ℝ) * V0 ρ g + E (fun x => Q ρ (d x)) := by
    have hpt : ∀ x, (Theta ρ (d x) - varpi (d x) * R ρ (d x) ^ 2) + Z ρ (d x) =
        (C0 : ℝ) * Theta ρ (d x) ^ 2 + Q ρ (d x) := by
      intro x; unfold Q Qw; ring
    have hL := FF.E_congr hpt
    rw [E_add, FF.E_sub, E_add, E_smul, E_Theta_sq_eq_V0] at hL
    exact hL
  have hVG_ge : (C0 : ℝ) * V0 ρ g + E (fun x => Q ρ (d x)) ≤ Var g - M ρ := by
    unfold Var
    linarith
  have hEQ_nn : 0 ≤ E (fun x => Q ρ (d x)) := FF.E_nonneg hQ_nn
  refine ⟨by linarith, fun heq x => ?_⟩
  by_contra hne
  have hQ_pos : 0 < Q ρ (d x) := Q_pos_of_abs_ne hs (hd x) hne
  have hEQ_pos : 0 < E (fun y => Q ρ (d y)) := by
    rw [← E_const (ι := ι) 0]
    exact E_lt_of_le_of_lt hQ_nn x hQ_pos
  linarith

/-! ## Lemma 10.13: mean bound (`(M)` l. 3690–3701) -/

/-- Pointwise mean bound on `(-1, 1)` (`(M)` Lemma 10.13, l. 3690–3700):
`|R(ρ, x)| ≤ k_0 |Θ(ρ, x)|` for all `x ∈ (-1, 1)`, proved from `ScalarHyp.KA` and parity. -/
theorem mean_bound_pointwise {ρ x : ℝ} (hs : ScalarHyp ρ) (hx : |x| < 1) :
    |R ρ x| ≤ (k0 : ℝ) * |Theta ρ x| := by
  rcases le_or_gt 0 x with h0 | h0
  · exact hs.KA x ⟨h0, (abs_lt.mp hx).2⟩
  · have hnx : -x ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith [(abs_lt.mp hx).1]⟩
    have h := hs.KA (-x) hnx
    rw [R_odd ρ hx, abs_neg, Theta_even ρ hx] at h
    exact h

/-- `(M)` Lemma 10.13 second claim (l. 3690, 3701): for balanced Boolean `f`, `ρ ∈ (0, 1)`,
and `g = F(T_ρ f)`, `|E g| ≤ k_0 √(V_0(ρ, g))`. -/
theorem mean_bound {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hs : ScalarHyp ρ) :
    let g := fun x => F (T ρ f x)
    |E g| ≤ (k0 : ℝ) * Real.sqrt (V0 ρ g) := by
  intro g
  have hd : ∀ x, |T ρ f x| < 1 := abs_T_lt_one hB hbal hρ
  have hER : E (fun x => R ρ (T ρ f x)) = E g := E_R_eq_E_F_T hbal ρ
  have h1 : |E g| ≤ E (fun x => |R ρ (T ρ f x)|) := by
    rw [← hER]
    exact abs_E_le_E_abs _
  have h2 : E (fun x => |R ρ (T ρ f x)|) ≤ (k0 : ℝ) * E (fun x => |Theta ρ (T ρ f x)|) := by
    rw [← E_smul]
    exact E_mono fun x => mean_bound_pointwise hs (hd x)
  have hETh_nn : 0 ≤ E (fun x => |Theta ρ (T ρ f x)|) :=
    FF.E_nonneg fun x => abs_nonneg _
  have hcs : E (fun x => |Theta ρ (T ρ f x)|) ^ 2 ≤ V0 ρ g := by
    have h := E_sq_le (fun x => |Theta ρ (T ρ f x)|)
    simpa only [sq_abs, E_Theta_sq_eq_V0] using h
  have h3 : E (fun x => |Theta ρ (T ρ f x)|) ≤ Real.sqrt (V0 ρ g) := by
    rw [← Real.sqrt_sq hETh_nn]
    exact Real.sqrt_le_sqrt hcs
  have hk0 : (0 : ℝ) ≤ (k0 : ℝ) := by norm_num [k0]
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hk0))

/-! ## Lemma 10.14: first-level spread (`(M)` l. 3703–3747) -/

/-- An absolute second-moment bound controls the signed cross term. -/
private theorem neg_two_mul_le_of_sq_le {w H W μ B z E : ℝ}
    (hw : 0 < w) (hB : 0 ≤ B) (hz : 0 ≤ z)
    (hB_sq : B ^ 2 = w * H) (hz_sq : z ^ 2 = W) (hE : E ^ 2 ≤ H * W) :
    -2 * μ * E ≤ (2 * |μ| / Real.sqrt w) * B * z := by
  have hsqrt := Real.sqrt_pos.mpr hw
  have hscaled : (Real.sqrt w * (μ * E)) ^ 2 ≤ (|μ| * B * z) ^ 2 := by
    calc
      (Real.sqrt w * (μ * E)) ^ 2 = w * μ ^ 2 * E ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hw.le]
        ring
      _ ≤ w * μ ^ 2 * (H * W) :=
        mul_le_mul_of_nonneg_left hE (mul_nonneg hw.le (sq_nonneg μ))
      _ = |μ| ^ 2 * (w * H) * W := by rw [sq_abs]; ring
      _ = (|μ| * B * z) ^ 2 := by rw [← hB_sq, ← hz_sq]; ring
  have habs : |Real.sqrt w * (μ * E)| ≤ |μ| * B * z :=
    (Real.abs_le_sqrt hscaled).trans_eq (Real.sqrt_sq (by positivity))
  have hnegative : -(Real.sqrt w * (μ * E)) ≤ |μ| * B * z :=
    (neg_le_abs _).trans habs
  have hcancel : Real.sqrt w * ((2 * |μ| / Real.sqrt w) * B * z) =
      2 * (|μ| * B * z) := by
    calc
      _ = ((2 * |μ| / Real.sqrt w) * Real.sqrt w) * (B * z) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hsqrt.ne']; ring
  apply le_of_mul_le_mul_left _ hsqrt
  linarith only [hnegative, hcancel]

/-- `(M)` Lemma 10.14 (First-level spread, l. 3703–3747): for any `g : (ι → Bool) → ℝ` with
`w_1(g) > 0` and any `ρ : ℝ`,
`w_1(g) - l(g) ≤ W(g) / (2 w_1(g))`, `0 ≤ W(g)`, and
`√(W(g)) ≤ √(V_0(ρ, g)) + c(g) √(w_1(g) H_0(g))`. -/
theorem first_level_spread (ρ : ℝ) (g : (ι → Bool) → ℝ) (hw1 : 0 < W1 g) :
    W1 g - maxL1 g ≤ spreadW g / (2 * W1 g) ∧
      0 ≤ spreadW g ∧
      Real.sqrt (spreadW g) ≤ Real.sqrt (V0 ρ g) + cSpread g * Real.sqrt (W1 g * H0 g) := by
  set b : ι → ℝ := fun i => fc g {i} with hb_def
  set w1 := W1 g with hw1_def
  have hw1_pow : w1 = powSum b 2 := rfl
  set σ4 := powSum b 4 with hσ4_def
  set σ6 := powSum b 6 with hσ6_def
  set W := spreadW g with hW_def
  have hW_eq : W = 2 * (w1 ^ 2 - σ4) := rfl
  -- Part 1: w1 - maxL1 ≤ W / (2 * w1)
  have hσ4_le_max : σ4 ≤ maxL1 g * w1 := by
    unfold σ4 w1 powSum W1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc b i ^ 4 = b i ^ 2 * b i ^ 2 := by ring
      _ ≤ maxL1 g * b i ^ 2 :=
        mul_le_mul_of_nonneg_right (fc_singleton_sq_le_maxL1 g i) (sq_nonneg _)
  have hpart1 : w1 - maxL1 g ≤ W / (2 * w1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- Part 2 & 3: Rademacher decomposition g = μ + L1 + Zg
  set μ := E g with hμ_def
  set L1 := radSum b with hL1_def
  set Zg : (ι → Bool) → ℝ := fun x => g x - μ - L1 x with hZg_def
  set Pi : (ι → Bool) → ℝ := fun x => L1 x ^ 2 - w1 with hPi_def
  have hEL1 : E L1 = 0 := FF.E_radSum b
  have hEL1_sq : E (fun x => L1 x ^ 2) = w1 := E_radSum_pow_two b
  have hEgL1 : E (fun x => g x * L1 x) = w1 := by
    rw [FF.E_mul_radSum]
    exact Finset.sum_congr rfl fun i _ => (sq (b i)).symm
  -- Zg is orthogonal to constants and all Rademacher sums
  have hZg_sgn : ∀ i, E (fun x => Zg x * sgn (x i)) = 0 := by
    intro i
    have h1 : (fun x => Zg x * sgn (x i)) =
        fun x => g x * sgn (x i) - μ * sgn (x i) - L1 x * sgn (x i) := by
      funext x; simp only [Zg]; ring
    rw [h1, FF.E_sub, FF.E_sub, ← FF.fc_singleton, E_smul, E_sgn, FF.E_radSum_mul_sgn]
    simp [b]
  have hZg_radSum : ∀ c : ι → ℝ, E (fun x => Zg x * radSum c x) = 0 := by
    intro c
    rw [FF.E_mul_radSum]
    exact Finset.sum_eq_zero fun i _ => by rw [FF.fc_singleton, hZg_sgn i, mul_zero]
  have hEZg_sq : E (fun x => Zg x ^ 2) = H0 g := by
    have h1 : ∀ x, Zg x ^ 2 = g x ^ 2 - 2 * μ * g x + μ ^ 2 -
        2 * (g x * L1 x) + 2 * μ * L1 x + L1 x ^ 2 := by
      intro x; simp only [Zg]; ring
    rw [FF.E_congr h1, E_add, E_add, FF.E_sub, E_add, FF.E_sub,
      E_smul, E_const, E_smul, E_smul, hEgL1, hEL1, hEL1_sq]
    unfold H0 Var w1 μ
    ring
  -- Expectations involving Pi
  have hEPi : E Pi = 0 := by
    simp only [Pi, FF.E_sub, hEL1_sq, E_const, sub_self]
  have hEPi_sq : E (fun x => Pi x ^ 2) = W := by
    have h1 : ∀ x, Pi x ^ 2 = L1 x ^ 4 - 2 * w1 * L1 x ^ 2 + w1 ^ 2 := by
      intro x; simp only [Pi]; ring
    rw [FF.E_congr h1, E_add, FF.E_sub, E_radSum_pow_four, E_smul, hEL1_sq, E_const,
      ← hw1_pow, hW_eq]
    ring
  have hW_nn : 0 ≤ W := by
    rw [← hEPi_sq]
    exact FF.E_nonneg fun x => sq_nonneg _
  have hEL1_Pi : E (fun x => L1 x * Pi x) = 0 := by
    have hodd : E (fun x => L1 (fun i => !x i) * Pi (fun i => !x i)) =
        -E (fun x => L1 x * Pi x) := by
      rw [← FF.E_neg]
      refine FF.E_congr fun x => ?_
      simp only [L1, Pi, FF.radSum_not]
      ring
    have hinv := E_comp_not (fun x => L1 x * Pi x)
    linarith
  have hEL1_sq_Pi : E (fun x => L1 x ^ 2 * Pi x) = W := by
    have h1 : ∀ x, L1 x ^ 2 * Pi x = Pi x ^ 2 + w1 * Pi x := by
      intro x; simp only [Pi]; ring
    rw [FF.E_congr h1, E_add, hEPi_sq, E_smul, hEPi, mul_zero, add_zero]
  -- Degree-3 projection M3 of L1^3
  set m : ι → ℝ := fun i => 3 * b i * w1 - 2 * b i ^ 3 with hm_def
  have hLm : ∀ i, E (fun x => L1 x ^ 3 * sgn (x i)) = m i :=
    fun i => FF.E_radSum_cube_mul_sgn b i
  set M3 : (ι → Bool) → ℝ := fun x => L1 x ^ 3 - radSum m x with hM3_def
  have hZg_L1_Pi : E (fun x => Zg x * (L1 x * Pi x)) = E (fun x => Zg x * M3 x) := by
    have h1 : ∀ x, Zg x * (L1 x * Pi x) =
        Zg x * M3 x + Zg x * radSum m x - w1 * (Zg x * L1 x) := by
      intro x; simp only [Pi, M3, L1]; ring
    rw [FF.E_congr h1, FF.E_sub, E_add, hZg_radSum m, E_smul, hZg_radSum b]
    ring
  have hsum_m : powSum m 2 = 9 * w1 ^ 3 - 12 * w1 * σ4 + 4 * σ6 := by
    have e : ∀ i, m i ^ 2 = 9 * w1 ^ 2 * b i ^ 2 + (-12 * w1) * b i ^ 4 + 4 * b i ^ 6 :=
      fun i => by simp only [m]; ring
    unfold powSum
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hσ4_def, hσ6_def, hw1_pow]
    unfold powSum
    ring
  have hL3m : E (fun x => L1 x ^ 3 * radSum m x) = powSum m 2 := by
    rw [FF.E_mul_radSum]
    unfold powSum
    exact Finset.sum_congr rfl fun i _ => by rw [FF.fc_singleton, hLm, sq]
  have hM3_sq : E (fun x => M3 x ^ 2) = 6 * w1 ^ 3 - 18 * w1 * σ4 + 12 * σ6 := by
    have e : ∀ x, M3 x ^ 2 = L1 x ^ 6 + (-2) * (L1 x ^ 3 * radSum m x) + radSum m x ^ 2 :=
      fun x => by simp only [M3]; ring
    rw [FF.E_congr e, E_add, E_add, E_smul, E_radSum_pow_six, E_radSum_pow_two, hL3m, hsum_m,
      ← hw1_pow]
    ring
  have hb2W : ∀ i, b i ^ 2 ≤ w1 := fun i =>
    Finset.single_le_sum (f := fun j => b j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hσ6 : σ6 ≤ w1 * σ4 := by
    rw [hσ6_def, hσ4_def]; unfold powSum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      calc b i ^ 6 = b i ^ 2 * b i ^ 4 := by ring
        _ ≤ w1 * b i ^ 4 := mul_le_mul_of_nonneg_right (hb2W i) (by positivity)
  have hM3_le : E (fun x => M3 x ^ 2) ≤ 3 * w1 * W := by
    rw [hM3_sq, hW_eq]
    nlinarith
  -- Decomposition of E[(g^2 - M ρ) * Pi]
  have hdecomp : E (fun x => (g x ^ 2 - M ρ) * Pi x) =
      W + 2 * E (fun x => Zg x * M3 x) + 2 * μ * E (fun x => Zg x * Pi x) +
        E (fun x => Zg x ^ 2 * Pi x) := by
    have hpt : ∀ x, (g x ^ 2 - M ρ) * Pi x =
        (μ ^ 2 - M ρ) * Pi x + 2 * μ * (L1 x * Pi x) + L1 x ^ 2 * Pi x +
          2 * (Zg x * (L1 x * Pi x)) + 2 * μ * (Zg x * Pi x) + Zg x ^ 2 * Pi x := by
      intro x
      have hg : g x = μ + L1 x + Zg x := by simp only [Zg]; ring
      rw [hg]; ring
    rw [FF.E_congr hpt, E_add, E_add, E_add, E_add, E_add,
      E_smul, hEPi, E_smul, hEL1_Pi, hEL1_sq_Pi, E_smul, hZg_L1_Pi, E_smul]
    ring
  -- Cauchy-Schwarz bounds for the four terms
  set z := Real.sqrt W
  set A := Real.sqrt (V0 ρ g)
  set B := Real.sqrt (w1 * H0 g)
  have hz_nn : 0 ≤ z := Real.sqrt_nonneg _
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hH0_nn : 0 ≤ H0 g := H0_nonneg g
  have hz_sq : z ^ 2 = W := Real.sq_sqrt hW_nn
  have hV0_nn : 0 ≤ V0 ρ g := FF.E_nonneg fun x => sq_nonneg _
  have hA_sq : A ^ 2 = V0 ρ g := Real.sq_sqrt hV0_nn
  have hB_sq : B ^ 2 = w1 * H0 g := Real.sq_sqrt (mul_nonneg hw1.le hH0_nn)
  -- Bound 1: E[(g^2 - M ρ) * Pi] ≤ A * z
  have hbnd1 : E (fun x => (g x ^ 2 - M ρ) * Pi x) ≤ A * z := by
    have hcs := FF.E_mul_sq_le (fun x => g x ^ 2 - M ρ) Pi
    change E (fun x => (g x ^ 2 - M ρ) * Pi x) ^ 2 ≤ V0 ρ g * E (fun x => Pi x ^ 2) at hcs
    rw [hEPi_sq, ← hA_sq, ← hz_sq, ← mul_pow] at hcs
    calc E (fun x => (g x ^ 2 - M ρ) * Pi x)
        ≤ |E (fun x => (g x ^ 2 - M ρ) * Pi x)| := le_abs_self _
      _ ≤ Real.sqrt ((A * z) ^ 2) := Real.abs_le_sqrt hcs
      _ = A * z := Real.sqrt_sq (mul_nonneg hA_nn hz_nn)
  -- Bound 2: -2 * E[Zg * M3] ≤ 2 * √3 * B * z
  have hbnd2 : -2 * E (fun x => Zg x * M3 x) ≤ 2 * Real.sqrt 3 * B * z := by
    have hcs := FF.E_mul_sq_le Zg M3
    rw [hEZg_sq] at hcs
    have hcs' : E (fun x => Zg x * M3 x) ^ 2 ≤ (Real.sqrt 3 * B * z) ^ 2 := by
      calc E (fun x => Zg x * M3 x) ^ 2
          ≤ H0 g * E (fun x => M3 x ^ 2) := hcs
        _ ≤ H0 g * (3 * w1 * W) := mul_le_mul_of_nonneg_left hM3_le hH0_nn
        _ = 3 * (w1 * H0 g) * W := by ring
        _ = Real.sqrt 3 ^ 2 * B ^ 2 * z ^ 2 := by
            rw [Real.sq_sqrt (by norm_num), hB_sq, hz_sq]
        _ = (Real.sqrt 3 * B * z) ^ 2 := by ring
    have habs : |E (fun x => Zg x * M3 x)| ≤ Real.sqrt 3 * B * z := by
      calc |E (fun x => Zg x * M3 x)|
          ≤ Real.sqrt ((Real.sqrt 3 * B * z) ^ 2) := Real.abs_le_sqrt hcs'
        _ = Real.sqrt 3 * B * z := Real.sqrt_sq (by positivity)
    linarith [neg_abs_le (E (fun x => Zg x * M3 x))]
  have hbnd3 : -2 * μ * E (fun x => Zg x * Pi x) ≤ (2 * |μ| / Real.sqrt w1) * B * z := by
    have hcs := FF.E_mul_sq_le Zg Pi
    rw [hEZg_sq, hEPi_sq] at hcs
    exact neg_two_mul_le_of_sq_le hw1 hB_nn hz_nn hB_sq hz_sq hcs
  -- Bound 4: -E[Zg^2 * Pi] ≤ B^2
  have hbnd4 : -E (fun x => Zg x ^ 2 * Pi x) ≤ B ^ 2 := by
    have hpt : ∀ x, -w1 * Zg x ^ 2 ≤ Zg x ^ 2 * Pi x := by
      intro x
      simp only [Pi]
      nlinarith [sq_nonneg (L1 x), sq_nonneg (Zg x)]
    have hE := E_mono hpt
    rw [E_smul, hEZg_sq] at hE
    linarith only [hE, hB_sq]
  -- Quadratic root bound
  have hquad : z ^ 2 ≤ (A + c0Spread g * B) * z + B ^ 2 := by
    have hc0 : (A + c0Spread g * B) * z =
        A * z + 2 * Real.sqrt 3 * B * z + (2 * |μ| / Real.sqrt w1) * B * z := by
      unfold c0Spread
      ring
    rw [hz_sq, hc0]
    linarith only [hdecomp, hbnd1, hbnd2, hbnd3, hbnd4]
  have hc0_nn : 0 ≤ c0Spread g := by
    unfold c0Spread
    positivity
  exact ⟨hpart1, hW_nn, quad_root_bound hz_nn hA_nn hB_nn hc0_nn hquad⟩

/-! ## Absorbing the spread and Proposition 10.10 (`(M)` l. 3749–3798; `(C)` l. 577–586) -/

/-- `(M)` Proposition 10.10 spread absorption `(10.10)` (l. 3753–3784): if `Var g - M(ρ) > C_0
V_0(ρ, g)`
for `g = F(T_ρ f)`, then
`p_*(ρ) (w_1(g) - l(g)) ≤ (1 + p_*(ρ)) C_0 V_0(ρ, g) + (1 - p_*(ρ)) H_0(g)`. -/
theorem absorb_spread {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hs : ScalarHyp ρ)
    (hD : E (fun x => Spec.D (T ρ f x)) = Spec.D ρ) (hE : energy (T ρ f) ≤ K ρ)
    (hstrict : (C0 : ℝ) * V0 ρ (fun x => F (T ρ f x)) < Var (fun x => F (T ρ f x)) - M ρ) :
    let g := fun x => F (T ρ f x)
    pstar ρ * (W1 g - maxL1 g) ≤
      (1 + pstar ρ) * (C0 : ℝ) * V0 ρ g + (1 - pstar ρ) * H0 g := by
  have _ := hD
  intro g
  change (C0 : ℝ) * V0 ρ g < Var g - M ρ at hstrict
  have hV0_nn : 0 ≤ V0 ρ g := FF.E_nonneg fun x => sq_nonneg _
  have hH0_nn : 0 ≤ H0 g := H0_nonneg g
  have hC0_pos : (0 : ℝ) < (C0 : ℝ) := by norm_num [C0]
  have hCV0_nn : 0 ≤ (C0 : ℝ) * V0 ρ g := mul_nonneg hC0_pos.le hV0_nn
  have hps_nn : 0 ≤ pstar ρ := hs.pstar_nonneg
  have hps_lt : pstar ρ < 1 := hs.pstar_lt_one
  have hqlo_pos : 0 < qlo ρ := hs.qlo_pos
  rcases hps_nn.eq_or_lt with hps0 | hps_pos
  · rw [← hps0, zero_mul]
    positivity
  -- Step 1: Resource bounds w1 ≥ qlo > 0 and C0 * V0 ≤ PhiM
  have h107 : Var g - M ρ + H0 g ≤ PhiM ρ := energy_bound_10_7 hB hbal hρ hs hE
  have hw1_ge_qlo : qlo ρ ≤ W1 g := by
    have hH0_def : H0 g = Var g - W1 g := rfl
    have hqlo_def : qlo ρ = M ρ - PhiM ρ := rfl
    linarith only [h107, hstrict, hCV0_nn, hH0_def, hqlo_def]
  have hw1_pos : 0 < W1 g := hqlo_pos.trans_le hw1_ge_qlo
  have hCV0_le_PhiM : (C0 : ℝ) * V0 ρ g ≤ PhiM ρ := by
    linarith only [h107, hstrict, hH0_nn]
  -- Step 2: Bound cSpread g ≤ cbar ρ
  have hmean : |E g| ≤ (k0 : ℝ) * Real.sqrt (V0 ρ g) := mean_bound hB hbal hρ hs
  have hmubar_le : |E g| / Real.sqrt (W1 g) ≤ mubar ρ := by
    have hdiv : V0 ρ g / W1 g ≤ PhiM ρ / ((C0 : ℝ) * qlo ρ) := by
      rw [div_le_div_iff₀ hw1_pos (mul_pos hC0_pos hqlo_pos)]
      calc V0 ρ g * ((C0 : ℝ) * qlo ρ)
          = ((C0 : ℝ) * V0 ρ g) * qlo ρ := by ring
        _ ≤ PhiM ρ * W1 g :=
            mul_le_mul hCV0_le_PhiM hw1_ge_qlo hqlo_pos.le hs.PhiM_pos.le
    calc |E g| / Real.sqrt (W1 g)
        ≤ (k0 : ℝ) * Real.sqrt (V0 ρ g) / Real.sqrt (W1 g) :=
          div_le_div_of_nonneg_right hmean (Real.sqrt_nonneg _)
      _ = (k0 : ℝ) * Real.sqrt (V0 ρ g / W1 g) := by
          rw [mul_div_assoc, ← Real.sqrt_div hV0_nn]
      _ ≤ (k0 : ℝ) * Real.sqrt (PhiM ρ / ((C0 : ℝ) * qlo ρ)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) (by norm_num [k0])
  have hc0_le : c0Spread g ≤ cbar0 ρ := by
    unfold c0Spread cbar0
    rw [mul_div_assoc]
    linarith only [hmubar_le]
  have hc0_nn : 0 ≤ c0Spread g := by
    unfold c0Spread
    positivity
  have hc_le : cSpread g ≤ cbar ρ := by
    unfold cSpread cbar
    have hsq : c0Spread g ^ 2 + 4 ≤ cbar0 ρ ^ 2 + 4 := by nlinarith only [hc0_le, hc0_nn]
    have hrt : Real.sqrt (c0Spread g ^ 2 + 4) ≤ Real.sqrt (cbar0 ρ ^ 2 + 4) :=
      Real.sqrt_le_sqrt hsq
    linarith only [hc0_le, hrt]
  -- Step 3: Apply first_level_spread and absorb via t1 + t2 < 2
  obtain ⟨hsp1, hsp2, hsp3⟩ := first_level_spread ρ g hw1_pos
  set X := Real.sqrt (V0 ρ g)
  set Y := cbar ρ * Real.sqrt (W1 g * H0 g)
  have hcbar_pos : 0 < cbar ρ := by
    unfold cbar
    have : 0 < Real.sqrt (cbar0 ρ ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    have : 0 ≤ cbar0 ρ := hc0_nn.trans hc0_le
    linarith
  have hW_le_XY : spreadW g ≤ (X + Y) ^ 2 := by
    have hle1 : cSpread g * Real.sqrt (W1 g * H0 g) ≤ Y :=
      mul_le_mul_of_nonneg_right hc_le (Real.sqrt_nonneg _)
    have hle : Real.sqrt (spreadW g) ≤ X + Y := by linarith only [hsp3, hle1]
    calc spreadW g = Real.sqrt (spreadW g) ^ 2 := (Real.sq_sqrt hsp2).symm
      _ ≤ (X + Y) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  have ht1_pos : 0 < t1 ρ := by
    unfold t1
    positivity
  have ht2_pos : 0 < t2 ρ := by
    unfold t2
    have : 0 < 1 - pstar ρ := by linarith only [hps_lt]
    positivity
  have habs := hs.absorb
  -- Algebraic Cauchy-Schwarz: t1 * t2 * (X + Y)^2 ≤ 2 * (t2 * X^2 + t1 * Y^2)
  have hcs_alg : t1 ρ * t2 ρ * (X + Y) ^ 2 ≤ 2 * (t2 ρ * X ^ 2 + t1 ρ * Y ^ 2) := by
    have hid : (t1 ρ + t2 ρ) * (t2 ρ * X ^ 2 + t1 ρ * Y ^ 2) - t1 ρ * t2 ρ * (X + Y) ^ 2 =
        (t2 ρ * X - t1 ρ * Y) ^ 2 := by ring
    have hnn : 0 ≤ t2 ρ * X ^ 2 + t1 ρ * Y ^ 2 := by positivity
    nlinarith only [hid, hnn, habs, sq_nonneg (t2 ρ * X - t1 ρ * Y)]
  have hX_sq : X ^ 2 = V0 ρ g := Real.sq_sqrt hV0_nn
  have hY_sq : Y ^ 2 = cbar ρ ^ 2 * (W1 g * H0 g) := by
    simp only [Y, mul_pow, Real.sq_sqrt (mul_nonneg hw1_pos.le hH0_nn)]
  have ht1_eq : t1 ρ * ((1 + pstar ρ) * qlo ρ * (C0 : ℝ)) = pstar ρ := by
    unfold t1
    exact div_mul_cancel₀ _ (by positivity)
  have ht2_eq : t2 ρ * (1 - pstar ρ) = pstar ρ * cbar ρ ^ 2 := by
    unfold t2
    exact div_mul_cancel₀ _ (by linarith only [hps_lt])
  have hterm1 : pstar ρ * (2 * X ^ 2) ≤
      2 * W1 g * t1 ρ * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g) := by
    rw [hX_sq]
    have heq : 2 * qlo ρ * (t1 ρ * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g)) =
        pstar ρ * (2 * V0 ρ g) := by
      calc 2 * qlo ρ * (t1 ρ * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g))
          = (t1 ρ * ((1 + pstar ρ) * qlo ρ * (C0 : ℝ))) * (2 * V0 ρ g) := by ring
        _ = pstar ρ * (2 * V0 ρ g) := by rw [ht1_eq]
    rw [← heq]
    have hfac : 0 ≤ t1 ρ * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g) := by positivity
    have h2 : 2 * qlo ρ ≤ 2 * W1 g := by linarith only [hw1_ge_qlo]
    calc 2 * qlo ρ * (t1 ρ * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g))
        ≤ 2 * W1 g * (t1 ρ * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g)) :=
          mul_le_mul_of_nonneg_right h2 hfac
      _ = 2 * W1 g * t1 ρ * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g) := by ring
  have hterm2 : pstar ρ * (2 * Y ^ 2) =
      2 * W1 g * t2 ρ * ((1 - pstar ρ) * H0 g) := by
    rw [hY_sq]
    calc pstar ρ * (2 * (cbar ρ ^ 2 * (W1 g * H0 g)))
        = (pstar ρ * cbar ρ ^ 2) * (2 * W1 g * H0 g) := by ring
      _ = (t2 ρ * (1 - pstar ρ)) * (2 * W1 g * H0 g) := by rw [← ht2_eq]
      _ = 2 * W1 g * t2 ρ * ((1 - pstar ρ) * H0 g) := by ring
  have hcomb : t1 ρ * t2 ρ * (2 * W1 g * (pstar ρ * (W1 g - maxL1 g))) ≤
      t1 ρ * t2 ρ * (2 * W1 g * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g + (1 - pstar ρ) * H0 g)) := by
    have h1 : 2 * W1 g * (pstar ρ * (W1 g - maxL1 g)) ≤ pstar ρ * spreadW g := by
      have hsp1' := (le_div_iff₀ (by positivity : 0 < 2 * W1 g)).mp hsp1
      have := mul_le_mul_of_nonneg_left hsp1' hps_pos.le
      linarith only [this]
    have h2 : pstar ρ * spreadW g ≤ pstar ρ * (X + Y) ^ 2 :=
      mul_le_mul_of_nonneg_left hW_le_XY hps_pos.le
    calc t1 ρ * t2 ρ * (2 * W1 g * (pstar ρ * (W1 g - maxL1 g)))
        ≤ t1 ρ * t2 ρ * (pstar ρ * (X + Y) ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = pstar ρ * (t1 ρ * t2 ρ * (X + Y) ^ 2) := by ring
      _ ≤ pstar ρ * (2 * (t2 ρ * X ^ 2 + t1 ρ * Y ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs_alg hps_pos.le
      _ = t2 ρ * (pstar ρ * (2 * X ^ 2)) + t1 ρ * (pstar ρ * (2 * Y ^ 2)) := by ring
      _ ≤ t2 ρ * (2 * W1 g * t1 ρ * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g)) +
          t1 ρ * (2 * W1 g * t2 ρ * ((1 - pstar ρ) * H0 g)) := by
          rw [hterm2]
          exact add_le_add (mul_le_mul_of_nonneg_left hterm1 ht2_pos.le) le_rfl
      _ = t1 ρ * t2 ρ * (2 * W1 g * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g + (1 - pstar ρ) * H0 g)) :=
        by
          ring
  have hpos : 0 < t1 ρ * t2 ρ * (2 * W1 g) := by positivity
  have hcomb' : (t1 ρ * t2 ρ * (2 * W1 g)) * (pstar ρ * (W1 g - maxL1 g)) ≤
      (t1 ρ * t2 ρ * (2 * W1 g)) * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g + (1 - pstar ρ) * H0 g) := by
    linarith only [hcomb]
  exact le_of_mul_le_mul_left hcomb' hpos


/-- `(M)` Proposition 10.10 (l. 3581–3583, 3749–3798; `(C)` l. 577–586): for balanced Boolean `f`,
`ρ ∈ (0, 1)` satisfying `ScalarHyp ρ`, `E D(T_ρ f) = D(ρ)`, and `E(T_ρ f) ≤ K(ρ)`, `f` is a
dictator `±x_j`. -/
theorem prop_10_10 {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hs : ScalarHyp ρ)
    (hD : E (fun x => Spec.D (T ρ f x)) = Spec.D ρ) (hE : energy (T ρ f) ≤ K ρ) :
    IsDictator f := by
  by_cases habs : ∀ x, |T ρ f x| = ρ
  · exact isDictator_of_abs_T_eq hB hbal hρ habs
  · obtain ⟨hVG_le, hVG_eq⟩ := split_variance_gain hB hbal hρ hs hD hE
    have hVG_ne : Var (fun x => F (T ρ f x)) - M ρ ≠ (C0 : ℝ) * V0 ρ (fun x => F (T ρ f x)) :=
      fun heq => habs (hVG_eq heq)
    have hVG_lt : (C0 : ℝ) * V0 ρ (fun x => F (T ρ f x)) < Var (fun x => F (T ρ f x)) - M ρ :=
      lt_of_le_of_ne hVG_le hVG_ne.symm
    have habs_sp := absorb_spread hB hbal hρ hs hD hE hVG_lt
    have h108 := energy_bound_10_8 hB hbal hρ hs hE
    have hps : 0 < 1 + pstar ρ := by linarith [hs.pstar_nonneg]
    dsimp only at habs_sp h108
    nlinarith

end QStab.Cont
