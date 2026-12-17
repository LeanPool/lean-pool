/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ascent.Compression
public import LeanPool.OrdinaryChowla.Ascent.Segment
public import LeanPool.OrdinaryChowla.Entropy.Weighted
public import LeanPool.OrdinaryChowla.Sample.Closure
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A valid code at an intermediate stage -/

@[expose] public section
noncomputable section

/-! ## One simultaneous fit estimate at fixed bins -/

section

open Finset Filter Chowla.Law Chowla.Entropy
open scoped Topology BigOperators
namespace Chowla.Ascent

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H D t : ℕ}
  (u : Cut) (w : Weight) (b : ι → Bin) (a : Code H)

theorem risk_extra (t : ℕ) :
    (𝔼 c, risk u t (fun z => w.W z * Fixed.U b c z) a) =
      risk u t (fun z => w.W z * Fixed.A b z) a := by
  let p := fun _ : Fixed.Choice b => (Fintype.card (Fixed.Choice b) : ℝ)⁻¹
  let F := fun c z => w.W z * Fixed.U b c z
  have he : (fun z => w.W z * Fixed.A b z) = Haar.mixture p F := by
    funext z
    simp only [Fixed.A, expect_eq_sum_div_card, card_univ, div_eq_inv_mul, p, F,
      Haar.mixture, ← mul_sum]
    ring
  rw [he, ← risk_mixture u t p F a (w.row_bdd b)]
  simp only [expect_eq_sum_div_card, card_univ, p, F, div_eq_inv_mul, ← mul_sum]

theorem tendsto_rows (t : ℕ) :
    Tendsto (fun f => 𝔼 c, err u t (pull (Fixed.d b c) f)
      (fun z => w.W z * Fixed.U b c z) a) (fits u : Filter Obs)
      (𝓝 (risk u t (fun z => w.W z * Fixed.A b z) a)) := by
  rw [← risk_extra u w b a t]
  simp only [expect_eq_sum_div_card]
  exact (tendsto_finsetSum _ (fun c _ => tendsto_err_pull u t (Fixed.d_pos b c)
    (w.row_bdd b c) a)).div_const _

/-- One dictionary at the new length. The bound includes the whole
public period. The right-hand risk tests the old code against the
average extra mark from this fixed tuple of bins. -/
theorem fixed_step (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (hwide : ∀ p ∈ Fixed.S b, H ≤ p)
    (ht : 0 < t) (hH : 0 < H) (hD : 0 < D) (hD' : D = ⌊Fixed.X b⌋₊)
    (hDd : ∀ c, D ≤ Fixed.d b c)
    {K B ρ θ R : ℝ} (hK : 0 ≤ K) (hk : ∀ c, (Fixed.d b c : ℝ) ≤ K * D)
    (hB : 0 < B) (hw : ∀ z, w.W z ≤ B)
    (hρ : 0 ≤ ρ) (hθ : 0 < θ) (ha : a.cost ≤ H * ρ / B)
    (hR : Fixed.cap b ≤ R) :
    ∃ a' : Code (D * H),
      a'.cost ≤ Real.log (2 * ((w.M * Fixed.q b : ℕ) : ℝ)) + θ * D * (H * ρ / B) ∧
      √(risk u (D * t) (w.extend hs hc).W a') ≤
        K * √(risk u t (fun z => w.W z * Fixed.A b z) a) +
          2 * √(((2 : ℝ) ^ Fintype.card ι)⁻¹) +
          √(√(8 * (K * ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ρ * R / θ))) := by
  have hsize (c) : D * H ≤ Fixed.d b c * H := Nat.mul_le_mul_right _ (hDd c)
  have hwin (c) : (Fixed.d b c : ℝ) * H / (↑(D * H) : ℝ) ≤ K := by
    rw [Nat.cast_mul, div_le_iff₀ (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hk c) (Nat.cast_nonneg _)
  obtain ⟨a', hcost, herr⟩ := Packet.compression u w b a hs hc hwide
    (Nat.mul_pos hD ht) (Nat.mul_pos hD hH) hsize hwin hB hw hρ hθ ha
  refine ⟨a', by rwa [← hD'] at hcost, ?_⟩
  let β := ((2 : ℝ) ^ Fintype.card ι)⁻¹
  let E (r : ℝ) := √(√(8 * (K * β * ρ * r / θ)))
  have hE : E (Fixed.cap b) ≤ E R := by
    refine Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR ?_) hθ.le) (by norm_num)))
    unfold β
    positivity
  have hright := ((((tendsto_rows u w b a t).const_mul (K ^ 2)).sqrt).add_const
    (2*√β)).add_const (E R)
  rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK] at hright
  refine le_of_tendsto_of_tendsto (tendsto_err u (D * t) (w.extend hs hc).bdd a').sqrt hright ?_
  filter_upwards [eventually_unit u] with f hf
  exact (herr f hf).trans (add_le_add (add_le_add
    (Real.sqrt_le_sqrt (Packet.input_le u w b a hs hc ht hH hD hsize hDd hk hf)) le_rfl) hE)

end Chowla.Ascent

end

/-! ## Removing the extra mark after averaging the fresh bins -/

section

open Finset Filter Chowla.Law Chowla.Entropy
open scoped Topology BigOperators
namespace Chowla.Ascent

variable {H t m M : ℕ} (u : Cut) (w : Weight) (a : Code H)

theorem err_remove [NeZero M] {G : ℕ → ℝ} (hw : w.M ∣ M) (hm : m ∣ M)
    (hc : m.Coprime w.M) (hG : Haar.Depends m G)
    {R : ℝ} (hr : Haar.mean M (fun z => (G z - 1) ^ 2) ≤ R)
    (ht : 0 < t) (hH : 0 < H) {f : Obs} (hf : UnitBound f) :
    err u t f (fun z => w.W z * G z) a ≤ err u t f w.W a + 4 * √R := by
  let g (z : ℕ) := w.W z * |G z - 1|
  have h₁ : Haar.Depends m (fun z => G z - 1) := hG.map (· - 1)
  have hg : Haar.Depends M g := (w.periodic.of_dvd hw).mul ((h₁.of_dvd hm).map abs)
  have hL := Haar.mean_mul_abs_le M hw hm hc.symm w.periodic h₁ (w.mean_le u hw) hr
  have hsum : Bdd (fun _ n => ∑ i : Fin H, g (n + i)) :=
    bdd_sum univ (fun i : Fin H => fun _ n => g (n + i)) fun i _ => (hg.shift i).bdd
  have hwg : Bdd (fun _ n => w.W n * G n) := w.bdd.mul (hG.of_dvd hm).bdd
  have hpt : I u t (blockLoss f (fun z => w.W z * G z) a) ≤
      I u t (blockLoss f w.W a) +
      4 * ((H : ℝ) * (t * Haar.mean M g)) := by
    rw [← Haar.I_eq_mean u t M hg, ← I_shiftSum u t H hg.bdd,
      ← I_const_mul u t _ hsum,
      ← I_add u t (blockLoss_bdd a hf.bdd w.bdd) ((bdd_const _).mul hsum)]
    refine I_mono u t (blockLoss_bdd (W := fun n => w.W n * G n) a hf.bdd hwg)
      ((blockLoss_bdd a hf.bdd w.bdd).add ((bdd_const 4).mul hsum)) ?_
    intro X n
    rw [blockLoss, blockLoss, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hx := mul_nonneg (w.nonneg (n + i)) (abs_nonneg (G (n + i) - 1))
    have h := mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self (G (n + i) - 1))
      (w.nonneg (n + i))) (letter_sq_le a hf X n i) (sq_nonneg _) hx
    unfold g
    linarith only [h]
  unfold err
  refine le_trans (div_le_div_of_nonneg_right hpt (by positivity)) ?_
  rw [add_div]
  refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 4)))
  exact le_of_eq (by unfold g; field_simp)

theorem risk_remove [NeZero M] {G : ℕ → ℝ} (hw : w.M ∣ M) (hm : m ∣ M)
    (hc : m.Coprime w.M) (hG : Haar.Depends m G)
    {R : ℝ} (hr : Haar.mean M (fun z => (G z - 1) ^ 2) ≤ R)
    (ht : 0 < t) (hH : 0 < H) :
    risk u t (fun z => w.W z * G z) a ≤ risk u t w.W a + 4 * √R := by
  have hwg : Bdd (fun _ n => w.W n * G n) := w.bdd.mul (hG.of_dvd hm).bdd
  refine le_of_tendsto_of_tendsto
    (tendsto_err (W := fun n => w.W n * G n) u t hwg a)
    ((tendsto_err u t w.bdd a).add_const _) ?_
  exact (eventually_unit u).mono (fun _ hf => err_remove u w a hw hm hc hG hr ht hH hf)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → Slot}
open StageBins

/-- The lower code is fixed before the fresh bins are sampled. -/
theorem risk_over_bins (hs : Separate s) (hc : (q s).Coprime w.M)
    (ht : 0 < t) (hH : 0 < H) {α : ℝ} (hα : budget s ≤ α) :
    (∑ x, prior s x * risk u t
      (fun z => w.W z * Fixed.A (chosen s x) z) a) ≤
        risk u t w.W a + 4 * √(Real.exp α - 1) := by
  let M := w.M * q s
  let : NeZero M := ⟨(Nat.mul_pos w.pos (q_pos s)).ne'⟩
  have hw : w.M ∣ M := dvd_mul_right _ _
  have hm : q s ∣ M := dvd_mul_left _ _
  let G := fun z => ∑ x, prior s x * Fixed.A (chosen s x) z
  let F := fun x z => w.W z * Fixed.A (chosen s x) z
  have he : Haar.mixture (prior s) F = fun z => w.W z * G z := by
    funext z
    simp only [Haar.mixture, G, F, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hF (x) : Bdd (fun _ z => F x z) := by
    let b := chosen s x
    have hu := bdd_expect univ
      (fun c : Fixed.Choice b => fun _ n => w.W n * Fixed.U b c n)
      (fun c _ => w.row_bdd b c)
    simpa only [F, b, Fixed.A, mul_expect] using hu
  rw [risk_mixture u t (prior s) F a hF, he]
  exact risk_remove u w a hw hm hc (hs.A_density hm).depends
    ((hs.variance_A hm).trans (sub_le_sub (Real.exp_le_exp.mpr hα) le_rfl)) ht hH

end Chowla.Ascent

end

/-! ## Averaging conditional root mean square bounds -/

section

open Finset Chowla.Entropy
namespace Chowla.Ascent

theorem weighted_rms {ι : Type*} [Fintype ι] {p x y : ι → ℝ} {K E : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hK : 0 ≤ K) (hE : 0 ≤ E)
    (h : ∀ i, √(x i) ≤ K * √(y i) + E) :
    √(∑ i, p i * x i) ≤ K * √(∑ i, p i * y i) + E := by
  have htri := sqrt_weighted_triangle hp (fun i => K * √(y i)) (fun _ => 0) (fun _ => -E)
  simp only [sub_neg_eq_add, sub_zero, zero_add, mul_pow, Real.sq_sqrt (hy _)] at htri
  have h₁ : (∑ i, p i * (K ^ 2 * y i)) = K ^ 2 * ∑ i, p i * y i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [h₁, ← sum_mul, hn, one_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK,
    Real.sqrt_sq hE] at htri
  refine le_trans (Real.sqrt_le_sqrt (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ?_ (hp i))) htri
  exact (Real.sq_sqrt (hx i)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h i) 2)

theorem sqrt_add_four {x R : ℝ} (hx : 0 ≤ x) :
    √(x + 4 * √R) ≤ √x + 2 * √(√R) := by
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt hx,
    mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  linarith [show 0 ≤ 2 * √x * (2 * √(√R)) by positivity]

theorem weighted_rms_le {ι : Type*} [Fintype ι] {p x y : ι → ℝ} {K E c R : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hK : 0 ≤ K) (hE : 0 ≤ E)
    (h : ∀ i, √(x i) ≤ K * √(y i) + E)
    (hc : 0 ≤ c) (havg : (∑ i, p i * y i) ≤ c + 4 * √R) :
    √(∑ i, p i * x i) ≤ K * (√c + 2 * √(√R)) + E :=
  (weighted_rms hp hn hx hy hK hE h).trans
    (add_le_add (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt havg).trans
      (sqrt_add_four hc)) hK) le_rfl)

end Chowla.Ascent

end

open Finset Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Chowla.Ascent

/-- Deterministic fields for a fixed choice of bins up to a stage. -/
structure State where
  /-- Length of the words in the current dictionary. -/
  H : ℕ
  /-- Current averaging scale. -/
  T : ℕ
  /-- Periodic weight for measuring prediction error. -/
  w : Weight
  /-- Code for predictions on blocks of length `H`. -/
  a : Code H

namespace State

/-- Prediction risk associated to a state, at averaging length `128 * T`. -/
def error (z : State) (u : Cut) := risk u (128 * z.T) z.w.W z.a

theorem error_nonneg (z : State) (u : Cut) : 0 ≤ z.error u :=
  risk_nonneg u _ z.w.bdd z.w.nonneg z.a

/-- The bounds needed to apply another stage of the numerical schedule. -/
structure Valid (z : State) (Q : ℕ) (B₀ : ℝ) (j : ℕ) : Prop where
  pos : 0 < z.T
  time : z.T ≤ z.H
  low : Q ^ (2 ^ j) ≤ z.H
  high : (z.H : ℝ) ≤ X Q (j * k Q)
  period : Real.log z.w.M ≤ X Q (j * k Q)
  primes : ∀ p : ℕ, p.Prime → p ∣ z.w.M → (p : ℝ) ≤ X Q (j * k Q)
  cap : ∀ n, z.w.W n ≤ B Q B₀ j
  cost : z.a.cost ≤ z.H * rho Q j / B Q B₀ j

variable {Q j : ℕ} {B₀ : ℝ} {z : State} (s : Bins.Supply Q)

/-- Deterministic transformation of lengths and weights at one stage. -/
structure Advances (z z' : State) (j : ℕ) (x : Label (s.stage j)) : Prop where
  height : z'.H = s.D j x * z.H
  time : z'.T = s.D j x * z.T
  weight : ∀ n, z'.w.W n = z.w.W n * Fixed.L (chosen (s.stage j) x) n

theorem small_primes (hz : z.Valid Q B₀ j) (x : Label (s.stage j))
    (p : ℕ) (hp : p.Prime) (h : p ∣ z.w.M * Fixed.q (chosen (s.stage j) x)) :
    (p : ℝ) ≤ X Q ((j + 1) * k Q) := by
  rcases hp.dvd_mul.mp h with h | h
  · exact (hz.primes p hp h).trans
      (X_mono Q (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  by_contra hn
  refine (hp.coprime_iff_not_dvd.mp ?_) h
  refine Nat.Coprime.prod_right (fun i _ => Nat.Coprime.prod_right (fun r hr =>
    (Nat.coprime_primes hp (((s.stage j i).bin (x i)).hp r hr)).mpr ?_))
  intro he
  subst r
  exact hn (s.stage_upper j p (mem_biUnion.mpr
    ⟨i, mem_univ i, (s.stage j i).bin_subset (x i) hr⟩)).le

theorem low_next (hz : z.Valid Q B₀ j) (x : Label (s.stage j)) :
    Q ^ (2 ^ (j + 1)) ≤ s.D j x * z.H := by
  rw [pow_succ, pow_mul, sq]
  exact Nat.mul_le_mul (hz.low.trans (s.stage_H_le_D j x hz.high)) hz.low

/-- Error allowance for replacing the predictions in one step of the ascent. -/
def toll (Q j : ℕ) : ℝ :=
  2 * √(beta Q) + √(√(8 * (Sample.Schedule.L Q * beta Q * rho Q j * R Q j / theta Q j)))

/-- Additional loss incurred by changing the weight at step `j`. -/
def extraToll (Q j : ℕ) : ℝ :=
  2 * √(√(Real.exp (8 * k Q / v Q (j * k Q)) - 1))

theorem toll_nonneg (Q j : ℕ) : 0 ≤ toll Q j := by unfold toll; positivity
theorem extraToll_nonneg (Q j : ℕ) : 0 ≤ extraToll Q j := by unfold extraToll; positivity

theorem next_one (u : Cut) (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hj : j < m Q) (hz : z.Valid Q B₀ j) (x : Label (s.stage j)) :
    ∃ z' : State, z'.Valid Q B₀ (j + 1) ∧ Advances s z z' j x ∧
      √(z'.error u) ≤ Sample.Schedule.L Q *
        √(risk u (128 * z.T) (fun n => z.w.W n * Fixed.A (chosen (s.stage j) x) n) z.a)
        + toll Q j := by
  let b := chosen (s.stage j) x
  let D := s.D j x
  have hs : Fixed.Separate b := (s.stage_separate j).fixed x
  have hc : (Fixed.q b).Coprime z.w.M := (s.stage_coprime j hz.primes).coprime_dvd_left
    (StageBins.chosen_q_dvd (s.stage j) x)
  have hp (p : ℕ) (h : p ∈ Fixed.S b) : z.H ≤ p := by
    exact_mod_cast hz.high.trans (s.stage_lower j p
      (StageBins.subset (s.stage j) x h)).le
  have ht : 0 < 128 * z.T := Nat.mul_pos (by decide) hz.pos
  have hB := B_pos Q (zero_lt_one.trans_le hb) j
  obtain ⟨a, ha, he⟩ := fixed_step u z.w b z.a hs hc hp ht (hz.pos.trans_le hz.time)
    (s.stage_D_pos j x) rfl (s.stage_D_le j x)
    (zero_le_one.trans (L_ge_one Q)) (s.stage_d_le j x) hB hz.cap
    (rho_pos Q j).le (theta_pos Q j) hz.cost (s.stage_cap j hj x)
  let z' : State := ⟨D * z.H, D * z.T, z.w.extend hs hc, a⟩
  refine ⟨z', ?_, ⟨rfl, rfl, fun _ => rfl⟩, ?_⟩
  · refine ⟨Nat.mul_pos (s.stage_D_pos j x) hz.pos,
      Nat.mul_le_mul_left _ hz.time, low_next s hz x, s.stage_H j x hz.high,
      s.stage_log j x z.w.pos hz.period, small_primes s hz x,
      z.w.extend_bound hs hc hz.cap (s.stage_cap j hj x),
      ha.trans ?_⟩
    exact hQ.closure hb hb' hj rfl hz.low (s.stage_period j x z.w.pos hz.period)
  · rw [show ⌊Fixed.X (chosen (s.stage j) x)⌋₊ * (128 * z.T) = 128 * (D * z.T)
      from Nat.mul_left_comm _ _ _, Fintype.card_fin, add_assoc] at he
    exact he

end State
end Chowla.Ascent
