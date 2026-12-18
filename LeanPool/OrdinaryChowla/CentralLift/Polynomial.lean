/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.CentralLift.Budget
public import LeanPool.OrdinaryChowla.PrimeTwist.PowerControl

/-! # Polynomial dependence of central lifting on the original data

A bound uniform in the position set, the graph and the polynomial
coefficients. The exponent depends only on dimension and degree.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

universe u v
/-- Chart data with prescribed rank, degree and coefficient bounds. -/
structure Sample (r k : ℕ) where
  /-- Type of vertices in the sample. -/
  A : Type u
  /-- Finite index type for the horizontal coordinates. -/
  I : Type v
  [inst : Fintype I]
  /-- Polynomial charts on the sampled vertices. -/
  G : Charts A I
  rank : Fintype.card I = r
  degree : G.d = k
  /-- Initial comparison cost. -/
  K : ℝ
  /-- Common majorant for the starting cost and the bracket coefficients. -/
  T : ℝ
  hK : 0 ≤ K
  bound : K ≤ T
  coeff : G.D ≤ T

attribute [instance] Sample.inst

namespace Sample
variable {r k : ℕ}

/-- Uniform control by a fixed power of the sample majorant. -/
abbrev Paid (f : Sample.{u, v} r k → ℝ) := PowerControl Sample.T f
variable {f g : Sample.{u, v} r k → ℝ}

lemma paid_const {a : ℝ} (ha : 0 ≤ a) : Paid (r := r) (k := k) (fun _ => a) :=
  PowerControl.const _ ha

lemma scale : Paid (r := r) (k := k) (fun s => s.K) :=
  (PowerControl.input Sample.T).down (fun s _ => ⟨s.hK, s.bound⟩)

lemma coefficient : Paid (r := r) (k := k) (fun s => s.G.D) :=
  (PowerControl.input Sample.T).down (fun s _ => ⟨s.G.hB.nonneg, s.coeff⟩)

lemma dimension : Paid (r := r) (k := k) (fun s => (Fintype.card s.I : ℝ)) := by
  simp only [rank]
  exact paid_const (Nat.cast_nonneg _)

lemma matrix : Paid (r := r) (k := k) (fun s => s.G.K) :=
  (dimension.pow 2).mul coefficient

lemma combined (hf : Paid f) : Paid (fun s => blend s.G.K (f s)) :=
  ((paid_const (by norm_num : (0 : ℝ) ≤ 2)).mul hf).add (matrix.mul (hf.pow 2))

lemma jump (hf : Paid f) : Paid (fun s => s.G.jump (f s)) :=
  combined (((paid_const zero_le_one).sup hf).pow 3)

lemma grow (hf : Paid f) : Paid (fun s => s.G.grow (f s)) :=
  (paid_const (by norm_num : (0 : ℝ) ≤ 2)).mul (jump (jump hf))

lemma start : Paid (r := r) (k := k) (fun s => startCost s.G.d s.K) := by
  simp only [degree, startCost]
  exact (paid_const (by positivity)).sup
    (((paid_const (windowCost_pos _).le).mul scale).mul (paid_const (by positivity)))

lemma moves (i : ℕ) : Paid (r := r) (k := k) (fun s => s.G.moves s.K i) := by
  induction i with
  | zero => exact grow start
  | succ i ih => exact grow (grow (grow (grow ih)))

lemma last : Paid (r := r) (k := k) (fun s => s.G.last s.K) :=
  grow (grow (moves 11))

lemma limit : Paid (r := r) (k := k) (fun s => s.G.limit s.K) :=
  grow last

lemma ceil : Paid (r := r) (k := k) (fun s => s.G.ceiling (s.G.limit s.K)) :=
  jump (jump (jump limit))

lemma two : Paid (r := r) (k := k) (fun _ => 2) := paid_const (by norm_num)

lemma scale_degree : Paid (r := r) (k := k) (fun s => (2 : ℝ) ^ s.G.n) := by
  simp only [Charts.n, degree]
  exact paid_const (by positivity)

lemma height : Paid (r := r) (k := k) (fun s => s.G.height (s.G.limit s.K)) :=
  (two.mul dimension).mul (coefficient.mul ((two.mul ceil).mul scale_degree))

lemma accuracy : Paid (r := r) (k := k) (fun s => s.G.accuracy (s.G.limit s.K)) :=
  (combined ceil).mul (scale_degree.pow 2)

lemma palette (hf : Paid f) : Paid (fun s => (paletteSize s.I (f s) : ℝ)) := by
  simp only [paletteSize, rank, digits, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat]
  exact ((two.mul (hf.add (paid_const zero_le_one)).ceil).add (paid_const zero_le_one)).pow r

lemma width (hf : Paid f) : Paid (fun s => (Clusters.width (f s) : ℝ)) := by
  apply ((two.mul hf).add (paid_const zero_le_one)).down
  intro s hs
  refine ⟨Nat.cast_nonneg _, ?_⟩
  rw [Clusters.width, Nat.cast_add, Nat.cast_one]
  exact add_le_add (Nat.floor_le (mul_nonneg (by norm_num) (hf.nonneg hs))) le_rfl

lemma colors : Paid (r := r) (k := k) (fun s => (s.G.colors s.K : ℝ)) :=
  palette (jump (jump start))

lemma colorCap : Paid (r := r) (k := k) (fun s => (s.G.colorCap s.K : ℝ)) :=
  palette (jump (jump limit))

lemma load : Paid (r := r) (k := k) (fun s => (s.G.load s.K : ℝ)) := by
  have hL := width (limit (r := r) (k := k))
  have hR := width (last (r := r) (k := k))
  have hJ := colorCap (r := r) (k := k)
  have hp := ((paid_const (by norm_num : (0 : ℝ) ≤ 4)).mul (hJ.mul hL)).mul (width (two.mul last))
  have hm := (hJ.mul (width ((paid_const (by norm_num : (0 : ℝ) ≤ 6)).mul last))).mul
    ((hR.pow 2).add (hR.pow 4))
  have hh := (paid_const (by norm_num : (0 : ℝ) ≤ 4)).mul
    (palette (height (r := r) (k := k)))
  simp only [Charts.load, Nat.cast_max, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  exact hL.sup (hJ.sup (hp.sup ((two.mul hm).sup hh)))

lemma margin : Paid (r := r) (k := k)
    (fun s => max 1 (Poly.interpolation s.G.d * (2 * s.G.accuracy (s.G.limit s.K)))) := by
  simp only [degree]
  exact (paid_const zero_le_one).sup
    ((paid_const (zero_le_one.trans (Poly.interpolation_ge _))).mul (two.mul accuracy))

end Sample

namespace Charts

theorem polynomial (r k : ℕ) :
    ∃ C : ℕ, 5 ≤ C ∧ ∀ {α : Type u} {ι : Type v} [Fintype ι] (G : Charts α ι) (K T : ℝ),
    Fintype.card ι = r → G.d = k → 2 ≤ T → 0 ≤ K → K ≤ T → G.D ≤ T →
      1 + (G.colors K : ℝ) ≤ T ^ C ∧ (G.load K : ℝ) ≤ T ^ C ∧
      G.height (G.limit K) ≤ T ^ C ∧ G.accuracy (G.limit K) ≤ T ^ C ∧
      ((2 * G.Q) ^ 4 * T ^ C < G.h → G.Long (G.limit K)) := by
  have h : Sample.Paid (r := r) (k := k) (fun s : Sample.{u, v} r k =>
      max (1 + (s.G.colors s.K : ℝ)) (max (s.G.load s.K : ℝ)
      (max (s.G.height (s.G.limit s.K)) (max (s.G.accuracy (s.G.limit s.K))
        (max 1 (Poly.interpolation s.G.d * (2 * s.G.accuracy (s.G.limit s.K)))))))) :=
    ((Sample.paid_const zero_le_one).add Sample.colors).sup
      (Sample.load.sup (Sample.height.sup (Sample.accuracy.sup Sample.margin)))
  obtain ⟨n, hn⟩ := h
  refine ⟨max 5 n, le_max_left _ _, ?_⟩
  intro α ι fin G K T hr hd hT hK hk hD
  let s : Sample r k := ⟨α, ι, G, hr, hd, K, T, hK, hk, hD⟩
  have ha := (hn s hT).2.trans (pow_le_pow_right₀
    (show 1 ≤ T by linarith) (le_max_right 5 n))
  simp only [max_le_iff] at ha
  refine ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ?_⟩
  intro hl
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (max_le ha.2.2.2.2.1 ha.2.2.2.2.2)
      (pow_nonneg (mul_nonneg (by norm_num) G.pos.Qpos.le) 4)) hl

lemma window_long {Y Q t : ℝ} {N : ℕ} (hs : Scale Y Q N)
    (ht : t ≤ (N : ℝ) ^ densityGap) : (2 * Q) ^ 4 * t < Q ^ 20 := by
  have hQ := hs.q16
  have hn : 1 ≤ (N : ℝ) := by linarith [hs.n16]
  have h₁ : t ≤ 3 * Q := ht.trans
    ((Real.rpow_le_rpow_of_exponent_le hn
      (show densityGap ≤ 1 by unfold densityGap; norm_num)).trans
        (by rw [Real.rpow_one]; exact hs.count))
  have h₂ : 48 < Q ^ 15 := by
    apply lt_of_lt_of_le _ (pow_le_pow_right₀ (by linarith : 1 ≤ Q) (show 2 ≤ 15 by decide))
    nlinarith
  have hq := hs.qpos
  calc
    _ ≤ (2 * Q) ^ 4 * (3 * Q) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = Q ^ 5 * 48 := by ring
    _ < Q ^ 5 * Q ^ 15 := mul_lt_mul_of_pos_left h₂ (by positivity)
    _ = _ := by rw [← pow_add]

lemma density_bound {α ι : Type*} [Fintype α] [Fintype ι] {G : Charts α ι}
    {E : Edges α} {T Y : ℝ} {C : ℕ} (hT : 2 ≤ T) (hC : 5 ≤ C)
    (hp : Positions E G.X G.P Y G.Q)
    (hd : Y * G.pos.N ^ 2 ≤ T * countEdges E univ univ) :
    8 * (T ^ C)⁻¹ * (Fintype.card α : ℝ) * G.pos.N ^ 2 ≤ countEdges E univ univ := by
  have ht : 0 < T := by linarith
  have hM : 16 * T ≤ T ^ C := by
    apply le_trans _ (pow_le_pow_right₀ (by linarith : 1 ≤ T) hC)
    rw [show (5 : ℕ) = 4 + 1 by rfl, pow_succ]
    have hv := pow_le_pow_left₀ (by norm_num) hT 4
    norm_num at hv
    exact mul_le_mul_of_nonneg_right hv ht.le
  have hY : (Fintype.card α : ℝ) ≤ 2 * Y := by simpa using hp.card_bound univ
  have he : 0 ≤ countEdges E univ univ := by unfold countEdges; positivity
  rw [show 8 * (T ^ C)⁻¹ * (Fintype.card α : ℝ) * G.pos.N ^ 2 =
      8 * (Fintype.card α : ℝ) * G.pos.N ^ 2 / T ^ C by
        rw [div_eq_mul_inv]; ring, div_le_iff₀ (by positivity)]
  calc
    _ ≤ 8 * (2 * Y) * G.pos.N ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY (by norm_num)) (sq_nonneg _)
    _ = 16 * (Y * G.pos.N ^ 2) := by ring
    _ ≤ 16 * (T * countEdges E univ univ) := mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = countEdges E univ univ * (16 * T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hM he

/-- Supply every graph and scale inequality for the geometric theorem
from one power of T. The density is measured against Y, and need only
be at least the reciprocal of T. -/
theorem polynomial_inputs (r k : ℕ) :
    ∃ C : ℕ, 5 ≤ C ∧
    ∀ {α : Type u} {ι : Type v} [Fintype α] [Fintype ι] [DecidableEq α]
      (G : Charts α ι) (E : Edges α) (K T Y : ℝ),
    Fintype.card ι = r → G.d = k → 2 ≤ T → 0 ≤ K → K ≤ T → G.D ≤ T →
    Scale Y G.Q G.P.card → T ^ C ≤ G.pos.N ^ densityGap → G.Q ^ 20 ≤ G.h →
    Positions E G.X G.P Y G.Q → Y * G.pos.N ^ 2 ≤ T * countEdges E univ univ →
    let d := (T ^ C)⁻¹
    0 < d ∧ d ≤ 1 ∧ (1 + G.colors K : ℝ) * d ≤ 1 ∧ G.pos.N ^ (-densityGap) ≤ 8 * d ∧
    8 * d * (Fintype.card α : ℝ) * G.pos.N ^ 2 ≤ countEdges E univ univ ∧ G.Long (G.limit K) ∧
    (G.load K : ℝ) ≤ G.pos.N ^ ((4 : ℝ) / 100) ∧ G.height (G.limit K) ≤ T ^ C ∧
    G.accuracy (G.limit K) ≤ T ^ C := by
  obtain ⟨C, hC, h⟩ := polynomial.{u, v} r k
  refine ⟨C, hC, ?_⟩
  intro α ι inst fin dec G E K T Y hr hk hT hK hb hD hs ht hh hp hd
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h G K T hr hk hT hK hb hD
  have hT' : 1 ≤ T := by linarith
  have hN : 1 ≤ G.pos.N := by
    change 1 ≤ (G.P.card : ℝ)
    linarith [hs.n16]
  have hT₀ := zero_lt_one.trans_le hT'
  have hn := zero_le_one.trans hN
  refine ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hT'), ?_, ?_,
    density_bound hT hC hp hd, h₅ ((window_long hs ht).trans_le hh), ?_, h₃, h₄⟩
  · rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    exact h₁
  · rw [Real.rpow_neg hn]
    have hle := one_div_le_one_div_of_le (pow_pos hT₀ C) ht
    rw [one_div, one_div] at hle
    exact hle.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  exact h₂.trans (ht.trans (Real.rpow_le_rpow_of_exponent_le hN (by unfold densityGap; norm_num)))

lemma excludes_of_height {α ι : Type*} [Fintype ι] {G : Charts α ι} {K R : ℝ}
    (hh : G.height (G.limit K) ≤ R) (ha : G.accuracy (G.limit K) ≤ R)
    (he : ∀ (x : α) (a : Hor ι), a ≠ 0 → (∀ i, |(a i : ℝ)| ≤ R) →
      ∀ D : Coeff, ¬∀ t : ℝ, |t - G.h * G.X x| ≤ G.h →
        |G.test x a t - rightEval G.d D t| ≤ R) : G.Excludes K := by
  intro x a hne h D hx
  exact he x a hne (fun i => (h i).trans hh) D (fun t ht => (hx t ht).trans ha)

end Charts
end Chowla.CentralLift
