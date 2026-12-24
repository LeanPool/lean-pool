/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.Strip
public import LeanPool.OrdinaryChowla.Lift.Packing

/-!
# Displacement and strip estimates for labelled graphs

The graph notation preserves each distinct ordered pair of prime labels,
including when many pairs occur between two fixed vertices.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] {B J : ℕ} {X b c : ι → ℝ}
  {S T : Finset ι} {E : Edges ι} {P : Finset ℕ}
  {W ℓ : α → ℝ} {a R K H Y Z Q ε d τ C : ℝ}

/-- Quadruples with a retained pair of labels. -/
def labelQuad (S T : Finset ι) (P : Finset ℕ) (E : Edges ι) :
    Finset ((ι × ℕ) × (ι × ℕ)) :=
  ((S ×ˢ P) ×ˢ (T ×ˢ P)).filter fun e => (e.1.2, e.2.2) ∈ E e.1.1 e.2.1

theorem labelQuad_card (hp : Positions E X P Y Q) (S T : Finset ι) :
    (labelQuad S T P E).card = ∑ i ∈ S, ∑ j ∈ T, (E i j).card := by
  have h : ∀ i j, E i j = (P ×ˢ P).filter (fun e => e ∈ E i j) := by
    intro i j
    ext ⟨p, q⟩
    exact ⟨fun he => mem_filter.mpr ⟨mem_product.mpr (hp.labels he), he⟩,
      fun he => (mem_filter.mp he).2⟩
  refine Eq.trans ?_ (sum_congr rfl (fun i _ => sum_congr rfl fun j _ =>
    congrArg Finset.card (h i j).symm))
  simp only [labelQuad, card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

theorem positions_config (hp : Positions E X P Y Q) (S : Finset ι) :
    Configuration S X Y 2 := by
  refine ⟨fun i _ => ?_, separation_localBound _ hp.sep⟩
  constructor <;> linarith [(hp.scale i).1, (hp.scale i).2, hp.hY]

/-- The signed displacement in the comparison of local charts. -/
def delta (Y : ℝ) (X : ι → ℝ) (i j : ι) (p q : ℕ) : ℝ :=
  Y * Real.log ((q * X j) / (p * X i))

theorem delta_eq (hp : Positions E X P Y Q) {i j : ι} {p q : ℕ} (he : (p, q) ∈ E i j) :
    delta Y X i j p q = displacement Y X X ((i, p), (j, q)) := by
  obtain ⟨hp', hq'⟩ := hp.labels he
  have hp₀ : 0 < (p : ℝ) := hp.qpos.trans_le (hp.band p hp').1
  have hq₀ : 0 < (q : ℝ) := hp.qpos.trans_le (hp.band q hq').1
  have hi := hp.xpos i
  have hj := hp.xpos j
  simp only [delta, displacement, pairLog, Real.log_div (by positivity : (q : ℝ) * X j ≠ 0)
    (by positivity : (p : ℝ) * X i ≠ 0), Real.log_mul hq₀.ne' hj.ne', Real.log_mul hp₀.ne' hi.ne']
  ring

theorem delta_small (hp : Positions E X P Y Q) {i j : ι} {p q : ℕ} (he : (p, q) ∈ E i j) :
    |delta Y X i j p q| ≤ 1 / 10 := by
  obtain ⟨hp', hq'⟩ := hp.labels he
  have hY := hp.ypos
  have hQ := hp.qpos
  have h₁ : Q * Y ≤ p * X i :=
    mul_le_mul (hp.band p hp').1 (hp.scale i).1 hY.le (hQ.trans_le (hp.band p hp').1).le
  have h₂ : Q * Y ≤ q * X j :=
    mul_le_mul (hp.band q hq').1 (hp.scale j).1 hY.le (hQ.trans_le (hp.band q hq').1).le
  have h0 : 0 < Q * Y := by positivity
  rw [delta, abs_mul, abs_of_pos hY, Real.log_div (h0.trans_le h₂).ne' (h0.trans_le h₁).ne',
    abs_sub_comm]
  refine (mul_le_mul_of_nonneg_left ((abs_log_sub_le h0 h₁ h₂).trans
    (div_le_div_of_nonneg_right (hp.loc he) h0.le)) hY.le).trans ?_
  exact le_of_eq (by field_simp)

theorem PrimeQuality.label_short (hp : PrimeQuality Y Q Z) (hZ : Y ^ 2 ≤ Z)
    (hpos : Positions E X (dyadicPrimes Q) Y Q) (hε₀ : Y⁻¹ ≤ ε) (hε₁ : ε ≤ 1)
    (hd : ∀ i ∈ S, ∀ j ∈ T, ∀ ⦃p q⦄, (p, q) ∈ E i j → |delta Y X i j p q - d| ≤ ε) :
    ((∑ i ∈ S, ∑ j ∈ T, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      detectionError * 2 * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      detectionMain * ((S.card : ℝ) * T.card) * ε / Y := by
  rw [← labelQuad_card hpos]
  refine hp.short_interval (c := d) hZ (positions_config hpos S) (positions_config hpos T)
    hε₀ hε₁ (filter_subset _ _) ?_
  rintro ⟨⟨i, p⟩, j, q⟩ he
  obtain ⟨he', hpq⟩ := mem_filter.mp he
  obtain ⟨hi, hj⟩ := mem_product.mp he'
  rw [← delta_eq hpos hpq]
  exact hd _ (mem_product.mp hi).1 _ (mem_product.mp hj).1 hpq

theorem PrimeQuality.label_strip (hp : PrimeQuality Y Q Z)
    (hpos : Positions E X (dyadicPrimes Q) Y Q)
    (hK : 1 ≤ K) (hB : 32 * ((Fintype.card α : ℝ) + 1) * K ≤ B) (hJ : 0 < J)
    (hR : (B : ℝ) ^ Fintype.card α * J ≤ R)
    (hτ : R * τ ≤ 1 / 32) (hn : StripNormal a ℓ)
    (hg : HorizontalGap W R) (hW : ∀ t, |W t| ≤ H)
    (hZ : Y + 16 * Y * (R + Fintype.card α * ((R + 1) * H)) ≤ Z)
    (he : ∀ i ∈ S, ∀ j ∈ T, ∀ ⦃p q⦄, (p, q) ∈ E i j →
      InStrip a ℓ W K τ (b i - c j) (delta Y X i j p q)) :
    ((∑ i ∈ S, ∑ j ∈ T, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      detectionError * 2 * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      detectionMain * ((S.card : ℝ) * T.card) / (Y * (J : ℝ)) := by
  rw [← labelQuad_card hpos]
  refine hp.strip_count (b := b) (c := c) (positions_config hpos S) (positions_config hpos T)
    hK hB hJ hR hτ hn hg hW hZ (filter_subset _ _) ?_ ?_
  · rintro ⟨⟨i, p⟩, j, q⟩ h
    have hpq := (mem_filter.mp h).2
    rw [← delta_eq hpos hpq]
    exact (delta_small hpos hpq).trans (by norm_num)
  · rintro ⟨⟨i, p⟩, j, q⟩ h
    obtain ⟨he', hpq⟩ := mem_filter.mp h
    obtain ⟨hi, hj⟩ := mem_product.mp he'
    rw [← delta_eq hpos hpq]
    exact he _ (mem_product.mp hi).1 _ (mem_product.mp hj).1 hpq

/-- Cost per vertex of the two endpoint sets. -/
def stripCost (Q : ℝ) (J : ℕ) : ℝ :=
  detectionError * 2 * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) +
    detectionMain * 2 / (J : ℝ)

theorem stripCost_nonneg (Q : ℝ) (J : ℕ) : 0 ≤ stripCost Q J := by
  unfold stripCost
  have hx := detectionError_pos
  have hy := detectionMain_pos
  positivity

theorem PrimeQuality.strip_charge (hp : PrimeQuality Y Q Z)
    (hpos : Positions E X (dyadicPrimes Q) Y Q)
    (hK : 1 ≤ K) (hB : 32 * ((Fintype.card α : ℝ) + 1) * K ≤ B) (hJ : 0 < J)
    (hR : (B : ℝ) ^ Fintype.card α * J ≤ R)
    (hτ : R * τ ≤ 1 / 32) (hn : StripNormal a ℓ)
    (hg : HorizontalGap W R) (hW : ∀ t, |W t| ≤ H)
    (hZ : Y + 16 * Y * (R + Fintype.card α * ((R + 1) * H)) ≤ Z)
    (he : ∀ i ∈ S, ∀ j ∈ T, ∀ ⦃p q⦄, (p, q) ∈ E i j →
      InStrip a ℓ W K τ (b i - c j) (delta Y X i j p q)) :
    ((∑ i ∈ S, ∑ j ∈ T, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      stripCost Q J * ((S.card : ℝ) + T.card) := by
  refine (PrimeQuality.label_strip hp hpos hK hB hJ hR hτ hn hg hW hZ he).trans ?_
  rw [stripCost, add_mul]
  have hx := detectionError_pos
  have hy := detectionMain_pos
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
  · rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [show 0 ≤ (S.card : ℝ) * T.card by positivity]⟩
  · have hY := hp.Y_pos
    have ht := hpos.card_bound T
    calc
      _ ≤ detectionMain * (((S.card : ℝ) + T.card) * (2 * Y)) / (Y * (J : ℝ)) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul (le_add_of_nonneg_right (Nat.cast_nonneg _)) ht
            (Nat.cast_nonneg _) (by positivity)) hy.le) (by positivity)
      _ = _ := by field_simp

end Chowla.PrimeTwist.Spectrum
