/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdTable
public import LeanPool.ConservedThermalRegister.C200UnconditionalDigits

/-! # The tangible Gaussian dyadic table supplies the original native digit-coupling certificate
No table of joint register outputs is assumed. One blank and each read are coupled under
the very same filled native rows; only the rounded-down shared mass counts. -/

@[expose] public section

namespace C200.Coding.Resource
open Finset C200.Physical C200.Entropy.Pulse
open scoped ENNReal
/-- Upper bound on missing probability for cells at cutoff m and denominator N. -/
def missing {m : ℕ} (cell : Sites m → ℚ × ℚ) (N : ℕ) : ℚ :=
  (2 * (1 / 2 : ℚ) ^ m + ∑ i, ((cell i).2 - (cell i).1)) / partitionUp m cell +
    (2 * m + 1 : ℕ) / (N : ℚ)
private theorem one_sub_pow {x : ℝ} (hx : 0 ≤ x) (tx : x ≤ 1) (n : ℕ) :
    1 - x ^ n ≤ n * (1 - x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]; push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hx tx (n := n))) (sub_nonneg.mpr tx)]
theorem mass_pow {R : ℕ} (a : Fin R → ℝ) {δ : ℝ} (pos : 0 ≤ δ)
    (small : δ ≤ 1) (ha : ∀ j, 1 - δ ≤ a j) (L : ℕ) : 1 - (∏ j, a j) ^ L ≤ (R * L : ℕ) * δ :=
  by
  have h : (1 - δ) ^ R ≤ ∏ j, a j := by
    simpa using
      Finset.prod_le_prod₀ (s := univ) (fun (j : Fin R) _ => sub_nonneg.mpr small)
        (fun j _ => ha j)
  have low := pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr small) R) h L
  rw [← pow_mul] at low
  have b := one_sub_pow (sub_nonneg.mpr small) (by linarith : 1 - δ ≤ 1) (R * L)
  linarith
theorem epush_site_le {m : ℕ} (p : ℤ → ℝ≥0∞) (a : Sites m → ℝ≥0∞) (h : ∀ i, a i ≤ p (site i))
    (z : ℤ) : epush a site z ≤ p z := by
  classical
  by_cases e : ∃ i : Sites m, site i = z
  · obtain ⟨j, rfl⟩ := e
    simpa [epush, tsum_fintype, (site_injective m).eq_iff] using h j
  · have hh : ∀ i : Sites m, site i ≠ z := fun i h => e ⟨i, h⟩
    simp [epush, hh]
theorem epush_mass {m : ℕ} (a : Sites m → ℕ) (N : ℕ) :
    (∑' z : ℤ, epush (fun i => posRat ((a i : ℚ) / N)) site z).toReal =
      (∑ i, a i : ℕ) / (N : ℝ) :=
  by
  have h := epush_eval (fun i => posRat ((a i : ℚ) / N)) (@site m) (fun _ : ℤ => 1)
  simp only [mul_one, tsum_fintype (β := Sites m)] at h
  rw [h]; unfold posRat
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  push_cast; rw [sum_div]
theorem sameBoltz (u T : ℝ) : boltzmann u T = gWeight (1 / (2 * T)) u := by
  funext z
  unfold boltzmann gWeight; congr 1; ring
/-- Construct the old v14 DigitCertificate from *computed* one-site endpoint cells,
a shared magnitude bound, and a checked scalar precision budget. Its q rows are the
executable filled fractions; its shared part is based only on digits before filling. -/
noncomputable def coldCert {R : ℕ} (u T : Fin R → ℝ) (ht : ∀ j, 0 < T j) (τ : ℝ) (L m N : ℕ)
    (hu : ∀ j, 2 * |u j| ≤ m) (cut : ∀ j, 8 * T j ≤ m) (hN : 0 < N)
    (cell : Fin R → Sites m → ℚ × ℚ)
    (lo : ∀ j i, ((cell j i).1 : ℝ) ≤ gWeight (1 / (2 * T j)) (u j) (site i))
    (hi : ∀ j i, gWeight (1 / (2 * T j)) (u j) (site i) ≤ ((cell j i).2 : ℝ)) (δ : ℚ)
    (δp : 0 ≤ δ) (δs : δ ≤ 1) (budget : ∀ j, missing (cell j) N ≤ δ)
    (target : 2 * (R * L : ℕ) * (δ : ℝ) ≤ Real.exp (-τ * L)) : DigitCertificate u T τ L :=
  by
  have up (j : Fin R) : 0 < partitionUp m (cell j) :=
    by
    have h := partition_covers (ht j) m (hu j) (cut j) (cell j) (hi j)
    have tj := ht j
    exact_mod_cast
      (gaussian_partition_pos (by positivity : 0 < 1 / (2 * T j)) (u j)).trans_le h
  have order (j : Fin R) (i : Sites m) : max 0 (cell j i).1 ≤ (cell j i).2 :=
    by
    apply max_le
    · exact_mod_cast (Real.exp_pos _).le.trans (hi j i)
    · exact_mod_cast (lo j i).trans (hi j i)
  let q := fun (j : Fin R) (i : Sites m) => (filled (cell j) N i : ℚ) / N
  let a := fun (j : Fin R) (i : Sites m) => (digits (cell j) N i : ℚ) / N
  let w := fun j => epush (fun i => posRat (a j i)) site
  refine
    ⟨Sites m, inferInstance, q, by intro j i; dsimp [q]; positivity, ?_, site, w, ?_, ?_, ?_⟩
  · intro j; dsimp [q];
    rw [← sum_div, ← Nat.cast_sum, filled_mass (cell j) (up j) (order j), div_self];
    exact_mod_cast hN.ne'
  · intro j z
    apply epush_site_le
    intro i; unfold thermalSite posRat
    rw [sameBoltz]; apply ENNReal.ofReal_le_ofReal
    simpa only [a, gLaw, Rat.cast_div, Rat.cast_natCast] using
      digit_below (ht j) m (hu j) (cut j) (cell j) (lo j) (hi j) N hN i
  · intro j z; apply image_le; intro i; apply ENNReal.ofReal_le_ofReal
    apply Rat.cast_le.mpr; dsimp [a, q, filled]; gcongr; omega
  · rw [ENNReal.toReal_pow, ENNReal.toReal_prod]
    let s := fun j => (∑' z, w j z).toReal
    have eq (j) : s j = (∑ i, digits (cell j) N i : ℕ) / (N : ℝ) := epush_mass _ _
    have b (j) : 1 - (δ : ℝ) ≤ s j :=
      by
      have defic : 1 - (∑ i, digits (cell j) N i : ℕ) / (N : ℚ) ≤ δ :=
        (exact_deficit_bound (cell j) (up j) hN).trans (budget j)
      rw [eq]; have ba : 1 - δ ≤ (∑ i, digits (cell j) N i : ℕ) / (N : ℚ) := by linarith
      simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast] using
        (Rat.cast_le (K := ℝ)).mpr ba
    have h :=
      mass_pow s (by exact_mod_cast δp)
        (by exact_mod_cast δs) b L
    change 2 * (1 - (∏ j, s j) ^ L) ≤ _
    linarith only [h, target]
end C200.Coding.Resource
