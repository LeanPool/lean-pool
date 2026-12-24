/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Products
public import LeanPool.OrdinaryChowla.Law.Select

/-! # Weighted finite Jensen transfer

The maximizing wave for a predicted word gives real supporting coefficients.
The difference-set hypothesis makes each coefficient available for testing
the prediction at its own site. Summing the resulting residual tests pays
once per site, independently of the number of candidate waves.
-/

@[expose] public section

open Finset
noncomputable section
namespace Chowla.Law

variable {D : Type*} [Fintype D] [Nonempty D] {H : ℕ}
variable {u : Cut} {b : ℕ} {V f g : Obs} {C t : ℝ}

/-- A weighted word on the sites from zero through `H-1`. -/
def waveWord (V f : Obs) (X n : ℕ) (i : Fin H) : ℝ :=
  V X (n + i.val) * f X (n + i.val)

/-- The largest absolute weighted wave sum, without dividing by the length. -/
def waveMax (W : D → Fin H → ℂ) (V f : Obs) : Obs := fun X n =>
  ‖waveSum (W (waveIndex W (waveWord V f X n))) (waveWord V f X n)‖

theorem waveMax_nonneg (W : D → Fin H → ℂ) (V f : Obs) (X n : ℕ) :
    0 ≤ waveMax W V f X n :=
  norm_nonneg _

theorem norm_waveSum_le_waveMax (W : D → Fin H → ℂ) (V f : Obs) (X n : ℕ) (d : D) :
    ‖waveSum (W d) (fun i => V X (n + i.val) * f X (n + i.val))‖ ≤ waveMax W V f X n :=
  norm_le_waveIndex W (waveWord V f X n) d

theorem waveMax_le_iff (W : D → Fin H → ℂ) (V f : Obs) (X n : ℕ) (A : ℝ) :
    waveMax W V f X n ≤ A ↔
    ∀ d, ‖waveSum (W d) (fun i => V X (n + i.val) * f X (n + i.val))‖ ≤ A :=
  ⟨fun h d => (norm_waveSum_le_waveMax W V f X n d).trans h,
    fun h => h (waveIndex W (waveWord V f X n))⟩

/-- Real supporting coefficients with the weight included. -/
def waveTest (W : D → Fin H → ℂ) (V f : Obs) (i : Fin H) : Obs := fun X n =>
  V X (n + i.val) * selectedWave W (waveWord V f X n) i

theorem abs_waveTest_le (W : D → Fin H → ℂ) (hW : ∀ d i, ‖W d i‖ ≤ 1)
    (V f : Obs) (i : Fin H) (X n : ℕ) :
    |waveTest W V f i X n| ≤ |V X (n + i.val)| := by
  rw [waveTest, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    ((abs_selectedWave_le W (waveWord V f X n) i).trans (hW _ i))

private theorem waveTest_sum (W : D → Fin H → ℂ) (V f g : Obs) (X n : ℕ) :
    ∑ i : Fin H, g X (n + i.val) * waveTest W V f i X n =
    ∑ i : Fin H, waveWord V g X n i * selectedWave W (waveWord V f X n) i := by
  refine sum_congr rfl fun i _ => ?_
  rw [waveTest, mul_left_comm, ← mul_assoc]
  rfl

theorem waveMax_eq_sum (W : D → Fin H → ℂ) (V f : Obs) (X n : ℕ) :
    waveMax W V f X n = ∑ i : Fin H, f X (n + i.val) * waveTest W V f i X n := by
  rw [waveTest_sum, sum_mul_selectedWave_self]
  rfl

theorem abs_sum_waveTest_le (W : D → Fin H → ℂ) (V f g : Obs) (X n : ℕ) :
    |∑ i : Fin H, g X (n + i.val) * waveTest W V f i X n| ≤ waveMax W V g X n := by
  rw [waveTest_sum]
  exact (abs_sum_mul_selectedWave_le W (waveWord V f X n) (waveWord V g X n)).trans
    (norm_waveSum_le_waveMax W V g X n _)

/-- A pointwise supporting inequality, with the optimizer chosen using `f` alone. -/
theorem waveMax_sub_le (W : D → Fin H → ℂ) (V f g : Obs) (X n : ℕ) :
    waveMax W V f X n - waveMax W V g X n ≤
      ∑ i : Fin H, (f X (n + i.val) - g X (n + i.val)) * waveTest W V f i X n := by
  simp only [sub_mul, sum_sub_distrib]
  rw [waveMax_eq_sum W V f]
  exact sub_le_sub_left ((le_abs_self _).trans (abs_sum_waveTest_le W V f g X n)) _

theorem Bdd.waveTest (hV : Bdd V) (W : D → Fin H → ℂ) (f : Obs) (i : Fin H) :
    Bdd (waveTest W V f i) := by
  obtain ⟨C, hC⟩ := (Set.finite_range (fun d => ‖W d i‖)).bddAbove
  exact (hV.comp (· + i.val)).mul (g := fun X n => selectedWave W (waveWord V f X n) i)
    ⟨C, fun X n => (abs_selectedWave_le W (waveWord V f X n) i).trans (hC ⟨_, rfl⟩)⟩

theorem Bdd.waveMax (hV : Bdd V) (hf : Bdd f) (W : D → Fin H → ℂ) :
    Bdd (waveMax W V f) := by
  rw [show Law.waveMax W V f =
    (fun X n => ∑ i : Fin H, f X (n + i.val) * Law.waveTest W V f i X n) from
      funext fun X => funext (waveMax_eq_sum W V f X)]
  exact bdd_sum univ (fun i X n => f X (n + i.val) * Law.waveTest W V f i X n)
    (fun i _ => (hf.comp (· + i.val)).mul (hV.waveTest W f i))

theorem waveMax_le_sum (W : D → Fin H → ℂ) (hW : ∀ d i, ‖W d i‖ ≤ 1)
    (V f : Obs) (X n : ℕ) :
    waveMax W V f X n ≤ ∑ i : Fin H, |V X (n + i.val)| * |f X (n + i.val)| := by
  rw [waveMax_eq_sum]
  refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_waveTest_le W hW V f i X n) (abs_nonneg _)

private theorem waveMax_sub_le_sum (W : D → Fin H → ℂ) (hW : ∀ d i, ‖W d i‖ ≤ 1)
    (V f g : Obs) (X n : ℕ) :
    waveMax W V f X n - waveMax W V g X n ≤
      ∑ i : Fin H, |V X (n + i.val)| * |f X (n + i.val) - g X (n + i.val)| := by
  refine (waveMax_sub_le W V f g X n).trans (sum_le_sum fun i _ => (le_abs_self _).trans ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_waveTest_le W hW V f i X n) (abs_nonneg _)

/-- Weighted ℓ¹ stability for finite wave maxima. -/
theorem abs_waveMax_sub_le (W : D → Fin H → ℂ) (hW : ∀ d i, ‖W d i‖ ≤ 1)
    (V f g : Obs) (X n : ℕ) :
    |waveMax W V f X n - waveMax W V g X n| ≤
      ∑ i : Fin H, |V X (n + i.val)| * |f X (n + i.val) - g X (n + i.val)| := by
  refine abs_le.mpr ⟨?_, waveMax_sub_le_sum W hW V f g X n⟩
  rw [neg_le, neg_sub]
  simpa only [abs_sub_comm (g X _) (f X _)] using waveMax_sub_le_sum W hW V g f X n

/-- Flipping every sign of a word preserves its maximum. -/
theorem waveMax_neg (W : D → Fin H → ℂ) (V f : Obs) :
    waveMax W V (fun X n => -f X n) = waveMax W V f := by
  funext X n
  have h (d : D) :
      ‖waveSum (W d) (fun i => V X (n + i.val) * -f X (n + i.val))‖ =
      ‖waveSum (W d) (fun i => V X (n + i.val) * f X (n + i.val))‖ := by
    simp only [waveSum, mul_neg, Complex.ofReal_neg, neg_mul, sum_neg_distrib, norm_neg]
  apply le_antisymm
  · refine (waveMax_le_iff _ _ _ _ _ _).mpr fun d => ?_
    rw [h]
    exact norm_waveSum_le_waveMax W V f X n d
  · refine (waveMax_le_iff _ _ _ _ _ _).mpr fun d => ?_
    rw [← h]
    exact norm_waveSum_le_waveMax W V (fun X n => -f X n) X n d

/-- Stationarity reduces the integrated stability cost to one site. -/
theorem abs_I_waveMax_sub_le (u : Cut) (b : ℕ) (W : D → Fin H → ℂ)
    (hW : ∀ d i, ‖W d i‖ ≤ 1) (hV : Bdd V) (hf : Bdd f) (hg : Bdd g) :
    |I u b (waveMax W V f) - I u b (waveMax W V g)| ≤
      H * I u b (fun X n => |V X n| * |f X n - g X n|) := by
  let A : Obs := fun X n => |V X n| * |f X n - g X n|
  let T : Fin H → Obs := fun i X n => A X (n + i.val)
  have hA : Bdd A := hV.abs.mul (hf.sub hg).abs
  have hT : ∀ i ∈ univ, Bdd (T i) := fun i _ => hA.comp (· + i.val)
  have hdiff := (hV.waveMax hf W).sub (hV.waveMax hg W)
  rw [← I_sub u b (hV.waveMax hf W) (hV.waveMax hg W)]
  refine (abs_I_le u b hdiff).trans ((I_mono u b hdiff.abs (bdd_sum univ T hT)
    (abs_waveMax_sub_le W hW V f g)).trans ?_)
  rw [I_sum u b univ T hT]
  simp only [T, I_shift u b hA, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_rfl

/-- If the prediction omits all differences of sites, its supporting
coefficient at site `i` omits the sign queried at `i`. -/
theorem exterior_waveTest (W : D → Fin H → ℂ) (hV : Reads ∅ V)
    (hE : Exterior (((range H) ×ˢ (range H)).image (fun p => (p.1 : ℚ) - p.2)) f)
    (i : Fin H) : Exterior {↑i.val} (waveTest W V f i) := by
  have hshift (j : Fin H) : Exterior {(i.val : ℚ)} (fun X n => V X (n + j.val)) := by
    have hbase : Reads ∅ (fun X n => V X (n + j.val)) := by simpa using hV.shift j.val
    exact hbase.base
  have hword : ∀ j : Fin H, Exterior {↑i.val} (fun X n => waveWord V f X n j) :=
    fun j => (hshift j).mul (hE.shift_of_differences i.val (mem_range.mpr i.isLt)
      j.val (mem_range.mpr j.isLt))
  exact (hshift i).mul (Exterior.selected_wave_real hword W i)

/-- Transfer a weighted maximum to the signs. The residual cost is independent
of the number of waves. No positivity assumption on the weight is required. -/
theorem Fit.wave_jensen (hf : Fit u b f (t ^ 2)) (ht : 0 < t) (W : D → Fin H → ℂ)
    (hW : ∀ d i, ‖W d i‖ ≤ 1) (hV : Reads ∅ V) (hC : ∀ X n, |V X n| ≤ C)
    (hE : Exterior (((range H) ×ˢ (range H)).image (fun p => (p.1 : ℚ) - p.2)) f) :
    I u b (waveMax W V f) ≤ I u b (waveMax W V (fun _ n => L n)) +
      H * (t ^ 2 * (b * C ^ 2) + t ^ 2) / (2 * t) := by
  let R : Fin H → Obs := fun i X n =>
    (f X (n + i.val) - L (n + i.val)) * waveTest W V f i X n
  have hR : ∀ i ∈ univ, Bdd (R i) := fun i _ =>
    ((hf.bound.bdd.comp (· + i.val)).sub (bdd_L.comp (· + i.val))).mul (hV.bdd.waveTest W f i)
  have htest (i : Fin H) : I u b (R i) ≤ (t ^ 2 * (b * C ^ 2) + t ^ 2) / (2 * t) := by
    have h := hf.test i.val (exterior_waveTest W hV hE i)
      (fun X n => (abs_waveTest_le W hW V f i X n).trans (hC X _)) ht
    have he : (fun X n => (L (n + i.val) - f X (n + i.val)) * waveTest W V f i X n) =
        (fun X n => (-1) * R i X n) := by
      funext X n
      simp only [R, neg_one_mul, ← neg_mul, neg_sub]
    rw [he, I_const_mul u b _ (hR i (mem_univ i)), neg_one_mul, abs_neg] at h
    exact (le_abs_self _).trans h
  rw [add_comm, ← sub_le_iff_le_add, ← I_sub u b (hV.bdd.waveMax hf.bound.bdd W)
    (hV.bdd.waveMax bdd_L W)]
  refine (I_mono u b ((hV.bdd.waveMax hf.bound.bdd W).sub (hV.bdd.waveMax bdd_L W))
    (bdd_sum univ R hR) (waveMax_sub_le W V f (fun _ n => L n))).trans ?_
  rw [I_sum u b univ R hR]
  refine (sum_le_card_nsmul univ (fun i => I u b (R i))
    ((t ^ 2 * (b * C ^ 2) + t ^ 2) / (2 * t)) (fun i _ => htest i)).trans ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc]

end Chowla.Law
