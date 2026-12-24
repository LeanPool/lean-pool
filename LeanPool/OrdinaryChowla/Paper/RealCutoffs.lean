/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Targets
public import Mathlib.Analysis.Asymptotics.Lemmas

/-! # The main affine assertion with real cutoffs

We use the ordinary shift assertion as input. A periodic function on the
integers need only be evaluated at positive integers. All terms with a
nonpositive affine argument vanish under the arithmetic-function convention
at zero. The cutoff runs through all real values, with normalization by the
real cutoff itself.
-/

@[expose] public section
noncomputable section
open Filter Finset ArithmeticFunction
open scoped Topology Asymptotics

namespace Chowla
namespace Paper

theorem sum_starts {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ → A) :
    ∑ n ∈ Icc 1 N, f n = ∑ i ∈ range N, f (i + 1) := by
  symm
  refine sum_bij (fun i _ => i + 1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_Icc.mpr ⟨Nat.succ_pos _, mem_range.mp hi⟩
  · exact fun _ _ _ _ h => Nat.add_right_cancel h
  · intro n hn
    obtain ⟨h1, hN⟩ := mem_Icc.mp hn
    exact ⟨n - 1, mem_range.mpr (by omega), Nat.sub_add_cancel h1⟩

theorem real_cutoff {f : ℕ → ℂ} {z : ℂ}
    (h : Tendsto (fun N : ℕ => (∑ i ∈ range N, f (i + 1)) / (N : ℂ)) atTop (𝓝 z)) :
    Tendsto (fun x : ℝ => (∑ n ∈ Icc 1 ⌊x⌋₊, f n) / (x : ℂ)) atTop (𝓝 z) := by
  have ht : Tendsto (fun x : ℝ => (⌊x⌋₊:ℂ) / (x : ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one]
      using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp tendsto_nat_floor_div_atTop
  have hm := (h.comp (tendsto_nat_floor_atTop (α:=ℝ))).mul ht
  rw [mul_one] at hm
  apply hm.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hn : (⌊x⌋₊:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
  rw [Function.comp_apply, sum_starts, ← mul_div_assoc, div_mul_cancel₀ _ hn]

end Paper

/-- The paper's main theorem, including the optional Möbius powers, as an
ordinary little-o estimate over all real cutoffs. -/
theorem ShiftChowla.real_affine (h : ShiftChowla) {k m : ℕ} (hk : 0 < k)
    (a : Fin k → ℕ) (b : Fin k → ℤ) (ha : ∀ i, 0 < a i)
    (hab : ∀ i j, i ≠ j → (a i : ℤ) * b j ≠ (a j : ℤ) * b i)
    (s : Finset (Fin k)) (r : Fin k → ℕ) (hr : ∀ i ∈ s, Odd (r i))
    (a' : Fin m → ℕ) (b' : Fin m → ℤ) (ha' : ∀ j, 0 < a' j)
    (e : Fin m → ℕ) (he : ∀ j, Even (e j)) (hepos : ∀ j, 0 < e j)
    (c : ℤ → ℂ) (d : ℤ) (hd : 0 < d) (hc : Function.Periodic c d) :
    (fun x : ℝ =>
      ∑ n ∈ Icc 1 ⌊x⌋₊, c n *
        (∏ i, if i ∈ s then
          (moebius (((a i : ℤ) * n + b i).toNat) : ℂ) ^ r i
        else (liouville (((a i : ℤ) * n + b i).toNat) : ℂ)) *
        ∏ j, (moebius (((a' j : ℤ) * n + b' j).toNat) : ℂ) ^ e j) =o[atTop]
      (fun x : ℝ => (x : ℂ)) := by
  have hp : Function.Periodic (fun n : ℕ => c n) d.toNat := by
    intro n
    simp only [Nat.cast_add, Int.toNat_of_nonneg hd.le]
    exact hc n
  refine Asymptotics.isLittleO_of_tendsto' ?_ (Paper.real_cutoff
    (h.target_affine hk a b ha hab s r hr a' b' ha' e he hepos
      (fun n => c n) d.toNat (by omega) hp))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact fun he => (hx.ne' (Complex.ofReal_eq_zero.mp he)).elim

end Chowla
