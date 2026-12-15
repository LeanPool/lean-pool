/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Grade.Rank

/-!
# Scaling in grade
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace C185Grade
/-- The uniform probability measure on `(0, 1]`. -/
def unitLaw : Measure ℝ := volume.restrict (Ioc 0 1)
instance : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw]⟩
/-- The original height law at depth zero and the unit law at positive depths. -/
def base (μ : Measure ℝ) (k : ℕ) := if k=0 then μ else unitLaw
instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) : IsProbabilityMeasure (base μ k) := by
  unfold base; split <;> infer_instance
/-- The scaling amplitude for one coordinate, equal to `c` at positive depth. -/
def weight (c : ℝ) (k : ℕ) := if k=0 then 1 else c
/-- The cutoff `a ^ k` at positive depth and the full space at depth zero. -/
def trunc (a : ℝ) (k : ℕ) : Set ℝ := if k=0 then univ else Iic (a^k)

private theorem scale_unit {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal a • unitLaw.map (fun x => a*x) = volume.restrict (Ioc 0 a) := by
  ext E hE
  have eq : (fun x : ℝ => a*x) ⁻¹' (E ∩ Ioc 0 a) = (fun x : ℝ => a*x) ⁻¹' E ∩ Ioc 0 1 := by
    ext x; simp [ha,ha.ne']
  rw [smul_apply,Measure.map_apply (by fun_prop) hE]
  change ENNReal.ofReal a * (volume.restrict (Ioc 0 1)) (_ ⁻¹' E) = _
  rw [Measure.restrict_apply ((by fun_prop : Measurable (fun x : ℝ => a*x)) hE),←eq,
    Real.volume_preimage_mul_left ha.ne',Measure.restrict_apply hE,←mul_assoc,
    ←ENNReal.ofReal_mul ha.le,abs_of_pos (inv_pos.mpr ha),mul_inv_cancel₀ ha.ne',
      ENNReal.ofReal_one,one_mul]

theorem one_rescale {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r s : ℝ}
    (H : C185Physical.LinearTail μ c r) (hs : 0 < s) (h1 : s ≤ 1) (hr : s ≤ r) (k : ℕ) :
    μ.restrict (trunc s k) =
      ENNReal.ofReal (weight c k * s^k) • (base μ k).map (fun x => s^k*x) := by
  cases k with
  | zero => simp [trunc,weight,base,Measure.map_id']
  | succ k =>
    have ha : 0<s^(k+1) := pow_pos hs _
    have hb : s^(k+1) ≤ r := by
      rw [pow_succ]
      exact (mul_le_of_le_one_left hs.le (pow_le_one₀ hs.le h1)).trans hr
    simp only [trunc,weight,base,Nat.succ_ne_zero,ite_false]
    rw [←restrict_Iio_eq_restrict_Iic,C185Physical.lower_restriction H ha.le hb,
      ←scale_unit ha,smul_smul,ENNReal.ofReal_mul H.slope.le]

variable {I : Type*} [Fintype I]
/-- Scale coordinate `i` by `s` raised to its depth `d i`. -/
def stretch (d : I → ℕ) (s : ℝ) (x : I → ℝ) := fun i => s^(d i) * x i
/-- The product of the individual coordinate scaling weights. -/
def amplitude (d : I → ℕ) (c : ℝ) := ∏ i, weight c (d i)

theorem scaled_box {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r s : ℝ}
    (H : C185Physical.LinearTail μ c r) (hs : 0 < s) (h1 : s ≤ 1) (hr : s ≤ r) (d : I → ℕ) :
    (C185Collar.iid μ I).restrict (univ.pi (fun i => trunc s (d i))) =
    ENNReal.ofReal (amplitude d c*s^(∑ i, d i)) •
      (Measure.pi fun i => base μ (d i)).map (stretch d s) := by
  classical
  rw [Measure.restrict_pi_pi]
  unfold stretch
  rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable _).aemeasurable)]
  apply Measure.pi_eq
  intro t ht
  rw [smul_apply,Measure.pi_pi]
  simp_rw [one_rescale H hs h1 hr,smul_apply,smul_eq_mul]
  rw [Finset.prod_mul_distrib]
  congr 1
  unfold amplitude
  rw [← Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib,ENNReal.ofReal_prod_of_nonneg]
  intro i _; have hc := H.slope; unfold weight; split <;> positivity
end C185Grade
