/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Factor
public import LeanPool.LiebPermanentalDominance.LiebAll.Permanent.Principal

/-! # A lower bound for the translated integrand after phase averaging -/

public section
namespace Lieb.Shift
open Real Finset Matrix MeasureTheory Lieb.Frame
open scoped ComplexOrder

variable {n : ℕ} {V : Mat n} {w : Fin n → ℂ}

/-- The affine radial factor evaluated at one coordinate of the sample. -/
@[expose] noncomputable def affine (V : Mat n) {w : Fin n → ℂ}
    (p : ∀ i, Witness (‖(V *ᵥ w) i‖ ^ 2)) (z : Fin n → ℂ) (i : Fin n) :=
  (p i).G (‖(V *ᵥ z) i‖^2)

/-- The contribution obtained by replacing one coordinate factor with its radial defect. -/
@[expose] noncomputable def error (V : Mat n) {w : Fin n → ℂ}
    (p : ∀ i, Witness (‖(V *ᵥ w) i‖ ^ 2)) (i : Fin n) (z : Fin n → ℂ) :=
  (∏ j ∈ univ.erase i, affine V p z j) * (p i).d (‖(V *ᵥ z) i‖^2)

/-- The product of the affine factors across all coordinates. -/
@[expose] noncomputable def total (V : Mat n) {w : Fin n → ℂ}
    (p : ∀ i, Witness (‖(V *ᵥ w) i‖ ^ 2)) (z : Fin n → ℂ) :=
  ∏ i, affine V p z i

variable (p : ∀ i, Witness (‖(V *ᵥ w) i‖ ^ 2))

theorem normalized_product (z : Fin n → ℂ) :
    total V p z = (∏ i, (p i).G 1) * integrand V (fun i => (p i).prob) z := by
  rw [total, integrand, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => ((p i).normalize _).symm

theorem continuous_integrand (V : Mat n) (t : Fin n → ℝ) : Continuous (integrand V t) := by
  unfold integrand mulVec dotProduct
  fun_prop

theorem phase_bound (z : Fin n → ℂ) :
    2*π * (exp (-Phase.energy w) * (total V p z + ∑ i, error V p i z)) ≤
      average w (integrand V fun i => (p i).t) z := by
  choose F hf hc hd using fun i => (p i).check _ (sq_nonneg ‖(V *ᵥ z) i‖)
  choose ρ hρ using fun i => factor_lower (hf i) ((V *ᵥ z) i) ((V *ᵥ w) i) (hc i)
  have hlin := linearize (affine V p z) F (fun i => (p i).d (‖(V *ᵥ z) i‖^2))
    (fun i => (p i).pos (sq_nonneg _)) hf hd
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hlin (exp_pos _).le) two_pi_pos.le) ?_
  refine mean_lower (continuous_integrand _ _) _ _ (fun u => ∏ i, (1 + ρ i*u))
    (by fun_prop) (by simp) (prod_nonneg fun i _ => (hf i).le) ?_
  intro u hu
  rw [norm_prod, ← prod_pow, ← prod_mul_distrib, integrand, mulVec_add, mulVec_smul]
  exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (hf i).le (sq_nonneg _))
    (fun i _ => hρ i u hu)

theorem total_integral :
    Integrable (total V p) (stdComplexGaussian (Fin n)) ∧
    ∫ z, total V p z ∂stdComplexGaussian (Fin n) =
      (∏ i, (p i).G 1) * (thin (V * Vᴴ) (fun i => (p i).prob)).permanent.re := by
  have h := integral_thin V (fun i => (p i).prob_mem.1) (fun i => (p i).prob_mem.2)
  refine ⟨(h.1.const_mul _).congr (ae_of_all _ fun z => (normalized_product p z).symm), ?_⟩
  simp_rw [normalized_product p, integral_const_mul, h.2]

theorem error_int (i : Fin n) : Integrable (error V p i) (stdComplexGaussian (Fin n)) := by
  obtain ⟨C,hC⟩ := (p i).bounded
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 le_rfl)
  have ha := (p i).ha
  have hm := (p i).radial.meas
  refine (((total_integral p).1.div_const (p i).a).mul_const C).mono' ?_ (ae_of_all _ fun z => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold error affine Witness.G mulVec dotProduct
    fun_prop
  have hg (j) : 0 < affine V p z j := (p j).pos (sq_nonneg _)
  have hprod := prod_nonneg (s := univ.erase i) fun j _ => (hg j).le
  have hlo : (p i).a ≤ affine V p z i :=
    le_add_of_nonneg_right (mul_nonneg (p i).hb (sq_nonneg _))
  rw [error, norm_mul, Real.norm_of_nonneg hprod, total, ← mul_prod_erase univ _ (mem_univ i)]
  exact mul_le_mul ((le_div_iff₀ ha).mpr (by rw [mul_comm]; gcongr)) (hC _ (sq_nonneg _))
    (norm_nonneg _) (div_nonneg (mul_nonneg (hg i).le hprod) ha.le)

theorem error_nonneg (hd : ∀ i, (V * Vᴴ) i i = 1) (i : Fin n) :
    0 ≤ ∫ z, error V p i z ∂stdComplexGaussian (Fin n) :=
  (p i).radial.tilt (univ.erase i) V (fun j => (p j).ha.le) (fun j => (p j).hb)
    (w := V i) (hd i) (error_int p i)

end Lieb.Shift
