/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.CountableRotors
public import LeanPool.ConservedThermalRegister.RateDecoderJoin

/-! # Integer Origin Bound -/

@[expose] public section

namespace C200.Physical
open Finset U3 Filter
open scoped ENNReal Topology
noncomputable section

/-- Every atom of a probability on a finite group is finite, even if the underlying
iid law came from an infinite lattice. -/
theorem finite_atom {G : Type*} [Fintype G] (p : G → ℝ≥0∞) (pn : ∑ i, p i = 1) (g : G) :
    p g ≠ ∞ := by
  apply ne_top_of_le_ne_top ENNReal.one_ne_top
  rw [← pn]
  exact single_le_sum (f := p) (fun _ _ => zero_le) (mem_univ g)

/-- Exact native probability as a real mass, with all integer preimages included. -/
def chargeMass (w : ℤ → ℝ≥0∞) (d : ℕ) (g : G d) : ℝ :=
  (integerCharge w d g).toReal

/-- Resolving the genuine finite observation of an integer rotor never loses mass. -/
theorem site_norm (w : ℤ → ℝ≥0∞) (hw : ∑' n, w n = 1) (d : ℕ) :
    ∑ y, siteContribution w d y = 1 :=
  by
  have h := epush_eval w (fun a => ((F (d + 1) * a : ℤ) : G (d + 1))) (fun _ => 1)
  simpa only [siteContribution, mul_one, tsum_fintype, hw] using h

/-- Real finite observation masses remain normalized. -/
theorem toReal_norm {G : Type*} [Fintype G] (p : G → ℝ≥0∞) (pn : ∑ x, p x = 1) :
    ∑ x, (p x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun x _ => finite_atom p pn x), pn, ENNReal.toReal_one]

/--
A native finite push commutes with taking real probability values, without any ∞−∞ algebra. -/
theorem epush_real {A B : Type*} [Fintype A] (p : A → ℝ≥0∞) (pn : ∑ x, p x = 1) (f : A → B)
    (b : B) : (epush p f b).toReal = pushLaw (fun a => (p a).toReal) f b := by
  classical
  unfold epush pushLaw; rw [tsum_fintype, ENNReal.toReal_sum]
  · apply sum_congr rfl; intro a _; by_cases h : f a = b <;> simp [h]
  · intro a _; by_cases h : f a = b <;> simp [h, finite_atom p pn a]

/-- At every depth, successive likelihood decisions on the signed K-report vector attain
the exact whole-origin upper error bound for the untruncated iid integer rotor experiment.
The only asymptotic input is the defining spatial entropy rate 1−C of that same law;
no per-level separation, consistency law, finite-alphabet cutoff, or oracle origin is assumed.
-/
theorem integer_origin_upper (w : ℤ → ℝ≥0∞) (hw : ∑' n, w n = 1) {C : ℝ} (hC : 0 ≤ C)
    (lim : Tendsto (fun n : ℕ => Hfin (chargeMass w n) / n) atTop (𝓝 (1 - C))) (K d : ℕ) :
    experiment K (chargeMass w d)
        (fun g y => chargeLoss g (originDecoder K d (chargeMass w d) y)) ≤
      d * (Real.sqrt (1 - C ^ 2) ^ K / 2) :=
  by
  apply
    native_origin_upper_of_rate (chargeMass w) (fun _ _ => ENNReal.toReal_nonneg)
      (fun d => toReal_norm _ (integerCharge_norm w hw d))
      (fun d y => (siteContribution w d y).toReal) (fun _ _ => ENNReal.toReal_nonneg)
      (fun d => toReal_norm _ (site_norm w hw d)) _ _ hC lim
  · intro n; funext x
    change pushLaw (fun z => (integerCharge w (n + 1) z).toReal) (nativeDrop n) x = _
    rw [← epush_real _ (integerCharge_norm w hw (n + 1)), integerCharge_drop w hw]; rfl
  · intro n; funext y
    unfold chargeMass appendLaw
    rw [integerCharge_append, ENNReal.toReal_sum]
    · simp only [ENNReal.toReal_mul]
    · intro g _;
      exact
        ENNReal.mul_ne_top (finite_atom _ (integerCharge_norm w hw n) _)
          (finite_atom _ (site_norm w hw n) _)

end
end C200.Physical
