/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Analysis.ODE.ScalarCofactorSign

/-! # Cofactor sign preservation from any point of a closed interval
Source: manuscript §2.2, line 209, and §2.4, lines 269–280.
-/

@[expose] public section

open Set
namespace Hilbert16

/-- Strict negativity propagates in both time directions along a scalar cofactor
ODE. Source: §2.2, line 209. For a later point translate the initial time to zero;
for an earlier point reverse time, negating the continuous cofactor. Apply the
closed-interval sign theorem to the resulting interval in either case.
DAG: G05_ScalarCofactorSignOn. -/
theorem scalarCofactorSignOn {f K : ℝ → ℝ} {a b c : ℝ}
    (hK : ContinuousOn K (Icc a b))
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (K t * f t) (Icc a b) t)
    (hc : c ∈ Icc a b) (h0 : f c < 0) : ∀ t ∈ Icc a b, f t < 0 := by
  intro t ht
  by_cases hct : c ≤ t
  · have hmaps (r : ℝ) (hr : r ∈ Icc 0 (t - c)) : r + c ∈ Icc a b :=
      ⟨by linarith [hr.1, hc.1], by linarith [hr.2, ht.2]⟩
    have hsign := scalarCofactorSign
      (hK.comp (continuous_id.add_const c).continuousOn hmaps)
      (K := fun r ↦ K (r + c)) (f := fun r ↦ f (r + c)) (b := t - c) (fun r hr ↦ by
        simpa only [Function.comp_def, id_eq, mul_one] using
          (hf (r + c) (hmaps r hr)).comp r
            ((hasDerivAt_id r).add_const c).hasDerivWithinAt hmaps)
      (by simpa using h0) (t - c) ⟨sub_nonneg.mpr hct, le_rfl⟩
    simpa using hsign
  · have htc : t ≤ c := (lt_of_not_ge hct).le
    have hmaps (r : ℝ) (hr : r ∈ Icc 0 (c - t)) : c - r ∈ Icc a b :=
      ⟨by linarith [hr.2, ht.1], by linarith [hr.1, hc.2]⟩
    have hsign := scalarCofactorSign
      ((hK.comp (continuous_const.sub continuous_id).continuousOn hmaps).neg)
      (K := fun r ↦ -K (c - r)) (f := fun r ↦ f (c - r)) (b := c - t) (fun r hr ↦ by
        simpa only [Function.comp_def, id_eq, mul_neg_one, neg_mul] using
          (hf (c - r) (hmaps r hr)).comp r
            ((hasDerivAt_id r).const_sub c).hasDerivWithinAt hmaps)
      (by simpa using h0) (c - t) ⟨sub_nonneg.mpr htc, le_rfl⟩
    simpa using hsign

end Hilbert16
