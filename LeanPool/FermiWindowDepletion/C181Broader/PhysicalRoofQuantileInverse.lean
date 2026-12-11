/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.PhysicalRoofQuantileOrder
import all LeanPool.FermiWindowDepletion.C181Broader.PhysicalRoofQuantileOrder
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Physical Roof Quantile Inverse -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace C181Broader

open Classical in
/-- A threshold attaining the prescribed cut mass, with zero as the fallback when none exists. -/
@[expose] def roofQuantile {d : ℕ} (K : Set ((Fin d → ℝ) × ℝ))
    (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ) (p : ℝ) :=
  if h : ∃ t, roofCutMass K u t=p then h.choose else 0

theorem roofQuantile_hits {d : ℕ} (K : Set ((Fin d → ℝ) × ℝ)) (kc : IsCompact K) (kn : K.Nonempty)
    (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ) (onto : Function.Surjective u) (p : ℝ)
    (hp : p ∈ Icc (0 : ℝ) (volume.real K)) : roofCutMass K u (roofQuantile K u p) = p := by
  classical
  have hit := roofCutMass_attains K kc kn u onto p hp
  rw [roofQuantile, dite_eq_left hit]
  exact hit.choose_spec

/-- Exact two-way order transfer on interior mass. Hence no arbitrary
choice at an equality plateau can move an interior quantile and spoil a cut. -/
theorem roofQuantile_order {d : ℕ} (K : Set ((Fin d → ℝ) × ℝ)) (kc : IsCompact K) (kn : K.Nonempty)
    (cv : Convex ℝ K) (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ) (onto : Function.Surjective u)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (volume.real K)) (t : ℝ) :
    (roofQuantile K u p ≤ t ↔ p ≤ roofCutMass K u t) ∧
      (t ≤ roofQuantile K u p ↔ roofCutMass K u t ≤ p) := by
  let q := roofQuantile K u p
  have hit : roofCutMass K u q = p := roofQuantile_hits K kc kn u onto p ⟨hp.1.le, hp.2.le⟩
  have mon := mass_mono K kc u
  constructor
  · constructor
    · intro h;rw [← hit];exact mon h
    · intro h
      by_contra! bad
      have small := roofCutMass_strict_interior K kc kn cv u bad (hp.1.trans_le h) (hit.trans_lt
        hp.2)
      exact h.not_gt (small.trans_eq hit)
  · constructor
    · intro h;rw [← hit];exact mon h
    · intro h
      by_contra! bad
      have big := roofCutMass_strict_interior K kc kn cv u bad (hp.1.trans_eq hit.symm)
        (h.trans_lt hp.2)
      exact h.not_gt (hit.symm.trans_lt big)

private theorem power_in_open {p x : ℝ} (pp : 0 < p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    x^p ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos hx.1 _, (Real.rpow_lt_one_iff' hx.1.le pp).2 hx.2⟩

/-- A direct geometric source of the midpoint regularity used in the mixed
cut proof. Q(s^(d+1)) is convex because cuts of ONE roof interpolate and the
CDF-root of their interpolation dominates the average of the CDF-roots. -/
theorem normalized_roof_power_quantile_convex {d : ℕ} (K : Set ((Fin d → ℝ) × ℝ)) (kc : IsCompact
  K)
    (kn : K.Nonempty) (cv : Convex ℝ K) (norm : volume.real K = 1)
    (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ) (onto : Function.Surjective u) :
    ConvexOn ℝ (Ioo (0 : ℝ) 1) (fun s : ℝ => roofQuantile K u (s^((d : ℝ) + 1))) := by
  let D := (d : ℝ) + 1
  have dp : 0 < D := by dsimp only [D];positivity
  refine ⟨convex_Ioo 0 1, ?_⟩
  intro x hx y hy a b ha hb total
  rcases eq_or_lt_of_le ha with az|ap
  · subst a;simp only [zero_add] at total;subst b;simp
  rcases eq_or_lt_of_le hb with bz|bp
  · subst b;simp only [add_zero] at total;subst a;simp
  let w := a * x + b * y
  have hw : w ∈ Ioo (0 : ℝ) 1 := (convex_Ioo 0 1) hx hy ha hb total
  have ok {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : z^D ∈ Ioo (0 : ℝ) (volume.real K) := by
    rw [norm];exact power_in_open dp hz
  let q (z : ℝ) := roofQuantile K u (z^D)
  have value (z) (hz : z ∈ Ioo (0 : ℝ) 1) : roofCutMass K u (q z)=z^D :=
    roofQuantile_hits K kc kn u onto _ ⟨(ok hz).1.le, (ok hz).2.le⟩
  change q w ≤ a * q x + b * q y
  apply (roofQuantile_order K kc kn cv u onto (ok hw) _).1.mpr
  have cut := actual_cut_root_interpolate K kc cv u (q x) (q y) ap bp total
    ((ok hx).1.trans_eq (value x hx).symm) ((ok hy).1.trans_eq (value y hy).symm)
  change a * (roofCutMass K u (q x))^D⁻¹ + b * (roofCutMass K u (q y))^D⁻¹ ≤
    (roofCutMass K u (a * q x + b * q y))^D⁻¹ at cut
  rw [value x hx, value y hy, Real.rpow_rpow_inv hx.1.le dp.ne', Real.rpow_rpow_inv hy.1.le dp.ne']
    at cut
  have pos : 0 ≤ roofCutMass K u (a * q x + b * q y) := ENNReal.toReal_nonneg
  have read := Real.rpow_le_rpow hw.1.le cut dp.le
  simpa only [Real.rpow_inv_rpow pos dp.ne'] using read

end C181Broader
