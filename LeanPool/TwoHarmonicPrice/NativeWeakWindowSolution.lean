/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSignedEulerIntegralAllDates
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Native weak solutions and their physical drift quadrature -/
@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped MeasureTheory Topology

namespace C201.AppendixB.Path

/-- The ordinary drift primitive along the actual window trajectory. -/
def nativePrefixDriftIntegral {Ω S : Type*} {a b : ℝ} (ab : a ≤ b) (X : Icc a b → Ω → S)
    (β : S → ℝ) (r : Icc a b) (ω : Ω) : ℝ :=
  ∫ t in a..(r : ℝ), β (X (projIcc a b ab t) ω)

/-- The left-point quadrature on the actual prefix. -/
def nativePrefixDriftSum {Ω S : Type*} {a b : ℝ} (ab : a ≤ b) (X : Icc a b → Ω → S)
    (β : S → ℝ) (r : Icc a b) (n : ℕ) (ω : Ω) : ℝ :=
  let l : Icc a b := ⟨a, left_mem_Icc.2 ab⟩
  nativeUniformDriftSum r.2.1 (nativeWindowRestriction X l r) β n ω

/-- Weak SDE data on a supplied original filtration and sample. The
coordinate equation at each time uses its unique native L² reading.
All instances evaluate the same original driver and physical prefixes. -/
structure NativeWindowWeakSolution {Ω d m : Type*} [M : MeasurableSpace Ω] [Fintype d]
    [Fintype m] (P : Measure Ω) {a b : ℝ} (ab : a ≤ b) (F : Icc a b → MeasurableSpace Ω)
    (W : Icc a b → Ω → m → ℝ) (β : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (Y : Ω → d → ℝ)
    (X : Icc a b → Ω → d → ℝ) : Prop where
  adapted : ∀ t, @Measurable Ω (d → ℝ) (F t) _ (X t)
  continuous : ∀ᵐ ω ∂P, Continuous (X · ω)
  equation :
    ∀ (r : Icc a b) (i : d),
      ∃! u : Lp ℝ 2 P,
        Tendsto
            (fun n =>
              ∫ ω, (nativePrefixUniformSum ab X (fun x => σ x i) W r (n + 1) ω - u ω) ^ 2 ∂P)
            atTop (𝓝 0) ∧
          ∀ᵐ ω ∂P,
            X r ω i - Y ω i =
              nativePrefixDriftIntegral ab X (fun x => β x i) r ω + Real.sqrt 2 * u ω

/-- Restriction of the primitive to its prefix uses the same interval
integral as evaluation on the full window. -/
private theorem prefix_integral_readback {Ω S : Type*} {a b : ℝ} (ab : a ≤ b)
    (X : Icc a b → Ω → S) (β : S → ℝ) (r : Icc a b) (ω : Ω) :
    let l : Icc a b := ⟨a, left_mem_Icc.2 ab⟩
    (∫ t in a..(r : ℝ), β (nativeWindowRestriction X l r (projIcc a (r : ℝ) r.2.1 t) ω)) =
      nativePrefixDriftIntegral ab X β r ω := by
  change (∫ t in a..(r : ℝ), _) = ∫ t in a..(r : ℝ), _
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le r.2.1] at ht
  have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.trans r.2.2⟩
  change
    β (X (nativeWindowTimeInclusion ⟨a, left_mem_Icc.2 ab⟩ r (projIcc a (r : ℝ) r.2.1 t)) ω) =
      β (X (projIcc a b ab t) ω)
  rw [projIcc_of_mem r.2.1 ht, projIcc_of_mem ab ht']
  rfl

/-- Pathwise drift quadrature on an actual prefix. -/
theorem nativePrefixDriftSum_tendsto {Ω d : Type*} [Fintype d] {a b : ℝ} (ab : a ≤ b)
    (X : Icc a b → Ω → d → ℝ) (β : (d → ℝ) → ℝ) (βc : Continuous β) {L : ℝ}
    (βL : ∀ x y, (β x - β y) ^ 2 ≤ L ^ 2 * ∑ i, (x i - y i) ^ 2) (r : Icc a b) (ω : Ω)
    (xc : Continuous (X · ω)) :
    Tendsto (fun n => nativePrefixDriftSum ab X β r (n + 1) ω) atTop
      (𝓝 (nativePrefixDriftIntegral ab X β r ω)) := by
  let l : Icc a b := ⟨a, left_mem_Icc.2 ab⟩
  let XR := nativeWindowRestriction X l r
  have uniform : TendstoUniformly (fun _ : ℕ => (XR · ω)) (XR · ω) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε ep
    exact Eventually.of_forall fun _ t => by simp [ep]
  have h :=
    nativeEuler_drift_quadrature r.2.1 XR (fun _ => XR) β βc βL (fun n => n + 1)
      (fun n => Nat.succ_pos n) (tendsto_add_atTop_nat 1) ω
      (xc.comp (native_window_time_inclusion_continuous l r)) uniform
  rw [show
      (∫ t in a..(r : ℝ), β (XR (projIcc a (r : ℝ) r.2.1 t) ω)) =
        nativePrefixDriftIntegral ab X β r ω
      from prefix_integral_readback ab X β r ω] at h
  exact h

/-- The literal physical Riemann sums for a continuous deterministic
envelope converge to its interval integral. -/
theorem nativeWeakWindow_envelope_quadrature {a b : ℝ} (ab : a ≤ b) (E : ℝ → ℝ)
    (hc : Continuous E) :
    Tendsto
      (fun n : ℕ =>
        ∑ k ∈ range (n + 1),
          ((b - a) / ((n + 1 : ℕ) : ℝ)) * E (nativeUniformWindowTime ab (n + 1) k))
      atTop (𝓝 (∫ t in a..b, E t)) := by
  let X (s : Icc a b) (_ : Unit) (_ : Unit) := E s
  have cont : Continuous (X · ()) := continuous_pi fun _ => hc.comp continuous_subtype_val
  have L (x y : Unit → ℝ) : (x () - y ()) ^ 2 ≤ (1 : ℝ) ^ 2 * ∑ i, (x i - y i) ^ 2 := by simp
  have hs :=
    nativePrefixDriftSum_tendsto ab X (fun x => x ()) (continuous_apply ()) L
      ⟨b, right_mem_Icc.2 ab⟩ () cont
  have e : (∫ t in a..b, E (projIcc a b ab t : ℝ)) = ∫ t in a..b, E t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ab] at ht
    change E (projIcc a b ab t : ℝ) = E t
    rw [projIcc_of_mem ab ht]
  change
    Tendsto
      (fun n : ℕ =>
        ∑ k ∈ range (n + 1),
          ((b - a) / ((n + 1 : ℕ) : ℝ)) * E (nativeUniformWindowTime ab (n + 1) k))
      atTop (𝓝 (∫ t in a..b, E (projIcc a b ab t : ℝ))) at hs
  rwa [e] at hs

/-- Square of a weighted uniform left sum, by finite Cauchy–Schwarz. -/
theorem nativeWeakWindow_uniform_drift_square {a r : ℝ} (hr : a ≤ r) (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ range (n + 1), ((r - a) / ((n + 1 : ℕ) : ℝ)) * f k) ^ 2 ≤
      (r - a) * ∑ k ∈ range (n + 1), ((r - a) / ((n + 1 : ℕ) : ℝ)) * (f k) ^ 2 := by
  let h := (r - a) / ((n + 1 : ℕ) : ℝ)
  have h0 : 0 ≤ h := div_nonneg (sub_nonneg.mpr hr) (by positivity)
  have nz : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have htot : ((n + 1 : ℕ) : ℝ) * h = r - a := by dsimp only [h]; field_simp
  have hsum : (∑ _k ∈ range (n + 1), h) = r - a := by
    simpa only [sum_const, card_range, nsmul_eq_mul] using htot
  have cs :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul (range (n + 1)) (f := fun _ => h) (g := fun k =>
      h * (f k) ^ 2) (r := fun k => h * f k) (fun _ _ => h0)
      (fun k _ => mul_nonneg h0 (sq_nonneg (f k)))
      (fun k _ => by
        have eq : (h * f k) ^ 2 = h * (h * (f k) ^ 2) := by ring
        exact eq.le)
  simpa only [hsum] using cs

end C201.AppendixB.Path
