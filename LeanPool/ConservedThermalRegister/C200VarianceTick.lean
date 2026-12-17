/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200LazyDissipation

/-! # Variance Tick -/

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace C200.Physical.Jump
variable {X : Type*}

/-- Equilibrium variance of a bounded physical score, as a real number.
The arguments below only apply it to normalized rows and scores in [0,1]. -/
def var (p : PMF X) (h : X → ℝ≥0∞) :=
  (eavg p (fun x => h x ^ 2)).toReal - (eavg p h).toReal ^ 2

/-- All bounded physical score moments used in the cancellation argument are finite. -/
theorem moments_le (p : PMF X) (h : X → ℝ≥0∞) (hb : ∀ x, h x ≤ 1) :
    eavg p h ≤ 1 ∧ eavg p (fun x => h x ^ 2) ≤ 1 :=
  ⟨eavg_le_one _ _ p.tsum_coe hb,
    eavg_le_one _ _ p.tsum_coe (fun x => by simpa using pow_le_pow_left' (hb x) 2)⟩

/-- The variational two-copy spread is exactly twice the ordinary variance. -/
theorem spread_real (p : PMF X) (h : X → ℝ≥0∞) (hb : ∀ x, h x ≤ 1) :
    (Patch.spread p (fun x => (h x).toReal)).toReal = 2 * var p h :=
  by
  obtain ⟨hm, hm2⟩ := moments_le p h hb
  have mf := ne_top_of_le_ne_top ENNReal.one_ne_top hm
  have mf2 := ne_top_of_le_ne_top ENNReal.one_ne_top hm2
  have hs := spread_variance p h hb
  have sf : Patch.spread p (fun x => (h x).toReal) ≠ ∞ :=
    ne_top_of_le_ne_top (b := (2 : ℝ≥0∞) * eavg p (fun x => h x ^ 2)) (by finiteness)
      (le_self_add.trans hs.le)
  have q := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_add sf (show (2 : ℝ≥0∞) * (eavg p h) ^ 2 ≠ ∞ by finiteness)] at q
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_pow] at q
  unfold var; linarith

/-- Direct quantitative one-tick variance contraction from the *actual*
jump energy gap. No derivative, finite truncation, or abstract decay law. -/
theorem variational_tick (p : PMF X) (K : X → PMF X) (sta : ∀ y, (∑' x, p x * K x y) = p y)
    (g : ℝ≥0) (h : X → ℝ≥0∞) (hb : ∀ x, h x ≤ 1)
    (gap :
      (g : ℝ≥0∞) * Patch.spread p (fun x => (h x).toReal) ≤
        jumpEnergy p K (fun x => (h x).toReal)) :
    var p (fun x => eavg (lazyK K x) h) ≤ (1 - (g : ℝ) / 2) * var p h :=
  by
  let a (x : X) := eavg (lazyK K x) h
  have ha (x : X) : a x ≤ 1 := (moments_le _ h hb).1
  have hM := ne_top_of_le_ne_top ENNReal.one_ne_top (moments_le p h hb).2
  have hN := ne_top_of_le_ne_top ENNReal.one_ne_top (moments_le p a ha).2
  have drop := lazy_dissipate p K sta h hb
  have hf : jumpEnergy p K (fun x => (h x).toReal) ≠ ∞ :=
    by
    apply ne_top_of_le_ne_top (b := (4 : ℝ≥0∞) * eavg p (fun x => h x ^ 2)) (by finiteness)
    exact le_add_self.trans drop
  have dr := ENNReal.toReal_mono (by finiteness) drop
  change (4 * eavg p (fun x => a x ^ 2) + jumpEnergy p K _).toReal ≤ _ at dr
  rw [ENNReal.toReal_add (show (4 : ℝ≥0∞) * eavg p (fun x => a x ^ 2) ≠ ∞ by finiteness)
      hf] at dr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at dr
  have gr := ENNReal.toReal_mono hf gap
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, spread_real p h hb] at gr
  have mean : eavg p a = eavg p h := E_stationary p (lazyK K) (lazy_stationary p K sta) h
  change var p a ≤ _
  unfold var at *; rw [mean]
  nlinarith

end C200.Physical.Jump
