/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200PoissonThinning

/-! # Native Read Code -/

@[expose] public section
noncomputable section
open scoped ENNReal NNReal
namespace C200.Physical.Jump
open U3
variable {X : Type*}

/-- At the original, unmodified attempt frequency, the ordered-read residual
decays with exponent rate × per-tick gap; derived from the actual kernel. -/
theorem native_read_decay (p : PMF X) (K : X → PMF X) (sta : ∀ y, (∑' x, p x * K x y) = p y)
    (g : ℝ≥0) (hg : g ≤ 2)
    (gap :
      ∀ (h : X → ℝ≥0∞),
        (∀ x, h x ≤ 1) →
          (g : ℝ≥0∞) * Patch.spread p (fun x => (h x).toReal) ≤
            jumpEnergy p K (fun x => (h x).toReal))
    (h : X → ℝ≥0∞) (hb : ∀ x, h x ≤ 1) (rate t : ℝ≥0) :
    eavg p (fun x => rowDefect p (fun x y => heat K rate t x y) h x ^ 2) ≤
      ee (-((rate : ℝ) * (g : ℝ)) * (t : ℝ)) :=
  by
  have hgle : (g : ℝ) ≤ 2 := by exact_mod_cast hg
  let c : ℝ≥0 := ⟨1 - (g : ℝ) / 2, by linarith⟩
  have b := poincare_read p K sta g c rfl gap h hb (2 * rate) t
  simp only [native_thinning] at b
  apply b.trans_eq; congr 1
  change (2 * (rate : ℝ) * (t : ℝ)) * (1 - (g : ℝ) / 2 - 1) = _; ring

/-- The literal probability law of the full raw rotor lattice. -/
def gibbsP (d : ℕ) (u : ℝ) {T : ℝ} (hT : 0 < T) : PMF (Fin d → ℤ) :=
  ⟨gibbsProduct u T,
    CompleteLattice.summable.hasSum_iff.mpr
      (by
        simpa [gibbsProduct, thermalSite_norm u hT] using
          product_tsum d (fun _ => thermalSite u T))⟩

/-- Original-time deterministic read schedule with its ordinary nonnegative time witness. -/
def interval (u T a : ℝ) (ha : 0 ≤ a) (γ : ℝ) (hγ : 0 < γ) (d : ℕ) : ℝ≥0 :=
  ⟨readInterval u T a γ d, by unfold readInterval readExponent; positivity⟩

/-- The scheduled physical code now needs only a native *variational* gap,
not a read-kernel contraction or an independently supplied dissipating path.
All holds and arbitrarily many ordered read endpoints are included. -/
theorem variational_code {M : Type*} [Fintype M] [Nonempty M] {d k : ℕ}
    (u a : ℝ) (ha : 0 ≤ a) {T : ℝ} (hT : 0 < T) (S : Side d k → Finset (G d))
    (K : (Fin (d + 2) → ℤ) → PMF (Fin (d + 2) → ℤ))
    (sta : ∀ y, (∑' x, gibbsProduct u T x * K x y) = gibbsProduct u T y) (g rate : ℝ≥0)
    (hg : 0 < g) (hgb : g ≤ 2) (hr : 0 < rate)
    (gap :
      ∀ (h : (Fin (d + 2) → ℤ) → ℝ≥0∞),
        (∀ x, h x ≤ 1) →
          (g : ℝ≥0∞) * Patch.spread (gibbsProduct u T) (fun x => (h x).toReal) ≤
            jumpEnergy (gibbsProduct u T) K (fun x => (h x).toReal)) :
    let γ := (rate : ℝ) * (g : ℝ) / 2
    let hγ : 0 < γ := by dsimp [γ]; positivity
    let P := fun x y => heat K rate (interval u T a ha γ hγ (d + 2)) x y
    let p := chargeMass (thermalSite u T) d
    let q := @gibbsProduct (d + 2) u T
    ∃ (code : M → G d) (D : (Fin (k + 1) → G d) → M → ℝ),
      (∀ y m, D y m = 0 ∨ D y m = 1) ∧
        (∀ y, ∑ m, D y m ≤ 1) ∧
          ∀ H : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞,
            (∀ x, ∑' z, H x z = 1) →
              (∀ z, (∑' x, q x * H x z) = q z) →
                ∀ m,
                  holdReadTest q (firstRead H P (code m)) P k (specimenFailure (code m) D m) ≤
                    ENNReal.ofReal
                        (2 *
                          (missed p S +
                            (2 * (Fintype.card M : ℝ) - 1) * haarMass d *
                              (∑ t, sideNoise p t * (S t).card))) +
                      (2 * ((k : ℝ≥0∞) + 1)) * ee (-a * (d + 2 : ℕ)) :=
  by
  intro γ hγ P p q
  apply scheduled_physical_code (M := M) u a hT hγ S P (fun x => (heat K rate _ x).tsum_coe)
  intro h hb
  have b :=
    native_read_decay (gibbsP (d + 2) u hT) K sta g hgb gap h hb rate
      (interval u T a ha γ hγ (d + 2))
  apply b.trans_eq; congr 1
  change
    -((rate : ℝ) * (g : ℝ)) * readInterval u T a γ (d + 2) =
      -(2 * ((rate : ℝ) * (g : ℝ) / 2)) * readInterval u T a γ (d + 2);
  ring

end C200.Physical.Jump
