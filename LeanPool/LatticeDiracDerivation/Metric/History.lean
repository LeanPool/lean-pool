/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Metric.Evolution

/-! # Aligned histories with rotating field phases -/

@[expose] public section
namespace LeanMetric
open LeanGauge LeanDirac
noncomputable section
variable {S : Type} [Fintype S]

/-- Aligned history with a common first-field phase and site-dependent second-field phases. -/
def orbit (a : ℂ) (b : S → ℂ) (r p : S → ℝ) (n : ℕ) :=
  fields (fun i => a ^ n * r i) (fun i => b i ^ n * p i) 0 0

theorem oscillator (a : ℂ) (r k h : ℝ) (n : ℕ) (hu : unit a)
    (ha : a + star a = 2 - (h : ℂ) ^ 2 * k) :
    a ^ (n + 2) * r = 2 * (a ^ (n + 1) * r) - a ^ n * r +
      (h : ℂ) ^ 2 * (-(k : ℂ) * (a ^ (n + 1) * r)) := by
  unfold unit at hu
  rw [pow_succ, pow_succ]
  linear_combination a^n*a*(r:ℂ)*ha - a^n*(r:ℂ)*hu

/-- Pointwise balance is the only spatial hypothesis on the rotating orbit. -/
theorem orbit_force (G : C19Lattice S) (a : ℂ) (b : S → ℂ) (r p : S → ℝ)
    (K : ℝ) (n : ℕ) (ha : unit a) (hb : ∀ i, unit (b i))
    (balance : ∀ i, lap G (fun j => r j) i = (massA (r i) (p i) - K : ℝ) * (r i : ℂ)) :
    acceleration (orbit a b r p n) (c19Bond G) =
      fields (fun i => -(K : ℂ) * (a ^ n * r i))
        (fun i => -(massB (r i) (p i) : ℂ) * (b i ^ n * p i)) 0 0 := by
  have l (i : S) : lap G (fun j => a^n*r j) i = a^n*((massA (r i) (p i)-K:ℝ)*(r i:ℂ)) := by
    rw [← balance]
    simp only [lap, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  have z (i : S) : lap G 0 i = 0 := by simp [lap]
  have e : area (fun i => a^n*r i) (fun i => b i^n*p i) 0 0 = 0 := by
    funext i
    simp [area]
  unfold orbit
  rw [native]
  simp only [push, e, l, z, Pi.zero_apply, zero_mul, zero_div, sub_zero, neg_zero,
    zero_add]
  congr 1 <;> funext i <;>
    simp [massA, massB, loadR, loadP, map_mul, norm_unit (unit_pow ha n),
      norm_unit (unit_pow (hb i) n)] <;> ring

theorem free_orbit (G : C19Lattice S) (a : ℂ) (b : S → ℂ) (r p : S → ℝ)
    (K h : ℝ) (ha : unit a) (hb : ∀ i, unit (b i))
    (ca : a + star a = 2 - (h : ℂ) ^ 2 * K)
    (cb : ∀ i, b i + star (b i) = 2 - (h : ℂ) ^ 2 * massB (r i) (p i))
    (balance : ∀ i, lap G (fun j => r j) i = (massA (r i) (p i) - K : ℝ) * (r i : ℂ)) (n : ℕ) :
    orbit a b r p (n + 2) = advance h (c19Bond G) (orbit a b r p n) (orbit a b r p (n + 1)) := by
  unfold advance
  rw [orbit_force G a b r p K _ ha hb balance]
  unfold orbit fields
  congr 1 <;> funext i j <;> fin_cases j <;> simp
  · simpa using oscillator (b i) (p i) (massB (r i) (p i)) h n (hb i) (cb i)
  · simpa using oscillator a (r i) K h n ha ca

theorem uniform_orbit (G : C19Lattice S) (r p h : ℝ)
    (ha : 0 ≤ massA r p * (1 - h ^ 2 * massA r p / 4))
    (hb : 0 ≤ massB r p * (1 - h ^ 2 * massB r p / 4)) (n : ℕ) :
    let q := orbit (rotor h (massA r p)) (fun _ => rotor h (massB r p))
      (fun _ : S => r) (fun _ => p)
    q (n + 2) = advance h (c19Bond G) (q n) (q (n + 1)) := by
  exact free_orbit G _ _ _ _ (massA r p) h (rotor_laws h _ ha).1
    (fun _ => (rotor_laws h _ hb).1) (rotor_laws h _ ha).2
    (fun _ => (rotor_laws h _ hb).2) (by intro i; simp [lap]) n

end
end LeanMetric
