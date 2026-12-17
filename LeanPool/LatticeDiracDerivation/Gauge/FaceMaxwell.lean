/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
2ce82fd4a2d33f4f4d908b6f029d44d41c8ab724.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Gauge.FaceForce

/-! # Exact face equations and the effective current -/

@[expose] public section
namespace LeanGauge.Face
open LeanDirac
noncomputable section
variable {S : Type}

variable [AddCommGroup S]

/-- Spatial unit steps. Use the three coordinate basis vectors on a periodic cube. -/
abbrev Steps (S : Type) := Fin 3 → S

/-- Forward coordinate difference. -/
def plus (e : Steps S) (i : Fin 3) (f : S → ℝ) (x : S) := f (x + e i) - f x
/-- Backward coordinate difference. -/
def minus (e : Steps S) (i : Fin 3) (f : S → ℝ) (x : S) := f x - f (x - e i)

/-- Sum of centered coordinate second differences. -/
def lap (e : Steps S) (f : S → ℝ) (x : S) := ∑ i, minus e i (plus e i f) x

/-- Backward face divergence. -/
def divergence (e : Steps S) (v : Fin 3 → S → ℝ) (x : S) := ∑ i, minus e i (v i) x

/-- B₀ = B₁₂, B₁ = B₂₀ and B₂ = B₀₁. -/
def B (e : Steps S) (s : State S) (i j : Fin 3) (x : S) :=
  plus e i (A s j) x - plus e j (A s i) x

/-- Negative temporal difference quotient of the real face field. -/
def electric (h : ℝ) (s t : State S) (i : Fin 3) (x : S) :=
  -(A t i x - A s i x) / h

/-- This charge is a face divergence, with no identification as a matter density. -/
def charge (e : Steps S) (h : ℝ) (s t : State S) := divergence e (electric h s t)

/-- Backward spatial curl of the magnetic readout. -/
def magneticCurl (e : Steps S) (s : State S) (j : Fin 3) (x : S) :=
  -∑ i, minus e i (B e s i j) x

theorem magnetic_gauss (e : Steps S) (s : State S) (i j k : Fin 3) (x : S) :
    plus e i (B e s j k) x + plus e j (B e s k i) x + plus e k (B e s i j) x = 0 := by
  simp only [B, plus]
  rw [add_right_comm x (e i) (e j), add_right_comm x (e j) (e k), add_right_comm x (e k) (e i)]
  ring

theorem faraday (e : Steps S) (h : ℝ) (s t : State S) (i j : Fin 3) (x : S) :
    (B e t i j x - B e s i j x) / h =
      -(plus e i (electric h s t j) x - plus e j (electric h s t i) x) := by
  unfold B plus electric
  ring

theorem curl_split (e : Steps S) (s : State S) (j : Fin 3) (x : S) :
    magneticCurl e s j x = plus e j (divergence e (A s)) x - lap e (A s j) x := by
  unfold magneticCurl lap
  simp only [plus, divergence, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold minus B plus
  rw [show x - e i + e j = x + e j - e i by abel]
  ring

theorem curl_div (e : Steps S) (s : State S) (x : S) :
    divergence e (magneticCurl e s) x = 0 := by
  let term := fun i j => minus e j (minus e i (B e s i j)) x
  have anti (i j : Fin 3) : term i j = -term j i := by
    unfold term minus B
    rw [show x - e j - e i = x - e i - e j by abel]
    ring
  have zero : ∑ j, ∑ i, term i j = -(∑ j, ∑ i, term i j) := by
    conv => lhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => anti i j
  have eq : divergence e (magneticCurl e s) x = -(∑ j, ∑ i, term i j) := by
    simp only [divergence, minus, magneticCurl, term, Finset.sum_sub_distrib,
      neg_sub_neg]
    ring
  linarith

variable [Fintype S]

/-- The longitudinal term, stencil mismatch, and negative site and wedge gradient. -/
def current (e : Steps S) (G : C19Lattice S) (s : State S) (j : Fin 3) (x : S) :=
  12 * plus e j (divergence e (A s)) x +
    (lap19 G (A s j) x - 12 * lap e (A s j) x) - nonSpring G s j x

theorem ampere (e : Steps S) (G : C19Lattice S) (h : ℝ) (hh : h ≠ 0)
    (p s t : State S) (step : t = advance h (c19Bond G) p s) (j : Fin 3) (x : S) :
    (electric h s t j x - electric h p s j x) / h =
      12 * magneticCurl e s j x - current e G s j x := by
  have hstep : A t j x = 2 * A s j x - A p j x + h^2 * A (acceleration s (c19Bond G)) j x := by
    rw [step]
    simp [A, advance, sq, Complex.mul_re, Complex.mul_im]
  unfold electric current
  rw [hstep, acceleration_readout, curl_split]
  field_simp
  ring

theorem continuity (e : Steps S) (G : C19Lattice S) (h : ℝ) (hh : h ≠ 0)
    (p s t : State S) (step : t = advance h (c19Bond G) p s) (x : S) :
    (charge e h s t x - charge e h p s x) / h + divergence e (current e G s) x = 0 := by
  have eq : (charge e h s t x - charge e h p s x) / h + divergence e (current e G s) x =
      12 * divergence e (magneticCurl e s) x := by
    simp only [charge, divergence, ← Finset.sum_sub_distrib, Finset.sum_div,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold minus
    linear_combination ampere e G h hh p s t step i x - ampere e G h hh p s t step i (x - e i)
  rw [eq, curl_div, mul_zero]

/-- Sufficient conditions for the effective current to vanish in the vacuum sector. -/
theorem vacuum_current (e : Steps S) (G : C19Lattice S) (s : State S) (j : Fin 3) (x : S)
    (matter : ∀ y, s.psi y = 0) (radius : ∀ y, density (s.chi y) = 361)
    (trans : ∀ y, divergence e (A s) y = 0)
    (matchL : lap19 G (A s j) x = 12 * lap e (A s j) x) :
    current e G s j x = 0 := by
  simp [current, plus, trans, matchL, vacuum_nonSpring G s j x matter radius]

end
end LeanGauge.Face
