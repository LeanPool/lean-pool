/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryKernelLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteAiryComplementaryKernel

/-! The literal spectral branches of the Brownian Airy limit. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace PathLaws.DL

/-- The Brownian kernel tends to the literal spectral branches of Adler–van
Moerbeke, Proposition 7.1, at the coordinates of DOV §2, `T:airy-line`.
The finite positive-clock subtraction equals the signed complementary Hermite
tail. Its direct limit follows Proposition 7.1; the separately accepted full-line
Airy identity identifies the occupied-minus-Gaussian limit with this branch. -/
theorem tendsto_brownian_airy_kernel_source (x y u v : ℝ) :
    let h : ℕ → ℝ := fun n => (n : ℝ)^(-(1 : ℝ)/3)
    let d : ℕ → ℝ := fun n => (Real.log (1 + 2*y*h n) - Real.log (1 + 2*x*h n)) / (2*h n)
    let U : ℕ → ℝ := fun n => (u + 2*x^2 / (1 + x*h n + Real.sqrt (1 + 2*x*h n))) / Real.sqrt (1 +
      2*x*h n)
    let V : ℕ → ℝ := fun n => (v + 2*y^2 / (1 + y*h n + Real.sqrt (1 + 2*y*h n))) / Real.sqrt (1 +
      2*y*h n)
    let f := fun z : ℝ => Real.exp ((y-x)*z) *
      ((2*Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
        ((1+(s : ℂ)*Complex.I)^3/3 - (↑(u+x^2+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re) *
      ((2*Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
        ((1+(s : ℂ)*Complex.I)^3/3 - (↑(v+y^2+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re)
    (∀ᶠ n : ℕ in atTop, 0 < 1 + 2*x*h n ∧ 0 < 1 + 2*y*h n) ∧
    (∀ z : ℝ, Integrable (fun s : ℝ => (Complex.exp
      ((1+(s : ℂ)*Complex.I)^3/3 - (↑(u+x^2+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re) ∧
      Integrable (fun s : ℝ => (Complex.exp
      ((1+(s : ℂ)*Complex.I)^3/3 - (↑(v+y^2+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re)) ∧
    IntegrableOn f (Set.Ici (0 : ℝ)) ∧
    (if 0 < y-x then IntegrableOn f (Set.Iio (0 : ℝ)) else IntegrableOn f (Set.Ioi (0 : ℝ))) ∧
    Tendsto (fun n : ℕ => Real.sqrt (h n) * Real.exp ((n : ℝ)*(d n*h n)) *
      hermiteExtendedFiniteKernel n (d n*h n)
        (2*Real.sqrt n + Real.sqrt (h n)*U n)
        (2*Real.sqrt n + Real.sqrt (h n)*V n)) atTop
      (𝓝 (if 0 < y-x then -(∫ z in Set.Iio (0 : ℝ), f z)
        else ∫ z in Set.Ioi (0 : ℝ), f z)) := by
  -- Transfer the Brownian mesh, clock and threshold limits.
  obtain ⟨ht, hd, hu, hv⟩ := brownian_edge_coordinates x y u v
  dsimp only at ht hd hu hv ⊢
  by_cases hp : 0 < y-x
  · -- The finite kernel is the signed tail, whose direct limit is the source branch.
    have hs := tendsto_hermiteOccupied_edge (u+x^2) (v+y^2) (y-x) _ _ _ hu hv hd
    have hc := PathLaws.tendsto_complementary_hermite_series hp hu hv hd
    have he := PathLaws.complementary_finite_kernel_eq_series
      (x := fun n => (u + 2*x^2 / (1 + x*((n : ℝ)^(-(1 : ℝ)/3)) + Real.sqrt (1 + 2*x*((n : ℝ)^(-(1 :
        ℝ)/3))))) / Real.sqrt (1 + 2*x*((n : ℝ)^(-(1 : ℝ)/3))))
      (y := fun n => (v + 2*y^2 / (1 + y*((n : ℝ)^(-(1 : ℝ)/3)) + Real.sqrt (1 + 2*y*((n : ℝ)^(-(1 :
        ℝ)/3))))) / Real.sqrt (1 + 2*y*((n : ℝ)^(-(1 : ℝ)/3)))) hp hd
    dsimp only at hs hc he
    simp only [ite_eq_left hp]
    refine ⟨ht, hs.1, hs.2.1, hc.2.2.1.congr_set_ae Iio_ae_eq_Iic, ?_⟩
    have hlimit := hc.2.2.2
    rw [integral_Iic_eq_integral_Iio] at hlimit
    apply hlimit.congr'
    filter_upwards [he] with n hn
    convert hn.symm using 1
    congr 2
    ring_nf
  · -- Equal clocks select the occupied branch exactly, including at every rank.
    have hb : y-x < 0 ∨ (y-x = 0 ∧ ∀ n : ℕ,
        (Real.log (1 + 2*y*((n : ℝ)^(-(1 : ℝ)/3))) -
          Real.log (1 + 2*x*((n : ℝ)^(-(1 : ℝ)/3)))) /
            (2*((n : ℝ)^(-(1 : ℝ)/3))) = 0) := by
      rcases lt_or_eq_of_le (le_of_not_gt hp) with hn | he
      · exact Or.inl hn
      · right
        refine ⟨he, ?_⟩
        have hyx : y = x := sub_eq_zero.mp he
        intro n
        simp [hyx]
    obtain ⟨hc, hi, hk⟩ := tendsto_hermiteExtendedFiniteKernel_edge_nonpos
      (u+x^2) (v+y^2) (y-x) _ _ _ hu hv hd hb
    have hs := PathLaws.physical_airyContour_nonpositive_clock (le_of_not_gt hp) (u+x^2) (v+y^2)
    dsimp only at hs
    simp only [ite_eq_right hp]
    exact ⟨ht, hc, hi, hs.2.2.1, hs.2.2.2 ▸ hk⟩

end PathLaws.DL
