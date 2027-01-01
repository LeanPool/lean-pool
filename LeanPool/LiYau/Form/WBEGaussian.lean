/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Row.Global
public import LeanPool.LiYau.Form.WBEPI

/-! # Gaussian estimates from condition (iii) on the original Dirichlet form -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c)
    (Dbl : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R →
      μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r))
    (hC : 0 ≤ C) (W : h.HasWBE d p R C) (hR : 0 < R)
include hc Dbl hC W hR
open ShortTimeKernel

theorem wbe_mass_tv :
    (∀ s > 0, ∀ x, ∫ y, p s x y ∂μ = 1) ∧
    (∀ s > 0, s ≤ R^2 → ∀ x y, (∫ z, |p s x z - p s y z| ∂μ) ≤ C/√s * dist x y) := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicC h d m (K.rowBound_wbe h d m hc Dbl hC W hR)
  have w : h.HasWBE d G.p R C := by
    intro t ht
    have e : G.p t = p t := K.intrinsicHeat_pos_eq h d m ht
    rw [e]
    exact W t ht
  constructor
  · intro s hs x
    rw [← K.intrinsicHeat_pos_eq h d m hs]
    exact G.conservative_iii geo_step hc Dbl hC w hR hs x
  intro s hs j x y
  have z := G.toVKernel.rev_TV hC hs (w s hs j) x y
  have e : G.p s = p s := K.intrinsicHeat_pos_eq h d m hs
  rw [e] at z
  have i : Integrable (fun z => |p s x z - p s y z|) μ :=
    ((K.integrable hs x).sub (K.integrable hs y)).abs
  rw [show G.μ = μ from rfl,← ofReal_integral_eq_lintegral_ofReal i
    (ae_of_all _ fun _ => abs_nonneg _)] at z
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp z

theorem wbe_gaussian_lower {n : ℕ} (hn : 2 ≤ n)
    (q : (∑' j : ℕ, ENNReal.ofReal (rowTail c C (j + n))) ≤ ENNReal.ofReal (1 / 4))
    {t : ℝ} (ht : 0 < t) (x y : X) :
    exp (log (chainBase c (nearRadius C) (nearMass c n)) *
      (1 + t/R^2 + dist x y^2/((nearRadius C/2)^2*t))) ≤ (μ (ball x (√t))).toReal * p t x y := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicShort h d m
  obtain ⟨i,j⟩ := K.wbe_mass_tv h d m hc Dbl hC W hR
  have e : 0 < nearRadius C := by unfold nearRadius; positivity
  have l : nearRadius C ≤ 1 := by unfold nearRadius; rw [div_le_iff₀ (by positivity)]; linarith
  have f : 0 < nearMass c n := by unfold nearMass; positivity
  obtain ⟨a,b,r,v⟩ := chainBase_spec hc e f
  rw [← K.intrinsicHeat_pos_eq h d m ht]
  apply G.lower_global hc Dbl hR e l f a b r v _ ht
  intro s hs k u w z
  apply G.near_lower hc Dbl hC (K.intrinsicShort_lip h d m W hC) hR _ _ hn q hs k u w z
  · intro t h₁
    rw [show G.p t = p t from K.intrinsicHeat_pos_eq h d m h₁]
    exact i t h₁
  intro t h₁
  rw [show G.p t = p t from K.intrinsicHeat_pos_eq h d m h₁]
  exact j t h₁

/-- The Gaussian kernel height bound derived from weak Bakry–Émery and volume doubling. -/
def wbeHeight (hc : 1 ≤ c) (hC : 0 ≤ C) :=
  max 1 (rowCost hc hC) * c * c * (tail_rate hc hC).choose * exp 1 *
    (1+centerCost c (8*tailScale c))

omit K m hc Dbl hC W hR in
theorem wbeHeight_pos (hc : 1 ≤ c) (hC : 0 ≤ C) : 0 < wbeHeight hc hC := by
  have b := (tail_rate hc hC).choose_spec.1
  have l : 0 ≤ centerCost c (8*tailScale c) := by unfold centerCost; positivity
  unfold wbeHeight
  positivity

theorem wbe_gaussian_upper {t : ℝ} (ht : 0 < t) (j : t ≤ R ^ 2) (x y : X) :
    p t x y ≤ wbeHeight hc hC * (μ (ball x (√t))).toReal⁻¹ *
        exp (-(dist x y^2 / (16*tailScale c*t))) := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicShort h d m
  let A := rowCost hc hC
  have a := K.wbe_row_uniform h d m hc Dbl hC W hR
  obtain ⟨b,q⟩ := (tail_rate hc hC).choose_spec
  let N := max 1 A * c
  have z : 0 < N := by unfold N; positivity
  have w (s : ℝ) (hs : 0 < s) (j : s ≤ R^2) (x y : X) :
      G.p s x y ≤ N * (G.V x (√s))⁻¹ := by
    have i := half_pos hs
    have k := a _ i ((half_le_self hs.le).trans j) _ i x y
    rw [add_halves] at k
    rw [show G.p s = p s from K.intrinsicHeat_pos_eq h d m hs]
    refine k.trans ?_
    unfold N
    rw [mul_assoc]
    exact mul_le_mul (le_max_right _ _) (G.volume_half hc Dbl hR hs j x)
      (by positivity) (by positivity)
  rw [← K.intrinsicHeat_pos_eq h d m ht]
  apply G.upper_centered hc Dbl hC (K.intrinsicShort_lip h d m W hC) hR _ z.le w b q ht j x y
  intro s hs
  rw [show G.p s = p s from K.intrinsicHeat_pos_eq h d m hs]
  exact K.mass_le_one hs

end Kernel
end
end LiYau.FormData.IsDirichlet
