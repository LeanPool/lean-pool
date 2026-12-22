/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.IntrinsicBF
public import LeanPool.LiYau.Form.WBE
public import LeanPool.LiYau.Form.VKernel
public import LeanPool.LiYau.ThmC2
public import LeanPool.LiYau.ThmC

/-! # The semigroup conditions of Theorem C on the original Dirichlet form -/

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

/-- Condition C(iv). Each positive-time column has a local form representative on all of X. -/
def HasGGB (p : ℝ → X → X → ℝ) (R C : ℝ) : Prop :=
  ∀ t > 0, t ≤ R^2 → ∀ y, D.LocalDomain univ (fun w => p t w y) ∧
    ∀ᵐ x ∂μ, √(h.localGamma d (fun w => p t w y) x) ≤
    C / (√t * (μ (ball y (√t))).toReal) * exp (-(dist x y ^ 2 / (C*t)))

/-- The intrinsic quasi Bakry–Émery bound on the square root of the energy density. -/
def HasQBE (p : ℝ → X → X → ℝ) (R C : ℝ) : Prop :=
  ∀ t > 0, t ≤ R^2 → ∀ (f : X → ℝ), (∃ a, ⇑(D.j a) =ᵐ[μ] f) →
    ∀ᵐ x ∂μ, ENNReal.ofReal (√(h.localGamma d (fun z => ∫ y, p t z y * f y ∂μ) x)) ≤
      ENNReal.ofReal C *
        ∫⁻ y, ENNReal.ofReal (p t x y) * ENNReal.ofReal (√(h.localGamma d f y)) ∂μ

/-- The squared intrinsic quasi Bakry–Émery bound on the energy density. -/
def HasQBE2 (p : ℝ → X → X → ℝ) (R C : ℝ) : Prop :=
  ∀ t > 0, t ≤ R^2 → ∀ (f : X → ℝ), (∃ a, ⇑(D.j a) =ᵐ[μ] f) →
    ∀ᵐ x ∂μ, ENNReal.ofReal (h.localGamma d (fun z => ∫ y, p t z y * f y ∂μ) x) ≤
      ENNReal.ofReal (C^2) *
        ∫⁻ y, ENNReal.ofReal (p t x y) * ENNReal.ofReal (h.localGamma d f y) ∂μ

namespace Kernel
variable (K : h.Kernel p)
include K m

theorem LY_to_doubling_wbe (hA : 0 < A) (hδ : 0 < δ) (hR : 0 < R)
    (L : h.HasLY d p A (A / R ^ 2) δ) :
    (∀ x : X, ∀ r : ℝ, 0 < r → r ≤ R → μ (ball x (2*r)) ≤
      ENNReal.ofReal (vg A δ (thetaA A) 2 (2 * √A)) * μ (ball x r)) ∧
    h.HasWBE d p R (√(2*A)) := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicT h d m (K.rowBound_LY h d m hδ L)
  have a : G.LY A (A/R ^ 2) δ := (K.intrinsicHeat_LY_iff h d m ..).mpr L
  obtain ⟨i,_,k⟩ := thetaA_spec hA
  refine ⟨fun x _ j l => G.i_to_VD hA hδ i k hR a x j l, ?_⟩
  intro t ht j g u M b s
  rw [← K.intrinsicHeat_pos_eq h d m ht]
  exact G.i_to_wBE hA hδ hR a ht j u b s

theorem LY_to_qbe (hA : 0 < A) (hδ : 0 < δ) (hR : 0 < R)
    (L : h.HasLY d p A (A / R ^ 2) δ) :
    h.HasQBE d p R (CBmain A δ (thetaA A) * exp (CBmain A δ (thetaA A) * A)) := by
  rintro t ht j f ⟨u,e⟩
  have b := zero_le_one.trans (one_le_CBmain A δ (thetaA A))
  filter_upwards [K.gradient_domain h d m hA (by positivity) hδ L ht e] with x hx
  refine hx.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
  apply mul_le_mul_of_nonneg_left _ b
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ b
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left j hA.le

theorem qbe_to_quadratic (hC : 0 ≤ C) (Q : h.HasQBE d p R C) :
    h.HasQBE2 d p R C := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicVariance h d m
  intro t ht j f e
  filter_upwards [Q t ht j f e] with x hx
  rw [← K.intrinsicHeat_pos_eq h d m ht] at hx ⊢
  exact G.qBE2_of_qBE ht hC f x hx

theorem quadratic_to_wbe (hC : 0 < C) (Q : h.HasQBE2 d p R C) :
    h.HasWBE d p R (C / √2) := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicVariance h d m
  intro t ht j g i M b k
  rw [← K.intrinsicHeat_pos_eq h d m ht]
  apply G.vq_to_wBE hC _ ht j i b k
  intro s hs l f _ _ e
  have y := Q s hs l f e
  rw [← K.intrinsicHeat_pos_eq h d m hs] at y
  exact y

theorem LY_to_ggb (hA : 0 < A) (hδ : 0 < δ) :
    ∃ B > 0, ∀ R > 0, h.HasLY d p A (A/R ^ 2) δ → h.HasGGB d p R B := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  by_cases a : ∃ R > 0, h.HasLY d p A (A/R ^ 2) δ
  · obtain ⟨r,_,L⟩ := a
    let G := K.intrinsicScore h d m (K.rowBound_LY h d m hδ L)
    obtain ⟨i,j,k⟩ := thetaA_spec hA
    obtain ⟨B,hB,q⟩ := G.i_to_GGB_unif hA hδ i j k
    refine ⟨B,hB,?_⟩
    intro R hr l t ht w y
    refine ⟨.of_global (K.column_rep h ht y), ?_⟩
    rw [← K.intrinsicHeat_pos_eq h d m ht]
    exact q R hr ((K.intrinsicHeat_LY_iff h d m ..).mpr l) t ht w y
  exact ⟨1,one_pos,fun r hr l => (a ⟨r,hr,l⟩).elim⟩

end Kernel
end
end LiYau.FormData.IsDirichlet
