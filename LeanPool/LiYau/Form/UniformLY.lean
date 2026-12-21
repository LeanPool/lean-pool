/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.WBEReverse
public import LeanPool.LiYau.Form.IntrinsicC
public import LeanPool.LiYau.TheoremCFinal

/-! # Kernel Li–Yau and semigroup smoothing on any family of radii -/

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
variable {S : Set ℝ}

/-- Li–Yau inequalities with common constants and the scale-dependent lower-order term. -/
def UniformLY (p : ℝ → X → X → ℝ) (S : Set ℝ) : Prop :=
  ∃ A δ : ℝ, 0 < A ∧ 1 ≤ δ ∧ ∀ R ∈ S, 0 < R → h.HasLY d p A (A/R^2) δ

/-- The volume doubling bound on balls of radius at most the given radius. -/
def VolumeBound (μ : Measure X) (R c : ℝ) : Prop :=
  ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ R →
    μ (ball x (2*r)) ≤ ENNReal.ofReal c * μ (ball x r)

/-- A gradient condition and volume doubling with one constant over the allowed scales. -/
def UniformGradient (μ : Measure X) (S : Set ℝ) (P : ℝ → ℝ → Prop) : Prop :=
  ∃ C ≥ 1, ∀ R ∈ S, 0 < R → VolumeBound μ R C ∧ P R C

omit [CompleteSpace X] [LocallyCompactSpace X] [μ.IsOpenPosMeasure] [BorelSpace X]
    [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ] in
theorem VolumeBound.mono (u : VolumeBound μ R c) (j : c ≤ C) : VolumeBound μ R C :=
  fun x r hr l => (u x r hr l).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal j) zero_le)

omit [CompleteSpace X] [μ.IsOpenPosMeasure] in
theorem HasWBE.mono (u : h.HasWBE d p R c) (j : c ≤ C) : h.HasWBE d p R C := by
  intro t ht i f b N l k
  filter_upwards [u t ht i f b N l k] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right j (sqrt_nonneg _)) ((abs_nonneg _).trans (l x)))

namespace Kernel
variable (K : h.Kernel p)
include K m

theorem LY_uniform_wbe {A δ : ℝ} (hA : 0 < A) (hδ : 1 ≤ δ) :
    ∃ C ≥ 1, ∀ R > 0, h.HasLY d p A (A/R^2) δ →
      VolumeBound μ R C ∧ h.HasWBE d p R C := by
  let c := vg A δ (thetaA A) 2 (2 * √A)
  refine ⟨max 1 (max c (√(2*A))),le_max_left _ _,?_⟩
  intro R hr L
  obtain ⟨u,v⟩ := K.LY_to_doubling_wbe h d m hA (by linarith) hr L
  exact ⟨VolumeBound.mono u ((le_max_left _ _).trans (le_max_right _ _)),
    v.mono h d ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem LY_iff_wbe : h.UniformLY d p S ↔ UniformGradient μ S (h.HasWBE d p) := by
  constructor
  · rintro ⟨A,δ,hA,hδ,L⟩
    obtain ⟨C,j,w⟩ := K.LY_uniform_wbe h d m hA hδ
    exact ⟨C,j,fun R i hr => w R hr (L R i hr)⟩
  rintro ⟨C,hC,w⟩
  have b := zero_le_one.trans hC
  exact ⟨4*reverseCost hC b,reverseDelta hC b,mul_pos (by norm_num) (reverseCost_pos hC b),
    le_max_left _ _,fun R i hr => K.wbe_to_LY h d m hC (w R i hr).1 b (w R i hr).2 hr⟩

theorem LY_all_scales (hA : 0 < A) :
    (∀ R > 0, h.HasLY d p A (A/R^2) δ) ↔ h.HasLY d p A 0 δ := by
  constructor
  · intro l
    apply (K.intrinsicHeat_LY_iff h d m A 0 δ).mp
    exact (K.intrinsicHeat h d m).LY_of_forall_scales' hA.le
      (fun r hr => (K.intrinsicHeat_LY_iff h d m ..).mpr (l r hr))
  intro l R hr t ht x
  filter_upwards [l t ht x] with y hy
  exact hy.trans (add_le_add (add_le_add le_rfl (by positivity)) le_rfl)

theorem LY_infinite_iff : h.UniformLY d p univ ↔ ∃ A δ, 0 < A ∧ 1 ≤ δ ∧ h.HasLY d p A 0 δ := by
  simp only [UniformLY,mem_univ,forall_const]
  exact exists_congr fun A => exists_congr fun δ => and_congr_right fun hA =>
    and_congr_right fun _ => K.LY_all_scales h d m hA

end Kernel
end
end LiYau.FormData.IsDirichlet
