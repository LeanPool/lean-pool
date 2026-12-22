/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.SharpSpectrum

/-! # Sharp exponential decay from the compact form and short-time kernel estimate -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable (m : h.Intrinsic d) [CompactSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real Metric

/-- The nonnegative-amplitude rates of exponential decay for the heat gradient. -/
def formRates (p : ℝ → X → X → ℝ) : Set ℝ :=
  {r | ∃ C, 0 ≤ C ∧ ∀ t > 0, ∀ f : X → ℝ, (∃ u : F, ⇑(D.j u) =ᵐ[μ] f) →
    ∀ᵐ x ∂μ, ENNReal.ofReal (√(h.localGamma d (fun z => ∫ y, p t z y * f y ∂μ) x)) ≤
      ENNReal.ofReal (C * exp (-(r*t))) *
        ∫⁻ y, ENNReal.ofReal (p t x y) * ENNReal.ofReal (√(h.localGamma d f y)) ∂μ}

namespace Kernel

theorem formRates_eq :
    (K.intrinsicCD h d m (K.rowBound_compact h)).GradientRates = h.formRates d p := by
  let G := K.intrinsicCD h d m (K.rowBound_compact h)
  ext r
  constructor
  · rintro ⟨C,j,b⟩
    refine ⟨C,j,?_⟩
    rintro t ht f ⟨u,i⟩
    have a := b t ht (D.j u) ⟨⟨u,EventuallyEq.rfl⟩,(Lp.stronglyMeasurable _).measurable⟩
    have e : (fun z => ∫ y, G.p t z y * D.j u y ∂μ) = fun z => ∫ y, p t z y * f y ∂μ := by
      change (fun z => ∫ y, (K.intrinsicHeat h d m).p t z y * D.j u y ∂μ) = _
      rw [K.intrinsicHeat_pos_eq h d m ht]
      funext z
      apply integral_congr_ae
      filter_upwards [i] with y hy
      rw [hy]
    have l : G.p t = p t := K.intrinsicHeat_pos_eq h d m ht
    have k : G.Γ (D.j u) = h.localGamma d f := h.localGamma_congr d i
    change ∀ᵐ x ∂μ, ENNReal.ofReal (√(G.Γ (fun z => ∫ y, G.p t z y * D.j u y ∂μ) x)) ≤
      ENNReal.ofReal (C * exp (-(r*t))) *
        ∫⁻ y, ENNReal.ofReal (G.p t x y) * ENNReal.ofReal (√(G.Γ (D.j u) y)) ∂μ at a
    rw [e,l,k] at a
    exact a
  rintro ⟨C,j,b⟩
  refine ⟨C,j,fun t ht f a => ?_⟩
  have i := b t ht f a.1
  rw [← K.intrinsicHeat_pos_eq h d m ht] at i
  exact i

variable {A Λ δ t₀ : ℝ}

include K m in
theorem compact_abstract [Nontrivial X] (hA : 0 ≤ A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (ht₀ : 0 < t₀) (small : ∀ t > 0, t ≤ t₀ → ∀ x : X,
      ∀ᵐ y ∂μ, h.localGamma d (fun z => log (p t x z)) y ≤
        δ * (deriv (fun s => p s x y) t / p t x y) + Λ + A / t) :
    (∃ A' > 0, h.HasLY d p A' 0 δ) ∧ ∃ r : ℝ, IsLeast D.positiveSpectrum r ∧
      IsGreatest (h.formRates d p) r := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let G := K.intrinsicCD h d m (K.rowBound_compact h)
  have s (t : ℝ) (ht : 0 < t) (l : t ≤ t₀) (x : X) :
      ∀ᵐ y ∂μ, G.Γ (G.logp x t) y ≤ δ * G.logp' x t y + Λ + A / t := by
    have i : G.p t = p t := K.intrinsicHeat_pos_eq h d m ht
    have j (y : X) : G.p' t x y = deriv (fun s => p s x y) t :=
      congrFun (iteratedDeriv_one (f := fun s => p s x y)) t
    have q : G.logp x t = fun y => log (p t x y) := by
      unfold HeatKernelSpace.logp
      rw [i]
    simp only [q,HeatKernelSpace.logp',i,j]
    exact small t ht l x
  obtain ⟨⟨A',a,b⟩,r,j,k⟩ := G.compact_abstract hA hΛ hδ ht₀ s
  refine ⟨⟨A',a,(K.intrinsicHeat_LY_iff h d m _ _ _).mp ?_⟩,r,?_,?_⟩
  · exact fun t ht x => ⟨(b t ht x).1.1,(b t ht x).2⟩
  · rw [← K.compact_spectrum h d m]
    exact j
  rw [← K.formRates_eq h d m]
  exact k

end Kernel
end
end LiYau.FormData.IsDirichlet
