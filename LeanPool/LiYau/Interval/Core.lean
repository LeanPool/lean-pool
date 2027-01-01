/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.ContinuousMap.Polynomial
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import LeanPool.LiYau.Interval.Local

/-! # Classical functions, density and positive energy for the interval form -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace LiYau.Interval

noncomputable section

/-- Lift a continuously differentiable function into the weak form domain. -/
def classical (f g : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) : F := by
  let fc := restrictFn f (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt)
  let gc := restrictFn g hg
  refine ⟨WithLp.toLp 2 (embed fc,embed gc), (mem_graph _).mpr ?_⟩
  intro φ hφ hs
  change inner ℝ (embed (restrictFn (deriv φ) (hφ.continuous_deriv (by simp)))) (embed fc) +
    inner ℝ (embed (restrictFn φ hφ.continuous)) (embed gc) = 0
  rw [pair_integral,pair_integral]
  have hd : deriv f = g := funext fun x => (hf x).deriv
  have hc : ContDiff ℝ 1 f := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hf x).differentiableAt,by rw [hd]; exact hg⟩
  have hh := ac_parts hc.contDiffOn.absolutelyContinuousOnInterval hφ hs
  rw [hd] at hh
  refine Eq.trans (congrArg₂ (· + ·) (integral_congr_ae ?_) (integral_congr_ae ?_))
    hh
  · filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume fc] with x hx
    exact congrArg (deriv φ x * ·) hx
  · filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume gc] with x hx
    exact congrArg (φ x * ·) hx

lemma classical_value (f g : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) :
    ∀ᵐ x ∂(volume : Measure X), form.j (classical f g hf hg) x = f x :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume
    (restrictFn f (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt))

lemma classical_grad (f g : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) :
    ∀ᵐ x ∂(volume : Measure X), grad (classical f g hf hg) x = g x :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume (restrictFn g hg)

/-- The coordinate function as an element of the Neumann form domain. -/
def coordinate := classical id (fun _ => 1) (fun x => hasDerivAt_id x) continuous_const

theorem coordinate_energy : form.energy coordinate coordinate = 1 := by
  rw [energy_integral]
  have he : ∀ᵐ x ∂(volume : Measure X), grad coordinate x = 1 :=
    classical_grad id (fun _ => 1) (fun x => hasDerivAt_id x) continuous_const
  calc
    _ = ∫ _ : X, (1:ℝ) := integral_congr_ae (he.mono fun x hx => by simp [hx])
    _ = 1 := by simp

/-- Lift a real polynomial into the interval form domain. -/
def poly (p : Polynomial ℝ) : F :=
  classical _ _ p.hasDerivAt p.derivative.continuous

theorem dense : DenseRange form.j := by
  have hp : DenseRange (fun p : Polynomial ℝ => p.toContinuousMapOn unitInterval) := by
    intro f
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 f ε hε
    exact ⟨_,⟨p,rfl⟩,by rw [dist_comm,dist_eq_norm]; exact hp⟩
  have he : DenseRange embed := ContinuousMap.toLp_denseRange ℝ volume ℝ (by norm_num)
  intro x
  refine closure_mono ?_ (he.comp hp embed.continuous x)
  rintro _ ⟨p,rfl⟩
  exact ⟨poly p,rfl⟩

theorem uniform (g : X → ℝ) (hg : Continuous g) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : F, ∃ h : X → ℝ, Continuous h ∧ HasCompactSupport h ∧
      ⇑(form.j a) =ᵐ[volume] h ∧ ∀ x, |h x - g x| < ε := by
  let f : C(X,ℝ) := ⟨g,hg⟩
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 f ε hε
  let h := p.toContinuousMapOn unitInterval
  refine ⟨poly p,h,h.continuous,HasCompactSupport.of_compactSpace _,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume h,fun x => ?_⟩
  exact ((h-f).norm_coe_le_norm x).trans_lt hp

end
end LiYau.Interval
