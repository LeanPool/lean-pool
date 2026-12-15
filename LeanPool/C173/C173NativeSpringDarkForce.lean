/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringDarkConnected
public import LeanPool.C173.C173NativeConditionalWick
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Dark Force -/

public section
noncomputable section
open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call38 C173.Call43

/-- The original physical quadratic dark force in (38), expressed
through the true identity/stiffness legs on the dark projected path. -/
@[expose] def nativeSpringDarkForce {H : ℝ} (G : PairGraph) (α κ : ℝ)
    (s : Horizon H) (z : StatePath Site H) : ℝ :=
  ∑ i : Site, (Call27.linearMode (pairLegRow G α κ 0 i) (z s) *
    (Call27.linearMode (pairLegRow G α κ 1 i) (z s) +
      α * Call27.linearMode (pairLegRow G α κ 0 i) (z s)))

/-- The covariance of the actual centered quadratic forces at two true
physical times on the original dark marginal is (2T^2 F). This joins
the measured four-leg Wick contraction to the actual force sum; there
is no supplied moment or altered model. -/
theorem native_spring_dark_force_measured_covariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (s t : Horizon (H : ℝ)) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
      (0 : Call34.BrightPath H)
    cov[nativeSpringDarkForce G α κ s, nativeSpringDarkForce G α κ t; μ] =
      2 * T ^ 2 * C173.SpringProfile.twoTimeKernel α |(s : ℝ)-(t : ℝ)| κ := by
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
      (0 : Call34.BrightPath H)
  let D (a : Fin 2) (i : Site) (v : Horizon (H : ℝ)) (x : StatePath Site H) :=
    Call27.linearMode (pairLegRow G α κ a i) (x v)
  let A (a : Fin 2) (i : Site) (v : Horizon (H : ℝ)) (x : StatePath Site H) :=
    D 0 i v x * D a i v x
  let V (i : Site) (v : Horizon (H : ℝ)) (x : StatePath Site H) :=
    D 0 i v x * (D 1 i v x + α * D 0 i v x)
  have g (a : Fin 2) (i : Site) (v : Horizon (H : ℝ)) :
      HasGaussianLaw (fun x (p : Fin 2) => D (![0, a] p) i v x) μ :=
    C173.native_harmonic_conditional_legs_gaussian _ hK hT path hind hH
      (0 : Call34.BrightPath H) (fun p : Fin 2 => pairLegRow G α κ (![0, a] p) i) (fun _ => v)
  let _ : IsProbabilityMeasure μ := (g 0 0 s).isProbabilityMeasure
  have hA (a : Fin 2) (i : Site) (v : Horizon (H : ℝ)) : MemLp (A a i v) 2 μ := by
    let _ : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
    have h₀ : MemLp (D 0 i v) 4 μ := ((g a i v).eval 0).memLp (by simp)
    have h₁ : MemLp (D a i v) 4 μ := ((g a i v).eval 1).memLp (by simp)
    exact h₀.mul h₁
  have hv (i : Site) (v : Horizon (H : ℝ)) : V i v = A 1 i v + α • A 0 i v := by
    funext x
    change D 0 i v x * (D 1 i v x + α * D 0 i v x) =
      D 0 i v x * D 1 i v x + α * (D 0 i v x * D 0 i v x)
    ring
  have hV (i : Site) (v : Horizon (H : ℝ)) : MemLp (V i v) 2 μ := by
    rw [hv]
    exact (hA 1 i v).add ((hA 0 i v).const_smul α)
  let C := darkCovEntry G α κ T s t
  have hCov (a b : Fin 2) (i j : Site) :
      cov[A a i s, A b j t;μ] = C 0 0 i j * C a b i j + C 0 b i j * C a 0 i j := by
    rw [covariance_eq_sub (hA a i s) (hA b j t)]
    exact native_spring_dark_four_leg_connected G hK hα hκ hT path hind hH a b i j s t
  have hvv (i j : Site) : cov[V i s, V j t;μ] =
      C 0 0 i j * (C 1 1 i j + α * (C 1 0 i j + C 0 1 i j) + α ^ 2 * C 0 0 i j)+
      (C 1 0 i j + α * C 0 0 i j) * (C 0 1 i j + α * C 0 0 i j) := by
    rw [hv i s, hv j t, covariance_add_left (hA 1 i s) ((hA 0 i s).const_smul α)
        ((hA 1 j t).add ((hA 0 j t).const_smul α)),
      covariance_smul_left, covariance_add_right (hA 1 i s) (hA 1 j t) ((hA 0 j t).const_smul α),
      covariance_add_right (hA 0 i s) (hA 1 j t) ((hA 0 j t).const_smul α)]
    simp only [covariance_smul_right, hCov]
    ring
  change cov[fun x => ∑ i : Site, V i s x, fun x => ∑ j : Site, V j t x;μ] = _
  rw [covariance_fun_sum_fun_sum (fun i => hV i s) (fun j => hV j t)]
  have hr := native_spring_connected_dark_covariance G α κ T s t
  simp only [hvv]
  exact hr

end C173.SpringBridge
