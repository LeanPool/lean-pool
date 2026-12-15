/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import LeanPool.Hilbert16.Proof.Analysis.AnalyticCoordinatePartials
public import LeanPool.Hilbert16.Proof.Analysis.TwoSidedTaylorBound
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Group.Bounded
public import LeanPool.Hilbert16.Proof.C2CoordinateDerivatives

/-!
# A uniform parameter Taylor remainder through two spatial derivatives

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2, lines 315–317,
and §3.3, lines 350–353. DAG node: `C07_UniformC2TaylorRemainder`.

The source uses a parameter Taylor expansion with error of order two in the spatial
`C²` norm. This statement supplies the missing uniform analytic estimate for any finite
family on a compact spatial set. The functions and their ordinary derivatives are
explicit Mathlib expressions; no function-space norm or new derivative definition is used.

The coefficient is selected after a closed parameter strip is fixed and before choosing
an index, derivative order, spatial point or parameter inside that strip. The two analytic
conclusions concern the entire open spatial set, even when the compact set is empty.
-/

@[expose] public section

namespace Hilbert16

open Set

/-- The first-order parameter Taylor remainder is uniformly quadratic through spatial order two.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2, lines 315–317,
and §3.3, lines 350–353. DAG node: `C07_UniformC2TaylorRemainder`.
The manuscript invokes these `O_C²` estimates without the following uniformity argument;
the analytic details below are supplied by the DAG proof.

`H i` is jointly analytic in its two coordinates on `(-r,r) × U`. The first variation
`V i` is its actual ordinary parameter derivative at zero. The remainder `R i η` is the
actual difference `H i (η,·) - H i (0,·) - η * V i`, not an unspecified witness.
All `iteratedDeriv` expressions are ordinary spatial derivatives on the open neighborhood
`U`. There is no derivative-within-`K` convention at endpoints or singleton compact sets.

The finite index type may be empty. `K` may be empty, a singleton or an arbitrary compact
set and need not be an interval or positive. `U` may be disconnected or empty. The strict
conditions `0 < s < r` ensure that the full closed parameter strip lies in the analytic
domain, including both endpoints. Both signs of `η` and `η = 0` are covered. No uniform
coefficient over all choices of `s`, all analytic families or all compact sets is claimed.

Proof, following the seven steps of the DAG:

1. Put `Ω = (-r,r) × U`, an open set. For any function `F` on the plane write
   `P F (η,z) = deriv (fun t ↦ F (t,z)) η` and
   `X F (η,z) = deriv (fun y ↦ F (η,y)) z`.
   Apply `C07_AnalyticCoordinatePartials` to `H i` and successively to its coordinate
   derivatives. Each partial is jointly analytic on the same `Ω`: the ordinary partial
   is the Fréchet derivative evaluated on `(1,0)` or `(0,1)`, and fixed-vector evaluation
   preserves analyticity. For `k = 0,1,2` put `Φ_i,k = X^k H_i`, `A_i,k = P Φ_i,k`, and
   `Q_i,k = P(P Φ_i,k)`. All these maps are analytic. The largest coordinate order used
   is four, in `Q_i,2`. Analytic smoothness gives their finite smoothness and continuity.

2. The affine map `z ↦ (0,z)` is analytic and sends `U` into `Ω`, since `r > 0`.
   Compose it with `H_i` and `P H_i` to get analyticity of `H_i(0,·)` and `V_i` on all
   of `U`. The same restriction argument works for every spatial slice with `|η| < r`.
   This step is performed even when `K` is empty: the analytic conclusions on `U` then
   remain substantive. They are vacuous only for an empty index type or empty `U`.

3. The existing theorem `c2_coordinate_derivatives` applied to any analytic `F` on `Ω`
   gives `P X F = X P F` there. Apply it to `H_i`, and again to `X H_i`. This yields
   `P X² H_i = X(P X H_i) = X²(P H_i)`.
   The second equality follows by differentiating `P X H_i = X P H_i` on an open
   spatial slice. Equality on that neighborhood, not just at a point of `K`, permits
   derivative congruence. Thus for `k = 0,1,2` the parameter slice
   `f_i,k,z(η) = Φ_i,k(η,z)` has
   `f_i,k,z(0) = iteratedDeriv k (fun y ↦ H_i(0,y)) z` and
   `f_i,k,z'(0) = iteratedDeriv k V_i z`.
   Its ordinary second parameter derivative is `Q_i,k(η,z)`. The spatial identities
   use `iteratedDeriv_zero` and `iteratedDeriv_succ` to identify repeated derivatives.

4. Fix `0 < s < r`. The product `S = [-s,s] × K` is compact and contained in `Ω`.
   Each `Q_i,k` is continuous there. Apply the general Mathlib theorem
   `IsCompact.exists_bound_of_continuousOn` to this compact subset of `ℝ × ℝ`, with
   scalar codomain, to bound `|Q_i,k|` by some `C_i,k`. This is the general declaration
   recorded by node `M_G10_CompactContinuousBound`; its catalog prose gives only an
   interval specialization. Choose one `A ≥ 0` dominating the finitely many `C_i,k`,
   adjoining zero to their maximum. A classical `Fintype` instance can be obtained from
   `Finite ι`. If the index type or `K` is empty, take `A = 0` for the estimate, retaining
   the analytic conclusions from step 2. The choice of `A` precedes the choices of `z,η`.

5. Fix `i`, `k ≤ 2`, and `z ∈ K`. The slice `f = f_i,k,z` is `C²` on `J = (-r,r)`,
   the interval `[-s,s]` is contained in `J`, and `|f''(t)| ≤ A` throughout that interval.
   Apply `C07_TwoSidedTaylorBound` to obtain
   `|f(η) - f(0) - η*f'(0)| ≤ A*η²` for every `|η| ≤ s`.
   For completeness its scalar proof uses two mean-value applications. Applied to `f'`
   on the ordered segment between zero and `t`, the first gives
   `|f'(t)-f'(0)| ≤ A*|t|`. For `e(t)=f(t)-f(0)-t*f'(0)`, the second gives
   `e(η)=η*e'(c)` with an intermediate `|c|≤|η|`, hence `|e(η)|≤A*η²`.
   For negative parameters the ordered segment is `[η,0]` and the two slope signs
   cancel. At zero the remainder vanishes. No sharp factor `1/2` is required.

6. For fixed `|η| ≤ s < r`, the three functions defining `R_i,η` are analytic on `U`.
   The derivative addition and product rules give its zeroth, first and second spatial
   derivatives as
   `H_i(η,z) - H_i(0,z) - η*V_i(z)`,
   `X H_i(η,z) - X H_i(0,z) - η*V_i'(z)`, and
   `X² H_i(η,z) - X² H_i(0,z) - η*V_i''(z)`.
   The parameter `η` is constant in these spatial derivatives. By step 3 each expression
   is exactly the Taylor difference bounded in step 5. Therefore the same `A` bounds
   `|iteratedDeriv k (R_i,η) z|` for every `k ≤ 2` and every allowed `i,z,η`.

7. Combine the analytic conclusions of step 2 with the estimate for each `0 < s < r`.
   The coefficient is independent of all indices and points quantified after it. At
   `η = 0`, the remainder vanishes on `U` together with its first two ordinary derivatives.
   The source applications substitute `η = -r_frequency*T/m` or `η = 1/h` after the
   earlier parameters have been fixed. Neither application is a hypothesis here.
-/
theorem uniform_c2_taylor_remainder {ι : Type*} [Finite ι]
    (H : ι → ℝ × ℝ → ℝ) (K U : Set ℝ) (r : ℝ)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hr : 0 < r)
    (hH : ∀ i, AnalyticOnNhd ℝ (H i) (Ioo (-r) r ×ˢ U)) :
    let V : ι → ℝ → ℝ := fun i z ↦ deriv (fun η ↦ H i (η, z)) 0
    let R : ι → ℝ → ℝ → ℝ := fun i η z ↦ H i (η, z) - H i (0, z) - η * V i z
    (∀ i, AnalyticOnNhd ℝ (fun z ↦ H i (0, z)) U ∧ AnalyticOnNhd ℝ (V i) U) ∧
      (∀ s : ℝ, 0 < s → s < r → ∃ A : ℝ, 0 ≤ A ∧
        ∀ i : ι, ∀ η : ℝ, |η| ≤ s → ∀ k : ℕ, k ≤ 2 → ∀ z ∈ K,
          |iteratedDeriv k (R i η) z| ≤ A * η ^ 2) := by
  classical
  let J := Ioo (-r) r
  let Ω := J ×ˢ U
  have hΩ : IsOpen Ω := isOpen_Ioo.prod hU
  have h0 : (0 : ℝ) ∈ J := ⟨neg_lt_zero.mpr hr, hr⟩
  let P : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ :=
    fun F q ↦ deriv (fun t ↦ F (t, q.2)) q.1
  let X : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ :=
    fun F q ↦ deriv (fun y ↦ F (q.1, y)) q.2
  have hpart (F : ℝ × ℝ → ℝ) (hF : AnalyticOnNhd ℝ F Ω) :
      AnalyticOnNhd ℝ (P F) Ω ∧ AnalyticOnNhd ℝ (X F) Ω :=
    (analytic_coordinate_partials F Ω hΩ hF).imp_right And.left
  have hxSlice (F : ℝ × ℝ → ℝ) (hF : AnalyticOnNhd ℝ F Ω)
      (η : ℝ) (hη : η ∈ J) : AnalyticOnNhd ℝ (fun y ↦ F (η, y)) U := by
    intro z hz
    exact (hF (η, z) ⟨hη, hz⟩).comp (analyticAt_const.prod analyticAt_id)
  have hpSlice (F : ℝ × ℝ → ℝ) (hF : AnalyticOnNhd ℝ F Ω)
      (z : ℝ) (hz : z ∈ U) : AnalyticOnNhd ℝ (fun t ↦ F (t, z)) J := by
    intro η hη
    exact (hF (η, z) ⟨hη, hz⟩).comp (f := fun t : ℝ ↦ (t, z))
      (analyticAt_id.prod analyticAt_const)
  let D : ι → ℕ → ℝ × ℝ → ℝ :=
    fun i k q ↦ iteratedDeriv k (fun y ↦ H i (q.1, y)) q.2
  have hD (i : ι) (k : ℕ) : AnalyticOnNhd ℝ (D i k) Ω := by
    induction k with
    | zero => simpa [D] using hH i
    | succ k ih => simpa only [D, X, iteratedDeriv_succ] using (hpart (D i k) ih).2
  have hcomm (i : ι) (k : ℕ) (η : ℝ) (hη : η ∈ J) :
      ∀ z ∈ U, P (D i k) (η, z) =
        iteratedDeriv k (fun y ↦ P (H i) (η, y)) z := by
    induction k with
    | zero => intro z hz; simp [P, D]
    | succ k ih =>
      intro z hz
      have hc := c2_coordinate_derivatives (D i k) Ω hΩ
        (hD i k).contDiffOn_of_completeSpace
      have he := ((hc.2.2.2.1 η).2.2.2 z ⟨hη, hz⟩).2.deriv
      calc
        P (D i (k + 1)) (η, z) = deriv (fun y ↦ P (D i k) (η, y)) z := by
          simpa only [P, D, iteratedDeriv_succ] using he.symm
        _ = deriv (iteratedDeriv k (fun y ↦ P (H i) (η, y))) z :=
          Filter.EventuallyEq.deriv_eq
            (Filter.eventually_of_mem (hU.mem_nhds hz) fun y hy ↦ ih y hy)
        _ = iteratedDeriv (k + 1) (fun y ↦ P (H i) (η, y)) z := by
          rw [iteratedDeriv_succ]
  dsimp only
  have hV (i : ι) : AnalyticOnNhd ℝ (fun z ↦ P (H i) (0, z)) U :=
    hxSlice _ (hpart _ (hH i)).1 0 h0
  refine ⟨fun i ↦ ⟨hxSlice _ (hH i) 0 h0, hV i⟩, ?_⟩
  intro s hs hsr
  have hsub : Icc (-s) s ⊆ J := by
    intro t ht
    exact ⟨lt_of_lt_of_le (neg_lt_neg hsr) ht.1, lt_of_le_of_lt ht.2 hsr⟩
  have hS : IsCompact (Icc (-s) s ×ˢ K) := isCompact_Icc.prod hK
  have hSΩ : Icc (-s) s ×ˢ K ⊆ Ω := fun _ hq ↦ ⟨hsub hq.1, hKU hq.2⟩
  have hbounds (i : ι) (k : Fin 3) : ∃ C : ℝ, ∀ q ∈ Icc (-s) s ×ˢ K,
      |P (P (D i k)) q| ≤ C := by
    have hQ := (hpart _ (hpart _ (hD i k)).1).1
    obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (hQ.continuousOn.mono hSΩ)
    exact ⟨C, fun q hq ↦ by simpa only [Real.norm_eq_abs] using hC q hq⟩
  choose C hC using hbounds
  let : Fintype ι := Fintype.ofFinite ι
  let A : ℝ := ∑ i : ι, ∑ k : Fin 3, |C i k|
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hCA (i : ι) (k : Fin 3) : C i k ≤ A := by
    calc
      C i k ≤ |C i k| := le_abs_self _
      _ ≤ ∑ j : Fin 3, |C i j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (C i j)) (Finset.mem_univ k)
      _ ≤ A := Finset.single_le_sum
        (fun j _ ↦ Finset.sum_nonneg fun l _ ↦ abs_nonneg (C j l)) (Finset.mem_univ i)
  refine ⟨A, hA, ?_⟩
  intro i η hη k hk z hz
  have hηJ := hsub (abs_le.mp hη)
  have hzU := hKU hz
  have hk3 : k < 3 := by omega
  have hb (t : ℝ) (ht : t ∈ Icc (-s) s) :
      |deriv (deriv (fun t ↦ D i k (t, z))) t| ≤ A :=
    (hC i ⟨k, hk3⟩ (t, z) ⟨ht, hz⟩).trans (hCA i ⟨k, hk3⟩)
  have ht := (two_sided_taylor_bound (fun t ↦ D i k (t, z)) J s A isOpen_Ioo
    hs.le hA (hpSlice _ (hD i k) z hzU).contDiffOn_of_completeSpace hsub hb η hη).2
  have hcoeff := hcomm i k 0 h0 z hzU
  change deriv (fun t ↦ D i k (t, z)) 0 = _ at hcoeff
  rw [hcoeff] at ht
  have hfη : ContDiffAt ℝ k (fun y ↦ H i (η, y)) z :=
    (hxSlice _ (hH i) η hηJ z hzU).contDiffAt
  have hf0 : ContDiffAt ℝ k (fun y ↦ H i (0, y)) z :=
    (hxSlice _ (hH i) 0 h0 z hzU).contDiffAt
  have hv : ContDiffAt ℝ k (fun y ↦ P (H i) (0, y)) z := (hV i z hzU).contDiffAt
  change |iteratedDeriv k (fun y ↦ H i (η, y) - H i (0, y) -
    η * P (H i) (0, y)) z| ≤ A * η ^ 2
  rw [iteratedDeriv_fun_sub (hfη.sub hf0) (contDiffAt_const.mul hv),
    iteratedDeriv_fun_sub hfη hf0, iteratedDeriv_const_mul η hv]
  exact ht

end Hilbert16
