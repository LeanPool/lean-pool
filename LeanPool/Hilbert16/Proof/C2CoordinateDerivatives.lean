/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Coordinate derivatives of a jointly C² scalar function

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, line 379;
DAG node `C11_C2CoordinateDerivatives`.

This calculus bridge supplies the coordinate regularity and mixed-partial identity
needed for the compact C¹ first-variation limit. Its hypotheses only concern a jointly
C² function on an arbitrary open subset of the real plane. The coordinate slices are
the actual preimages of that open set; a rectangular or nonempty domain is not required.

The partial derivatives below are explicit ordinary `deriv` expressions. The theorem
also supplies `HasDerivAt` statements on the open slices, including the spatial derivative
of the parameter derivative. No assertion is made about the total derivative expressions
outside the given domain. The single proof is the named stage-3 obligation in the DAG.
-/

@[expose] public section

namespace Hilbert16

/-- The two coordinate derivatives of a jointly C² function are C¹, their mixed
derivative is continuous, and the coordinate slices have the indicated ordinary
derivatives, including equality of the two mixed orders.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, line 379.
The source omits the calculus justification for its C¹ limit. The following proof
is the agent-supplied bridge recorded in DAG node `C11_C2CoordinateDerivatives`.

Proof:

1. Write `e_u = (1,0)`, `e_x = (0,1)`, `i_x(t) = (t,x)`, and `j_u(y) = (u,y)`.
   The affine coordinate inclusions are smooth and continuous, with derivatives
   `e_u` and `e_x`. Thus `T_x = i_x⁻¹(Ω)` and `S_u = j_u⁻¹(Ω)` are open.
   At each point of `Ω`, its openness gives an ambient neighborhood inside `Ω`.
   Consequently Cⁿ regularity on `Ω` gives Cⁿ regularity at the point, and ordinary
   differentiability when `n ≥ 1`.

2. Set `D(z) = fderiv ℝ H z` and `E(z) = fderiv ℝ D z`. Apply
   `ContDiffOn.fderiv_of_isOpen` first with orders `2,1`, then with orders `1,0`.
   This gives `D` C¹ and `E` C⁰ on `Ω`. At every point of `Ω`, the ordinary
   Fréchet derivatives of `H` and `D` are `D(z)` and `E(z)`. The first argument
   of `E(z)[v][w]` is the direction of differentiation of `D`; the second is
   the vector at which the resulting linear map is evaluated.

3. At `z = (u,x) ∈ Ω`, apply `HasFDerivAt.comp_hasDerivAt` to `H` and the
   two coordinate inclusions. The parameter slice has derivative `D(z)e_u`,
   and the spatial slice has derivative `D(z)e_x`. Their ordinary derivative
   values therefore satisfy `U(z) = D(z)e_u` and `X(z) = D(z)e_x`. These
   equalities hold throughout `Ω`, after existence of the derivatives has
   been established.

4. By `ContDiffOn.clm_apply`, evaluation of the C¹ map `D` on either constant
   coordinate vector gives C¹ maps `U_hat(z) = D(z)e_u` and `X_hat(z) = D(z)e_x`
   on `Ω`. The equalities from step 3 and `ContDiffOn.congr` transfer this
   regularity to `U` and `X`.

5. Differentiate the two evaluated maps by `HasFDerivAt.clm_apply`. Since the
   coordinate vectors are constant, their derivatives vanish. Thus the resulting
   derivative maps send `v` to `E(z)[v][e_u]` and `E(z)[v][e_x]`, respectively.
   Because `Ω` is open, step 3 gives equality of `U` with `U_hat` and `X` with
   `X_hat` on an entire neighborhood of each `z ∈ Ω`. Transfer the derivative
   statements using `HasFDerivAt.congr_of_eventuallyEq`. Equality just at `z`
   would not suffice. Hence `dU(z)[v] = E(z)[v][e_u]` and
   `dX(z)[v] = E(z)[v][e_x]`.

6. Restrict the derivative of `X` along `i_x`. The curve chain rule gives
   `HasDerivAt (t ↦ X(t,x)) (E(z)[e_u][e_x]) u`, so
   `C(z) = E(z)[e_u][e_x]`. Evaluate the C⁰ map `E` twice on these constant
   vectors with `ContDiffOn.clm_apply`, at order zero. The resulting scalar
   function is C⁰, hence continuous by `ContDiffOn.continuousOn`. Congruence
   with `C` on `Ω` proves its continuity. This step requires no third derivative.

7. Joint C² regularity at `z` implies second-derivative symmetry by
   `ContDiffAt.isSymmSndFDerivAt`. Its minimum-smoothness condition over `ℝ`
   is exactly order two. Evaluate the symmetry on `e_x,e_u` to obtain
   `E(z)[e_x][e_u] = E(z)[e_u][e_x]`. The curve chain rule for `U ∘ j_u`
   computes its derivative as the left-hand side. Step 6 identifies the
   right-hand side with `C(z)`, giving the asserted spatial derivative of `U`.

8. For each `u`, the map `j_u` sends `S_u` into `Ω` by the definition of that
   preimage. Apply `ContDiffOn.comp` to `H` at order two and to `U` at order
   one, obtaining the stated regularity of the spatial slices. Their derivative
   values are `X(u,x)` and `C(u,x)` by steps 3 and 7. For each fixed `x`,
   the parameter inclusion `i_x` sends `T_x` into `Ω`; steps 3 and 6 give
   the parameter derivatives of `H` and `X` there. Each derivative statement
   uses ordinary derivatives on an open slice, with all domain conditions met.

9. Combine the regularity on `Ω`, continuity of `C`, and the open-slice
   conclusions. Empty domains or slices are vacuous. Any later restriction to
   a closed interval, including a singleton, retains ambient ordinary derivatives
   at its endpoints. No compactness, positivity, rectangular shape, global
   regularity, or C³ assumption is introduced.
-/
theorem c2_coordinate_derivatives (H : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ))
    (hΩ : IsOpen Ω) (hH : ContDiffOn ℝ 2 H Ω) :
    let U : ℝ × ℝ → ℝ := fun z ↦ deriv (fun t ↦ H (t, z.2)) z.1
    let X : ℝ × ℝ → ℝ := fun z ↦ deriv (fun y ↦ H (z.1, y)) z.2
    let C : ℝ × ℝ → ℝ := fun z ↦ deriv (fun t ↦ X (t, z.2)) z.1
    ContDiffOn ℝ 1 U Ω ∧ ContDiffOn ℝ 1 X Ω ∧ ContinuousOn C Ω ∧
    (∀ v : ℝ,
      let S : Set ℝ := {x | (v, x) ∈ Ω}
      IsOpen S ∧ ContDiffOn ℝ 2 (fun x ↦ H (v, x)) S ∧
        ContDiffOn ℝ 1 (fun x ↦ U (v, x)) S ∧
        ∀ x ∈ S,
          HasDerivAt (fun y ↦ H (v, y)) (X (v, x)) x ∧
          HasDerivAt (fun y ↦ U (v, y)) (C (v, x)) x) ∧
    (∀ x : ℝ,
      let T : Set ℝ := {t | (t, x) ∈ Ω}
      IsOpen T ∧ ∀ t ∈ T,
        HasDerivAt (fun s ↦ H (s, x)) (U (t, x)) t ∧
        HasDerivAt (fun s ↦ X (s, x)) (C (t, x)) t) := by
  dsimp only
  let U : ℝ × ℝ → ℝ := fun z ↦ deriv (fun t ↦ H (t, z.2)) z.1
  let X : ℝ × ℝ → ℝ := fun z ↦ deriv (fun y ↦ H (z.1, y)) z.2
  let C : ℝ × ℝ → ℝ := fun z ↦ deriv (fun t ↦ X (t, z.2)) z.1
  let D := fderiv ℝ H
  let E := fderiv ℝ D
  change ContDiffOn ℝ 1 U Ω ∧ ContDiffOn ℝ 1 X Ω ∧ ContinuousOn C Ω ∧ _
  have hD : ContDiffOn ℝ 1 D Ω := hH.fderiv_of_isOpen hΩ (by norm_num)
  have hE : ContDiffOn ℝ 0 E Ω := hD.fderiv_of_isOpen hΩ (by norm_num)
  have hHd (z) (hz : z ∈ Ω) : HasFDerivAt H (D z) z :=
    ((hH.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have hDd (z) (hz : z ∈ Ω) : HasFDerivAt D (E z) z :=
    ((hD.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have hi (u x : ℝ) : HasDerivAt (fun t : ℝ ↦ (t, x)) (1, 0) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u x)
  have hj (u x : ℝ) : HasDerivAt (fun y : ℝ ↦ (u, y)) (0, 1) x :=
    (hasDerivAt_const x u).prodMk (hasDerivAt_id x)
  have hUeq : ∀ z ∈ Ω, U z = D z (1, 0) := by
    intro z hz
    exact ((hHd z hz).comp_hasDerivAt z.1 (hi z.1 z.2)).deriv
  have hXeq : ∀ z ∈ Ω, X z = D z (0, 1) := by
    intro z hz
    exact ((hHd z hz).comp_hasDerivAt z.2 (hj z.1 z.2)).deriv
  have hU : ContDiffOn ℝ 1 U Ω := (hD.clm_apply contDiffOn_const).congr hUeq
  have hX : ContDiffOn ℝ 1 X Ω := (hD.clm_apply contDiffOn_const).congr hXeq
  have hUd (z) (hz : z ∈ Ω) : HasFDerivAt U ((E z).flip (1, 0)) z := by
    have hd : HasFDerivAt (fun w ↦ D w (1, 0)) ((E z).flip (1, 0)) z := by
      simpa using (hDd z hz).clm_apply (hasFDerivAt_const (1, 0) z)
    exact hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩ.mem_nhds hz) fun w hw ↦ hUeq w hw)
  have hXd (z) (hz : z ∈ Ω) : HasFDerivAt X ((E z).flip (0, 1)) z := by
    have hd : HasFDerivAt (fun w ↦ D w (0, 1)) ((E z).flip (0, 1)) z := by
      simpa using (hDd z hz).clm_apply (hasFDerivAt_const (0, 1) z)
    exact hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩ.mem_nhds hz) fun w hw ↦ hXeq w hw)
  have hCeq : ∀ z ∈ Ω, C z = E z (1, 0) (0, 1) := by
    intro z hz
    exact ((hXd z hz).comp_hasDerivAt z.1 (hi z.1 z.2)).deriv
  have hC : ContinuousOn C Ω :=
    ((hE.clm_apply contDiffOn_const).clm_apply contDiffOn_const).continuousOn.congr hCeq
  refine ⟨hU, hX, hC, ?_, ?_⟩
  · intro v
    refine ⟨hΩ.preimage (continuous_const.prodMk continuous_id),
      hH.comp (contDiff_prodMk_right v).contDiffOn (fun _ hx ↦ hx),
      hU.comp (contDiff_prodMk_right v).contDiffOn (fun _ hx ↦ hx), ?_⟩
    intro x hx
    constructor
    · change HasDerivAt (fun y ↦ H (v, y)) (X (v, x)) x
      rw [hXeq (v, x) hx]
      exact (hHd (v, x) hx).comp_hasDerivAt x (hj v x)
    · change HasDerivAt (fun y ↦ U (v, y)) (C (v, x)) x
      rw [hCeq (v, x) hx]
      have hsymm := (hH.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by simp)
      have heq : E (v, x) (0, 1) (1, 0) = E (v, x) (1, 0) (0, 1) :=
        hsymm.eq (0, 1) (1, 0)
      rw [← heq]
      exact (hUd (v, x) hx).comp_hasDerivAt x (hj v x)
  · intro x
    refine ⟨hΩ.preimage (continuous_id.prodMk continuous_const), ?_⟩
    intro t ht
    constructor
    · change HasDerivAt (fun s ↦ H (s, x)) (U (t, x)) t
      rw [hUeq (t, x) ht]
      exact (hHd (t, x) ht).comp_hasDerivAt t (hi t x)
    · change HasDerivAt (fun s ↦ X (s, x)) (C (t, x)) t
      rw [hCeq (t, x) ht]
      exact (hXd (t, x) ht).comp_hasDerivAt t (hi t x)

end Hilbert16
