/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSourceFamily
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevGeometry
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceAlgebra
public import LeanPool.Hilbert16.Proof.Geometry.HostNormalPrefactor
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Simple endpoint zeros of the source complementary product

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1, lines 185–193,
and §2.3, lines 243–249. DAG node: `G06H_HostComplementSimpleZeros`.

The active factor and its complementary product are the existing source polynomials,
evaluated in the frozen target plane through `InvariantSaddles.coordinates`. The result
supplies the endpoint hypotheses used by the host connection bridge and EndpointWeights.
It includes transfer to a differentiable extension of the closed edge, without choosing
an extension or making an assertion about its values outside the closed interval.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.HostSourceFamily

open Hilbert16Target Set
open scoped ContDiff

/-- The active source factor is regular on the closed edge, and its complementary product
is positive inside with simple zeros at both endpoints. These properties persist for any
curve differentiable at every point of `[0,1]` and equal to the source edge there. Composing
the complementary polynomial with a smooth curve is smooth on its open domain.

Source: §2.1, lines 185–193 (two transverse vanishing factors, negative third factor), and
§2.3, lines 243–249 (the square of the complementary product vanishes quadratically).
DAG node: `G06H_HostComplementSimpleZeros`.

Proof to be formalized in stage 3:

1. Write `g = d.labeling.geometry` and `p = perturbationData d`. By `eval_component`,
   `eval_factor` and `component_factorLabel`, evaluation of the active component in pair
   coordinates is `ChebyshevGeometry.factor s (g.active e)`. Evaluation of its complement
   is the product of the other two factors. Polynomial evaluation is globally analytic,
   hence smooth and differentiable. The coordinate map `(x,y) ↦ ![x,y]` is a continuous
   linear equivalence, with inverse `z ↦ (z 0,z 1)`; transport derivatives through this
   existing map. The scalar polynomial derivative formula in G14D_EvalPDeriv also
   identifies the formal partials with the actual differential when needed.

2. On `[0,1]`, `g.edge_factor_zero` gives `F(c(r))=0`. The oriented tangent is
   `a J grad F` with `a>0`, and `g.edge_regular` says it is nonzero, including at the
   endpoints. Thus the gradient is nonzero. A zero differential of F in Plane would,
   by the chain rule for the coordinate map, give a zero pair-coordinate differential
   and therefore a zero gradient, a contradiction. In `(0,1)` the other two factors
   are strictly negative by `g.edge_other_negative`, so their product is positive.

3. At `b=0` use `g.edge_start` and the corner chart at `g.vertex e`; at `b=1` use
   `g.edge_finish` and the chart at `g.vertex (ChebyshevGeometry.next e)`. The active
   factor vanishes, so it is one of the chart's two vanishing factors: the remaining
   factor is strictly negative and cannot be active. Call the other vanishing factor
   G and the negative factor H. Then Q=G*H and Q(c(b))=0. Chart transversality gives
   `det(grad F,grad G) ≠ 0`; reversing the chart ordering only changes its sign.

4. Apply the curve chain rule and the oriented tangent to obtain
   `(G ∘ c)'(b) = a * det(grad F,grad G)`, with `a>0`. Differentiate the product
   `Q ∘ c = (G ∘ c)*(H ∘ c)`. Its second product-rule term vanishes since G(c(b))=0,
   leaving `a * det(grad F,grad G) * H(c(b))`, which is nonzero. These are ordinary
   derivatives: the supplied edge is ContDiffAt at each endpoint. The two endpoint
   choices of G need not differ; on the bottom C-edge both are B and H is A.

5. For a differentiable curve cbar equal to c on `[0,1]`, the values of F and Q agree
   there. The two compositions with Q are differentiable at every interval point and
   equal on the interval. The interval has unique derivatives within it at every point
   (`uniqueDiffOn_Icc_zero_one`). Congruence of derivatives within the interval and
   equality of within and ordinary derivatives therefore preserve the two nonzero
   endpoint derivatives. Equivalently use right-derivative uniqueness at 0 and
   left-derivative uniqueness at 1. No equality off the interval is required.

6. Finally, Q is a polynomial evaluation and hence globally C∞. Composing it with
   any C∞ curve on A gives `ContDiffOn ℝ ∞ (Q ∘ cbar) A`. In particular this holds
   on every open neighborhood A of `[0,1]` where an extension is smooth. This does
   not infer smoothness on one fixed neighborhood merely from pointwise ContDiffAt.
-/
theorem hostComplementSimpleZeros {s : ℕ} (d : Data s) (e : Edge s) :
    let p := perturbationData d
    let c : ℝ → Plane := fun r ↦ InvariantSaddles.coordinates (d.labeling.geometry.edge e r)
    let F : Plane → ℝ := fun z ↦
      MvPolynomial.eval z (PerturbationFamily.componentPolynomial p (p.component e))
    let Q : Plane → ℝ := fun z ↦
      MvPolynomial.eval z (PerturbationFamily.complementProduct p (p.component e))
    ((∀ r ∈ Icc (0 : ℝ) 1, F (c r) = 0 ∧ fderiv ℝ F (c r) ≠ 0) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, 0 < Q (c r)) ∧
      Q (c 0) = 0 ∧ deriv (Q ∘ c) 0 ≠ 0 ∧
      Q (c 1) = 0 ∧ deriv (Q ∘ c) 1 ≠ 0) ∧
    (∀ cbar : ℝ → Plane,
      (∀ r ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ cbar r) → EqOn cbar c (Icc 0 1) →
        (∀ r ∈ Icc (0 : ℝ) 1, F (cbar r) = 0 ∧ fderiv ℝ F (cbar r) ≠ 0) ∧
        (∀ r ∈ Ioo (0 : ℝ) 1, 0 < Q (cbar r)) ∧
        Q (cbar 0) = 0 ∧ deriv (Q ∘ cbar) 0 ≠ 0 ∧
        Q (cbar 1) = 0 ∧ deriv (Q ∘ cbar) 1 ≠ 0) ∧
    (∀ (cbar : ℝ → Plane) (A : Set ℝ), IsOpen A → Icc (0 : ℝ) 1 ⊆ A →
      ContDiffOn ℝ ∞ cbar A → ContDiffOn ℝ ∞ (Q ∘ cbar) A) := by
  classical
  dsimp only
  let g := d.labeling.geometry
  let p := perturbationData d
  let c : ℝ → Plane := fun r ↦ InvariantSaddles.coordinates (g.edge e r)
  let F : Plane → ℝ := fun z ↦
    MvPolynomial.eval z (PerturbationFamily.componentPolynomial p (p.component e))
  let Q : Plane → ℝ := fun z ↦
    MvPolynomial.eval z (PerturbationFamily.complementProduct p (p.component e))
  let E : (ℝ × ℝ) ≃L[ℝ] Plane := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  have hE (x : ℝ × ℝ) : E x = InvariantSaddles.coordinates x := by
    ext i
    fin_cases i <;> rfl
  have hpoly (P : MvPolynomial (Fin 2) ℝ) :
      ContDiff ℝ ∞ (fun z : Plane ↦ MvPolynomial.eval z P) :=
    (AnalyticOnNhd.eval_mvPolynomial P).contDiff
  have hF (x : ℝ × ℝ) : F (InvariantSaddles.coordinates x) =
      ChebyshevGeometry.factor s (g.active e) x := by
    dsimp only [F]
    rw [show p.component e = factorLabel (g.active e) from component_factorLabel d e]
    exact eval_factor d _ x
  have hcs (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ c r := by
    have h := E.contDiff.contDiffAt.comp r (g.edge_smooth e r hr)
    simpa only [Function.comp_def, hE] using h
  have hfactor (i : Fin 3) : Differentiable ℝ (ChebyshevGeometry.factor s i) := by
    have he : (fun x : ℝ × ℝ ↦ MvPolynomial.eval (E x)
        (PerturbationFamily.componentPolynomial p (factorLabel i))) =
          ChebyshevGeometry.factor s i := by
      funext x
      rw [hE]
      exact eval_factor d i x
    rw [← he]
    exact (hpoly _).differentiable (by simp) |>.comp E.differentiable
  have hclosed (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      F (c r) = 0 ∧ fderiv ℝ F (c r) ≠ 0 := by
    refine ⟨(hF _).trans (g.edge_factor_zero e r hr), ?_⟩
    intro hz
    have hcoordinates : HasFDerivAt InvariantSaddles.coordinates E.toContinuousLinearMap
        (g.edge e r) := by
      rw [← show (E : (ℝ × ℝ) → Plane) = InvariantSaddles.coordinates from funext hE]
      exact E.hasFDerivAt
    have h := ((hpoly (PerturbationFamily.componentPolynomial p (p.component e))).differentiable
      (by simp) (c r)).hasFDerivAt.comp (g.edge e r) hcoordinates
    change HasFDerivAt (fun x ↦ F (InvariantSaddles.coordinates x))
      ((fderiv ℝ F (c r)).comp E.toContinuousLinearMap) (g.edge e r) at h
    simp only [hF, hz, ContinuousLinearMap.zero_comp] at h
    have hg : ChebyshevGeometry.gradient s (g.active e) (g.edge e r) = 0 := by
      simp [ChebyshevGeometry.gradient, h.fderiv]
    obtain ⟨a, _, ha⟩ := g.edge_oriented e r hr
    apply g.edge_regular e r hr
    simpa [hg, ChebyshevData.J, Prod.mk_zero_zero] using ha
  have hproduct (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (x : ℝ × ℝ) :
      MvPolynomial.eval (InvariantSaddles.coordinates x)
          (PerturbationFamily.complementProduct p (factorLabel i)) =
        ChebyshevGeometry.factor s j x * ChebyshevGeometry.factor s k x := by
    rw [← eval_factor d j x, ← eval_factor d k x]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [p, factorLabel, PerturbationFamily.complementProduct,
        PerturbationFamily.componentPolynomial, map_mul, mul_comm]
  have hQproduct (j k : Fin 3) (hij : g.active e ≠ j) (hik : g.active e ≠ k)
      (hjk : j ≠ k) : Q ∘ c = fun r ↦
        ChebyshevGeometry.factor s j (g.edge e r) *
          ChebyshevGeometry.factor s k (g.edge e r) := by
    funext r
    change MvPolynomial.eval _ (PerturbationFamily.complementProduct p (p.component e)) = _
    rw [show p.component e = factorLabel (g.active e) from component_factorLabel d e]
    exact hproduct _ j k hij hik hjk _
  have hind : ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
  have hpositive (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < Q (c r) := by
    obtain ⟨j, k, hij, hik, hjk⟩ := hind (g.active e)
    change 0 < (Q ∘ c) r
    rw [hQproduct j k hij hik hjk]
    exact mul_pos_of_neg_of_neg (g.edge_other_negative e r hr j hij.symm)
      (g.edge_other_negative e r hr k hik.symm)
  have hcoord (L : (ℝ × ℝ) →L[ℝ] ℝ) (x y : ℝ) :
      L (x, y) = x * L (1, 0) + y * L (0, 1) := by
    have hxy : (x, y) = x • (1, 0) + y • (0, 1) := by ext <;> simp
    rw [hxy, map_add, map_smul, map_smul]
    rfl
  have hend (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1) (v : Edge s)
      (hv : g.edge e b = g.vertex v) : Q (c b) = 0 ∧ deriv (Q ∘ c) b ≠ 0 := by
    obtain ⟨chart⟩ := g.corner_chart v
    let x := g.edge e b
    let i := g.active e
    have hi : ChebyshevGeometry.factor s i x = 0 := g.edge_factor_zero e b hb
    have hlabels : i = chart.first ∨ i = chart.second := by
      by_contra! hn
      have hneg := chart.other_negative i hn.1 hn.2
      rw [← hv] at hneg
      exact (ne_of_lt hneg) hi
    have hother : ∃ j : Fin 3, i ≠ j ∧ ChebyshevGeometry.factor s j x = 0 ∧
        ((ChebyshevGeometry.gradient s i x).1 * (ChebyshevGeometry.gradient s j x).2 -
          (ChebyshevGeometry.gradient s i x).2 * (ChebyshevGeometry.gradient s j x).1 ≠ 0) ∧
        (∀ k, k ≠ i → k ≠ j → ChebyshevGeometry.factor s k x < 0) := by
      rcases hlabels with h | h
      · refine ⟨chart.second, h ▸ chart.distinct, ?_, ?_, ?_⟩
        · simpa only [x, hv] using chart.second_zero
        · simpa only [x, hv, h] using chart.transverse
        · intro k hki hkj
          simpa only [x, hv] using chart.other_negative k (h ▸ hki) hkj
      · refine ⟨chart.first, h ▸ chart.distinct.symm, ?_, ?_, ?_⟩
        · simpa only [x, hv] using chart.first_zero
        · intro he
          apply chart.transverse
          dsimp only [x] at he
          rw [hv, h] at he
          nlinarith
        · intro k hki hkj
          simpa only [x, hv] using chart.other_negative k hkj (h ▸ hki)
    obtain ⟨j, hij, hj, htrans, hneg⟩ := hother
    have hthird : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by decide
    obtain ⟨k, hik, hjk⟩ := hthird i j hij
    have hk : ChebyshevGeometry.factor s k x ≠ 0 := (hneg k hik.symm hjk.symm).ne
    obtain ⟨a, ha, ht⟩ := g.edge_oriented e b hb
    have hder (l : Fin 3) : HasDerivAt (fun r ↦ ChebyshevGeometry.factor s l (g.edge e r))
        (fderiv ℝ (ChebyshevGeometry.factor s l) x (deriv (g.edge e) b)) b :=
      (hfactor l x).hasFDerivAt.comp_hasDerivAt b
        ((g.edge_smooth e b hb).differentiableAt (by simp)).hasDerivAt
    have hd : fderiv ℝ (ChebyshevGeometry.factor s j) x (deriv (g.edge e) b) ≠ 0 := by
      rw [ht, map_smul]
      rw [ChebyshevData.J, hcoord]
      change a * (-(ChebyshevGeometry.gradient s i x).2 *
          (ChebyshevGeometry.gradient s j x).1 +
        (ChebyshevGeometry.gradient s i x).1 * (ChebyshevGeometry.gradient s j x).2) ≠ 0
      apply mul_ne_zero ha.ne'
      convert htrans using 1
      ring
    have hprod := (hder j).mul (hder k)
    simp only [Pi.mul_def] at hprod
    rw [← hQproduct j k hij hik hjk] at hprod
    have hval : Q (c b) = 0 := by
      change (Q ∘ c) b = 0
      rw [hQproduct j k hij hik hjk]
      change ChebyshevGeometry.factor s j x * ChebyshevGeometry.factor s k x = 0
      rw [hj, zero_mul]
    refine ⟨hval, ?_⟩
    rw [hprod.deriv]
    simpa only [show ChebyshevGeometry.factor s j (g.edge e b) = 0 from hj,
      zero_mul, add_zero] using mul_ne_zero hd hk
  have h0 := hend 0 (by constructor <;> norm_num) e (g.edge_start e)
  have h1 := hend 1 (by constructor <;> norm_num) (ChebyshevGeometry.next e) (g.edge_finish e)
  refine ⟨⟨hclosed, hpositive, h0.1, h0.2, h1.1, h1.2⟩, ?_, ?_⟩
  · intro cbar hdiff heq
    have hd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
        deriv (Q ∘ cbar) r = deriv (Q ∘ c) r := by
      have hu := uniqueDiffOn_Icc zero_lt_one r hr
      have hq := (hpoly (PerturbationFamily.complementProduct p (p.component e))).differentiable
        (by simp)
      rw [← ((hq _).comp r (hdiff r hr)).derivWithin hu,
        ← ((hq _).comp r ((hcs r hr).differentiableAt (by simp))).derivWithin hu]
      exact derivWithin_congr (fun t ht ↦ congrArg Q (heq ht)) (congrArg Q (heq hr))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      rw [heq hr]
      exact hclosed r hr
    · intro r hr
      rw [heq (Ioo_subset_Icc_self hr)]
      exact hpositive r hr
    · rw [heq (by constructor <;> norm_num)]
      exact h0.1
    · rw [hd 0 (by constructor <;> norm_num)]
      exact h0.2
    · rw [heq (by constructor <;> norm_num)]
      exact h1.1
    · rw [hd 1 (by constructor <;> norm_num)]
      exact h1.2
  · intro cbar A _ _ hcbar
    exact (hpoly _).comp_contDiffOn hcbar

end Hilbert16.HostSourceFamily
