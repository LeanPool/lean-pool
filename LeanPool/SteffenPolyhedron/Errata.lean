/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
/- Copied from https://github.com/google-deepmind/formal-papers-2025,
commit 2b76adaaed316373e74e4d8467083fc1f8d8b6c7:
  `arxiv/2508.02392/Papers/arxiv_2508_02392/Errata.lean`.
Modified for Lean Pool: module paths and the namespace `SteffenPolyhedron`. -/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Victor Alexandrov and Evgenii Volokitin, "Steffen's flexible polyhedron is embedded. A proof via
symbolic computations", arXiv:2508.02392 (v1; also J. Geom. Graph. 29, No. 1, 79-88, 2025),
https://arxiv.org/abs/2508.02392v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import LeanPool.SteffenPolyhedron.FlexEmbeddedness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Verified Source Discrepancies and Sharp Repairs (`arXiv:2508.02392v1`)

Formal counterexamples and sharp repairs for three mathematical discrepancies identified in
`av_steffen.tex` (`arXiv:2508.02392v1`):

1. **Section 2 ray orientation for $v_9$** (`av_steffen.tex`, lines 200–205 vs. equation (1) at
   line 239 and Section 4, line 925): the prose defines $S_0$ so that $v_9$ lies on the ray from
   the midpoint of $\{v_3, v_4\}$ through the midpoint of $\{v_1, v_2\}$ (the positive $z$-semiaxis
   in the coordinate frame of lines 207–215), whereas equation (1) places
   $v_9 = (0, 0, -3\sqrt{31}/2)$ on the opposite ray (the negative $z$-semiaxis).
2. **Lemma 1 proof endpoint selection** (`av_steffen.tex`, lines 563–567): in the interior-interior
   branch ($\dim \widetilde{\sigma}_1 = \dim \widetilde{\sigma}_2 = 2$) with maximal intersection
   segment endpoint $v \in \partial f(\widetilde{\sigma}_1) \setminus f(\widetilde{\sigma}_{12})$,
   the compiled proof sets $u_1 = (f\vert_{\sigma_1})^{-1}(v)$ and $u_2 = \widetilde{u}_2$, which
   fails $f(u_1) = f(u_2)$ because $f(\widetilde{u}_2)$ is interior to $f(\widetilde{\sigma}_1)$
   whereas $v$ is on the boundary. The repair is $u_2 = (f\vert_{\widetilde{\sigma}_2})^{-1}(v)$.
3. **Section 5 displacement bound for $v_9(t)$** (`av_steffen.tex`, lines 1090–1097): for
   $t \in [-\arcsin(9/40), \arcsin(9/40)]$ on the circle $\gamma$ of radius $3\sqrt{31}/2$, the
   one-sided chordal displacement $\|v_9(t) - v_9(0)\| \approx 1.89128$, the two-sided chordal
   span $\|v_9(t) - v_9(-t)\| = 27\sqrt{31}/40 \approx 3.75824$, and the two-sided arc length
   $3\sqrt{31}\arcsin(9/40) \approx 3.79070$ are all strictly smaller than the stated bound
   $9\sqrt{2621}/100 \approx 4.60761$.

## Main declarations

- `SteffenPolyhedron.erratum1_steffenVertex_eight_notMem_posZRay`,
  `SteffenPolyhedron.erratum1_repair_steffenVertex_eight_mem_negZRay`:
  counterexample and sharp ray characterization for $v_9$.
- `SteffenPolyhedron.erratum2_lemma1_proof_counterexample`,
  `SteffenPolyhedron.erratum2_lemma1_proof_repair`:
  counterexample and corrected choice $u_2 = (f\vert_{\widetilde{\sigma}_2})^{-1}(v)$ for the
  Lemma 1 proof.
- `SteffenPolyhedron.erratum3_chord_disp_lt_claimed`,
  `SteffenPolyhedron.erratum3_two_sided_span_lt_claimed`,
  `SteffenPolyhedron.erratum3_repair_exact_chord_and_span`:
  along the verified sweep, the displacement of $v_9$ is smaller than the stated
  $9\sqrt{2621}/100$; exact formulas for the chord and the span.

## Source correspondence

- `av_steffen.tex` (`arXiv:2508.02392v1`):
  - Lines 200–215, 235–240, 921–926: `erratum1_*`.
  - Lines 542–568: `erratum2_*`.
  - Lines 1080–1098: `erratum3_*`.

## Formalization Notes

All items formalized in this file are documented in `README.md#formalization-notes`.
-/

namespace SteffenPolyhedron

public section

/-! ### Erratum 1: Section 2 Ray Orientation for $v_9$ -/

/-- **Erratum 1 Counterexample** (`av_steffen.tex`, lines 200–205 vs. line 239): in the coordinate
system with origin at the midpoint of $\{v_3, v_4\}$ and positive $z$-semiaxis passing through
the midpoint $(0, 0, \sqrt{166}/2)$ of $\{v_1, v_2\}$, the vertex $v_9 = (0, 0, -3\sqrt{31}/2)$
has negative $z$-coordinate and therefore does not lie on the positive $z$-ray. -/
theorem erratum1_steffenVertex_eight_notMem_posZRay :
    let mid34 : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • (steffenVertex 2 + steffenVertex 3)
    let mid12 : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • (steffenVertex 0 + steffenVertex 1)
    ¬ ∃ r : ℝ, 0 < r ∧ steffenVertex 8 = mid34 + r • (mid12 - mid34) := by
  intro mid34 mid12
  rintro ⟨r, hr, heq⟩
  have hz := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) heq
  simp only [mid34, mid12, steffenVertex_zero, steffenVertex_one, steffenVertex_two,
    steffenVertex_three, steffenVertex_eight, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, Matrix.cons_val, WithLp.ofLp_toLp] at hz
  have hs31 : 0 < Real.sqrt 31 := by positivity
  have hs166 : 0 < Real.sqrt 166 := by positivity
  nlinarith

/-- **Erratum 1 Sharp Repair**: $v_9$ lies on the negative $z$-semiaxis, i.e., the ray emanating
from the midpoint of $\{v_3, v_4\}$ in the direction opposite to the midpoint of $\{v_1, v_2\}$. -/
theorem erratum1_repair_steffenVertex_eight_mem_negZRay :
    let mid34 : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • (steffenVertex 2 + steffenVertex 3)
    let mid12 : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • (steffenVertex 0 + steffenVertex 1)
    ∃ r : ℝ, 0 < r ∧ steffenVertex 8 = mid34 - r • (mid12 - mid34) := by
  intro mid34 mid12
  refine ⟨3 * Real.sqrt 31 / Real.sqrt 166, by positivity, ?_⟩
  ext k
  fin_cases k <;>
    simp only [mid34, mid12, steffenVertex_zero, steffenVertex_one, steffenVertex_two,
      steffenVertex_three, steffenVertex_eight, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      WithLp.ofLp_toLp, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · ring
  · ring
  · have hs166 : Real.sqrt 166 ≠ 0 := by positivity
    field_simp [hs166]
    ring

/-! ### Erratum 2: Lemma 1 Proof Endpoint Choice -/

/-- **Erratum 2 Counterexample** (`av_steffen.tex`, lines 563–567): for two intersecting triangles
$T_1 = \mathrm{conv}\{(-1, 0, 0), (1, 0, 0), (0, 2, 0)\}$ and
$T_2 = \mathrm{conv}\{(0, 1, -1), (0, 1, 1), (0, -1, 0)\}$ meeting along the segment
$\tau = \{0\} \times [0, 1] \times \{0\}$, the interior collision point $p_0 = (0, 1/2, 0)$ lies
in the interior of both $T_1$ and $T_2$, while the maximal segment endpoint $v = (0, 0, 0)$ lies
on $\partial T_1$ (the edge between $(-1, 0, 0)$ and $(1, 0, 0)$) and in the interior of $T_2$.
Choosing $u_2 = \widetilde{u}_2$ (corresponding to $p_0$) fails $v = f(\widetilde{u}_2)$. -/
theorem erratum2_lemma1_proof_counterexample :
    let a₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 0]
    let b₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let c₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 2, 0]
    let a₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, -1]
    let b₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 1]
    let c₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -1, 0]
    let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1 / 2, 0]
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
    (p₀ = (3 / 8 : ℝ) • a₁ + (3 / 8 : ℝ) • b₁ + (1 / 4 : ℝ) • c₁) ∧
    (p₀ = (3 / 8 : ℝ) • a₂ + (3 / 8 : ℝ) • b₂ + (1 / 4 : ℝ) • c₂) ∧
    (v = (1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • b₁) ∧
    (v = (1 / 4 : ℝ) • a₂ + (1 / 4 : ℝ) • b₂ + (1 / 2 : ℝ) • c₂) ∧
    v ≠ p₀ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext k; fin_cases k <;> simp; norm_num
  · ext k; fin_cases k <;> simp; norm_num
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp; norm_num
  · intro h
    have hy := congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) h
    simp at hy

/-- **Erratum 2 Sharp Repair**: if $f : |K| \to \mathbb{R}^3$ is a polyhedron, $\sigma_1,
\widetilde{\sigma}_2 \in K$ satisfy $\neg (\sigma_1 \subseteq \widetilde{\sigma}_2)$, and
$v \in f(\Delta_{\sigma_1}) \cap f(\Delta_{\widetilde{\sigma}_2})$ is realized by a point
$u_1 \in \Delta_{\sigma_1}$ with full support `u₁.1.support = σ₁`, then choosing
$u_2 \in \Delta_{\widetilde{\sigma}_2}$ with $f(u_2) = v$ (the preimage
$(f\vert_{\widetilde{\sigma}_2})^{-1}(v)$) yields $u_1 \neq u_2$ and $f(u_1) = f(u_2)$. -/
theorem erratum2_lemma1_proof_repair {ι : Type*} (K : AbstractSimplicialComplex ι)
    {f : K.Realization → EuclideanSpace ℝ (Fin 3)}
    {σ₁ σ₂ : Finset ι} (hne_σ : ¬ (σ₁ ⊆ σ₂))
    {v : EuclideanSpace ℝ (Fin 3)}
    (hv₁ : ∃ u₁ ∈ K.simplexSet σ₁, u₁.1.support = σ₁ ∧ f u₁ = v)
    (hv₂ : v ∈ f '' K.simplexSet σ₂) :
    ∃ u₁ ∈ K.simplexSet σ₁, ∃ u₂ ∈ K.simplexSet σ₂, u₁ ≠ u₂ ∧ f u₁ = f u₂ := by
  obtain ⟨u₁, hu₁, hsupp₁, hfu₁⟩ := hv₁
  obtain ⟨u₂, hu₂, hfu₂⟩ := hv₂
  refine ⟨u₁, hu₁, u₂, hu₂, fun heq ↦ ?_, hfu₁.trans hfu₂.symm⟩
  subst heq
  rw [K.mem_simplexSet_iff, Finset.coe_subset, hsupp₁] at hu₂
  exact hne_σ hu₂

/-! ### Erratum 3: Section 5 Displacement Bound for $v_9(t)$ -/

private lemma sqrt_31_errata_bounds :
    (5567 / 1000 : ℝ) ≤ Real.sqrt 31 ∧ Real.sqrt 31 ≤ 5568 / 1000 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5567 / 1000)]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5568 / 1000)]
    exact Real.sqrt_le_sqrt (by norm_num)

private lemma sqrt_2621_lower_bound :
    (5119 / 100 : ℝ) ≤ Real.sqrt 2621 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5119 / 100)]
  exact Real.sqrt_le_sqrt (by norm_num)

/-- **Erratum 3 Exact Formulas**: at $t = \arcsin(9/40)$, the squared one-sided chordal
displacement of $v_9(t)$ from $v_9(0)$ equals $279/2 - (48825/2000)\sqrt{31}$, and the two-sided
chordal span $\|v_9(t) - v_9(-t)\|$ equals $27\sqrt{31}/40$. -/
theorem erratum3_repair_exact_chord_and_span :
    let t := Real.arcsin (9 / 40)
    dist (steffenFlexVertex t 8) (steffenVertex 8) ^ 2 =
      279 / 2 - (48825 / 2000) * Real.sqrt 31 ∧
    dist (steffenFlexVertex t 8) (steffenFlexVertex (-t) 8) =
      27 * Real.sqrt 31 / 40 := by
  intro t
  have hsin : Real.sin t = 9 / 40 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hcos : Real.cos t = 7 * Real.sqrt 31 / 40 := by
    rw [Real.cos_arcsin]
    have h1 : (1 : ℝ) - (9 / 40) ^ 2 = (7 / 40) ^ 2 * 31 := by norm_num
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hsq31 : Real.sqrt 31 ^ 2 = 31 := Real.sq_sqrt (by norm_num)
  constructor
  · rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [steffenFlexVertex_def, steffenVertex_eight, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_toLp, Real.dist_eq, sq_abs, hsin, hcos]
    have hpow3 : Real.sqrt 31 ^ 3 = 31 * Real.sqrt 31 := by rw [pow_succ', hsq31, mul_comm]
    have hpow4 : Real.sqrt 31 ^ 4 = 961 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq31]; norm_num
    ring_nf
    rw [hsq31, hpow3, hpow4]
    ring
  · have hsq : dist (steffenFlexVertex t 8) (steffenFlexVertex (-t) 8) ^ 2 =
        (27 * Real.sqrt 31 / 40) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
      simp only [steffenFlexVertex_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, WithLp.ofLp_toLp, Real.dist_eq, sq_abs, Real.sin_neg, Real.cos_neg,
        hsin, hcos]
      ring
    have hd_nn : 0 ≤ dist (steffenFlexVertex t 8) (steffenFlexVertex (-t) 8) := dist_nonneg
    have hr_nn : 0 ≤ 27 * Real.sqrt 31 / 40 := by positivity
    nlinarith

/-- **Erratum 3 Counterexample (One-Sided Displacement)** (`av_steffen.tex`, lines 1090–1097):
for $t = \arcsin(9/40)$, $\|v_9(t) - v_9(0)\| < 19/10 < 46/10 < 9\sqrt{2621}/100$. -/
theorem erratum3_chord_disp_lt_claimed :
    dist (steffenFlexVertex (Real.arcsin (9 / 40)) 8) (steffenVertex 8) <
      9 * Real.sqrt 2621 / 100 := by
  have hsq := erratum3_repair_exact_chord_and_span.1
  obtain ⟨s31_l, _⟩ := sqrt_31_errata_bounds
  have hs2621 := sqrt_2621_lower_bound
  have hlt1 : dist (steffenFlexVertex (Real.arcsin (9 / 40)) 8) (steffenVertex 8) ^ 2 <
      (19 / 10 : ℝ) ^ 2 := by
    rw [hsq]; linarith
  have hd_nn : 0 ≤ dist (steffenFlexVertex (Real.arcsin (9 / 40)) 8) (steffenVertex 8) :=
    dist_nonneg
  have hlt2 : dist (steffenFlexVertex (Real.arcsin (9 / 40)) 8) (steffenVertex 8) < 19 / 10 := by
    nlinarith
  linarith

/-- **Erratum 3 Counterexample (Two-Sided Chordal Span and Arc Length)**: even across the entire
symmetric range $[-\arcsin(9/40), \arcsin(9/40)]$, both the two-sided chordal span
$\|v_9(t) - v_9(-t)\|$ and the two-sided circular arc length $3\sqrt{31}\arcsin(9/40)$ are
strictly less than $9\sqrt{2621}/100$. -/
theorem erratum3_two_sided_span_lt_claimed :
    let t := Real.arcsin (9 / 40)
    dist (steffenFlexVertex t 8) (steffenFlexVertex (-t) 8) < 9 * Real.sqrt 2621 / 100 ∧
      2 * (3 * Real.sqrt 31 / 2) * t < 9 * Real.sqrt 2621 / 100 := by
  intro t
  have hspan := erratum3_repair_exact_chord_and_span.2
  obtain ⟨_, s31_u⟩ := sqrt_31_errata_bounds
  have hs2621 := sqrt_2621_lower_bound
  have ht_lt : t < 227 / 1000 := by
    rw [Real.arcsin_lt_iff_lt_sin (by norm_num) ⟨by linarith [Real.two_le_pi],
      by linarith [Real.two_le_pi]⟩]
    have h1 := Real.sin_gt_sub_cube (x := 227 / 1000) (by norm_num)
    linarith
  have ht_nn : 0 ≤ t := Real.arcsin_nonneg.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [hspan]; linarith
  · nlinarith

end

end SteffenPolyhedron
