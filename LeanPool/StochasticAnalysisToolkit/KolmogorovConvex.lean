/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.KolmogorovMultivariate
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.MeasureTheory.Integral.Marginal

/-!
# Multivariate Kolmogorov distance on convex sets, product targets

`KolmogorovMultivariate` reduces the bound
`|ν(K) - μ(K)| ≤ 2 √(L δ)` to the boundary-layer estimate `μ(boundaryLayer ε K) ≤ L ε`. This
file proves that estimate for every convex `K ⊆ ι → ℝ` (sup metric) when `μ = ⊗ m i` is a product
of probability measures on `ℝ` with densities bounded by `C`, with `L = 4 d² C`, `d = card ι`.

## Proof

Let `A = K^ε`, which is open and convex, and `τ = 2 d ε`.

1. *Separation* (`exists_mem_axisExit_of_mem_boundaryLayer`). If `x` lies within `ε` of `K` and
   of `Kᶜ`, there is `z' ∉ closure K` within `ε` of `x` (since `interior (closure K) ⊆ K` for
   convex `K` in finite dimension, `Convex.interior_closure_subset`), and Hahn–Banach gives a
   linear `f = Σ a_j x_j` with `f < u` on `K` and `f z' > u`. With `|a_i|` the largest
   coefficient and `D = d |a_i|`, `|f v| ≤ D ‖v‖`, so `f < u + D ε` on `A` while
   `f x > u - D ε`; a step of length `τ` along `± e_i` raises `f` by `2 D ε` and leaves `A`.
2. *Lines* (`volume_axisExit_line_le`). Every line parallel to `e_i` meets `A` in an interval, so
   it meets the set `axisExit A i τ` of points of `A` that leave `A` after a step `± τ e_i` in a
   set of length at most `2 τ`.
3. *Fubini* (`measure_pi_le_of_forall_line`), through `MeasureTheory.lmarginal`: integrating the
   `i`-th coordinate first, `μ(axisExit A i τ) ≤ 2 C τ`.
4. *Union bound* over the `d` axes: `μ(boundaryLayer ε K) ≤ d · 2 C τ = 4 d² C ε`.

## Main results

* `measureReal_boundaryLayer_convex_pi_le`: `μ(boundaryLayer ε K) ≤ 4 d² C ε` for convex `K`.
* `abs_measureReal_convex_pi_sub_le`: for every measurable convex `K`,
  `|ν(K) - μ(K)| ≤ 4 d √(C δ)`, where `δ` bounds `|∫ h dν - ∫ h dμ|` over the `1`-Lipschitz `h`.
* `abs_measureReal_convex_sub_stdGaussian_le`: for the standard Gaussian target (`C = 1 / 2`),
  `|ν(K) - γ(K)| ≤ 2 d √(2 δ)`.

The constant `4 d²` is far from the best known order. For the standard Gaussian, Ball (1993)
bounds the Gaussian surface area of convex sets by `O(d^{1/4})`, and Bentkus (2003) gives
`γ((∂K)^ε) ≤ c d^{1/4} ε` for the Euclidean boundary layer, with an absolute constant `c`.
For the sup metric used here, the inclusion into the Euclidean layer of radius `√d ε`
gives an `O(d^{3/4} ε)` boundary-layer bound from those results.

## References

* K. Ball, *The reverse isoperimetric problem for Gaussian measure*, Discrete Comput. Geom. 10
  (1993) 411–420, doi:10.1007/BF02573986.
* V. Bentkus, *On the dependence of the Berry–Esseen bound on dimension*, J. Statist. Plann.
  Inference 113 (2003) 385–402, doi:10.1016/S0378-3758(02)00094-0.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Metric Function

noncomputable section

namespace MeasureTheory

/-- An order-connected `I ⊆ ℝ`: the points `t ∈ I` with `t + σ ∉ I` lie within `|σ|` of each
other, so they form a set of length at most `|σ|`. -/
theorem volume_setOf_mem_add_notMem_le {I : Set ℝ} (hI : I.OrdConnected) (σ : ℝ) :
    volume {t | t ∈ I ∧ t + σ ∉ I} ≤ ENNReal.ofReal |σ| := by
  have key : ∀ s ∈ {t | t ∈ I ∧ t + σ ∉ I}, ∀ t ∈ {t | t ∈ I ∧ t + σ ∉ I}, s ≤ t →
      t - s ≤ |σ| := by
    rintro s ⟨hs, hs'⟩ t ⟨ht, ht'⟩ hst
    by_contra h
    push Not at h
    rcases le_or_gt 0 σ with hσ | hσ
    · rw [abs_of_nonneg hσ] at h
      exact hs' (hI.out hs ht ⟨by linarith, by linarith⟩)
    · rw [abs_of_neg hσ] at h
      exact ht' (hI.out hs ht ⟨by linarith, by linarith⟩)
  refine (Real.volume_le_diam _).trans (ediam_le fun s hs t ht => ?_)
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total s t with hst | hst
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact key s hs t ht hst
  · rw [abs_of_nonneg (by linarith)]
    exact key t ht s hs hst

section Interior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, the interior of the closure of a convex set `K`
lies in `K`. -/
theorem _root_.Convex.interior_closure_subset {K : Set E} (hK : Convex ℝ K) :
    interior (closure K) ⊆ K := by
  rcases (interior K).eq_empty_or_nonempty with h | h
  · intro p hp
    exfalso
    have h1 : affineSpan ℝ (closure K) = ⊤ :=
      hK.closure.interior_nonempty_iff_affineSpan_eq_top.1 ⟨p, hp⟩
    have h2 : closure K ⊆ (affineSpan ℝ K : Set E) :=
      closure_minimal (subset_affineSpan ℝ K) (AffineSubspace.isClosed_of_finiteDimensional _)
    have h3 : affineSpan ℝ K = ⊤ := by
      rw [eq_top_iff, ← h1]
      exact affineSpan_le.2 h2
    rw [← hK.interior_nonempty_iff_affineSpan_eq_top, h] at h3
    exact not_nonempty_empty h3
  · rw [hK.interior_closure_eq_interior_of_nonempty_interior h]
    exact interior_subset

end Interior

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Fubini step.** If every `m i` has a density bounded by `C` and every line parallel to the
`i`-th axis meets `U` in a set of length at most `r`, then `(⊗ m)(U) ≤ C r`. -/
theorem measure_pi_le_of_forall_line {m : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (m i)]
    {C : ℝ} (hm : ∀ i, m i ≤ ENNReal.ofReal C • volume) (i : ι) {U : Set (ι → ℝ)}
    (hU : MeasurableSet U) {r : ENNReal} (hline : ∀ x, volume {t | update x i t ∈ U} ≤ r) :
    Measure.pi m U ≤ ENNReal.ofReal C * r := by
  rw [← lintegral_indicator_one hU]
  calc ∫⁻ x, U.indicator 1 x ∂Measure.pi m ≤ ∫⁻ _x, ENNReal.ofReal C * r ∂Measure.pi m := by
        refine lintegral_le_of_lmarginal_le {i} (measurable_one.indicator hU) measurable_const ?_
        rw [lmarginal_singleton, lmarginal_singleton]
        intro x
        have hS : MeasurableSet {t | update x i t ∈ U} := measurable_update x hU
        have e : (fun t => U.indicator (1 : (ι → ℝ) → ENNReal) (update x i t)) =
            {t | update x i t ∈ U}.indicator 1 := by
          ext t
          by_cases h : update x i t ∈ U <;> simp [h]
        simp only [lintegral_const, measure_univ, mul_one]
        rw [e, lintegral_indicator_one hS]
        calc m i {t | update x i t ∈ U} ≤ (ENNReal.ofReal C • volume) {t | update x i t ∈ U} :=
              Measure.le_iff'.1 (hm i) _
          _ ≤ ENNReal.ofReal C * r := by
              rw [smul_apply, smul_eq_mul]
              exact mul_le_mul_right (hline x) _
    _ = ENNReal.ofReal C * r := by simp

/-- The points of `A` from which a step of length `τ` along the `i`-th axis, in one direction or
the other, leaves `A`. -/
def axisExit (A : Set (ι → ℝ)) (i : ι) (τ : ℝ) : Set (ι → ℝ) :=
  {x | x ∈ A ∧ (x + Pi.single i τ ∉ A ∨ x - Pi.single i τ ∉ A)}

omit [Fintype ι] in
theorem measurableSet_axisExit {A : Set (ι → ℝ)} (hA : MeasurableSet A) (i : ι) (τ : ℝ) :
    MeasurableSet (axisExit A i τ) :=
  hA.inter (((measurable_id.add_const _) hA.compl).union ((measurable_id.sub_const _) hA.compl))

omit [Fintype ι] in
theorem update_add_single (x : ι → ℝ) (i : ι) (t τ : ℝ) :
    update x i t + Pi.single i τ = update x i (t + τ) := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

omit [Fintype ι] in
theorem update_sub_single (x : ι → ℝ) (i : ι) (t τ : ℝ) :
    update x i t - Pi.single i τ = update x i (t + -τ) := by
  ext j
  by_cases h : j = i
  · subst h; simp [sub_eq_add_neg]
  · simp [h]

omit [Fintype ι] in
/-- On a convex `A`, every line parallel to an axis meets `axisExit A i τ` in a set of length at
most `2 τ`. -/
theorem volume_axisExit_line_le {A : Set (ι → ℝ)} (hA : Convex ℝ A) (i : ι) {τ : ℝ}
    (hτ : 0 ≤ τ) (x : ι → ℝ) :
    volume {t | update x i t ∈ axisExit A i τ} ≤ ENNReal.ofReal (2 * τ) := by
  set I := {t | update x i t ∈ A}
  have hline : (fun t : ℝ => update x i t) =
      AffineMap.lineMap (k := ℝ) (update x i 0) (update x i 1) := by
    ext t j
    rw [AffineMap.lineMap_apply_module]
    by_cases h : j = i
    · subst h; simp
    · simp [h]; ring
  have hI : I.OrdConnected := by
    refine Convex.ordConnected ?_
    have : I = AffineMap.lineMap (k := ℝ) (update x i 0) (update x i 1) ⁻¹' A := by
      rw [← hline]; rfl
    rw [this]
    exact hA.affine_preimage _
  have hsub : {t | update x i t ∈ axisExit A i τ} ⊆
      {t | t ∈ I ∧ t + τ ∉ I} ∪ {t | t ∈ I ∧ t + -τ ∉ I} := by
    rintro t ⟨ht, h | h⟩
    · left
      exact ⟨ht, by rwa [update_add_single] at h⟩
    · right
      exact ⟨ht, by rwa [update_sub_single] at h⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (volume_setOf_mem_add_notMem_le hI τ)
    (volume_setOf_mem_add_notMem_le hI (-τ))).trans ?_
  rw [abs_neg, abs_of_nonneg hτ, ← ENNReal.ofReal_add hτ hτ]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Product measures.** If every `m i` has a density bounded by `C` and `A` is convex and
measurable, then `(⊗ m)(axisExit A i τ) ≤ 2 C τ`. -/
theorem measureReal_axisExit_le {m : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (m i)] {C : ℝ}
    (hC : 0 ≤ C) (hm : ∀ i, m i ≤ ENNReal.ofReal C • volume) {A : Set (ι → ℝ)}
    (hA : Convex ℝ A) (hAm : MeasurableSet A) (i : ι) {τ : ℝ} (hτ : 0 ≤ τ) :
    (Measure.pi m).real (axisExit A i τ) ≤ C * (2 * τ) := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_mul hC]
  exact measure_pi_le_of_forall_line hm i (measurableSet_axisExit hAm i τ)
    (volume_axisExit_line_le hA i hτ)

/-- **Separation step.** Let `K ⊆ ι → ℝ` be convex (sup metric) and `x` a point of its
`ε`-boundary layer. Some step of length `2 (card ι) ε` along an axis leaves `x` out of the
`ε`-thickening of `K`. The proof separates from `K` a point `z'` outside `closure K` at distance
`< ε` from `x` by a linear functional `f`, and takes the axis on which `|f|` has its largest
coefficient. -/
theorem exists_mem_axisExit_of_mem_boundaryLayer {K : Set (ι → ℝ)} (hK : Convex ℝ K) {ε : ℝ}
    {x : ι → ℝ} (hx : x ∈ boundaryLayer ε K) :
    ∃ i, x ∈ axisExit (thickening ε K) i (2 * Fintype.card ι * ε) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨y, hy, -⟩ := mem_thickening_iff.1 hx1
  obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hx2
  have hz1 : z ∈ closure (closure K)ᶜ := by
    rw [closure_compl]
    exact fun h => hz (hK.interior_closure_subset h)
  obtain ⟨z', hz', hzz'⟩ := Metric.mem_closure_iff.1 hz1 (ε - dist x z) (by linarith)
  have hxz' : dist x z' < ε := by linarith [dist_triangle x z z']
  obtain ⟨f, u, hfK, hfz⟩ := geometric_hahn_banach_closed_point hK.closure isClosed_closure hz'
  have hfy : f y < u := hfK y (subset_closure hy)
  have : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have e : y = z' := Subsingleton.elim y z'
    rw [e] at hfy
    linarith
  set a : ι → ℝ := fun j => f (fun k => if j = k then 1 else 0) with ha
  have hf : ∀ v, f v = ∑ j, v j * a j := fun v => by
    simpa [smul_eq_mul] using LinearMap.pi_apply_eq_sum_univ (f : (ι → ℝ) →ₗ[ℝ] ℝ) v
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => |a j|
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  set D : ℝ := d * |a i| with hDdef
  have hbound : ∀ v, |f v| ≤ D * ‖v‖ := fun v => by
    rw [hf]
    calc |∑ j, v j * a j| ≤ ∑ j, |v j * a j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : ι, ‖v‖ * |a i| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, ← Real.norm_eq_abs]
          exact mul_le_mul (norm_le_pi_norm v j) (hi j) (abs_nonneg _) (norm_nonneg _)
      _ = D * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hDdef, hd]
          ring
  have hD : 0 < D := by
    by_contra hD
    push Not at hD
    have h0 : ∀ v, f v = 0 := fun v =>
      abs_nonpos_iff.1 ((hbound v).trans (mul_nonpos_of_nonpos_of_nonneg hD (norm_nonneg v)))
    linarith [h0 y, h0 z']
  have hA : ∀ w ∈ thickening ε K, f w < u + D * ε := fun w hw => by
    obtain ⟨k, hk, hwk⟩ := mem_thickening_iff.1 hw
    have h1 := (le_abs_self _).trans (hbound (w - k))
    rw [map_sub, ← dist_eq_norm] at h1
    have h2 : D * dist w k < D * ε := mul_lt_mul_of_pos_left hwk hD
    linarith [hfK k (subset_closure hk)]
  have hfx : u - D * ε < f x := by
    have h1 := neg_abs_le (f (x - z'))
    have h2 := hbound (x - z')
    rw [map_sub] at h1 h2
    rw [← dist_eq_norm] at h2
    have h3 : D * dist x z' < D * ε := mul_lt_mul_of_pos_left hxz' hD
    linarith
  have hsingle : ∀ t, f (Pi.single i t) = t * a i := fun t => by
    rw [hf]
    simp [Pi.single_apply]
  refine ⟨i, hx1, ?_⟩
  rcases le_or_gt 0 (a i) with hai | hai
  · left
    intro hmem
    have h1 := hA _ hmem
    rw [map_add, hsingle] at h1
    have e : 2 * d * ε * a i = 2 * (D * ε) := by
      rw [hDdef, abs_of_nonneg hai]
      ring
    linarith
  · right
    intro hmem
    have h1 := hA _ hmem
    rw [map_sub, hsingle] at h1
    have e : 2 * d * ε * a i = -(2 * (D * ε)) := by
      rw [hDdef, abs_of_neg hai]
      ring
    linarith

end Product

section Main

variable {ι : Type*} [Fintype ι]

/-- In `ι → ℝ` with the sup metric, the `ε`-boundary layer of a convex set is covered by the
sets `axisExit (thickening ε K) i (2 (card ι) ε)`. -/
theorem boundaryLayer_subset_iUnion_axisExit [DecidableEq ι] {K : Set (ι → ℝ)}
    (hK : Convex ℝ K) (ε : ℝ) :
    boundaryLayer ε K ⊆ ⋃ i, axisExit (thickening ε K) i (2 * Fintype.card ι * ε) :=
  fun _ hx => mem_iUnion.2 (exists_mem_axisExit_of_mem_boundaryLayer hK hx)

/-- **Boundary layers of convex sets under product measures.** Let `μ = ⊗ m i` on `ι → ℝ`
(sup metric), where every `m i` is a probability measure with density bounded by `C`. Then every
convex `K` satisfies `μ(boundaryLayer ε K) ≤ 4 d² C ε`, with `d = card ι`. -/
theorem measureReal_boundaryLayer_convex_pi_le (m : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (m i)] {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i, m i ≤ ENNReal.ofReal C • volume) {K : Set (ι → ℝ)} (hK : Convex ℝ K) {ε : ℝ}
    (hε : 0 < ε) :
    (Measure.pi m).real (boundaryLayer ε K) ≤ 4 * Fintype.card ι ^ 2 * C * ε := by
  classical
  refine (measureReal_mono (boundaryLayer_subset_iUnion_axisExit hK ε)).trans
    ((measureReal_iUnion_fintype_le _).trans ?_)
  calc ∑ i, (Measure.pi m).real (axisExit (thickening ε K) i (2 * Fintype.card ι * ε))
      ≤ ∑ _i : ι, C * (2 * (2 * Fintype.card ι * ε)) := Finset.sum_le_sum fun i _ =>
        measureReal_axisExit_le hC hm (hK.thickening ε) isOpen_thickening.measurableSet i
          (by positivity)
    _ = 4 * Fintype.card ι ^ 2 * C * ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **Convex sets, product targets.** Let `μ = ⊗ m i` on `ι → ℝ` (sup metric), where every `m i`
is a probability measure with density bounded by `C`, and let `ν` be a probability measure with
`|∫ h dν - ∫ h dμ| ≤ δ` for every `1`-Lipschitz `h`. Then every measurable convex `K` satisfies
`|ν(K) - μ(K)| ≤ 4 d √(C δ)` (that is `2 √(4 d² C δ)`), with `d = card ι`. -/
theorem abs_measureReal_convex_pi_sub_le (m : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (m i)]
    (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν] {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hm : ∀ i, m i ≤ ENNReal.ofReal C • volume)
    (hd : ∀ h : (ι → ℝ) → ℝ, LipschitzWith 1 h →
      |∫ x, h x ∂ν - ∫ x, h x ∂(Measure.pi m)| ≤ δ)
    {K : Set (ι → ℝ)} (hK : Convex ℝ K) (hKm : MeasurableSet K) :
    |ν.real K - (Measure.pi m).real K| ≤ 4 * Fintype.card ι * √(C * δ) := by
  have h := abs_measureReal_sub_le_sqrt_of_boundaryLayer (Measure.pi m) ν hδ (by positivity) hd
    hKm fun ε hε => measureReal_boundaryLayer_convex_pi_le m hC hm hK hε
  have e : √(4 * (Fintype.card ι : ℝ) ^ 2 * C * δ) = 2 * Fintype.card ι * √(C * δ) := by
    rw [show 4 * (Fintype.card ι : ℝ) ^ 2 * C * δ = (2 * Fintype.card ι) ^ 2 * (C * δ) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [e] at h
  linarith

/-- **Convex sets, standard Gaussian target.** If `γ` is the standard Gaussian measure on
`ι → ℝ` (sup metric) and `|∫ h dν - ∫ h dγ| ≤ δ` for every `1`-Lipschitz `h`, then every
measurable convex `K` satisfies `|ν(K) - γ(K)| ≤ 2 d √(2 δ)`, with `d = card ι`. -/
theorem abs_measureReal_convex_sub_stdGaussian_le (ν : Measure (ι → ℝ))
    [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ h : (ι → ℝ) → ℝ, LipschitzWith 1 h →
      |∫ x, h x ∂ν - ∫ x, h x ∂(Measure.pi fun _ : ι => gaussianReal 0 1)| ≤ δ)
    {K : Set (ι → ℝ)} (hK : Convex ℝ K) (hKm : MeasurableSet K) :
    |ν.real K - (Measure.pi fun _ : ι => gaussianReal 0 1).real K| ≤
      2 * Fintype.card ι * √(2 * δ) := by
  have h := abs_measureReal_convex_pi_sub_le _ ν (by norm_num) hδ
    (fun _ => gaussianReal_zero_one_le) hd hK hKm
  have e : √(2 * δ) = 2 * √(1 / 2 * δ) := by
    rw [show 2 * δ = 2 ^ 2 * (1 / 2 * δ) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [e]
  linarith

end Main

end MeasureTheory
