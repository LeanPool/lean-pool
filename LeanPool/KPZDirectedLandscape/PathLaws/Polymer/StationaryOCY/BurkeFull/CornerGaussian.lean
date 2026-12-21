/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.CornerVertices
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Corner gaussian -/

@[expose] public section

/-!
# The Gaussian clause of full Burke

Z, `eq:total-derivative-zero`, `eq:horizontal-telescoping`, and
`eq:global-Gaussian-Stein`. The multilevel identity is the explicit
parallel-task dependency.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set Filter
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOCY.BF.CornerGaussian

/-- The actual spatial endpoint on a positive-level horizontal segment;
Z, `eq:upper-path-variables`. -/
noncomputable def endpoint {n : ℕ+} (x : DownRightPath n)
    (k : Fin (n.val + 1)) (hk : 0 < k.val) (u : horizontalInterval x k) : ℝ :=
  if ht : k.val = n.val then x.val ⟨n.val - 1, by have := n.pos; omega⟩ - u.val.val
  else x.val ⟨k.val, by omega⟩ + u.val.val

private theorem endpoint_le {n : ℕ+} (x : DownRightPath n)
    (k : Fin (n.val + 1)) (hk : 0 < k.val) (u : horizontalInterval x k) :
    endpoint x k hk u ≤ x.val 0 := by
  unfold endpoint
  split_ifs with ht
  · exact (sub_le_self _ u.val.property).trans (x.property (Fin.zero_le _))
  · have hkn : k.val < n.val := by omega
    have hu : u.val.val ≤ x.val ⟨k.val - 1, by omega⟩ - x.val ⟨k.val, hkn⟩ := by
      have he : horizontalInterval x k =
          {z : ℝ≥0 | z.val ≤ x.val ⟨k.val - 1, by omega⟩ - x.val ⟨k.val, hkn⟩} := by
        unfold horizontalInterval
        exact dite_eq_left ⟨hk, hkn⟩
      exact (congrArg (fun S : Set ℝ≥0 => u.val ∈ S) he).mp u.property
    have hb := x.property (Fin.zero_le ⟨k.val - 1, by omega⟩)
    linarith only [hu, hb]

/-- The positive endpoint of each upper edge and of the corner ratio;
Z, `eq:corner-vertices`. -/
noncomputable def plusVertex {n : ℕ+} (x : DownRightPath n) {p q : ℕ}
    (k : Fin p → Fin (n.val + 1)) (hk : ∀ r, 0 < (k r).val)
    (s t : (r : Fin p) → horizontalInterval x (k r)) (ℓ : Fin q → Fin n.val) :
    Fin (p + q + 1) → ℝ × Fin (n.val + 1) :=
  Fin.snoc (Fin.append
    (fun r => (endpoint x (k r) (hk r) (if (k r).val = n.val then s r else t r), k r))
    (fun r => (x.val (ℓ r), (ℓ r).succ)))
    (x.val 0, ⟨1, by have := n.pos; omega⟩)

/-- The negative endpoint of each upper edge and of the corner ratio;
Z, `eq:corner-vertices`. -/
noncomputable def minusVertex {n : ℕ+} (x : DownRightPath n) {p q : ℕ}
    (k : Fin p → Fin (n.val + 1)) (hk : ∀ r, 0 < (k r).val)
    (s t : (r : Fin p) → horizontalInterval x (k r)) (ℓ : Fin q → Fin n.val) :
    Fin (p + q + 1) → ℝ × Fin (n.val + 1) :=
  Fin.snoc (Fin.append
    (fun r => (endpoint x (k r) (hk r) (if (k r).val = n.val then t r else s r), k r))
    (fun r => (x.val (ℓ r), (ℓ r).castSucc))) (x.val 0, 0)

/-- The marked vertices, with repetitions retained, in Z,
`eq:corner-vertices`. -/
noncomputable def vertexList {n : ℕ+} (x : DownRightPath n) {p q m : ℕ}
    (k : Fin p → Fin (n.val + 1)) (hk : ∀ r, 0 < (k r).val)
    (s t : (r : Fin p) → horizontalInterval x (k r)) (ℓ : Fin q → Fin n.val)
    (a : Fin (m + 1) → ℝ) : Fin (VertexCount p q m) → ℝ × Fin (n.val + 1) :=
  Fin.append (fun i => (a i, 0))
    (Fin.append (plusVertex x k hk s t ℓ) (minusVertex x k hk s t ℓ))

private theorem upper_vertex_le {n : ℕ+} (x : DownRightPath n) {p q m : ℕ}
    (k : Fin p → Fin (n.val + 1)) (hk : ∀ r, 0 < (k r).val)
    (s t : (r : Fin p) → horizontalInterval x (k r)) (ℓ : Fin q → Fin n.val)
    (a : Fin (m + 1) → ℝ) (i : Fin ((p + q + 1) + (p + q + 1))) :
    (vertexList x k hk s t ℓ a (Fin.natAdd (m + 1) i)).1 ≤ x.val 0 := by
  simp only [vertexList, Fin.append_right]
  refine Fin.addCases (fun r => ?_) (fun r => ?_) i
  · simp only [Fin.append_left, plusVertex]
    refine Fin.lastCases ?_ (fun r => ?_) r
    · simp only [Fin.snoc_last, le_refl]
    · simp only [Fin.snoc_castSucc]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) r
      · simp only [Fin.append_left]; exact endpoint_le x _ _ _
      · simp only [Fin.append_right]; exact x.property (Fin.zero_le _)
  · simp only [Fin.append_right, minusVertex]
    refine Fin.lastCases ?_ (fun r => ?_) r
    · simp only [Fin.snoc_last, le_refl]
    · simp only [Fin.snoc_castSucc]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) r
      · simp only [Fin.append_left]; exact endpoint_le x _ _ _
      · simp only [Fin.append_right]; exact x.property (Fin.zero_le _)

/-- Evaluating the vertex differences recovers every full-corner variable;
Z, `eq:corner-vertices`. -/
theorem vertex_eval {β : PositiveReal} {n : ℕ+} (M : PolyModel β n.val)
    (x : DownRightPath n) {p q m : ℕ}
    (k : Fin p → Fin (n.val + 1)) (hk : ∀ r, 0 < (k r).val)
    (s t : (r : Fin p) → horizontalInterval x (k r)) (ℓ : Fin q → Fin n.val)
    (a : Fin (m + 1) → ℝ) :
    expCorner β.val (rawMap p q m
      (Fvec M (fun r => (vertexList x k hk s t ℓ a r).1)
        (fun r => (vertexList x k hk s t ℓ a r).2))) = C M.val x k s t ℓ a := by
  have hdiff (r : Fin p) :
      F M.val (plusVertex x k hk s t ℓ ((r.castAdd q).castSucc)).1 (k r) -
        F M.val (minusVertex x k hk s t ℓ ((r.castAdd q).castSucc)).1 (k r) =
          horizontal M.val x (k r) (t r) - horizontal M.val x (k r) (s r) := by
    have hk0 : k r ≠ 0 := by intro h; have hh := hk r; simp only [h, Fin.val_zero] at hh; omega
    simp only [plusVertex, minusVertex, Fin.snoc_castSucc, Fin.append_left,
      horizontal, horizontalAlong, ite_eq_right hk0, endpoint]
    split_ifs <;> ring
  apply Prod.ext
  · apply Prod.ext
    · funext r
      refine Fin.addCases (fun i => ?_) (fun i => ?_) r
      · simpa only [expCorner, rawMap, edgeMap, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.pi_apply, sub_apply, ContinuousLinearMap.proj_apply,
          Fvec, vertexList, Fin.append_left, Fin.append_right, plusVertex, minusVertex,
          Fin.snoc_castSucc, C, U] using hdiff i
      · simp only [expCorner, rawMap, edgeMap, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.pi_apply, sub_apply, ContinuousLinearMap.proj_apply,
          Fvec, vertexList, Fin.append_left, Fin.append_right, plusVertex, minusVertex,
          Fin.snoc_castSucc, C, U]
        exact (vertical_ratio_provider M.val _ _).2.1.symm
    · funext j
      simp only [expCorner, rawMap, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.pi_apply, sub_apply, ContinuousLinearMap.proj_apply,
        Fvec, vertexList, Fin.append_left, C, X]
  · simp only [expCorner, rawMap, edgeMap, ContinuousLinearMap.prod_apply,
      sub_apply, ContinuousLinearMap.proj_apply, Fvec, vertexList, Fin.append_left,
        Fin.append_right,
      plusVertex, minusVertex, Fin.snoc_last, C]
    exact (vertical_ratio_provider M.val _ 0).2.1.symm

private theorem measurable_corner {β : PositiveReal} {n : ℕ+}
    (x : DownRightPath n) {p q m : ℕ} (k : Fin p → Fin (n.val + 1))
    (s t : (r : Fin p) → horizontalInterval x (k r)) (ℓ : Fin q → Fin n.val)
    (a : Fin (m + 1) → ℝ) :
    Measurable (fun M : Model β n.val => C M x k s t ℓ a) := by
  have hF (u : ℝ) (i : Fin (n.val + 1)) : Measurable (fun M : Model β n.val => F M u i) :=
    (measurable_Z_F i).2.comp (measurable_id.prodMk measurable_const)
  have hG (u : ℝ) (i : Fin n.val) : Measurable (fun M : Model β n.val => G M u i) :=
    ((measurable_Z_F i.succ).1.comp (measurable_id.prodMk measurable_const)).div
      ((measurable_Z_F i.castSucc).1.comp (measurable_id.prodMk measurable_const))
  have hh (i : Fin (n.val + 1)) (u : horizontalInterval x i) :
      Measurable (fun M : Model β n.val => horizontal M x i u) := by
    unfold horizontal horizontalAlong
    split_ifs <;> exact (hF _ _).sub (hF _ _)
  apply Measurable.prodMk
  · apply Measurable.prodMk
    · apply measurable_pi_iff.mpr
      intro r
      refine Fin.addCases (fun i => ?_) (fun i => ?_) r
      · simp only [U, Fin.append_left]
        exact (hh _ _).sub (hh _ _)
      · simp only [U, Fin.append_right]
        exact hG _ _
    · exact measurable_pi_iff.mpr fun j => (hF _ _).sub (hF _ _)
  · exact hG _ _

end PathLaws.StationaryOCY.BF.CornerGaussian

namespace PathLaws.StationaryOCY.BF

open CornerGaussian

/-- The horizontal corner Stein identity, obtained from the multilevel
free-energy identity by common and prefix vertex shifts and integration;
Z, `eq:global-Gaussian-Stein`. The explicit dependency is produced by
KH-PROVE-BF-IDENTITY. -/
theorem corner_gaussian_stein_of_deps
    (hidentity : ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (PolyModel β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (_hind : iIndepFun (fun i M => M.val.val i) P)
    (φ : RealMollifier)
    {m : ℕ} (_hm : 0 < m)
    (y : Fin m → ℝ) (k : Fin m → Fin (n.val + 1))
    (f : BoundedGradientTest m),
    (∀ x, Integrable
      (fun M => f.val (Fvec M y k) * F M.val x 0) P) ∧
    Continuous (fun x => ∫ M,
      f.val (Fvec M y k) * F M.val x 0 ∂P) ∧
    (∀ x, (∀ j, k j = 0 → x ≠ y j) →
      (∀ j, Integrable (fun M =>
        testPartial f j (Fvec M y k) * κ M.val (k j) x (y j)) P) ∧
      HasDerivAt
        (fun u => ∫ M, f.val (Fvec M y k) * F M.val u 0 ∂P)
        (∑ j, ∫ M,
          testPartial f j (Fvec M y k) * κ M.val (k j) x (y j) ∂P) x) ∧
    (∀ x,
      (∀ ε : Scale, Integrable (fun M =>
        f.val (Fvecε M φ ε y k) *
          deriv (fun u => Fε M φ ε u 0) x) P) ∧
      (∀ j, Integrable (fun M =>
        testPartial f j (Fvec M y k) * κ M.val (k j) x (y j)) P) ∧
      Filter.Tendsto
        (fun ε => ∫ M,
          f.val (Fvecε M φ ε y k) *
            deriv (fun u => Fε M φ ε u 0) x ∂P)
        smoothingLimit
        (𝓝 (∑ j, ∫ M,
          testPartial f j (Fvec M y k) * κ M.val (k j) x (y j) ∂P)))) :
    ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (_hind : iIndepFun (fun i M => M.val i) P)
    (x : DownRightPath n) {p q m : ℕ}
    (k : Fin p → Fin (n.val + 1)) (_hk : ∀ r, 0 < (k r).val)
    (s t : (r : Fin p) → horizontalInterval x (k r))
    (_hst : ∀ r, (s r).val < (t r).val)
    (ℓ : Fin q → Fin n.val) (_hℓ : Function.Injective ℓ)
    (_hℓ0 : ∀ r, 0 < (ℓ r).val)
    (a : Fin (m + 1) → ℝ) (_ha : StrictMono a)
    (_ha0 : a 0 = x.val 0) (f : FullCornerTest p q m) (j : Fin m),
    Integrable (fun M => X M a j * f.val (C M x k s t ℓ a)) P ∧
    Integrable (fun M => horizontalPartial f j (C M x k s t ℓ a)) P ∧
    (∫ M, X M a j * f.val (C M x k s t ℓ a) ∂P) =
      (a j.succ - a j.castSucc) *
        ∫ M, horizontalPartial f j (C M x k s t ℓ a) ∂P := by
  intro β n P hP hB hind x p q m k hk s t _hst ℓ _hℓ _hℓ0 a ha ha0 f j
  -- Restrict to the common pinned polynomial event without changing the input law.
  obtain ⟨ν, hn, hmap, hBν, hindν⟩ := polynomial_law P hB hind
  let : IsProbabilityMeasure ν := hn
  obtain ⟨φ, _⟩ := exists_realMollifier_provider 1 (by norm_num)
  let v := vertexList x k hk s t ℓ a
  let y := fun r => (v r).1
  let level := fun r => (v r).2
  let test := vertexTest f β.val
  have heval (M : PolyModel β n.val) :
      test.val (Fvec M y level) = f.val (C M.val x k s t ℓ a) :=
    congrArg f.val (vertex_eval M x k hk s t ℓ a)
  have hident := hidentity ν hBν hindν φ
    (by dsimp only [VertexCount]; omega) y level test
  -- Compact support bounds the horizontal derivative before using Stein's identity.
  have hcm := measurable_corner (β := β) x k s t ℓ a
  have hdc : Continuous (horizontalPartial f j) :=
    (f.property.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨D, hD⟩ := (f.property.2.1.fderiv_apply ℝ ((0, Pi.single j 1),
    0)).exists_bound_of_continuous hdc
  have hpartial : Integrable (fun M => horizontalPartial f j (C M x k s t ℓ a)) P := by
    apply Integrable.of_bound (hdc.measurable.comp hcm).aestronglyMeasurable D
    exact Eventually.of_forall fun M => hD _
  have hpartialν : Integrable (fun M => horizontalPartial f j (C M.val x k s t ℓ a)) ν := by
    have h : Integrable (fun M => horizontalPartial f j (C M x k s t ℓ a))
        (ν.map Subtype.val) := hmap.symm ▸ hpartial
    exact h.comp_measurable measurable_subtype_coe
  have hi (u : ℝ) : Integrable
      (fun M => f.val (C M.val x k s t ℓ a) * F M.val u 0) ν := by
    simpa only [heval] using hident.1 u
  -- All upper marks precede the corner, and no lower mark is inside the interval.
  have hyu (i : Fin ((p + q + 1) + (p + q + 1))) :
      y (Fin.natAdd (m + 1) i) ≤ a 0 := by
    rw [ha0]
    exact upper_vertex_le x k hk s t ℓ a i
  have hder (u : ℝ) (hu : u ∈ Ioo (a j.castSucc) (a j.succ)) :
      HasDerivAt (fun w => ∫ M, f.val (C M.val x k s t ℓ a) * F M.val w 0 ∂ν)
        (∫ M, horizontalPartial f j (C M.val x k s t ℓ a) ∂ν) u := by
    have hmark : ∀ r, level r = 0 → u ≠ y r := by
      intro r _
      refine Fin.addCases (fun i => ?_) (fun i => ?_) r
      · simpa only [y, v, vertexList, Fin.append_left] using mesh_ne a ha j u hu i
      · exact ((hyu i).trans_lt ((ha.monotone (Fin.zero_le j.castSucc)).trans_lt hu.1)).ne'
    obtain ⟨ht, hd⟩ := hident.2.2.1 u hmark
    have hsum : (∑ r, ∫ M,
        testPartial test r (Fvec M y level) * κ M.val (level r) u (y r) ∂ν) =
          ∫ M, horizontalPartial f j (C M.val x k s t ℓ a) ∂ν := by
      rw [← integral_finsetSum _ (fun r _ => ht r)]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro M
      have hc := kernel_contraction M.val y level a ha
        (fun i => by simp only [y, v, vertexList, Fin.append_left])
        (fun i => by simp only [level, v, vertexList, Fin.append_left]) hyu f (Fvec M y level) j u
          hu
      exact hc.trans (congrArg (horizontalPartial f j) (vertex_eval M x k hk s t ℓ a))
    simpa only [heval, hsum] using hd
  -- Continuity at the marked endpoints allows integration of the constant derivative.
  have hc : Continuous (fun u => ∫ M,
      f.val (C M.val x k s t ℓ a) * F M.val u 0 ∂ν) := by
    simpa only [heval] using hident.2.1
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun w => ∫ M, f.val (C M.val x k s t ℓ a) * F M.val w 0 ∂ν)
    (fun _ => ∫ M, horizontalPartial f j (C M.val x k s t ℓ a) ∂ν)
    (ha j.castSucc_lt_succ) hc.continuousOn hder
  have hdiff : (∫ M, f.val (C M.val x k s t ℓ a) * F M.val (a j.succ) 0 ∂ν) -
      (∫ M, f.val (C M.val x k s t ℓ a) * F M.val (a j.castSucc) 0 ∂ν) =
        (a j.succ - a j.castSucc) *
          ∫ M, horizontalPartial f j (C M.val x k s t ℓ a) ∂ν := by
    have hh := (eq_div_iff (sub_ne_zero.mpr (ha j.castSucc_lt_succ).ne')).mp hslope
    exact hh.symm.trans (mul_comm _ _)
  have hprodν : Integrable (fun M => X M.val a j * f.val (C M.val x k s t ℓ a)) ν := by
    apply ((hi (a j.succ)).sub (hi (a j.castSucc))).congr
    exact Eventually.of_forall fun M => by dsimp only [X, Pi.sub_apply]; ring
  have hsteinν : (∫ M, X M.val a j * f.val (C M.val x k s t ℓ a) ∂ν) =
      (a j.succ - a j.castSucc) * ∫ M, horizontalPartial f j (C M.val x k s t ℓ a) ∂ν := by
    calc
      _ = ∫ M, f.val (C M.val x k s t ℓ a) * F M.val (a j.succ) 0 -
          f.val (C M.val x k s t ℓ a) * F M.val (a j.castSucc) 0 ∂ν := by
        apply integral_congr_ae
        exact Eventually.of_forall fun M => by dsimp only [X]; ring
      _ = _ := by rw [integral_sub (hi _) (hi _), hdiff]
  -- Transfer both integrability guards and the identity back to the given model law.
  have hXm : Measurable (fun M : Model β n.val => X M a j) :=
    ((measurable_Z_F 0).2.comp (measurable_id.prodMk measurable_const)).sub
      ((measurable_Z_F 0).2.comp (measurable_id.prodMk measurable_const))
  have hprodmeas := (hXm.mul (f.property.1.continuous.measurable.comp hcm))
  have hprod : Integrable (fun M => X M a j * f.val (C M x k s t ℓ a)) P := by
    have hh := (integrable_map_measure hprodmeas.aestronglyMeasurable
      measurable_subtype_coe.aemeasurable).mpr hprodν
    exact hmap ▸ hh
  refine ⟨hprod, hpartial, ?_⟩
  have hleft := integral_map (μ := ν) measurable_subtype_coe.aemeasurable
    hprodmeas.aestronglyMeasurable
  have hright := integral_map (μ := ν) measurable_subtype_coe.aemeasurable
    (hdc.measurable.comp hcm).aestronglyMeasurable
  rw [hmap] at hleft hright
  exact hleft.trans (hsteinν.trans (congrArg (fun z => (a j.succ - a j.castSucc) * z) hright.symm))

end PathLaws.StationaryOCY.BF
