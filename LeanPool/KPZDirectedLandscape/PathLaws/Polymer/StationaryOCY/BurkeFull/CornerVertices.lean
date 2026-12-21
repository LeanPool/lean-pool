/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.Notation
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.FirstMeeting
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Corner vertices -/

@[expose] public section

/-!
# Vertex shifts for the full corner

Z, `eq:corner-vertices`, `eq:total-derivative-zero`, and
`eq:horizontal-telescoping`. Repeated vertices may be listed separately:
the common and prefix shifts act on every occurrence.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set Filter
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOCY.BF.CornerGaussian

/-- The endpoint list in Z, `eq:corner-vertices`, with two endpoints per edge. -/
abbrev VertexCount (p q m : ℕ) := (m + 1) + ((p + q + 1) + (p + q + 1))

/-- The full corner coordinate space in Z, `eq:one-corner-product-law`. -/
abbrev CornerSpace (p q m : ℕ) :=
  (((Fin (p + q) → ℝ) × (Fin m → ℝ)) × ℝ)

/-- Edge differences in the vertex list of Z, `eq:corner-vertices`. -/
noncomputable def edgeMap (p q m : ℕ) (r : Fin (p + q + 1)) :
    (Fin (VertexCount p q m) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ)
      (Fin.natAdd (m + 1) (r.castAdd (p + q + 1))) -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ)
      (Fin.natAdd (m + 1) (Fin.natAdd (p + q + 1) r))

/-- Linear differences before exponentiating the vertical edges;
Z, `eq:corner-vertices`. -/
noncomputable def rawMap (p q m : ℕ) :
    (Fin (VertexCount p q m) → ℝ) →L[ℝ] CornerSpace p q m :=
  ((ContinuousLinearMap.pi fun r : Fin (p + q) => edgeMap p q m r.castSucc).prod
    (ContinuousLinearMap.pi fun j : Fin m =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ)
          (j.succ.castAdd ((p + q + 1) + (p + q + 1))) -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ)
          (j.castSucc.castAdd ((p + q + 1) + (p + q + 1))))).prod
    (edgeMap p q m (Fin.last (p + q)))

/-- Exponentiation of precisely the vertical edges in Z,
`eq:corner-vertices`. -/
noncomputable def expCorner {p q m : ℕ} (b : ℝ) (z : CornerSpace p q m) :
    CornerSpace p q m :=
  ((Fin.append (fun r : Fin p => z.1.1 (r.castAdd q))
    (fun r : Fin q => Real.exp (b * z.1.1 (Fin.natAdd p r))), z.1.2),
    Real.exp (b * z.2))

private noncomputable def expDerivative {p q m : ℕ} (b : ℝ)
    (z : CornerSpace p q m) : CornerSpace p q m →L[ℝ] CornerSpace p q m :=
  ((ContinuousLinearMap.pi (Fin.addCases
    (fun r : Fin p =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (r.castAdd q)).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))
    (fun r : Fin q =>
      (Real.exp (b * z.1.1 (Fin.natAdd p r)) * b) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Fin.natAdd p r)).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))))).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))).prod
    ((Real.exp (b * z.2) * b) • ContinuousLinearMap.snd ℝ _ _)

private theorem expCorner_hasFDerivAt {p q m : ℕ} (b : ℝ)
    (z : CornerSpace p q m) : HasFDerivAt (expCorner b) (expDerivative b z) z := by
  have he (r : Fin q) :=
    (((hasFDerivAt_apply (Fin.natAdd p r) (𝕜 := ℝ) (f := z.1.1)).comp z
      ((hasFDerivAt_fst (p := z.1)).comp z (hasFDerivAt_fst (p := z)))).const_mul b).exp
  have hc := (((hasFDerivAt_snd (p := z)).const_mul b).exp)
  apply HasFDerivAt.prodMk
  · apply HasFDerivAt.prodMk
    · apply hasFDerivAt_pi.mpr
      intro r
      refine Fin.addCases (fun i => ?_) (fun i => ?_) r
      · simpa only [expCorner, expDerivative, Fin.append_left, Fin.addCases_left,
          ContinuousLinearMap.pi_apply, ContinuousLinearMap.prod_apply, Function.comp_def,
            smul_smul] using!
          (hasFDerivAt_apply (i.castAdd q) (𝕜 := ℝ) (f := z.1.1)).comp z
            ((hasFDerivAt_fst (p := z.1)).comp z (hasFDerivAt_fst (p := z)))
      · simpa only [expCorner, expDerivative, Fin.append_right, Fin.addCases_right,
          ContinuousLinearMap.pi_apply, ContinuousLinearMap.prod_apply, Function.comp_def,
            smul_smul] using! he i
    · exact (hasFDerivAt_snd (p := z.1)).comp z (hasFDerivAt_fst (p := z))
  · simpa only [smul_smul] using hc

private theorem expCorner_contDiff {p q m : ℕ} (b : ℝ) :
    ContDiff ℝ 1 (expCorner (p := p) (q := q) (m := m) b) := by
  apply ContDiff.prodMk
  · apply ContDiff.prodMk
    · apply contDiff_pi.mpr
      intro r
      refine Fin.addCases (fun i => ?_) (fun i => ?_) r
      · simp only [Fin.append_left]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (p + q) => ℝ) (i.castAdd
          q)).contDiff.comp (contDiff_fst.comp contDiff_fst)
      · simp only [Fin.append_right]
        exact (contDiff_const.mul
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (p + q) => ℝ) (Fin.natAdd p
            i)).contDiff.comp (contDiff_fst.comp contDiff_fst))).exp
    · exact contDiff_snd.comp contDiff_fst
  · exact (contDiff_const.mul contDiff_snd).exp

private theorem expDerivative_bound {p q m : ℕ} (b R : ℝ)
    (z : CornerSpace p q m) (hz : ‖expCorner b z‖ ≤ R)
    (h : CornerSpace p q m) :
    ‖expDerivative b z h‖ ≤ max 1 (R * |b|) * ‖h‖ := by
  have hK : 0 ≤ max 1 (R * |b|) := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hbase : ‖h‖ ≤ max 1 (R * |b|) * ‖h‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (le_max_left 1 (R * |b|)) (norm_nonneg h)
  have hupper : ∀ r : Fin (p + q), ‖h.1.1 r‖ ≤ ‖h‖ := fun r =>
    (norm_le_pi_norm _ r).trans ((norm_fst_le h.1).trans (norm_fst_le h))
  have hexp (r : Fin q) : Real.exp (b * z.1.1 (Fin.natAdd p r)) ≤ R := by
    have hi := (norm_le_pi_norm (expCorner b z).1.1 (Fin.natAdd p r)).trans
      ((norm_fst_le (expCorner b z).1).trans (norm_fst_le (expCorner b z)))
    simpa only [expCorner, Fin.append_right, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] using hi.trans hz
  have hlast : Real.exp (b * z.2) ≤ R := by
    simpa only [expCorner, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      (norm_snd_le (expCorner b z)).trans hz
  have hmul (e v : ℝ) (he : 0 ≤ e) (her : e ≤ R) (hv : ‖v‖ ≤ ‖h‖) :
      ‖(e * b) * v‖ ≤ max 1 (R * |b|) * ‖h‖ := by
    rw [norm_mul, norm_mul, Real.norm_eq_abs e, abs_of_nonneg he, Real.norm_eq_abs b]
    exact mul_le_mul ((mul_le_mul_of_nonneg_right her (abs_nonneg b)).trans
      (le_max_right _ _)) hv (norm_nonneg _) hK
  rw [Prod.norm_def]
  apply max_le
  · rw [Prod.norm_def]
    apply max_le
    · apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg h))).mpr
      intro r
      refine Fin.addCases (fun i => ?_) (fun i => ?_) r
      · simp only [expDerivative, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
          Fin.addCases_left, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          ]
        change ‖h.1.1 (i.castAdd q)‖ ≤ _
        exact (hupper _).trans hbase
      · simp only [expDerivative, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
          Fin.addCases_right, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          smul_apply, smul_eq_mul]
        change ‖(Real.exp (b * z.1.1 (Fin.natAdd p i)) * b) * h.1.1 (Fin.natAdd p i)‖ ≤ _
        exact hmul _ _ (Real.exp_pos _).le (hexp i) (hupper _)
    · change ‖h.1.2‖ ≤ _
      exact ((norm_snd_le h.1).trans (norm_fst_le h)).trans hbase
  · change ‖(Real.exp (b * z.2) * b) * h.2‖ ≤ _
    exact hmul _ _ (Real.exp_pos _).le hlast (norm_snd_le h)

/-- Compact support controls all exponential derivative factors in the
vertex pullback; Z, `eq:corner-vertices` (ZH-E2). -/
theorem pullback_regular {p q m N : ℕ} (f : FullCornerTest p q m) (b : ℝ)
    (A : (Fin N → ℝ) →L[ℝ] CornerSpace p q m) :
    ContDiff ℝ 1 (fun z => f.val (expCorner b (A z))) ∧
      ∃ B : ℝ, ∀ z, ‖fderiv ℝ (fun w => f.val (expCorner b (A w))) z‖ ≤ B := by
  have hc := f.property.1.comp ((expCorner_contDiff b).comp A.contDiff)
  obtain ⟨R, hR, hbound⟩ := f.property.2.1.isBounded.exists_pos_norm_le
  obtain ⟨D, hD⟩ := (f.property.2.1.fderiv ℝ).exists_bound_of_continuous
    (f.property.1.continuous_fderiv (by norm_num))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  let K := max 1 (R * |b|)
  have hK : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  refine ⟨hc, D * K * ‖A‖, fun z => ?_⟩
  have hd := (f.property.1.differentiable one_ne_zero _).hasFDerivAt.comp z
    ((expCorner_hasFDerivAt b (A z)).comp z A.hasFDerivAt)
  simp only [Function.comp_def] at hd
  rw [hd.fderiv]
  by_cases hz : expCorner b (A z) ∈ tsupport f.val
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro h
    calc
      _ ≤ ‖fderiv ℝ f.val (expCorner b (A z))‖ *
          ‖expDerivative b (A z) (A h)‖ := (fderiv ℝ f.val _).le_opNorm _
      _ ≤ D * (K * ‖A h‖) := mul_le_mul (hD _)
        (expDerivative_bound b R _ (hbound _ hz) _) (norm_nonneg _) hD0
      _ ≤ D * (K * (‖A‖ * ‖h‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (A.le_opNorm h) hK) hD0
      _ = _ := by ring
  · rw [fderiv_of_notMem_tsupport ℝ hz, ContinuousLinearMap.zero_comp, norm_zero]
    positivity

/-- The bounded-gradient test in vertex coordinates; Z,
`eq:corner-vertices`. -/
noncomputable def vertexTest {p q m : ℕ} (f : FullCornerTest p q m) (b : ℝ) :
    BoundedGradientTest (VertexCount p q m) :=
  ⟨fun z => f.val (expCorner b (rawMap p q m z)), pullback_regular f b _⟩

/-- The vertices preceding a lower mesh interval in Z,
`eq:horizontal-telescoping`. -/
def prefixVertices (p q m : ℕ) (j : Fin m) : Finset (Fin (VertexCount p q m)) :=
  Finset.univ.filter (fun r => r.val ≤ j.val ∨ m + 1 ≤ r.val)

private theorem prefix_direction {p q m : ℕ} (j : Fin m) :
    (∑ r ∈ prefixVertices p q m j, Pi.single r (1 : ℝ)) =
      Fin.append (fun i : Fin (m + 1) => if i.val ≤ j.val then 1 else 0)
        (fun _ : Fin ((p + q + 1) + (p + q + 1)) => 1) := by
  classical
  funext r
  simp only [Finset.sum_apply, Pi.single_apply, prefixVertices, Finset.sum_ite_eq,
    Finset.mem_filter, Finset.mem_univ, true_and]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r
  · simp only [Fin.val_castAdd, Fin.append_left,
      show ¬m + 1 ≤ i.val from Nat.not_le.mpr i.isLt, or_false]
  · simp only [Fin.val_natAdd, Fin.append_right,
      show m + 1 ≤ m + 1 + i.val from Nat.le_add_right _ _, or_true, ↓reduceIte]

private theorem prefix_map {p q m : ℕ} (j : Fin m) :
    rawMap p q m (∑ r ∈ prefixVertices p q m j, Pi.single r (1 : ℝ)) =
      ((0, -Pi.single j 1), 0) := by
  classical
  rw [prefix_direction]
  apply Prod.ext
  · apply Prod.ext
    · funext r
      simp only [rawMap, edgeMap, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.pi_apply, sub_apply, ContinuousLinearMap.proj_apply,
        Fin.append_right, sub_self, Pi.zero_apply]
    · funext i
      simp only [rawMap, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.pi_apply, sub_apply, ContinuousLinearMap.proj_apply,
        Fin.append_left, Fin.val_succ, Fin.val_castSucc, Pi.neg_apply, Pi.single_apply]
      split_ifs <;> simp_all only [Fin.ext_iff] <;> norm_num <;> omega
  · simp only [rawMap, edgeMap, ContinuousLinearMap.prod_apply, sub_apply,
      ContinuousLinearMap.proj_apply, Fin.append_right, sub_self]

private theorem common_map (p q m : ℕ) :
    rawMap p q m (∑ r : Fin (VertexCount p q m), Pi.single r (1 : ℝ)) = 0 := by
  classical
  have he : (∑ r : Fin (VertexCount p q m), Pi.single r (1 : ℝ)) = fun _ => 1 := by
    funext i
    simp only [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [he]
  apply Prod.ext
  · apply Prod.ext <;> funext i <;>
      simp only [rawMap, edgeMap, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.pi_apply, sub_apply, ContinuousLinearMap.proj_apply,
        sub_self, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
  · simp only [rawMap, edgeMap, ContinuousLinearMap.prod_apply, sub_apply,
      ContinuousLinearMap.proj_apply, sub_self, Prod.snd_zero]

private theorem shift_derivative {N : ℕ} (f : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ)
    (S : Finset (Fin N)) (hf : DifferentiableAt ℝ f z) (g : ℝ → ℝ) (b : ℝ)
    (hg : HasDerivAt g b 0)
    (hs : ∀ t, f (z + t • ∑ r ∈ S, Pi.single r (1 : ℝ)) = g t) :
    (∑ r ∈ S, fderiv ℝ f z (Pi.single r 1)) = b := by
  have hl : HasDerivAt (fun t : ℝ => z + t • ∑ r ∈ S, Pi.single r (1 : ℝ))
      (∑ r ∈ S, Pi.single r (1 : ℝ)) 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const
      (∑ r ∈ S, Pi.single r (1 : ℝ))).const_add z
  have hd := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp only [zero_smul, add_zero])
  have he : (fun t => f (z + t • ∑ r ∈ S, Pi.single r (1 : ℝ))) = g := funext hs
  change HasDerivAt (fun t => f (z + t • ∑ r ∈ S, Pi.single r (1 : ℝ)))
    ((fderiv ℝ f z) (∑ r ∈ S, Pi.single r (1 : ℝ))) 0 at hd
  rw [he] at hd
  simpa only [map_sum] using hd.unique hg

/-- Common shifts cancel every derivative, and prefix shifts select one
horizontal derivative; Z, `eq:total-derivative-zero`,
`eq:horizontal-telescoping`. -/
theorem derivative_sums {p q m : ℕ} (f : FullCornerTest p q m) (b : ℝ)
    (z : Fin (VertexCount p q m) → ℝ) (j : Fin m) :
    (∑ r, testPartial (vertexTest f b) r z) = 0 ∧
    -(∑ r ∈ prefixVertices p q m j, testPartial (vertexTest f b) r z) =
      horizontalPartial f j (expCorner b (rawMap p q m z)) := by
  have hf := (vertexTest f b).property.1.differentiable one_ne_zero z
  constructor
  · apply shift_derivative _ _ Finset.univ hf (fun _ => (vertexTest f b).val z) 0
      (hasDerivAt_const 0 _)
    intro t
    simp only [vertexTest, map_add, map_smul, common_map, smul_zero, add_zero]
  · let w := expCorner b (rawMap p q m z)
    let e : CornerSpace p q m := ((0, Pi.single j 1), 0)
    have hl : HasDerivAt (fun t : ℝ => w - t • e) (-e) 0 := by
      simpa only [one_smul, zero_sub] using!
        (hasDerivAt_const (0 : ℝ) w).sub ((hasDerivAt_id (0 : ℝ)).smul_const e)
    have hd := (f.property.1.differentiable one_ne_zero w).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hl (by simp only [zero_smul, sub_zero])
    have hs (t : ℝ) :
        (vertexTest f b).val (z + t • ∑ r ∈ prefixVertices p q m j, Pi.single r (1 : ℝ)) =
          f.val (w - t • e) := by
      simp only [vertexTest, map_add, map_smul, prefix_map, expCorner,
        Prod.fst_add, Prod.snd_add,
        smul_zero, add_zero, w, e, smul_neg, sub_eq_add_neg,
        Prod.smul_mk, Prod.neg_mk, Prod.mk_add_mk, neg_zero]
    have he := shift_derivative (vertexTest f b).val z (prefixVertices p q m j) hf
      (fun t => f.val (w - t • e)) (fderiv ℝ f.val w (-e)) hd hs
    change -(∑ r ∈ prefixVertices p q m j, fderiv ℝ (vertexTest f b).val z (Pi.single r 1)) = _
    rw [he, map_neg, neg_neg]
    rfl

/-- The lower mesh vertices before an interior point form a prefix;
Z, `eq:horizontal-telescoping`. -/
theorem mesh_prefix {m : ℕ} (a : Fin (m + 1) → ℝ) (ha : StrictMono a)
    (j : Fin m) (u : ℝ) (hu : u ∈ Ioo (a j.castSucc) (a j.succ)) (i : Fin (m + 1)) :
    a i < u ↔ i.val ≤ j.val := by
  constructor
  · intro hi
    by_contra hn
    have hle : j.succ ≤ i := by exact Nat.not_le.mp hn
    exact (not_lt_of_ge (ha.monotone hle)) (hi.trans hu.2)
  · intro hi
    exact (ha.monotone (show i ≤ j.castSucc from hi)).trans_lt hu.1

/-- No lower mark is in an open mesh interval; Z,
`eq:global-Gaussian-Stein`. -/
theorem mesh_ne {m : ℕ} (a : Fin (m + 1) → ℝ) (ha : StrictMono a)
    (j : Fin m) (u : ℝ) (hu : u ∈ Ioo (a j.castSucc) (a j.succ)) (i : Fin (m + 1)) :
    u ≠ a i := by
  intro he
  have hi : i.val ≤ j.val := by
    by_contra hn
    have hle : j.succ ≤ i := by exact Nat.not_le.mp hn
    exact (not_lt_of_ge (ha.monotone hle)) (he ▸ hu.2)
  have hl := ha.monotone (show i ≤ j.castSucc from hi)
  exact (not_lt_of_ge hl) (he ▸ hu.1)

/-- Inside a lower mesh interval every entrance coefficient is its prefix
indicator, subtracted from the common terminal coefficient;
Z, `eq:multilevel-identity`. -/
theorem kernel_eq_prefix {β : PositiveReal} {n : ℕ+} {p q m : ℕ}
    (M : Model β n.val) (y : Fin (VertexCount p q m) → ℝ)
    (k : Fin (VertexCount p q m) → Fin (n.val + 1)) (a : Fin (m + 1) → ℝ)
    (ha : StrictMono a)
    (hya : ∀ i : Fin (m + 1), y (i.castAdd ((p + q + 1) + (p + q + 1))) = a i)
    (hka : ∀ i : Fin (m + 1), k (i.castAdd ((p + q + 1) + (p + q + 1))) = 0)
    (hyu : ∀ i, y (Fin.natAdd (m + 1) i) ≤ a 0)
    (j : Fin m) (u : ℝ) (hu : u ∈ Ioo (a j.castSucc) (a j.succ))
    (r : Fin (VertexCount p q m)) :
    κ M (k r) u (y r) =
      ((Q M u 0) {γ | -u < jump γ (Fin.last n.val)}).toReal -
        if r ∈ prefixVertices p q m j then 1 else 0 := by
  classical
  let : IsProbabilityMeasure (Q M u 0) := (Q_probability M u 0).2
  let μ : Measure (JumpTimes n.val) := Q M u 0
  let : IsProbabilityMeasure μ := (Q_probability M u 0).2
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r
  · have hne := mesh_ne a ha j u hu i
    have hlt := mesh_prefix a ha j u hu i
    have he : a i - u < 0 ↔ i.val ≤ j.val := by rw [sub_lt_zero, hlt]
    have hmass : μ {γ | a i - u < jump γ 0} =
        if i.val ≤ j.val then 1 else 0 := by
      change μ {γ | a i - u < 0} = _
      by_cases hi : i.val ≤ j.val
      · simp only [he, hi, Set.ofPred_true, measure_univ, ↓reduceIte]
      · simp only [he, hi, Set.ofPred_false, measure_empty, ↓reduceIte]
    simp only [hya, hka]
    change ((μ {γ | -u < jump γ (Fin.last n.val)}).toReal -
      (μ {γ | a i - u < jump γ 0}).toReal -
      if a i = u ∧ (0 : Fin (n.val + 1)) = 0 then 1 / 2 else 0) =
        (μ {γ | -u < jump γ (Fin.last n.val)}).toReal -
          if i.castAdd ((p + q + 1) + (p + q + 1)) ∈ prefixVertices p q m j then 1 else 0
    rw [hmass]
    simp only [hne.symm, false_and, ↓reduceIte, sub_zero,
      prefixVertices, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castAdd,
      show ¬m + 1 ≤ i.val from Nat.not_le.mpr i.isLt, or_false]
    split_ifs <;> simp only [ENNReal.toReal_one, ENNReal.toReal_zero]
  · have hy : y (Fin.natAdd (m + 1) i) < u :=
      (hyu i).trans_lt ((ha.monotone (Fin.zero_le j.castSucc)).trans_lt hu.1)
    have hmass : (Q M u 0)
        {γ | y (Fin.natAdd (m + 1) i) - u < jump γ (k (Fin.natAdd (m + 1) i))} = 1 := by
      calc
        _ = (Q M u 0) univ := by
          apply measure_congr
          filter_upwards [ae_Q_closedSimplex M u 0] with γ hγ
          exact propext (iff_of_true ((sub_neg.mpr hy).trans_le (jump_bounds hγ _).1) (mem_univ _))
        _ = 1 := measure_univ
    simp only [κ, hmass, ENNReal.toReal_one, hy.ne, false_and, ↓reduceIte,
      sub_zero, prefixVertices, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_natAdd, show m + 1 ≤ m + 1 + i.val from Nat.le_add_right _ _, or_true]

/-- The common coefficient cancels and the prefix becomes the horizontal
partial; Z, `eq:total-derivative-zero`, `eq:horizontal-telescoping`. -/
theorem kernel_contraction {β : PositiveReal} {n : ℕ+} {p q m : ℕ}
    (M : Model β n.val) (y : Fin (VertexCount p q m) → ℝ)
    (k : Fin (VertexCount p q m) → Fin (n.val + 1)) (a : Fin (m + 1) → ℝ)
    (ha : StrictMono a)
    (hya : ∀ i : Fin (m + 1), y (i.castAdd ((p + q + 1) + (p + q + 1))) = a i)
    (hka : ∀ i : Fin (m + 1), k (i.castAdd ((p + q + 1) + (p + q + 1))) = 0)
    (hyu : ∀ i, y (Fin.natAdd (m + 1) i) ≤ a 0)
    (f : FullCornerTest p q m) (z : Fin (VertexCount p q m) → ℝ)
    (j : Fin m) (u : ℝ) (hu : u ∈ Ioo (a j.castSucc) (a j.succ)) :
    (∑ r, testPartial (vertexTest f β.val) r z * κ M (k r) u (y r)) =
      horizontalPartial f j (expCorner β.val (rawMap p q m z)) := by
  classical
  have hs := derivative_sums f β.val z j
  simp_rw [kernel_eq_prefix M y k a ha hya hka hyu j u hu]
  simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hs.1, zero_mul, zero_sub]
  simpa only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] using hs.2

/-- Restriction to the pinned polynomial event preserves the full Brownian
input law; Z, `eq:mollification`, R, `B_poly`. -/
theorem polynomial_law {β : PositiveReal} {n : ℕ}
    (P : Measure (Model β n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i M => M.val i) P) :
    ∃ ν : Measure (PolyModel β n), IsProbabilityMeasure ν ∧ ν.map Subtype.val = P ∧
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) ν) ∧
      iIndepFun (fun i M => M.val.val i) ν := by
  have hz : ∀ᵐ M ∂P, ∀ i, M.val i 0 = 0 :=
    ae_all_iff.mpr fun i => (hB i).aemeasurable_and_zero_provider.2
  have hp := (polynomial_brownian_envelope_moments_provider
    ⟨3 / 4, by norm_num, by norm_num⟩ P (fun i M => M.val i) hB).1
  have hs : ∀ᵐ M ∂P, M ∈ {M : Model β n | (∀ i, M.val i 0 = 0) ∧
      polynomialBrownianEnvelope ⟨3 / 4, by norm_num, by norm_num⟩ M.val < (∞ : ℝ≥0∞)} := by
    filter_upwards [hz, hp] with M hzero hpoly
    exact ⟨hzero, lt_top_iff_ne_top.mpr hpoly⟩
  obtain ⟨ν, hn, hm⟩ : ∃ ν : Measure (PolyModel β n),
      IsProbabilityMeasure ν ∧ ν.map Subtype.val = P := by
    obtain ⟨ν, ⟨hn, hm⟩, _⟩ := existsUnique_subtype_law P _ hs
    exact ⟨ν, hn, hm⟩
  let : IsProbabilityMeasure ν := hn
  have hl : HasLaw (Subtype.val : PolyModel β n → Model β n) P ν :=
    ⟨measurable_subtype_coe.aemeasurable, hm⟩
  have hB' (i : Fin (n + 1)) : IsTwoSidedBrownianReal (fun M => M.val.val i) ν := by
    constructor
    · refine ⟨⟨fun I => (hB i).1.toIsPreBrownianReal.hasLaw I |>.comp hl⟩,
        Eventually.of_forall fun M => ?_⟩
      exact (M.val.val i).continuous.comp NNReal.continuous_coe
    constructor
    · refine ⟨⟨fun I => (hB i).2.1.toIsPreBrownianReal.hasLaw I |>.comp hl⟩,
        Eventually.of_forall fun M => ?_⟩
      exact (M.val.val i).continuous.comp NNReal.continuous_coe.neg
    · let pos : Model β n → ℝ≥0 → ℝ := fun M t => M.val i t
      let neg : Model β n → ℝ≥0 → ℝ := fun M t => M.val i (-(t : ℝ))
      have hpos : Measurable pos := Measurable.of_eval fun t =>
        (ContinuousMap.measurable_eval (t : ℝ)).comp ((measurable_pi_apply i).comp
          measurable_subtype_coe)
      have hneg : Measurable neg := Measurable.of_eval fun t =>
        (ContinuousMap.measurable_eval (-(t : ℝ))).comp ((measurable_pi_apply i).comp
          measurable_subtype_coe)
      apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
      intro s t hsm htm
      have he := (hB i).2.2.measure_inter_preimage_eq_mul s t hsm htm
      rw [← hm, Measure.map_apply measurable_subtype_coe ((hpos hsm).inter (hneg htm)),
        Measure.map_apply measurable_subtype_coe (hpos hsm),
        Measure.map_apply measurable_subtype_coe (hneg htm)] at he
      exact he
  refine ⟨ν, hn, hm, hB', ?_⟩
  have hmap {α : Type} [MeasurableSpace α] (g : Model β n → α) (hg : Measurable g) :
      ν.map (fun M => g M.val) = P.map g := by
    exact (Measure.map_map hg measurable_subtype_coe).symm.trans (congrArg (Measure.map g) hm)
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((measurable_pi_apply i).comp (measurable_subtype_coe.comp
      measurable_subtype_coe)).aemeasurable)).mpr
  change ν.map (fun M => M.val.val) = Measure.pi (fun i => ν.map (fun M => M.val.val i))
  calc
    _ = P.map (fun M => M.val) := hmap _ measurable_subtype_coe
    _ = Measure.pi (fun i => P.map (fun M => M.val i)) :=
      iIndepFun.map_fun_eq_pi_map
        (fun i => ((measurable_pi_apply i).comp measurable_subtype_coe).aemeasurable) hind
    _ = _ := congrArg Measure.pi (funext fun i =>
      (hmap (fun M => M.val i) ((measurable_pi_apply i).comp measurable_subtype_coe)).symm)

end PathLaws.StationaryOCY.BF.CornerGaussian
