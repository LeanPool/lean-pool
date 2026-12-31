/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.FixedBody
public import LeanPool.OpaqueSets.NormalizedBodies
public import LeanPool.OpaqueSets.PlanarTriangles
public import LeanPool.OpaqueSets.Uniform
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Topology.MetricSpace.Closeds

/-! Homotheties of the full measurable rectifiable barrier class, and
Hausdorff continuity on normalized convex bodies. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped ENNReal NNReal Pointwise

/-- Hausdorff measure with the Euclidean normalization is homogeneous on
arbitrary sets, including non-Borel remnants of rectifiable barriers. -/
theorem hmeasure_pos_smul {d : ℕ} (k : ℕ) {c : ℝ} (hc : 0 < c) (B : Set (Space d)) :
    hmeasure k (c • B) = (ENNReal.ofReal c) ^ k * hmeasure k B := by
  have hnorm : (‖c‖₊ : ℝ≥0∞) = ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_coe_nnreal]
    simp [Real.norm_eq_abs, abs_of_pos hc]
  simp only [hmeasure, Measure.euclideanHausdorffMeasure_def, smul_apply,
    Measure.hausdorffMeasure_smul₀ (Nat.cast_nonneg k) hc.ne', NNReal.rpow_natCast,
    ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow, hnorm]
  ac_rfl

/-- All the admissibility conditions, including measurability in the completed
Hausdorff measure, survive a positive dilation. -/
theorem Rectifiable.pos_smul {k d : ℕ} {B : Set (Space d)} (h : Rectifiable k B)
    {c : ℝ} (hc : 0 < c) : Rectifiable k (c • B) := by
  obtain ⟨hm, D, f, hL, hnull⟩ := h
  have hj : Function.Injective (fun x : Space d => c • x) := by
    intro x y he
    simpa only [inv_smul_smul₀ hc.ne'] using congrArg (fun z : Space d => c⁻¹ • z) he
  have hdiff (A E : Set (Space d)) : c • (A \ E) = (c • A) \ (c • E) :=
    Set.image_sdiff hj A E
  constructor
  · obtain ⟨U, _, hU, hUB⟩ := hm.exists_measurable_superset_ae_eq
    apply (hU.const_smul_of_ne_zero hc.ne').nullMeasurableSet.congr
    rcases ae_eq_set.mp hUB with ⟨ha, hb⟩
    rw [ae_eq_set, ← hdiff, ← hdiff, hmeasure_pos_smul k hc, hmeasure_pos_smul k hc, ha, hb]
    simp
  · refine ⟨D, fun i x => c • f i x, ?_, ?_⟩
    · intro i
      obtain ⟨M, hM⟩ := hL i
      exact ⟨‖c‖₊ * M, (lipschitzWith_smul c).comp_lipschitzOnWith hM⟩
    · have himg (i : ℕ) : (fun x => c • f i x) '' D i = c • (f i '' D i) :=
        (Set.image_image _ _ _).symm
      simp only [himg, ← Set.smul_set_iUnion, ← hdiff, hmeasure_pos_smul k hc, hnull, mul_zero]

/-- Dilation preserves incidences with every line. -/
theorem BlocksLines.pos_smul {d : ℕ} {K B : Set (Space d)} (hb : BlocksLines K B)
    (c : ℝ) : BlocksLines (c • K) (c • B) := by
  rintro _ ⟨x, hx, rfl⟩ v hv
  obtain ⟨t, ht⟩ := hb x hx v hv
  exact ⟨c * t, x + t • v, ht, by simp [smul_add, smul_smul]⟩

private theorem barrierInf_as_iInf {d : ℕ} (K : Set (Space d)) :
    barrierInf K = ⨅ B : {B : Set (Space d) // Rectifiable (d - 1) B ∧ BlocksLines K B},
      hmeasure (d - 1) B.val := by
  apply le_antisymm
  · apply le_iInf
    rintro ⟨B, hr, hb⟩
    exact sInf_le ⟨B, hr, hb, rfl⟩
  · apply le_sInf
    rintro _ ⟨B, hr, hb, rfl⟩
    exact iInf_le (fun B : {B : Set (Space d) // Rectifiable (d - 1) B ∧ BlocksLines K B} =>
      hmeasure (d - 1) B.val) ⟨B, hr, hb⟩

/-- Exact homogeneity of the unrestricted infimum in every dimension and
at every positive scale. The proof permits an empty competitor class, infinite
measure and nonattainment of the infimum. -/
theorem barrierInf_pos_smul {d : ℕ} {c : ℝ} (hc : 0 < c) (K : Set (Space d)) :
    barrierInf (c • K) = (ENNReal.ofReal c) ^ (d - 1) * barrierInf K := by
  have upper {b : ℝ} (hb : 0 < b) (L : Set (Space d)) :
      barrierInf (b • L) ≤ (ENNReal.ofReal b) ^ (d - 1) * barrierInf L := by
    conv_rhs => rw [barrierInf_as_iInf]
    rw [ENNReal.mul_iInf_of_ne (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hb).ne')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    apply le_iInf
    rintro ⟨B, hrect, hopaque⟩
    exact sInf_le ⟨b • B, hrect.pos_smul hb, hopaque.pos_smul b, hmeasure_pos_smul _ hb _⟩
  refine le_antisymm (upper hc K) ?_
  have hback := upper (inv_pos.mpr hc) (c • K)
  rw [inv_smul_smul₀ hc.ne'] at hback
  calc
    _ ≤ (ENNReal.ofReal c) ^ (d - 1) *
        ((ENNReal.ofReal c⁻¹) ^ (d - 1) * barrierInf (c • K)) :=
      mul_le_mul_of_nonneg_left hback bot_le
    _ = _ := by
      rw [← mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne']
      simp

open scoped InnerProductSpace

private theorem nearest_nonexpansive {d : ℕ} (x y a b : Space d)
    (ha : ⟪x - a, b - a⟫_ℝ ≤ 0) (hb : ⟪y - b, a - b⟫_ℝ ≤ 0) :
    dist a b ≤ dist x y := by
  have hneg : 0 ≤ ⟪x - a, a - b⟫_ℝ := by
    rw [← neg_sub b a, inner_neg_right]
    linarith
  have hdecomp : x - y = (x - a) - (y - b) + (a - b) := by abel
  have hi : ‖a - b‖ ^ 2 ≤ ⟪x - y, a - b⟫_ℝ := by
    rw [hdecomp, inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq]
    linarith
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hz : ‖a - b‖ = 0
  · rw [hz]; exact norm_nonneg _
  · have hp := lt_of_le_of_ne (norm_nonneg (a - b)) (Ne.symm hz)
    rw [pow_two] at hi
    exact (le_of_mul_le_mul_right (hi.trans (real_inner_le_norm _ _)) hp)

/-- Projection onto an inner convex compact set takes the outer frontier
onto a set containing the inner frontier. The map is 1-Lipschitz on all
of Euclidean space. -/
theorem frontier_contraction {d : ℕ} {K L : Set (Space d)}
    (hK : IsCompact K) (hn : K.Nonempty) (hc : Convex ℝ K)
    (hL : IsCompact L) (hKL : K ⊆ L) :
    ∃ P : Space d → Space d, LipschitzWith 1 P ∧ frontier K ⊆ P '' frontier L := by
  classical
  choose P hmem hmin using exists_norm_eq_iInf_of_complete_convex hn hK.isComplete hc
  have hnrm (x z : Space d) (hz : z ∈ K) : ⟪x - P x, z - P x⟫_ℝ ≤ 0 :=
    ((norm_eq_iInf_iff_real_inner_le_zero hc (hmem x)).mp (hmin x)) z hz
  have lip : LipschitzWith 1 P := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa using nearest_nonexpansive x y (P x) (P y) (hnrm x _ (hmem y)) (hnrm y _ (hmem x))
  have fixed (p : Space d) (hp : p ∈ K) : P p = p := by
    have ht := nearest_nonexpansive p p (P p) p (hnrm p _ hp) (by simp)
    exact dist_le_zero.mp (by simpa only [dist_self] using ht)
  have exterior : P '' Kᶜ ⊆ P '' frontier L := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ≠ P y := by
      intro he
      apply hy
      rw [he]
      exact hmem y
    let ray : ℝ≥0 → Space d := fun t => P y + (t : ℝ) • (y - P y)
    have hcont : Continuous ray := by dsimp [ray]; fun_prop
    have hproper : ray ⁻¹' L ≠ Set.univ := by
      obtain ⟨R, hR, hball⟩ := hL.isBounded.subset_closedBall_lt 0 (P y)
      have hdir : 0 < ‖y - P y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy')
      let t : ℝ≥0 := ⟨(R + 1) / ‖y - P y‖, by positivity⟩
      intro he
      have ht : ray t ∈ L := (Set.eq_univ_iff_forall.mp he) t
      have hbad := Metric.mem_closedBall.mp (hball ht)
      have heq : dist (ray t) (P y) = R + 1 := by
        change dist (P y + (t : ℝ) • (y - P y)) (P y) = R + 1
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have ht0 : 0 ≤ (t : ℝ) := t.val_nonneg
        rw [abs_of_nonneg ht0]
        exact div_mul_cancel₀ _ hdir.ne'
      linarith
    have hne : (ray ⁻¹' L).Nonempty := ⟨0, by simpa [ray] using hKL (hmem y)⟩
    obtain ⟨t, ht⟩ := nonempty_frontier_iff.mpr ⟨hne, hproper⟩
    have hnormalt : ⟪ray t - P y, P (ray t) - P y⟫_ℝ ≤ 0 := by
      dsimp [ray]
      rw [add_sub_cancel_left, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos t.val_nonneg (hnrm y _ (hmem _))
    have htfix := nearest_nonexpansive (ray t) (ray t) (P (ray t)) (P y)
      (hnrm _ _ (hmem y)) hnormalt
    exact ⟨ray t, hcont.frontier_preimage_subset L ht, dist_le_zero.mp (by simpa only [dist_self]
      using htfix)⟩
  have hfrontK : frontier K ⊆ K := by
    simpa only [hK.isClosed.closure_eq] using (frontier_subset_closure : frontier K ⊆ closure K)
  have hfrontL : frontier L ⊆ L := by
    simpa only [hL.isClosed.closure_eq] using (frontier_subset_closure : frontier L ⊆ closure L)
  have hclosed := ((hL.of_isClosed_subset isClosed_frontier hfrontL).image lip.continuous).isClosed
  refine ⟨P, lip,?_⟩
  intro x hx
  have hx' : x ∈ closure Kᶜ := ((show x ∈ closure K ∩ closure Kᶜ by
    simpa only [frontier_eq_closure_inter_closure] using hx)).2
  have hm : P x ∈ closure (P '' Kᶜ) :=
    image_closure_subset_closure_image lip.continuous ⟨x, hx', rfl⟩
  rw [← fixed x (hfrontK hx)]
  exact closure_minimal exterior hclosed hm

/-- Monotonicity of boundary Hausdorff measure for nested compact convex
bodies, in fact for every measured dimension and compact outer set. -/
theorem hmeasure_frontier_mono {d : ℕ} (k : ℕ) {K L : Set (Space d)}
    (hK : IsCompact K) (hn : K.Nonempty) (hc : Convex ℝ K)
    (hL : IsCompact L) (hKL : K ⊆ L) :
    hmeasure k (frontier K) ≤ hmeasure k (frontier L) := by
  obtain ⟨P, hlip, hcovers⟩ := frontier_contraction hK hn hc hL hKL
  calc
    _ ≤ hmeasure k (P '' frontier L) := measure_mono hcovers
    _ ≤ _ := by
      simp only [hmeasure, Measure.euclideanHausdorffMeasure_def, smul_apply,
        ENNReal.smul_def, smul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ bot_le
      simpa using hlip.hausdorffMeasure_image_le (Nat.cast_nonneg k) (frontier L)

/-- The Euclidean circle gives a finite-cost admissible planar barrier. -/
theorem planar_circle_finite_rectifiable {R : ℝ} (hr : 0 < R) :
    Rectifiable 1 (Metric.sphere (0 : Space 2) R) ∧
    hmeasure 1 (Metric.sphere (0 : Space 2) R) ≠ ⊤ := by
  let U := Complex.orthonormalBasisOneI.repr
  let E := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  let I := Set.Ioc (0 : ℝ) (2 * Real.pi)
  let G : Space 1 → Space 2 := fun x => U (circleMap 0 R (E.symm x))
  have hcircle : LipschitzWith ‖R‖₊ (circleMap 0 R) := by
    exact lipschitzWith_circleMap 0 R
  have hG : LipschitzWith ‖R‖₊ G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (U (circleMap 0 R (E.symm x))) (U (circleMap 0 R (E.symm y))) ≤ _
    rw [U.isometry.dist_eq]
    have hi : dist (E.symm x) (E.symm y) = dist x y := E.symm.isometry.dist_eq x y
    calc
      _ ≤ (‖R‖₊ : ℝ) * dist (E.symm x) (E.symm y) := hcircle.dist_le_mul _ _
      _ = _ := congrArg ((‖R‖₊ : ℝ) * ·) hi
  have he : G '' (E '' I) = Metric.sphere (0 : Space 2) R := by
    calc
      _ = U '' (circleMap 0 R '' I) := by simp [G, Set.image_image]
      _ = U '' Metric.sphere (0 : ℂ) R := by rw [show I = Set.Ioc 0 (2 * Real.pi) from rfl,
        image_circleMap_Ioc, abs_of_pos hr]
      _ = _ := by simp
  refine ⟨⟨Metric.isClosed_sphere.measurableSet.nullMeasurableSet, fun _ => E '' I,
    fun _ => G, fun _ => ⟨_, hG.lipschitzOnWith⟩, ?_⟩, ?_⟩
  · simp only [he, Set.iUnion_const, Set.sdiff_self, measure_empty]
  · have hraw : (Measure.hausdorffMeasure (1 : ℝ)) (E '' I) ≠ ⊤ := by
      have hcpt := (isCompact_Icc.image E.continuous :
        IsCompact (E '' Set.Icc 0 (2 * Real.pi)))
      have hhaar : IsAddHaarMeasure (Measure.hausdorffMeasure (1 : ℝ) : Measure (Space 1)) := by
        simpa using (inferInstance : IsAddHaarMeasure
          (Measure.hausdorffMeasure (Module.finrank ℝ (Space 1) : ℝ) : Measure (Space 1)))
      let := hhaar
      exact ne_top_of_le_ne_top hcpt.measure_ne_top (measure_mono (Set.image_mono
        Set.Ioc_subset_Icc_self))
    have him := hG.hausdorffMeasure_image_le (zero_le_one' ℝ) (E '' I)
    rw [he] at him
    have hrawFin := ne_top_of_le_ne_top (show (‖R‖₊ : ℝ≥0∞) ^ (1 : ℝ) *
        (Measure.hausdorffMeasure (1 : ℝ)) (E '' I) ≠ ⊤ by
      rw [ENNReal.rpow_one]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hraw) him
    simp only [hmeasure, Measure.euclideanHausdorffMeasure_def, smul_apply,
      ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (by simpa only [Nat.cast_one] using hrawFin)

theorem circle_blocks_ball {d : ℕ} {R : ℝ} (hr : 0 < R) :
    BlocksLines (Metric.closedBall (0 : Space d) R) (Metric.sphere 0 R) := by
  intro x hx v hv
  have hx' : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  let t : ℝ := (R + ‖x‖) / ‖v‖
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have len : ‖t • v‖ = R + ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)
  have ht' : R ≤ ‖x + t • v‖ := by
    have htri := norm_sub_le (x + t • v) x
    rw [add_sub_cancel_left, len] at htri
    linarith
  let f (s : ℝ) := ‖x + s • v‖
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hzero : f 0 ≤ R := by simpa [f] using hx'
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht hcont.continuousOn
    (show R ∈ Set.Icc (f 0) (f t) from ⟨hzero, ht'⟩)
  exact ⟨s, by simpa only [Metric.mem_sphere, dist_zero_right] using hs⟩

/-- Both functionals in the planar Jones deficit are finite on compact
convex bodies. A single enclosing circle suffices for both estimates. -/
theorem finite_planar_costs {K : Set (Space 2)} (hK : IsCompact K) (hn : K.Nonempty)
    (hc : Convex ℝ K) :
    barrierInf K ≠ ⊤ ∧ hmeasure 1 (frontier K) ≠ ⊤ := by
  obtain ⟨R, hR, hencl⟩ := hK.isBounded.subset_closedBall_lt 0 0
  obtain ⟨hr, hfin⟩ := planar_circle_finite_rectifiable hR
  constructor
  · apply ne_top_of_le_ne_top hfin
    apply sInf_le
    exact ⟨Metric.sphere 0 R, hr, fun x hx => circle_blocks_ball hR x (hencl hx), rfl⟩
  · apply ne_top_of_le_ne_top hfin
    have h := hmeasure_frontier_mono 1 hK hn hc (isCompact_closedBall 0 R) hencl
    simpa only [frontier_closedBall _ hR.ne'] using h

/-- In Hausdorff distance less than t, a convex compact containing the unit
ball covers its neighbor upon dilation by 1+t. -/
theorem subset_dilate_of_hausdorff_lt {d : ℕ} (K L : NonemptyCompacts (Space d))
    (hball : Metric.closedBall (0 : Space d) 1 ⊆ (K : Set (Space d)))
    (hc : Convex ℝ (K : Set (Space d))) {t : ℝ} (ht : 0 < t) (hnear : dist L K < t) :
    (L : Set (Space d)) ⊆ (1 + t) • (K : Set (Space d)) := by
  intro p hp
  have fin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded L.nonempty K.nonempty
    L.isCompact.isBounded K.isCompact.isBounded
  obtain ⟨x, hx, hd⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hp
    (show Metric.hausdorffDist (L : Set (Space d)) K < t from hnear) fin
  let v := t⁻¹ • (p - x)
  have hv : v ∈ (K : Set (Space d)) := by
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div]
    exact (div_le_one ht).mpr (by simpa only [←dist_eq_norm] using hd.le)
  have den : 0 < 1 + t := by linarith
  let a := 1 / (1 + t)
  let b := t / (1 + t)
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [den.ne']
  refine ⟨a • x + b • v, hc hx hv (by dsimp [a]; positivity) (by dsimp [b]; positivity) hab, ?_⟩
  have ha : (1 + t) * a = 1 := by dsimp [a]; field_simp [den.ne']
  have hb : (1 + t) * b = t := by dsimp [b]; field_simp [den.ne']
  change (1 + t) • (a • x + b • v) = p
  rw [smul_add, smul_smul, smul_smul, ha, hb, one_smul]
  dsimp only [v]
  rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  abel

/-- Actual convex compact sets with an inner unit disk and fixed outer radius.
The upper radius is arbitrary, so each fixed eccentricity class is covered. -/
def planarBodyClass (R : ℝ) : Set (NonemptyCompacts (Space 2)) :=
  {K | Metric.closedBall (0 : Space 2) 1 ⊆ (K : Set (Space 2)) ∧
       (K : Set (Space 2)) ⊆ Metric.closedBall (0 : Space 2) R ∧ Convex ℝ (K : Set (Space 2))}

private theorem compact_bodyClass (R : ℝ) : IsCompact (planarBodyClass R) := by
  have houter := NonemptyCompacts.isCompact_subsets_of_isCompact
    (isCompact_closedBall (0 : Space 2) R)
  have hinner := NonemptyCompacts.isClosed_supersets (Metric.closedBall (0 : Space 2) 1)
  convert houter.inter_right (hinner.inter (isClosed_convex_nonemptyCompacts (Space 2))) using 1
  ext K
  simp only [planarBodyClass, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

private theorem planar_cost_continuous {F : Set (Space 2) → ℝ≥0∞}
    (hfinite : ∀ K : NonemptyCompacts (Space 2), Convex ℝ (K : Set (Space 2)) → F K ≠ ⊤)
    (hmono : ∀ K L : Set (Space 2), IsCompact K → K.Nonempty → Convex ℝ K →
      IsCompact L → K ⊆ L → F K ≤ F L)
    (hscale : ∀ c : ℝ, 0 < c → ∀ K : Set (Space 2), F (c • K) = ENNReal.ofReal c * F K)
    (R : ℝ) : ContinuousOn (fun K : NonemptyCompacts (Space 2) => (F K).toReal)
      (planarBodyClass R) := by
  rw [Metric.continuousOn_iff]
  intro K hK ε hε
  let t := ε / ((F K).toReal + 1)
  have hd : 0 < (F K).toReal + 1 := by positivity
  have ht : 0 < t := div_pos hε hd
  refine ⟨t, ht, ?_⟩
  intro L hL hdist
  have hcomp (P Q : NonemptyCompacts (Space 2)) (hP : P ∈ planarBodyClass R)
      (hQ : Q ∈ planarBodyClass R) (hPQ : dist Q P < t) :
      (F Q).toReal ≤ (1 + t) * (F P).toReal := by
    have hle := hmono Q ((1 + t) • (P : Set (Space 2))) Q.isCompact Q.nonempty hQ.2.2
      (P.isCompact.image (continuous_const_smul (1 + t)))
      (subset_dilate_of_hausdorff_lt P Q hP.1 hP.2.2 ht hPQ)
    have hs : 0 < 1 + t := by linarith
    rw [hscale _ hs] at hle
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hfinite P hP.2.2)) hle
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le] using hreal
  have h1 := hcomp K L hK hL hdist
  have h2 := hcomp L K hL hK ((dist_comm K L).trans_lt hdist)
  have hsmall : t * (F K).toReal < ε := by
    have he : t * ((F K).toReal + 1) = ε := div_mul_cancel₀ _ hd.ne'
    nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · by_cases hh : (F L).toReal ≤ (F K).toReal
    · have haux := mul_le_mul_of_nonneg_left hh ht.le
      nlinarith
    · linarith
  · nlinarith

/-- Uniformity of strict planar gaps for the actual Hausdorff barrier
infimum and the actual boundary measure. The only mathematical input is
strictness for each individual body in this normalized class. -/
theorem uniform_planar_deficit_of_strict (R : ℝ)
    (hstrict : ∀ K ∈ planarBodyClass R, 0 < planarJonesGap (K : Set (Space 2))) :
    ∃ c : ℝ, 0 < c ∧ ∀ K ∈ planarBodyClass R, c ≤ planarJonesGap (K : Set (Space 2)) := by
  have hB := planar_cost_continuous (F := barrierInf)
    (fun K hc => (finite_planar_costs K.isCompact K.nonempty hc).1)
    (fun _ _ _ _ _ _ h => barrierInf_mono h)
    (fun c hc K => by simpa using barrierInf_pos_smul hc K) R
  have hS := planar_cost_continuous (F := fun K => hmeasure 1 (frontier K))
    (fun K hc => (finite_planar_costs K.isCompact K.nonempty hc).2)
    (fun _ _ hK hn hc hL hKL => hmeasure_frontier_mono 1 hK hn hc hL hKL)
    (fun c hc K => by
      have he : (c • frontier K) = frontier (c • K) :=
        (isHomeomorph_smul₀ hc.ne').image_frontier K
      rw [← he, hmeasure_pos_smul 1 hc, pow_one]) R
  have hs := hS.div_const 2
  exact (compact_bodyClass R).exists_forall_le' (hB.sub hs) hstrict

/-- The actual planar deficit has degree one under a positive dilation. -/
theorem planarJonesGap_pos_smul {c : ℝ} (hc : 0 < c) (K : Set (Space 2)) :
    planarJonesGap (c • K) = c * planarJonesGap K := by
  have hfront : c • frontier K = frontier (c • K) :=
    (isHomeomorph_smul₀ hc.ne').image_frontier K
  unfold planarJonesGap Measure.real
  rw [barrierInf_pos_smul hc, ← hfront, hmeasure_pos_smul 1 hc]
  simp only [Nat.reduceSub, pow_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
  ring

/-- A common inner and outer radius suffice to make a pointwise strict
planar gap uniform. Both radii are measured from the origin of the section
chart, and the bound is uniform in the actual planar body. -/
theorem uniform_planar_deficit_between_disks {r R : ℝ} (hr : 0 < r)
    (hstrict : ∀ K : Set (Space 2), FullBody K → 0 < planarJonesGap K) :
    ∃ g : ℝ, 0 < g ∧ ∀ K : Set (Space 2), IsCompact K → Convex ℝ K →
      Metric.closedBall 0 r ⊆ K → K ⊆ Metric.closedBall 0 R → g ≤ planarJonesGap K := by
  have hpos (K : NonemptyCompacts (Space 2)) (hK : K ∈ planarBodyClass (r⁻¹ * R)) :
      0 < planarJonesGap (K : Set (Space 2)) := by
    refine hstrict _ ⟨K.isCompact, hK.2.2, 0, ?_⟩
    apply interior_mono hK.1
    exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)
  obtain ⟨c, hc, hbound⟩ := uniform_planar_deficit_of_strict (r⁻¹ * R) hpos
  refine ⟨r * c, mul_pos hr hc, ?_⟩
  intro K hk hcK hin hout
  have hn : K.Nonempty := ⟨0, hin (Metric.mem_closedBall_self hr.le)⟩
  let L : NonemptyCompacts (Space 2) :=
    ⟨⟨r⁻¹ • K, hk.image (continuous_const_smul r⁻¹)⟩,
      hn.image (fun x : Space 2 => r⁻¹ • x)⟩
  have hL : L ∈ planarBodyClass (r⁻¹ * R) := by
    refine ⟨?_, ?_, hcK.smul r⁻¹⟩
    · intro x hx
      have hx' : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
      refine ⟨r • x, hin ?_, inv_smul_smul₀ hr.ne' x⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hx' hr.le
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hout hx
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos
        (inv_pos.mpr hr)]
      exact mul_le_mul_of_nonneg_left hx' (inv_pos.mpr hr).le
  have h := hbound L hL
  change c ≤ planarJonesGap (r⁻¹ • K) at h
  rw [planarJonesGap_pos_smul (inv_pos.mpr hr)] at h
  simpa only [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] using mul_le_mul_of_nonneg_left h hr.le

/-- A single averaged coarea identity for a competitor turns a uniform gap on
central planar sections into a lower bound on its actual ambient cost. -/
theorem competitor_gap_of_central_sections {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K B : Set (Space (m + 2))}
    (c : Space (m + 2)) {r R t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hin : Metric.closedBall c r ⊆ K) (hout : K ⊆ Metric.closedBall c R)
    (hstrict : ∀ L : Set (Space 2), FullBody L → 0 < planarJonesGap L)
    (hcentral : ∀ L : Set (Space 2), IsCompact L → Convex ℝ L →
      Metric.closedBall 0 (r / 2) ⊆ L → L ⊆ Metric.closedBall 0 (R + r / 2) → t ≤ planarJonesGap L)
    (chart : Ω → Space m → PlaneChart m) (hcenter : ∀ ω y, dist (chart ω y 0) c ≤ ‖y‖)
    (hb : BlocksLines K B) (F : FixedBodyCoarea μ chart K B) :
    volume.real (Metric.closedBall (0 : Space m) (r / 2)) * t ≤
      (hmeasure (m + 1)).real B - (hmeasure (m + 1)).real (frontier K) / 2 := by
  classical
  let U := Metric.closedBall (0 : Space m) (r / 2)
  let g := volume.real U * t
  have hg : 0 ≤ g := mul_nonneg ENNReal.toReal_nonneg ht.le
  have hdir : ∀ᵐ ω ∂μ, g ≤ ∫ y, sectionExcess K B (chart ω y) := by
    filter_upwards [F.regular, F.inner_integrable] with ω hreg hint
    have hpt : ∀ᵐ y ∂(volume : Measure (Space m)),
        U.indicator (fun _ => t) y ≤ sectionExcess K B (chart ω y) := by
      filter_upwards [hreg] with y hy
      let e := chart ω y
      rcases hy with ⟨hempty, _⟩ | ⟨hbody, hrect, hfinite, _⟩
      · have hmiss : y ∉ U := by
          intro hyU
          have hd : dist (e 0) c ≤ r / 2 := (hcenter ω y).trans (by
            simpa only [U, Metric.mem_closedBall, dist_zero_right] using hyU)
          have hz : (0 : Space 2) ∈ e ⁻¹' K :=
            innerSection_contains_disk e hin hd (Metric.mem_closedBall_self (half_pos hr).le)
          rw [show e ⁻¹' K = ∅ from hempty] at hz
          exact hz
        rw [Set.indicator_of_notMem hmiss]
        simp [sectionExcess, hempty]
      · have hcost : planarJonesGap (e ⁻¹' K) ≤ sectionExcess K B e := by
          unfold planarJonesGap sectionExcess
          apply sub_le_sub_right
          exact ENNReal.toReal_mono hfinite (barrierInf_le_measure hrect (blocksLines_section hb e))
        apply le_trans _ hcost
        by_cases hyU : y ∈ U
        · rw [Set.indicator_of_mem hyU]
          have hd : dist (e 0) c ≤ r / 2 := (hcenter ω y).trans (by
            simpa only [U, Metric.mem_closedBall, dist_zero_right] using hyU)
          apply hcentral _ hbody.1 hbody.2.1 (innerSection_contains_disk e hin hd)
          intro x hx
          apply Metric.mem_closedBall.mpr
          calc
            dist x 0 = dist (e x) (e 0) := (e.isometry.dist_eq _ _).symm
            _ ≤ dist (e x) c + dist c (e 0) := dist_triangle _ _ _
            _ ≤ R + r / 2 := add_le_add (Metric.mem_closedBall.mp (hout hx))
              ((dist_comm c (e 0)).trans_le hd)
        · rw [Set.indicator_of_notMem hyU]
          exact (hstrict _ hbody).le
    have hnon : ∀ᵐ y ∂(volume : Measure (Space m)), 0 ≤ U.indicator (fun _ => t) y := by
      apply ae_of_all
      intro y
      by_cases hy : y ∈ U <;> simp [hy, ht.le]
    have hi := integral_mono_of_nonneg hnon hint hpt
    have hmeas : MeasurableSet U := Metric.isClosed_closedBall.measurableSet
    simpa only [integral_indicator hmeas, setIntegral_const, smul_eq_mul, g] using hi
  have h := integral_mono_ae (integrable_const g) F.outer_integrable hdir
  rw [F.coarea] at h
  exact unnormalizeGap _ _ _ _ F.pos F.le_one hg (by simpa using h)

/-- In a fixed body, pointwise planar strictness suffices for a uniform gap
over every finite-area rectifiable barrier. A central ball of offsets supplies
a common compact family of sections. This argument needs no rate for the
planar gap as the aspect ratio varies. -/
theorem fullBody_exists_gap_of_planar_strict_and_coarea {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K : Set (Space (m + 2))}
    (hK : FullBody K) (hS : hmeasure (m + 1) (frontier K) ≠ ⊤)
    (hstrict : ∀ L : Set (Space 2), FullBody L → 0 < planarJonesGap L)
    (hcharts : ∀ c : Space (m + 2), ∃ chart : Ω → Space m → PlaneChart m,
      (∀ ω y, dist (chart ω y 0) c ≤ ‖y‖) ∧
      ∀ B : Set (Space (m + 2)), Rectifiable (m + 1) B → BlocksLines K B →
        hmeasure (m + 1) B ≠ ⊤ → Nonempty (FixedBodyCoarea μ chart K B)) :
    ∃ g : ℝ, 0 < g ∧
      hmeasure (m + 1) (frontier K) / 2 + ENNReal.ofReal g ≤ barrierInf K := by
  classical
  obtain ⟨c, r, R, hr, _, hin, hout⟩ := fullBody_ball_radii hK
  obtain ⟨chart, hcenter, hslices⟩ := hcharts c
  obtain ⟨t, ht, hcentral⟩ := uniform_planar_deficit_between_disks (R := R + r / 2)
    (half_pos hr) hstrict
  let U := Metric.closedBall (0 : Space m) (r / 2)
  let g := volume.real U * t
  have hvol : 0 < volume.real U := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume (0 : Space m) (half_pos hr)).ne'
    measure_closedBall_lt_top.ne
  have hg : 0 < g := mul_pos hvol ht
  refine ⟨g, hg,?_⟩
  have hdim : m + 2 - 1 = m + 1 := by omega
  suffices h : hmeasure (m + 2 - 1) (frontier K) / 2 + ENNReal.ofReal g ≤ barrierInf K by
    simpa only [hdim] using h
  apply barrierInf_lower_of_finite hg.le (by simpa only [hdim] using hS)
  intro B hrB hb hf
  rw [hdim] at hrB hf ⊢
  obtain ⟨F⟩ := hslices B hrB hb hf
  exact competitor_gap_of_central_sections μ c hr ht hin hout hstrict hcentral chart hcenter hb F

end OpaqueSets
