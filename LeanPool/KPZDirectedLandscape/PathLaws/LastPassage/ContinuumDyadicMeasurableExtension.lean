/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicLandscapeLawInterface
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.CompactBoxPathGluing
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.Extension

/-! # Continuum dyadic measurable extension -/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace PathLaws.DL

local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}
local notation "Y" => {v : Fin 4 → ℝ // 0 < v 3}

local instance : LocallyCompactSpace X :=
  (isOpen_lt (continuous_apply (2 : Fin 4))
    (continuous_apply (3 : Fin 4))).isLocallyClosed.locallyCompactSpace

/-- The duration chart used in the Lean construction of the extension asserted
at DOV lines 2680 and 2735. Its coordinates are the two
spatial points, start time, and positive duration. -/
def strictTimeDurationHomeomorph : X ≃ₜ {v : Fin 4 → ℝ // 0 < v 3} where
  toFun z := ⟨![z.val 0, z.val 1, z.val 2, z.val 3 - z.val 2], by
    simpa using sub_pos.mpr z.property⟩
  invFun v := ⟨![v.val 0, v.val 1, v.val 2, v.val 2 + v.val 3], by
    simpa using lt_add_of_pos_right (v.val 2) v.property⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp
  right_inv v := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun p : X => p.val 0)
      exact (continuous_apply _).comp continuous_subtypeVal
    · change Continuous (fun p : X => p.val 1)
      exact (continuous_apply _).comp continuous_subtypeVal
    · change Continuous (fun p : X => p.val 2)
      exact (continuous_apply _).comp continuous_subtypeVal
    · exact ((continuous_apply _).comp continuous_subtypeVal).sub
        ((continuous_apply _).comp continuous_subtypeVal)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun p : {v : Fin 4 → ℝ // 0 < v 3} => p.val 0)
      exact (continuous_apply _).comp continuous_subtypeVal
    · change Continuous (fun p : {v : Fin 4 → ℝ // 0 < v 3} => p.val 1)
      exact (continuous_apply _).comp continuous_subtypeVal
    · change Continuous (fun p : {v : Fin 4 → ℝ // 0 < v 3} => p.val 2)
      exact (continuous_apply _).comp continuous_subtypeVal
    · exact ((continuous_apply _).comp continuous_subtypeVal).add
        ((continuous_apply _).comp continuous_subtypeVal)

/-- The rational spatial and strict dyadic time sample indices used for the
extension at DOV lines 2680 and 2735. -/
abbrev DyadicSpatialCore := (ℚ × ℚ) × DyadicInterval

/-- Countability of the rational spatial and strict dyadic time core used in
the Lean extension at DOV lines 2680 and 2735. -/
theorem countable_dyadicSpatialCore : Countable DyadicSpatialCore := by
  let : Countable DyadicInterval := countable_dyadicInterval
  infer_instance

/-- Measurability of each sheet-coordinate evaluation on the rational core,
used in the Lean extension at DOV lines 2680 and 2735. -/
theorem measurable_dyadicSpatialCore_eval (p : DyadicSpatialCore) :
    Measurable (fun f : DyadicLandscape => f p.2 ((p.1.1 : ℝ), (p.1.2 : ℝ))) := by
  exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)

/-- The Lean rational-to-whole-sheet step for the extension asserted at DOV lines 2680 and 2735:
agreement at rational spatial pairs
identifies a continuous sheet at every spatial point. -/
theorem continuumLandscapeSlab_eq_of_rat (g : C(X, ℝ)) (f : DyadicLandscape)
    (I : DyadicInterval)
    (h : ∀ x y : ℚ, continuumLandscapeSlab I.val.1.val I.val.2.val I.property g
      ((x : ℝ), (y : ℝ)) = f I ((x : ℝ), (y : ℝ))) :
    continuumLandscapeSlab I.val.1.val I.val.2.val I.property g = f I := by
  -- Rational pairs are dense, and both sheet evaluations are continuous.
  apply ContinuousMap.ext
  intro p
  have hd : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have he := hd.equalizer (continuumLandscapeSlab I.val.1.val I.val.2.val I.property g).continuous
    (f I).continuous (by
      funext q
      exact h q.1 q.2)
  exact congrFun he p

local notation "R[" m "]" => ((2 : ℝ) ^ (m + 1))
local notation "lo[" m "," j "]" => (ite (j = (3 : Fin 4)) (R[m])⁻¹ (-(R[m])))

/-- The nested closed duration boxes used in the Lean compact uniform continuity
step for the extension asserted at DOV lines 2680 and 2735.
The fourth coordinate is duration. -/
noncomputable def strictTimeDurationBox (m : ℕ) : Set Y :=
  Subtype.val ⁻¹' Icc (fun j => lo[m, j]) (fun _ => R[m])

theorem strictTimeDurationBox_mono : Monotone strictTimeDurationBox := by
  intro m n hmn v hv
  have hR : R[m] ≤ R[n] := pow_right_mono₀ (by norm_num) (Nat.succ_le_succ hmn)
  have hlo (j : Fin 4) : lo[n, j] ≤ lo[m, j] := by
    by_cases hj : j = 3
    · simpa only [hj, ite_true] using inv_anti₀ (by positivity : 0 < R[m]) hR
    · simpa only [hj, ite_false] using neg_le_neg hR
  exact ⟨fun j => (hlo j).trans (hv.1 j), fun j => (hv.2 j).trans hR⟩

/-- Every strict-time point lies in a box interior in the Lean construction of
the extension asserted at DOV lines 2680 and 2735. -/
theorem strictTimeDurationBox_interior_cover (v : Y) :
    ∃ m, v ∈ interior (strictTimeDurationBox m) := by
  -- Make the radius larger than the coordinate norm and the reciprocal duration.
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt
    (max ‖v.val‖ (v.val 3)⁻¹) (by norm_num : (1 : ℝ) < 2)
  have hR : (2 : ℝ) ^ m ≤ R[m] := pow_right_mono₀ (by norm_num) (Nat.le_succ m)
  have hn := (le_max_left ‖v.val‖ (v.val 3)⁻¹).trans_lt (hm.trans_le hR)
  have hd := (le_max_right ‖v.val‖ (v.val 3)⁻¹).trans_lt (hm.trans_le hR)
  let U : Set (Fin 4 → ℝ) := univ.pi fun j => Ioo (lo[m, j]) (R[m])
  have hU : IsOpen U := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hvU : v.val ∈ U := by
    intro j _
    have hj : |v.val j| < R[m] :=
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v.val j : |v.val j| ≤
            ‖v.val‖).trans_lt hn
    refine ⟨?_, (abs_lt.mp hj).2⟩
    by_cases hj3 : j = 3
    · subst j
      simpa only [ite_true] using (inv_lt_comm₀ (by positivity) v.property).2 hd
    · simpa only [hj3, ite_false] using (abs_lt.mp hj).1
  -- Strict bounds give a neighborhood within the closed box.
  refine ⟨m, mem_interior_iff_mem_nhds.mpr ?_⟩
  refine mem_of_superset ((hU.preimage continuous_subtypeVal).mem_nhds hvU) ?_
  intro w hw
  change w.val ∈ U at hw
  exact ⟨fun j => (hw j (mem_univ j)).1.le, fun j => (hw j (mem_univ j)).2.le⟩

/-- The duration-coordinate image of the rational spatial and strict dyadic
time core used in the Lean extension at DOV lines 2680 and 2735. -/
def dyadicSpatialCorePoint (p : DyadicSpatialCore) : Y :=
  strictTimeDurationHomeomorph
    (continuumMetricPoint p.1.1 p.1.2 p.2.val.1.val p.2.val.2.val p.2.property)

/-- In the duration chart constructed in Lean for the extension at DOV lines 2680 and 2735, a core
point has duration equal to end
time minus start time. -/
theorem dyadicSpatialCorePoint_val (p : DyadicSpatialCore) :
    (dyadicSpatialCorePoint p).val =
      ![(p.1.1 : ℝ), (p.1.2 : ℝ), p.2.val.1.val, p.2.val.2.val - p.2.val.1.val] := by
  simp [dyadicSpatialCorePoint, strictTimeDurationHomeomorph, continuumMetricPoint]

/-- Injectivity of the rational-core map into duration coordinates, proved in
Lean for the extension at DOV lines 2680 and 2735. -/
theorem dyadicSpatialCorePoint_injective : Function.Injective dyadicSpatialCorePoint := by
  intro p q hpq
  have h := congrArg Subtype.val (strictTimeDurationHomeomorph.injective hpq)
  change ![(p.1.1 : ℝ), (p.1.2 : ℝ), p.2.val.1.val, p.2.val.2.val] =
    ![(q.1.1 : ℝ), (q.1.2 : ℝ), q.2.val.1.val, q.2.val.2.val] at h
  have hx : (p.1.1 : ℝ) = q.1.1 := congrFun h 0
  have hy : (p.1.2 : ℝ) = q.1.2 := congrFun h 1
  have ht : p.2.val.1.val = q.2.val.1.val := congrFun h 2
  have hs : p.2.val.2.val = q.2.val.2.val := congrFun h 3
  exact Prod.ext (Prod.ext (Rat.cast_injective hx) (Rat.cast_injective hy))
    (Subtype.ext (Prod.ext (Subtype.ext ht) (Subtype.ext hs)))

/-- The rational spatial and strict dyadic time core restricted to a duration
box, with the box metric, for the Lean extension at DOV lines 2680 and 2735. -/
def dyadicSpatialCoreBox (m : ℕ) : Set (strictTimeDurationBox m) :=
  Subtype.val ⁻¹' range dyadicSpatialCorePoint

/-- Evaluate the dyadic field at the index represented by a box core point,
using the Lean measurable core evaluations for the extension at DOV lines 2680 and 2735. -/
noncomputable def dyadicSpatialCoreBoxEval (m : ℕ) (v : dyadicSpatialCoreBox m)
    (f : DyadicLandscape) : ℝ :=
  let p := (Equiv.ofInjective dyadicSpatialCorePoint dyadicSpatialCorePoint_injective).symm
    ⟨v.val.val, v.property⟩
  f p.2 ((p.1.1 : ℝ), (p.1.2 : ℝ))

/-- The box evaluation recovers the indexed sheet evaluation in the Lean core
representation for the extension at DOV lines 2680 and 2735. -/
theorem dyadicSpatialCoreBoxEval_eq (m : ℕ) (p : DyadicSpatialCore)
    (hp : dyadicSpatialCorePoint p ∈ strictTimeDurationBox m) (f : DyadicLandscape) :
    dyadicSpatialCoreBoxEval m ⟨⟨dyadicSpatialCorePoint p, hp⟩, mem_range_self p⟩ f =
      f p.2 ((p.1.1 : ℝ), (p.1.2 : ℝ)) := by
  simp only [dyadicSpatialCoreBoxEval, Equiv.ofInjective_symm_apply]

/-- Round a real coordinate downward to a rational point on the level-`k` dyadic mesh. -/
noncomputable def dyadicMeshFloor (k : ℕ) (x : ℝ) : ℚ :=
  (⌊(2 : ℝ) ^ k * x⌋ : ℚ) / (2 : ℚ) ^ k

theorem dyadicMeshFloor_cast (k : ℕ) (x : ℝ) :
    (dyadicMeshFloor k x : ℝ) = (⌊(2 : ℝ) ^ k * x⌋ : ℝ) / (2 : ℝ) ^ k := by
  simp [dyadicMeshFloor]

theorem dyadicMeshFloor_mono (k : ℕ) :
    Monotone (fun x => (dyadicMeshFloor k x : ℝ)) := by
  intro a b hab
  change (dyadicMeshFloor k a : ℝ) ≤ (dyadicMeshFloor k b : ℝ)
  rw [dyadicMeshFloor_cast, dyadicMeshFloor_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Int.floor_mono (mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ (2 : ℝ) ^ k))

theorem dyadicMeshFloor_eq (k : ℕ) (x : ℝ) (a : ℤ)
    (ha : (2 : ℝ) ^ k * x = a) : (dyadicMeshFloor k x : ℝ) = x := by
  rw [dyadicMeshFloor_cast, ha, Int.floor_intCast, ← ha]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem tendsto_dyadicMeshFloor (x : ℝ) :
    Tendsto (fun k => (dyadicMeshFloor k x : ℝ)) atTop (𝓝 x) := by
  -- The floor gives a lower approximation with error at most one mesh.
  have hmesh : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hlo : Tendsto (fun k : ℕ => x - ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 x) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hmesh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro k
    change x - ((2 : ℝ) ^ k)⁻¹ ≤ (dyadicMeshFloor k x : ℝ)
    rw [dyadicMeshFloor_cast]
    apply (le_div_iff₀ (by positivity)).2
    have h := Int.sub_one_lt_floor ((2 : ℝ) ^ k * x)
    have hinv : ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k = 1 :=
      inv_mul_cancel₀ (by positivity)
    nlinarith only [h, hinv]
  · intro k
    change (dyadicMeshFloor k x : ℝ) ≤ x
    rw [dyadicMeshFloor_cast]
    apply (div_le_iff₀ (by positivity)).2
    rw [mul_comm x]
    exact Int.floor_le _

theorem dyadicMeshFloor_mem_dyadic (k : ℕ) (x : ℝ) :
    ∃ a : ℤ, (2 : ℝ) ^ k * (dyadicMeshFloor k x : ℝ) = a := by
  refine ⟨⌊(2 : ℝ) ^ k * x⌋, ?_⟩
  rw [dyadicMeshFloor_cast]
  field_simp

theorem dyadicMeshFloor_mem_bounds (m n : ℕ) (v : strictTimeDurationBox m)
    (j : Fin 4) :
    lo[m, j] ≤ (dyadicMeshFloor (m + 1 + n) (v.val.val j) : ℝ) ∧
      (dyadicMeshFloor (m + 1 + n) (v.val.val j) : ℝ) ≤ R[m] := by
  -- At this level both ends of every coordinate interval are mesh points.
  let k := m + 1 + n
  have hu : (2 : ℝ) ^ k * R[m] = (↑((2 : ℤ) ^ (k + (m + 1))) : ℝ) := by
    rw [Int.cast_pow, Int.cast_ofNat]
    exact (pow_add (2 : ℝ) k (m + 1)).symm
  have hl : (2 : ℝ) ^ k * (R[m])⁻¹ = (↑((2 : ℤ) ^ n) : ℝ) := by
    rw [Int.cast_pow, Int.cast_ofNat, show k = m + 1 + n from rfl, pow_add]
    field_simp
  have hlo : (dyadicMeshFloor k (lo[m, j]) : ℝ) = lo[m, j] := by
    by_cases hj : j = 3
    · simp only [hj, ite_true]
      exact dyadicMeshFloor_eq _ _ _ hl
    · simp only [hj, ite_false]
      apply dyadicMeshFloor_eq _ _ (-((2 : ℤ) ^ (k + (m + 1))))
      rw [mul_neg, Int.cast_neg, hu]
  have hhi := dyadicMeshFloor_eq _ _ _ hu
  -- Floor monotonicity preserves both closed bounds, even at their endpoints.
  exact ⟨hlo.ge.trans (dyadicMeshFloor_mono k (v.property.1 j)),
    (dyadicMeshFloor_mono k (v.property.2 j)).trans hhi.le⟩

/-- Relative density of the rational spatial and strict dyadic time core in
each closed duration box, supplied in Lean for the extension asserted at DOV lines 2680 and 2735. -/
theorem dense_dyadicSpatialCoreBox (m : ℕ) : Dense (dyadicSpatialCoreBox m) := by
  intro v
  let k := fun n : ℕ => m + 1 + n
  let q := fun n (j : Fin 4) => dyadicMeshFloor (k n) (v.val.val j)
  have hb (n : ℕ) : (fun j => (q n j : ℝ)) ∈
      Icc (fun j => lo[m, j]) (fun _ => R[m]) :=
    ⟨fun j => (dyadicMeshFloor_mem_bounds m n v j).1,
      fun j => (dyadicMeshFloor_mem_bounds m n v j).2⟩
  have hd (n : ℕ) : 0 < (q n 3 : ℝ) := by
    have hlo : 0 < lo[m, (3 : Fin 4)] := by simp only [ite_true]; positivity
    exact hlo.trans_le ((hb n).1 3)
  let w : ℕ → strictTimeDurationBox m := fun n => ⟨⟨fun j => (q n j : ℝ), hd n⟩, hb n⟩
  -- One mesh supplies the two spatial values, the start, and the duration.
  -- Adding start and duration gives a strict dyadic interval on that same mesh.
  have hw (n : ℕ) : w n ∈ dyadicSpatialCoreBox m := by
    obtain ⟨a, ha⟩ := dyadicMeshFloor_mem_dyadic (k n) (v.val.val 2)
    obtain ⟨b, hb'⟩ := dyadicMeshFloor_mem_dyadic (k n) (v.val.val 3)
    let t : DyadicClock := ⟨q n 2, k n, a, ha⟩
    let s : DyadicClock := ⟨(q n 2 : ℝ) + (q n 3 : ℝ), k n, a + b, by
      rw [mul_add, Int.cast_add, ha, hb']⟩
    let p : DyadicSpatialCore := ((q n 0, q n 1), ⟨(t, s), lt_add_of_pos_right _ (hd n)⟩)
    refine ⟨p, Subtype.ext ?_⟩
    rw [dyadicSpatialCorePoint_val]
    funext j
    fin_cases j <;> simp [p, t, s, w]
  -- The refined floors converge in each coordinate and hence in the box subtype.
  have hk : Tendsto k atTop atTop := by
    simpa only [k, Nat.add_comm (m + 1)] using tendsto_add_atTop_nat (m + 1)
  have hlim : Tendsto w atTop (𝓝 v) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro j
    exact (tendsto_dyadicMeshFloor (v.val.val j)).comp hk
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hw)

private theorem durationBox_compatible (L : ∀ m, C(strictTimeDurationBox m, ℝ))
    (hL : ∀ m n (hmn : m ≤ n) (p : DyadicSpatialCore)
      (hp : dyadicSpatialCorePoint p ∈ strictTimeDurationBox m),
      L m ⟨dyadicSpatialCorePoint p, hp⟩ =
        L n ⟨dyadicSpatialCorePoint p, strictTimeDurationBox_mono hmn hp⟩) :
    PathLaws.Compatible strictTimeDurationBox L := by
  -- Compare the two continuous restrictions on the smaller closed box.
  have hle (m n : ℕ) (hmn : m ≤ n) (v : strictTimeDurationBox m) :
      L m v = L n ⟨v.val, strictTimeDurationBox_mono hmn v.property⟩ := by
    let incl : strictTimeDurationBox m → strictTimeDurationBox n :=
      fun w => ⟨w.val, strictTimeDurationBox_mono hmn w.property⟩
    have hc : Continuous incl := continuous_subtypeVal.subtype_mk _
    have he := (dense_dyadicSpatialCoreBox m).denseRange_subtypeVal.equalizer
      (L m).continuous ((L n).continuous.comp hc) (by
        funext w
        obtain ⟨p, hp⟩ := w.property
        have hpm : dyadicSpatialCorePoint p ∈ strictTimeDurationBox m := hp ▸ w.val.property
        have hw : (⟨dyadicSpatialCorePoint p, hpm⟩ : strictTimeDurationBox m) = w.val :=
          Subtype.ext hp
        change L m w.val = L n (incl w.val)
        rw [← hw]
        exact hL m n hmn p hpm)
    exact congrFun he v
  intro m n v hm hn
  rcases le_total m n with hmn | hnm
  · exact hle m n hmn ⟨v, hm⟩
  · exact (hle n m hnm ⟨v, hn⟩).symm

/-- DOV `L:landscape-S` constructs the dyadic process. Line 2680 selects the
dense rational core and states the uniform-continuity criterion, and line 2735
asserts the continuous extension.
Here the Lean details construct duration coordinates and nested boxes, prove
core countability, measurable evaluations, relative density and compatibility,
then glue the box extensions. On one conull event the result agrees with every
whole dyadic sheet, by the rational-to-whole-sheet argument proved here. The
upstream two-point increment estimate is DOV `L:mod-sk`. -/
theorem exists_measurable_continuumDyadicExtension (P : ProbabilityMeasure DyadicLandscape)
    (huc : ∀ᵐ f ∂P.toMeasure, ∀ m : ℕ,
      UniformContinuous (fun v : dyadicSpatialCoreBox m => dyadicSpatialCoreBoxEval m v f)) :
    ∃ G : DyadicLandscape → C(X, ℝ), Measurable G ∧
      ∀ᵐ f ∂P.toMeasure, ∀ I : DyadicInterval,
        continuumLandscapeSlab I.val.1.val I.val.2.val I.property (G f) = f I := by
  classical
  -- Select one measurable conull subset of the event for all boxes.
  obtain ⟨A, hA, hAm, hAuc⟩ := huc.exists_measurable_mem
  have hmeas (m : ℕ) (v : dyadicSpatialCoreBox m) :
      Measurable (dyadicSpatialCoreBoxEval m v) :=
    measurable_dyadicSpatialCore_eval
      ((Equiv.ofInjective dyadicSpatialCorePoint dyadicSpatialCorePoint_injective).symm
        ⟨v.val.val, v.property⟩)
  -- Extend on each closed box, using zero on the common exceptional set.
  choose E hEc hEm hEcore hEoff using fun m =>
    PathLaws.exists_measurable_continuous_extension (dense_dyadicSpatialCoreBox m)
      (dyadicSpatialCoreBoxEval m) (hmeas m) hAm (fun f hf => hAuc f hf m)
      (fun _ => (0 : ℝ)) measurable_const
  let L (f : DyadicLandscape) (m : ℕ) : C(strictTimeDurationBox m, ℝ) :=
    ⟨fun v => E m v f, hEc m f⟩
  have hcore (f : DyadicLandscape) (hf : f ∈ A) (m : ℕ) (p : DyadicSpatialCore)
      (hp : dyadicSpatialCorePoint p ∈ strictTimeDurationBox m) :
      L f m ⟨dyadicSpatialCorePoint p, hp⟩ = f p.2 ((p.1.1 : ℝ), (p.1.2 : ℝ)) :=
    (hEcore m ⟨⟨dyadicSpatialCorePoint p, hp⟩, mem_range_self p⟩ f hf).trans
      (dyadicSpatialCoreBoxEval_eq m p hp f)
  -- The two box values agree at every point of the common core. Continuity
  -- extends the agreement across the smaller box, including its faces.
  have hcompat (f : DyadicLandscape) : PathLaws.Compatible strictTimeDurationBox (L f) := by
    apply durationBox_compatible
    intro m n hmn p hp
    by_cases hf : f ∈ A
    · exact (hcore f hf m p hp).trans
        (hcore f hf n p (strictTimeDurationBox_mono hmn hp)).symm
    · exact (hEoff m f hf _).trans (hEoff n f hf _).symm
  -- Glue on the interior cover and return to start/end coordinates.
  let H (f : DyadicLandscape) : C(Y, ℝ) :=
    PathLaws.glue strictTimeDurationBox strictTimeDurationBox_interior_cover ⟨L f, hcompat f⟩
  let G (f : DyadicLandscape) : C(X, ℝ) :=
    (H f).comp ⟨strictTimeDurationHomeomorph, strictTimeDurationHomeomorph.continuous⟩
  have hbox (f : DyadicLandscape) (m : ℕ) (v : strictTimeDurationBox m) :
      H f v.val = L f m v :=
    congrArg (fun g : C(strictTimeDurationBox m, ℝ) => g v)
      (PathLaws.glue_restrict strictTimeDurationBox strictTimeDurationBox_interior_cover
        ⟨L f, hcompat f⟩ m)
  refine ⟨G, ContinuousMap.measurable_iff_eval.mpr ?_, ?_⟩
  · -- For each fixed point use one fixed box, independently of the sample.
    intro z
    obtain ⟨m, hm⟩ := strictTimeDurationBox_interior_cover (strictTimeDurationHomeomorph z)
    let v : strictTimeDurationBox m := ⟨strictTimeDurationHomeomorph z, interior_subset hm⟩
    have he : (fun f => G f z) = E m v := funext fun f => hbox f m v
    rw [he]
    exact hEm m v
  · -- On the same event, recover every whole sheet from its rational evaluations.
    filter_upwards [hA] with f hf
    intro I
    apply continuumLandscapeSlab_eq_of_rat
    intro x y
    let p : DyadicSpatialCore := ((x, y), I)
    obtain ⟨m, hm⟩ := strictTimeDurationBox_interior_cover (dyadicSpatialCorePoint p)
    have hp := interior_subset hm
    exact (hbox f m ⟨dyadicSpatialCorePoint p, hp⟩).trans (hcore f hf m p hp)

end PathLaws.DL
