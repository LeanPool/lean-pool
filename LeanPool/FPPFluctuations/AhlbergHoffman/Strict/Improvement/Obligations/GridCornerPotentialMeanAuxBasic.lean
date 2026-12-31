/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingVertexSpecAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeTranslateAuxBasic
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Convex.Basic

/-!
# Deterministic helpers for `gridCorner_potential_mean`

Source: Part V, Section 7 ("Integer translations in these coordinates preserve the joint law and the
row mesh"), Part V, Section 7.1.

* `exists_lattice_period`: for `q` a common denominator of the coordinates of `A, B`, the vectors
`nA, nB` are lattice
  vectors whenever `q ∣ n`.
* `gridRoad_false`, `gridRoad_true`: on such scales the rounding of the origin of a grid road is
exact.
* `stripEdges_add_period`: the strip of a nominal line does not move under a lattice translation
along the line.
* `finite_ball`: a bounded set of scaled lattice points is finite.
* `sInf_image_add`: the least element of a translated set of integers.
* `crossing_vertex_transfer`: the canonical vertex of two copies in a world is the translate of the
canonical vertex
  of two comparable copies in another world, when the walks agree up to re-indexing and a lattice
  translation.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.GridCornerPotentialMeanAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### Lattice periods of the two road directions -/

theorem exists_int_mul_eq (q : ℚ) (n : ℕ) (h : q.den ∣ n) : ∃ z : ℤ, (n : ℝ) * (q : ℝ) = z := by
  obtain ⟨m, rfl⟩ := h
  refine ⟨m * q.num, ?_⟩
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [Rat.cast_def]
  push_cast
  field_simp

theorem rational_directionA (g : RoadGeometry f) (i : Fin 2) :
    ∃ q : ℚ, directionA g i = (q : ℝ) := by
  obtain ⟨a, ha⟩ := g.rational_basis 0 i
  obtain ⟨b, hb⟩ := g.rational_basis 1 i
  refine ⟨a + g.s * b, ?_⟩
  simp only [directionA, frameV, frameW, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha, hb,
    Rat.cast_add, Rat.cast_mul]

theorem rational_directionB (g : RoadGeometry f) (i : Fin 2) :
    ∃ q : ℚ, directionB g i = (q : ℝ) := by
  obtain ⟨a, ha⟩ := g.rational_basis 1 i
  obtain ⟨b, hb⟩ := g.rational_basis 0 i
  refine ⟨a + g.s * b, ?_⟩
  simp only [directionB, frameV, frameW, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha, hb,
    Rat.cast_add, Rat.cast_mul]

/-- On the scales divisible by `q`, `nA` and `nB` are lattice vectors. -/
theorem exists_lattice_period (g : RoadGeometry f) :
    ∃ q : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) →
      ∃ a b : ℤ × ℤ, toPlane a = (n : ℝ) • directionA g ∧ toPlane b = (n : ℝ) • directionB g := by
  choose qA hqA using rational_directionA g
  choose qB hqB using rational_directionB g
  refine ⟨⟨(qA 0).den * (qA 1).den * (qB 0).den * (qB 1).den, by
    have := (qA 0).den_pos
    have := (qA 1).den_pos
    have := (qB 0).den_pos
    have := (qB 1).den_pos
    positivity⟩, fun n hn => ?_⟩
  have hn' : (qA 0).den * (qA 1).den * (qB 0).den * (qB 1).den ∣ (n : ℕ) := hn
  obtain ⟨a0, ha0⟩ := exists_int_mul_eq (qA 0) n
    ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _).trans hn')
  obtain ⟨a1, ha1⟩ := exists_int_mul_eq (qA 1) n
    ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _).trans hn')
  obtain ⟨b0, hb0⟩ := exists_int_mul_eq (qB 0) n
    ((dvd_mul_of_dvd_left (dvd_mul_left _ _) _).trans hn')
  obtain ⟨b1, hb1⟩ := exists_int_mul_eq (qB 1) n ((dvd_mul_left _ _).trans hn')
  refine ⟨(a0, a1), (b0, b1), ?_, ?_⟩
  · ext i
    fin_cases i
    · simp [toPlane, ← ha0, hqA]
    · simp [toPlane, ← ha1, hqA]
  · ext i
    fin_cases i
    · simp [toPlane, ← hb0, hqB]
    · simp [toPlane, ← hb1, hqB]

/-! ### Exact rounding of the origins of the grid roads -/

theorem latticeFloor_int_smul (n : ℕ+) (v : Plane) (w : ℤ × ℤ) (hw : toPlane w = (n : ℝ) • v)
    (i : ℤ) : latticeFloor ((n : ℝ) • ((i : ℝ) • v)) = i • w := by
  have h0 := congrArg (fun p : Plane => p 0) hw
  have h1 := congrArg (fun p : Plane => p 1) hw
  simp only [toPlane, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    at h0 h1
  refine Prod.ext ?_ ?_
  · change ⌊((n : ℝ) • ((i : ℝ) • v)) 0⌋ = i * w.1
    have : ((n : ℝ) • ((i : ℝ) • v)) 0 = ((i * w.1 : ℤ) : ℝ) := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      push_cast
      rw [h0]
      ring
    rw [this, Int.floor_intCast]
  · change ⌊((n : ℝ) • ((i : ℝ) • v)) 1⌋ = i * w.2
    have : ((n : ℝ) • ((i : ℝ) • v)) 1 = ((i * w.2 : ℤ) : ℝ) := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      push_cast
      rw [h1]
      ring
    rw [this, Int.floor_intCast]

theorem gridRoad_false {b : ℤ × ℤ} (hb : toPlane b = (n : ℝ) • directionB g) (j : ℤ) :
    gridRoad g n 0 (false, j) = ⟨false, j • b, (false, j)⟩ := by
  simp only [gridRoad, Bool.false_eq_true, ite_false]
  rw [latticeFloor_int_smul n _ b hb j]

theorem gridRoad_true {a : ℤ × ℤ} (ha : toPlane a = (n : ℝ) • directionA g) (i : ℤ) :
    gridRoad g n 0 (true, i) = ⟨true, i • a, (true, i)⟩ := by
  simp only [gridRoad, ite_true, zero_smul, add_zero]
  rw [latticeFloor_int_smul n _ a ha i]

/-! ### Strips of lines are invariant under translations along the line -/

theorem stripEdges_add_period (g : RoadGeometry f) (n : ℕ+) (d : Plane) (s w : ℤ × ℤ) (m : ℤ)
    (hw : toPlane w = (n : ℝ) • ((m : ℝ) • d)) :
    stripEdges g n d (s + w) = stripEdges g n d s := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  have h1 : (1 / (n : ℝ)) • toPlane w = (m : ℝ) • d := by
    rw [hw, smul_smul]
    field_simp
    simp
  ext e
  simp only [stripEdges, Set.mem_ofPred_eq, toPlane_add_lattice, smul_add, h1]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t + m, ?_⟩
    convert ht using 3
    module
  · rintro ⟨t, ht⟩
    refine ⟨t - m, ?_⟩
    convert ht using 3
    module

/-! ### Finite sets of scaled lattice points -/

theorem finite_ball (g : RoadGeometry f) (n : ℕ+) (o : Plane) (ρ : ℝ) :
    {v : ℤ × ℤ | ‖g.frame ((1 / (n : ℝ)) • toPlane v - o)‖ ≤ ρ}.Finite := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  let C : ℝ := ‖(g.frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖
  set M : ℝ := (n : ℝ) * (C * ρ + ‖o‖) with hM
  refine ((Set.finite_Icc (-⌈M⌉) ⌈M⌉).prod (Set.finite_Icc (-⌈M⌉) ⌈M⌉)).subset ?_
  intro v hv
  have hv' : ‖g.frame ((1 / (n : ℝ)) • toPlane v - o)‖ ≤ ρ := hv
  have hvec : toPlane v = (n : ℝ) •
      (g.frame.symm (g.frame ((1 / (n : ℝ)) • toPlane v - o)) + o) := by
    rw [ContinuousLinearEquiv.symm_apply_apply, sub_add_cancel, smul_smul]
    field_simp
    simp
  have hnorm : ‖toPlane v‖ ≤ M := by
    rw [hvec, norm_smul, Real.norm_of_nonneg hn.le]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hn.le
    have h2 : ‖g.frame.symm (g.frame ((1 / (n : ℝ)) • toPlane v - o))‖ ≤ C * ρ :=
      ((g.frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hv' (norm_nonneg _))
    linarith
  have hc0 : |(v.1 : ℝ)| ≤ M := by
    have := Convex.abs_apply_le_norm (toPlane v) 0
    simp only [toPlane] at this
    exact this.trans hnorm
  have hc1 : |(v.2 : ℝ)| ≤ M := by
    have := Convex.abs_apply_le_norm (toPlane v) 1
    simp only [toPlane] at this
    exact this.trans hnorm
  have key : ∀ k : ℤ, |(k : ℝ)| ≤ M → k ∈ Set.Icc (-⌈M⌉) ⌈M⌉ := by
    intro k hk
    have h1 := abs_le.mp hk
    have h2 : (k : ℝ) ≤ ⌈M⌉ := h1.2.trans (Int.le_ceil M)
    have h3 : (-(⌈M⌉ : ℤ) : ℝ) ≤ k := by
      linarith [Int.le_ceil M]
    exact ⟨by exact_mod_cast h3, by exact_mod_cast h2⟩
  exact ⟨key _ hc0, key _ hc1⟩

/-! ### Least elements of translated sets of integers -/

theorem sInf_image_add {S : Set ℤ} (hne : S.Nonempty) (hb : BddBelow S) (c : ℤ) :
    sInf ((fun k => k + c) '' S) = sInf S + c := by
  have hmem := Int.csInf_mem hne hb
  refine IsLeast.csInf_eq ⟨⟨_, hmem, rfl⟩, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  have := csInf_le hb hk
  change sInf S + c ≤ k + c
  omega

/-! ### Transfer of the canonical vertex -/

/-- Least element of a set of integers transported along the translation `· + c`. -/
theorem sInf_pred_shift {okA okA' : ℤ → Prop} (c : ℤ) (h : ∀ j, okA (j + c) ↔ okA' j)
    (hb : BddBelow {j | okA' j}) (hex : ∃ j, okA' j) :
    sInf {k | okA k} = sInf {j | okA' j} + c := by
  have hset : {k | okA k} = (fun k => k + c) '' {j | okA' j} := by
    ext k
    constructor
    · intro hk
      exact ⟨k - c, (h _).1 (by simpa using hk), by simp⟩
    · rintro ⟨j, hj, rfl⟩
      exact (h j).2 hj
  rw [hset]
  exact sInf_image_add hex hb c

/-- The condition on the occurrence index `kA` of the `A`-copy in the definition of
`crossingVertex`.
-/
def okA {Λ : Type} (π : RoadPair P g n) (cA cB : RoadCopy Λ) (o : Plane) (x : World π.U Λ)
    (kA : ℤ) : Prop :=
  |(copyWalk π cA x).val.2 kA - copyParameterAt g n cA o| ≤ 6 * ((g.s : ℝ) / 1000) ∧
    ∃ kB : ℤ, (copyWalk π cB x).val.1 kB = (copyWalk π cA x).val.1 kA ∧
      |(copyWalk π cB x).val.2 kB - copyParameterAt g n cB o| ≤ 6 * ((g.s : ℝ) / 1000)

open Classical in
/-- The `A`-copy index of the canonical vertex is the least index satisfying `okA`. -/
theorem crossingVertex_map_fst {Λ : Type} (π : RoadPair P g n) (cA cB : RoadCopy Λ) (o : Plane)
    (x : World π.U Λ) :
    (crossingVertex π cA cB o x).map Prod.fst =
      if ∃ k, okA π cA cB o x k then some (sInf {k | okA π cA cB o x k}) else none := by
  unfold crossingVertex okA
  by_cases h : ∃ kA : ℤ, |(copyWalk π cA x).val.2 kA - copyParameterAt g n cA o| ≤ 6 * ((g.s : ℝ) /
    1000) ∧
    ∃ kB : ℤ, (copyWalk π cB x).val.1 kB = (copyWalk π cA x).val.1 kA ∧
      |(copyWalk π cB x).val.2 kB - copyParameterAt g n cB o| ≤ 6 * ((g.s : ℝ) / 1000)
  · simp only []
    rw [ite_eq_left h, ite_eq_left h]
    rfl
  · simp only []
    rw [ite_eq_right h, ite_eq_right h]
    rfl

theorem okA_shift {Λ : Type} (π : RoadPair P g n) (cA cB cA' cB' : RoadCopy Λ)
    (o o' : Plane) (x x' : World π.U Λ) (z : ℤ × ℤ) (kA kB mA mB : ℤ)
    (hAv : ∀ j : ℤ, (copyWalk π cA x).val.1 (j + kA) = (copyWalk π cA' x').val.1 j + z)
    (hAt : ∀ t : ℝ, (copyWalk π cA x).val.2 (t + kA) = (copyWalk π cA' x').val.2 t + mA)
    (hBv : ∀ j : ℤ, (copyWalk π cB x).val.1 (j + kB) = (copyWalk π cB' x').val.1 j + z)
    (hBt : ∀ t : ℝ, (copyWalk π cB x).val.2 (t + kB) = (copyWalk π cB' x').val.2 t + mB)
    (htA : copyParameterAt g n cA o = copyParameterAt g n cA' o' + mA)
    (htB : copyParameterAt g n cB o = copyParameterAt g n cB' o' + mB) (j : ℤ) :
    okA π cA cB o x (j + kA) ↔ okA π cA' cB' o' x' j := by
  unfold okA
  have h1 : (copyWalk π cA x).val.2 ((j + kA : ℤ) : ℝ) = (copyWalk π cA' x').val.2 (j : ℝ) +
      mA := by
    rw [Int.cast_add]
    exact hAt _
  rw [h1, htA, hAv]
  have h2 : |(copyWalk π cA' x').val.2 (j : ℝ) + mA - (copyParameterAt g n cA' o' + mA)| =
      |(copyWalk π cA' x').val.2 (j : ℝ) - copyParameterAt g n cA' o'| := by
    congr 1
    ring
  rw [h2]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨l, hl1, hl2⟩
    refine ⟨l - kB, ?_, ?_⟩
    · have := hBv (l - kB)
      rw [sub_add_cancel] at this
      rw [this] at hl1
      exact add_right_cancel hl1
    · have := hBt ((l - kB : ℤ) : ℝ)
      rw [← Int.cast_add, sub_add_cancel] at this
      rw [this, htB] at hl2
      have h3 : (copyWalk π cB' x').val.2 ((l - kB : ℤ) : ℝ) + mB - (copyParameterAt g n cB' o' +
          mB)
        =
          (copyWalk π cB' x').val.2 ((l - kB : ℤ) : ℝ) - copyParameterAt g n cB' o' := by ring
      rwa [h3] at hl2
  · rintro ⟨l, hl1, hl2⟩
    refine ⟨l + kB, ?_, ?_⟩
    · rw [hBv, hl1]
    · have := hBt (l : ℝ)
      rw [← Int.cast_add] at this
      rw [this, htB]
      have h3 : (copyWalk π cB' x').val.2 (l : ℝ) + mB - (copyParameterAt g n cB' o' + mB) =
          (copyWalk π cB' x').val.2 (l : ℝ) - copyParameterAt g n cB' o' := by ring
      rwa [h3]

open Classical in
/-- The vertex of the `A`-copy at the canonical crossing is carried by the re-indexing and the
translation `z`.
-/
theorem crossing_vertex_transfer {Λ : Type} (π : RoadPair P g n) (cA cB cA' cB' : RoadCopy Λ)
    (o o' : Plane) (x x' : World π.U Λ) (z : ℤ × ℤ) (kA kB mA mB : ℤ)
    (hAv : ∀ j : ℤ, (copyWalk π cA x).val.1 (j + kA) = (copyWalk π cA' x').val.1 j + z)
    (hAt : ∀ t : ℝ, (copyWalk π cA x).val.2 (t + kA) = (copyWalk π cA' x').val.2 t + mA)
    (hBv : ∀ j : ℤ, (copyWalk π cB x).val.1 (j + kB) = (copyWalk π cB' x').val.1 j + z)
    (hBt : ∀ t : ℝ, (copyWalk π cB x).val.2 (t + kB) = (copyWalk π cB' x').val.2 t + mB)
    (htA : copyParameterAt g n cA o = copyParameterAt g n cA' o' + mA)
    (htB : copyParameterAt g n cB o = copyParameterAt g n cB' o' + mB) :
    (crossingVertex π cA cB o x).map (fun k => (copyWalk π cA x).val.1 k.1) =
      ((crossingVertex π cA' cB' o' x').map (fun k => (copyWalk π cA' x').val.1 k.1)).map
        (· + z) := by
  have hA := okA_shift π cA cB cA' cB' o o' x x' z kA kB mA mB hAv hAt hBv hBt htA htB
  have e1 : ∀ (v w : RoadCopy Λ) (o : Plane) (x : World π.U Λ),
      (crossingVertex π v w o x).map (fun k => (copyWalk π v x).val.1 k.1) =
        ((crossingVertex π v w o x).map Prod.fst).map (fun k => (copyWalk π v x).val.1 k) := by
    intro v w o x
    rw [Option.map_map]
    rfl
  rw [e1, e1, crossingVertex_map_fst, crossingVertex_map_fst]
  by_cases hex : ∃ j, okA π cA' cB' o' x' j
  · have hex2 : ∃ k, okA π cA cB o x k := by
      obtain ⟨j, hj⟩ := hex
      exact ⟨j + kA, (hA j).2 hj⟩
    have hb : BddBelow {j | okA π cA' cB' o' x' j} :=
      ((CrossingVertexSpecAux.finite_window (copyWalk π cA' x') (copyParameterAt g n cA' o')
        (6 * ((g.s : ℝ) / 1000))).subset (t := {j | okA π cA' cB' o' x' j})
        fun _ h => h.1).bddBelow
    rw [ite_eq_left hex2, ite_eq_left hex]
    simp only [Option.map_some]
    rw [sInf_pred_shift kA hA hb hex, hAv]
  · have hex2 : ¬ ∃ k, okA π cA cB o x k := by
      rintro ⟨k, hk⟩
      exact hex ⟨k - kA, (hA _).1 (by simpa using hk)⟩
    rw [ite_eq_right hex2, ite_eq_right hex]
    rfl

end AhlbergHoffman.Strict.Improvement.GridCornerPotentialMeanAux
