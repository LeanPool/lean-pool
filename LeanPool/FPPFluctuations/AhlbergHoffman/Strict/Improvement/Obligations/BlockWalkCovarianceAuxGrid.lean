/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkCovarianceAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostLocalAux

/-!
# Helpers for `blockWalk_covariance`: prices of the grid worlds under translation

Source: Part V, Sections 9.4 and 9.5.

`Good π φ z kb kG w`: the longitudinal road `G` of the grid world `w` corresponds to that of the
translate `Tg w` by the
occurrence shift `kG`, the clock shift `kb` and the lattice translation `z` (covariance of the
road), with the marked
gauges; the walls `W_{i + kb}` of `w` correspond exactly (shift `0`, clock shift `0`) to the walls
`W_i` of `Tg w`.
Then the canonical nodes, the links and the prices `B_j, L_∓` of `w` at the column `j + kb` and the
row `k + 8000 kb` are
those of `Tg w` at the column `j` and the row `k`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.BlockWalkCovarianceAux

open AhlbergHoffman.Strict.Improvement.LinkLawTranslateAux
open AhlbergHoffman.Strict.Improvement.CrossingCostLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### The correspondences of the roads of a grid world with those of its translate -/

/-- The correspondence of `w` and `Tg w` on the longitudinal road (occurrence shift `kG`) and on the
walls.
-/
structure Good (π : RoadPair P g n) (φ : ℝ) (z : ℤ × ℤ) (kb kG : ℤ) (w : World π.U (Bool × ℤ)) :
  Prop where
  long : CopyCorr π (longRoad g n) (longRoad g n) w (Tg π z kb w) kG kb z
  walls : ∀ i : ℤ, CopyCorr π (gridRoad g n φ (true, i + kb)) (gridRoad g n φ (true, i)) w (Tg π z
    kb w) 0 0 z

theorem longRoad_eq (g : RoadGeometry f) (n : ℕ+) :
    longRoad g n = ⟨false, (0, 0), (false, 0)⟩ := by
  have h : latticeFloor ((n : ℝ) • (((0 : ℤ) : ℝ) • directionB g)) = (0, 0) := by
    simp [latticeFloor]
  simp only [longRoad, gridRoad, Bool.false_eq_true, ↓reduceIte]
  rw [h]

theorem copyDirection_long (g : RoadGeometry f) (n : ℕ+) : copyDirection g (longRoad g n) =
  directionA g := by
  rw [longRoad_eq]
  rfl

theorem latticeFloor_add (x : Plane) (v : ℤ × ℤ) : latticeFloor (x + toPlane v) = latticeFloor x +
  v := by
  simp [latticeFloor, toPlane, Prod.ext_iff]

/-- The wall `W_{j + kb}` is the wall `W_j` translated by `z`. -/
theorem wall_translate (φ : ℝ) {z : ℤ × ℤ} {kb : ℤ}
    (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (j : ℤ) :
    gridRoad g n φ (true, j + kb) =
      ⟨(gridRoad g n φ (true, j)).isB, (gridRoad g n φ (true, j)).shift + z,
        gridMap kb (gridRoad g n φ (true, j)).label⟩ := by
  have h : (n : ℝ) • ((((j + kb : ℤ)) : ℝ) • directionA g + φ • directionB g) =
      (n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g) + toPlane z := by
    rw [hz]
    push_cast
    module
  simp only [gridRoad, ↓reduceIte, gridMap]
  rw [h, latticeFloor_add]

/-- The marked gauges and the walks of the walls `W_{i + kb}` of `w` and the walls `W_i` of `Tg w`
correspond.
-/
theorem wall_corr
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) (φ : ℝ) {z : ℤ × ℤ} {kb : ℤ}
    (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (w : World π.U (Bool × ℤ)) (i : ℤ) :
    CopyCorr π (gridRoad g n φ (true, i + kb)) (gridRoad g n φ (true, i)) w (Tg π z kb w) 0 0 z :=
      by
  have hw := wall_translate φ hz i
  have h1 := walkCorr_transform π z (gridEquiv kb) (gridRoad g n φ (true, i)) w
  have h2 := markedGauge_transform F hPF p hp hMoment hAtom hμ π z (gridEquiv kb)
    (gridRoad g n φ (true, i)) w
  rw [← gridEquiv_apply] at hw
  rw [← hw] at h1 h2
  exact { toWalkCorr := h1, gauge := fun m => by rw [add_zero]; exact (h2 m).symm }

/-- Almost surely the longitudinal road `G` of a grid world corresponds to that of its translate
(covariance of the
road, `prepare_law` and the marked gauge of a translated copy). -/
theorem ae_long
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) {z : ℤ × ℤ} {kb : ℤ}
    (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)),
      ∃ kG : ℤ, CopyCorr π (longRoad g n) (longRoad g n) w (Tg π z kb w) kG kb z := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hw : toPlane z = (n : ℝ) • ((kb : ℝ) • copyDirection g (longRoad g n)) := by
    rw [copyDirection_long, hz, smul_comm]
  have hcopy : (⟨(longRoad g n).isB, (longRoad g n).shift + z, (gridEquiv kb) (longRoad g n).label⟩
  :
      RoadCopy (Bool × ℤ)) = (longRoad g n).translate z := by
    rw [longRoad_eq]; rfl
  filter_upwards [ae_corr_translate F hPF p hp hMoment hAtom hμ π (longRoad g n),
    ae_markedGauge_period F hPF p hp hMoment hAtom hμ π (longRoad g n) kb z hw] with w hx hg
  obtain ⟨k0, hk0⟩ := hx kb z hw
  have hT := walkCorr_transform π z (gridEquiv kb) (longRoad g n) w
  rw [hcopy] at hT
  have hm : ∀ m : ℤ, markedGauge π (longRoad g n) (Tg π z kb w) m =
      markedGauge π ((longRoad g n).translate z) w m := fun m => by
    have := markedGauge_transform F hPF p hp hMoment hAtom hμ π z (gridEquiv kb) (longRoad g n) w m
    rw [hcopy] at this
    exact this
  refine ⟨k0, { walk := ?_, weights := hT.weights, gauge := fun m => (hg m).symm.trans (hm m).symm
  }⟩
  have := hk0.comp hT.walk
  rwa [add_zero, add_zero, zero_add] at this

/-! ### The canonical intersection -/

open Classical in
/-- The canonical common vertex in terms of its two predicates: the least index of the first road
satisfying `okA`, then
the least index of the second one satisfying `okB`. -/
noncomputable def cvAbs (okA : ℤ → Prop) (okB : ℤ → ℤ → Prop) : Option (ℤ × ℤ) :=
  if ∃ kA, okA kA then some (sInf {k | okA k}, sInf {k | okB (sInf {k | okA k}) k}) else none

theorem crossingVertex_eq_cvAbs {Λ : Type} (π : RoadPair P g n) (cA cB : RoadCopy Λ) (o : Plane)
    (x : World π.U Λ) :
    crossingVertex π cA cB o x =
      cvAbs (fun kA : ℤ => |(copyWalk π cA x).val.2 kA - copyParameterAt g n cA o| ≤ 6 *
          ((g.s : ℝ) /
      1000) ∧
          ∃ kB : ℤ, (copyWalk π cB x).val.1 kB = (copyWalk π cA x).val.1 kA ∧
            |(copyWalk π cB x).val.2 kB - copyParameterAt g n cB o| ≤ 6 * ((g.s : ℝ) / 1000))
        (fun kA kB : ℤ => (copyWalk π cB x).val.1 kB = (copyWalk π cA x).val.1 kA ∧
          |(copyWalk π cB x).val.2 kB - copyParameterAt g n cB o| ≤ 6 * ((g.s : ℝ) / 1000)) := rfl

/-- The least element of a shifted set of integers. -/
theorem sInf_shift_int {S S' : Set ℤ} (c : ℤ) (hS : BddBelow S) (hne : S.Nonempty)
    (h : ∀ a : ℤ, a + c ∈ S' ↔ a ∈ S) : sInf S' = sInf S + c := by
  have hmem : sInf S ∈ S := Int.csInf_mem hne hS
  have h1 : sInf S + c ∈ S' := (h _).2 hmem
  have h2 : ∀ y ∈ S', sInf S + c ≤ y := fun y hy => by
    have : y - c ∈ S := (h (y - c)).1 (by simpa using hy)
    have := csInf_le hS this
    omega
  exact (IsLeast.csInf_eq ⟨h1, h2⟩)

theorem cvAbs_shift {okA okA' : ℤ → Prop} {okB okB' : ℤ → ℤ → Prop} {kA kB : ℤ}
    (hA : ∀ a, okA (a + kA) ↔ okA' a) (hB : ∀ a b, okB (a + kA) (b + kB) ↔ okB' a b)
    (hbA : BddBelow {a | okA' a}) (hbB : ∀ a, BddBelow {b | okB' a b})
    (hne : ∀ a, okA' a → ∃ b, okB' a b) :
    cvAbs okA okB = (cvAbs okA' okB').map (fun v => (v.1 + kA, v.2 + kB)) := by
  classical
  unfold cvAbs
  by_cases h : ∃ a, okA' a
  · obtain ⟨a0, ha0⟩ := h
    have h1 : ∃ k, okA k := ⟨a0 + kA, (hA a0).2 ha0⟩
    have h2 : ∃ a, okA' a := ⟨a0, ha0⟩
    simp only [h1, h2, ↓reduceIte, Option.map_some]
    have hS : sInf {k | okA k} = sInf {a | okA' a} + kA :=
      sInf_shift_int kA hbA ⟨a0, ha0⟩ (fun a => hA a)
    have hmem : okA' (sInf {a | okA' a}) := Int.csInf_mem (s := {a | okA' a}) ⟨a0, ha0⟩ hbA
    obtain ⟨b0, hb0⟩ := hne _ hmem
    rw [hS]
    congr 2
    exact sInf_shift_int kB (hbB _) ⟨b0, hb0⟩ (fun b => hB _ b)
  · have h1 : ¬ ∃ k, okA k := by
      rintro ⟨k, hk⟩
      exact h ⟨k - kA, (hA (k - kA)).1 (by simpa using hk)⟩
    simp only [h1, h, ↓reduceIte, Option.map_none]

/-- The clock window of a parametrized walk is bounded below. -/
theorem bddBelow_clock_window (p : ParametrizedWalk) (a b : ℝ) :
    BddBelow {k : ℤ | a ≤ p.val.2 k ∧ p.val.2 k ≤ b} := by
  refine ((p.property.2.2.2.2.1 a b).subset ?_).bddBelow
  intro k hk
  obtain ⟨h1, h2⟩ := hk
  refine ⟨h2, h1.trans (p.property.2.1 (by linarith))⟩

/-- The canonical intersection of corresponding pairs of roads. -/
theorem crossingVertex_corr {Λ Λ' : Type} (π : RoadPair P g n) (cA cB : RoadCopy Λ) (cA' cB' :
RoadCopy Λ')
    (o o' : Plane) (x : World π.U Λ) (y : World π.U Λ') {kA kB iA iB : ℤ} {z : ℤ × ℤ}
    (hA : Corr (copyWalk π cA x) (copyWalk π cA' y) kA iA z)
    (hB : Corr (copyWalk π cB x) (copyWalk π cB' y) kB iB z)
    (htA : copyParameterAt g n cA o = copyParameterAt g n cA' o' + iA)
    (htB : copyParameterAt g n cB o = copyParameterAt g n cB' o' + iB) :
    crossingVertex π cA cB o x = (crossingVertex π cA' cB' o' y).map (fun v => (v.1 + kA, v.2 + kB))
    := by
  rw [crossingVertex_eq_cvAbs, crossingVertex_eq_cvAbs]
  set r : ℝ := (g.s : ℝ) / 1000
  have hclk : ∀ (p q : ParametrizedWalk) (k i : ℤ) (z : ℤ × ℤ), Corr p q k i z → ∀ a : ℤ,
      p.val.2 ((a + k : ℤ) : ℝ) = q.val.2 (a : ℝ) + i := fun p q k i z h a => by
    have := h.2 (a : ℝ)
    push_cast
    exact this
  have hokB : ∀ a b : ℤ, ((copyWalk π cB x).val.1 (b + kB) = (copyWalk π cA x).val.1 (a + kA) ∧
      |(copyWalk π cB x).val.2 ((b + kB : ℤ) : ℝ) - copyParameterAt g n cB o| ≤ 6 * r) ↔
      ((copyWalk π cB' y).val.1 b = (copyWalk π cA' y).val.1 a ∧
        |(copyWalk π cB' y).val.2 (b : ℝ) - copyParameterAt g n cB' o'| ≤ 6 * r) := by
    intro a b
    rw [hB.1 b, hA.1 a, hclk _ _ _ _ _ hB, htB]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨add_right_cancel h1, ?_⟩
      convert h2 using 2
      ring
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [h1], ?_⟩
      convert h2 using 2
      ring
  refine cvAbs_shift (kA := kA) (kB := kB) (fun a => ?_) (fun a b => hokB a b) ?_ (fun a => ?_) ?_
  · constructor
    · rintro ⟨h1, kB', h2⟩
      refine ⟨?_, kB' - kB, (hokB a (kB' - kB)).1 (by simpa using h2)⟩
      rw [hclk _ _ _ _ _ hA, htA] at h1
      convert h1 using 2
      ring
    · rintro ⟨h1, b, h2⟩
      refine ⟨?_, b + kB, (hokB a b).2 h2⟩
      rw [hclk _ _ _ _ _ hA, htA]
      convert h1 using 2
      ring
  · refine (bddBelow_clock_window (copyWalk π cA' y) (copyParameterAt g n cA' o' - 6 * r)
      (copyParameterAt g n cA' o' + 6 * r)).mono ?_
    intro a ⟨h1, _⟩
    have := abs_le.1 h1
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · refine (bddBelow_clock_window (copyWalk π cB' y) (copyParameterAt g n cB' o' - 6 * r)
      (copyParameterAt g n cB' o' + 6 * r)).mono ?_
    intro b ⟨_, h1⟩
    have := abs_le.1 h1
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · intro a ⟨_, b, hb⟩
    exact ⟨b, hb⟩

/-! ### Nodes and prices -/

theorem toPlane_zero_pair : toPlane ((0 : ℤ), (0 : ℤ)) = 0 := by
  ext i
  fin_cases i <;> simp [toPlane]

theorem copyParameterAt_long (j : ℤ) :
    copyParameterAt g n (longRoad g n) ((j : ℝ) • directionA g) = j := by
  rw [longRoad_eq]
  simp only [copyParameterAt, toPlane_zero_pair, Bool.cond_false, smul_zero, sub_zero]
  exact (abCoord_smul_A g (j : ℝ)).1

theorem copyParameterAt_wall {z : ℤ × ℤ} {kb : ℤ}
    (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (φ : ℝ) (j : ℤ) :
    copyParameterAt g n (gridRoad g n φ (true, j + kb)) (((j + kb : ℤ) : ℝ) • directionA g) =
      copyParameterAt g n (gridRoad g n φ (true, j)) ((j : ℝ) • directionA g) := by
  have hw := wall_translate φ hz j
  have hs : (gridRoad g n φ (true, j + kb)).shift = (gridRoad g n φ (true, j)).shift + z := by rw
  [hw]
  have hB : (gridRoad g n φ (true, j + kb)).isB = (gridRoad g n φ (true, j)).isB := by rw [hw]
  unfold copyParameterAt
  rw [hs, hB, toPlane_add_lattice, smul_add, scaled_toPlane hz]
  have : ((j + kb : ℤ) : ℝ) • directionA g - ((1 / (n : ℝ)) • toPlane (gridRoad g n φ (true,
  j)).shift +
      (kb : ℝ) • directionA g) =
      (j : ℝ) • directionA g - (1 / (n : ℝ)) • toPlane (gridRoad g n φ (true, j)).shift := by
    push_cast
    module
  rw [this]

variable {π : RoadPair P g n} {φ : ℝ} {z : ℤ × ℤ} {kb kG : ℤ} {w : World π.U (Bool × ℤ)}

theorem gaugeAt_corr_zero {cx cy : RoadCopy (Bool × ℤ)} {x y : World π.U (Bool × ℤ)} {i : ℤ} {W : ℤ
× ℤ}
    (h : CopyCorr π cx cy x y 0 i W) (u : ℝ) : gaugeAt π cx x u = gaugeAt π cy y u := by
  simpa using gaugeAt_corr h u

theorem correctedCost_corr_zero {cx cy : RoadCopy (Bool × ℤ)} {x y : World π.U (Bool × ℤ)} {i : ℤ}
{W : ℤ × ℤ}
    (h : CopyCorr π cx cy x y 0 i W) (u v : ℝ) : correctedCost π cx x u v = correctedCost π cy y u v
    := by
  simpa using correctedCost_corr h u v

theorem copyCut_corr_zero {cx cy : RoadCopy (Bool × ℤ)} {x y : World π.U (Bool × ℤ)} {W : ℤ × ℤ}
    (h : WalkCorr π cx cy x y 0 0 W) (t : ℝ) : copyCut π cx x t = copyCut π cy y t := by
  simpa using copyCut_corr h t

theorem Good.gaugeAt_wall (hg : Good π φ z kb kG w) (j : ℤ) (u : ℝ) :
    gaugeAt π (wall g n φ (j + kb)) w u = gaugeAt π (wall g n φ j) (Tg π z kb w) u :=
  gaugeAt_corr_zero (hg.walls j) u

theorem Good.wall_succ (hg : Good π φ z kb kG w) (j : ℤ) :
    CopyCorr π (wall g n φ (j + kb + 1)) (wall g n φ (j + 1)) w (Tg π z kb w) 0 0 z := by
  rw [show j + kb + 1 = j + 1 + kb by ring]
  exact hg.walls (j + 1)

theorem Good.gaugeAt_wall_succ (hg : Good π φ z kb kG w) (j : ℤ) (u : ℝ) :
    gaugeAt π (wall g n φ (j + kb + 1)) w u = gaugeAt π (wall g n φ (j + 1)) (Tg π z kb w) u :=
  gaugeAt_corr_zero (hg.wall_succ j) u

theorem Good.correctedCost_wall (hg : Good π φ z kb kG w) (j : ℤ) (u v : ℝ) :
    correctedCost π (wall g n φ (j + kb)) w u v = correctedCost π (wall g n φ j) (Tg π z kb w) u v
    :=
  correctedCost_corr_zero (hg.walls j) u v

theorem Good.correctedCost_wall_succ (hg : Good π φ z kb kG w) (j : ℤ) (u v : ℝ) :
    correctedCost π (wall g n φ (j + kb + 1)) w u v =
      correctedCost π (wall g n φ (j + 1)) (Tg π z kb w) u v :=
  correctedCost_corr_zero (hg.wall_succ j) u v

/-- The canonical node of `w` at the column `j + kb` is that of `Tg w` at the column `j`, with the
occurrence on `G`
shifted by `kG`. -/
theorem gNode_translate (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (hg : Good π φ z kb
kG w) (j : ℤ) :
    gNode π φ (j + kb) w = (gNode π φ j (Tg π z kb w)).map (fun v => (v.1 + kG, v.2)) := by
  have := crossingVertex_corr π (longRoad g n) (wall g n φ (j + kb)) (longRoad g n) (wall g n φ j)
    (((j + kb : ℤ) : ℝ) • directionA g) ((j : ℝ) • directionA g) w (Tg π z kb w) (kA := kG) (kB :=
    0)
    (iA := kb) (iB := 0) hg.long.walk (hg.walls j).walk
    (by rw [copyParameterAt_long, copyParameterAt_long]; push_cast; ring)
    (by rw [Int.cast_zero, add_zero]; exact copyParameterAt_wall hz φ j)
  simp only [add_zero] at this
  exact this

theorem gNode_translate_succ (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (hg : Good π φ z
kb kG w)
    (j : ℤ) :
    gNode π φ (j + kb + 1) w = (gNode π φ (j + 1) (Tg π z kb w)).map (fun v => (v.1 + kG, v.2)) :=
    by
  rw [show j + kb + 1 = j + 1 + kb by ring]
  exact gNode_translate hz hg (j + 1)

theorem gLong_translate (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (hg : Good π φ z kb
kG w) (j : ℤ) :
    gLong π φ (j + kb) w = gLong π φ j (Tg π z kb w) := by
  have n0 := gNode_translate hz hg j
  have n1 := gNode_translate_succ hz hg j
  unfold gLong
  rw [n0, n1]
  rcases h0 : gNode π φ j (Tg π z kb w) with _ | ⟨a, b⟩ <;>
    rcases h1 : gNode π φ (j + 1) (Tg π z kb w) with _ | ⟨a', b'⟩ <;> simp only [Option.map_some,
    Option.map_none]
  have e1 : forwardExcess f.h n w.1 (copyWalk π (longRoad g n) w) ((a + kG : ℤ) : ℝ) ((a' + kG : ℤ)
  : ℝ) =
      forwardExcess f.h n (Tg π z kb w).1 (copyWalk π (longRoad g n) (Tg π z kb w)) a a' := by
    push_cast
    exact forwardExcess_corr hg.long.toWalkCorr (a : ℝ) (a' : ℝ)
  rw [e1, hg.gaugeAt_wall, hg.gaugeAt_wall_succ]

theorem rowHeight_shift (g : RoadGeometry f) (k kb : ℤ) :
    rowHeight g (k + 8000 * kb) = rowHeight g k + (g.s : ℝ) * kb := by
  unfold rowHeight rowSpacing
  push_cast
  ring

theorem primaryRow_shift (j kb : ℤ) (upper : Bool) : primaryRow (j + kb) upper = primaryRow j upper
+ 8000 * kb := by
  unfold primaryRow
  ring

theorem wallCenter_translate (hg : Good π φ z kb kG w) (j k : ℤ) :
    wallCenter π φ (j + kb) (k + 8000 * kb) w = wallCenter π φ j k (Tg π z kb w) := by
  unfold wallCenter
  have e : rowHeight g (k + 8000 * kb) - ((j + kb : ℤ) : ℝ) * (g.s : ℝ) - φ =
      rowHeight g k - (j : ℝ) * (g.s : ℝ) - φ := by
    rw [rowHeight_shift]
    push_cast
    ring
  rw [e]
  exact copyCut_corr_zero (hg.walls j).toWalkCorr _

theorem wallCenter_translate_succ (hg : Good π φ z kb kG w) (j k : ℤ) :
    wallCenter π φ (j + kb + 1) (k + 8000 * kb) w = wallCenter π φ (j + 1) k (Tg π z kb w) := by
  rw [show j + kb + 1 = j + 1 + kb by ring]
  exact wallCenter_translate hg (j + 1) k

theorem link_translate (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (hg : Good π φ z kb kG
w)
    (j k : ℤ) : link π φ (j + kb) (k + 8000 * kb) w = link π φ j k (Tg π z kb w) := by
  have hs := scaled_toPlane hz
  obtain ⟨hu0, hu1⟩ := uyCoord_smul_A g (kb : ℝ)
  refine link_eq_of_corr π φ φ (j + kb) j (k + 8000 * kb) k w (Tg π z kb w) z 0 0 0 (hg.walls j)
    (hg.wall_succ j) ?_ ?_ ?_ ?_
  · rw [rowHeight_shift]
    push_cast
    ring
  · rw [rowHeight_shift]
    push_cast
    ring
  · rw [hs, hu0]
    push_cast
    ring
  · rw [hs, hu1, rowHeight_shift]
    ring

theorem gRow_translate (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (hg : Good π φ z kb kG
w) (j : ℤ)
    (upper : Bool) : gRow π φ (j + kb) upper w = gRow π φ j upper (Tg π z kb w) := by
  have n0 := gNode_translate hz hg j
  have n1 := gNode_translate_succ hz hg j
  unfold gRow
  rw [n0, n1]
  rcases h0 : gNode π φ j (Tg π z kb w) with _ | ⟨a, b⟩ <;>
    rcases h1 : gNode π φ (j + 1) (Tg π z kb w) with _ | ⟨a', b'⟩ <;> simp only [Option.map_some,
    Option.map_none]
  rw [primaryRow_shift, wallCenter_translate hg, wallCenter_translate_succ hg, link_translate hz hg,
    hg.correctedCost_wall, hg.correctedCost_wall_succ]

theorem gCost_translate (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (hg : Good π φ z kb
kG w) (j : ℤ) :
    gCost π φ (j + kb) w = gCost π φ j (Tg π z kb w) := by
  unfold gCost
  rw [gLong_translate hz hg, gRow_translate hz hg, gRow_translate hz hg]

end AhlbergHoffman.Strict.Improvement.BlockWalkCovarianceAux
