/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferDecompositionAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryNodeSpecAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingVertexSpecAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonPointExistsAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CostBounds

/-!
# Helpers for `offerDecomposition`: the deterministic window of the offer

Source: Part V, Section 9.3. For the cut pair `(t, u')` the roads read by the offer are the
longitudinal road `G`
and the walls `W_j`, `t ≤ j ≤ u'`. This file fixes the finite family `winSet` of these roads with
the deterministic
nominal windows (`G` on `[t - 1, u' + 1]`, every wall on `[-K, K]`, `K = 10 L`), checks the
hypotheses of
`costBounds` for them (`winSet_bounds`), and records the facts on the nodes (`NodeFacts`) and on the
wall centers
(`level_bound`) needed to place the occurrences of the offer path in the windows.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.OfferDecompositionAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### The nominal lines of the roads of the offer -/

/-- The nominal line of a copy is affine in its parameter. -/
theorem copyNominal_add' (c : RoadCopy (Bool × ℤ)) (t t' : ℝ) :
    copyNominal g n c t = copyNominal g n c t' + (t - t') • copyDirection g c := by
  unfold copyNominal
  rw [sub_smul]
  abel

/-- The `(A, B)` coordinates of the nominal point of `G` at the parameter `t` are `(t, 0)`. -/
theorem abCoord_long (t : ℝ) : abCoord g (copyNominal g n (longRoad g n) t) = ![t, 0] := by
  rw [PrimaryNodeSpecAux.longRoad_nominal]
  ext i
  fin_cases i <;> simp [CommonPointExistsAux.coord_smul, CommonPointExistsAux.coord_A]

/-- The `(A, B)` coordinates are additive. -/
theorem abCoord_add' (x y : Plane) (i : Fin 2) :
    abCoord g (x + y) i = abCoord g x i + abCoord g y i := by
  fin_cases i <;> simp [abCoord] <;> ring

/-- The `(A, B)` coordinates of the nominal point of the wall `W_j` at the parameter `t` are `(j, φ
+ t)`, when the
origin of the wall is exact. -/
theorem abCoord_wall (φ : ℝ) (j : ℤ)
    (h : ∀ i : Fin 2, ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i = z) (t :
    ℝ) :
    abCoord g (copyNominal g n (wall g n φ j) t) = ![(j : ℝ), φ + t] := by
  have hdir : copyDirection g (wall g n φ j) = directionB g := by
    simp [copyDirection, wall, gridRoad]
  rw [copyNominal_add' _ t (-φ), PrimaryNodeSpecAux.wall_nominal φ j h, hdir]
  ext i
  rw [abCoord_add', CommonPointExistsAux.coord_smul, CommonPointExistsAux.coord_smul,
    CommonPointExistsAux.coord_A, CommonPointExistsAux.coord_B]
  fin_cases i
  · simp
  · simp
    ring

/-! ### The family of roads of the offer and its windows -/

open Classical in
/-- The roads read by the offer for the cut pair `(t, u)`: `G` and the walls `W_j`, `t ≤ j ≤ u`. -/
noncomputable def winSet (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (t u : ℤ) : Finset (RoadCopy (Bool ×
ℤ)) :=
  insert (longRoad g n) ((Finset.Icc t u).image (wall g n φ))

/-- The lower end of the nominal window of a road: `t - 1` for `G` and `-K` for a wall. -/
noncomputable def winLo (t : ℤ) (K : ℝ) (c : RoadCopy (Bool × ℤ)) : ℝ :=
  if c.isB then -K else (t : ℝ) - 1

/-- The upper end of the nominal window of a road: `u + 1` for `G` and `K` for a wall. -/
noncomputable def winHi (u : ℤ) (K : ℝ) (c : RoadCopy (Bool × ℤ)) : ℝ :=
  if c.isB then K else (u : ℝ) + 1

theorem long_mem_winSet (φ : ℝ) (t u : ℤ) : longRoad g n ∈ winSet g n φ t u := by
  classical
  unfold winSet
  exact Finset.mem_insert_self _ _

theorem wall_mem_winSet (φ : ℝ) {t u j : ℤ} (hj : j ∈ Finset.Icc t u) :
    wall g n φ j ∈ winSet g n φ t u := by
  classical
  unfold winSet
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj)

theorem card_winSet_le (φ : ℝ) (t u : ℤ) : (winSet g n φ t u).card ≤ (u + 1 - t).toNat + 1 := by
  classical
  unfold winSet
  refine (Finset.card_insert_le _ _).trans ?_
  have := Finset.card_image_le (s := Finset.Icc t u) (f := wall g n φ)
  rw [Int.card_Icc] at this
  omega

theorem winLo_long (t : ℤ) (K : ℝ) : winLo t K (longRoad g n) = (t : ℝ) - 1 := by
  simp [winLo, PrimaryNodeSpecAux.longRoad_isB]

theorem winHi_long (u : ℤ) (K : ℝ) : winHi u K (longRoad g n) = (u : ℝ) + 1 := by
  simp [winHi, PrimaryNodeSpecAux.longRoad_isB]

theorem winLo_wall (t : ℤ) (K φ : ℝ) (j : ℤ) : winLo t K (wall g n φ j) = -K := by
  simp [winLo, PrimaryNodeSpecAux.wall_isB]

theorem winHi_wall (u : ℤ) (K φ : ℝ) (j : ℤ) : winHi u K (wall g n φ j) = K := by
  simp [winHi, PrimaryNodeSpecAux.wall_isB]

/-- The hypotheses of `costBounds` for the roads of the offer: the windows have length at most `36 L
+ 2` and their
nominal points are within `36 L + 2` of the point `t A` in the `(A, B)` norm. -/
theorem winSet_bounds (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (hex : ∀ (j : ℤ) (i : Fin 2), ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i
    = z)
    (L : ℕ) (hL : 1 ≤ L) (t u : ℤ) (htu : t ≤ u) (hu : u - t ≤ 36 * L) :
    ∀ c ∈ winSet g n φ t u,
      winHi u (10 * L) c - winLo t (10 * L) c ≤ 36 * (L : ℝ) + 2 ∧
        ∀ τ ∈ Icc (winLo t (10 * L) c) (winHi u (10 * L) c),
          ‖abCoord g (copyNominal g n c τ - (t : ℝ) • directionA g)‖ ≤ 36 * (L : ℝ) + 2 := by
  classical
  intro c hc
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hu' : (u : ℝ) - t ≤ 36 * L := by exact_mod_cast hu
  have htu' : (t : ℝ) ≤ u := by exact_mod_cast htu
  have hoA : abCoord g ((t : ℝ) • directionA g) = ![(t : ℝ), 0] := by
    ext i
    fin_cases i <;> simp [CommonPointExistsAux.coord_smul, CommonPointExistsAux.coord_A]
  unfold winSet at hc
  rcases Finset.mem_insert.1 hc with rfl | hc
  · rw [winLo_long, winHi_long]
    refine ⟨by linarith, fun τ hτ => ?_⟩
    obtain ⟨h1, h2⟩ := hτ
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have e : abCoord g (copyNominal g n (longRoad g n) τ - (t : ℝ) • directionA g) i =
        abCoord g (copyNominal g n (longRoad g n) τ) i - abCoord g ((t : ℝ) • directionA g) i :=
      CommonPointExistsAux.coord_sub g _ _ i
    rw [e, abCoord_long, hoA]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, sub_self, norm_zero]
      positivity
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hc
    rw [Finset.mem_Icc] at hj
    have hj1 : (t : ℝ) ≤ j := by exact_mod_cast hj.1
    have hj2 : (j : ℝ) ≤ u := by exact_mod_cast hj.2
    rw [winLo_wall, winHi_wall]
    refine ⟨by linarith, fun τ hτ => ?_⟩
    obtain ⟨h1, h2⟩ := hτ
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have e : abCoord g (copyNominal g n (wall g n φ j) τ - (t : ℝ) • directionA g) i =
        abCoord g (copyNominal g n (wall g n φ j) τ) i - abCoord g ((t : ℝ) • directionA g) i :=
      CommonPointExistsAux.coord_sub g _ _ i
    rw [e, abCoord_wall φ j (hex j), hoA]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, Real.norm_eq_abs,
    abs_le]
      constructor <;> linarith

/-! ### The majorant of `costBounds` -/

variable (π : RoadPair P g n)

/-- The conclusions of `costBounds` for the family `S` with the windows `lo, hi` in the world `w`,
for the
majorant `U`. -/
def Majorant (w : World π.U (Bool × ℤ)) (S : Finset (RoadCopy (Bool × ℤ)))
    (lo hi : RoadCopy (Bool × ℤ) → ℝ) (U : ℝ≥0∞) : Prop :=
  (∀ c ∈ S, ∀ u u' : ℝ,
      lo c ≤ (copyWalk π c w).val.2 u → (copyWalk π c w).val.2 u ≤ hi c →
      lo c ≤ (copyWalk π c w).val.2 u' → (copyWalk π c w).val.2 u' ≤ hi c →
      ENNReal.ofReal |correctedCost π c w u u'| ≤ U) ∧
  (∀ c ∈ S, ∀ c' ∈ S, ∀ u u' : ℝ,
      lo c ≤ (copyWalk π c w).val.2 u → (copyWalk π c w).val.2 u ≤ hi c →
      lo c' ≤ (copyWalk π c' w).val.2 u' → (copyWalk π c' w).val.2 u' ≤ hi c' →
      walkPoint (copyWalk π c w) u = walkPoint (copyWalk π c' w) u' →
      ENNReal.ofReal |gaugeAt π c w u - gaugeAt π c' w u'| ≤ U)

/-! ### Facts on the nodes -/

/-- The facts on the node `(kA, kB)` of the column `j` in the grid world `w`: it is the canonical
common vertex
of `G` and `W_j`, the two roads visit the same vertex there, and the clock of `G` is within `6 r`
  of `j` and that of
the wall within `6 r` of `-φ` (`r = s / 1000`). -/
def NodeFacts (φ : ℝ) (j : ℤ) (w : World π.U (Bool × ℤ)) (kA kB : ℤ) : Prop :=
  crossingVertex π (longRoad g n) (wall g n φ j) ((j : ℝ) • directionA g) w = some (kA, kB) ∧
  (copyWalk π (wall g n φ j) w).val.1 kB = (copyWalk π (longRoad g n) w).val.1 kA ∧
  |(copyWalk π (longRoad g n) w).val.2 kA - j| ≤ 6 * ((g.s : ℝ) / 1000) ∧
  |(copyWalk π (wall g n φ j) w).val.2 kB + φ| ≤ 6 * ((g.s : ℝ) / 1000)

/-- The crossing parameter of the wall `W_j` at `j A` is `-φ`, when its origin is exact. -/
theorem wall_param (φ : ℝ) (j : ℤ)
    (h : ∀ i : Fin 2, ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i = z) :
    copyParameterAt g n (wall g n φ j) ((j : ℝ) • directionA g) = -φ := by
  rw [← PrimaryNodeSpecAux.wall_nominal φ j h]
  exact CrossingVertexSpecAux.parameter_nominal (g := g) (n := n) _ _

/-- Almost surely the node of the column `j` exists in the grid world and has the facts `NodeFacts`
(`crossingVertex_spec`). -/
theorem goodNode_ae (φ : ℝ) (j : ℤ)
    (hex : ∀ i : Fin 2, ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i = z)
    (hspec : ∀ {Λ : Type} (cA cB : RoadCopy Λ) (o : Plane), cA.isB = false → cB.isB = true →
      (∃ t : ℝ, copyNominal g n cA t = o) → (∃ t : ℝ, copyNominal g n cB t = o) →
      letI := worldMeasurableSpace π.U Λ
      ∀ᵐ x ∂(worldLaw P π.U Λ), ∃ kA kB : ℤ,
        crossingVertex π cA cB o x = some (kA, kB) ∧
        (copyWalk π cB x).val.1 kB = (copyWalk π cA x).val.1 kA ∧
        |(copyWalk π cA x).val.2 kA - copyParameterAt g n cA o| ≤ 6 * ((g.s : ℝ) / 1000) ∧
        |(copyWalk π cB x).val.2 kB - copyParameterAt g n cB o| ≤ 6 * ((g.s : ℝ) / 1000)) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)), ∃ kA kB, NodeFacts π φ j y kA kB := by
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  filter_upwards [hspec (longRoad g n) (wall g n φ j) ((j : ℝ) • directionA g)
    PrimaryNodeSpecAux.longRoad_isB (PrimaryNodeSpecAux.wall_isB _ _)
    ⟨(j : ℝ), PrimaryNodeSpecAux.longRoad_nominal _⟩
    ⟨-φ, PrimaryNodeSpecAux.wall_nominal _ _ hex⟩] with y hy
  obtain ⟨kA, kB, hv, hveq, hA, hB⟩ := hy
  refine ⟨kA, kB, hv, hveq, ?_, ?_⟩
  · rwa [PrimaryNodeSpecAux.longRoad_param] at hA
  · rw [wall_param φ j hex] at hB
    simpa [sub_neg_eq_add] using hB

/-! ### The rows of the offer -/

/-- The nominal level of the row center `c_{j,j'}` on the wall `W_j` is bounded by `10 L` when `j' ∈
{j - 1, j}` and
`t < j < u`, `u - t ≤ 36 L`, `0 ≤ φ ≤ 1`. -/
theorem level_bound (g : RoadGeometry f) (L : ℕ) (hL : 1 ≤ L) (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (t u j j' : ℤ) (hu : u - t ≤ 36 * L) (htj : t + 1 ≤ j) (hju : j ≤ u - 1) (hj' : j - 1 ≤ j')
    (hj'j : j' ≤ j) :
    |rowHeight g (offerRowIndex t j') - (j : ℝ) * (g.s : ℝ) - φ| ≤ 10 * L := by
  have hs0 : 0 < (g.s : ℝ) := CommonPointExistsAux.s_pos' g
  have hs1 : (g.s : ℝ) < 1 / 4 := CommonPointExistsAux.s_lt' g
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hu' : (u : ℝ) - t ≤ 36 * L := by exact_mod_cast hu
  have h1 : (t : ℝ) + 1 ≤ j := by exact_mod_cast htj
  have h2 : (j : ℝ) ≤ u - 1 := by exact_mod_cast hju
  have h3 : (j : ℝ) - 1 ≤ j' := by exact_mod_cast hj'
  have h4 : (j' : ℝ) ≤ j := by exact_mod_cast hj'j
  rw [rowHeight_offerRowIndex]
  unfold offerRow
  set X : ℝ := ((t : ℝ) + 1) + ((j' : ℝ) - ((t : ℝ) + 1) + 1) / 4 - j with hX
  have e : (g.s : ℝ) * (((t : ℝ) + 1) + ((j' : ℝ) - ((t : ℝ) + 1) + 1) / 4) - (j : ℝ) * (g.s : ℝ) -
  φ =
      (g.s : ℝ) * X - φ := by rw [hX]; ring
  rw [e]
  have hXu : X ≤ 1 / 4 := by rw [hX]; linarith
  have hXl : -(27 * (L : ℝ)) ≤ X := by rw [hX]; linarith
  have hm : (g.s : ℝ) * X ≤ 1 / 16 := by
    rcases le_total 0 X with h | h
    · nlinarith
    · nlinarith
  have hm' : -(27 * (L : ℝ)) / 4 ≤ (g.s : ℝ) * X := by
    nlinarith [mul_nonneg hs0.le (show 0 ≤ X + 27 * (L : ℝ) by linarith)]
  rw [abs_le]
  constructor <;> nlinarith

end AhlbergHoffman.Strict.Improvement.OfferDecompositionAux
