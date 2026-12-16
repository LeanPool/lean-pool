/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLawTranslateAuxPeriod
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonVertexOfPointAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkMeasurable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.LatticePeriods

/-!
# The law of the link at a lattice phase (helpers for `link_law_translate`)

Lattice data. On the scales `n` divisible by the modulus of `Roads.exists_patch_progression` for
`q_s`, the vectors
`n A` and `n B / q_s` are lattice vectors, so at the phase `φ = a σ = a / q_s` the grid roads
`(true, i)` have the
shifts `i zA + a zB` exactly, and at phase zero `i zA`.

Assembly. Write `k - 8000 j - a = m' + q_s r` with `m' = (k - 8000 j - a) % q_s`. The transformation
`x ↦ T x`, the
relabelling `ℓ ↦ ℓ + j` of the walls followed by the translation by `W = (j zA + a zB) + r q_s zB`,
preserves the world
law, and almost surely the link at phase `aσ`, column `j`, row `k` of `x` is the link at phase zero,
column zero, row
`m'` of `T x` (`link_eq_of_corr`): the two walls of `T x` are the walls of `x` translated by `W` and
relabelled, and the
translation by `W` differs from the translation to the walls of `x` by `r` whole periods of the
walls, absorbed by
the covariance (`ae_corr_translate`, `ae_markedGauge_period`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.LinkLawTranslateAux

open AhlbergHoffman.Strict.Improvement.AnchorMeansAux

variable {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+}

/-! ### Lattice data -/

theorem latticeFloor_toPlane (v : ℤ × ℤ) : latticeFloor (toPlane v) = v := by
  simp [latticeFloor, toPlane]

/-- The grid road `(true, i)` at a phase for which `n φ B` is a lattice vector. -/
theorem gridRoad_true (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (zA zB : ℤ × ℤ) (a : ℤ)
    (hA : toPlane zA = (n : ℝ) • directionA g)
    (hB : (n : ℝ) • (φ • directionB g) = toPlane (a • zB)) (i : ℤ) :
    gridRoad g n φ (true, i) = ⟨true, i • zA + a • zB, (true, i)⟩ := by
  have h : (n : ℝ) • ((i : ℝ) • directionA g + φ • directionB g) = toPlane (i • zA + a • zB) := by
    rw [toPlane_add_lattice, toPlane_zsmul_lattice, hA, ← hB, smul_add, smul_comm (n : ℝ) (i : ℝ)]
  unfold gridRoad
  simp only [ite_true]
  rw [h, latticeFloor_toPlane]

theorem abCoord_AB_zero (g : RoadGeometry f) (c₁ c₂ : ℝ) :
    abCoord g (c₁ • directionA g + c₂ • directionB g) 0 = c₁ := by
  have hd := (one_sub_sq_pos g).ne'
  rw [abCoord_zero, map_add, map_smul, map_smul, frame_directionA, frame_directionB]
  simp
  field_simp
  ring

theorem abCoord_AB_one (g : RoadGeometry f) (c₁ c₂ : ℝ) :
    abCoord g (c₁ • directionA g + c₂ • directionB g) 1 = c₂ := by
  have hd := (one_sub_sq_pos g).ne'
  rw [abCoord_one, map_add, map_smul, map_smul, frame_directionA, frame_directionB]
  simp
  field_simp
  ring

theorem uyCoord_AB (g : RoadGeometry f) (c₁ c₂ : ℝ) :
    uyCoord g (c₁ • directionA g + c₂ • directionB g) 0 = (1 - (g.s : ℝ) ^ 2) * c₁ ∧
      uyCoord g (c₁ • directionA g + c₂ • directionB g) 1 = c₂ + (g.s : ℝ) * c₁ := by
  constructor
  · simp [uyCoord, abCoord_AB_zero]
  · simp [uyCoord, abCoord_AB_zero, abCoord_AB_one]

theorem rowSpacing_eq (g : RoadGeometry f) (q_s : ℕ) (hq0 : (q_s : ℝ) ≠ 0)
    (hs : (g.s : ℝ) = 8000 / (q_s : ℝ)) : rowSpacing g = 1 / (q_s : ℝ) := by
  unfold rowSpacing
  rw [hs]
  field_simp

/-! ### The law of the link at a lattice phase -/

theorem link_law_translate_main
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∀ (g : RoadGeometry f) (q_s : ℕ), q_s % 8000 = 1 → (g.s : ℝ) = 8000 / (q_s : ℝ) →
      ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n,
        letI := worldMeasurableSpace π.U (Bool × ℤ)
        ∀ a j k : ℤ, 0 ≤ a → a < (q_s : ℤ) →
          (worldLaw P π.U (Bool × ℤ)).map (link π ((a : ℝ) * rowSpacing g) j k) =
            (worldLaw P π.U (Bool × ℤ)).map (link π 0 0 ((k - 8000 * j - a) % (q_s : ℤ))) := by
  intro g q_s hq hs
  have hq0 : q_s ≠ 0 := by omega
  have hq0' : (q_s : ℝ) ≠ 0 := by exact_mod_cast hq0
  obtain ⟨q, hq'⟩ := Roads.exists_patch_progression g ⟨q_s, Nat.pos_of_ne_zero hq0⟩
  refine ⟨1, q, fun n _ hdiv π => ?_⟩
  obtain ⟨⟨zA', hzA'⟩, ⟨zB, hzB⟩⟩ := hq' n (PNat.dvd_iff.2 hdiv)
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  have hzA' : toPlane zA' = ((n : ℝ) / (q_s : ℝ)) • directionA g := hzA'
  have hzB : toPlane zB = ((n : ℝ) / (q_s : ℝ)) • directionB g := hzB
  have hσ : rowSpacing g = 1 / (q_s : ℝ) := rowSpacing_eq g q_s hq0' hs
  have hzA : toPlane ((q_s : ℕ) • zA') = (n : ℝ) • directionA g := by
    rw [Shape.toPlane_nsmul, hzA', smul_smul]
    congr 1
    field_simp
  generalize (q_s : ℕ) • zA' = zA at hzA
  intro a j k _ _
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = (k - 8000 * j - a) / (q_s : ℤ) := ⟨_, rfl⟩
  have hmr : k - 8000 * j - a = (k - 8000 * j - a) % (q_s : ℤ) + (q_s : ℤ) * r := by
    rw [hr]
    exact (Int.emod_add_mul_ediv _ _).symm
  generalize hm' : (k - 8000 * j - a) % (q_s : ℤ) = m' at hmr ⊢
  have hmr' : (k : ℝ) - 8000 * j - a = m' + q_s * r := by exact_mod_cast hmr
  -- the translation vectors
  obtain ⟨w, hw⟩ : ∃ w : ℤ × ℤ, w = (r * (q_s : ℤ)) • zB := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℤ × ℤ, W = (j • zA + a • zB) + w := ⟨_, rfl⟩
  have hwp : toPlane w = (n : ℝ) • ((r : ℝ) • directionB g) := by
    rw [hw, toPlane_zsmul_lattice, hzB, smul_smul, smul_smul]
    congr 1
    push_cast
    field_simp
  -- the grid roads
  have hBa : (n : ℝ) • (((a : ℝ) * rowSpacing g) • directionB g) = toPlane (a • zB) := by
    rw [toPlane_zsmul_lattice, hzB, smul_smul, smul_smul, hσ]
    congr 1
    field_simp
  have hB0 : (n : ℝ) • ((0 : ℝ) • directionB g) = toPlane ((0 : ℤ) • zB) := by
    rw [zero_smul, smul_zero, zero_smul]
    ext i; fin_cases i <;> simp [toPlane]
  have hc0 := gridRoad_true g n ((a : ℝ) * rowSpacing g) zA zB a hzA hBa j
  have hc1 := gridRoad_true g n ((a : ℝ) * rowSpacing g) zA zB a hzA hBa (j + 1)
  have hd0 := gridRoad_true g n 0 zA zB 0 hzA hB0 0
  have hd1 := gridRoad_true g n 0 zA zB 0 hzA hB0 (0 + 1)
  -- the transformation of worlds
  let e : Bool × ℤ ≃ Bool × ℤ := (Equiv.refl Bool).prodCongr (Equiv.addRight j)
  have htr0 : (gridRoad g n ((a : ℝ) * rowSpacing g) (true, j)).translate w =
      (⟨(gridRoad g n 0 (true, 0)).isB, (gridRoad g n 0 (true, 0)).shift + W,
        e (gridRoad g n 0 (true, 0)).label⟩ : RoadCopy (Bool × ℤ)) := by
    rw [hc0, hd0]
    change (⟨true, j • zA + a • zB + w, (true, j)⟩ : RoadCopy (Bool × ℤ)) =
      ⟨true, (0 : ℤ) • zA + (0 : ℤ) • zB + W, (true, 0 + j)⟩
    congr 1
    · rw [hW]
      simp
    · simp
  have htr1 : (gridRoad g n ((a : ℝ) * rowSpacing g) (true, j + 1)).translate w =
      (⟨(gridRoad g n 0 (true, 0 + 1)).isB, (gridRoad g n 0 (true, 0 + 1)).shift + W,
        e (gridRoad g n 0 (true, 0 + 1)).label⟩ : RoadCopy (Bool × ℤ)) := by
    rw [hc1, hd1]
    change (⟨true, (j + 1) • zA + a • zB + w, (true, j + 1)⟩ : RoadCopy (Bool × ℤ)) =
      ⟨true, (0 + 1 : ℤ) • zA + (0 : ℤ) • zB + W, (true, 0 + 1 + j)⟩
    congr 1
    · rw [hW]
      module
    · simp [add_comm]
  have hw0 : toPlane w = (n : ℝ) • ((r : ℝ) •
      copyDirection g (gridRoad g n ((a : ℝ) * rowSpacing g) (true, j))) := by
    rw [hc0]
    exact hwp
  have hw1 : toPlane w = (n : ℝ) • ((r : ℝ) •
      copyDirection g (gridRoad g n ((a : ℝ) * rowSpacing g) (true, j + 1))) := by
    rw [hc1]
    exact hwp
  -- the arithmetic of the rows
  have hr0 : rowHeight g k - (j : ℝ) * (g.s : ℝ) - (a : ℝ) * rowSpacing g =
      (rowHeight g m' - ((0 : ℤ) : ℝ) * (g.s : ℝ) - 0) + r := by
    simp only [rowHeight, hσ, hs]
    push_cast
    field_simp
    linarith [hmr']
  have hr1 : rowHeight g k - ((j + 1 : ℤ) : ℝ) * (g.s : ℝ) - (a : ℝ) * rowSpacing g =
      (rowHeight g m' - (((0 : ℤ) + 1 : ℤ) : ℝ) * (g.s : ℝ) - 0) + r := by
    simp only [rowHeight, hσ, hs]
    push_cast
    field_simp
    linarith [hmr']
  have hWp : toPlane W = (n : ℝ) • ((j : ℝ) • directionA g +
      (((a : ℝ) * rowSpacing g) + r) • directionB g) := by
    rw [hW, toPlane_add_lattice, toPlane_add_lattice, toPlane_zsmul_lattice, toPlane_zsmul_lattice,
      hwp, hzA, hzB, hσ]
    match_scalars <;> field_simp
  have hWs : (1 / (n : ℝ)) • toPlane W = (j : ℝ) • directionA g +
      (((a : ℝ) * rowSpacing g) + r) • directionB g := by
    rw [hWp, smul_smul, one_div, inv_mul_cancel₀ hn, one_smul]
  obtain ⟨hu0, hu1⟩ := uyCoord_AB g (j : ℝ) (((a : ℝ) * rowSpacing g) + r)
  have hj : (j : ℝ) * (1 - (g.s : ℝ) ^ 2) - uyCoord g ((1 / (n : ℝ)) • toPlane W) 0 =
      ((0 : ℤ) : ℝ) * (1 - (g.s : ℝ) ^ 2) := by
    rw [hWs, hu0]
    simp only [Int.cast_zero, zero_mul]
    ring
  have hk : rowHeight g k - uyCoord g ((1 / (n : ℝ)) • toPlane W) 1 = rowHeight g m' := by
    rw [hWs, hu1]
    simp only [rowHeight, hσ, hs]
    field_simp
    linarith [hmr']
  -- the measure-theoretic part
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hT : MeasurePreserving (worldTransform π.U W e) (worldLaw P π.U (Bool × ℤ))
      (worldLaw P π.U (Bool × ℤ)) := measurePreserving_worldTransform P F hPF π.U W e
  have hlink : Measurable (link π 0 0 m') :=
    link_measurable P F hPF p hp hMoment hAtom μ hμ f g n π 0 0 m'
  have hae : link π ((a : ℝ) * rowSpacing g) j k =ᵐ[worldLaw P π.U (Bool × ℤ)]
      (link π 0 0 m') ∘ worldTransform π.U W e := by
    filter_upwards [ae_corr_translate F hPF p hp hMoment hAtom hμ π
        (gridRoad g n ((a : ℝ) * rowSpacing g) (true, j)),
      ae_markedGauge_period F hPF p hp hMoment hAtom hμ π
        (gridRoad g n ((a : ℝ) * rowSpacing g) (true, j)) r w hw0,
      ae_corr_translate F hPF p hp hMoment hAtom hμ π
        (gridRoad g n ((a : ℝ) * rowSpacing g) (true, j + 1)),
      ae_markedGauge_period F hPF p hp hMoment hAtom hμ π
        (gridRoad g n ((a : ℝ) * rowSpacing g) (true, j + 1)) r w hw1] with x hx0 hg0 hx1 hg1
    obtain ⟨k0, hk0⟩ := hx0 r w hw0
    obtain ⟨k1, hk1⟩ := hx1 r w hw1
    have hT0 := walkCorr_transform π W e (gridRoad g n 0 (true, 0)) x
    have hT1 := walkCorr_transform π W e (gridRoad g n 0 (true, 0 + 1)) x
    rw [← htr0] at hT0
    rw [← htr1] at hT1
    have hm0 : ∀ m : ℤ, markedGauge π (gridRoad g n 0 (true, 0)) (worldTransform π.U W e x) m =
        markedGauge π ((gridRoad g n ((a : ℝ) * rowSpacing g) (true, j)).translate w) x m :=
          fun m => by
      have := markedGauge_transform F hPF p hp hMoment hAtom hμ π W e (gridRoad g n 0 (true, 0)) x m
      rw [← htr0] at this
      exact this
    have hm1 : ∀ m : ℤ, markedGauge π (gridRoad g n 0 (true, 0 + 1)) (worldTransform π.U W e x) m =
        markedGauge π ((gridRoad g n ((a : ℝ) * rowSpacing g) (true, j + 1)).translate w) x m :=
          fun m => by
      have := markedGauge_transform F hPF p hp hMoment hAtom hμ π W e (gridRoad g n 0 (true,
        0 + 1)) x m
      rw [← htr1] at this
      exact this
    have h0 : CopyCorr π (gridRoad g n ((a : ℝ) * rowSpacing g) (true, j)) (gridRoad g n 0 (true,
      0)) x
        (worldTransform π.U W e x) k0 r W :=
      { walk := by
          have := hk0.comp hT0.walk
          rwa [add_zero k0, add_zero r, zero_add W] at this
        weights := hT0.weights
        gauge := fun m => (hg0 m).symm.trans (hm0 m).symm }
    have h1 : CopyCorr π (gridRoad g n ((a : ℝ) * rowSpacing g) (true, j + 1)) (gridRoad g n 0
      (true, 0 + 1)) x
        (worldTransform π.U W e x) k1 r W :=
      { walk := by
          have := hk1.comp hT1.walk
          rwa [add_zero k1, add_zero r, zero_add W] at this
        weights := hT1.weights
        gauge := fun m => (hg1 m).symm.trans (hm1 m).symm }
    exact link_eq_of_corr π ((a : ℝ) * rowSpacing g) 0 j 0 k m' x (worldTransform π.U W e x) W k0
      k1 r
      h0 h1 hr0 hr1 hj hk
  calc (worldLaw P π.U (Bool × ℤ)).map (link π ((a : ℝ) * rowSpacing g) j k)
      = (worldLaw P π.U (Bool × ℤ)).map ((link π 0 0 m') ∘ worldTransform π.U W e) :=
        Measure.map_congr hae
    _ = ((worldLaw P π.U (Bool × ℤ)).map (worldTransform π.U W e)).map (link π 0 0 m') :=
        (Measure.map_map hlink hT.measurable).symm
    _ = (worldLaw P π.U (Bool × ℤ)).map (link π 0 0 m') := by rw [hT.map_eq]

end AhlbergHoffman.Strict.Improvement.LinkLawTranslateAux
