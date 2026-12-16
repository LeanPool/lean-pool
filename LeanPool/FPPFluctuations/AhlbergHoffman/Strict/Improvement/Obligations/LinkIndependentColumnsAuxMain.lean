/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkIndependentColumnsAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkMeasurable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawIndepDisjoint

/-!
# Helpers for `link_independent_columns`: independence of the links of spaced columns

`link_merge_le` (locality of the link in the strip of its column, one inequality),
`link_mergeWorld_ae` (almost sure
locality, both inequalities) and `link_independent_columns_main` (independence of the links of
columns at spacing
`128` from `worldLaw_indep_disjoint`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.LinkIndependentColumnsAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- Merging along the strip of its column does not increase the link, if the two walls track their
nominal lines.
-/
theorem link_merge_le (hn : latticeConstant g ≤ n) (π : RoadPair P g n) (φ : ℝ) (j k : ℤ)
    (x y : World π.U (Bool × ℤ)) (h₀ : Tracks π (gridRoad g n φ (true, j)) x)
    (h₁ : Tracks π (gridRoad g n φ (true, j + 1)) x) :
    link π φ j k (mergeWorld (columnRegion g n j) x y) ≤ link π φ j k x := by
  have hij0 : |((j : ℤ) : ℝ) - j| ≤ 1 := by simp
  have hij1 : |((j + 1 : ℤ) : ℝ) - j| ≤ 1 := by simp
  obtain ⟨κ₀, hκ₀⟩ := exists_wallAgree hn π (gridRoad g n φ (true, j))
    (lo := rowHeight g k - (j : ℝ) * (g.s : ℝ) - φ - 3) (hi := rowHeight g k - (j : ℝ) * (g.s : ℝ)
      - φ + 3)
    (by linarith) (copyTube_subset g n hn φ hij0 _ _)
    (fun i _ _ => gaugeWindow_subset g n hn φ hij0 i) x y h₀
  obtain ⟨κ₁, hκ₁⟩ := exists_wallAgree hn π (gridRoad g n φ (true, j + 1))
    (lo := rowHeight g k - ((j + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ - 3)
    (hi := rowHeight g k - ((j + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ + 3)
    (by linarith) (copyTube_subset g n hn φ hij1 _ _)
    (fun i _ _ => gaugeWindow_subset g n hn φ hij1 i) x y h₁
  refine link_le_of_agree π φ j k x _ hκ₀ hκ₁ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ?_ ?_ ?_
  · intro a hb
    obtain ⟨h1, h2⟩ := abs_le.mp (abs_clock_sub_le hn π φ j k x h₀ a hb.1)
    exact ⟨by linarith, by linarith⟩
  · intro a hb
    obtain ⟨h1, h2⟩ := abs_le.mp (abs_clock_sub_le hn π φ (j + 1) k x h₁ a hb.1)
    exact ⟨by linarith, by linarith⟩
  · intro e he
    simp [mergeWorld, he]

/-- Almost surely in `(x, y)`, the link is unchanged by resampling the inputs outside the strip of
its column.
-/
theorem link_mergeWorld_ae
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (hn : latticeConstant g ≤ n) (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)),
      link π φ j k (mergeWorld (columnRegion g n j) x y) = link π φ j k x := by
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  have hT0 : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), Tracks π (gridRoad g n φ (true, j)) x :=
    copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (gridRoad g n φ (true, j))
  have hT1 : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), Tracks π (gridRoad g n φ (true, j + 1)) x :=
    copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (gridRoad g n φ (true, j + 1))
  have hTae := hT0.and hT1
  have hmp := mergeWorld_measurePreserving P F hPF π.U (Λ := Bool × ℤ) (columnRegion g n j)
  have hprod := hmp.quasiMeasurePreserving.ae hTae
  have := WorldLawIndep.isProbabilityMeasure_worldLaw P π.U (Bool × ℤ)
  have hprod' := Measure.ae_ae_of_ae_prod hprod
  filter_upwards [hTae, hprod'] with x hx hxy
  filter_upwards [hxy] with y hy
  refine le_antisymm (link_merge_le hn π φ j k x y hx.1 hx.2) ?_
  have := link_merge_le hn π φ j k (mergeWorld (columnRegion g n j) x y) x hy.1 hy.2
  rwa [mergeWorld_mergeWorld_self] at this

/-- Links of columns in a residue class of spacing `128` are independent (Part V, Section 5). The
spacing `128` exceeds twice the
half-width `50` of the strips in `u`, divided by the lower bound `15/16` of the column distance `d
  = 1 - s²`; it does not
depend on the geometry, the row, the phase or `q_s`. -/
theorem link_independent_columns_main
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ S₀ : ℕ+, ∀ (g : RoadGeometry f) (q_s : ℕ), q_s % 8000 = 1 → (g.s : ℝ) = 8000 / (q_s : ℝ) →
      ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n,
        letI := worldMeasurableSpace π.U (Bool × ℤ)
        ∀ a k r : ℤ, 0 ≤ a → a < (q_s : ℤ) →
          iIndepFun (fun (t : ℤ) (x : World π.U (Bool × ℤ)) =>
            link π ((a : ℝ) * rowSpacing g) (r + (S₀ : ℤ) * t) k x) (worldLaw P π.U (Bool × ℤ)) :=
            by
  refine ⟨128, fun g q_s _ _ => ?_⟩
  refine ⟨⟨⌈latticeConstant g⌉₊ + 1, Nat.succ_pos _⟩, 1, fun n hn _ π => ?_⟩
  intro a k r _ _
  have hK : latticeConstant g ≤ (n : ℝ) := by
    have h0 : ⌈latticeConstant g⌉₊ + 1 ≤ (n : ℕ) := hn
    have h1 : ((⌈latticeConstant g⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h0
    have h2 := Nat.le_ceil (latticeConstant g)
    push_cast at h1
    linarith
  have hS : (((128 : ℕ+) : ℕ) : ℤ) = 128 := rfl
  have hI : Pairwise fun t t' : ℤ =>
      Disjoint (columnRegion g n (r + (((128 : ℕ+) : ℕ) : ℤ) * t)) (columnRegion g n (r + (((128 :
      ℕ+) : ℕ) : ℤ) * t')) := by
    intro t t' hne
    apply columnRegion_disjoint
    have h1 : (1 : ℤ) ≤ |t - t'| := Int.one_le_abs (sub_ne_zero.mpr hne)
    have h2 : r + (((128 : ℕ+) : ℕ) : ℤ) * t - (r + (((128 : ℕ+) : ℕ) : ℤ) * t') = 128 * (t - t') :=
    by
      rw [hS]; ring
    rw [h2, abs_mul]
    norm_num
    omega
  have key := worldLaw_indep_disjoint P F hPF π.U
    (fun t : ℤ => columnRegion g n (r + (((128 : ℕ+) : ℕ) : ℤ) * t)) hI
    (β := fun _ => EReal)
    (fun t x => link π ((a : ℝ) * rowSpacing g) (r + (((128 : ℕ+) : ℕ) : ℤ) * t) k x)
  exact key (fun t => link_measurable P F hPF p hp hMoment hAtom μ hμ f g n π _ _ _)
    (fun t => link_mergeWorld_ae F hPF p hp hMoment hAtom hμ hK π _ _ k)

end AhlbergHoffman.Strict.Improvement.LinkIndependentColumnsAux
