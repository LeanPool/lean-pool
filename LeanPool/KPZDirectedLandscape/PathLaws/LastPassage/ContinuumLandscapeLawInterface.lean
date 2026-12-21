/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumLandscapeLawUniqueness

/-! # Continuum landscape law interface -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}

/-- The fixed strict-time spatial slice in DOV `D:directed-landscape`. -/
noncomputable def continuumLandscapeSlab (t s : ℝ) (hts : t < s)
    (g : C(X, ℝ)) : C(ℝ × ℝ, ℝ) :=
  g.comp ⟨fun p => continuumMetricPoint p.1 p.2 t s hts, by
    unfold continuumMetricPoint
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
    · exact continuous_const⟩

/-- The duration scaling of a unit sheet in DOV `D:directed-landscape`. -/
noncomputable def continuumLandscapeScaleSheet (d : ℝ) (_hd : 0 < d)
    (f : C(ℝ × ℝ, ℝ)) : C(ℝ × ℝ, ℝ) :=
  d ^ ((1 : ℝ) / 3) • f.comp ⟨fun p =>
    (p.1 * d ^ (-(2 : ℝ) / 3), p.2 * d ^ (-(2 : ℝ) / 3)), by fun_prop⟩

/-- The three clauses of DOV `D:directed-landscape`, with the unit-sheet law
supplied as a parameter until the chosen law of DOV Definition 8.1 is available. -/
def IsContinuumLandscapeLaw (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (P : ProbabilityMeasure C(X, ℝ)) : Prop :=
  (∀ (t s : ℝ) (hts : t < s),
    P.toMeasure.map (continuumLandscapeSlab t s hts) =
      σ.toMeasure.map (continuumLandscapeScaleSheet (s - t) (sub_pos.mpr hts))) ∧
  (∀ (k : ℕ) (t s : Fin k → ℝ) (hts : ∀ i, t i < s i),
    (∀ i j, i ≠ j → s i ≤ t j ∨ s j ≤ t i) →
    iIndepFun (fun i g => continuumLandscapeSlab (t i) (s i) (hts i) g) P.toMeasure) ∧
  (∀ᵐ g ∂P.toMeasure, ∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s),
    (∀ z : ℝ, g (continuumMetricPoint x z t r htr) +
      g (continuumMetricPoint z y r s hrs) ≤
      g (continuumMetricPoint x y t s (htr.trans hrs))) ∧
    ∃ z : ℝ, g (continuumMetricPoint x z t r htr) +
      g (continuumMetricPoint z y r s hrs) =
      g (continuumMetricPoint x y t s (htr.trans hrs)))

/-- Adjacent readouts agree with the fixed slices used in
`continuumLandscapeLaw_unique` (DOV `L:landscape-S`). -/
theorem continuumLandscapeSlab_eq_adjacent {N : ℕ} (t : Fin (N + 1) → ℝ)
    (ht : StrictMono t) (i : Fin N) (g : C(X, ℝ)) :
    continuumLandscapeSlab (t i.castSucc) (t i.succ)
      (ht Fin.castSucc_lt_succ) g = continuumAdjacentFields g t ht i := by
  ext p
  rfl

/-- DOV `T:landscape-r4`: the three clauses with one supplied unit-sheet law
uniquely determine the law, by `continuumLandscapeLaw_unique`. -/
theorem continuumLandscapeLawInterface_unique (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (P Q : ProbabilityMeasure C(X, ℝ))
    (hP : IsContinuumLandscapeLaw σ P) (hQ : IsContinuumLandscapeLaw σ Q) : P = Q := by
  apply continuumLandscapeLaw_unique P Q hP.2.2 hQ.2.2
  · intro k N t ht _ _
    -- Strict monotonicity makes distinct adjacent open intervals disjoint.
    have hsep : ∀ i j : Fin N, i ≠ j →
        t i.succ ≤ t j.castSucc ∨ t j.succ ≤ t i.castSucc := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · left
        exact ht.monotone (by change i.val + 1 ≤ j.val; omega)
      · right
        exact ht.monotone (by change j.val + 1 ≤ i.val; omega)
    simpa only [continuumLandscapeSlab_eq_adjacent] using
      hP.2.1 N (fun i => t i.castSucc) (fun i => t i.succ)
        (fun i => ht Fin.castSucc_lt_succ) hsep
  · intro k N t ht _ _
    have hsep : ∀ i j : Fin N, i ≠ j →
        t i.succ ≤ t j.castSucc ∨ t j.succ ≤ t i.castSucc := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · left
        exact ht.monotone (by change i.val + 1 ≤ j.val; omega)
      · right
        exact ht.monotone (by change j.val + 1 ≤ i.val; omega)
    simpa only [continuumLandscapeSlab_eq_adjacent] using
      hQ.2.1 N (fun i => t i.castSucc) (fun i => t i.succ)
        (fun i => ht Fin.castSucc_lt_succ) hsep
  · intro k N t ht _ _ i
    -- Both adjacent marginals are the same scaled supplied sheet law.
    have he : continuumLandscapeSlab (t i.castSucc) (t i.succ)
        (ht Fin.castSucc_lt_succ) = fun g => continuumAdjacentFields g t ht i := by
      funext g
      exact continuumLandscapeSlab_eq_adjacent t ht i g
    simpa only [he] using
      (hP.1 _ _ (ht (Fin.castSucc_lt_succ : i.castSucc < i.succ))).trans
        (hQ.1 _ _ (ht (Fin.castSucc_lt_succ : i.castSucc < i.succ))).symm

end PathLaws.DL
