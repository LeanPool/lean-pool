/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FinitePathSplicing
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtrema
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetField
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic

/-! Quadrangle comparison for the preliminary Airy sheet, DOV Lemma 9.1. -/

@[expose] public section

namespace PathLaws.DL

open MeasureTheory Filter
open scoped Topology

private theorem endpoint_bounds {k : ℕ} {xy : TimeInterval}
    (γ : jumpSimplex k xy) (i : Fin (k + 2)) :
    xy.val.1 ≤ Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val i ∧
      Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val i ≤ xy.val.2 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨le_rfl, xy.property⟩
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [Simplex.withEndpoints, Fin.succ_last, Fin.cons_last,
        Fin.snoc_last] using And.intro xy.property (le_refl xy.val.2)
    · simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc] using
        And.intro (γ.property.1.1 j) (γ.property.1.2 j)

private theorem occupies_start {N : ℕ} (xy : TimeInterval)
    (γ : jumpSimplex N xy) :
    pathOccupies (0 : Fin (N + 1)) (Fin.last N) xy γ xy.val.1 0 := by
  refine ⟨0, rfl, ?_, (endpoint_bounds γ _).1⟩
  simp only [Fin.castSucc_zero, Simplex.withEndpoints, Fin.cons_zero]
  exact le_rfl

private theorem occupies_end {N : ℕ} (xy : TimeInterval)
    (γ : jumpSimplex N xy) :
    pathOccupies (0 : Fin (N + 1)) (Fin.last N) xy γ xy.val.2 (Fin.last N) := by
  refine ⟨Fin.last _, by simp, (endpoint_bounds γ _).2, ?_⟩
  simp only [Simplex.withEndpoints, Fin.succ_last, Fin.cons_last, Fin.snoc_last]
  exact le_rfl

/-- The four ordinary last-passage values satisfy the quadrangle comparison
by the completed path crossing and exchange of DOV Proposition 3.8. -/
theorem lastPassage_quadrangle {N : ℕ} (f : RowProfiles N)
    (x x' y y' : ℝ) (hxx : x ≤ x') (hxy : x' ≤ y) (hyy : y ≤ y') :
    lastPassage f ⟨(x, y'), hxx.trans (hxy.trans hyy)⟩ +
        lastPassage f ⟨(x', y), hxy⟩ ≤
      lastPassage f ⟨(x, y), hxx.trans hxy⟩ +
        lastPassage f ⟨(x', y'), hxy.trans hyy⟩ := by
  let a : TimeInterval := ⟨(x, y'), hxx.trans (hxy.trans hyy)⟩
  let b : TimeInterval := ⟨(x', y), hxy⟩
  let full := rowSlice f 0 (Fin.last N) (Fin.zero_le _)
  have hfull : full = f := by
    funext i
    apply congrArg f
    exact Fin.ext (Nat.zero_add _)
  -- Attain the two crossed maxima and bracket their common time interval.
  obtain ⟨A, hA, _⟩ := lastPassage_attained_ordinary full a
  obtain ⟨B, hB, _⟩ := lastPassage_attained_ordinary full b
  obtain ⟨i, hi⟩ := pathOccupies_nonempty (Fin.zero_le (Fin.last N)) A
    (show x' ∈ Set.Icc x y' from ⟨hxx, hxy.trans hyy⟩)
  obtain ⟨j, hj⟩ := pathOccupies_nonempty (Fin.zero_le (Fin.last N)) A
    (show y ∈ Set.Icc x y' from ⟨hxx.trans hxy, hyy⟩)
  -- The second path starts at the first row and ends at the last row.
  obtain ⟨u, _, q, hOB, hOA⟩ := finite_paths_cross (Fin.zero_le (Fin.last N))
    (Fin.zero_le (Fin.last N)) b a B A hxy
    (fun _ h => h) (fun _ h => ⟨hxx.trans h.1, h.2.trans hyy⟩)
    (occupies_start b B) hi (Fin.zero_le i)
    (occupies_end b B) hj (Fin.le_last j)
  -- Exchange suffixes and bound each resulting path by its straight maximum.
  obtain ⟨_, _, _, _, A', B', _, _, _, _, hex⟩ :=
    finite_paths_exchange f (Fin.zero_le (Fin.last N)) (Fin.zero_le (Fin.last N))
      a b A B hOA hOB
  have hA' : pathLength full ⟨(x, y), hxx.trans hxy⟩ A' ≤
      lastPassage full ⟨(x, y), hxx.trans hxy⟩ :=
    le_csSup (pathLength_range_compact_bounded_ordinary full _).2.2.1 (Set.mem_range_self A')
  have hB' : pathLength full ⟨(x', y'), hxy.trans hyy⟩ B' ≤
      lastPassage full ⟨(x', y'), hxy.trans hyy⟩ :=
    le_csSup (pathLength_range_compact_bounded_ordinary full _).2.2.1 (Set.mem_range_self B')
  have hsum : lastPassage full a + lastPassage full b ≤
      lastPassage full ⟨(x, y), hxx.trans hxy⟩ +
        lastPassage full ⟨(x', y'), hxy.trans hyy⟩ := by
    rw [← hA, ← hB, ← hex]
    exact add_le_add hA' hB'
  rw [hfull] at hsum
  exact hsum

/-- The literal centered preliminary field inherits the quadrangle inequality
on the physical domain, by `preliminaryAirySheet_apply` and
`lastPassage_quadrangle` (DOV Lemma 9.1). -/
theorem preliminaryAirySheet_quadrangle {n : ℕ} (f : RowProfiles n)
    (x x' y y' : ℝ) (hxx : x ≤ x') (hyy : y ≤ y')
    (hguard : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x' ≤
      rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y) :
    preliminaryAirySheet f (x, y') + preliminaryAirySheet f (x', y) ≤
      preliminaryAirySheet f (x, y) + preliminaryAirySheet f (x', y') := by
  let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  have hs : airySheetPhysicalStart N x ≤ airySheetPhysicalStart N x' := by
    unfold airySheetPhysicalStart
    have hp : 0 ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
    nlinarith only [hxx, hp, mul_nonneg (sub_nonneg.mpr hxx) hp]
  have ht : rescaledMelonTime N y ≤ rescaledMelonTime N y' :=
    (rescaledMelonTime_strictMono N).monotone hyy
  have h1 := hs.trans (hguard.trans ht)
  have h2 := hs.trans hguard
  have h3 := hguard.trans ht
  -- Read all four literal physical intervals and cancel the affine centering.
  rw [preliminaryAirySheet_apply f x y' h1, preliminaryAirySheet_apply f x' y hguard,
    preliminaryAirySheet_apply f x y h2, preliminaryAirySheet_apply f x' y' h3]
  have h := lastPassage_quadrangle f (airySheetPhysicalStart N x)
    (airySheetPhysicalStart N x') (rescaledMelonTime N y) (rescaledMelonTime N y')
    hs hguard ht
  have hp : 0 ≤ rescaledMelonScale N := by unfold rescaledMelonScale; positivity
  have hm := mul_nonneg hp (sub_nonneg.mpr h)
  nlinarith only [hm]

/-- For each fixed ordered quadruple, the physical guard holds eventually, so
`preliminaryAirySheet_quadrangle` applies to every row profile (DOV §8). -/
theorem eventually_preliminaryAirySheet_quadrangle (x x' y y' : ℝ)
    (hxx : x ≤ x') (hyy : y ≤ y') :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ f : RowProfiles n,
      preliminaryAirySheet f (x, y') + preliminaryAirySheet f (x', y) ≤
        preliminaryAirySheet f (x, y) + preliminaryAirySheet f (x', y') := by
  filter_upwards [preliminaryAirySheet_guard_on_compact {(x', y)} isCompact_singleton] with n hn
  intro f
  exact preliminaryAirySheet_quadrangle f x x' y y' hxx hyy
    (hn (x', y) (Set.mem_singleton _))

/-- The closed comparison event has eventual probability one under the actual
preliminary-field laws, by `eventually_preliminaryAirySheet_quadrangle`. -/
theorem eventually_preliminaryAirySheet_quadrangle_law
    (P : ∀ n, ProbabilityMeasure (RowProfiles n)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (x x' y y' : ℝ) (hxx : x ≤ x') (hyy : y ≤ y') :
    ∀ᶠ n in atTop,
      ((P (φ n) : Measure (RowProfiles (φ n))).map preliminaryAirySheet)
        {s : C(ℝ × ℝ, ℝ) | s (x, y') + s (x', y) ≤ s (x, y) + s (x', y')} = 1 := by
  let C : Set C(ℝ × ℝ, ℝ) :=
    {s | s (x, y') + s (x', y) ≤ s (x, y) + s (x', y')}
  have hC : IsClosed C := isClosed_le ((continuous_eval_const _).add (continuous_eval_const _))
    ((continuous_eval_const _).add (continuous_eval_const _))
  -- Pull the eventual deterministic inequality back along the subsequence.
  filter_upwards [hφ.tendsto_atTop.eventually
    (eventually_preliminaryAirySheet_quadrangle x x' y y' hxx hyy)] with n hn
  change ((P (φ n) : Measure (RowProfiles (φ n))).map preliminaryAirySheet) C = 1
  rw [Measure.map_apply continuous_preliminaryAirySheet.measurable hC.measurableSet]
  have he : preliminaryAirySheet ⁻¹' C = Set.univ := Set.eq_univ_of_forall hn
  rw [he, measure_univ]

/-- DOV Lemma 9.1: a fixed ordered quadrangle holds almost surely under any
weak limit of the actual preliminary-field laws. -/
theorem preliminaryAirySheet_limit_quadrangle_fixed
    (P : ∀ n, ProbabilityMeasure (RowProfiles n)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Q : ℕ → ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hQ : ∀ n, (Q n : Measure C(ℝ × ℝ, ℝ)) =
      ((P (φ n) : Measure (RowProfiles (φ n))).map preliminaryAirySheet))
    (μ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hlim : Tendsto Q atTop (𝓝 μ))
    (x x' y y' : ℝ) (hxx : x ≤ x') (hyy : y ≤ y') :
    ∀ᵐ s ∂(μ : Measure C(ℝ × ℝ, ℝ)),
      s (x, y') + s (x', y) ≤ s (x, y) + s (x', y') := by
  let C : Set C(ℝ × ℝ, ℝ) :=
    {s | s (x, y') + s (x', y) ≤ s (x, y) + s (x', y')}
  have hC : IsClosed C := isClosed_le ((continuous_eval_const _).add (continuous_eval_const _))
    ((continuous_eval_const _).add (continuous_eval_const _))
  -- Portmanteau transfers the eventual unit mass of the closed event.
  have hevent : ∀ᶠ n in atTop, (Q n : Measure C(ℝ × ℝ, ℝ)) C = 1 := by
    filter_upwards [eventually_preliminaryAirySheet_quadrangle_law P φ hφ x x' y y' hxx hyy]
      with n hn
    rw [hQ n]
    exact hn
  have hlimsup : atTop.limsup (fun n => (Q n : Measure C(ℝ × ℝ, ℝ)) C) = 1 := by
    rw [Filter.limsup_congr hevent, limsup_const]
  apply (mem_ae_iff_prob_eq_one hC.measurableSet).mpr
  exact le_antisymm prob_le_one (hlimsup ▸ μ.limsup_measure_closed_le_of_tendsto hlim hC)

/-- DOV Lemma 9.1: every weak limit of the actual preliminary-field laws
satisfies all ordered quadrangle inequalities simultaneously. -/
theorem preliminaryAirySheet_limit_quadrangle
    (P : ∀ n, ProbabilityMeasure (RowProfiles n)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Q : ℕ → ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hQ : ∀ n, (Q n : Measure C(ℝ × ℝ, ℝ)) =
      ((P (φ n) : Measure (RowProfiles (φ n))).map preliminaryAirySheet))
    (μ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hlim : Tendsto Q atTop (𝓝 μ)) :
    ∀ᵐ s ∂(μ : Measure C(ℝ × ℝ, ℝ)), ∀ x x' y y' : ℝ, x ≤ x' → y ≤ y' →
      s (x, y') + s (x', y) ≤ s (x, y) + s (x', y') := by
  -- Intersect the fixed-coordinate events over the countable rational tuples.
  have hr : ∀ᵐ s ∂(μ : Measure C(ℝ × ℝ, ℝ)), ∀ a b c d : ℚ,
      a ≤ b → c ≤ d →
      s (a, d) + s (b, c) ≤ s (a, c) + s (b, d) := by
    apply ae_all_iff.mpr; intro a
    apply ae_all_iff.mpr; intro b
    apply ae_all_iff.mpr; intro c
    apply ae_all_iff.mpr; intro d
    by_cases hab : a ≤ b
    · by_cases hcd : c ≤ d
      · filter_upwards [preliminaryAirySheet_limit_quadrangle_fixed P φ hφ Q hQ μ hlim
          a b c d (by exact_mod_cast hab) (by exact_mod_cast hcd)] with s hs
        exact fun _ _ => hs
      · exact Filter.Eventually.of_forall (fun _ _ h => (hcd h).elim)
    · exact Filter.Eventually.of_forall (fun _ h _ => (hab h).elim)
  filter_upwards [hr] with s hs
  intro x x' y y' hxx hyy
  -- Minima and maxima preserve the order even when endpoints coincide.
  obtain ⟨a, _, _, ha⟩ := Real.exists_seq_rat_strictMono_tendsto x
  obtain ⟨b, _, _, hb⟩ := Real.exists_seq_rat_strictMono_tendsto x'
  obtain ⟨c, _, _, hc⟩ := Real.exists_seq_rat_strictMono_tendsto y
  obtain ⟨d, _, _, hd⟩ := Real.exists_seq_rat_strictMono_tendsto y'
  have hax : Tendsto (fun n => ((min (a n) (b n) : ℚ) : ℝ)) atTop (𝓝 x) := by
    simpa only [Rat.cast_min, min_eq_left hxx] using ha.min hb
  have hbx : Tendsto (fun n => ((max (a n) (b n) : ℚ) : ℝ)) atTop (𝓝 x') := by
    simpa only [Rat.cast_max, max_eq_right hxx] using ha.max hb
  have hcy : Tendsto (fun n => ((min (c n) (d n) : ℚ) : ℝ)) atTop (𝓝 y) := by
    simpa only [Rat.cast_min, min_eq_left hyy] using hc.min hd
  have hdy : Tendsto (fun n => ((max (c n) (d n) : ℚ) : ℝ)) atTop (𝓝 y') := by
    simpa only [Rat.cast_max, max_eq_right hyy] using hc.max hd
  -- Continuity of the sample field passes the rational inequalities to the limit.
  apply le_of_tendsto_of_tendsto
    ((s.continuous.tendsto _ |>.comp (hax.prodMk_nhds hdy)).add
      (s.continuous.tendsto _ |>.comp (hbx.prodMk_nhds hcy)))
    ((s.continuous.tendsto _ |>.comp (hax.prodMk_nhds hcy)).add
      (s.continuous.tendsto _ |>.comp (hbx.prodMk_nhds hdy)))
  exact Filter.Eventually.of_forall fun n => hs _ _ _ _ (min_le_max) (min_le_max)

end PathLaws.DL
