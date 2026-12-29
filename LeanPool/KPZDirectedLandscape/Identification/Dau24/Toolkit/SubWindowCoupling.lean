/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P10aBridgeDisintegration.ScaledPathLaw
public import Mathlib.Probability.ConditionalProbability
import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.CondLimit
import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.WallTransport
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAvoidingBridgeMonotone
import LeanPool.KPZDirectedLandscape.PathLaws.Measure.WeakClosedCoupling

/-!
# Dau24 toolkit: monotone coupling with walls on sub-windows (DAU-MCJ)

One-line case of Dauvergne 2024, Lemma 2.4. The lower path is conditioned to stay above `f` on a
closed set `J₁`, the upper path to stay above `g` on a closed set `J₂ ⊇ J₁`, with `f ≤ g` on `J₁`
and ordered endpoints. Strict clearance at an endpoint is required only if that endpoint belongs
to the corresponding closed set; positivity of the conditioning events is a consequence.

* `dau24_avoiding_bridge_subwindow_coupling`: the general statement.
* `dau24_subwindow_le_full_wall_coupling`: wall on `J` is below wall on `[a, b]`.
* `dau24_free_le_subwindow_coupling`: the free bridge is below the bridge with a wall on `J`.

The walls are approximated by full walls on `[a, b]` which agree with the given ones on `J₁`, `J₂`
and decrease to `-∞` elsewhere. The events increase to the sub-window events, the conditioned laws
converge weakly, and the closed pathwise order survives the limit.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace KPZIdentification.Dau24.Toolkit

open PathLaws PathLaws.DL

variable {a b : ℝ}

/-- Distance to `J`, with the point `b + 1` added so that the set is never empty. -/
private noncomputable def wallGap (b : ℝ) (J : Set ℝ) (t : ℝ) : ℝ :=
  Metric.infDist t (J ∪ {b + 1})

private theorem wallGap_nonneg (J : Set ℝ) (t : ℝ) : 0 ≤ wallGap b J t := Metric.infDist_nonneg

private theorem continuous_wallGap (J : Set ℝ) : Continuous (wallGap b J) :=
  Metric.continuous_infDist_pt _

private theorem wallGap_of_mem {J : Set ℝ} {t : ℝ} (h : t ∈ J) : wallGap b J t = 0 :=
  Metric.infDist_zero_of_mem (Or.inl h)

private theorem mem_of_wallGap_eq_zero {J : Set ℝ} (hJ : IsClosed J) {t : ℝ} (ht : t ≤ b)
    (h : wallGap b J t = 0) : t ∈ J := by
  by_contra hn
  have hnot : t ∉ J ∪ {b + 1} := by
    rintro (h' | h')
    · exact hn h'
    · rw [Set.mem_singleton_iff] at h'
      linarith
  have hpos := ((hJ.union isClosed_singleton).notMem_iff_infDist_pos ⟨b + 1, Or.inr rfl⟩).1 hnot
  exact hpos.ne' h

private theorem wallGap_anti {J₁ J₂ : Set ℝ} (hJ : J₁ ⊆ J₂) (t : ℝ) :
    wallGap b J₂ t ≤ wallGap b J₁ t :=
  Metric.infDist_le_infDist_of_subset (Set.union_subset_union_left _ hJ) ⟨b + 1, Or.inr rfl⟩

private theorem eventually_sub_mul_lt (c ψ x : ℝ) (hψ : 0 ≤ ψ) (h : ψ = 0 → c < x) :
    ∀ᶠ K : ℕ in atTop, c - K * ψ < x := by
  rcases hψ.eq_or_lt with h0 | hpos
  · refine Eventually.of_forall fun K => ?_
    rw [← h0, mul_zero, sub_zero]
    exact h h0.symm
  · obtain ⟨N, hN⟩ := exists_nat_gt ((c - x) / ψ)
    refine eventually_atTop.2 ⟨N, fun K hK => ?_⟩
    have hK' : (N : ℝ) ≤ K := by exact_mod_cast hK
    have := (div_lt_iff₀ hpos).1 (hN.trans_le hK')
    linarith

/-- The events "above the approximating full wall". -/
private def approxEvent (a b : ℝ) (w : ℝ → ℝ) (J : Set ℝ) (N k : ℕ) : Set C(Set.Icc a b, ℝ) :=
  {Z | ∀ u : Set.Icc a b, w u - ((k + N : ℕ) : ℝ) * wallGap b J u < Z u}

private theorem monotone_approxEvent (w : ℝ → ℝ) (J : Set ℝ) (N : ℕ) :
    Monotone (approxEvent a b w J N) := by
  intro k l hkl Z hZ u
  have hc : ((k + N : ℕ) : ℝ) ≤ ((l + N : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hkl N
  have := mul_le_mul_of_nonneg_right hc (wallGap_nonneg (b := b) J u)
  have hu := hZ u
  linarith

/-- The approximating events increase to the event "above `w` on `J`". -/
private theorem iUnion_approxEvent {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc a b)) {J : Set ℝ}
    (hJ : IsClosed J) (N : ℕ) :
    ⋃ k, approxEvent a b w J N k = {Z | ∀ u : Set.Icc a b, u.val ∈ J → w u < Z u} := by
  ext Z
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩ u hu
    have := hk u
    rwa [wallGap_of_mem hu, mul_zero, sub_zero] at this
  · intro hZ
    have hW : Continuous (fun u : Set.Icc a b => w u) := hw.domRestrict
    have hψ : Continuous (fun u : Set.Icc a b => wallGap b J u) :=
      (continuous_wallGap J).comp continuous_subtypeVal
    let U : ℕ → Set (Set.Icc a b) := fun k =>
      {u | w u - ((k + N : ℕ) : ℝ) * wallGap b J u < Z u}
    have hUo (k : ℕ) : IsOpen (U k) :=
      isOpen_lt (hW.sub (continuous_const.mul hψ)) Z.continuous
    have hUm : Monotone U := by
      intro k l hkl u hu
      have hc : ((k + N : ℕ) : ℝ) ≤ ((l + N : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hkl N
      have := mul_le_mul_of_nonneg_right hc (wallGap_nonneg (b := b) J u)
      change w u - ((k + N : ℕ) : ℝ) * wallGap b J u < Z u at hu
      change w u - ((l + N : ℕ) : ℝ) * wallGap b J u < Z u
      linarith
    have hcov : (Set.univ : Set (Set.Icc a b)) ⊆ ⋃ k, U k := by
      intro u _
      obtain ⟨K, hK⟩ := eventually_atTop.1 (eventually_sub_mul_lt (w u) (wallGap b J u) (Z u)
        (wallGap_nonneg J u) (fun h => hZ u (mem_of_wallGap_eq_zero hJ u.property.2 h)))
      exact Set.mem_iUnion.2 ⟨K, hK (K + N) (Nat.le_add_right K N)⟩
    obtain ⟨k, hk⟩ := isCompact_univ.elim_directed_cover U hUo hcov hUm.directed_le
    exact ⟨k, fun u => hk (Set.mem_univ u)⟩

private theorem ne_zero_of_map_eq_cond {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (Q : ProbabilityMeasure Ω') (p : Ω' → Ω) {μ : Measure Ω} {A : Set Ω}
    (h : (Q.map p : Measure Ω) = cond μ A) : μ A ≠ 0 := by
  intro h0
  rw [cond_eq_zero_of_meas_eq_zero h0] at h
  exact IsProbabilityMeasure.ne_zero (Q.map p : Measure Ω) h

/-- **Monotone coupling of avoiding bridges with walls on closed sub-windows (DAU-MCJ).**
Let `J₁ ⊆ J₂` be closed, `f ≤ g` on `J₁ ∩ [a, b]`, `x ≤ X` and `y ≤ Y`. The variance-`v` bridge
from `x` to `y` conditioned to exceed `f` on `J₁` and the bridge from `X` to `Y` conditioned to
exceed `g` on `J₂` can be coupled so that the first path is everywhere below the second. -/
theorem dau24_avoiding_bridge_subwindow_coupling (v : ℝ≥0) (hv : 0 < v) (hab : a < b)
    (J₁ J₂ : Set ℝ) (hJ₁ : IsClosed J₁) (hJ₂ : IsClosed J₂) (hJ : J₁ ⊆ J₂)
    (f g : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hfg : ∀ u ∈ J₁ ∩ Set.Icc a b, f u ≤ g u)
    (x y X Y : ℝ) (hxX : x ≤ X) (hyY : y ≤ Y)
    (hfx : a ∈ J₁ → f a < x) (hfy : b ∈ J₁ → f b < y)
    (hgX : a ∈ J₂ → g a < X) (hgY : b ∈ J₂ → g b < Y) :
    ∃ Q : ProbabilityMeasure (C(Set.Icc a b, ℝ) × C(Set.Icc a b, ℝ)),
      (Q.map Prod.fst : Measure _) = cond (brownianBridgeLaw hab x y
        (scaledPathLaw v standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
          {Z | ∀ u : Set.Icc a b, u.val ∈ J₁ → f u < Z u} ∧
      (Q.map Prod.snd : Measure _) = cond (brownianBridgeLaw hab X Y
        (scaledPathLaw v standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
          {Z | ∀ u : Set.Icc a b, u.val ∈ J₂ → g u < Z u} ∧
      (Q : Measure (C(Set.Icc a b, ℝ) × C(Set.Icc a b, ℝ))) {z | ∀ u, z.1 u ≤ z.2 u} = 1 := by
  let m : ℝ → ℝ := fun t => min (f t) (g t)
  have hm : ContinuousOn m (Set.Icc a b) :=
    fun t ht => (hf t ht).min (hg t ht)
  -- On `J₁` the lower wall `min f g` is `f`.
  have hev : {Z : C(Set.Icc a b, ℝ) | ∀ u : Set.Icc a b, u.val ∈ J₁ → m u < Z u} =
      {Z | ∀ u : Set.Icc a b, u.val ∈ J₁ → f u < Z u} := by
    ext Z
    refine forall_congr' fun u => forall_congr' fun hu => ?_
    change min (f u) (g u) < Z u ↔ _
    rw [min_eq_left (hfg u ⟨hu, u.property⟩)]
  -- Beyond some `N`, the approximating walls clear all four endpoints.
  have e1 := eventually_sub_mul_lt (m a) (wallGap b J₁ a) x (wallGap_nonneg _ _) fun h =>
    (min_le_left _ _).trans_lt (hfx (mem_of_wallGap_eq_zero hJ₁ hab.le h))
  have e2 := eventually_sub_mul_lt (m b) (wallGap b J₁ b) y (wallGap_nonneg _ _) fun h =>
    (min_le_left _ _).trans_lt (hfy (mem_of_wallGap_eq_zero hJ₁ le_rfl h))
  have e3 := eventually_sub_mul_lt (g a) (wallGap b J₂ a) X (wallGap_nonneg _ _) fun h =>
    hgX (mem_of_wallGap_eq_zero hJ₂ hab.le h)
  have e4 := eventually_sub_mul_lt (g b) (wallGap b J₂ b) Y (wallGap_nonneg _ _) fun h =>
    hgY (mem_of_wallGap_eq_zero hJ₂ le_rfl h)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and e4)))
  have hcont {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc a b)) (J : Set ℝ) (k : ℕ) :
      ContinuousOn (fun t => w t - ((k + N : ℕ) : ℝ) * wallGap b J t) (Set.Icc a b) :=
    hw.sub (continuous_const.mul (continuous_wallGap J)).continuousOn
  have hcouple (k : ℕ) := dau24_avoiding_bridge_full_wall_coupling v hv hab
    (fun t => m t - ((k + N : ℕ) : ℝ) * wallGap b J₁ t)
    (fun t => g t - ((k + N : ℕ) : ℝ) * wallGap b J₂ t)
    (hcont hm J₁ k) (hcont hg J₂ k) x y X Y hxX hyY
    (hN (k + N) (Nat.le_add_left N k)).1 (hN (k + N) (Nat.le_add_left N k)).2.1
    (hN (k + N) (Nat.le_add_left N k)).2.2.1 (hN (k + N) (Nat.le_add_left N k)).2.2.2
    (fun u _ => sub_le_sub (min_le_right _ _)
      (mul_le_mul_of_nonneg_left (wallGap_anti hJ u) (Nat.cast_nonneg _)))
  choose Q h1 h2 ho using hcouple
  set μ₁ : Measure C(Set.Icc a b, ℝ) :=
    (brownianBridgeLaw hab x y (scaledPathLaw v standardWienerPathLaw) :
      Measure C(Set.Icc a b, ℝ))
  set μ₂ : Measure C(Set.Icc a b, ℝ) :=
    (brownianBridgeLaw hab X Y (scaledPathLaw v standardWienerPathLaw) :
      Measure C(Set.Icc a b, ℝ))
  have hp1 (k : ℕ) : μ₁ (approxEvent a b m J₁ N k) ≠ 0 := ne_zero_of_map_eq_cond _ _ (h1 k)
  have hp2 (k : ℕ) : μ₂ (approxEvent a b g J₂ N k) ≠ 0 := ne_zero_of_map_eq_cond _ _ (h2 k)
  have hq1 : μ₁ (⋃ k, approxEvent a b m J₁ N k) ≠ 0 := fun h =>
    hp1 0 (measure_mono_null (Set.subset_iUnion _ 0) h)
  have hq2 : μ₂ (⋃ k, approxEvent a b g J₂ N k) ≠ 0 := fun h =>
    hp2 0 (measure_mono_null (Set.subset_iUnion _ 0) h)
  have t1 := dau24_tendsto_cond_of_monotone μ₁ (approxEvent a b m J₁ N)
    (fun k => dau24_measurableSet_above _ (hcont hm J₁ k)) (monotone_approxEvent m J₁ N) hp1 hq1
  have t2 := dau24_tendsto_cond_of_monotone μ₂ (approxEvent a b g J₂ N)
    (fun k => dau24_measurableSet_above _ (hcont hg J₂ k)) (monotone_approxEvent g J₂ N) hp2 hq2
  have hclosed : IsClosed {z : C(Set.Icc a b, ℝ) × C(Set.Icc a b, ℝ) | ∀ u, z.1 u ≤ z.2 u} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_le (by fun_prop) (by fun_prop)
  have c1 (k : ℕ) : dau24CondProb μ₁ (approxEvent a b m J₁ N k) (hp1 k) = (Q k).map Prod.fst :=
    ProbabilityMeasure.toMeasure_injective (h1 k).symm
  have c2 (k : ℕ) : dau24CondProb μ₂ (approxEvent a b g J₂ N k) (hp2 k) = (Q k).map Prod.snd :=
    ProbabilityMeasure.toMeasure_injective (h2 k).symm
  obtain ⟨P, hP1, hP2, hPo⟩ := exists_closed_coupling_of_marginal_tendsto Q _ _
    (t1.congr c1) (t2.congr c2) _ hclosed ho
  refine ⟨P, ?_, ?_, hPo⟩
  · rw [hP1, dau24CondProb_toMeasure, iUnion_approxEvent hm hJ₁, hev]
  · rw [hP2, dau24CondProb_toMeasure, iUnion_approxEvent hg hJ₂]

/-- **DAU-MCJ (i).** The bridge with a wall on a closed set `J` is stochastically below the bridge
with the same wall on all of `[a, b]`, with monotonicity in the endpoints. -/
theorem dau24_subwindow_le_full_wall_coupling (v : ℝ≥0) (hv : 0 < v) (hab : a < b)
    (J : Set ℝ) (hJ : IsClosed J) (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc a b))
    (x y X Y : ℝ) (hxX : x ≤ X) (hyY : y ≤ Y)
    (hgx : a ∈ J → g a < x) (hgy : b ∈ J → g b < y) (hgX : g a < X) (hgY : g b < Y) :
    ∃ Q : ProbabilityMeasure (C(Set.Icc a b, ℝ) × C(Set.Icc a b, ℝ)),
      (Q.map Prod.fst : Measure _) = cond (brownianBridgeLaw hab x y
        (scaledPathLaw v standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
          {Z | ∀ u : Set.Icc a b, u.val ∈ J → g u < Z u} ∧
      (Q.map Prod.snd : Measure _) = cond (brownianBridgeLaw hab X Y
        (scaledPathLaw v standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
          {Z | ∀ u : Set.Icc a b, g u < Z u} ∧
      (Q : Measure (C(Set.Icc a b, ℝ) × C(Set.Icc a b, ℝ))) {z | ∀ u, z.1 u ≤ z.2 u} = 1 := by
  have h := dau24_avoiding_bridge_subwindow_coupling v hv hab J Set.univ hJ isClosed_univ
    (Set.subset_univ J) g g hg hg (fun _ _ => le_rfl) x y X Y hxX hyY hgx hgy
    (fun _ => hgX) (fun _ => hgY)
  simpa only [Set.mem_univ, true_imp_iff] using h

/-- **DAU-MCJ (ii).** The free bridge is stochastically below the bridge with a wall on a closed
set `J`, with monotonicity in the endpoints. -/
theorem dau24_free_le_subwindow_coupling (v : ℝ≥0) (hv : 0 < v) (hab : a < b)
    (J : Set ℝ) (hJ : IsClosed J) (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc a b))
    (x y X Y : ℝ) (hxX : x ≤ X) (hyY : y ≤ Y)
    (hgX : a ∈ J → g a < X) (hgY : b ∈ J → g b < Y) :
    ∃ Q : ProbabilityMeasure (C(Set.Icc a b, ℝ) × C(Set.Icc a b, ℝ)),
      Q.map Prod.fst = brownianBridgeLaw hab x y (scaledPathLaw v standardWienerPathLaw) ∧
      (Q.map Prod.snd : Measure _) = cond (brownianBridgeLaw hab X Y
        (scaledPathLaw v standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
          {Z | ∀ u : Set.Icc a b, u.val ∈ J → g u < Z u} ∧
      (Q : Measure (C(Set.Icc a b, ℝ) × C(Set.Icc a b, ℝ))) {z | ∀ u, z.1 u ≤ z.2 u} = 1 := by
  obtain ⟨Q, h1, h2, ho⟩ := dau24_avoiding_bridge_subwindow_coupling v hv hab ∅ J isClosed_empty hJ
    (Set.empty_subset J) g g hg hg (fun _ _ => le_rfl) x y X Y hxX hyY
    (fun h => absurd h (Set.notMem_empty a)) (fun h => absurd h (Set.notMem_empty b)) hgX hgY
  refine ⟨Q, ProbabilityMeasure.toMeasure_injective (h1.trans ?_), h2, ho⟩
  have huniv : {Z : C(Set.Icc a b, ℝ) | ∀ u : Set.Icc a b, u.val ∈ (∅ : Set ℝ) → g u < Z u} =
      Set.univ := Set.eq_univ_of_forall fun _ _ hu => absurd hu (Set.notMem_empty _)
  rw [huniv, cond_univ]

end KPZIdentification.Dau24.Toolkit
