/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalGeodesics
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteEndpointContinuity
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Finite extremal geodesic continuity -/

@[expose] public section

namespace PathLaws.DL

/-- The least maximizing jump tuple from DOV Lemma 3.5, L:mono-path. -/
noncomputable def leastOptimizer {k : ℕ} (f : RowProfiles k) (xy : TimeInterval) :
    jumpSimplex k xy :=
  Classical.choose (exists_extremal_optimizers f xy)

/-- The greatest maximizing jump tuple from DOV Lemma 3.5, L:mono-path. -/
noncomputable def greatestOptimizer {k : ℕ} (f : RowProfiles k) (xy : TimeInterval) :
    jumpSimplex k xy :=
  Classical.choose (Classical.choose_spec (exists_extremal_optimizers f xy))

/-- The chosen tuples are optimal and bound every optimizer coordinatewise
(DOV Lemma 3.5, L:mono-path). -/
theorem extremalOptimizer_spec {k : ℕ} (f : RowProfiles k) (xy : TimeInterval) :
    pathLength f xy (leastOptimizer f xy) = lastPassage f xy ∧
    pathLength f xy (greatestOptimizer f xy) = lastPassage f xy ∧
    ∀ t : jumpSimplex k xy, pathLength f xy t = lastPassage f xy →
      (∀ i, (leastOptimizer f xy).val i ≤ t.val i) ∧
      (∀ i, t.val i ≤ (greatestOptimizer f xy).val i) := by
  -- Both choices come from the simultaneous extremal existence theorem.
  exact Classical.choose_spec (Classical.choose_spec (exists_extremal_optimizers f xy))

/-- The canonical extremal coordinates are monotone in both endpoints
(DOV Lemma 3.5, L:mono-path). -/
theorem extremalOptimizer_mono {k : ℕ} (f : RowProfiles k) (a b : TimeInterval)
    (ha : a.val.1 ≤ b.val.1) (hb : a.val.2 ≤ b.val.2) :
    (∀ i, (leastOptimizer f a).val i ≤ (leastOptimizer f b).val i) ∧
    (∀ i, (greatestOptimizer f a).val i ≤ (greatestOptimizer f b).val i) := by
  -- Apply endpoint monotonicity to the two canonical extremal pairs.
  have hₐ := extremalOptimizer_spec f a
  have hᵦ := extremalOptimizer_spec f b
  exact extremal_optimizers_mono f a b ha hb _ _ _ _ hₐ.1 hₐ.2.1 hᵦ.1 hᵦ.2.1
    (fun t ht => (hₐ.2.2 t ht).1) (fun t ht => (hᵦ.2.2 t ht).2)

/-- Limits of feasible maximizing tuples remain maximizing (DOV §2.1, E:lp-gaps). -/
theorem optimizer_closed_limit {k : ℕ} {ι : Type*} (f : RowProfiles k)
    (l : Filter ι) [l.NeBot] (x : ι → TimeInterval) (xy : TimeInterval)
    (t : ∀ n, jumpSimplex k (x n)) (u : Fin k → ℝ)
    (hx : Filter.Tendsto x l (nhds xy))
    (ht : Filter.Tendsto (fun n => (t n).val) l (nhds u))
    (hopt : ∀ n, pathLength f (x n) (t n) = lastPassage f (x n)) :
    ∃ hu : u ∈ jumpSimplex k xy,
      pathLength f xy ⟨u, hu⟩ = lastPassage f xy := by
  -- Closed endpoint bounds and weak ordering survive coordinatewise limits.
  have htcoord (i : Fin k) : Filter.Tendsto (fun n => (t n).val i) l (nhds (u i)) :=
    (continuous_apply i).tendsto u |>.comp ht
  have hx₁ : Filter.Tendsto (fun n => (x n).val.1) l (nhds xy.val.1) :=
    (continuous_fst.comp continuous_subtype_val).tendsto xy |>.comp hx
  have hx₂ : Filter.Tendsto (fun n => (x n).val.2) l (nhds xy.val.2) :=
    (continuous_snd.comp continuous_subtype_val).tendsto xy |>.comp hx
  have hu : u ∈ jumpSimplex k xy := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      exact le_of_tendsto_of_tendsto hx₁ (htcoord i) (Filter.Eventually.of_forall fun n => (t
        n).property.1.1 i)
    · intro i
      exact le_of_tendsto_of_tendsto (htcoord i) hx₂ (Filter.Eventually.of_forall fun n => (t
        n).property.1.2 i)
    · intro i j hij
      exact le_of_tendsto_of_tendsto (htcoord i) (htcoord j)
        (Filter.Eventually.of_forall fun n => (t n).property.2 hij)
  refine ⟨hu, ?_⟩
  -- The gap formula gives joint continuity of length in endpoints and jumps.
  have hgap : Continuous (fun v : Fin k → ℝ => ∑ j : Fin k, gap f j (v j)) := by
    apply continuous_finsetSum
    intro j _
    exact ((f j.succ).continuous.comp (continuous_apply j)).sub
      ((f j.castSucc).continuous.comp (continuous_apply j))
  have hlength : Filter.Tendsto
      (fun n => f (Fin.last k) (x n).val.2 - f 0 (x n).val.1 -
        ∑ j : Fin k, gap f j ((t n).val j)) l
      (nhds (f (Fin.last k) xy.val.2 - f 0 xy.val.1 - ∑ j : Fin k, gap f j (u j))) :=
    (((f (Fin.last k)).continuous.tendsto _).comp hx₂ |>.sub
      (((f 0).continuous.tendsto _).comp hx₁)).sub (hgap.tendsto u |>.comp ht)
  have hlp := (continuous_lastPassage_endpoints f).tendsto xy |>.comp hx
  have heq : (fun n => f (Fin.last k) (x n).val.2 - f 0 (x n).val.1 -
      ∑ j : Fin k, gap f j ((t n).val j)) = fun n => lastPassage f (x n) := by
    funext n
    change f (Fin.last k) (x n).val.2 - f 0 (x n).val.1 - gapSum f (t n) = _
    rw [← pathLength_eq_endpoints_sub_gapSum_aux f (x n) (t n)]
    exact hopt n
  rw [heq] at hlength
  have h := tendsto_nhds_unique hlength hlp
  rw [pathLength_eq_endpoints_sub_gapSum_aux]
  exact h

private def translateInterval (xy : TimeInterval) (d : ℝ) : TimeInterval :=
  ⟨(xy.val.1 + d, xy.val.2 + d), add_le_add xy.property le_rfl⟩

private noncomputable def shiftAmount (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem shiftAmount_pos (n : ℕ) : 0 < shiftAmount n := by
  dsimp [shiftAmount]
  positivity

private theorem shiftAmount_antitone : Antitone shiftAmount := by
  -- Reciprocals reverse the order of the positive denominators.
  intro m n hmn
  dsimp [shiftAmount]
  apply one_div_le_one_div_of_le
  · positivity
  · exact_mod_cast Nat.add_le_add_right hmn 1

private theorem shiftAmount_tendsto : Filter.Tendsto shiftAmount Filter.atTop (nhds 0) := by
  change Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

private theorem translateInterval_tendsto (xy : TimeInterval) {d : ℕ → ℝ}
    (hd : Filter.Tendsto d Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => translateInterval xy (d n)) Filter.atTop (nhds xy) := by
  -- Both endpoint coordinates converge after the common translation vanishes.
  apply tendsto_subtype_rng.mpr
  have h₁ : Filter.Tendsto (fun n => xy.val.1 + d n) Filter.atTop (nhds (xy.val.1 + 0)) :=
    tendsto_const_nhds.add hd
  have h₂ : Filter.Tendsto (fun n => xy.val.2 + d n) Filter.atTop (nhds (xy.val.2 + 0)) :=
    tendsto_const_nhds.add hd
  have h := h₁.prodMk h₂
  rw [← nhds_prod_eq] at h
  simpa only [translateInterval, add_zero, Prod.mk.eta] using h

private theorem shifted_greatest_tendsto {k : ℕ} (f : RowProfiles k) (xy : TimeInterval) :
    Filter.Tendsto (fun n => (greatestOptimizer f (translateInterval xy (shiftAmount n))).val)
      Filter.atTop (nhds (greatestOptimizer f xy).val) := by
  let x : ℕ → TimeInterval := fun n => translateInterval xy (shiftAmount n)
  let t : ∀ n, jumpSimplex k (x n) := fun n => greatestOptimizer f (x n)
  let u : Fin k → ℝ := fun i => sInf (Set.range fun n => (t n).val i)
  -- Increasing n shifts both endpoints left, making the greatest tuple decrease.
  have hanti (i : Fin k) : Antitone (fun n => (t n).val i) := by
    intro m n hmn
    apply (extremalOptimizer_mono f (x n) (x m) ?_ ?_).2 i
    · exact add_le_add le_rfl (shiftAmount_antitone hmn)
    · exact add_le_add le_rfl (shiftAmount_antitone hmn)
  -- Every shifted tuple lies above the greatest tuple at the original endpoints.
  have hbound (n : ℕ) (i : Fin k) : (greatestOptimizer f xy).val i ≤ (t n).val i := by
    apply (extremalOptimizer_mono f xy (x n) ?_ ?_).2 i <;>
      exact le_add_of_nonneg_right (shiftAmount_pos n).le
  -- Monotone convergence applies separately to each of the finitely many coordinates.
  have hlimit : Filter.Tendsto (fun n => (t n).val) Filter.atTop (nhds u) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_atTop_ciInf (hanti i)
    exact ⟨(greatestOptimizer f xy).val i, by rintro _ ⟨n, rfl⟩; exact hbound n i⟩
  -- Closedness makes the coordinatewise limit an optimizer at the target endpoints.
  obtain ⟨hu, huopt⟩ := optimizer_closed_limit f Filter.atTop x xy t u
    (translateInterval_tendsto xy shiftAmount_tendsto) hlimit
    (fun n => (extremalOptimizer_spec f (x n)).2.1)
  have heq : u = (greatestOptimizer f xy).val := by
    funext i
    apply le_antisymm
    · exact (extremalOptimizer_spec f xy).2.2 ⟨u, hu⟩ huopt |>.2 i
    · exact le_of_tendsto_of_tendsto tendsto_const_nhds
        ((continuous_apply i).tendsto u |>.comp hlimit)
        (Filter.Eventually.of_forall fun n => hbound n i)
  simpa only [x, t, heq] using hlimit

private theorem shifted_least_tendsto {k : ℕ} (f : RowProfiles k) (xy : TimeInterval) :
    Filter.Tendsto (fun n => (leastOptimizer f (translateInterval xy (-shiftAmount n))).val)
      Filter.atTop (nhds (leastOptimizer f xy).val) := by
  let x : ℕ → TimeInterval := fun n => translateInterval xy (-shiftAmount n)
  let t : ∀ n, jumpSimplex k (x n) := fun n => leastOptimizer f (x n)
  let u : Fin k → ℝ := fun i => sSup (Set.range fun n => (t n).val i)
  -- Increasing n shifts both endpoints right, making the least tuple increase.
  have hmono (i : Fin k) : Monotone (fun n => (t n).val i) := by
    intro m n hmn
    apply (extremalOptimizer_mono f (x m) (x n) ?_ ?_).1 i
    · exact add_le_add le_rfl (neg_le_neg (shiftAmount_antitone hmn))
    · exact add_le_add le_rfl (neg_le_neg (shiftAmount_antitone hmn))
  -- Every shifted tuple lies below the least tuple at the original endpoints.
  have hbound (n : ℕ) (i : Fin k) : (t n).val i ≤ (leastOptimizer f xy).val i := by
    apply (extremalOptimizer_mono f (x n) xy ?_ ?_).1 i <;>
      exact add_le_of_nonpos_right (neg_nonpos.mpr (shiftAmount_pos n).le)
  -- Monotone convergence applies separately to each coordinate.
  have hlimit : Filter.Tendsto (fun n => (t n).val) Filter.atTop (nhds u) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_atTop_ciSup (hmono i)
    exact ⟨(leastOptimizer f xy).val i, by rintro _ ⟨n, rfl⟩; exact hbound n i⟩
  -- Closedness and extremality identify the limit with the least optimizer.
  have hx := translateInterval_tendsto xy (d := fun n => -shiftAmount n) (by
    simpa only [neg_zero] using shiftAmount_tendsto.neg)
  obtain ⟨hu, huopt⟩ := optimizer_closed_limit f Filter.atTop x xy t u hx hlimit
    (fun n => (extremalOptimizer_spec f (x n)).1)
  have heq : u = (leastOptimizer f xy).val := by
    funext i
    apply le_antisymm
    · exact le_of_tendsto_of_tendsto ((continuous_apply i).tendsto u |>.comp hlimit)
        tendsto_const_nhds (Filter.Eventually.of_forall fun n => hbound n i)
    · exact (extremalOptimizer_spec f xy).2.2 ⟨u, hu⟩ huopt |>.1 i
  simpa only [x, t, heq] using hlimit

/-- The greatest optimizer coordinates are continuous from above in both endpoints
(DOV Lemma 3.5, L:mono-path). -/
theorem greatestOptimizer_tendsto_from_above {k : ℕ} {ι : Type*} (f : RowProfiles k)
    (l : Filter ι) (x : ι → TimeInterval) (xy : TimeInterval)
    (hx : Filter.Tendsto x l (nhds xy))
    (ha : ∀ᶠ n in l, xy.val.1 ≤ (x n).val.1)
    (hb : ∀ᶠ n in l, xy.val.2 ≤ (x n).val.2) :
    Filter.Tendsto (fun n => (greatestOptimizer f (x n)).val) l
      (nhds (greatestOptimizer f xy).val) := by
  -- Below, monotonicity compares with the optimizer at the limiting endpoints.
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_order.mpr
  constructor
  · intro c hc
    filter_upwards [ha, hb] with n hna hnb
    exact hc.trans_le ((extremalOptimizer_mono f xy (x n) hna hnb).2 i)
  · intro c hc
    -- Choose one positive shift whose greatest coordinate is already below c.
    have hshift := ((continuous_apply i).tendsto (greatestOptimizer f xy).val).comp
      (shifted_greatest_tendsto f xy)
    obtain ⟨m, hm⟩ := (hshift.eventually_lt_const hc).exists
    have hx₁ := (continuous_fst.comp continuous_subtype_val).tendsto xy |>.comp hx
    have hx₂ := (continuous_snd.comp continuous_subtype_val).tendsto xy |>.comp hx
    have h₁ := hx₁.eventually_lt_const (lt_add_of_pos_right _ (shiftAmount_pos m))
    have h₂ := hx₂.eventually_lt_const (lt_add_of_pos_right _ (shiftAmount_pos m))
    -- Eventually both moving endpoints lie below this fixed shifted interval.
    filter_upwards [h₁, h₂] with n hn₁ hn₂
    exact lt_of_le_of_lt
      ((extremalOptimizer_mono f (x n) (translateInterval xy (shiftAmount m))
        hn₁.le hn₂.le).2 i) hm

/-- The least optimizer coordinates are continuous from below in both endpoints
(DOV Lemma 3.5, L:mono-path). -/
theorem leastOptimizer_tendsto_from_below {k : ℕ} {ι : Type*} (f : RowProfiles k)
    (l : Filter ι) (x : ι → TimeInterval) (xy : TimeInterval)
    (hx : Filter.Tendsto x l (nhds xy))
    (ha : ∀ᶠ n in l, (x n).val.1 ≤ xy.val.1)
    (hb : ∀ᶠ n in l, (x n).val.2 ≤ xy.val.2) :
    Filter.Tendsto (fun n => (leastOptimizer f (x n)).val) l
      (nhds (leastOptimizer f xy).val) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_order.mpr
  constructor
  · intro c hc
    -- Choose one negative shift whose least coordinate is already above c.
    have hshift := ((continuous_apply i).tendsto (leastOptimizer f xy).val).comp
      (shifted_least_tendsto f xy)
    obtain ⟨m, hm⟩ := (hshift.eventually_const_lt hc).exists
    have hx₁ := (continuous_fst.comp continuous_subtype_val).tendsto xy |>.comp hx
    have hx₂ := (continuous_snd.comp continuous_subtype_val).tendsto xy |>.comp hx
    have h₁ := hx₁.eventually_const_lt (add_lt_of_neg_right _ (neg_neg_of_pos (shiftAmount_pos m)))
    have h₂ := hx₂.eventually_const_lt (add_lt_of_neg_right _ (neg_neg_of_pos (shiftAmount_pos m)))
    -- Eventually the moving endpoints lie above this fixed shifted interval.
    filter_upwards [h₁, h₂] with n hn₁ hn₂
    exact lt_of_lt_of_le hm
      ((extremalOptimizer_mono f (translateInterval xy (-shiftAmount m)) (x n)
        hn₁.le hn₂.le).1 i)
  · intro c hc
    -- Monotonicity supplies the upper bound at the limiting endpoints.
    filter_upwards [ha, hb] with n hna hnb
    exact lt_of_le_of_lt ((extremalOptimizer_mono f (x n) xy hna hnb).1 i) hc

end PathLaws.DL

end
