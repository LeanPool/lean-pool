/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianConcreteWrongExit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianShortExitGeometry
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FinitePathSplicing
import Mathlib.Tactic

/-! Deterministic short-exit exchange for the Brownian tail route, Step 4,
using `eq:BDPstatcoupling` and DOV `P:mono-inc` on completed finite graphs. -/

@[expose] public section

open scoped BigOperators NNReal

namespace PathLaws.DL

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

private theorem occupies_start {N : ℕ} (l r : Fin (N + 1))
    (xy : TimeInterval) (γ : jumpSimplex (r.val - l.val) xy) :
    pathOccupies l r xy γ xy.val.1 l := by
  refine ⟨0, Nat.add_zero _, ?_, (endpoint_bounds γ _).1⟩
  simp only [Fin.castSucc_zero, Simplex.withEndpoints, Fin.cons_zero]
  exact le_rfl

private theorem occupies_end {N : ℕ} (l r : Fin (N + 1)) (hlr : l ≤ r)
    (xy : TimeInterval) (γ : jumpSimplex (r.val - l.val) xy) :
    pathOccupies l r xy γ xy.val.2 r := by
  refine ⟨Fin.last _, ?_, (endpoint_bounds γ _).2, ?_⟩
  · change l.val + (r.val - l.val) = r.val
    omega
  · simp only [Simplex.withEndpoints, Fin.succ_last, Fin.cons_last, Fin.snoc_last]
    exact le_rfl

private theorem lastPassage_transport {k m : ℕ} (hkm : k = m)
    (f : RowProfiles k) (g : RowProfiles m)
    (hfg : ∀ (i : Fin (k + 1)) (j : Fin (m + 1)), i.val = j.val → f i = g j)
    (xy : TimeInterval) : lastPassage f xy = lastPassage g xy := by
  subst m
  have he : f = g := funext (fun i => hfg i i rfl)
  rw [he]

private theorem rowSlice_full {N : ℕ} (f : RowProfiles N) :
    rowSlice f 0 (Fin.last N) (Fin.zero_le _) = f := by
  funext i
  apply congrArg f
  exact Fin.ext (Nat.zero_add _)

private theorem bulk_suffix_exchange {N : ℕ} (f : RowProfiles N)
    (l : Fin (N + 1)) (s T : ℝ≥0) (hs : s ≤ T) :
    lastPassage f (horizontalInterval s s.val_nonneg) +
        lastPassage (rowSlice f l (Fin.last N) (Fin.le_last l))
          (horizontalInterval T T.val_nonneg) ≤
      lastPassage f (horizontalInterval T T.val_nonneg) +
        lastPassage (rowSlice f l (Fin.last N) (Fin.le_last l))
          (horizontalInterval s s.val_nonneg) := by
  let full := rowSlice f 0 (Fin.last N) (Fin.zero_le _)
  let suffix := rowSlice f l (Fin.last N) (Fin.le_last l)
  -- Compactness supplies the earlier full path and terminal suffix path.
  obtain ⟨A, hA, _⟩ := lastPassage_attained_ordinary full (horizontalInterval s s.val_nonneg)
  obtain ⟨B, hB, _⟩ := lastPassage_attained_ordinary suffix (horizontalInterval T T.val_nonneg)
  obtain ⟨j, hj⟩ := pathOccupies_nonempty (Fin.le_last l) B
    (show (s : ℝ) ∈ Set.Icc 0 (T : ℝ) from ⟨s.val_nonneg, hs⟩)
  -- Starting rows have the first weak order; at s the full path ends on the last row.
  obtain ⟨v, _, q, hOA, hOB⟩ := finite_paths_cross (Fin.zero_le (Fin.last N))
    (Fin.le_last l) (horizontalInterval s s.val_nonneg) (horizontalInterval T T.val_nonneg) A B
    s.val_nonneg (fun _ h => h) (fun _ h => ⟨h.1, h.2.trans hs⟩)
    (occupies_start 0 (Fin.last N) _ A) (occupies_start l (Fin.last N) _ B)
    (Fin.zero_le l) (occupies_end 0 (Fin.last N) (Fin.zero_le _) _ A) hj (Fin.le_last j)
  -- Exchange at the completed-graph intersection, retaining simultaneous jumps.
  obtain ⟨_, _, _, _, A', B', _, _, _, _, hex⟩ :=
    finite_paths_exchange f (Fin.zero_le (Fin.last N)) (Fin.le_last l)
      (horizontalInterval s s.val_nonneg) (horizontalInterval T T.val_nonneg) A B hOA hOB
  have hA' : pathLength full (horizontalInterval T T.val_nonneg) A' ≤
      lastPassage full (horizontalInterval T T.val_nonneg) :=
    le_csSup (pathLength_range_compact_bounded_ordinary full
      (horizontalInterval T T.val_nonneg)).2.2.1 (Set.mem_range_self A')
  have hB' : pathLength suffix (horizontalInterval s s.val_nonneg) B' ≤
      lastPassage suffix (horizontalInterval s s.val_nonneg) :=
    le_csSup (pathLength_range_compact_bounded_ordinary suffix
      (horizontalInterval s s.val_nonneg)).2.2.1 (Set.mem_range_self B')
  have hsum : lastPassage full (horizontalInterval s s.val_nonneg) +
      lastPassage suffix (horizontalInterval T T.val_nonneg) ≤
      lastPassage full (horizontalInterval T T.val_nonneg) +
      lastPassage suffix (horizontalInterval s s.val_nonneg) := by
    rw [← hA, ← hB, ← hex]
    exact add_le_add hA' hB'
  have hf : full = f := rowSlice_full f
  rw [hf] at hsum
  exact hsum

private theorem vertical_eq_bulk_slice (n : ℕ+)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ))
    (q : {q : Fin (n.val + 1) // q < Fin.last n.val}) (xy : TimeInterval) :
    lastPassage (rateOneVerticalProfiles n g q.val) xy =
      lastPassage (rowSlice (shortExitBulkProfiles n g)
        ⟨n.val - 1 - q.val.val, by have := n.pos; omega⟩
        (Fin.last (n.val - 1)) (Fin.le_last _)) xy := by
  have hq : q.val.val < n.val := q.property
  apply lastPassage_transport (by dsimp; omega)
  intro i j hij
  apply ContinuousMap.ext
  intro t
  simp only [rateOneVerticalProfiles, shortExitBulkProfiles, rowSlice,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  apply congrArg (fun a => g a (Real.toNNReal t))
  apply Fin.ext
  dsimp at hij ⊢
  omega

/-- A terminal vertical winner bounds every rectangle increment by the full
bulk increment, with ties allowed (`eq:BDPstatcoupling`, Brownian tail route
Step 4; DOV `P:mono-inc`). -/
theorem coupledRectangleValue_increment_le_bulk_of_vertical_winner
    (n : ℕ+) (c b : ℝ) (hb : 0 < b) (T : ℝ≥0)
    (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ)))
    (hwin : rectangleHorizontalValue n c T eg.2 ≤ rectangleVerticalValue n b hb T eg) :
    ∀ s : ℝ≥0, s ≤ T →
      coupledRectangleValue n c b hb T eg - coupledRectangleValue n c b hb s eg ≤
        shortExitBulkValue n 0 T zero_le eg.2 - shortExitBulkValue n 0 s zero_le eg.2 := by
  classical
  let Q := {q : Fin (n.val + 1) // q < Fin.last n.val}
  let V := fun (t : ℝ≥0) (q : Q) =>
    (∑ i : Fin (n.val - q.val.val), eg.1 ⟨i.val, by omega⟩ / b) +
      lastPassage (rateOneVerticalProfiles n eg.2 q.val) (horizontalInterval t t.val_nonneg)
  have hQ : Nonempty Q := ⟨⟨0, by change 0 < n.val; exact n.pos⟩⟩
  -- The finite nonempty vertical branch set attains the terminal maximum.
  obtain ⟨q, hq⟩ := (Set.finite_range (V T)).isCompact.sSup_mem
    (Set.range_nonempty (V T))
  have hterminal : coupledRectangleValue n c b hb T eg = V T q := by
    rw [coupledRectangleValue_eq_max, max_eq_right hwin]
    exact hq.symm
  intro s hs
  have hearlier : V s q ≤ coupledRectangleValue n c b hb s eg := by
    rw [coupledRectangleValue_eq_max]
    apply (le_csSup (Set.finite_range (V s)).bddAbove (Set.mem_range_self q)).trans
    exact le_max_right _ _
  -- The same branch prefix occurs at both times and cancels after exchange.
  have hex := bulk_suffix_exchange (shortExitBulkProfiles n eg.2)
    ⟨n.val - 1 - q.val.val, by have := n.pos; omega⟩ s T hs
  rw [← vertical_eq_bulk_slice n eg.2 q (horizontalInterval T T.val_nonneg),
    ← vertical_eq_bulk_slice n eg.2 q (horizontalInterval s s.val_nonneg)] at hex
  change lastPassage _ _ + _ ≤ lastPassage _ _ + _ at hex
  rw [hterminal]
  dsimp only [V] at hearlier ⊢
  change _ ≤ lastPassage (shortExitBulkProfiles n eg.2) (horizontalInterval T T.val_nonneg) -
    lastPassage (shortExitBulkProfiles n eg.2) (horizontalInterval s s.val_nonneg)
  linarith only [hex, hearlier]

private theorem pathLength_eq_of_window {k : ℕ} (f g : RowProfiles k)
    (T w : ℝ≥0) (hw : w ≤ T)
    (hfg : ∀ (i : Fin (k + 1)) (t : ℝ≥0), t ≤ T → f i (t : ℝ) = g i (t : ℝ))
    (γ : jumpSimplex k (horizontalInterval w w.val_nonneg)) :
    pathLength f (horizontalInterval w w.val_nonneg) γ =
      pathLength g (horizontalInterval w w.val_nonneg) γ := by
  -- Every extended endpoint, including both fixed endpoints, lies in [0,T].
  have he (j : Fin (k + 2)) (i : Fin (k + 1)) :
      f i (Simplex.withEndpoints k 0 (w : ℝ) γ.val j) =
        g i (Simplex.withEndpoints k 0 (w : ℝ) γ.val j) := by
    have hb := endpoint_bounds γ j
    exact hfg i ⟨_, hb.1⟩ (hb.2.trans hw)
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg₂ (· - ·) (he i.succ i) (he i.castSucc i)

private theorem lastPassage_eq_of_window {k : ℕ} (f g : RowProfiles k)
    (T w : ℝ≥0) (hw : w ≤ T)
    (hfg : ∀ (i : Fin (k + 1)) (t : ℝ≥0), t ≤ T → f i (t : ℝ) = g i (t : ℝ)) :
    lastPassage f (horizontalInterval w w.val_nonneg) =
      lastPassage g (horizontalInterval w w.val_nonneg) := by
  -- Equality for every tuple identifies the literal ranges and their suprema.
  exact congrArg (fun v => sSup (Set.range v))
    (funext (pathLength_eq_of_window f g T w hw hfg))

private theorem bulk_reverse_window (n : ℕ+) (T : ℝ≥0)
    (g eg : Fin (n.val + 1) → C(ℝ≥0, ℝ))
    (hshare : ∀ (i : Fin (n.val - 1 + 1)) (t : ℝ≥0), t ≤ T →
      shortExitBulkProfiles n eg i (t : ℝ) =
        shortExitReverseProfiles T (shortExitBulkProfiles n g) i (t : ℝ))
    (u : ℝ≥0) (hu : u ≤ T) :
    shortExitBulkValue n u T hu g = shortExitBulkValue n 0 (T - u) zero_le eg := by
  -- Ordered NNReal subtraction gives exactly the reflected real interval.
  have hxy : (⟨(0, (T : ℝ) - u), sub_nonneg.mpr hu⟩ : TimeInterval) =
      horizontalInterval ((T - u : ℝ≥0) : ℝ) (T - u).val_nonneg := by
    apply Subtype.ext
    change (0, (T : ℝ) - u) = (0, ((T - u : ℝ≥0) : ℝ))
    rw [NNReal.coe_sub hu]
  rw [shortExitBulkValue_reverse, hxy]
  exact (lastPassage_eq_of_window (shortExitBulkProfiles n eg)
    (shortExitReverseProfiles T (shortExitBulkProfiles n g)) T (T - u)
    (tsub_le_self) hshare).symm

/-- One auxiliary reversed rectangle bounds every forward bulk loss on the
whole time window. Only its positive rows are shared with the reversed input
(Brownian tail route Step 4; `eq:BDPstatcoupling`, DOV `P:mono-inc`). -/
theorem shortExitBulkValue_sub_le_neg_rectangle_increment
    (n : ℕ+) (r : ℝ) (hr : 0 < r) (T : ℝ≥0)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ))
    (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ)))
    (hshare : ∀ (i : Fin (n.val - 1 + 1)) (t : ℝ≥0), t ≤ T →
      shortExitBulkProfiles n eg.2 i (t : ℝ) =
        shortExitReverseProfiles T (shortExitBulkProfiles n g) i (t : ℝ))
    (hwin : rectangleHorizontalValue n r T eg.2 ≤ rectangleVerticalValue n r hr T eg) :
    ∀ (u : ℝ≥0) (hu : u ≤ T),
      shortExitBulkValue n u T hu g - shortExitBulkValue n 0 T zero_le g ≤
        -(coupledRectangleValue n r r hr T eg -
          coupledRectangleValue n r r hr (T - u) eg) := by
  intro u hu
  have hex := coupledRectangleValue_increment_le_bulk_of_vertical_winner
    n r r hr T eg hwin (T - u) tsub_le_self
  have hzero := bulk_reverse_window n T g eg.2 hshare 0 zero_le
  simp only [tsub_zero] at hzero
  have hcut := bulk_reverse_window n T g eg.2 hshare u hu
  rw [← hzero, ← hcut] at hex
  linarith only [hex]

/-- A strict short-exit advantage has a witness bounded by the same reversed
rectangle at every time (Brownian tail route Step 4; `eq:BDPstatcoupling`,
DOV `P:mono-inc`). The witness follows from a nonempty supremum. -/
theorem exists_shortExit_advantage_lt_rectangle_bound
    (n : ℕ+) (a r : ℝ) (hr : 0 < r) (p T : ℝ≥0) (hp : p ≤ T)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ))
    (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ)))
    (hshare : ∀ (i : Fin (n.val - 1 + 1)) (t : ℝ≥0), t ≤ T →
      shortExitBulkProfiles n eg.2 i (t : ℝ) =
        shortExitReverseProfiles T (shortExitBulkProfiles n g) i (t : ℝ))
    (hwin : rectangleHorizontalValue n r T eg.2 ≤ rectangleVerticalValue n r hr T eg) :
    ∀ z : ℝ,
      z < Hshort n a p T g - shortExitBulkValue n 0 T zero_le g →
      ∃ u : ℝ≥0, u ≤ p ∧
        z < (g 0 u - g 0 0) -
          ((coupledRectangleValue n r r hr T eg -
            coupledRectangleValue n r r hr (T - u) eg) - r * (u : ℝ)) +
          (a - r) * (u : ℝ) := by
  intro z hz
  rw [Hshort_eq_sSup_bulk n a p T hp g] at hz
  have hne : Nonempty {u : ℝ≥0 // u ≤ p} := ⟨⟨0, zero_le⟩⟩
  -- A strict inequality below a nonempty supremum supplies an actual exit time.
  obtain ⟨_, ⟨u, rfl⟩, hzu⟩ := exists_lt_of_lt_csSup
    (Set.range_nonempty (fun u : {u : ℝ≥0 // u ≤ p} =>
      g 0 u.val - g 0 0 + a * (u.val : ℝ) +
        shortExitBulkValue n u.val T (u.property.trans hp) g))
    (show z + shortExitBulkValue n 0 T zero_le g < _ from (lt_sub_iff_add_lt).mp hz)
  have hbulk := shortExitBulkValue_sub_le_neg_rectangle_increment n r hr T g eg
    hshare hwin u.val (u.property.trans hp)
  refine ⟨u.val, u.property, ?_⟩
  linarith only [hzu, hbulk]

end PathLaws.DL

end
