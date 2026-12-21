/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumFiniteDistributions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Continuum finite metric reconstruction -/

@[expose] public section

open MeasureTheory

namespace PathLaws.DL

/-- The finite path sum in DOV `L:landscape-S`, for a fixed tuple of seams. -/
noncomputable def continuumFinitePathSum {m : ℕ} (x y : ℝ)
    (f : Fin (m + 1) → C(ℝ × ℝ, ℝ)) (z : Fin m → ℝ) : ℝ :=
  let p : Fin (m + 2) → ℝ := Fin.cons x (Fin.snoc z y)
  ∑ i : Fin (m + 1), f i (p i.castSucc,
    p i.succ)

/-- The rational-seam supremum in DOV `L:landscape-S`, extended to all fields. -/
noncomputable def continuumFiniteReconstruction {m : ℕ} (x y : ℝ)
    (f : Fin (m + 1) → C(ℝ × ℝ, ℝ)) : ℝ :=
  (⨆ z : Fin m → ℚ, (continuumFinitePathSum x y f (fun i => (z i : ℝ)) : EReal)).toReal

/-- The finite reconstruction from adjacent fields is measurable, as in DOV
`L:landscape-S`. -/
theorem measurable_continuumFiniteReconstruction {m : ℕ} (x y : ℝ) :
    Measurable (continuumFiniteReconstruction (m := m) x y) := by
  -- Fixed rational seams give a finite sum of continuous evaluations.
  apply Measurable.ereal_toReal
  apply Measurable.iSup
  intro z
  apply Measurable.coe_real_ereal
  unfold continuumFinitePathSum
  apply Finset.measurable_fun_sum
  intro i _
  exact ((continuous_eval_const _).comp (continuous_apply i)).measurable

/-- For one edge the DOV `L:landscape-S` reconstruction is its field value. -/
theorem continuumFiniteReconstruction_one_edge (x y : ℝ)
    (f : Fin 1 → C(ℝ × ℝ, ℝ)) :
    continuumFiniteReconstruction x y f = f 0 (x, y) := by
  -- There is exactly one empty seam tuple.
  simp [continuumFiniteReconstruction, continuumFinitePathSum, Fin.snoc_zero]

/-- Splitting the first edge of the finite path sum, as in DOV `L:landscape-S`. -/
theorem continuumFinitePathSum_succ {m : ℕ} (x y : ℝ)
    (f : Fin (m + 2) → C(ℝ × ℝ, ℝ)) (z : Fin (m + 1) → ℝ) :
    continuumFinitePathSum x y f z =
      f 0 (x, z 0) + continuumFinitePathSum (z 0) y (fun i => f i.succ) (Fin.tail z) := by
  -- Split the sum at the first edge and identify the remaining endpoints.
  have hz : Fin.tail (Fin.snoc z y : Fin (m + 2) → ℝ) = Fin.snoc (Fin.tail z) y := by
    rw [← Fin.cons_self_tail z, ← Fin.cons_snoc_eq_snoc_cons, Fin.tail_cons, Fin.tail_cons]
  have hzapply (i : Fin (m + 1)) :
      (Fin.snoc z y : Fin (m + 2) → ℝ) i.succ = (Fin.snoc (Fin.tail z) y : Fin (m + 1) → ℝ) i
        := congrFun hz i
  simp only [continuumFinitePathSum, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.castSucc_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.castSucc_succ, hzapply,
    Fin.tail, Fin.snoc_apply_zero]

local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}

/-- A strict-time point with the coordinate order of DOV `L:landscape-S`. -/
def continuumMetricPoint (x y s t : ℝ) (h : s < t) : X :=
  ⟨![x, y, s, t], h⟩

/-- The adjacent spatial fields on a strictly increasing grid in DOV `L:landscape-S`. -/
noncomputable def continuumAdjacentFields {n : ℕ} (g : C(X, ℝ))
    (t : Fin (n + 1) → ℝ) (ht : StrictMono t) : Fin n → C(ℝ × ℝ, ℝ) :=
  fun i => ⟨fun p => g (continuumMetricPoint p.1 p.2 (t i.castSucc) (t i.succ)
    (ht (Fin.castSucc_lt_succ : i.castSucc < i.succ))), by
      apply g.continuous.comp
      apply Continuous.subtype_mk
      apply continuous_pi
      intro j
      fin_cases j
      · exact continuous_fst
      · exact continuous_snd
      · exact continuous_const
      · exact continuous_const⟩

/-- DOV `L:landscape-S`: the all-real attained two-step metric law bounds
all finite-grid path sums and attains the bound at a real seam tuple. -/
theorem continuumFinitePathSum_le_and_exists (g : C(X, ℝ))
    (hmetric : ∀ (x y s r u : ℝ) (hsr : s < r) (hru : r < u),
      (∀ z : ℝ, g (continuumMetricPoint x z s r hsr) +
        g (continuumMetricPoint z y r u hru) ≤
        g (continuumMetricPoint x y s u (hsr.trans hru))) ∧
      ∃ z : ℝ, g (continuumMetricPoint x z s r hsr) +
        g (continuumMetricPoint z y r u hru) =
        g (continuumMetricPoint x y s u (hsr.trans hru))) :
    ∀ (m : ℕ) (t : Fin (m + 2) → ℝ) (ht : StrictMono t) (x y : ℝ),
      (∀ z : Fin m → ℝ, continuumFinitePathSum x y (continuumAdjacentFields g t ht) z ≤
        g (continuumMetricPoint x y (t 0) (t (Fin.last (m + 1)))
          (ht (by change 0 < m + 1; omega)))) ∧
      ∃ z : Fin m → ℝ, continuumFinitePathSum x y (continuumAdjacentFields g t ht) z =
        g (continuumMetricPoint x y (t 0) (t (Fin.last (m + 1)))
          (ht (by change 0 < m + 1; omega))) := by
  intro m
  induction m with
  | zero =>
    intro t ht x y
    -- The unique empty seam tuple leaves the single adjacent field.
    constructor
    · intro z
      simp [continuumFinitePathSum, continuumAdjacentFields, Fin.snoc_zero,
        continuumMetricPoint]
    · refine ⟨Fin.elim0, ?_⟩
      simp [continuumFinitePathSum, continuumAdjacentFields, Fin.snoc_zero,
        continuumMetricPoint]
  | succ m ih =>
    intro t ht x y
    let t' : Fin (m + 2) → ℝ := fun i => t i.succ
    have ht' : StrictMono t' := fun _ _ h => ht (by simpa only [Fin.succ_lt_succ_iff] using h)
    have hfirst : t 0 < t 1 := ht (by simp)
    have hrest : t 1 < t (Fin.last (m + 2)) := by
      apply ht
      change 1 < m + 2
      omega
    have hfields : (fun i => continuumAdjacentFields g t ht i.succ) =
        continuumAdjacentFields g t' ht' := by
      funext i
      apply ContinuousMap.ext
      intro p
      rfl
    constructor
    · intro z
      -- Bound the suffix and then use the two-step metric inequality.
      rw [continuumFinitePathSum_succ, hfields]
      have hright := (ih t' ht' (z 0) y).1 (Fin.tail z)
      have houter := (hmetric x y (t 0) (t 1) (t (Fin.last (m + 2))) hfirst hrest).1 (z 0)
      change g (continuumMetricPoint x (z 0) (t 0) (t 1) hfirst) +
        continuumFinitePathSum (z 0) y (continuumAdjacentFields g t' ht') (Fin.tail z) ≤ _
      have hright' : continuumFinitePathSum (z 0) y (continuumAdjacentFields g t' ht') (Fin.tail z)
        ≤
          g (continuumMetricPoint (z 0) y (t 1) (t (Fin.last (m + 2))) hrest) := by
        simpa only [t', Fin.succ_zero_eq_one, Fin.succ_last] using hright
      exact le_trans (add_le_add (le_refl _) hright') houter
    · -- First choose the metric seam, then a maximizing suffix.
      obtain ⟨z, hz⟩ := (hmetric x y (t 0) (t 1) (t (Fin.last (m + 2))) hfirst hrest).2
      obtain ⟨zs, hzs⟩ := (ih t' ht' z y).2
      refine ⟨Fin.cons z zs, ?_⟩
      rw [continuumFinitePathSum_succ, hfields]
      change g (continuumMetricPoint x z (t 0) (t 1) hfirst) +
        continuumFinitePathSum z y (continuumAdjacentFields g t' ht') zs = _
      have hzs' : continuumFinitePathSum z y (continuumAdjacentFields g t' ht') zs =
          g (continuumMetricPoint z y (t 1) (t (Fin.last (m + 2))) hrest) := by
        simpa only [t', Fin.succ_zero_eq_one, Fin.succ_last] using hzs
      rw [hzs', hz]
/-- The finite path sum is jointly continuous in its seams, as used in DOV
`L:landscape-S`. -/
theorem continuous_continuumFinitePathSum {m : ℕ} (x y : ℝ)
    (f : Fin (m + 1) → C(ℝ × ℝ, ℝ)) :
    Continuous (continuumFinitePathSum x y f) := by
  -- Every point of the augmented tuple is an endpoint or a seam coordinate.
  have hp (i : Fin (m + 2)) : Continuous (fun z : Fin m → ℝ =>
      (Fin.cons x (Fin.snoc z y) : Fin (m + 2) → ℝ) i) := by
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using
        (continuous_const : Continuous (fun _ : Fin m → ℝ => x))
    | succ i =>
      cases i using Fin.lastCases with
      | last => simpa only [Fin.cons_succ, Fin.snoc_last] using
          (continuous_const : Continuous (fun _ : Fin m → ℝ => y))
      | cast i => simpa only [Fin.cons_succ, Fin.snoc_castSucc] using
          (continuous_apply i : Continuous (fun z : Fin m → ℝ => z i))
  -- Continuity is preserved by the finite sum of field evaluations.
  unfold continuumFinitePathSum
  apply continuous_finsetSum
  intro i _
  exact (f i).continuous.comp ((hp i.castSucc).prodMk (hp i.succ))
/-- A real maximizer of the finite path sum gives the rational reconstruction,
by continuity and rational density in DOV `L:landscape-S`. -/
theorem continuumFiniteReconstruction_eq_of_max {m : ℕ} (x y : ℝ)
    (f : Fin (m + 1) → C(ℝ × ℝ, ℝ)) (z : Fin m → ℝ)
    (hmax : ∀ w, continuumFinitePathSum x y f w ≤ continuumFinitePathSum x y f z) :
    continuumFiniteReconstruction x y f = continuumFinitePathSum x y f z := by
  let S : EReal := ⨆ q : Fin m → ℚ,
    (continuumFinitePathSum x y f (fun i => (q i : ℝ)) : EReal)
  have hdense : DenseRange (fun q : Fin m → ℚ => fun i => (q i : ℝ)) := by
    exact DenseRange.piMap (fun _ => Rat.denseRange_cast)
  -- The rational supremum is an upper bound on real seams by closedness.
  have hlower : (continuumFinitePathSum x y f z : EReal) ≤ S := by
    refine hdense.induction_on z (p := fun w => (continuumFinitePathSum x y f w : EReal) ≤ S) ?_ ?_
    · exact isClosed_le (continuous_coe_real_ereal.comp (continuous_continuumFinitePathSum x y f))
        continuous_const
    · intro q
      exact le_iSup (fun q : Fin m → ℚ =>
        (continuumFinitePathSum x y f (fun i => (q i : ℝ)) : EReal)) q
  -- The real maximizer bounds each rational tuple, so both values agree.
  have hupper : S ≤ (continuumFinitePathSum x y f z : EReal) := by
    apply iSup_le
    intro q
    exact_mod_cast hmax (fun i => (q i : ℝ))
  have heq : S = (continuumFinitePathSum x y f z : EReal) := le_antisymm hupper hlower
  change S.toReal = _
  rw [heq]
  simp only [EReal.toReal_coe]
/-- DOV `L:landscape-S`: the measurable reconstruction recovers the path
value on a strictly increasing grid under the all-real attained metric law. -/
theorem continuumFiniteReconstruction_eq_path (g : C(X, ℝ))
    (hmetric : ∀ (x y s r u : ℝ) (hsr : s < r) (hru : r < u),
      (∀ z : ℝ, g (continuumMetricPoint x z s r hsr) +
        g (continuumMetricPoint z y r u hru) ≤
        g (continuumMetricPoint x y s u (hsr.trans hru))) ∧
      ∃ z : ℝ, g (continuumMetricPoint x z s r hsr) +
        g (continuumMetricPoint z y r u hru) =
        g (continuumMetricPoint x y s u (hsr.trans hru)))
    {m : ℕ} (t : Fin (m + 2) → ℝ) (ht : StrictMono t) (x y : ℝ) :
    continuumFiniteReconstruction x y (continuumAdjacentFields g t ht) =
      g (continuumMetricPoint x y (t 0) (t (Fin.last (m + 1)))
        (ht (by change 0 < m + 1; omega))) := by
  -- The pathwise induction provides a bound and a maximizing real seam tuple.
  obtain ⟨hbound, z, hz⟩ := continuumFinitePathSum_le_and_exists g hmetric m t ht x y
  have hmax : ∀ w, continuumFinitePathSum x y (continuumAdjacentFields g t ht) w ≤
      continuumFinitePathSum x y (continuumAdjacentFields g t ht) z := by
    intro w
    rw [hz]
    exact hbound w
  -- Continuity and rational density identify its value with the reconstruction.
  rw [continuumFiniteReconstruction_eq_of_max x y _ z hmax, hz]
/-- The consecutive grid block between two strict indices in DOV `L:landscape-S`. -/
def continuumGridBlock {N : ℕ} (i j : Fin (N + 1)) (hij : i < j) :
    Fin (j.val - i.val - 1 + 2) → Fin (N + 1) :=
  fun k => ⟨i.val + k.val, by have := k.isLt; have := j.isLt; have := hij; omega⟩

/-- The adjacent-field projection onto the block of DOV `L:landscape-S`. -/
def continuumGridBlockFields {N : ℕ} (i j : Fin (N + 1)) (hij : i < j)
    (f : Fin N → C(ℝ × ℝ, ℝ)) :
    Fin (j.val - i.val - 1 + 1) → C(ℝ × ℝ, ℝ) :=
  fun k => f ⟨i.val + k.val, by have := k.isLt; have := j.isLt; have := hij; omega⟩

/-- The block reconstruction is a measurable function of all adjacent fields,
as required in DOV `L:landscape-S`. -/
theorem measurable_continuumGridBlockReconstruction {N : ℕ}
    (i j : Fin (N + 1)) (hij : i < j) (x y : ℝ) :
    Measurable (fun f : Fin N → C(ℝ × ℝ, ℝ) =>
      continuumFiniteReconstruction x y (continuumGridBlockFields i j hij f)) := by
  -- Each coordinate of the block is a coordinate projection of the input.
  apply (measurable_continuumFiniteReconstruction x y).comp
  apply Measurable.of_eval
  intro k
  exact measurable_pi_apply _
/-- DOV `L:landscape-S`: reconstruction on any strict pair of grid indices
recovers the corresponding strict-time path value. -/
theorem continuumGridBlockReconstruction_eq_path {N : ℕ} (g : C(X, ℝ))
    (hmetric : ∀ (x y s r u : ℝ) (hsr : s < r) (hru : r < u),
      (∀ z : ℝ, g (continuumMetricPoint x z s r hsr) +
        g (continuumMetricPoint z y r u hru) ≤
        g (continuumMetricPoint x y s u (hsr.trans hru))) ∧
      ∃ z : ℝ, g (continuumMetricPoint x z s r hsr) +
        g (continuumMetricPoint z y r u hru) =
        g (continuumMetricPoint x y s u (hsr.trans hru)))
    (t : Fin (N + 1) → ℝ) (ht : StrictMono t)
    (i j : Fin (N + 1)) (hij : i < j) (x y : ℝ) :
    continuumFiniteReconstruction x y
      (continuumGridBlockFields i j hij (continuumAdjacentFields g t ht)) =
      g (continuumMetricPoint x y (t i) (t j) (ht hij)) := by
  let b := continuumGridBlock i j hij
  have hb : StrictMono b := by
    intro a c hac
    change i.val + a.val < i.val + c.val
    exact Nat.add_lt_add_left hac _
  let s := t ∘ b
  have hs : StrictMono s := ht.comp hb
  have hleft : b 0 = i := by
    apply Fin.ext
    simp [b, continuumGridBlock]
  have hright : b (Fin.last (j.val - i.val - 1 + 1)) = j := by
    apply Fin.ext
    simp only [b, continuumGridBlock, Fin.val_last]
    have := hij
    omega
  -- The adjacent fields on the subgrid are the selected original fields.
  have hfields : continuumGridBlockFields i j hij (continuumAdjacentFields g t ht) =
      continuumAdjacentFields g s hs := by
    funext k
    apply ContinuousMap.ext
    intro p
    simp only [continuumGridBlockFields, continuumAdjacentFields, s, Function.comp_apply,
      b, continuumGridBlock]
    congr 1
  -- Apply the full-grid identity and identify its two endpoints.
  rw [hfields, continuumFiniteReconstruction_eq_path g hmetric s hs x y]
  simp only [s, Function.comp_apply, hleft, hright]
end PathLaws.DL
