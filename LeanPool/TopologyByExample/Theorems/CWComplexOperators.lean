/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Homotopy.HSpaces
public import LeanPool.TopologyByExample.Theorems.CWComplexExclusions

/-!
# Operator transfer theorems for CW-complexes and algebraic topology properties

This file establishes product transfer theorems for CW-complexes and the algebraic topology
properties of the connected CW-complexes study:

* **Whitehead's CW product theorem** (`prod_cwComplex_of_locallyCompact_left`,
  `prod_cwComplex_of_locallyCompact_right`): the product of two CW-complexes, at least one of
  which is locally compact, is again a CW-complex (using the max-norm identification of
  `closedBall (0 : Fin (m + n) → ℝ) 1` with the product of closed unit balls).
* **Homotopy, fundamental group, asphericity, and H-space product transfers**:
  `prod_contractible_iff`, `prod_simplyConnected_iff`, `prod_abelianFundamentalGroup_iff`,
  `prod_finiteFundamentalGroup_iff`, `prod_finitelyGeneratedFundamentalGroup_iff`,
  `prod_torsionFreeFundamentalGroup_iff`, `prod_aspherical_iff`,
  `prod_admitsHSpaceStructure_iff`.
* **Contractible-factor homology transfers**: multiplying by a contractible factor preserves and
  reflects all six singular homology and Euler characteristic properties (`AcyclicSpace`,
  `RationallyAcyclicSpace`, `TrivialFirstHomologySpace`, `TorsionFreeHomologySpace`,
  `FinitelyGeneratedHomologySpace`, `EulerCharacteristicZeroSpace`).

This file was written by Gemini (Google's AI model) working under the direction of David R. MacIver,
who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Function CategoryTheory ContinuousMap
open scoped unitInterval

namespace TopologyByExample.CWComplexes

universe u v

/-! ### Part 1: Whitehead's CW-complex product theorem -/

section CWProduct

/-- Equivalence between `Fin k → ℝ` and `(Fin m.val → ℝ) × (Fin (k - m.val) → ℝ)` for
`m : Fin (k + 1)`. -/
private def finSplitOfLe {k : ℕ} (m : Fin (k + 1)) :
    (Fin k → ℝ) ≃ₜ (Fin m.val → ℝ) × (Fin (k - m.val) → ℝ) where
  toFun v := (fun i ↦ v ⟨i.val, by omega⟩, fun j ↦ v ⟨m.val + j.val, by omega⟩)
  invFun p i := if h : i.val < m.val then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - m.val, by omega⟩
  left_inv v := by
    ext i
    by_cases h : i.val < m.val
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega
  right_inv := fun ⟨a, b⟩ ↦ by
    apply Prod.ext
    · ext i
      have hi : i.val < m.val := i.isLt
      simp only [hi, ↓reduceDIte]
    · ext j
      have hj : ¬(m.val + j.val < m.val) := by omega
      simp only [hj, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega
  continuous_toFun :=
    (continuous_pi fun _ ↦ continuous_apply _).prodMk (continuous_pi fun _ ↦ continuous_apply _)
  continuous_invFun := continuous_pi fun i ↦ by
    by_cases h : i.val < m.val
    · simp only [h, ↓reduceDIte]
      exact (continuous_apply _).comp continuous_fst
    · simp only [h, ↓reduceDIte]
      exact (continuous_apply _).comp continuous_snd

private lemma finSplitOfLe_norm_eq {k : ℕ} (m : Fin (k + 1)) (v : Fin k → ℝ) :
    ‖v‖ = max ‖(finSplitOfLe m v).1‖ ‖(finSplitOfLe m v).2‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))]
    intro i
    by_cases h : i.val < m.val
    · refine le_trans ?_ (le_max_left _ _)
      exact norm_le_pi_norm (finSplitOfLe m v).1 ⟨i.val, h⟩
    · refine le_trans ?_ (le_max_right _ _)
      have h1 : v i = (finSplitOfLe m v).2 ⟨i.val - m.val, by omega⟩ := by
        dsimp [finSplitOfLe]; congr 1; apply Fin.ext; dsimp; omega
      rw [h1]
      exact norm_le_pi_norm (finSplitOfLe m v).2 ⟨i.val - m.val, by omega⟩
  · refine max_le ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
      intro i
      exact norm_le_pi_norm v ⟨i.val, by omega⟩
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
      intro j
      exact norm_le_pi_norm v ⟨m.val + j.val, by omega⟩

private lemma finSplitOfLe_mem_ball_iff {k : ℕ} (m : Fin (k + 1)) (v : Fin k → ℝ) :
    v ∈ Metric.ball (0 : Fin k → ℝ) 1 ↔
      (finSplitOfLe m v).1 ∈ Metric.ball (0 : Fin m.val → ℝ) 1 ∧
      (finSplitOfLe m v).2 ∈ Metric.ball (0 : Fin (k - m.val) → ℝ) 1 := by
  simp only [Metric.mem_ball, dist_zero_right]
  rw [finSplitOfLe_norm_eq m v, max_lt_iff]

private lemma finSplitOfLe_mem_closedBall_iff {k : ℕ} (m : Fin (k + 1)) (v : Fin k → ℝ) :
    v ∈ Metric.closedBall (0 : Fin k → ℝ) 1 ↔
      (finSplitOfLe m v).1 ∈ Metric.closedBall (0 : Fin m.val → ℝ) 1 ∧
      (finSplitOfLe m v).2 ∈ Metric.closedBall (0 : Fin (k - m.val) → ℝ) 1 := by
  simp only [Metric.mem_closedBall, dist_zero_right]
  rw [finSplitOfLe_norm_eq m v, max_le_iff]

private lemma finSplitOfLe_mem_sphere_iff {k : ℕ} (m : Fin (k + 1)) (v : Fin k → ℝ) :
    v ∈ Metric.sphere (0 : Fin k → ℝ) 1 ↔
      ((finSplitOfLe m v).1 ∈ Metric.sphere (0 : Fin m.val → ℝ) 1 ∧
        (finSplitOfLe m v).2 ∈ Metric.closedBall (0 : Fin (k - m.val) → ℝ) 1) ∨
      ((finSplitOfLe m v).1 ∈ Metric.closedBall (0 : Fin m.val → ℝ) 1 ∧
        (finSplitOfLe m v).2 ∈ Metric.sphere (0 : Fin (k - m.val) → ℝ) 1) := by
  simp only [Metric.mem_sphere, Metric.mem_closedBall, dist_zero_right]
  rw [finSplitOfLe_norm_eq m v, max_eq_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h1 ▸ h2⟩
    · exact Or.inr ⟨h1 ▸ h2, h1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h1.symm ▸ h2⟩
    · exact Or.inr ⟨h2, h2.symm ▸ h1⟩

/-- Helper for Whitehead's CW product theorem: if `A ⊆ X × Y` meets every product of closed cells
in a closed set and `X` is locally compact, then `A` is closed in `X × Y`. -/
private theorem cw_prod_isClosed {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [hX : Topology.CWComplex (Set.univ : Set X)] [hY : Topology.CWComplex (Set.univ : Set Y)]
    [LocallyCompactSpace X] (A : Set (X × Y))
    (hA : ∀ (m : ℕ) (i : hX.cell m) (n : ℕ) (j : hY.cell n),
      IsClosed (A ∩ (cwClosedCell m i ×ˢ cwClosedCell n j))) :
    IsClosed A := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ hxy
  -- Step 1: Pick a compact neighbourhood `K` of `x` in `X`; `K` meets only finitely many open
  -- cells of `X`, so `K` is covered by finitely many closed cells of `X`.
  obtain ⟨K, hKcmp, hKnhds⟩ := exists_compact_mem_nhds x
  have hKfin := cw_isCompact_finite_openCells hKcmp
  let FX : Set (Σ m, hX.cell m) := {c | (K ∩ cwOpenCell c.1 c.2).Nonempty}
  have hKcov : K ⊆ ⋃ c ∈ FX, cwClosedCell c.1 c.2 := by
    intro x' hx'K
    have hx' : x' ∈ ⋃ (m : ℕ) (i : hX.cell m), cwOpenCell m i := by
      have hEq : (⋃ (m : ℕ) (i : hX.cell m), cwOpenCell m i) = Set.univ :=
        Topology.CWComplex.iUnion_openCell_eq_complex (C := (Set.univ : Set X))
      rw [hEq]
      exact Set.mem_univ x'
    simp only [Set.mem_iUnion] at hx'
    obtain ⟨m, i, hx'O⟩ := hx'
    exact Set.mem_iUnion₂.mpr ⟨⟨m, i⟩, ⟨x', hx'K, hx'O⟩,
      Topology.RelCWComplex.openCell_subset_closedCell (C := (Set.univ : Set X)) (D := ∅) m i hx'O⟩
  -- For any compact `K₀ ⊆ K` and any closed cell `C_Y` of `Y`, `A ∩ (K₀ ×ˢ C_Y)` is closed!
  have hAK_closed : ∀ (K₀ : Set X), IsClosed K₀ → K₀ ⊆ K → ∀ (n : ℕ) (j : hY.cell n),
      IsClosed (A ∩ (K₀ ×ˢ cwClosedCell n j)) := by
    intro K₀ hK₀c hK₀K n j
    have hEq : A ∩ (K₀ ×ˢ cwClosedCell n j) =
        ⋃ c ∈ FX, (A ∩ (cwClosedCell c.1 c.2 ×ˢ cwClosedCell n j)) ∩ (K₀ ×ˢ Set.univ) := by
      ext ⟨a, b⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_iUnion, Set.mem_univ, and_true,
        exists_prop]
      constructor
      · rintro ⟨hab, haK₀, hbC⟩
        have haF := hKcov (hK₀K haK₀)
        simp only [Set.mem_iUnion, exists_prop] at haF
        obtain ⟨c, hcF, hac⟩ := haF
        exact ⟨c, hcF, ⟨hab, hac, hbC⟩, haK₀⟩
      · rintro ⟨_, _, ⟨hab, _, hbC⟩, haK₀⟩
        exact ⟨hab, haK₀, hbC⟩
    rw [hEq]
    exact hKfin.isClosed_biUnion fun c _ ↦ (hA c.1 c.2 n j).inter (hK₀c.prod isClosed_univ)
  -- Step 2: Pick a cell `(n₀, j₀)` of `Y` containing `y`, and shrink `K` to a compact
  -- neighbourhood `K₀ ⊆ K` of `x` such that `(K₀ ×ˢ {y}) ∩ A = ∅`.
  have hy_mem : y ∈ ⋃ (n : ℕ) (j : hY.cell n), hY.map n j '' Metric.closedBall 0 1 := by
    rw [hY.union']; exact Set.mem_univ y
  simp only [Set.mem_iUnion] at hy_mem
  obtain ⟨n₀, j₀, hyC₀⟩ := hy_mem
  have hslice_closed : IsClosed {a : X | a ∈ K ∧ (a, y) ∈ A} := by
    have hEq : {a : X | a ∈ K ∧ (a, y) ∈ A} =
        (fun a : X ↦ (a, y)) ⁻¹' (A ∩ (K ×ˢ cwClosedCell n₀ j₀)) := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod]
      exact ⟨fun ⟨haK, haA⟩ ↦ ⟨haA, haK, hyC₀⟩, fun ⟨haA, haK, _⟩ ↦ ⟨haK, haA⟩⟩
    rw [hEq]
    exact (hAK_closed K hKcmp.isClosed Subset.rfl n₀ j₀).preimage
      (continuous_id.prodMk continuous_const)
  have hx_open : {a : X | a ∈ K ∧ (a, y) ∈ A}ᶜ ∩ interior K ∈ 𝓝 x :=
    Filter.inter_mem (hslice_closed.isOpen_compl.mem_nhds (fun h ↦ hxy h.2))
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hKnhds))
  obtain ⟨K₀, hK₀cmp, hK₀int, hK₀sub⟩ := exists_compact_subset
    (hslice_closed.isOpen_compl.inter isOpen_interior) (mem_of_mem_nhds hx_open)
  have hK₀nhds : K₀ ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hK₀int
  have hK₀K : K₀ ⊆ K := hK₀sub.trans (inter_subset_right.trans interior_subset)
  -- Step 3: Let `W = (Prod.snd '' (A ∩ (K₀ ×ˢ Set.univ)))ᶜ`. Then `y ∈ W`, `W` is open in `Y`,
  -- and `K₀ ×ˢ W ⊆ Aᶜ`!
  let W : Set Y := (Prod.snd '' (A ∩ (K₀ ×ˢ Set.univ)))ᶜ
  have hyW : y ∈ W := by
    rintro ⟨⟨a, b⟩, ⟨habA, haK₀, _⟩, rfl⟩
    exact (hK₀sub haK₀).1 ⟨hK₀K haK₀, habA⟩
  have hWo : IsOpen W := by
    rw [isOpen_compl_iff]
    refine hY.closed' (Prod.snd '' (A ∩ (K₀ ×ˢ Set.univ))) (Set.subset_univ _) fun n j ↦ ?_
    change IsClosed ((Prod.snd '' (A ∩ (K₀ ×ˢ Set.univ))) ∩ cwClosedCell n j)
    have hEq : (Prod.snd '' (A ∩ (K₀ ×ˢ Set.univ))) ∩ cwClosedCell n j =
        Prod.snd '' (A ∩ (K₀ ×ˢ cwClosedCell n j)) := by
      ext b
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_prod, Set.mem_univ, and_true,
        Prod.exists]
      constructor
      · rintro ⟨⟨a, _, ⟨habA, haK₀⟩, rfl⟩, hbC⟩
        exact ⟨a, _, ⟨habA, haK₀, hbC⟩, rfl⟩
      · rintro ⟨a, _, ⟨habA, haK₀, hbC⟩, rfl⟩
        exact ⟨⟨a, _, ⟨habA, haK₀⟩, rfl⟩, hbC⟩
    rw [hEq]
    have hCcmp : IsCompact (cwClosedCell n j) := Topology.RelCWComplex.isCompact_closedCell
    have hcmp : IsCompact (A ∩ (K₀ ×ˢ cwClosedCell n j)) :=
      (hK₀cmp.prod hCcmp).of_isClosed_subset
        (hAK_closed K₀ hK₀cmp.isClosed hK₀K n j) inter_subset_right
    exact (hcmp.image continuous_snd).isClosed
  refine Filter.mem_of_superset (prod_mem_nhds hK₀nhds (hWo.mem_nhds hyW)) ?_
  rintro ⟨a, b⟩ ⟨haK₀, hbW⟩ habA
  exact hbW ⟨(a, b), ⟨habA, haK₀, trivial⟩, rfl⟩

private lemma cwClosedCell_cast {Y : Type v} [TopologicalSpace Y]
    [cwY : Topology.CWComplex (Set.univ : Set Y)] {a b : ℕ} (h : a = b) (j : cwY.cell a) :
    cwClosedCell b (cast (by rw [h]) j) = cwClosedCell a j := by
  subst h; rfl

/-- **Whitehead's CW product theorem (left locally compact):** if `X` and `Y` are CW-complexes
and `X` is locally compact, then `X × Y` is a CW-complex. -/
theorem prod_cwComplex_of_locallyCompact_left {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    [hX : CWComplexSpace X] [hY : CWComplexSpace Y] [LocallyCompactSpace X] :
    CWComplexSpace (X × Y) := by
  have : T2Space X := hX.t2
  have : T2Space Y := hY.t2
  obtain ⟨cwX⟩ := hX.cw
  obtain ⟨cwY⟩ := hY.cw
  let : Topology.CWComplex (Set.univ : Set X) := cwX
  let : Topology.CWComplex (Set.univ : Set Y) := cwY
  classical
  refine ⟨inferInstance, ⟨?_⟩⟩
  let cellProd (k : ℕ) : Type (max u v) := Σ m : Fin (k + 1), cwX.cell m.val × cwY.cell (k - m.val)
  let mapProd (k : ℕ) (c : cellProd k) : PartialEquiv (Fin k → ℝ) (X × Y) :=
    (finSplitOfLe c.1).toEquiv.toPartialEquiv.trans
      ((cwX.map c.1.val c.2.1).prod (cwY.map (k - c.1.val) c.2.2))
  have hsrc : ∀ k (c : cellProd k), (mapProd k c).source = Metric.ball 0 1 := fun k c ↦ by
    ext v
    simp only [mapProd, PartialEquiv.trans_source, Equiv.toPartialEquiv_source,
      Equiv.toPartialEquiv_apply, Homeomorph.coe_toEquiv, PartialEquiv.prod_source, cwX.source_eq,
      cwY.source_eq, Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_preimage, Set.mem_prod]
    exact (finSplitOfLe_mem_ball_iff c.1 v).symm
  have htgt : ∀ k (c : cellProd k),
      (mapProd k c).target =
        (cwX.map c.1.val c.2.1).target ×ˢ (cwY.map (k - c.1.val) c.2.2).target := fun k c ↦ by
    ext p
    simp [mapProd, PartialEquiv.trans_target, Equiv.toPartialEquiv_target]
  have hopen_eq : ∀ k (c : cellProd k),
      mapProd k c '' Metric.ball 0 1 =
        cwOpenCell c.1.val c.2.1 ×ˢ cwOpenCell (k - c.1.val) c.2.2 := by
    intro k c
    ext ⟨x, y⟩
    simp only [mapProd, PartialEquiv.trans_apply, Equiv.toPartialEquiv_apply,
      Homeomorph.coe_toEquiv, PartialEquiv.prod_coe, Set.mem_image, Set.mem_prod, cwOpenCell,
      Topology.RelCWComplex.openCell]
    constructor
    · rintro ⟨v, hv, hEq⟩
      rcases (finSplitOfLe_mem_ball_iff c.1 v).mp hv with ⟨hv1, hv2⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨⟨_, hv1, rfl⟩, ⟨_, hv2, rfl⟩⟩
    · rintro ⟨⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, rfl⟩⟩
      refine ⟨(finSplitOfLe c.1).symm (v₁, v₂), ?_, ?_⟩
      · rw [finSplitOfLe_mem_ball_iff, Homeomorph.apply_symm_apply]
        exact ⟨hv₁, hv₂⟩
      · rw [Homeomorph.apply_symm_apply]; rfl
  have hclosed_eq : ∀ k (c : cellProd k),
      mapProd k c '' Metric.closedBall 0 1 =
        cwClosedCell c.1.val c.2.1 ×ˢ cwClosedCell (k - c.1.val) c.2.2 := by
    intro k c
    ext ⟨x, y⟩
    simp only [mapProd, PartialEquiv.trans_apply, Equiv.toPartialEquiv_apply,
      Homeomorph.coe_toEquiv, PartialEquiv.prod_coe, Set.mem_image, Set.mem_prod, cwClosedCell,
      Topology.RelCWComplex.closedCell]
    constructor
    · rintro ⟨v, hv, hEq⟩
      rcases (finSplitOfLe_mem_closedBall_iff c.1 v).mp hv with ⟨hv1, hv2⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨⟨_, hv1, rfl⟩, ⟨_, hv2, rfl⟩⟩
    · rintro ⟨⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, rfl⟩⟩
      refine ⟨(finSplitOfLe c.1).symm (v₁, v₂), ?_, ?_⟩
      · rw [finSplitOfLe_mem_closedBall_iff, Homeomorph.apply_symm_apply]
        exact ⟨hv₁, hv₂⟩
      · rw [Homeomorph.apply_symm_apply]; rfl
  exact Topology.CWComplex.mk
    (cell := cellProd)
    (map := mapProd)
    (source_eq := hsrc)
    (continuousOn := fun k c ↦ by
      have hcont : ContinuousOn (fun p : (Fin c.1.val → ℝ) × (Fin (k - c.1.val) → ℝ) ↦
          (cwX.map c.1.val c.2.1 p.1, cwY.map (k - c.1.val) c.2.2 p.2))
          (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) :=
        (cwX.continuousOn c.1.val c.2.1).prodMap (cwY.continuousOn (k - c.1.val) c.2.2)
      refine hcont.comp (finSplitOfLe c.1).continuous.continuousOn fun v hv ↦ ?_
      exact (finSplitOfLe_mem_closedBall_iff c.1 v).mp hv)
    (continuousOn_symm := fun k c ↦ by
      rw [htgt]
      have hcont : ContinuousOn (fun p : X × Y ↦
          ((cwX.map c.1.val c.2.1).symm p.1, (cwY.map (k - c.1.val) c.2.2).symm p.2))
          ((cwX.map c.1.val c.2.1).target ×ˢ (cwY.map (k - c.1.val) c.2.2).target) :=
        (cwX.continuousOn_symm c.1.val c.2.1).prodMap (cwY.continuousOn_symm (k - c.1.val) c.2.2)
      exact (finSplitOfLe c.1).symm.continuous.comp_continuousOn hcont)
    (pairwiseDisjoint' := by
      rintro ⟨k₁, m₁, i₁, j₁⟩ _ ⟨k₂, m₂, i₂, j₂⟩ _ hne
      dsimp only [Function.onFun]
      rw [hopen_eq, hopen_eq]
      by_cases hXeq : (⟨m₁.val, i₁⟩ : Σ r, cwX.cell r) = ⟨m₂.val, i₂⟩
      · have hYne : (⟨k₁ - m₁.val, j₁⟩ : Σ r, cwY.cell r) ≠ ⟨k₂ - m₂.val, j₂⟩ := by
          intro hYeq
          apply hne
          rcases Sigma.mk.inj_iff.mp hXeq with ⟨hm, hi⟩
          rcases Sigma.mk.inj_iff.mp hYeq with ⟨hn, hj⟩
          have hk : k₁ = k₂ := by omega
          subst hk
          have hmFin : m₁ = m₂ := Fin.ext hm
          subst hmFin
          have hi' : i₁ = i₂ := eq_of_heq hi
          have hj' : j₁ = j₂ := eq_of_heq hj
          subst hi'; subst hj'; rfl
        have hdisjY := cwY.pairwiseDisjoint' (Set.mem_univ ⟨k₁ - m₁.val, j₁⟩)
          (Set.mem_univ ⟨k₂ - m₂.val, j₂⟩) hYne
        exact Set.disjoint_left.mpr fun p hp1 hp2 ↦ Set.disjoint_left.mp hdisjY hp1.2 hp2.2
      · have hdisjX := cwX.pairwiseDisjoint' (Set.mem_univ ⟨m₁.val, i₁⟩)
          (Set.mem_univ ⟨m₂.val, i₂⟩) hXeq
        exact Set.disjoint_left.mpr fun p hp1 hp2 ↦ Set.disjoint_left.mp hdisjX hp1.1 hp2.1)
    (mapsTo' := fun k ⟨m, i, j⟩ ↦ by
      obtain ⟨IX, hIX⟩ := Topology.CWComplex.mapsTo (C := (Set.univ : Set X)) m.val i
      obtain ⟨IY, hIY⟩ := Topology.CWComplex.mapsTo (C := (Set.univ : Set Y)) (k - m.val) j
      let Iprod : Π r : ℕ, Finset (cellProd r) := fun r ↦
        Finset.univ.biUnion fun a : Fin (r + 1) ↦
          (if ha : a.val < m.val ∧ r - a.val = k - m.val then
            (IX a.val).image fun i' ↦ ⟨a, i', cast (by rw [ha.2]) j⟩
          else ∅) ∪
          (if hb : a.val = m.val ∧ r - a.val < k - m.val then
            (IY (r - a.val)).image fun j' ↦ ⟨a, cast (by rw [hb.1]) i, j'⟩
          else ∅)
      refine ⟨Iprod, fun v hv ↦ ?_⟩
      rcases (finSplitOfLe_mem_sphere_iff m v).mp hv with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
      · have hm1 := hIX hv1
        simp only [Set.mem_iUnion, exists_prop] at hm1
        obtain ⟨m', hm'lt, i', hi'mem, hxmem⟩ := hm1
        let r : ℕ := m' + (k - m.val)
        have hrk : r < k := by omega
        let a : Fin (r + 1) := ⟨m', by omega⟩
        have ha : a.val < m.val ∧ r - a.val = k - m.val := ⟨hm'lt, by dsimp [a, r]; omega⟩
        let c' : cellProd r := ⟨a, i', cast (by rw [ha.2]) j⟩
        have hc'mem : c' ∈ Iprod r := by
          refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_union_left _ ?_⟩
          rw [dite_eq_left ha]
          exact Finset.mem_image.mpr ⟨i', hi'mem, rfl⟩
        refine Set.mem_iUnion₂.mpr ⟨r, hrk, Set.mem_iUnion₂.mpr ⟨c', hc'mem, ?_⟩⟩
        rw [hclosed_eq]
        refine ⟨hxmem, ?_⟩
        rw [cwClosedCell_cast ha.2.symm j]
        exact ⟨_, hv2, rfl⟩
      · have hm2 := hIY hv2
        simp only [Set.mem_iUnion, exists_prop] at hm2
        obtain ⟨n', hn'lt, j', hj'mem, hymem⟩ := hm2
        let r : ℕ := m.val + n'
        have hrk : r < k := by omega
        let a : Fin (r + 1) := ⟨m.val, by omega⟩
        have hsub : n' = r - a.val := by dsimp [a, r]; omega
        have hb : a.val = m.val ∧ r - a.val < k - m.val := ⟨rfl, by omega⟩
        let j'' : cwY.cell (r - a.val) := cast (congrArg cwY.cell hsub) j'
        let c' : cellProd r := ⟨a, cast (by rw [hb.1]) i, j''⟩
        have hc'mem : c' ∈ Iprod r := by
          refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_union_right _ ?_⟩
          rw [dite_eq_left hb]
          refine Finset.mem_image.mpr ⟨j'', ?_, rfl⟩
          have hmem_cast : ∀ (q : ℕ) (hq : n' = q), cast (congrArg cwY.cell hq) j' ∈ IY q := by
            rintro q rfl; exact hj'mem
          exact hmem_cast (r - a.val) hsub
        refine Set.mem_iUnion₂.mpr ⟨r, hrk, Set.mem_iUnion₂.mpr ⟨c', hc'mem, ?_⟩⟩
        rw [hclosed_eq]
        refine ⟨⟨_, hv1, rfl⟩, ?_⟩
        change (mapProd k ⟨m, i, j⟩ v).2 ∈ cwClosedCell (r - a.val) j''
        rw [cwClosedCell_cast hsub j']
        exact hymem)
    (closed' := fun A _ hA ↦ cw_prod_isClosed A fun m i n j ↦ by
      let k := m + n
      let a : Fin (k + 1) := ⟨m, by omega⟩
      have hsub : n = k - a.val := by dsimp [a, k]; omega
      let c : cellProd k := ⟨a, i, cast (by rw [hsub]) j⟩
      have hc := hA k c
      rw [hclosed_eq] at hc
      change IsClosed (A ∩ cwClosedCell m i ×ˢ cwClosedCell (k - a.val) (cast (by rw [hsub]) j))
        at hc
      rwa [cwClosedCell_cast hsub j] at hc)
    (union' := by
      ext ⟨x, y⟩
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx : x ∈ ⋃ (m : ℕ) (i : cwX.cell m), cwX.map m i '' Metric.closedBall 0 1 := by
        rw [cwX.union']; exact Set.mem_univ x
      have hy : y ∈ ⋃ (n : ℕ) (j : cwY.cell n), cwY.map n j '' Metric.closedBall 0 1 := by
        rw [cwY.union']; exact Set.mem_univ y
      simp only [Set.mem_iUnion] at hx hy
      obtain ⟨m, i, hxi⟩ := hx
      obtain ⟨n, j, hyj⟩ := hy
      let k := m + n
      let a : Fin (k + 1) := ⟨m, by omega⟩
      have hsub : n = k - a.val := by dsimp [a, k]; omega
      refine ⟨k, ⟨a, i, cast (by rw [hsub]) j⟩, ?_⟩
      rw [hclosed_eq]
      refine ⟨hxi, ?_⟩
      change y ∈ cwClosedCell (k - a.val) (cast (by rw [hsub]) j)
      rw [cwClosedCell_cast hsub j]
      exact hyj)

/-- **Whitehead's CW product theorem (right locally compact):** if `X` and `Y` are CW-complexes
and `Y` is locally compact, then `X × Y` is a CW-complex. -/
theorem prod_cwComplex_of_locallyCompact_right {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    [CWComplexSpace X] [CWComplexSpace Y] [LocallyCompactSpace Y] :
    CWComplexSpace (X × Y) :=
  (Homeomorph.cwComplexSpace_iff (Homeomorph.prodComm X Y)).mpr
    prod_cwComplex_of_locallyCompact_left

end CWProduct

/-! ### Part 2: Homotopy, fundamental group, asphericity, and H-space product transfers -/

section HomotopyProducts

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A product of contractible spaces is contractible. -/
theorem prod_contractible [ContractibleSpace X] [ContractibleSpace Y] :
    ContractibleSpace (X × Y) := inferInstance

/-- If `X × Y` is contractible, then both `X` and `Y` are contractible. -/
theorem contractible_of_prod_left [ContractibleSpace (X × Y)] : ContractibleSpace X := by
  obtain ⟨⟨x₀, y₀⟩, ⟨H⟩⟩ := id_nullhomotopic (X × Y)
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨x₀, ⟨{
    toContinuousMap := ⟨fun p ↦ (H (p.1, (p.2, y₀))).1, by fun_prop⟩
    map_zero_left := fun x ↦ by
      have := H.map_zero_left (x, y₀)
      exact congrArg Prod.fst this
    map_one_left := fun x ↦ by
      have := H.map_one_left (x, y₀)
      exact congrArg Prod.fst this
  }⟩⟩

/-- If `X × Y` is contractible, then `Y` is contractible. -/
theorem contractible_of_prod_right [ContractibleSpace (X × Y)] : ContractibleSpace Y := by
  have : ContractibleSpace (Y × X) :=
    (Homeomorph.contractibleSpace_iff (Homeomorph.prodComm X Y)).mp inferInstance
  exact contractible_of_prod_left (X := Y) (Y := X)

/-- `X × Y` is contractible iff both `X` and `Y` are contractible. -/
theorem prod_contractible_iff :
    ContractibleSpace (X × Y) ↔ ContractibleSpace X ∧ ContractibleSpace Y :=
  ⟨fun h ↦ ⟨@contractible_of_prod_left X Y _ _ h, @contractible_of_prod_right X Y _ _ h⟩,
   fun ⟨_, _⟩ ↦ prod_contractible⟩

/-- `X × Y` is simply connected iff both `X` and `Y` are simply connected. -/
theorem prod_simplyConnected_iff :
    SimplyConnectedSpace (X × Y) ↔ SimplyConnectedSpace X ∧ SimplyConnectedSpace Y := by
  constructor
  · intro _
    have ⟨x₀, y₀⟩ : Nonempty (X × Y) := inferInstance
    constructor
    · rw [simply_connected_iff_paths_homotopic]
      refine ⟨⟨⟨x₀⟩, fun a b ↦ ?_⟩, fun a b ↦ ⟨fun q₁ q₂ ↦
        Quotient.inductionOn₂ q₁ q₂ fun γ₁ γ₂ ↦ Quotient.sound ?_⟩⟩
      · obtain ⟨p⟩ := PathConnectedSpace.joined (a, y₀) (b, y₀)
        exact ⟨p.map continuous_fst⟩
      · have h := SimplyConnectedSpace.paths_homotopic
          (γ₁.prod (Path.refl y₀)) (γ₂.prod (Path.refl y₀))
        obtain ⟨H⟩ := h
        exact ⟨{
          toContinuousMap := ⟨fun q ↦ (H q).1, by fun_prop⟩
          map_zero_left := fun t ↦ congrArg Prod.fst (H.map_zero_left t)
          map_one_left := fun t ↦ congrArg Prod.fst (H.map_one_left t)
          prop' := fun s t ht ↦ congrArg Prod.fst (H.prop' s t ht)
        }⟩
    · rw [simply_connected_iff_paths_homotopic]
      refine ⟨⟨⟨y₀⟩, fun a b ↦ ?_⟩, fun a b ↦ ⟨fun q₁ q₂ ↦
        Quotient.inductionOn₂ q₁ q₂ fun γ₁ γ₂ ↦ Quotient.sound ?_⟩⟩
      · obtain ⟨p⟩ := PathConnectedSpace.joined (x₀, a) (x₀, b)
        exact ⟨p.map continuous_snd⟩
      · have h := SimplyConnectedSpace.paths_homotopic
          ((Path.refl x₀).prod γ₁) ((Path.refl x₀).prod γ₂)
        obtain ⟨H⟩ := h
        exact ⟨{
          toContinuousMap := ⟨fun q ↦ (H q).2, by fun_prop⟩
          map_zero_left := fun t ↦ congrArg Prod.snd (H.map_zero_left t)
          map_one_left := fun t ↦ congrArg Prod.snd (H.map_one_left t)
          prop' := fun s t ht ↦ congrArg Prod.snd (H.prop' s t ht)
        }⟩
  · rintro ⟨_, _⟩
    rw [simply_connected_iff_paths_homotopic]
    refine ⟨inferInstance, fun a b ↦ ⟨fun q₁ q₂ ↦
      Quotient.inductionOn₂ q₁ q₂ fun γ₁ γ₂ ↦ Quotient.sound ?_⟩⟩
    obtain ⟨H₁⟩ := SimplyConnectedSpace.paths_homotopic
      (γ₁.map continuous_fst) (γ₂.map continuous_fst)
    obtain ⟨H₂⟩ := SimplyConnectedSpace.paths_homotopic
      (γ₁.map continuous_snd) (γ₂.map continuous_snd)
    exact ⟨{
      toContinuousMap := ⟨fun q ↦ (H₁ q, H₂ q), by fun_prop⟩
      map_zero_left := fun t ↦ Prod.ext (H₁.map_zero_left t) (H₂.map_zero_left t)
      map_one_left := fun t ↦ Prod.ext (H₁.map_one_left t) (H₂.map_one_left t)
      prop' := fun s t ht ↦ Prod.ext (H₁.prop' s t ht) (H₂.prop' s t ht)
    }⟩

/-- The fundamental group of a product is isomorphic to the product of the fundamental groups. -/
def prodFundamentalGroupMulEquiv (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup X x × FundamentalGroup Y y := by
  let toQ : Path.Homotopic.Quotient (x, y) (x, y) →
      Path.Homotopic.Quotient x x × Path.Homotopic.Quotient y y :=
    fun q ↦ (Quotient.liftOn q (fun γ ↦ ⟦γ.map continuous_fst⟧)
        (fun _ _ ⟨H⟩ ↦ Quotient.sound ⟨{
          toContinuousMap := ⟨fun p ↦ (H p).1, by fun_prop⟩
          map_zero_left := fun t ↦ congrArg Prod.fst (H.map_zero_left t)
          map_one_left := fun t ↦ congrArg Prod.fst (H.map_one_left t)
          prop' := fun s t ht ↦ congrArg Prod.fst (H.prop' s t ht)
        }⟩),
      Quotient.liftOn q (fun γ ↦ ⟦γ.map continuous_snd⟧)
        (fun _ _ ⟨H⟩ ↦ Quotient.sound ⟨{
          toContinuousMap := ⟨fun p ↦ (H p).2, by fun_prop⟩
          map_zero_left := fun t ↦ congrArg Prod.snd (H.map_zero_left t)
          map_one_left := fun t ↦ congrArg Prod.snd (H.map_one_left t)
          prop' := fun s t ht ↦ congrArg Prod.snd (H.prop' s t ht)
        }⟩))
  let invQ : Path.Homotopic.Quotient x x × Path.Homotopic.Quotient y y →
      Path.Homotopic.Quotient (x, y) (x, y) := fun ⟨q₁, q₂⟩ ↦
    Quotient.map₂ (fun γ₁ γ₂ ↦ γ₁.prod γ₂)
      (fun _ _ h₁ _ _ h₂ ↦ by
        obtain ⟨H₁⟩ := h₁
        obtain ⟨H₂⟩ := h₂
        exact ⟨{
          toContinuousMap := ⟨fun p ↦ (H₁ p, H₂ p), by fun_prop⟩
          map_zero_left := fun t ↦ Prod.ext (H₁.map_zero_left t) (H₂.map_zero_left t)
          map_one_left := fun t ↦ Prod.ext (H₁.map_one_left t) (H₂.map_one_left t)
          prop' := fun s t ht ↦ Prod.ext (H₁.prop' s t ht) (H₂.prop' s t ht)
        }⟩) q₁ q₂
  refine
    { toFun := fun ⟨q⟩ ↦ (End.of (toQ q).1, End.of (toQ q).2)
      invFun := fun ⟨⟨q₁⟩, ⟨q₂⟩⟩ ↦ End.of (invQ (q₁, q₂))
      left_inv := fun ⟨q⟩ ↦ by
        refine Quotient.inductionOn q fun γ ↦ ?_
        apply congrArg (fun r : FundamentalGroupoid.mk (x, y) ⟶ FundamentalGroupoid.mk (x, y) ↦
          End.of r)
        apply Quotient.sound
        exact ⟨(Path.Homotopy.refl γ).cast (by ext t <;> rfl) rfl⟩
      right_inv := fun ⟨⟨q₁⟩, ⟨q₂⟩⟩ ↦ by
        refine Quotient.inductionOn₂ q₁ q₂ fun γ₁ γ₂ ↦ ?_
        apply Prod.ext
        · apply congrArg (fun r : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x ↦ End.of r)
          apply Quotient.sound
          exact ⟨(Path.Homotopy.refl γ₁).cast (by ext t; rfl) rfl⟩
        · apply congrArg (fun r : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk y ↦ End.of r)
          apply Quotient.sound
          exact ⟨(Path.Homotopy.refl γ₂).cast (by ext t; rfl) rfl⟩
      map_mul' := fun ⟨p⟩ ⟨q⟩ ↦ by
        refine Quotient.inductionOn₂ p q fun γ₁ γ₂ ↦ ?_
        apply Prod.ext
        · apply congrArg (fun r : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x ↦ End.of r)
          apply Quotient.sound
          refine ⟨(Path.Homotopy.refl _).cast rfl ?_⟩
          ext t
          change ((γ₂.trans γ₁) t).1 = ((γ₂.map continuous_fst).trans (γ₁.map continuous_fst)) t
          simp only [Path.trans_apply]
          split_ifs <;> rfl
        · apply congrArg (fun r : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk y ↦ End.of r)
          apply Quotient.sound
          refine ⟨(Path.Homotopy.refl _).cast rfl ?_⟩
          ext t
          change ((γ₂.trans γ₁) t).2 = ((γ₂.map continuous_snd).trans (γ₁.map continuous_snd)) t
          simp only [Path.trans_apply]
          split_ifs <;> rfl }

/-- For nonempty `X` and `Y`, `X × Y` has abelian fundamental group iff both factors do. -/
theorem prod_abelianFundamentalGroup_iff [Nonempty X] [Nonempty Y] :
    AbelianFundamentalGroupSpace (X × Y) ↔
      AbelianFundamentalGroupSpace X ∧ AbelianFundamentalGroupSpace Y := by
  constructor
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    refine ⟨⟨fun x a b ↦ ?_⟩, ⟨fun y a b ↦ ?_⟩⟩
    · let φ := prodFundamentalGroupMulEquiv x y₀
      have := congrArg (fun p ↦ (φ p).1) (h.out (x, y₀) (φ.symm (a, 1)) (φ.symm (b, 1)))
      simpa [map_mul] using this
    · let φ := prodFundamentalGroupMulEquiv x₀ y
      have := congrArg (fun p ↦ (φ p).2) (h.out (x₀, y) (φ.symm (1, a)) (φ.symm (1, b)))
      simpa [map_mul] using this
  · rintro ⟨hX, hY⟩
    refine ⟨fun ⟨x, y⟩ a b ↦ ?_⟩
    let φ := prodFundamentalGroupMulEquiv x y
    apply φ.injective
    rw [map_mul, map_mul]
    exact Prod.ext (hX.out x _ _) (hY.out y _ _)

/-- For nonempty `X` and `Y`, `X × Y` has finite fundamental group iff both factors do. -/
theorem prod_finiteFundamentalGroup_iff [Nonempty X] [Nonempty Y] :
    FiniteFundamentalGroupSpace (X × Y) ↔
      FiniteFundamentalGroupSpace X ∧ FiniteFundamentalGroupSpace Y := by
  constructor
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    refine ⟨⟨fun x ↦ ?_⟩, ⟨fun y ↦ ?_⟩⟩
    · have : Finite (FundamentalGroup (X × Y) (x, y₀)) := h.out (x, y₀)
      exact Finite.of_injective (fun a ↦ (prodFundamentalGroupMulEquiv x y₀).symm (a, 1))
        fun a b hab ↦ by simpa using congrArg (fun p ↦ (prodFundamentalGroupMulEquiv x y₀ p).1) hab
    · have : Finite (FundamentalGroup (X × Y) (x₀, y)) := h.out (x₀, y)
      exact Finite.of_injective (fun a ↦ (prodFundamentalGroupMulEquiv x₀ y).symm (1, a))
        fun a b hab ↦ by simpa using congrArg (fun p ↦ (prodFundamentalGroupMulEquiv x₀ y p).2) hab
  · rintro ⟨hX, hY⟩
    refine ⟨fun ⟨x, y⟩ ↦ ?_⟩
    have : Finite (FundamentalGroup X x) := hX.out x
    have : Finite (FundamentalGroup Y y) := hY.out y
    exact Finite.of_equiv _ (prodFundamentalGroupMulEquiv x y).toEquiv.symm

/-- For nonempty `X` and `Y`, `X × Y` has finitely generated fundamental group iff both factors
do. -/
theorem prod_finitelyGeneratedFundamentalGroup_iff [Nonempty X] [Nonempty Y] :
    FinitelyGeneratedFundamentalGroupSpace (X × Y) ↔
      FinitelyGeneratedFundamentalGroupSpace X ∧ FinitelyGeneratedFundamentalGroupSpace Y := by
  constructor
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    refine ⟨⟨fun x ↦ ?_⟩, ⟨fun y ↦ ?_⟩⟩
    · have : Group.FG (FundamentalGroup (X × Y) (x, y₀)) := h.out (x, y₀)
      let f : FundamentalGroup (X × Y) (x, y₀) →* FundamentalGroup X x :=
        (MonoidHom.fst _ _).comp (prodFundamentalGroupMulEquiv x y₀).toMonoidHom
      have hf : Surjective f :=
        fun a ↦ ⟨(prodFundamentalGroupMulEquiv x y₀).symm (a, 1), by simp [f]⟩
      exact Group.fg_of_surjective hf
    · have : Group.FG (FundamentalGroup (X × Y) (x₀, y)) := h.out (x₀, y)
      let f : FundamentalGroup (X × Y) (x₀, y) →* FundamentalGroup Y y :=
        (MonoidHom.snd _ _).comp (prodFundamentalGroupMulEquiv x₀ y).toMonoidHom
      have hf : Surjective f :=
        fun a ↦ ⟨(prodFundamentalGroupMulEquiv x₀ y).symm (1, a), by simp [f]⟩
      exact Group.fg_of_surjective hf
  · rintro ⟨hX, hY⟩
    refine ⟨fun ⟨x, y⟩ ↦ ?_⟩
    obtain ⟨⟨SX, hSX⟩⟩ := hX.out x
    obtain ⟨⟨SY, hSY⟩⟩ := hY.out y
    classical
    let φ := prodFundamentalGroupMulEquiv x y
    let S : Finset (FundamentalGroup (X × Y) (x, y)) :=
      (SX.image fun a ↦ φ.symm (a, 1)) ∪ (SY.image fun b ↦ φ.symm (1, b))
    refine ⟨⟨S, ?_⟩⟩
    rw [eq_top_iff]
    intro g _
    have h1 : (φ g).1 ∈ Subsemigroup.closure (SX : Set (FundamentalGroup X x)) := by
      rw [hSX]; trivial
    have h2 : (φ g).2 ∈ Subsemigroup.closure (SY : Set (FundamentalGroup Y y)) := by
      rw [hSY]; trivial
    have hg1 : φ.symm ((φ g).1, 1) ∈ Subsemigroup.closure (S : Set _) := by
      let f₁ : FundamentalGroup X x →ₙ* FundamentalGroup (X × Y) (x, y) :=
        (φ.symm.toMonoidHom.comp (MonoidHom.inl _ _)).toMulHom
      have hsub : f₁ '' (SX : Set _) ⊆ (S : Set _) := by
        rintro _ ⟨a, ha, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
      have : f₁ (φ g).1 ∈ Subsemigroup.closure (f₁ '' (SX : Set _)) := by
        rw [← MulHom.map_mclosure]; exact ⟨(φ g).1, h1, rfl⟩
      exact Subsemigroup.closure_mono hsub this
    have hg2 : φ.symm (1, (φ g).2) ∈ Subsemigroup.closure (S : Set _) := by
      let f₂ : FundamentalGroup Y y →ₙ* FundamentalGroup (X × Y) (x, y) :=
        (φ.symm.toMonoidHom.comp (MonoidHom.inr _ _)).toMulHom
      have hsub : f₂ '' (SY : Set _) ⊆ (S : Set _) := by
        rintro _ ⟨b, hb, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
      have : f₂ (φ g).2 ∈ Subsemigroup.closure (f₂ '' (SY : Set _)) := by
        rw [← MulHom.map_mclosure]; exact ⟨(φ g).2, h2, rfl⟩
      exact Subsemigroup.closure_mono hsub this
    have hmul : φ.symm ((φ g).1, 1) * φ.symm (1, (φ g).2) = g := by
      rw [← map_mul]; simp
    rw [← hmul]
    exact Subsemigroup.mul_mem _ hg1 hg2

/-- For nonempty `X` and `Y`, `X × Y` has torsion-free fundamental group iff both factors do. -/
theorem prod_torsionFreeFundamentalGroup_iff [Nonempty X] [Nonempty Y] :
    TorsionFreeFundamentalGroupSpace (X × Y) ↔
      TorsionFreeFundamentalGroupSpace X ∧ TorsionFreeFundamentalGroupSpace Y := by
  constructor
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    refine ⟨⟨fun x g n hn hgn ↦ ?_⟩, ⟨fun y g n hn hgn ↦ ?_⟩⟩
    · let φ := prodFundamentalGroupMulEquiv x y₀
      have hpow : (φ.symm (g, 1)) ^ n = 1 := by
        rw [← map_pow]; simp [hgn]
      have h1 := h.out (x, y₀) (φ.symm (g, 1)) n hn hpow
      simpa using congrArg (fun p ↦ (φ p).1) h1
    · let φ := prodFundamentalGroupMulEquiv x₀ y
      have hpow : (φ.symm (1, g)) ^ n = 1 := by
        rw [← map_pow]; simp [hgn]
      have h1 := h.out (x₀, y) (φ.symm (1, g)) n hn hpow
      simpa using congrArg (fun p ↦ (φ p).2) h1
  · rintro ⟨hX, hY⟩
    refine ⟨fun ⟨x, y⟩ g n hn hgn ↦ ?_⟩
    let φ := prodFundamentalGroupMulEquiv x y
    have hpow := congrArg φ hgn
    rw [map_pow, map_one] at hpow
    have h1 : (φ g).1 = 1 := hX.out x (φ g).1 n hn (congrArg Prod.fst hpow)
    have h2 : (φ g).2 = 1 := hY.out y (φ g).2 n hn (congrArg Prod.snd hpow)
    apply φ.injective
    rw [map_one]
    exact Prod.ext h1 h2

/-- Bijection `π_n(X × Y, (x, y)) ≃ π_n(X, x) × π_n(Y, y)`. -/
def prodHomotopyGroupEquiv (n : ℕ) (x : X) (y : Y) :
    HomotopyGroup.Pi n (X × Y) (x, y) ≃ HomotopyGroup.Pi n X x × HomotopyGroup.Pi n Y y where
  toFun q :=
    (Quotient.liftOn q
        (fun f ↦ ⟦⟨⟨fun u ↦ (f.val u).1, continuous_fst.comp f.val.continuous⟩,
          fun u hu ↦ congrArg Prod.fst (f.property u hu)⟩⟧)
        (fun _ _ ⟨H⟩ ↦ Quotient.sound ⟨{
          toContinuousMap := ⟨fun p ↦ (H p).1, by fun_prop⟩
          map_zero_left := fun u ↦ congrArg Prod.fst (H.map_zero_left u)
          map_one_left := fun u ↦ congrArg Prod.fst (H.map_one_left u)
          prop' := fun s u hu ↦ congrArg Prod.fst (H.prop' s u hu)
        }⟩),
      Quotient.liftOn q
        (fun f ↦ ⟦⟨⟨fun u ↦ (f.val u).2, continuous_snd.comp f.val.continuous⟩,
          fun u hu ↦ congrArg Prod.snd (f.property u hu)⟩⟧)
        (fun _ _ ⟨H⟩ ↦ Quotient.sound ⟨{
          toContinuousMap := ⟨fun p ↦ (H p).2, by fun_prop⟩
          map_zero_left := fun u ↦ congrArg Prod.snd (H.map_zero_left u)
          map_one_left := fun u ↦ congrArg Prod.snd (H.map_one_left u)
          prop' := fun s u hu ↦ congrArg Prod.snd (H.prop' s u hu)
        }⟩))
  invFun := fun ⟨q₁, q₂⟩ ↦
    Quotient.map₂
      (fun f₁ f₂ ↦ ⟨⟨fun u ↦ (f₁.val u, f₂.val u), f₁.val.continuous.prodMk f₂.val.continuous⟩,
        fun u hu ↦ Prod.ext (f₁.property u hu) (f₂.property u hu)⟩)
      (fun _ _ h₁ _ _ h₂ ↦ by
        obtain ⟨H₁⟩ := h₁
        obtain ⟨H₂⟩ := h₂
        exact ⟨{
          toContinuousMap := ⟨fun p ↦ (H₁ p, H₂ p), by fun_prop⟩
          map_zero_left := fun u ↦ Prod.ext (H₁.map_zero_left u) (H₂.map_zero_left u)
          map_one_left := fun u ↦ Prod.ext (H₁.map_one_left u) (H₂.map_one_left u)
          prop' := fun s u hu ↦ Prod.ext (H₁.prop' s u hu) (H₂.prop' s u hu)
        }⟩) q₁ q₂
  left_inv q := by
    refine Quotient.inductionOn q fun f ↦ ?_
    apply Quotient.sound
    change GenLoop.Homotopic _ f
    have heq : (⟨⟨fun u ↦ ((f.val u).1, (f.val u).2),
        (continuous_fst.comp f.val.continuous).prodMk
          (continuous_snd.comp f.val.continuous)⟩,
        fun u hu ↦ Prod.ext (congrArg Prod.fst (f.property u hu))
          (congrArg Prod.snd (f.property u hu))⟩ : GenLoop (Fin n) (X × Y) (x, y)) = f := by
      ext u <;> rfl
    exact heq ▸ GenLoop.Homotopic.refl f
  right_inv := fun ⟨q₁, q₂⟩ ↦ by
    refine Quotient.inductionOn₂ q₁ q₂ fun f₁ f₂ ↦ ?_
    apply Prod.ext <;> rfl

/-- For nonempty `X` and `Y`, `X × Y` is aspherical iff both `X` and `Y` are aspherical. -/
theorem prod_aspherical_iff [Nonempty X] [Nonempty Y] :
    AsphericalSpace (X × Y) ↔ AsphericalSpace X ∧ AsphericalSpace Y := by
  constructor
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    refine ⟨⟨fun x n hn ↦ ?_⟩, ⟨fun y n hn ↦ ?_⟩⟩
    · have : Subsingleton (HomotopyGroup.Pi n (X × Y) (x, y₀)) := h.out (x, y₀) n hn
      have : Subsingleton (HomotopyGroup.Pi n X x × HomotopyGroup.Pi n Y y₀) :=
        (prodHomotopyGroupEquiv n x y₀).symm.subsingleton
      refine ⟨fun a b ↦ ?_⟩
      have c0 : HomotopyGroup.Pi n Y y₀ := ⟦⟨ContinuousMap.const _ y₀, fun _ _ ↦ rfl⟩⟧
      exact congrArg Prod.fst (Subsingleton.elim (a, c0) (b, c0))
    · have : Subsingleton (HomotopyGroup.Pi n (X × Y) (x₀, y)) := h.out (x₀, y) n hn
      have : Subsingleton (HomotopyGroup.Pi n X x₀ × HomotopyGroup.Pi n Y y) :=
        (prodHomotopyGroupEquiv n x₀ y).symm.subsingleton
      refine ⟨fun a b ↦ ?_⟩
      have c0 : HomotopyGroup.Pi n X x₀ := ⟦⟨ContinuousMap.const _ x₀, fun _ _ ↦ rfl⟩⟧
      exact congrArg Prod.snd (Subsingleton.elim (c0, a) (c0, b))
  · rintro ⟨hX, hY⟩
    refine ⟨fun ⟨x, y⟩ n hn ↦ ?_⟩
    have : Subsingleton (HomotopyGroup.Pi n X x) := hX.out x n hn
    have : Subsingleton (HomotopyGroup.Pi n Y y) := hY.out y n hn
    exact (prodHomotopyGroupEquiv n x y).subsingleton

/-- `X × Y` admits an H-space structure iff both `X` and `Y` admit H-space structures. -/
theorem prod_admitsHSpaceStructure_iff :
    AdmitsHSpaceStructure (X × Y) ↔ AdmitsHSpaceStructure X ∧ AdmitsHSpaceStructure Y := by
  constructor
  · intro h
    obtain ⟨hs⟩ := h.out
    let eX : X := hs.e.1
    let eY : Y := hs.e.2
    refine ⟨⟨⟨{
      hmul := ⟨fun p ↦ (hs.hmul ((p.1, eY), (p.2, eY))).1, by fun_prop⟩
      e := eX
      hmul_e_e := congrArg Prod.fst hs.hmul_e_e
      eHmul := {
        toContinuousMap := ⟨fun q ↦ (hs.eHmul (q.1, (q.2, eY))).1, by fun_prop⟩
        map_zero_left := fun x ↦ congrArg Prod.fst (hs.eHmul.map_zero_left (x, eY))
        map_one_left := fun x ↦ congrArg Prod.fst (hs.eHmul.map_one_left (x, eY))
        prop' := fun s x hx ↦ by
          rw [Set.mem_singleton_iff] at hx; subst hx
          exact congrArg Prod.fst (hs.eHmul.prop' s hs.e (Set.mem_singleton _))
      }
      hmulE := {
        toContinuousMap := ⟨fun q ↦ (hs.hmulE (q.1, (q.2, eY))).1, by fun_prop⟩
        map_zero_left := fun x ↦ congrArg Prod.fst (hs.hmulE.map_zero_left (x, eY))
        map_one_left := fun x ↦ congrArg Prod.fst (hs.hmulE.map_one_left (x, eY))
        prop' := fun s x hx ↦ by
          rw [Set.mem_singleton_iff] at hx; subst hx
          exact congrArg Prod.fst (hs.hmulE.prop' s hs.e (Set.mem_singleton _))
      }
    }⟩⟩, ⟨⟨{
      hmul := ⟨fun p ↦ (hs.hmul ((eX, p.1), (eX, p.2))).2, by fun_prop⟩
      e := eY
      hmul_e_e := congrArg Prod.snd hs.hmul_e_e
      eHmul := {
        toContinuousMap := ⟨fun q ↦ (hs.eHmul (q.1, (eX, q.2))).2, by fun_prop⟩
        map_zero_left := fun y ↦ congrArg Prod.snd (hs.eHmul.map_zero_left (eX, y))
        map_one_left := fun y ↦ congrArg Prod.snd (hs.eHmul.map_one_left (eX, y))
        prop' := fun s y hy ↦ by
          rw [Set.mem_singleton_iff] at hy; subst hy
          exact congrArg Prod.snd (hs.eHmul.prop' s hs.e (Set.mem_singleton _))
      }
      hmulE := {
        toContinuousMap := ⟨fun q ↦ (hs.hmulE (q.1, (eX, q.2))).2, by fun_prop⟩
        map_zero_left := fun y ↦ congrArg Prod.snd (hs.hmulE.map_zero_left (eX, y))
        map_one_left := fun y ↦ congrArg Prod.snd (hs.hmulE.map_one_left (eX, y))
        prop' := fun s y hy ↦ by
          rw [Set.mem_singleton_iff] at hy; subst hy
          exact congrArg Prod.snd (hs.hmulE.prop' s hs.e (Set.mem_singleton _))
      }
    }⟩⟩⟩
  · rintro ⟨hX, hY⟩
    obtain ⟨hsX⟩ := hX.out
    obtain ⟨hsY⟩ := hY.out
    exact ⟨⟨@HSpace.prod X Y _ _ hsX hsY⟩⟩

end HomotopyProducts

/-! ### Part 3: Contractible-factor homotopy invariance for singular homology properties -/

section ContractibleFactorHomology

variable {X : Type u} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `Y` is contractible, then `X × Y` is homotopy equivalent to `X`. -/
noncomputable def prodHomotopyEquivOfContractibleRight [ContractibleSpace Y] :
    ContinuousMap.HomotopyEquiv (X × Y) X :=
  let y₀ : Y := (id_nullhomotopic Y).choose
  { toFun := ContinuousMap.fst
    invFun := ContinuousMap.id X |>.prodMk (ContinuousMap.const X y₀)
    left_inv := by
      obtain ⟨H⟩ := (id_nullhomotopic Y).choose_spec
      exact ⟨{
        toContinuousMap := ⟨fun p ↦ (p.2.1, H.symm (p.1, p.2.2)), by fun_prop⟩
        map_zero_left := fun ⟨x, y⟩ ↦ Prod.ext rfl (H.symm.map_zero_left y)
        map_one_left := fun ⟨x, y⟩ ↦ Prod.ext rfl (H.symm.map_one_left y)
      }⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }

/-- Homotopy equivalences preserve all six singular homology and Euler characteristic properties. -/
theorem acyclicSpace_iff_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    AcyclicSpace X ↔ AcyclicSpace Y := by
  constructor
  · intro h
    have := h.pathConnected
    refine ⟨?_, fun n hn ↦ ?_⟩
    · refine ⟨⟨e (Classical.arbitrary X)⟩, fun y₁ y₂ ↦ ?_⟩
      obtain ⟨p⟩ := PathConnectedSpace.joined (e.invFun y₁) (e.invFun y₂)
      obtain ⟨H⟩ := e.right_inv
      have h1 : Joined (e (e.invFun y₁)) y₁ :=
        ⟨⟨⟨fun t ↦ H (t, y₁), by fun_prop⟩, H.map_zero_left y₁, H.map_one_left y₁⟩⟩
      have h2 : Joined (e (e.invFun y₂)) y₂ :=
        ⟨⟨⟨fun t ↦ H (t, y₂), by fun_prop⟩, H.map_zero_left y₂, H.map_one_left y₂⟩⟩
      exact Joined.trans h1.symm (Joined.trans ⟨p.map e.toFun.continuous⟩ h2)
    · have : Subsingleton (SingularHomology ℤ X n) := h.vanish n hn
      exact (homotopyEquivSingularHomologyEquiv ℤ e n).symm.toEquiv.subsingleton
  · intro h
    have := h.pathConnected
    refine ⟨?_, fun n hn ↦ ?_⟩
    · refine ⟨⟨e.invFun (Classical.arbitrary Y)⟩, fun x₁ x₂ ↦ ?_⟩
      obtain ⟨p⟩ := PathConnectedSpace.joined (e x₁) (e x₂)
      obtain ⟨H⟩ := e.left_inv
      have h1 : Joined (e.invFun (e x₁)) x₁ :=
        ⟨⟨⟨fun t ↦ H (t, x₁), by fun_prop⟩, H.map_zero_left x₁, H.map_one_left x₁⟩⟩
      have h2 : Joined (e.invFun (e x₂)) x₂ :=
        ⟨⟨⟨fun t ↦ H (t, x₂), by fun_prop⟩, H.map_zero_left x₂, H.map_one_left x₂⟩⟩
      exact Joined.trans h1.symm (Joined.trans ⟨p.map e.invFun.continuous⟩ h2)
    · have : Subsingleton (SingularHomology ℤ Y n) := h.vanish n hn
      exact (homotopyEquivSingularHomologyEquiv ℤ e n).toEquiv.subsingleton

theorem rationallyAcyclicSpace_iff_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    RationallyAcyclicSpace X ↔ RationallyAcyclicSpace Y := by
  constructor
  · intro h
    have := h.pathConnected
    refine ⟨?_, fun n hn ↦ ?_⟩
    · refine ⟨⟨e (Classical.arbitrary X)⟩, fun y₁ y₂ ↦ ?_⟩
      obtain ⟨p⟩ := PathConnectedSpace.joined (e.invFun y₁) (e.invFun y₂)
      obtain ⟨H⟩ := e.right_inv
      have h1 : Joined (e (e.invFun y₁)) y₁ :=
        ⟨⟨⟨fun t ↦ H (t, y₁), by fun_prop⟩, H.map_zero_left y₁, H.map_one_left y₁⟩⟩
      have h2 : Joined (e (e.invFun y₂)) y₂ :=
        ⟨⟨⟨fun t ↦ H (t, y₂), by fun_prop⟩, H.map_zero_left y₂, H.map_one_left y₂⟩⟩
      exact Joined.trans h1.symm (Joined.trans ⟨p.map e.toFun.continuous⟩ h2)
    · have : Subsingleton (SingularHomology ℚ X n) := h.vanish n hn
      exact (homotopyEquivSingularHomologyEquiv ℚ e n).symm.toEquiv.subsingleton
  · intro h
    have := h.pathConnected
    refine ⟨?_, fun n hn ↦ ?_⟩
    · refine ⟨⟨e.invFun (Classical.arbitrary Y)⟩, fun x₁ x₂ ↦ ?_⟩
      obtain ⟨p⟩ := PathConnectedSpace.joined (e x₁) (e x₂)
      obtain ⟨H⟩ := e.left_inv
      have h1 : Joined (e.invFun (e x₁)) x₁ :=
        ⟨⟨⟨fun t ↦ H (t, x₁), by fun_prop⟩, H.map_zero_left x₁, H.map_one_left x₁⟩⟩
      have h2 : Joined (e.invFun (e x₂)) x₂ :=
        ⟨⟨⟨fun t ↦ H (t, x₂), by fun_prop⟩, H.map_zero_left x₂, H.map_one_left x₂⟩⟩
      exact Joined.trans h1.symm (Joined.trans ⟨p.map e.invFun.continuous⟩ h2)
    · have : Subsingleton (SingularHomology ℚ Y n) := h.vanish n hn
      exact (homotopyEquivSingularHomologyEquiv ℚ e n).toEquiv.subsingleton

theorem trivialFirstHomologySpace_iff_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    TrivialFirstHomologySpace X ↔ TrivialFirstHomologySpace Y :=
  ⟨fun h ↦ have := h.out; ⟨(homotopyEquivSingularHomologyEquiv ℤ e 1).symm.toEquiv.subsingleton⟩,
   fun h ↦ have := h.out; ⟨(homotopyEquivSingularHomologyEquiv ℤ e 1).toEquiv.subsingleton⟩⟩

theorem torsionFreeHomologySpace_iff_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    TorsionFreeHomologySpace X ↔ TorsionFreeHomologySpace Y := by
  constructor
  · intro h
    refine ⟨fun n y k hk hky ↦ ?_⟩
    let φ := homotopyEquivSingularHomologyEquiv ℤ e n
    have h0 : k • φ.symm y = 0 := by rw [← map_nsmul, hky, map_zero]
    exact φ.symm.injective (by rw [map_zero]; exact h.out n (φ.symm y) k hk h0)
  · intro h
    refine ⟨fun n x k hk hkx ↦ ?_⟩
    let φ := homotopyEquivSingularHomologyEquiv ℤ e n
    have h0 : k • φ x = 0 := by rw [← map_nsmul, hkx, map_zero]
    exact φ.injective (by rw [map_zero]; exact h.out n (φ x) k hk h0)

theorem finitelyGeneratedHomologySpace_iff_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    FinitelyGeneratedHomologySpace X ↔ FinitelyGeneratedHomologySpace Y := by
  constructor
  · rintro ⟨⟨N, hvan⟩, hfin⟩
    refine ⟨⟨N, fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
    · have := hvan n hn
      exact (homotopyEquivSingularHomologyEquiv ℤ e n).symm.toEquiv.subsingleton
    · have := hfin n
      exact Module.Finite.equiv (homotopyEquivSingularHomologyEquiv ℤ e n)
  · rintro ⟨⟨N, hvan⟩, hfin⟩
    refine ⟨⟨N, fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
    · have := hvan n hn
      exact (homotopyEquivSingularHomologyEquiv ℤ e n).toEquiv.subsingleton
    · have := hfin n
      exact Module.Finite.equiv (homotopyEquivSingularHomologyEquiv ℤ e n).symm

theorem eulerCharacteristicZeroSpace_iff_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    EulerCharacteristicZeroSpace X ↔ EulerCharacteristicZeroSpace Y := by
  constructor
  · rintro ⟨N, hvan, hfin, hsum⟩
    refine ⟨N, fun n hn ↦ ?_, fun n ↦ ?_, ?_⟩
    · have := hvan n hn
      exact (homotopyEquivSingularHomologyEquiv ℚ e n).symm.toEquiv.subsingleton
    · have := hfin n
      exact Module.Finite.equiv (homotopyEquivSingularHomologyEquiv ℚ e n)
    · convert hsum using 2 with n _
      rw [(homotopyEquivSingularHomologyEquiv ℚ e n).finrank_eq]
  · rintro ⟨N, hvan, hfin, hsum⟩
    refine ⟨N, fun n hn ↦ ?_, fun n ↦ ?_, ?_⟩
    · have := hvan n hn
      exact (homotopyEquivSingularHomologyEquiv ℚ e n).toEquiv.subsingleton
    · have := hfin n
      exact Module.Finite.equiv (homotopyEquivSingularHomologyEquiv ℚ e n).symm
    · convert hsum using 2 with n _
      rw [← (homotopyEquivSingularHomologyEquiv ℚ e n).finrank_eq]

/-- Multiplying by a contractible factor on the right preserves and reflects acyclicity. -/
theorem prod_acyclic_iff_of_contractible_right [ContractibleSpace Y] :
    AcyclicSpace (X × Y) ↔ AcyclicSpace X :=
  acyclicSpace_iff_of_homotopyEquiv prodHomotopyEquivOfContractibleRight

/-- Multiplying by a contractible factor on the right preserves and reflects rational acyclicity. -/
theorem prod_rationallyAcyclic_iff_of_contractible_right [ContractibleSpace Y] :
    RationallyAcyclicSpace (X × Y) ↔ RationallyAcyclicSpace X :=
  rationallyAcyclicSpace_iff_of_homotopyEquiv prodHomotopyEquivOfContractibleRight

/-- Multiplying by a contractible factor on the right preserves and reflects trivial first
homology. -/
theorem prod_trivialFirstHomology_iff_of_contractible_right [ContractibleSpace Y] :
    TrivialFirstHomologySpace (X × Y) ↔ TrivialFirstHomologySpace X :=
  trivialFirstHomologySpace_iff_of_homotopyEquiv prodHomotopyEquivOfContractibleRight

/-- Multiplying by a contractible factor on the right preserves and reflects torsion-free
homology. -/
theorem prod_torsionFreeHomology_iff_of_contractible_right [ContractibleSpace Y] :
    TorsionFreeHomologySpace (X × Y) ↔ TorsionFreeHomologySpace X :=
  torsionFreeHomologySpace_iff_of_homotopyEquiv prodHomotopyEquivOfContractibleRight

/-- Multiplying by a contractible factor on the right preserves and reflects finitely generated
homology. -/
theorem prod_finitelyGeneratedHomology_iff_of_contractible_right [ContractibleSpace Y] :
    FinitelyGeneratedHomologySpace (X × Y) ↔ FinitelyGeneratedHomologySpace X :=
  finitelyGeneratedHomologySpace_iff_of_homotopyEquiv prodHomotopyEquivOfContractibleRight

/-- Multiplying by a contractible factor on the right preserves and reflects Euler characteristic
zero. -/
theorem prod_eulerCharacteristicZero_iff_of_contractible_right [ContractibleSpace Y] :
    EulerCharacteristicZeroSpace (X × Y) ↔ EulerCharacteristicZeroSpace X :=
  eulerCharacteristicZeroSpace_iff_of_homotopyEquiv prodHomotopyEquivOfContractibleRight

/-- Multiplying by a contractible factor on the left preserves and reflects acyclicity. -/
theorem prod_acyclic_iff_of_contractible_left [ContractibleSpace X] :
    AcyclicSpace (X × Y) ↔ AcyclicSpace Y :=
  (Homeomorph.acyclicSpace_iff (Homeomorph.prodComm X Y)).trans
    prod_acyclic_iff_of_contractible_right

/-- Multiplying by a contractible factor on the left preserves and reflects rational acyclicity. -/
theorem prod_rationallyAcyclic_iff_of_contractible_left [ContractibleSpace X] :
    RationallyAcyclicSpace (X × Y) ↔ RationallyAcyclicSpace Y :=
  (Homeomorph.rationallyAcyclicSpace_iff (Homeomorph.prodComm X Y)).trans
    prod_rationallyAcyclic_iff_of_contractible_right

/-- Multiplying by a contractible factor on the left preserves and reflects trivial first
homology. -/
theorem prod_trivialFirstHomology_iff_of_contractible_left [ContractibleSpace X] :
    TrivialFirstHomologySpace (X × Y) ↔ TrivialFirstHomologySpace Y :=
  (Homeomorph.trivialFirstHomologySpace_iff (Homeomorph.prodComm X Y)).trans
    prod_trivialFirstHomology_iff_of_contractible_right

/-- Multiplying by a contractible factor on the left preserves and reflects torsion-free
homology. -/
theorem prod_torsionFreeHomology_iff_of_contractible_left [ContractibleSpace X] :
    TorsionFreeHomologySpace (X × Y) ↔ TorsionFreeHomologySpace Y :=
  (Homeomorph.torsionFreeHomologySpace_iff (Homeomorph.prodComm X Y)).trans
    prod_torsionFreeHomology_iff_of_contractible_right

/-- Multiplying by a contractible factor on the left preserves and reflects finitely generated
homology. -/
theorem prod_finitelyGeneratedHomology_iff_of_contractible_left [ContractibleSpace X] :
    FinitelyGeneratedHomologySpace (X × Y) ↔ FinitelyGeneratedHomologySpace Y :=
  (Homeomorph.finitelyGeneratedHomologySpace_iff (Homeomorph.prodComm X Y)).trans
    prod_finitelyGeneratedHomology_iff_of_contractible_right

/-- Multiplying by a contractible factor on the left preserves and reflects Euler characteristic
zero. -/
theorem prod_eulerCharacteristicZero_iff_of_contractible_left [ContractibleSpace X] :
    EulerCharacteristicZeroSpace (X × Y) ↔ EulerCharacteristicZeroSpace Y :=
  (Homeomorph.eulerCharacteristicZeroSpace_iff (Homeomorph.prodComm X Y)).trans
    prod_eulerCharacteristicZero_iff_of_contractible_right

end ContractibleFactorHomology

end TopologyByExample.CWComplexes
