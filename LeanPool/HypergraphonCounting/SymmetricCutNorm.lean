/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.HypergraphonCounting.CutNorm
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Symmetric test functions in the `(k-1)`-cut norm

Zhao's `(k-1)`-cut norm only allows test functions that are symmetric in the vertices they read,
whereas the proof of the counting lemma produces test functions that are not. The two norms are
equivalent: `symmCutNorm K ≤ cutNorm K ≤ k ^ k * symmCutNorm K`. So the counting lemma holds for
Zhao's norm with the constant `k ^ k * |F|`. This is not the constant `|F|` of the source, which is
proved in `CutNorm` for the norm without symmetry.

The proof colours the vertices with `k` colours. Restricted to the points where the vertex `j` has
the colour `j`, a test function can be symmetrised without changing the product of the `k` tests.
Averaging over the colourings of a fine grid gives the constant `k ^ k`, up to the probability that
two vertices fall in the same cell.

## Main definitions

* `IsSymmCutTest`, `symmCutNorm`: Zhao's norm.

## Main results

* `exists_isSymmCutTest_prod_eq`: the symmetrisation for a given colouring.
* `cutNorm_le_symmCutNorm`: the comparison of the norms.
* `Hypergraphon.abs_homDensity_sub_le_symmCutNorm`: the counting lemma for Zhao's norm.

## References

* Y. Zhao, *Hypergraph limits: a regularity approach*, Random Structures Algorithms 47 (2015),
  205-226, doi:10.1002/rsa.20537, arXiv:1302.1634, Definition 4.3 and Lemma 5.3.
-/

@[expose] public section

open Filter MeasureTheory Topology unitInterval

namespace HypergraphLimits

variable {k : ℕ}

/-- The test functions of Zhao's norm: those of `cutNorm` that are moreover symmetric in the
vertices they read. -/
structure IsSymmCutTest (u : Fin k → (LowerFace (Fin k) k → I) → ℝ) : Prop extends IsCutTest u where
  symm : ∀ (i : Fin k) (τ : Equiv.Perm (Fin k)), τ i = i →
    ∀ x, u i (pullback τ.toEmbedding x) = u i x

/-- Zhao's `(k-1)`-cut norm, with symmetric test functions. -/
noncomputable def symmCutNorm (K : (LowerFace (Fin k) k → I) → ℝ) : ℝ :=
  ⨆ u : {u : Fin k → (LowerFace (Fin k) k → I) → ℝ // IsSymmCutTest u}, |∫ x, K x * ∏ i, u.val i x|

theorem symmCutNorm_nonneg (K : (LowerFace (Fin k) k → I) → ℝ) : 0 ≤ symmCutNorm K :=
  Real.iSup_nonneg fun _ => abs_nonneg _

/-- The defining bound of the symmetric norm, for a bounded kernel. -/
theorem abs_integral_mul_prod_le_symmCutNorm {K : (LowerFace (Fin k) k → I) → ℝ} {C : ℝ}
    (hK : ∀ x, |K x| ≤ C) {u : Fin k → (LowerFace (Fin k) k → I) → ℝ} (hu : IsSymmCutTest u) :
    |∫ x, K x * ∏ i, u i x| ≤ symmCutNorm K := by
  refine le_ciSup (f := fun u : {u : Fin k → (LowerFace (Fin k) k → I) → ℝ // IsSymmCutTest u} =>
    |∫ x, K x * ∏ i, u.val i x|) ⟨cutNorm K, ?_⟩ ⟨u, hu⟩
  rintro _ ⟨v, rfl⟩
  exact abs_integral_mul_prod_le_cutNorm hK v.property.toIsCutTest

/-- Zhao's norm is at most `cutNorm`. -/
theorem symmCutNorm_le_cutNorm {K : (LowerFace (Fin k) k → I) → ℝ} {C : ℝ}
    (hK : ∀ x, |K x| ≤ C) : symmCutNorm K ≤ cutNorm K :=
  Real.iSup_le (fun v => abs_integral_mul_prod_le_cutNorm hK v.property.toIsCutTest)
    (cutNorm_nonneg K)

section Symmetrisation

variable (hk : 1 < k) (γ : I → Fin k)

/-- `ρ` fixes `i` and sorts the other vertices by colour: `ρ j` has the colour `j`. -/
def SortsColours (i : Fin k) (ρ : Equiv.Perm (Fin k)) (x : LowerFace (Fin k) k → I) : Prop :=
  ρ i = i ∧ ∀ j, j ≠ i → γ (x (vertexFace hk (ρ j))) = j

variable {hk γ}

theorem SortsColours.eq {i : Fin k} {ρ τ : Equiv.Perm (Fin k)} {x : LowerFace (Fin k) k → I}
    (hρ : SortsColours hk γ i ρ x) (hτ : SortsColours hk γ i τ x) : ρ = τ := by
  ext1 j
  by_cases hj : j = i
  · rw [hj, hρ.1, hτ.1]
  · have hne : ρ.symm (τ j) ≠ i := fun h => hj (τ.injective
      (((Equiv.symm_apply_eq ρ).1 h).trans (hρ.1.trans hτ.1.symm)))
    have h := hρ.2 _ hne
    rw [Equiv.apply_symm_apply, hτ.2 j hj] at h
    exact (Equiv.eq_symm_apply ρ).1 h

theorem measurableSet_sortsColours (hγ : Measurable γ) (i : Fin k) (ρ : Equiv.Perm (Fin k)) :
    MeasurableSet {x | SortsColours hk γ i ρ x} := by
  have : {x | SortsColours hk γ i ρ x} = {_x | ρ i = i} ∩ ⋂ (j : Fin k) (_ : j ≠ i),
      (fun x : LowerFace (Fin k) k → I => γ (x (vertexFace hk (ρ j)))) ⁻¹' {j} := by
    ext x
    simp [SortsColours]
  rw [this]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (hγ.comp (measurable_pi_apply (vertexFace hk (ρ j)))) (measurableSet_singleton j))

variable (hk γ) in
open Classical in
/-- The symmetrisation of the test function `u i` along the colouring `γ`. At most one term is not
zero, the one of the permutation that sorts the vertices by colour. -/
noncomputable def symmTest (u : Fin k → (LowerFace (Fin k) k → I) → ℝ) (i : Fin k)
    (x : LowerFace (Fin k) k → I) : ℝ :=
  ∑ ρ : Equiv.Perm (Fin k), if SortsColours hk γ i ρ x then u i (pullback ρ.toEmbedding x) else 0

theorem symmTest_eq {u : Fin k → (LowerFace (Fin k) k → I) → ℝ} {i : Fin k}
    {x : LowerFace (Fin k) k → I} {ρ : Equiv.Perm (Fin k)} (hρ : SortsColours hk γ i ρ x) :
    symmTest hk γ u i x = u i (pullback ρ.toEmbedding x) := by
  classical
  unfold symmTest
  rw [Finset.sum_eq_single ρ (fun τ _ hτ => ite_eq_right fun h => hτ (h.eq hρ))
    fun h => absurd (Finset.mem_univ ρ) h]
  exact ite_eq_left hρ

theorem symmTest_eq_zero {u : Fin k → (LowerFace (Fin k) k → I) → ℝ} {i : Fin k}
    {x : LowerFace (Fin k) k → I} (h : ∀ ρ, ¬ SortsColours hk γ i ρ x) :
    symmTest hk γ u i x = 0 := by
  classical
  exact Finset.sum_eq_zero fun ρ _ => ite_eq_right (h ρ)

theorem isSymmCutTest_symmTest (hγ : Measurable γ)
    {u : Fin k → (LowerFace (Fin k) k → I) → ℝ} (hu : IsCutTest u) :
    IsSymmCutTest (symmTest hk γ u) where
  measurable i := by
    classical
    exact Finset.measurable_fun_sum _ fun ρ _ => Measurable.ite
      (measurableSet_sortsColours hγ i ρ) ((hu.measurable i).comp (measurable_pullback _))
      measurable_const
  mem_Icc i x := by
    by_cases h : ∃ ρ, SortsColours hk γ i ρ x
    · obtain ⟨ρ, hρ⟩ := h
      rw [symmTest_eq hρ]
      exact hu.mem_Icc i _
    · rw [symmTest_eq_zero (not_exists.1 h)]
      simp
  dependsOn i x y hxy := by
    classical
    refine Finset.sum_congr rfl fun ρ _ => ?_
    by_cases hi : ρ i = i
    · have h1 : SortsColours hk γ i ρ x ↔ SortsColours hk γ i ρ y := by
        refine and_congr_right fun _ => forall₂_congr fun j hj => ?_
        rw [hxy (vertexFace hk (ρ j))]
        simp only [vertexFace, Set.mem_ofPred_eq, Finset.mem_singleton]
        exact fun h => hj (ρ.injective (hi.trans h)).symm
      have h2 : u i (pullback ρ.toEmbedding x) = u i (pullback ρ.toEmbedding y) := by
        refine hu.dependsOn i fun s hs => hxy _ fun h => hs ?_
        obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 h
        rwa [ρ.injective (hi.trans hji.symm)]
      simp only [h1, h2]
    · rw [ite_eq_right fun h => hi h.1, ite_eq_right fun h => hi h.1]
  symm i τ hτ x := by
    classical
    unfold symmTest
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun ρ => ?_
    have h1 : SortsColours hk γ i ρ (pullback τ.toEmbedding x) ↔
        SortsColours hk γ i (τ * ρ) x := by
      simp only [SortsColours, pullback_apply, map_vertexFace, Equiv.Perm.mul_apply]
      exact and_congr_left fun _ =>
        ⟨fun h => by rw [h, hτ], fun h => τ.injective (h.trans hτ.symm)⟩
    have h2 : pullback ρ.toEmbedding (pullback τ.toEmbedding x) =
        pullback (τ * ρ).toEmbedding x := (pullback_trans _ _ x).symm
    rw [Equiv.coe_mulLeft, h2]
    by_cases h : SortsColours hk γ i (τ * ρ) x
    · rw [ite_eq_left (h1.2 h), ite_eq_left h]
    · rw [ite_eq_right fun h' => h (h1.1 h'), ite_eq_right h]

/-- The product of the symmetrised tests is the product of the tests, restricted to the points where
every vertex `j` has the colour `j`. -/
theorem prod_symmTest (u : Fin k → (LowerFace (Fin k) k → I) → ℝ)
    (x : LowerFace (Fin k) k → I) [Decidable (∀ j, γ (x (vertexFace hk j)) = j)] :
    ∏ i, symmTest hk γ u i x =
      (∏ i, u i x) * if ∀ j, γ (x (vertexFace hk j)) = j then 1 else 0 := by
  split_ifs with h
  · rw [mul_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [symmTest_eq (ρ := 1) ⟨rfl, fun j _ => h j⟩]
    congr 1
    funext s
    exact congrArg x (Subtype.ext (Finset.map_refl (s := s.val)))
  · rw [mul_zero]
    by_contra hne
    refine h fun l => ?_
    by_contra hl
    -- the test of the colour of `l` reads the vertex `l` and vanishes
    obtain ⟨ρ, hρ⟩ : ∃ ρ, SortsColours hk γ (γ (x (vertexFace hk l))) ρ x := by
      by_contra hno
      exact hne (Finset.prod_eq_zero (Finset.mem_univ _) (symmTest_eq_zero (not_exists.1 hno)))
    have hj : ρ.symm l ≠ γ (x (vertexFace hk l)) := fun h' => hl (by
      rw [← hρ.1, ← h', Equiv.apply_symm_apply])
    have := hρ.2 _ hj
    rw [Equiv.apply_symm_apply] at this
    exact hj this.symm

end Symmetrisation

section Grid

/-- The cell of `y` in the grid of step `1 / M`; the last cell is `{1}`. -/
noncomputable def gridCell (M : ℕ) (y : I) : Fin (M + 1) :=
  ⟨⌊(M : ℝ) * y⌋₊, Nat.lt_succ_of_le
    (Nat.floor_le_of_le (mul_le_of_le_one_right M.cast_nonneg y.property.2))⟩

theorem measurable_gridCell (M : ℕ) : Measurable (gridCell M) := by
  refine measurable_to_countable' fun m => ?_
  have : gridCell M ⁻¹' {m} = (fun y : I => ⌊(M : ℝ) * y⌋₊) ⁻¹' {m.val} := by
    ext y
    simp [gridCell, Fin.ext_iff]
  rw [this]
  exact Measurable.nat_floor (measurable_subtypeVal.const_mul (M : ℝ)) (measurableSet_singleton _)

theorem measureReal_gridCell_le {M : ℕ} (hM : 0 < M) (m : Fin (M + 1)) :
    volume.real (gridCell M ⁻¹' {m}) ≤ 1 / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hsub : Subtype.val '' (gridCell M ⁻¹' {m}) ⊆
      Set.Icc ((m : ℝ) / M) (((m : ℝ) + 1) / M) := by
    rintro _ ⟨y, hy, rfl⟩
    have hm : ⌊(M : ℝ) * y⌋₊ = m.val := congrArg Fin.val hy
    have h0 : (0 : ℝ) ≤ M * y := mul_nonneg hM'.le y.property.1
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((M : ℝ) * y)
    rw [hm] at h1 h2
    exact ⟨(div_le_iff₀ hM').2 (by linarith), (le_div_iff₀ hM').2 (by linarith)⟩
  rw [measureReal_def, unitInterval.volume_apply]
  refine (ENNReal.toReal_mono (by simp) (measure_mono hsub)).trans ?_
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by rw [← sub_div]; simp)]
  exact le_of_eq (by ring)

/-- Among the colourings of `N` cells with `k` colours, the proportion `k ^ (-k)` gives prescribed
colours to `k` distinct cells. -/
theorem card_colourings_mul {N : ℕ} {m : Fin k → Fin N} (hm : Function.Injective m) :
    Fintype.card {c : Fin N → Fin k // ∀ j, c (m j) = j} * k ^ k = k ^ N := by
  classical
  let T : Fin N → Finset (Fin k) := fun i => {a | ∀ j, m j = i → a = j}
  have h1 : Fintype.card {c : Fin N → Fin k // ∀ j, c (m j) = j} = ∏ i, (T i).card := by
    rw [← Fintype.card_piFinset, Fintype.card_subtype]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, T]
    exact ⟨fun h i j hj => hj ▸ h j, fun h j => h _ j rfl⟩
  have h2 : ∀ i ∈ Finset.univ.image m, (T i).card = 1 := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hi
    refine Finset.card_eq_one.2 ⟨j, ?_⟩
    ext a
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => h j rfl, fun h j' hj' => h.trans (hm hj').symm⟩
  have h3 : ∀ i ∈ (Finset.univ.image m)ᶜ, (T i).card = k := by
    intro i hi
    have : T i = Finset.univ := by
      refine Finset.filter_true_of_mem fun a _ j hj => ?_
      exact absurd (Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩) (Finset.mem_compl.1 hi)
    rw [this, Finset.card_univ, Fintype.card_fin]
  have h4 : (Finset.univ.image m).card = k := by
    rw [Finset.card_image_of_injective _ hm, Finset.card_univ, Fintype.card_fin]
  rw [h1, ← Finset.prod_mul_prod_compl (Finset.univ.image m), Finset.prod_congr rfl h2,
    Finset.prod_congr rfl h3, Finset.prod_const_one, one_mul, Finset.prod_const, ← pow_add]
  congr 1
  have h5 := Finset.card_add_card_compl (Finset.univ.image m)
  rw [h4, Fintype.card_fin] at h5
  omega

/-- Two of the `k` vertices are in the same cell with probability at most `2 k² / M`. -/
theorem measureReal_not_injective_le (hk : 1 < k) {M : ℕ} (hM : 0 < M) :
    volume.real {x : LowerFace (Fin k) k → I |
      ¬ Function.Injective fun j => gridCell M (x (vertexFace hk j))} ≤ 2 * k ^ 2 / M := by
  classical
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  let B : (Fin k × Fin k) × Fin (M + 1) → Set (LowerFace (Fin k) k → I) := fun q =>
    if q.1.1 = q.1.2 then ∅ else ((({vertexFace hk q.1.1, vertexFace hk q.1.2} :
      Finset (LowerFace (Fin k) k)) : Set (LowerFace (Fin k) k)).pi
        fun _ => gridCell M ⁻¹' {q.2})
  have hsub : {x : LowerFace (Fin k) k → I |
      ¬ Function.Injective fun j => gridCell M (x (vertexFace hk j))} ⊆ ⋃ q, B q := by
    intro x hx
    obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 hx
    refine Set.mem_iUnion.2 ⟨((a, b), gridCell M (x (vertexFace hk a))), ?_⟩
    simp only [B, hne, ite_false]
    intro s hs
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hs) with rfl | hs
    · rfl
    · rw [Finset.mem_singleton.1 hs]
      exact hab.symm
  have hB : ∀ q, volume.real (B q) ≤ (1 / M : ℝ) ^ 2 := by
    intro q
    by_cases h : q.1.1 = q.1.2
    · simp only [B, h, ite_true, measureReal_empty]
      positivity
    · simp only [B, h, ite_false]
      rw [measureReal_def, volume_pi, Measure.pi_pi_finset, Finset.prod_const,
        Finset.card_pair fun h' => h (vertexFace_injective hk h'), ENNReal.toReal_pow]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg (measureReal_gridCell_le hM q.2) 2
  calc _ ≤ volume.real (⋃ q, B q) := measureReal_mono hsub
    _ ≤ ∑ q, volume.real (B q) := measureReal_iUnion_fintype_le B
    _ ≤ ∑ _q : (Fin k × Fin k) × Fin (M + 1), (1 / M : ℝ) ^ 2 := Finset.sum_le_sum fun q _ => hB q
    _ = k ^ 2 * ((M : ℝ) + 1) / M ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring
    _ ≤ 2 * k ^ 2 / M := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h : (0 : ℝ) ≤ k ^ 2 * M * (M - 1) := by
        positivity
      nlinarith

end Grid

/-- The comparison on a grid of step `1 / M`, with an error of order `1 / M`. -/
theorem abs_integral_mul_prod_le_grid (hk : 1 < k) {K : (LowerFace (Fin k) k → I) → ℝ}
    (hK : Measurable K) {C : ℝ} (hC : ∀ x, |K x| ≤ C)
    {u : Fin k → (LowerFace (Fin k) k → I) → ℝ} (hu : IsCutTest u) {M : ℕ} (hM : 0 < M) :
    |∫ x, K x * ∏ i, u i x| ≤
      k ^ k * symmCutNorm K + C * k ^ k * (2 * k ^ 2 / M) := by
  classical
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC fun _ => 0)
  set P : (LowerFace (Fin k) k → I) → ℝ := fun x => ∏ i, u i x
  have hPm : Measurable P := Finset.measurable_fun_prod _ fun i _ => hu.measurable i
  have hP0 : ∀ x, 0 ≤ P x := fun x => Finset.prod_nonneg fun i _ => (hu.mem_Icc i x).1
  have hP1 : ∀ x, P x ≤ 1 := fun x =>
    Finset.prod_le_one₀ (fun i _ => (hu.mem_Icc i x).1) fun i _ => (hu.mem_Icc i x).2
  let N := M + 1
  -- the pattern `x_j ↦ j` for the colouring `c` of the cells
  let D : (Fin N → Fin k) → Set (LowerFace (Fin k) k → I) := fun c =>
    {x | ∀ j, c (gridCell M (x (vertexFace hk j))) = j}
  have hDm : ∀ c, MeasurableSet (D c) := fun c => by
    have : D c = ⋂ j, (fun x : LowerFace (Fin k) k → I =>
        gridCell M (x (vertexFace hk j))) ⁻¹' {a | c a = j} := by
      ext x
      simp [D]
    rw [this]
    exact MeasurableSet.iInter fun j =>
      ((measurable_gridCell M).comp (measurable_pi_apply (vertexFace hk j)))
        (Set.toFinite {a | c a = j}).measurableSet
  have hbound : ∀ c, |∫ x, K x * P x * (D c).indicator 1 x| ≤ symmCutNorm K := by
    intro c
    have h := abs_integral_mul_prod_le_symmCutNorm hC
      (isSymmCutTest_symmTest (hk := hk) (γ := fun y => c (gridCell M y))
        ((measurable_of_countable c).comp (measurable_gridCell M)) hu)
    simp_rw [prod_symmTest, ← mul_assoc] at h
    simpa only [Set.indicator_apply, D, Set.mem_ofPred_eq, Pi.one_apply] using h
  let q : (LowerFace (Fin k) k → I) → ℝ := fun x =>
    (k : ℝ) ^ k / k ^ N * ∑ c, (D c).indicator 1 x
  have hcount : ∀ x, ∑ c, (D c).indicator (1 : (LowerFace (Fin k) k → I) → ℝ) x =
      Fintype.card {c : Fin N → Fin k // ∀ j, c (gridCell M (x (vertexFace hk j))) = j} := by
    intro x
    simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole, D, Set.mem_ofPred_eq,
      Fintype.card_subtype]
  have hq0 : ∀ x, 0 ≤ q x := fun x => by
    simp only [q, hcount]
    positivity
  have hq1 : ∀ x, q x ≤ k ^ k := by
    intro x
    have h : (Fintype.card {c : Fin N → Fin k //
        ∀ j, c (gridCell M (x (vertexFace hk j))) = j} : ℝ) ≤ k ^ N := by
      have := Fintype.card_subtype_le fun c : Fin N → Fin k =>
        ∀ j, c (gridCell M (x (vertexFace hk j))) = j
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
      exact_mod_cast this
    simp only [q, hcount]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  let Bad : Set (LowerFace (Fin k) k → I) :=
    {x | ¬ Function.Injective fun j => gridCell M (x (vertexFace hk j))}
  have hgood : ∀ x ∉ Bad, q x = 1 := by
    intro x hx
    have h := card_colourings_mul (N := N) (not_not.1 hx)
    have h' : (Fintype.card {c : Fin N → Fin k //
        ∀ j, c (gridCell M (x (vertexFace hk j))) = j} : ℝ) * k ^ k = k ^ N := by
      exact_mod_cast h
    simp only [q, hcount]
    rw [div_mul_eq_mul_div, mul_comm, h', div_self (by positivity)]
  have hBadm : MeasurableSet Bad := by
    have hm : Measurable fun (x : LowerFace (Fin k) k → I) (j : Fin k) =>
        gridCell M (x (vertexFace hk j)) :=
      Measurable.of_eval fun j => (measurable_gridCell M).comp (measurable_pi_apply _)
    exact hm (Set.toFinite {m : Fin k → Fin (M + 1) | ¬ Function.Injective m}).measurableSet
  have hKP : Measurable fun x => K x * P x := hK.mul hPm
  have hKPb : ∀ x, |K x * P x| ≤ C := fun x => by
    rw [abs_mul, abs_of_nonneg (hP0 x)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hP1 x)).trans (hC x)
  have hint : Integrable fun x => K x * P x :=
    Integrable.of_bound hKP.aestronglyMeasurable C (ae_of_all _ hKPb)
  have hintD : ∀ c, Integrable fun x => K x * P x * (D c).indicator 1 x := fun c => by
    refine (hint.indicator (hDm c)).congr (ae_of_all _ fun x => ?_)
    by_cases h : x ∈ D c <;> simp [h]
  have hKPq : ∀ x, K x * P x * q x =
      (k : ℝ) ^ k / k ^ N * ∑ c, K x * P x * (D c).indicator 1 x := fun x => by
    simp only [q]
    rw [← Finset.mul_sum]
    ring
  have hintq : Integrable fun x => K x * P x * q x := by
    simp_rw [hKPq]
    exact (integrable_finsetSum _ fun c _ => hintD c).const_mul _
  -- the main term
  have hmain : |∫ x, K x * P x * q x| ≤ k ^ k * symmCutNorm K := by
    simp_rw [hKPq]
    rw [integral_const_mul, integral_finsetSum _ fun c _ => hintD c, abs_mul,
      abs_of_nonneg (by positivity)]
    calc _ ≤ (k : ℝ) ^ k / k ^ N * ∑ _c : Fin N → Fin k, symmCutNorm K :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun c _ => hbound c)) (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          field_simp
  -- the points with two vertices in the same cell
  have hone : (1 : ℝ) ≤ k ^ k := one_le_pow₀ (by exact_mod_cast hk.le)
  have herr : |∫ x, K x * P x * (1 - q x)| ≤ C * k ^ k * volume.real Bad := by
    have hle : ∀ x, ‖K x * P x * (1 - q x)‖ ≤ Bad.indicator (fun _ => C * (k : ℝ) ^ k) x := by
      intro x
      by_cases hx : x ∈ Bad
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
        refine mul_le_mul (hKPb x) (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) hC0
        · linarith [hq1 x]
        · linarith [hq0 x]
      · rw [Set.indicator_of_notMem hx, hgood x hx]
        simp
    have h := norm_integral_le_of_norm_le ((integrable_const _).indicator hBadm)
      (ae_of_all volume hle)
    rwa [integral_indicator_const _ hBadm, smul_eq_mul, mul_comm, Real.norm_eq_abs] at h
  have hsplit : ∫ x, K x * P x =
      (∫ x, K x * P x * q x) + ∫ x, K x * P x * (1 - q x) := by
    have h' : Integrable fun x => K x * P x * (1 - q x) :=
      (hint.sub hintq).congr (ae_of_all _ fun x => by simp only [Pi.sub_apply]; ring)
    rw [← integral_add hintq h']
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add hmain (herr.trans ?_))
  exact mul_le_mul_of_nonneg_left (measureReal_not_injective_le hk hM) (by positivity)

/-- **Symmetric test functions are enough up to the constant `k ^ k`.** -/
theorem cutNorm_le_symmCutNorm {K : (LowerFace (Fin k) k → I) → ℝ} (hK : Measurable K) {C : ℝ}
    (hC : ∀ x, |K x| ≤ C) : cutNorm K ≤ k ^ k * symmCutNorm K := by
  have hnonneg : 0 ≤ (k : ℝ) ^ k * symmCutNorm K :=
    mul_nonneg (by positivity) (symmCutNorm_nonneg K)
  refine Real.iSup_le (fun ⟨u, hu⟩ => ?_) hnonneg
  by_cases hk : 1 < k
  · have hlim : Tendsto (fun M : ℕ => (k : ℝ) ^ k * symmCutNorm K +
        C * k ^ k * (2 * k ^ 2 / M)) atTop (𝓝 (k ^ k * symmCutNorm K)) := by
      simpa using ((tendsto_const_div_atTop_nhds_zero_nat (2 * (k : ℝ) ^ 2)).const_mul
        (C * (k : ℝ) ^ k)).const_add ((k : ℝ) ^ k * symmCutNorm K)
    exact ge_of_tendsto hlim (eventually_atTop.2
      ⟨1, fun M hM => abs_integral_mul_prod_le_grid hk hK hC hu hM⟩)
  · -- with at most one vertex every test function is symmetric
    have hsub : Subsingleton (Fin k) := Fin.subsingleton_iff_le_one.2 (not_lt.1 hk)
    have hs : IsSymmCutTest u := ⟨hu, fun i τ _ x => by
      rw [Subsingleton.elim τ 1]
      congr 1
      funext s
      exact congrArg x (Subtype.ext (Finset.map_refl (s := s.val)))⟩
    have hpow : (k : ℝ) ^ k = 1 := by
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · simp
      · simp
    rw [hpow, one_mul]
    exact abs_integral_mul_prod_le_symmCutNorm hC hs

/-- **Counting lemma for Zhao's norm**: `|t(F, U) - t(F, W)| ≤ k ^ k |F| ‖U - W‖`, with symmetric
test functions. -/
theorem Hypergraphon.abs_homDensity_sub_le_symmCutNorm {V : Type*} [Fintype V]
    (F : TauCeti.UniformHypergraph k V) (U W : Hypergraphon k) :
    |homDensity F U - homDensity F W| ≤
      F.edges.card * (k ^ k * symmCutNorm fun y => (U y : ℝ) - W y) := by
  refine (abs_homDensity_sub_le F U W).trans (mul_le_mul_of_nonneg_left
    (cutNorm_le_symmCutNorm (C := 1) ?_ fun y => ?_) (Nat.cast_nonneg _))
  · exact (measurable_subtypeVal.comp U.measurable).sub (measurable_subtypeVal.comp W.measurable)
  · exact abs_sub_le_iff.2
      ⟨by linarith [(U y).property.2, (W y).property.1],
        by linarith [(U y).property.1, (W y).property.2]⟩

end HypergraphLimits
