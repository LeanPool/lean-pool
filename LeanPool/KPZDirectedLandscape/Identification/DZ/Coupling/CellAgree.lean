/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Inputs
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.Patch

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Cells selected by the near-maximizers, and the branching event

The cell `m` (left end `a + m g`) is selected by `i` when some rational within `4 g` of its left end
is within `ε` of maximizing `H_i + V_i` (`CellSel`). On the event `A_i ∩ A_j ∩ D_{i,j} = ∅` of
Dauvergne–Zhang (arXiv:2412.13032, Proposition 3.11), with neighbourhoods of radius `≥ 5 g`, the
profiles `H_i`, `H_j` have the same increments on every cell selected by both
(`cellAgree_of_branch`).

`CellAgree` is a countable condition, hence measurable (`measurableSet_cellAgree`). Since it
contains the branching event, the outer-measure lower bound in `BranchingEstimateStatement`
gives the same lower bound for it: measurability of the branching event itself is not needed.
-/

public section

open MeasureTheory Set

namespace KPZIdentification.DZ.Coupling

/-- `i` selects the cell `m`. -/
@[expose] def CellSel {k : ℕ} (a g ε : ℝ) (H V : Fin k → C(ℝ, ℝ)) (i : Fin k) (m : ℕ) : Prop :=
  ∃ q : ℚ, |(q : ℝ) - (a + m * g)| < 4 * g ∧ (⨆ z : ℚ, H i z + V i z) - ε < H i q + V i q

/-- Profiles selecting a common cell have the same increments there (rational points). -/
@[expose] def CellAgree {k : ℕ} (a g ε : ℝ) (n : ℕ) (H V : Fin k → C(ℝ, ℝ)) (i j : Fin k) : Prop :=
  ∀ m < n, CellSel a g ε H V i m → CellSel a g ε H V j m →
    ∀ u v : ℚ, (u : ℝ) ∈ Icc (a + m * g) (a + (m + 1) * g) →
      (v : ℝ) ∈ Icc (a + m * g) (a + (m + 1) * g) → H j u - H j v = H i u - H i v

/-- The rational condition `CellAgree` extends to the whole cell. -/
theorem CellAgree.real {k : ℕ} {a g ε : ℝ} (hg : 0 < g) {n : ℕ} {H V : Fin k → C(ℝ, ℝ)}
    {i j : Fin k} (h : CellAgree a g ε n H V i j) {m : ℕ} (hm : m < n)
    (hi : CellSel a g ε H V i m) (hj : CellSel a g ε H V j m) :
    ∀ u ∈ Icc (a + m * g) (a + (m + 1) * g), ∀ v ∈ Icc (a + m * g) (a + (m + 1) * g),
      H j u - H j v = H i u - H i v := by
  set I := Icc (a + m * g) (a + (m + 1) * g)
  set φ : ℝ → ℝ := fun u => H j u - H i u
  have hφ : Continuous φ := (H j).continuous.sub (H i).continuous
  have hlt : a + m * g < a + (m + 1) * g := by linarith
  have hdense : I ⊆ closure (Ioo (a + m * g) (a + (m + 1) * g) ∩ range ((↑) : ℚ → ℝ)) := by
    have h1 := Rat.denseRange_cast (𝕜 := ℝ) |>.open_subset_closure_inter
      (isOpen_Ioo (a := a + m * g) (b := a + (m + 1) * g))
    have h2 := closure_mono h1
    rwa [closure_closure, closure_Ioo hlt.ne] at h2
  obtain ⟨q₀, hq₀⟩ := Rat.denseRange_cast.exists_mem_open
    (isOpen_Ioo (a := a + m * g) (b := a + (m + 1) * g)) (nonempty_Ioo.mpr hlt)
  have hcl : IsClosed {u : ℝ | φ u = φ q₀} := isClosed_eq hφ continuous_const
  have hsub : Ioo (a + m * g) (a + (m + 1) * g) ∩ range ((↑) : ℚ → ℝ) ⊆ {u | φ u = φ q₀} := by
    rintro _ ⟨hu, u, rfl⟩
    have := h m hm hi hj u q₀ (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hq₀)
    simp only [φ, mem_ofPred_eq]
    linarith
  have hall : ∀ u ∈ I, φ u = φ q₀ := fun u hu => hcl.closure_subset_iff.mpr hsub (hdense hu)
  intro u hu v hv
  have h1 := hall u hu
  have h2 := hall v hv
  simp only [φ] at h1 h2
  linarith

/-- A function locally constant at every point of an interval is constant there. -/
private theorem const_of_locally_const {φ : ℝ → ℝ} {p q : ℝ}
    (h : ∀ x ∈ Icc p q, ∃ δ > 0, ∀ z ∈ Ioo (x - δ) (x + δ), φ x = φ z) :
    ∀ u ∈ Icc p q, ∀ v ∈ Icc p q, φ u = φ v := by
  intro u hu v hv
  have hd : ∀ x ∈ Icc p q, HasDerivWithinAt φ 0 (Icc p q) x := by
    intro x hx
    obtain ⟨δ, hδ, hloc⟩ := h x hx
    refine (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const x (φ x)) ?_).hasDerivWithinAt
    filter_upwards [Ioo_mem_nhds (by linarith : x - δ < x) (by linarith : x < x + δ)] with z hz
    exact (hloc z hz).symm
  have hb := (convex_Icc p q).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun x _ => by simp) hv hu
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hb
  exact hb

open KPZDirectedLandscape in
/-- **The branching event gives agreement on common cells.** -/
theorem cellAgree_of_branch {k : ℕ} {a g ε : ℝ} (hg : 0 < g) {n : ℕ} {H V : Fin k → C(ℝ, ℝ)}
    {i j : Fin k} {M : Field} {t : ℝ} (ht : t < 1) {yi yj r : ℝ}
    (hVi : ∀ z, V i z = fieldAt M t 1 ht z yi) (hVj : ∀ z, V j z = fieldAt M t 1 ht z yj)
    (hε : Real.log r ^ 10 * r ^ ((1 : ℝ) / 3) = ε)
    (hw : Real.log r ^ 10 * r ^ ((2 : ℝ) / 3) = 8 * g)
    (hB : branchA (H i) M ht yi r ∩ branchA (H j) M ht yj r ∩ branchD (H i) (H j) r = ∅) :
    CellAgree a g ε n H V i j := by
  intro m _ hi hj u v hu hv
  have hA : ∀ {l : Fin k} {yl : ℝ}, (∀ z, V l z = fieldAt M t 1 ht z yl) → CellSel a g ε H V l m →
      ∀ x ∈ Icc (a + m * g) (a + (m + 1) * g), x ∈ branchA (H l) M ht yl r := by
    rintro l yl hVl ⟨q, hq, hmax⟩ x hx
    unfold branchA
    rw [hw, hε, Metric.mem_thickening_iff]
    refine ⟨q, ?_, ?_⟩
    · rw [iSup_rat_eq (φ := fun z => H l z + V l z) ((H l).continuous.add (V l).continuous)] at hmax
      simp only [hVl] at hmax
      exact hmax
    · rw [Real.dist_eq]
      have h1 : |x - q| ≤ |x - (a + m * g)| + |(a + m * g) - q| := abs_sub_le _ _ _
      have h2 : |x - (a + m * g)| ≤ g := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      rw [abs_sub_comm (a + m * g)] at h1
      linarith
  have hconst : ∀ x ∈ Icc (a + m * g) (a + (m + 1) * g),
      ∃ δ > 0, ∀ z ∈ Ioo (x - δ) (x + δ), H i x - H j x = H i z - H j z := by
    intro x hx
    have hnot : x ∉ branchD (H i) (H j) r := fun hD =>
      (eq_empty_iff_forall_notMem.mp hB x) ⟨⟨hA hVi hi x hx, hA hVj hj x hx⟩, hD⟩
    by_contra hc
    refine hnot (Metric.self_subset_thickening (by rw [hw]; positivity) _ fun δ hδ => ?_)
    by_contra hc'
    exact hc ⟨δ, hδ, fun z hz => by_contra fun hne => hc' ⟨z, hz, hne⟩⟩
  have := const_of_locally_const (φ := fun x => H i x - H j x) hconst u hu v hv
  linarith

theorem measurableSet_cellSel {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (a g ε : ℝ)
    {H V : Ω → Fin k → C(ℝ, ℝ)} (hH : ∀ i, Measurable fun ω => H ω i)
    (hV : ∀ i, Measurable fun ω => V ω i) (i : Fin k) (m : ℕ) :
    MeasurableSet {ω | CellSel a g ε (H ω) (V ω) i m} := by
  have hu : ∀ z : ℝ, Measurable fun ω => H ω i z + V ω i z := fun z =>
    ((continuous_eval_const z).measurable.comp (hH i)).add
      ((continuous_eval_const z).measurable.comp (hV i))
  simp only [CellSel, ofPred_exists]
  refine MeasurableSet.iUnion fun q => ?_
  simp only [ofPred_and]
  exact (MeasurableSet.const _).inter
    (measurableSet_lt ((Measurable.iSup fun z : ℚ => hu z).sub_const ε) (hu q))

theorem measurableSet_cellAgree {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (a g ε : ℝ) (n : ℕ)
    {H V : Ω → Fin k → C(ℝ, ℝ)} (hH : ∀ i, Measurable fun ω => H ω i)
    (hV : ∀ i, Measurable fun ω => V ω i) (i j : Fin k) :
    MeasurableSet {ω | CellAgree a g ε n (H ω) (V ω) i j} := by
  have he : ∀ (l : Fin k) (z : ℝ), Measurable fun ω => H ω l z := fun l z =>
    (continuous_eval_const z).measurable.comp (hH l)
  simp only [CellAgree, ofPred_forall]
  refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => ?_
  have himp : ∀ {P Q : Ω → Prop}, MeasurableSet {ω | P ω} → MeasurableSet {ω | Q ω} →
      MeasurableSet {ω | P ω → Q ω} := fun hP hQ => by
    have e : ∀ {P Q : Ω → Prop}, {ω | P ω → Q ω} = {ω | P ω}ᶜ ∪ {ω | Q ω} := by
      intro P Q; ext ω; simp [imp_iff_not_or]
    rw [e]; exact hP.compl.union hQ
  refine himp (measurableSet_cellSel a g ε hH hV i m)
    (himp (measurableSet_cellSel a g ε hH hV j m) ?_)
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun ((he j u).sub (he j v)) ((he i u).sub (he i v))

end KPZIdentification.DZ.Coupling

end
