/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Sets.Opens
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# Inward shifts of a bounded Lipschitz domain

A bounded open set `Ω ⊆ ℝⁿ` with Lipschitz boundary has a finite open cover of its closure by
one interior patch (compactly contained in `Ω`, zero shift) and finitely many boundary patches,
each with an inward shift of Euclidean length at least one, and a common `h₀ > 0` such that the
closed Euclidean ball of radius `h ≤ h₀` about `x + h b` lies in `Ω` for every `x` of the closure
in the patch (`exists_inward_shifts`).

At a frontier point the chart cylinder of half the size is the patch and `(2 + 2L) e` the shift,
where `e` is the chart normal and `L` the Lipschitz constant of the chart function; the factor `2`
in front of `L` absorbs the bound `len (w - (w · e) e) ≤ 2 len w` for the projection onto `e^⊥`.
The part of the closure outside finitely many boundary patches is a compact subset of `Ω`, and a
thickening of it is the interior patch.
-/

public section

open MeasureTheory Filter Topology
open scoped NNReal ContDiff

namespace PLaplace

section X6Helpers

variable {n : ℕ}

/-- `dot` is the inner product of `EuclideanSpace`. -/
theorem X6_dot_eq_inner (z w : Fin n → ℝ) :
    dot z w = inner ℝ (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 w) := by
  rw [PiLp.inner_apply]
  unfold dot
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.toLp_apply, PiLp.toLp_apply, Real.inner_apply]

theorem X6_len_sub_le (z w : Fin n → ℝ) : len (z - w) ≤ len z + len w := by
  simp only [PLaplace.len_eq_euclideanNorm, WithLp.toLp_sub]
  exact norm_sub_le _ _

theorem X6_len_smul (c : ℝ) (z : Fin n → ℝ) : len (c • z) = |c| * len z := by
  simp only [PLaplace.len_eq_euclideanNorm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

/-- Cauchy–Schwarz for `dot` and `len`. -/
theorem X6_abs_dot_le (z w : Fin n → ℝ) : |dot z w| ≤ len z * len w := by
  rw [X6_dot_eq_inner, PLaplace.len_eq_euclideanNorm, PLaplace.len_eq_euclideanNorm]
  exact abs_real_inner_le_norm _ _

theorem X6_continuous_dot_left (e : Fin n → ℝ) : Continuous fun z : Fin n → ℝ => dot z e := by
  unfold dot
  fun_prop

theorem X6_dot_add (z w e : Fin n → ℝ) : dot (z + w) e = dot z e + dot w e := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem X6_dot_sub (z w e : Fin n → ℝ) : dot (z - w) e = dot z e - dot w e := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem X6_dot_smul (c : ℝ) (z e : Fin n → ℝ) : dot (c • z) e = c * dot z e := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem X6_dot_zero (e : Fin n → ℝ) : dot (0 : Fin n → ℝ) e = 0 := by
  simp [dot]

theorem X6_dot_self_of_len_eq_one {e : Fin n → ℝ} (he : len e = 1) : dot e e = 1 :=
  Real.sqrt_eq_one.1 he

/-- The projection onto `e^⊥` lands in `e^⊥`. -/
theorem X6_dot_proj {e : Fin n → ℝ} (he : len e = 1) (w : Fin n → ℝ) :
    dot (w - dot w e • e) e = 0 := by
  rw [X6_dot_sub, X6_dot_smul, X6_dot_self_of_len_eq_one he, mul_one, sub_self]

/-- A crude bound for the projection onto `e^⊥`. -/
theorem X6_len_proj_le {e : Fin n → ℝ} (he : len e = 1) (w : Fin n → ℝ) :
    len (w - dot w e • e) ≤ 2 * len w := by
  have hcs := X6_abs_dot_le w e
  rw [he, mul_one] at hcs
  calc len (w - dot w e • e) ≤ len w + len (dot w e • e) := X6_len_sub_le _ _
    _ = len w + |dot w e| := by rw [X6_len_smul, he, mul_one]
    _ ≤ 2 * len w := by linarith

theorem X6_proj_add (e u u' : Fin n → ℝ) :
    (u + u') - dot (u + u') e • e = (u - dot u e • e) + (u' - dot u' e • e) := by
  rw [X6_dot_add, add_smul]
  abel

theorem X6_proj_smul_self {e : Fin n → ℝ} (he : len e = 1) (k : ℝ) :
    k • e - dot (k • e) e • e = 0 := by
  rw [X6_dot_smul, X6_dot_self_of_len_eq_one he, mul_one, sub_self]

/-- A finite family of positive reals has a positive lower bound. -/
theorem X6_exists_pos_le {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ f i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩

/-- One boundary patch: an open neighbourhood `U` of a frontier point, a shift `v` of length at
least one, and a margin `r > 0` such that the closed ball of radius `h ≤ r` about `x + h v` lies in
`Ω` for every `x ∈ closure Ω ∩ U`. -/
theorem X6_local_patch {Ω : Set (Fin n → ℝ)} (hΩ : IsLipschitzDomain Ω) {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ frontier Ω) :
    ∃ U : Set (Fin n → ℝ), IsOpen U ∧ x₀ ∈ U ∧ ∃ v : Fin n → ℝ, 1 ≤ len v ∧ ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ closure Ω ∩ U, ∀ h : ℝ, 0 < h → h ≤ r → {y | len (y - (x + h • v)) ≤ h} ⊆ Ω := by
  obtain ⟨e, he, a, β, L, ha, hβ, hL, γ, -, hγL, hchar⟩ := hΩ x₀ hx₀
  have hee : dot e e = 1 := X6_dot_self_of_len_eq_one he
  -- the projection onto `e^⊥`
  obtain ⟨P, hP⟩ : ∃ P : (Fin n → ℝ) → (Fin n → ℝ), ∀ w, P w = w - dot w e • e :=
    ⟨_, fun _ => rfl⟩
  have hPe : ∀ w, dot (P w) e = 0 := fun w => by rw [hP]; exact X6_dot_proj he w
  have hPlen : ∀ w, len (P w) ≤ 2 * len w := fun w => by rw [hP]; exact X6_len_proj_le he w
  have hPadd : ∀ u u', P (u + u') = P u + P u' := fun u u' => by
    rw [hP, hP, hP]; exact X6_proj_add e u u'
  have hPe0 : ∀ k : ℝ, P (k • e) = 0 := fun k => by rw [hP]; exact X6_proj_smul_self he k
  have hPsub : ∀ u u', P u - P u' = P (u - u') := fun u u' => by
    have := hPadd (u - u') u'
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  have hrec : ∀ w, P w + dot w e • e = w := fun w => by rw [hP]; exact sub_add_cancel _ _
  have hcontP : Continuous P := by
    have : P = fun w => w - dot w e • e := funext hP
    rw [this]
    exact continuous_id.sub ((X6_continuous_dot_left e).smul continuous_const)
  have hdw : ∀ w, |dot w e| ≤ len w := fun w => by
    have := X6_abs_dot_le w e
    rwa [he, mul_one] at this
  -- the graph function in the chart, as a function on the ambient space
  have hφ_bound : ∀ z z' : Fin n → ℝ,
      |γ (P (z - x₀)) - γ (P (z' - x₀))| ≤ 2 * L * len (z - z') := by
    intro z z'
    have h1 := hγL (P (z - x₀)) (P (z' - x₀)) (hPe _) (hPe _)
    rw [hPsub, sub_sub_sub_cancel_right] at h1
    calc |γ (P (z - x₀)) - γ (P (z' - x₀))| ≤ L * len (P (z - z')) := h1
      _ ≤ L * (2 * len (z - z')) := mul_le_mul_of_nonneg_left (hPlen _) hL
      _ = 2 * L * len (z - z') := by ring
  have hφ : Continuous fun z => γ (P (z - x₀)) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have hlim : Tendsto (fun z => 2 * L * len (z - x)) (𝓝 x) (𝓝 0) := by
      have h1 : Continuous fun z : Fin n → ℝ => 2 * L * len (z - x) :=
        continuous_const.mul (PLaplace.continuous_len.comp' (continuous_id.sub continuous_const))
      have h2 := h1.tendsto x
      rwa [sub_self, PLaplace.len_zero, mul_zero] at h2
    exact tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _)
        (fun z => by rw [Real.norm_eq_abs]; exact hφ_bound z x) hlim)
  have hd : Continuous fun z => dot (z - x₀) e :=
    (X6_continuous_dot_left e).comp' (continuous_id.sub continuous_const)
  have hlP : Continuous fun z => len (P (z - x₀)) :=
    PLaplace.continuous_len.comp' (hcontP.comp' (continuous_id.sub continuous_const))
  -- membership in `Ω` inside the chart cylinder
  have hmem : ∀ z, len (P (z - x₀)) < a → |dot (z - x₀) e| < β →
      (z ∈ Ω ↔ γ (P (z - x₀)) < dot (z - x₀) e) := by
    intro z hz1 hz2
    have key := hchar (P (z - x₀)) (dot (z - x₀) e) (hPe _) hz1 hz2
    have hz : x₀ + P (z - x₀) + dot (z - x₀) e • e = z := by
      rw [add_assoc, hrec]; abel
    rwa [hz] at key
  -- points of the closure in the cylinder lie on or above the graph
  have hclos : ∀ x ∈ closure Ω, len (P (x - x₀)) < a → |dot (x - x₀) e| < β →
      γ (P (x - x₀)) ≤ dot (x - x₀) e := by
    intro x hxcl hx1 hx2
    set C : Set (Fin n → ℝ) := {z | len (P (z - x₀)) < a ∧ |dot (z - x₀) e| < β}
    have hCo : IsOpen C :=
      (isOpen_lt hlP continuous_const).inter (isOpen_lt (continuous_abs.comp' hd) continuous_const)
    have hF : IsClosed {z | γ (P (z - x₀)) ≤ dot (z - x₀) e} := isClosed_le hφ hd
    have hsub : C ∩ Ω ⊆ {z | γ (P (z - x₀)) ≤ dot (z - x₀) e} := by
      rintro z ⟨⟨hz1, hz2⟩, hzΩ⟩
      exact ((hmem z hz1 hz2).1 hzΩ).le
    exact closure_minimal hsub hF (hCo.inter_closure ⟨⟨hx1, hx2⟩, hxcl⟩)
  -- the patch, the shift and the margin
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 + 2 * L := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  refine ⟨{z | len (P (z - x₀)) < a / 2 ∧ |dot (z - x₀) e| < β / 2},
    (isOpen_lt hlP continuous_const).inter (isOpen_lt (continuous_abs.comp' hd) continuous_const),
    ?_, c • e, ?_, min (a / 4) (β / (2 * (c + 1))), lt_min (by positivity) (by positivity), ?_⟩
  · have h0 : P (x₀ - x₀) = 0 := by
      rw [sub_self]
      simpa using hPe0 0
    refine ⟨?_, ?_⟩
    · rw [h0, PLaplace.len_zero]; positivity
    · rw [sub_self, X6_dot_zero, abs_zero]; positivity
  · rw [X6_len_smul, he, mul_one, abs_of_nonneg hc0, hc]
    linarith
  rintro x ⟨hxcl, hx1, hx2⟩ h hh hhr y hy
  have hw : len (y - (x + h • c • e)) ≤ h := hy
  have hha : h ≤ a / 4 := hhr.trans (min_le_left _ _)
  have hhβ : h * (2 * (c + 1)) ≤ β :=
    (le_div_iff₀ (by positivity)).1 (hhr.trans (min_le_right _ _))
  have hhc : h * c = 2 * h + 2 * (h * L) := by rw [hc]; ring
  have hhL : 0 ≤ h * L := mul_nonneg hh.le hL
  set w := y - (x + h • c • e) with hwdef
  have hyx : y - x₀ = (x - x₀) + (w + (h * c) • e) := by
    rw [hwdef, mul_smul]; abel
  have hY : P (y - x₀) = P (x - x₀) + P w := by
    rw [hyx, hPadd, hPadd, hPe0, add_zero]
  have hT : dot (y - x₀) e = dot (x - x₀) e + (dot w e + h * c) := by
    rw [hyx, X6_dot_add, X6_dot_add, X6_dot_smul, hee, mul_one]
  have hPw : len (P w) ≤ 2 * h := (hPlen w).trans (by linarith)
  have hdwh := abs_le.1 ((hdw w).trans hw)
  have hT0 := abs_lt.1 hx2
  -- the shifted point is in the chart cylinder
  have hy1 : len (P (y - x₀)) < a := by
    rw [hY]
    have := PLaplace.len_add_le (P (x - x₀)) (P w)
    linarith
  have hy2 : |dot (y - x₀) e| < β := by
    have hhβ' : 2 * (h * c) + 2 * h ≤ β := by
      linarith [hhβ, show h * (2 * (c + 1)) = 2 * (h * c) + 2 * h by ring]
    rw [hT]
    refine abs_lt.2 ⟨?_, ?_⟩ <;> linarith
  -- and strictly above the graph
  have hgraph : γ (P (y - x₀)) < dot (y - x₀) e := by
    have h1 := hγL (P (y - x₀)) (P (x - x₀)) (hPe _) (hPe _)
    rw [hY, add_sub_cancel_left] at h1
    have h2 : L * len (P w) ≤ L * (2 * h) := mul_le_mul_of_nonneg_left hPw hL
    have h3 := hclos x hxcl (by linarith) (by linarith)
    have h4 := (abs_le.1 h1).2
    rw [hT, hY]
    linarith
  exact (hmem y hy1 hy2).2 hgraph

end X6Helpers

/-- A bounded Lipschitz open set has a finite open cover of its closure by one interior patch
`V 0` (compactly contained, zero shift) and boundary patches `V j` with shifts `b j` of length at
least one, and a common `h₀ > 0` such that for `x ∈ closure Ω ∩ V j` and `0 < h ≤ h₀` the closed
ball of radius `h` about `x + h b j` lies in `Ω`. -/
theorem exists_inward_shifts {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) :
    ∃ (m : ℕ) (V : Fin (m + 1) → TopologicalSpace.Opens (Fin n → ℝ))
      (b : Fin (m + 1) → (Fin n → ℝ)) (h₀ : ℝ),
      0 < h₀ ∧ IsCompact (closure (V 0 : Set (Fin n → ℝ))) ∧
      closure (V 0 : Set (Fin n → ℝ)) ⊆ Ω ∧ b 0 = 0 ∧
      closure (Ω : Set (Fin n → ℝ)) ⊆ ⋃ j, (V j : Set (Fin n → ℝ)) ∧
      (∀ j, j ≠ 0 → 1 ≤ len (b j)) ∧
      ∀ j x, x ∈ closure (Ω : Set (Fin n → ℝ)) ∩ (V j : Set (Fin n → ℝ)) →
        ∀ h : ℝ, 0 < h → h ≤ h₀ →
          {y | len (y - (x + h • b j)) ≤ h} ⊆ (Ω : Set (Fin n → ℝ)) := by
  classical
  have hΩo : IsOpen (Ω : Set (Fin n → ℝ)) := Ω.isOpen
  have hcl : IsCompact (closure (Ω : Set (Fin n → ℝ))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hfr : IsCompact (frontier (Ω : Set (Fin n → ℝ))) :=
    hcl.of_isClosed_subset isClosed_frontier frontier_subset_closure
  -- boundary patches and a finite subcover of the frontier
  choose U hUo hxU v hv r hr hmain using
    fun x : frontier (Ω : Set (Fin n → ℝ)) => X6_local_patch hΩ x.2
  obtain ⟨t, ht⟩ := hfr.elim_finite_subcover U hUo
    (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxU _⟩)
  -- the compact rest of the closure and the interior patch
  set K : Set (Fin n → ℝ) := closure (Ω : Set (Fin n → ℝ)) \ ⋃ i ∈ t, U i
  have hKc : IsCompact K := hcl.diff (isOpen_biUnion fun i _ => hUo i)
  have hKΩ : K ⊆ Ω := by
    rintro x ⟨hxcl, hxU'⟩
    by_contra hxΩ
    exact hxU' (ht (show x ∈ closure (Ω : Set (Fin n → ℝ)) \ interior (Ω : Set (Fin n → ℝ)) from
      ⟨hxcl, fun hint => hxΩ (interior_subset hint)⟩))
  obtain ⟨δ, hδ, hδK⟩ := hKc.exists_cthickening_subset_open hΩo hKΩ
  -- reindexing
  set m := t.card
  let idx : Fin m → frontier (Ω : Set (Fin n → ℝ)) := fun j => (t.equivFin.symm j).1
  obtain ⟨c, hc, hcr⟩ := X6_exists_pos_le (fun j : Fin m => r (idx j)) (fun j => hr _)
  let V0 : TopologicalSpace.Opens (Fin n → ℝ) :=
    ⟨Metric.thickening (δ / 2) K, Metric.isOpen_thickening⟩
  let V : Fin (m + 1) → TopologicalSpace.Opens (Fin n → ℝ) :=
    Fin.cons V0 (fun j => ⟨U (idx j), hUo _⟩)
  let b : Fin (m + 1) → (Fin n → ℝ) := Fin.cons 0 (fun j => v (idx j))
  have hV0 : (V 0 : Set (Fin n → ℝ)) = Metric.thickening (δ / 2) K := by simp [V, V0]
  have hVs : ∀ j : Fin m, (V j.succ : Set (Fin n → ℝ)) = U (idx j) := by intro j; simp [V]
  have hb0 : b 0 = 0 := by simp [b]
  have hbs : ∀ j : Fin m, b j.succ = v (idx j) := by intro j; simp [b]
  refine ⟨m, V, b, min (δ / 2) c, lt_min (half_pos hδ) hc, ?_, ?_, hb0, ?_, ?_, ?_⟩
  · rw [hV0]
    exact (hKc.cthickening (r := δ / 2)).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening _ _)
  · rw [hV0]
    exact (Metric.closure_thickening_subset_cthickening _ _).trans
      ((Metric.cthickening_mono (by linarith) _).trans hδK)
  · intro x hx
    by_cases hxu : x ∈ ⋃ i ∈ t, U i
    · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 hxu
      have hidx : idx (t.equivFin ⟨i, hi⟩) = i := by simp [idx]
      refine Set.mem_iUnion.2 ⟨(t.equivFin ⟨i, hi⟩).succ, ?_⟩
      rw [hVs, hidx]
      exact hxi
    · refine Set.mem_iUnion.2 ⟨0, ?_⟩
      rw [hV0]
      exact Metric.self_subset_thickening (half_pos hδ) _ ((Set.mem_sdiff x).2 ⟨hx, hxu⟩)
  · intro j hj
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj
    rw [hbs]
    exact hv _
  · intro j
    induction j using Fin.cases with
    | zero =>
      rintro x ⟨-, hxV⟩ h - hh0 y hy
      rw [hV0] at hxV
      have hy' : len (y - x) ≤ h := by
        simpa only [Set.mem_ofPred_eq, hb0, smul_zero, add_zero] using hy
      obtain ⟨z, hzK, hxz⟩ := Metric.mem_thickening_iff.1 hxV
      have hyx : dist y x ≤ h := by
        rw [dist_eq_norm]
        exact (PLaplace.norm_le_len _).trans hy'
      have hh0' : h ≤ δ / 2 := hh0.trans (min_le_left _ _)
      apply hδK
      apply Metric.thickening_subset_cthickening
      exact Metric.mem_thickening_iff.2 ⟨z, hzK, by linarith [dist_triangle y x z]⟩
    | succ j' =>
      rintro x ⟨hxcl, hxV⟩ h hh hh0
      rw [hVs] at hxV
      rw [hbs]
      exact hmain (idx j') x ⟨hxcl, hxV⟩ h hh (hh0.trans ((min_le_right _ _).trans (hcr j')))

end PLaplace

end
