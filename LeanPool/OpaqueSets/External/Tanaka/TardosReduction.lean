/-
Copyright (c) 2026 Toru Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toru Tanaka, The-Anh Vu-Le
-/

/-
Modified from Toru Tanaka's MIT-licensed planar-opaque-set-bounds,
commit e8b63244eae652bdfc34d297c5c00a1f73c2118e.
The original copyright and permission notice follows.

MIT License

Copyright (c) 2026 Toru Tanaka

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module


public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.Convex.Basic
public import LeanPool.OpaqueSets.External.Tanaka.Defs

/-!
# Tardos Straight-Barrier Reduction (Kawamura–Moriyama–Otachi–Pach Lemma 4)

Every rectifiable barrier `B` of finite Euclidean length `L` can be approximated arbitrarily
closely by a finite list of line segments `F` that is `η`-almost opaque for `K`:
* `totalLen F ≤ (1 + ε) * L`
* `AlmostOpaque K F η`
* If `B` lies inside a convex set `S ⊆ closedBall 0 R`, then every point of every segment in `F`
  lies within Euclidean distance `2 * ε * R` of `S`.
-/


@[expose] public section

namespace PlanarOpaqueSets

open MeasureTheory Set Finset
open scoped ENNReal RealInnerProductSpace

/-! ## Discrete intermediate value property for polygonal chains -/

private lemma mem_polygonal_Icc_of_le {N : ℕ} (y : ℕ → ℝ) {i j : ℕ}
    (hij : i < j) (hj : j ≤ N) {t : ℝ} (hlo : y i ≤ t) (hhi : t ≤ y j) :
    ∃ k < N, t ∈ Set.Icc (min (y k) (y (k + 1))) (max (y k) (y (k + 1))) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
  induction d generalizing i with
  | zero =>
    have hji : j = i + 1 := by omega
    rw [hji] at hhi
    refine ⟨i, by omega, ?_, ?_⟩
    · exact (min_le_left _ _).trans hlo
    · exact hhi.trans (le_max_right _ _)
  | succ d ih =>
    by_cases hmid : t ≤ y (i + 1)
    · refine ⟨i, by omega, ?_, ?_⟩
      · exact (min_le_left _ _).trans hlo
      · exact hmid.trans (le_max_right _ _)
    · push Not at hmid
      exact ih (by omega) hmid.le (by omega)

private lemma mem_polygonal_Icc_of_gt {N : ℕ} (y : ℕ → ℝ) {i j : ℕ}
    (hji : j < i) (hi : i ≤ N) {t : ℝ} (hlo : y i ≤ t) (hhi : t ≤ y j) :
    ∃ k < N, t ∈ Set.Icc (min (y k) (y (k + 1))) (max (y k) (y (k + 1))) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hji
  induction d generalizing j with
  | zero =>
    have hij : i = j + 1 := by omega
    rw [hij] at hlo
    refine ⟨j, by omega, ?_, ?_⟩
    · exact (min_le_right _ _).trans hlo
    · exact hhi.trans (le_max_left _ _)
  | succ d ih =>
    by_cases hmid : y (j + 1) ≤ t
    · refine ⟨j, by omega, ?_, ?_⟩
      · exact (min_le_right _ _).trans hmid
      · exact hhi.trans (le_max_left _ _)
    · push Not at hmid
      exact ih (by omega) hmid.le (by omega)

private lemma mem_polygonal_Icc {N : ℕ} (hN : 1 ≤ N) (y : ℕ → ℝ) {i j : ℕ}
    (hi : i ≤ N) (hj : j ≤ N) {t : ℝ} (hlo : y i ≤ t) (hhi : t ≤ y j) :
    ∃ k < N, t ∈ Set.Icc (min (y k) (y (k + 1))) (max (y k) (y (k + 1))) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact mem_polygonal_Icc_of_le y hij hj hlo hhi
  · have hEq : t = y i := le_antisymm hhi hlo
    rw [hEq]
    by_cases hilt : i < N
    · exact ⟨i, hilt, min_le_left _ _, le_max_left _ _⟩
    · have hiN : i = N := by omega
      rw [hiN]
      refine ⟨N - 1, by omega, ?_, ?_⟩
      · have h1 : N - 1 + 1 = N := by omega
        rw [h1]; exact min_le_right _ _
      · have h1 : N - 1 + 1 = N := by omega
        rw [h1]; exact le_max_right _ _
  · exact mem_polygonal_Icc_of_gt y hji hi hlo hhi

/-! ## Polygonal chains and range-flatten length helpers -/

private lemma totalLen_map_range (g : ℕ → Seg) (m : ℕ) :
    totalLen ((List.range m).map g) = ∑ k ∈ Finset.range m, (g k).len := by
  induction m with
  | zero => simp [totalLen]
  | succ k ih =>
    rw [List.range_succ, List.map_append, totalLen_append, Finset.sum_range_succ, ih]
    simp [totalLen]

private lemma totalLen_flatten_map_range (Fn : ℕ → List Seg) (M : ℕ) :
    totalLen (((List.range M).map Fn).flatten) = ∑ n ∈ Finset.range M, totalLen (Fn n) := by
  induction M with
  | zero => simp [totalLen]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, totalLen_append,
      Finset.sum_range_succ, ih]
    simp [totalLen]

/-- Build the polygonal chain of `N` segments along `f (k / N)` for `k = 0, ..., N - 1`. -/
private noncomputable def polyChain (f : ℝ → E2) (N : ℕ) : List Seg :=
  (List.range N).map fun k : ℕ =>
    ⟨f ((k : ℝ) / (N : ℝ)), f (((k + 1 : ℕ) : ℝ) / (N : ℝ))⟩

private lemma totalLen_polyChain (f : ℝ → E2) (N : ℕ) :
    totalLen (polyChain f N) =
      ∑ k ∈ Finset.range N, dist (f ((k : ℝ) / (N : ℝ))) (f (((k + 1 : ℕ) : ℝ) / (N : ℝ))) := by
  simpa [polyChain, Seg.len] using
    totalLen_map_range (fun k : ℕ => ⟨f ((k : ℝ) / (N : ℝ)), f (((k + 1 : ℕ) : ℝ) / (N : ℝ))⟩) N

private lemma mem_unionProj_polyChain {f : ℝ → E2} {N : ℕ} {α t : ℝ} {k : ℕ}
    (hk : k < N)
    (ht : t ∈ Set.Icc
      (min (proj α (f ((k : ℝ) / (N : ℝ)))) (proj α (f (((k + 1 : ℕ) : ℝ) / (N : ℝ)))))
      (max (proj α (f ((k : ℝ) / (N : ℝ)))) (proj α (f (((k + 1 : ℕ) : ℝ) / (N : ℝ)))))) :
    t ∈ unionProj (polyChain f N) α := by
  unfold unionProj
  rw [Set.mem_iUnion₂]
  refine ⟨⟨f ((k : ℝ) / (N : ℝ)), f (((k + 1 : ℕ) : ℝ) / (N : ℝ))⟩, ?_, ht⟩
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩

/-! ## Single-curve Tardos straight-barrier approximation -/

/-- Non-collinear triple gives a strictly positive uniform margin `r > 0` around the centroid. -/
private lemma exists_pos_margin_of_noncollinear {p₀ p₁ p₂ : E2}
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    ∃ r > 0, ∀ α : ℝ,
      proj α ((1 / 3 : ℝ) • (p₀ + p₁ + p₂)) + r ≤
        max (proj α p₀) (max (proj α p₁) (proj α p₂)) := by
  set c : E2 := (1 / 3 : ℝ) • (p₀ + p₁ + p₂)
  set v₀ := p₀ - c
  set v₁ := p₁ - c
  set v₂ := p₂ - c
  have hsum : v₀ + v₁ + v₂ = 0 := by
    ext i
    simp only [v₀, v₁, v₂, c, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply]
    ring
  let φ : ℝ → ℝ := fun α => max (proj α v₀) (max (proj α v₁) (proj α v₂))
  have hφ_cont : Continuous φ := by
    have hc0 : Continuous (fun α => proj α v₀) := by unfold proj; fun_prop
    have hc1 : Continuous (fun α => proj α v₁) := by unfold proj; fun_prop
    have hc2 : Continuous (fun α => proj α v₂) := by unfold proj; fun_prop
    exact hc0.max (hc1.max hc2)
  have hφ_pos : ∀ α : ℝ, 0 < φ α := by
    intro α
    by_contra hle
    push Not at hle
    have h0 : proj α v₀ ≤ 0 := (le_max_left _ _).trans hle
    have h1 : proj α v₁ ≤ 0 := ((le_max_left _ _).trans (le_max_right _ _)).trans hle
    have h2 : proj α v₂ ≤ 0 := ((le_max_right _ _).trans (le_max_right _ _)).trans hle
    have hsum_proj : proj α v₀ + proj α v₁ + proj α v₂ = 0 := by
      rw [← proj_add, ← proj_add, hsum]
      simp [proj]
    have hz0 : proj α v₀ = 0 := by linarith
    have hz1 : proj α v₁ = 0 := by linarith
    have hz2 : proj α v₂ = 0 := by linarith
    have heq1 : (p₁ 0 - p₀ 0) * Real.cos α + (p₁ 1 - p₀ 1) * Real.sin α = 0 := by
      have : proj α (p₁ - p₀) = proj α v₁ - proj α v₀ := by
        have h : p₁ - p₀ = v₁ - v₀ := by dsimp [v₁, v₀]; abel
        rw [h, proj_sub]
      rw [hz1, hz0, sub_self] at this
      simpa [proj, PiLp.sub_apply] using this
    have heq2 : (p₂ 0 - p₀ 0) * Real.cos α + (p₂ 1 - p₀ 1) * Real.sin α = 0 := by
      have : proj α (p₂ - p₀) = proj α v₂ - proj α v₀ := by
        have h : p₂ - p₀ = v₂ - v₀ := by dsimp [v₂, v₀]; abel
        rw [h, proj_sub]
      rw [hz2, hz0, sub_self] at this
      simpa [proj, PiLp.sub_apply] using this
    have hc0 : ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)) * Real.cos α = 0 :=
      by
      linear_combination (p₂ 1 - p₀ 1) * heq1 - (p₁ 1 - p₀ 1) * heq2
    have hs0 : ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)) * Real.sin α = 0 :=
      by
      linear_combination -(p₂ 0 - p₀ 0) * heq1 + (p₁ 0 - p₀ 0) * heq2
    have hcos : Real.cos α = 0 := (mul_eq_zero.mp hc0).resolve_left hdet
    have hsin : Real.sin α = 0 := (mul_eq_zero.mp hs0).resolve_left hdet
    have hcs := Real.cos_sq_add_sin_sq α
    rw [hcos, hsin] at hcs
    norm_num at hcs
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨0, le_rfl, by linarith [Real.pi_pos]⟩
  obtain ⟨α₀, _, hmin⟩ := hcomp.exists_isMinOn hne hφ_cont.continuousOn
  refine ⟨φ α₀, hφ_pos α₀, fun α => ?_⟩
  let k : ℤ := ⌊α / (2 * Real.pi)⌋
  let α' : ℝ := α - k * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hα'_mem : α' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have h1 : (k : ℝ) ≤ α / (2 * Real.pi) := Int.floor_le _
    have h2 : α / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h1' : (k : ℝ) * (2 * Real.pi) ≤ α := (le_div_iff₀ h2pi).mp h1
    have h2' : α < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp h2
    exact ⟨by dsimp [α']; linarith, by dsimp [α']; linarith⟩
  have hφ_eq : φ α = φ α' := by
    have hproj_eq : ∀ p : E2, proj α p = proj α' p := fun p => by
      have harg : α = α' + k * (2 * Real.pi) := by dsimp [α']; ring
      rw [harg]
      simp [proj, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    simp only [φ, hproj_eq]
  have hle : φ α₀ ≤ φ α := by
    rw [hφ_eq]
    exact hmin hα'_mem
  have hmax : max (proj α p₀) (max (proj α p₁) (proj α p₂)) = proj α c + φ α := by
    have h0 : proj α p₀ = proj α c + proj α v₀ := by rw [← proj_add]; congr 1; dsimp [v₀]; abel
    have h1 : proj α p₁ = proj α c + proj α v₁ := by rw [← proj_add]; congr 1; dsimp [v₁]; abel
    have h2 : proj α p₂ = proj α c + proj α v₂ := by rw [← proj_add]; congr 1; dsimp [v₂]; abel
    rw [h0, h1, h2]
    simp only [φ, add_max]
  linarith

private lemma segList_cover_collinear_curve {γ : ℝ → E2} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hfin : eVariationOn γ (Set.Icc 0 1) < ⊤) {ε : ℝ} (hε : 0 < ε)
    {S : Set E2} (hS_conv : Convex ℝ S) (hγS : γ '' Set.Icc 0 1 ⊆ S)
    {R : ℝ} (hR : 0 ≤ R)
    (hnoncol : ¬ ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, ∃ t₁ ∈ Set.Icc (0 : ℝ) 1,
      ∃ t₂ ∈ Set.Icc (0 : ℝ) 1,
        (γ t₁ 0 - γ t₀ 0) * (γ t₂ 1 - γ t₀ 1) - (γ t₁ 1 - γ t₀ 1) * (γ t₂ 0 - γ t₀ 0) ≠ 0) :
    ∃ F : List Seg,
      totalLen F ≤ (1 + ε) * (eVariationOn γ (Set.Icc 0 1)).toReal ∧
      (∀ α : ℝ, proj α '' (γ '' Set.Icc 0 1) ⊆ unionProj F α) ∧
      (∀ s ∈ F, ∀ p ∈ s.toSet, ∃ q ∈ S, dist p q ≤ 2 * ε * R) := by
  have hIcc_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  push Not at hnoncol
  by_cases hsub : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = γ 0
  · refine ⟨[⟨γ 0, γ 0⟩], ?_, ?_, ?_⟩
    · simp only [totalLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Seg.len, dist_self]
      exact mul_nonneg (by linarith) ENNReal.toReal_nonneg
    · intro α x hx
      rcases hx with ⟨p, ⟨t, ht, hp⟩, rfl⟩
      subst hp
      rw [hsub t ht]
      unfold unionProj
      rw [Set.mem_iUnion₂]
      exact ⟨⟨γ 0, γ 0⟩, List.mem_singleton_self _, by simp [Seg.projInterval]⟩
    · intro s hs p hp
      rw [List.mem_singleton] at hs
      subst hs
      have hp0 : p = γ 0 := by simpa [Seg.toSet] using hp
      subst hp0
      refine ⟨γ 0, hγS ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ?_⟩
      rw [dist_self]
      nlinarith
  · push Not at hsub
    obtain ⟨t₁, ht₁, hne₁⟩ := hsub
    set d : E2 := γ t₁ - γ 0
    have hd0 : d ≠ 0 := sub_ne_zero.mpr hne₁
    have hdn : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd0)
    let coord : ℝ → ℝ := fun t => inner ℝ (γ t - γ 0) d / ‖d‖ ^ 2
    have hcoord_cont : ContinuousOn coord (Set.Icc 0 1) := by
      have h1 : ContinuousOn (fun t => γ t - γ 0) (Set.Icc 0 1) := hcont.sub continuousOn_const
      have h2 : ContinuousOn (fun t => inner ℝ (γ t - γ 0) d) (Set.Icc 0 1) :=
        h1.inner continuousOn_const
      exact h2.div_const _
    obtain ⟨ta, hta, hmin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hcoord_cont
    obtain ⟨tb, htb, hmax⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hcoord_cont
    have hcol_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = γ 0 + coord t • d := fun t ht => by
      have hdet := hnoncol 0 ⟨le_rfl, zero_le_one⟩ t₁ ht₁ t ht
      ext i
      have hdsq : ‖d‖ ^ 2 = (d 0) ^ 2 + (d 1) ^ 2 := norm_sq_eq d
      have hin : inner ℝ (γ t - γ 0) d = (γ t 0 - γ 0 0) * d 0 + (γ t 1 - γ 0 1) * d 1 := by
        simpa [PiLp.sub_apply] using inner_eq (γ t - γ 0) d
      have hd0' : d 0 = γ t₁ 0 - γ 0 0 := rfl
      have hd1' : d 1 = γ t₁ 1 - γ 0 1 := rfl
      have hdn' : (d 0) ^ 2 + (d 1) ^ 2 ≠ 0 := by linarith
      fin_cases i
      · change γ t 0 = γ 0 0 + (inner ℝ (γ t - γ 0) d / ‖d‖ ^ 2) * d 0
        rw [hin, hdsq]
        field_simp [hdn']
        rw [hd0', hd1']
        linear_combination -(γ t₁ 1 - γ 0 1) * hdet
      · change γ t 1 = γ 0 1 + (inner ℝ (γ t - γ 0) d / ‖d‖ ^ 2) * d 1
        rw [hin, hdsq]
        field_simp [hdn']
        rw [hd0', hd1']
        linear_combination (γ t₁ 0 - γ 0 0) * hdet
    refine ⟨[⟨γ ta, γ tb⟩], ?_, ?_, ?_⟩
    · simp only [totalLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Seg.len]
      have hle : dist (γ ta) (γ tb) ≤ (eVariationOn γ (Set.Icc 0 1)).toReal := by
        rw [← ENNReal.ofReal_le_iff_le_toReal hfin.ne, ← edist_dist]
        exact eVariationOn.edist_le γ hta htb
      calc
        dist (γ ta) (γ tb) ≤ 1 * (eVariationOn γ (Set.Icc 0 1)).toReal := by linarith
        _ ≤ (1 + ε) * (eVariationOn γ (Set.Icc 0 1)).toReal :=
          mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
    · intro α x hx
      rcases hx with ⟨p, ⟨t, ht, hp⟩, rfl⟩
      subst hp
      unfold unionProj
      rw [Set.mem_iUnion₂]
      refine ⟨⟨γ ta, γ tb⟩, List.mem_singleton_self _, ?_⟩
      rw [← Seg.proj_image_toSet]
      refine ⟨γ t, ?_, rfl⟩
      rw [Seg.toSet, segment_eq_image]
      by_cases hEq : coord ta = coord tb
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        have hct : coord t = coord ta := le_antisymm (hEq ▸ hmax ht) (hmin ht)
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        rw [hcol_eq ta hta, hcol_eq t ht, hct]
      · have hlt : coord ta < coord tb := lt_of_le_of_ne (hmin htb) hEq
        let u : ℝ := (coord t - coord ta) / (coord tb - coord ta)
        have hct_le : coord t ≤ coord tb := hmax ht
        have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr (hmin ht)) (sub_pos.mpr hlt).le
        have hu1 : u ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
        refine ⟨u, ⟨hu0, hu1⟩, ?_⟩
        rw [hcol_eq ta hta, hcol_eq tb htb, hcol_eq t ht]
        have hden : coord tb - coord ta ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp only [u]
        field_simp [hden]
        ring
    · intro s hs p hp
      rw [List.mem_singleton] at hs
      subst hs
      have hpS : p ∈ S := by
        obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := (segment_eq_image ℝ _ _).subset hp
        exact hS_conv (hγS ⟨ta, hta, rfl⟩) (hγS ⟨tb, htb, rfl⟩) (by linarith) hu0 (by linarith)
      refine ⟨p, hpS, ?_⟩
      rw [dist_self]
      nlinarith

private lemma exists_unitInterval_gridPoint_dist_lt {N : ℕ} (hN_pos : (0 : ℝ) < (N : ℝ))
    {δ : ℝ} (hδ_pos : 0 < δ) (hN_inv : 1 / (N : ℝ) < δ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j ≤ N, dist s ((j : ℝ) / (N : ℝ)) < δ := by
  let j : ℕ := min N ⌊s * (N : ℝ)⌋₊
  refine ⟨j, min_le_left _ _, ?_⟩
  rw [Real.dist_eq]
  by_cases htop : N ≤ ⌊s * (N : ℝ)⌋₊
  · have hjN : j = N := min_eq_left htop
    rw [hjN, div_self hN_pos.ne']
    have h1 : (N : ℝ) ≤ s * (N : ℝ) := by
      have hle : (N : ℝ) ≤ (⌊s * (N : ℝ)⌋₊ : ℝ) := by exact_mod_cast htop
      exact hle.trans (Nat.floor_le (mul_nonneg hs.1 hN_pos.le))
    have hs1 : s = 1 := le_antisymm hs.2 (by nlinarith)
    rw [hs1, sub_self, abs_zero]
    exact hδ_pos
  · push Not at htop
    have hj : j = ⌊s * (N : ℝ)⌋₊ := min_eq_right htop.le
    rw [hj]
    have hlo : (⌊s * (N : ℝ)⌋₊ : ℝ) ≤ s * (N : ℝ) :=
      Nat.floor_le (mul_nonneg hs.1 hN_pos.le)
    have hhi : s * (N : ℝ) < (⌊s * (N : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsub_nn : 0 ≤ s - (⌊s * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) := by
      rw [sub_nonneg, div_le_iff₀ hN_pos]; exact hlo
    rw [abs_of_nonneg hsub_nn]
    have hlt : s - (⌊s * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) < 1 / (N : ℝ) := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hN_pos]
      linarith
    exact hlt.trans hN_inv

/-- Single-curve Tardos approximation: every continuous curve `γ` on `[0, 1]` of finite Euclidean
variation admits a finite segment list `F` of total length `≤ (1 + ε) * var(γ)` covering the
projection of `γ([0, 1])` at every angle `α`, and staying within `2 * ε * R` of any convex set `S`
containing `γ([0, 1])` inside `closedBall 0 R`. -/
theorem exists_segList_cover_curve {γ : ℝ → E2} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hfin : eVariationOn γ (Set.Icc 0 1) < ⊤) {ε : ℝ} (hε : 0 < ε)
    {S : Set E2} (hS_conv : Convex ℝ S) (hγS : γ '' Set.Icc 0 1 ⊆ S)
    {R : ℝ} (hR : 0 ≤ R) (hSR : ∀ p ∈ S, ‖p‖ ≤ R) :
    ∃ F : List Seg,
      totalLen F ≤ (1 + ε) * (eVariationOn γ (Set.Icc 0 1)).toReal ∧
      (∀ α : ℝ, proj α '' (γ '' Set.Icc 0 1) ⊆ unionProj F α) ∧
      (∀ s ∈ F, ∀ p ∈ s.toSet, ∃ q ∈ S, dist p q ≤ 2 * ε * R) := by
  have hIcc_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  by_cases hnoncol :
      ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, ∃ t₁ ∈ Set.Icc (0 : ℝ) 1, ∃ t₂ ∈ Set.Icc (0 : ℝ) 1,
        (γ t₁ 0 - γ t₀ 0) * (γ t₂ 1 - γ t₀ 1) - (γ t₁ 1 - γ t₀ 1) * (γ t₂ 0 - γ t₀ 0) ≠ 0
  · obtain ⟨t₀, ht₀, t₁, ht₁, t₂, ht₂, hdet⟩ := hnoncol
    set c : E2 := (1 / 3 : ℝ) • (γ t₀ + γ t₁ + γ t₂)
    have hcS : c ∈ S := by
      have h0 : γ t₀ ∈ S := hγS ⟨t₀, ht₀, rfl⟩
      have h1 : γ t₁ ∈ S := hγS ⟨t₁, ht₁, rfl⟩
      have h2 : γ t₂ ∈ S := hγS ⟨t₂, ht₂, rfl⟩
      have h12 : (1 / 2 : ℝ) • γ t₁ + (1 / 2 : ℝ) • γ t₂ ∈ S :=
        hS_conv h1 h2 (by norm_num) (by norm_num) (by norm_num)
      have h012 : (1 / 3 : ℝ) • γ t₀ + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • γ t₁ + (1 / 2 : ℝ) • γ t₂) ∈ S
        :=
        hS_conv h0 h12 (by norm_num) (by norm_num) (by norm_num)
      have heq : (1 / 3 : ℝ) • γ t₀ + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • γ t₁ + (1 / 2 : ℝ) • γ t₂) = c
        := by
        ext i
        simp only [c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rwa [heq] at h012
    obtain ⟨r, hr_pos, hr_margin⟩ := exists_pos_margin_of_noncollinear hdet
    let γ' : ℝ → E2 := fun t => c + (1 + ε) • (γ t - c)
    have hγ'_cont : ContinuousOn γ' (Set.Icc 0 1) := by
      have hsub : ContinuousOn (fun t => γ t - c) (Set.Icc 0 1) := hcont.sub continuousOn_const
      exact continuousOn_const.add (hsub.const_smul (1 + ε))
    have huc : UniformContinuousOn γ' (Set.Icc 0 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hγ'_cont
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε * r) (mul_pos hε hr_pos)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
    let N : ℕ := max 1 N₀
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := le_max_left _ _
      exact_mod_cast (by omega : 0 < N)
    have hN_inv : 1 / (N : ℝ) < δ := by
      have hle : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 1 N₀
      have h1 : 1 / δ < (N : ℝ) := hN₀.trans_le hle
      rw [div_lt_iff₀ hN_pos]
      rw [div_lt_iff₀ hδ_pos] at h1
      linarith
    refine ⟨polyChain γ' N, ?_, ?_, ?_⟩
    · rw [totalLen_polyChain]
      have hdist : ∀ k : ℕ,
          dist (γ' ((k : ℝ) / (N : ℝ))) (γ' (((k + 1 : ℕ) : ℝ) / (N : ℝ))) =
            (1 + ε) * dist (γ ((k : ℝ) / (N : ℝ))) (γ (((k + 1 : ℕ) : ℝ) / (N : ℝ))) := fun k => by
        dsimp only [γ']
        rw [dist_eq_norm, dist_eq_norm]
        have hdiff : c + (1 + ε) • (γ ((k : ℝ) / (N : ℝ)) - c) -
            (c + (1 + ε) • (γ (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - c)) =
            (1 + ε) • (γ ((k : ℝ) / (N : ℝ)) - γ (((k + 1 : ℕ) : ℝ) / (N : ℝ))) := by
          ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith)]
      simp_rw [hdist, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      let u : ℕ → ℝ := fun k => min 1 ((k : ℝ) / (N : ℝ))
      have hu_mono : Monotone u := by
        intro a b hab
        refine min_le_min_left 1 ?_
        exact div_le_div_of_nonneg_right (by exact_mod_cast hab) hN_pos.le
      have hu_mem : ∀ k, u k ∈ Set.Icc (0 : ℝ) 1 := fun k =>
        ⟨le_min zero_le_one (div_nonneg (Nat.cast_nonneg k) hN_pos.le), min_le_left _ _⟩
      have hsum_edist : (∑ k ∈ Finset.range N, edist (γ (u (k + 1))) (γ (u k))) ≤
          eVariationOn γ (Set.Icc 0 1) :=
        eVariationOn.sum_le hu_mono hu_mem
      have htoReal : ∑ k ∈ Finset.range N, dist (γ (u (k + 1))) (γ (u k)) ≤
          (eVariationOn γ (Set.Icc 0 1)).toReal := by
        have h1 : ENNReal.ofReal (∑ k ∈ Finset.range N, dist (γ (u (k + 1))) (γ (u k))) =
            ∑ k ∈ Finset.range N, edist (γ (u (k + 1))) (γ (u k)) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => dist_nonneg)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [edist_dist]
        rw [← ENNReal.ofReal_le_iff_le_toReal hfin.ne, h1]
        exact hsum_edist
      have hcongr : ∑ k ∈ Finset.range N, dist (γ ((k : ℝ) / (N : ℝ))) (γ (((k + 1 : ℕ) : ℝ) /
        (N : ℝ))) =
          ∑ k ∈ Finset.range N, dist (γ (u (k + 1))) (γ (u k)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkN : k < N := Finset.mem_range.mp hk
        have h1 : u k = (k : ℝ) / (N : ℝ) :=
          min_eq_right ((div_le_one hN_pos).mpr (by exact_mod_cast hkN.le))
        have h2 : u (k + 1) = ((k + 1 : ℕ) : ℝ) / (N : ℝ) :=
          min_eq_right ((div_le_one hN_pos).mpr (by exact_mod_cast hkN))
        rw [h1, h2, dist_comm]
      linarith
    · intro α x hx
      rcases hx with ⟨p, ⟨t, ht, hp⟩, rfl⟩
      subst hp
      have hproj_cont : ContinuousOn (fun s => proj α (γ s)) (Set.Icc 0 1) :=
        (continuous_proj α).comp_continuousOn hcont
      obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hproj_cont
      obtain ⟨t_min, ht_min, hmin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hproj_cont
      have hM_margin : proj α c + r ≤ proj α (γ t_max) := by
        calc
          proj α c + r ≤ max (proj α (γ t₀)) (max (proj α (γ t₁)) (proj α (γ t₂))) :=
            hr_margin α
          _ ≤ proj α (γ t_max) := max_le (hmax ht₀) (max_le (hmax ht₁) (hmax ht₂))
      have hM_prime : proj α (γ t_max) + ε * r ≤ proj α (γ' t_max) := by
        have : proj α (γ' t_max) = proj α c + (1 + ε) * (proj α (γ t_max) - proj α c) := by
          simp only [γ', proj_add, proj_smul, proj_sub]
        nlinarith
      have hm_margin : proj α (γ t_min) ≤ proj α c - r := by
        have hpi := hr_margin (α + Real.pi)
        have hneg : ∀ q : E2, proj (α + Real.pi) q = -proj α q := fun q => by
          simp [proj, Real.cos_add_pi, Real.sin_add_pi]; ring
        simp_rw [hneg] at hpi
        have h0 : -proj α (γ t₀) ≤ -proj α (γ t_min) := neg_le_neg (hmin ht₀)
        have h1 : -proj α (γ t₁) ≤ -proj α (γ t_min) := neg_le_neg (hmin ht₁)
        have h2 : -proj α (γ t₂) ≤ -proj α (γ t_min) := neg_le_neg (hmin ht₂)
        have hle : max (-proj α (γ t₀)) (max (-proj α (γ t₁)) (-proj α (γ t₂))) ≤
            -proj α (γ t_min) := max_le h0 (max_le h1 h2)
        linarith
      have hm_prime : proj α (γ' t_min) ≤ proj α (γ t_min) - ε * r := by
        have : proj α (γ' t_min) = proj α c + (1 + ε) * (proj α (γ t_min) - proj α c) := by
          simp only [γ', proj_add, proj_smul, proj_sub]
        nlinarith
      obtain ⟨j_max, hj_max_le, hj_max_dist⟩ :=
        exists_unitInterval_gridPoint_dist_lt hN_pos hδ_pos hN_inv ht_max
      obtain ⟨j_min, hj_min_le, hj_min_dist⟩ :=
        exists_unitInterval_gridPoint_dist_lt hN_pos hδ_pos hN_inv ht_min
      have hj_max_mem : ((j_max : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le, (div_le_one hN_pos).mpr (by exact_mod_cast
          hj_max_le)⟩
      have hj_min_mem : ((j_min : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le, (div_le_one hN_pos).mpr (by exact_mod_cast
          hj_min_le)⟩
      have hhi_grid : proj α (γ t) ≤ proj α (γ' ((j_max : ℝ) / (N : ℝ))) := by
        have hstep : |proj α (γ' t_max) - proj α (γ' ((j_max : ℝ) / (N : ℝ)))| ≤
            dist (γ' t_max) (γ' ((j_max : ℝ) / (N : ℝ))) := by
          rw [← proj_sub, dist_eq_norm]; exact abs_proj_le_norm α _
        have hlt : dist (γ' t_max) (γ' ((j_max : ℝ) / (N : ℝ))) < ε * r :=
          hδ t_max ht_max _ hj_max_mem hj_max_dist
        have hle1 : proj α (γ t) ≤ proj α (γ t_max) := hmax ht
        linarith [(abs_le.mp (hstep.trans hlt.le)).2]
      have hlo_grid : proj α (γ' ((j_min : ℝ) / (N : ℝ))) ≤ proj α (γ t) := by
        have hstep : |proj α (γ' t_min) - proj α (γ' ((j_min : ℝ) / (N : ℝ)))| ≤
            dist (γ' t_min) (γ' ((j_min : ℝ) / (N : ℝ))) := by
          rw [← proj_sub, dist_eq_norm]; exact abs_proj_le_norm α _
        have hlt : dist (γ' t_min) (γ' ((j_min : ℝ) / (N : ℝ))) < ε * r :=
          hδ t_min ht_min _ hj_min_mem hj_min_dist
        have hle1 : proj α (γ t_min) ≤ proj α (γ t) := hmin ht
        linarith [(abs_le.mp (hstep.trans hlt.le)).1]
      obtain ⟨k, hkN, hmem⟩ := mem_polygonal_Icc (le_max_left 1 N₀)
        (fun j => proj α (γ' ((j : ℝ) / (N : ℝ)))) hj_min_le hj_max_le hlo_grid hhi_grid
      exact mem_unionProj_polyChain hkN hmem
    · intro s hs p hp
      unfold polyChain at hs
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs
      have hkN : k < N := List.mem_range.mp hk
      obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := (segment_eq_image ℝ _ _).subset hp
      have hmem1 : ((k : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le, (div_le_one hN_pos).mpr (by exact_mod_cast
          hkN.le)⟩
      have hmem2 : (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le, (div_le_one hN_pos).mpr (by exact_mod_cast hkN)⟩
      let q : E2 := (1 - u) • γ ((k : ℝ) / (N : ℝ)) + u • γ (((k + 1 : ℕ) : ℝ) / (N : ℝ))
      have hqS : q ∈ S :=
        hS_conv (hγS ⟨_, hmem1, rfl⟩) (hγS ⟨_, hmem2, rfl⟩) (by linarith) hu0 (by linarith)
      refine ⟨q, hqS, ?_⟩
      have hdiff : ((1 - u) • γ' ((k : ℝ) / (N : ℝ)) + u • γ' (((k + 1 : ℕ) : ℝ) / (N : ℝ))) - q =
          ε • (q - c) := by
        ext i
        simp only [γ', q, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hε.le]
      have hqc : ‖q - c‖ ≤ 2 * R := by
        calc
          ‖q - c‖ ≤ ‖q‖ + ‖c‖ := norm_sub_le q c
          _ ≤ R + R := add_le_add (hSR q hqS) (hSR c hcS)
          _ = 2 * R := by ring
      nlinarith
  · exact segList_cover_collinear_curve hcont hfin hε hS_conv hγS hR hnoncol

/-! ## Shared tail-truncation helper for countable families of segment lists -/

private lemma truncate_curves_to_almostOpaque {K : Set E2} (B : RectifiableBarrier K)
    (hfin : B.length < ⊤) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (Fn : ℕ → List Seg)
    (hFn_len : ∀ n, totalLen (Fn n) ≤ (1 + ε) * (eVariationOn (B.curve n) (Set.Icc 0 1)).toReal)
    (hFn_cov : ∀ n α, proj α '' (B.curve n '' Set.Icc 0 1) ⊆ unionProj (Fn n) α) :
    ∃ M : ℕ,
      let F := ((List.range M).map Fn).flatten
      totalLen F ≤ (1 + ε) * B.length.toReal ∧ AlmostOpaque K F η := by
  have hfin_n : ∀ n, eVariationOn (B.curve n) (Set.Icc 0 1) < ⊤ := fun n =>
    lt_of_le_of_lt (le_tsum (fun k => eVariationOn (B.curve k) (Set.Icc 0 1)) n) hfin
  have hsumm : Summable (fun n => (eVariationOn (B.curve n) (Set.Icc 0 1)).toReal) :=
    ENNReal.summable_toReal hfin.ne
  have htsum_eq : ∑' n, (eVariationOn (B.curve n) (Set.Icc 0 1)).toReal = B.length.toReal :=
    (ENNReal.tsum_toReal_eq (fun n => (hfin_n n).ne)).symm
  have htend : Filter.Tendsto (fun M => ∑ n ∈ Finset.range M,
      (eVariationOn (B.curve n) (Set.Icc 0 1)).toReal) Filter.atTop (nhds B.length.toReal) := by
    rw [← htsum_eq]
    exact hsumm.hasSum.tendsto_sum_nat
  have hδ : 0 < η / (1 + ε) := div_pos hη (by linarith)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨M, hM⟩ := htend (η / (1 + ε)) hδ
  refine ⟨M, ?_, ?_⟩
  · rw [totalLen_flatten_map_range]
    calc
      ∑ n ∈ Finset.range M, totalLen (Fn n)
          ≤ ∑ n ∈ Finset.range M, (1 + ε) * (eVariationOn (B.curve n) (Set.Icc 0 1)).toReal :=
        Finset.sum_le_sum fun n _ => hFn_len n
      _ = (1 + ε) * ∑ n ∈ Finset.range M, (eVariationOn (B.curve n) (Set.Icc 0 1)).toReal := by
        rw [← Finset.mul_sum]
      _ ≤ (1 + ε) * B.length.toReal := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rw [← htsum_eq]
        exact hsumm.sum_le_tsum (Finset.range M) (fun _ _ => ENNReal.toReal_nonneg)
  · intro α
    set F := ((List.range M).map Fn).flatten
    have hsub : (proj α '' K) \ unionProj F α ⊆ ⋃ (n : ℕ) (_ : M ≤ n), unionProj (Fn n) α := by
      intro t ⟨htK, htnotF⟩
      have htB : t ∈ proj α '' (⋃ n, B.curve n '' Set.Icc 0 1) :=
        (isOpaque_iff_image_subset K _).mp B.opaque_union α htK
      obtain ⟨p, hpU, rfl⟩ := htB
      obtain ⟨n, hp_n⟩ := Set.mem_iUnion.mp hpU
      have htn : proj α p ∈ unionProj (Fn n) α := hFn_cov n α ⟨p, hp_n, rfl⟩
      by_cases hnM : n < M
      · exfalso
        apply htnotF
        unfold unionProj at htn ⊢
        rw [Set.mem_iUnion₂] at htn ⊢
        obtain ⟨s, hs, hts⟩ := htn
        refine ⟨s, ?_, hts⟩
        dsimp only [F]
        rw [List.mem_flatten]
        exact ⟨Fn n, List.mem_map.mpr ⟨n, List.mem_range.mpr hnM, rfl⟩, hs⟩
      · push Not at hnM
        exact Set.mem_iUnion₂.mpr ⟨n, hnM, htn⟩
    have hvol_Fn : ∀ n, MeasureTheory.volume (unionProj (Fn n) α) ≤
        ENNReal.ofReal (totalLen (Fn n)) := fun n => by
      induction (Fn n) with
      | nil => simp [unionProj, totalLen]
      | cons s tl ih =>
        rw [unionProj_cons]
        calc
          MeasureTheory.volume (s.projInterval α ∪ unionProj tl α)
              ≤ MeasureTheory.volume (s.projInterval α) + MeasureTheory.volume (unionProj tl α) :=
            measure_union_le _ _
          _ ≤ ENNReal.ofReal s.len + ENNReal.ofReal (totalLen tl) := by
            gcongr
            · rw [Seg.volume_projInterval]
              exact ENNReal.ofReal_le_ofReal (s.projLen_le_len α)
          _ = ENNReal.ofReal (totalLen (s :: tl)) := by
            rw [← ENNReal.ofReal_add s.len_nonneg (totalLen_nonneg tl)]
            simp [totalLen]
    calc
      MeasureTheory.volume ((proj α '' K) \ unionProj F α)
          ≤ MeasureTheory.volume (⋃ (n : ℕ) (_ : M ≤ n), unionProj (Fn n) α) :=
        measure_mono hsub
      _ ≤ ∑' n : ℕ, MeasureTheory.volume (⋃ (_ : M ≤ n), unionProj (Fn n) α) :=
        measure_iUnion_le _
      _ ≤ ∑' n : ℕ, if M ≤ n then ENNReal.ofReal (totalLen (Fn n)) else 0 := by
        refine tsum_le_tsum fun n => ?_
        split_ifs with h
        · simp only [h, Set.iUnion_true]
          exact hvol_Fn n
        · simp [h]
      _ ≤ ∑' n : ℕ, if M ≤ n then
            ENNReal.ofReal ((1 + ε) * (eVariationOn (B.curve n) (Set.Icc 0 1)).toReal) else 0 := by
        refine tsum_le_tsum fun n => ?_
        split_ifs
        · exact ENNReal.ofReal_le_ofReal (hFn_len n)
        · exact le_rfl
      _ ≤ ENNReal.ofReal η := by
        let a : ℕ → ℝ := fun n => (eVariationOn (B.curve n) (Set.Icc 0 1)).toReal
        have ha_nn : ∀ n, 0 ≤ a n := fun _ => ENNReal.toReal_nonneg
        have htail_le : ∑' n : ℕ, (if M ≤ n then (1 + ε) * a n else 0) ≤ η := by
          have htail_a : ∑' n : ℕ, (if M ≤ n then a n else 0) =
              B.length.toReal - ∑ n ∈ Finset.range M, a n := by
            have hsum_split : (∑ n ∈ Finset.range M, a n) +
                (∑' n : ℕ, if M ≤ n then a n else 0) = ∑' n, a n := by
              have h1 := hsumm.sum_add_tsum_nat_add M
              have hshift : (∑' n : ℕ, if M ≤ n then a n else 0) = ∑' k, a (k + M) := by
                have hs2 : Summable (fun n : ℕ => if M ≤ n then a n else 0) :=
                  hsumm.of_nonneg_of_le
                    (fun n => by by_cases h : M ≤ n <;> simp [h, ha_nn n])
                    (fun n => by
                      by_cases h : M ≤ n
                      · simp only [h, ↓reduceIte]; exact le_rfl
                      · simp only [h, ↓reduceIte]; exact ha_nn n)
                have h2 := hs2.sum_add_tsum_nat_add M
                have hzero : ∑ n ∈ Finset.range M, (if M ≤ n then a n else 0) = 0 :=
                  Finset.sum_eq_zero fun n hn => by
                    have : ¬ M ≤ n := not_le.mpr (Finset.mem_range.mp hn)
                    simp [this]
                rw [hzero, zero_add] at h2
                rw [← h2]
                congr 1
                ext k
                have : M ≤ k + M := Nat.le_add_left M k
                simp [this]
              rw [hshift]
              exact h1
            linarith [htsum_eq]
          have hmul : ∑' n : ℕ, (if M ≤ n then (1 + ε) * a n else 0) =
              (1 + ε) * ∑' n : ℕ, (if M ≤ n then a n else 0) := by
            rw [← tsum_mul_left]
            congr 1
            ext n
            split_ifs <;> ring
          rw [hmul, htail_a]
          have hdistM := hM M le_rfl
          rw [Real.dist_eq] at hdistM
          have hle1 : B.length.toReal - ∑ n ∈ Finset.range M, a n < η / (1 + ε) := by
            have := (abs_lt.mp hdistM).1
            linarith
          have h1ε : 0 < 1 + ε := by linarith
          calc
            (1 + ε) * (B.length.toReal - ∑ n ∈ Finset.range M, a n)
                ≤ (1 + ε) * (η / (1 + ε)) := mul_le_mul_of_nonneg_left hle1.le h1ε.le
            _ = η := mul_div_cancel₀ η h1ε.ne'
        have hb_nn : ∀ n, 0 ≤ if M ≤ n then (1 + ε) * a n else 0 := fun n => by
          by_cases h : M ≤ n
          · simp only [h, ↓reduceIte]; exact mul_nonneg (by linarith) (ha_nn n)
          · simp [h]
        have hs_b : Summable (fun n : ℕ => if M ≤ n then (1 + ε) * a n else 0) := by
          refine (hsumm.mul_left (1 + ε)).of_nonneg_of_le hb_nn fun n => ?_
          by_cases h : M ≤ n
          · simp only [h, ↓reduceIte]; exact le_rfl
          · simp only [h, ↓reduceIte]; exact mul_nonneg (by linarith) (ha_nn n)
        have heq_enn : (∑' n : ℕ, if M ≤ n then ENNReal.ofReal ((1 + ε) * a n) else 0) =
            ENNReal.ofReal (∑' n : ℕ, if M ≤ n then (1 + ε) * a n else 0) := by
          rw [ENNReal.ofReal_tsum_of_nonneg hb_nn hs_b]
          congr 1
          ext n
          split_ifs <;> simp
        rw [heq_enn]
        exact ENNReal.ofReal_le_ofReal htail_le

/-- Full Tardos + tail-truncation reduction (with convex-set proximity bound for interior
barriers). -/
theorem exists_almostOpaque_of_rectifiableBarrier {K : Set E2} (B : RectifiableBarrier K)
    (hfin : B.length < ⊤) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    {S : Set E2} (hS_conv : Convex ℝ S) (hBS : (⋃ n, B.curve n '' Set.Icc 0 1) ⊆ S)
    {R : ℝ} (hR : 0 ≤ R) (hSR : ∀ p ∈ S, ‖p‖ ≤ R) :
    ∃ F : List Seg,
      totalLen F ≤ (1 + ε) * B.length.toReal ∧
      AlmostOpaque K F η ∧
      (∀ s ∈ F, ∀ p ∈ s.toSet, ∃ q ∈ S, dist p q ≤ 2 * ε * R) := by
  have hfin_n : ∀ n, eVariationOn (B.curve n) (Set.Icc 0 1) < ⊤ := fun n =>
    lt_of_le_of_lt (le_tsum (fun k => eVariationOn (B.curve k) (Set.Icc 0 1)) n) hfin
  have hS_n : ∀ n, B.curve n '' Set.Icc 0 1 ⊆ S := fun n =>
    (Set.subset_iUnion (fun k => B.curve k '' Set.Icc 0 1) n).trans hBS
  have hex : ∀ n, ∃ Fn : List Seg,
      totalLen Fn ≤ (1 + ε) * (eVariationOn (B.curve n) (Set.Icc 0 1)).toReal ∧
      (∀ α : ℝ, proj α '' (B.curve n '' Set.Icc 0 1) ⊆ unionProj Fn α) ∧
      (∀ s ∈ Fn, ∀ p ∈ s.toSet, ∃ q ∈ S, dist p q ≤ 2 * ε * R) := fun n =>
    exists_segList_cover_curve (B.continuous_curve n) (hfin_n n) hε hS_conv (hS_n n) hR hSR
  choose Fn hFn_len hFn_cov hFn_near using hex
  obtain ⟨M, hlen, hop⟩ := truncate_curves_to_almostOpaque B hfin hε hη Fn hFn_len hFn_cov
  refine ⟨((List.range M).map Fn).flatten, hlen, hop, ?_⟩
  intro s hs p hp
  rw [List.mem_flatten] at hs
  obtain ⟨L, hL, hsL⟩ := hs
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hL
  exact hFn_near n s hsL p hp

/-- Unrestricted Tardos + tail-truncation reduction for any finite-length rectifiable barrier. -/
theorem exists_almostOpaque_of_rectifiableBarrier_unrestricted {K : Set E2}
    (B : RectifiableBarrier K) (hfin : B.length < ⊤) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ F : List Seg,
      totalLen F ≤ (1 + ε) * B.length.toReal ∧
      AlmostOpaque K F η := by
  have hfin_n : ∀ n, eVariationOn (B.curve n) (Set.Icc 0 1) < ⊤ := fun n =>
    lt_of_le_of_lt (le_tsum (fun k => eVariationOn (B.curve k) (Set.Icc 0 1)) n) hfin
  have hex : ∀ n, ∃ Fn : List Seg,
      totalLen Fn ≤ (1 + ε) * (eVariationOn (B.curve n) (Set.Icc 0 1)).toReal ∧
      (∀ α : ℝ, proj α '' (B.curve n '' Set.Icc 0 1) ⊆ unionProj Fn α) := fun n => by
    have hcomp : IsCompact (B.curve n '' Set.Icc 0 1) :=
      isCompact_Icc.image_of_continuousOn (B.continuous_curve n)
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : E2)
    let R' := max 0 R
    have hsub : B.curve n '' Set.Icc 0 1 ⊆ Metric.closedBall (0 : E2) R' :=
      hR.trans (Metric.closedBall_subset_closedBall (le_max_right 0 R))
    have hSR' : ∀ p ∈ Metric.closedBall (0 : E2) R', ‖p‖ ≤ R' := fun p hp => by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hp
    obtain ⟨Fn, h1, h2, _⟩ := exists_segList_cover_curve (B.continuous_curve n) (hfin_n n) hε
      (convex_closedBall 0 R') hsub (le_max_left 0 R) hSR'
    exact ⟨Fn, h1, h2⟩
  choose Fn hFn_len hFn_cov using hex
  obtain ⟨M, hlen, hop⟩ := truncate_curves_to_almostOpaque B hfin hε hη Fn hFn_len hFn_cov
  exact ⟨((List.range M).map Fn).flatten, hlen, hop⟩

end PlanarOpaqueSets
