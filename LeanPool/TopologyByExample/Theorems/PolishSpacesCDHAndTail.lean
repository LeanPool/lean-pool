/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import LeanPool.TopologyByExample.Spaces.Circle
public import LeanPool.TopologyByExample.Spaces.DisjointCubes
public import LeanPool.TopologyByExample.Spaces.FiniteRealIntervalSums
public import LeanPool.TopologyByExample.Spaces.HilbertCube
public import LeanPool.TopologyByExample.Spaces.IntervalTwoPoints
public import LeanPool.TopologyByExample.Spaces.Plane
public import LeanPool.TopologyByExample.Spaces.RealPower
public import LeanPool.TopologyByExample.Theorems.PolishSpacesBrouwerDim
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCore
public import LeanPool.TopologyByExample.Theorems.PolishSpacesGlue
public import LeanPool.TopologyByExample.Theorems.PolishSpacesProperties

/-!
# Countable dense homogeneity, residual base-space facts, and the Hilbert cube with a tail

This file establishes three groups of results for the Polish spaces study:

1. **Countable dense homogeneity (CDH)** via a general complete-metric back-and-forth convergence
   criterion (`cdh_of_local_bump_homeomorphs`, following Bennett and Anderson–Bessaga–Pełczyński)
   coupled with Banach-perturbation local bump homeomorphisms:
   * `TopologyByExample.PolishSpaces.plane_countableDenseHomogeneous`: `ℝ × ℝ` is CDH.
   * `TopologyByExample.PolishSpaces.torus_countableDenseHomogeneous`: `Circle × Circle` is CDH.
   * `TopologyByExample.PolishSpaces.realPower_countableDenseHomogeneous`: `ℕ → ℝ` is CDH.
2. **Residual base-space evaluations**:
   * `TopologyByExample.PolishSpaces.compactCubes_not_totallyPathDisconnected`.
   * `TopologyByExample.PolishSpaces.twoClosedIntervals_not_cdh`,
     `TopologyByExample.PolishSpaces.threeClosedIntervals_not_cdh`,
     `TopologyByExample.PolishSpaces.intervalTwoPoints_not_cdh`.
3. **The Hilbert cube with a tail** (`TopologyByExample.HilbertCubeWithTail`): the wedge of the
   Hilbert cube `{0} × [0, 1]^ℕ` and the unit interval `[0, 1] × {0}` at `(0, 0)`, a compact
   contractible locally connected strongly infinite-dimensional Polish space with the fixed-point
   property that is neither rigid, nor homogeneous, nor countable dense homogeneous.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function
open scoped NNReal

namespace TopologyByExample.PolishSpaces

/-! ### Part 1: Countable dense homogeneity via local bump homeomorphisms -/

section CDHFramework

/-- If a homeomorphism fixes the complement of `U`, then its inverse also fixes `Uᶜ`, and both
map `U` into `U`. -/
private lemma homeomorph_support_props {X : Type*} [TopologicalSpace X] {U : Set X}
    (h : X ≃ₜ X) (hsupp : ∀ z ∉ U, h z = z) :
    (∀ z ∉ U, h.symm z = z) ∧ (∀ z ∈ U, h z ∈ U) ∧ (∀ z ∈ U, h.symm z ∈ U) := by
  have hsymm : ∀ z ∉ U, h.symm z = z := fun z hz ↦ by
    have := hsupp z hz
    exact h.injective (by simpa using this.symm)
  refine ⟨hsymm, fun z hz ↦ by_contra fun hhz ↦ ?_, fun z hz ↦ by_contra fun hhz ↦ ?_⟩
  · have : h (h z) = h z := hsupp (h z) hhz
    exact hhz ((h.injective this).symm ▸ hz)
  · have : h.symm (h.symm z) = h.symm z := hsymm (h.symm z) hhz
    exact hhz ((h.symm.injective this).symm ▸ hz)

/-- One step of the back-and-forth construction: given `H : X ≃ₜ X`, a finite set `A`, a dense
set `D`, a point `a ∉ A`, and `ε > 0`, perturb `H` inside a small neighborhood of `H a` avoiding
`H '' A` so that `H' a ∈ D`, `H'` agrees with `H` on `A`, and both `H'` and `H'.symm` move points
by less than `ε`. -/
private lemma cdh_step_extend {X : Type*} [MetricSpace X]
    (hbump : ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        ∀ y ∈ V, ∃ h : X ≃ₜ X, h x = y ∧ ∀ z ∉ U, h z = z)
    (H : X ≃ₜ X) (A : Finset X) {D : Set X} (hDd : Dense D)
    {a : X} (haA : a ∉ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (H' : X ≃ₜ X) (b : X), b ∈ D ∧ H' a = b ∧ (∀ x ∈ A, H' x = H x) ∧
      (∀ x : X, dist (H' x) (H x) < ε) ∧ (∀ y : X, dist (H'.symm y) (H.symm y) < ε) := by
  classical
  let x₀ : X := H a
  let B : Finset X := A.image H
  have hx₀B : x₀ ∉ (B : Set X) := by
    intro hmem
    rw [Finset.mem_coe, Finset.mem_image] at hmem
    obtain ⟨a', ha'A, ha'eq⟩ := hmem
    exact haA (H.injective ha'eq ▸ ha'A)
  let U : Set X :=
    Metric.ball x₀ (ε / 2) ∩ (H.symm ⁻¹' Metric.ball a (ε / 2)) ∩ (B : Set X)ᶜ
  have hUo : IsOpen U :=
    (Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage H.symm.continuous)).inter
      B.finite_toSet.isClosed.isOpen_compl
  have hx₀U : x₀ ∈ U :=
    ⟨⟨Metric.mem_ball_self (half_pos hε), by
        simpa [x₀, Metric.mem_ball] using half_pos hε⟩, hx₀B⟩
  obtain ⟨V, hVo, hx₀V, hVU, hVbump⟩ := hbump x₀ U hUo hx₀U
  obtain ⟨b, hbV, hbD⟩ := hDd.inter_open_nonempty V hVo ⟨x₀, hx₀V⟩
  obtain ⟨h, hhx₀, hsupp⟩ := hVbump b hbV
  obtain ⟨hsupp_symm, hmaps, hmaps_symm⟩ := homeomorph_support_props h hsupp
  refine ⟨H.trans h, b, hbD, ?_, ?_, ?_, ?_⟩
  · simp [Homeomorph.trans_apply, x₀, hhx₀]
  · intro x hxA
    have hxB : H x ∈ (B : Set X) := Finset.mem_coe.2 (Finset.mem_image_of_mem H hxA)
    have hnotU : H x ∉ U := fun hU ↦ hU.2 hxB
    simp [Homeomorph.trans_apply, hsupp (H x) hnotU]
  · intro x
    simp only [Homeomorph.trans_apply]
    by_cases hxU : H x ∈ U
    · have h1 : dist (h (H x)) x₀ < ε / 2 := (hmaps (H x) hxU).1.1
      have h2 : dist (H x) x₀ < ε / 2 := hxU.1.1
      calc dist (h (H x)) (H x) ≤ dist (h (H x)) x₀ + dist x₀ (H x) := dist_triangle _ _ _
        _ = dist (h (H x)) x₀ + dist (H x) x₀ := by rw [dist_comm x₀]
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    · rw [hsupp (H x) hxU, dist_self]
      exact hε
  · intro y
    simp only [Homeomorph.symm_trans_apply]
    by_cases hyU : y ∈ U
    · have h1 : dist (H.symm (h.symm y)) a < ε / 2 := (hmaps_symm y hyU).1.2
      have h2 : dist (H.symm y) a < ε / 2 := hyU.1.2
      calc dist (H.symm (h.symm y)) (H.symm y)
          ≤ dist (H.symm (h.symm y)) a + dist a (H.symm y) := dist_triangle _ _ _
        _ = dist (H.symm (h.symm y)) a + dist (H.symm y) a := by rw [dist_comm a]
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    · rw [hsupp_symm y hyU, dist_self]
      exact hε

/-- Geometric-series bound for a sequence of functions whose consecutive steps are bounded by
`(1 / 2) ^ n`. -/
private lemma dist_le_two_mul_half_pow {X : Type*} [MetricSpace X]
    {f : ℕ → X → X} (hstep : ∀ n x, dist (f (n + 1) x) (f n x) ≤ (1 / 2 : ℝ) ^ n) :
    ∀ m d x, dist (f m x) (f (m + d) x) ≤ 2 * (1 / 2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ d) := by
  intro m d
  induction d with
  | zero =>
    intro x
    simp
  | succ d ih =>
    intro x
    have h1 := ih x
    have h2 : dist (f (m + d) x) (f (m + d + 1) x) ≤ (1 / 2 : ℝ) ^ (m + d) := by
      rw [dist_comm]
      exact hstep (m + d) x
    calc dist (f m x) (f (m + (d + 1)) x)
        ≤ dist (f m x) (f (m + d) x) + dist (f (m + d) x) (f (m + d + 1) x) :=
          dist_triangle _ _ _
      _ ≤ 2 * (1 / 2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ d) + (1 / 2 : ℝ) ^ (m + d) :=
          add_le_add h1 h2
      _ = 2 * (1 / 2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ (d + 1)) := by
          rw [pow_add, pow_succ]
          ring

/-- Uniform convergence of a sequence of continuous self-maps with summable `2⁻ⁿ` increments on a
complete metric space. -/
private lemma exists_uniform_limit_of_half_pow {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : ℕ → X → X} (hcont : ∀ n, Continuous (f n))
    (hstep : ∀ n x, dist (f (n + 1) x) (f n x) ≤ (1 / 2 : ℝ) ^ n) :
    ∃ g : X → X, Continuous g ∧
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) ∧
      (∀ m x, dist (f m x) (g x) ≤ 2 * (1 / 2 : ℝ) ^ m) := by
  have hbound : ∀ m n x, m ≤ n → dist (f m x) (f n x) ≤ 2 * (1 / 2 : ℝ) ^ m := by
    intro m n x hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have h := dist_le_two_mul_half_pow hstep m d x
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ d := by positivity
    have hmpos : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ m := by positivity
    nlinarith
  have hcauchy : ∀ x : X, CauchySeq (fun n ↦ f n x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Tendsto (fun m : ℕ ↦ 2 * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 htend) (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hNlt : 2 * (1 / 2 : ℝ) ^ N < ε / 2 := by
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    have h1 : dist (f N x) (f m x) ≤ 2 * (1 / 2 : ℝ) ^ N := hbound N m x hm
    have h2 : dist (f N x) (f n x) ≤ 2 * (1 / 2 : ℝ) ^ N := hbound N n x hn
    calc dist (f m x) (f n x) ≤ dist (f m x) (f N x) + dist (f N x) (f n x) := dist_triangle _ _ _
      _ = dist (f N x) (f m x) + dist (f N x) (f n x) := by rw [dist_comm (f m x)]
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hcauchy x)
  have hlim_bound : ∀ m x, dist (f m x) (g x) ≤ 2 * (1 / 2 : ℝ) ^ m := by
    intro m x
    have htend : Tendsto (fun n ↦ dist (f m x) (f n x)) atTop (𝓝 (dist (f m x) (g x))) :=
      tendsto_const_nhds.dist (hg x)
    refine le_of_tendsto htend (Filter.eventually_atTop.2 ⟨m, fun n hn ↦ hbound m n x hn⟩)
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro x ε hε
    have htend : Tendsto (fun m : ℕ ↦ 2 * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
    obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.1 htend) (ε / 3) (by linarith)
    have hmlt : 2 * (1 / 2 : ℝ) ^ m < ε / 3 := by
      have := hm m le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    obtain ⟨δ, hδpos, hδ⟩ := (Metric.continuous_iff.1 (hcont m)) x (ε / 3) (by linarith)
    refine ⟨δ, hδpos, fun y hy ↦ ?_⟩
    have h1 : dist (g y) (f m y) ≤ 2 * (1 / 2 : ℝ) ^ m := by
      rw [dist_comm]; exact hlim_bound m y
    have h2 : dist (f m y) (f m x) < ε / 3 := hδ y hy
    have h3 : dist (f m x) (g x) ≤ 2 * (1 / 2 : ℝ) ^ m := hlim_bound m x
    calc dist (g y) (g x) ≤ dist (g y) (f m y) + dist (f m y) (g x) := dist_triangle _ _ _
      _ ≤ dist (g y) (f m y) + (dist (f m y) (f m x) + dist (f m x) (g x)) :=
          add_le_add le_rfl (dist_triangle _ _ _)
      _ < ε := by linarith
  exact ⟨g, hg_cont, hg, hlim_bound⟩

/-- State carried through the inductive back-and-forth construction. -/
private structure CDHState (X : Type*) [TopologicalSpace X] (D₁ D₂ : Set X) where
  H : X ≃ₜ X
  A : Finset X
  B : Finset X
  hAD₁ : ∀ x ∈ A, x ∈ D₁
  hBD₂ : ∀ y ∈ B, y ∈ D₂
  hmap : ∀ x, x ∈ A ↔ H x ∈ B

/-- Even back-and-forth step: absorb `a ∈ D₁` into the matched domain `A`. -/
private lemma cdh_step_even {X : Type*} [MetricSpace X] {D₁ D₂ : Set X}
    (hbump : ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        ∀ y ∈ V, ∃ h : X ≃ₜ X, h x = y ∧ ∀ z ∉ U, h z = z)
    (hD₂d : Dense D₂) (s : CDHState X D₁ D₂) {a : X} (haD₁ : a ∈ D₁) (k : ℕ) :
    ∃ s' : CDHState X D₁ D₂,
      a ∈ s'.A ∧
      (∀ x ∈ s.A, x ∈ s'.A ∧ s'.H x = s.H x) ∧
      (∀ y ∈ s.B, y ∈ s'.B ∧ s'.H.symm y = s.H.symm y) ∧
      (∀ x, dist (s'.H x) (s.H x) ≤ (1 / 2 : ℝ) ^ k) ∧
      (∀ y, dist (s'.H.symm y) (s.H.symm y) ≤ (1 / 2 : ℝ) ^ k) := by
  classical
  by_cases hmem : a ∈ s.A
  · refine ⟨s, hmem, fun x hx ↦ ⟨hx, rfl⟩, fun y hy ↦ ⟨hy, rfl⟩,
      fun x ↦ by simp, fun y ↦ by simp⟩
  · obtain ⟨H', b, hbD₂, hHa, hfix, hd1, hd2⟩ :=
      cdh_step_extend hbump s.H s.A hD₂d hmem (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k)
    refine ⟨⟨H', insert a s.A, insert b s.B,
      fun x hx ↦ by
        rcases Finset.mem_insert.1 hx with rfl | hxA
        · exact haD₁
        · exact s.hAD₁ x hxA,
      fun y hy ↦ by
        rcases Finset.mem_insert.1 hy with rfl | hyB
        · exact hbD₂
        · exact s.hBD₂ y hyB,
      fun x ↦ by
        simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hxA)
          · exact Or.inl hHa
          · rw [hfix x hxA]; exact Or.inr ((s.hmap x).1 hxA)
        · rintro (hxb | hxB)
          · exact Or.inl (H'.injective (hxb.trans hHa.symm))
          · right
            have hxA : s.H.symm (H' x) ∈ s.A := by
              rw [s.hmap, s.H.apply_symm_apply]; exact hxB
            have hEq : H' (s.H.symm (H' x)) = H' x := by
              rw [hfix _ hxA, s.H.apply_symm_apply]
            exact H'.injective hEq ▸ hxA⟩,
      Finset.mem_insert_self _ _,
      fun x hx ↦ ⟨Finset.mem_insert_of_mem hx, hfix x hx⟩,
      fun y hy ↦ ⟨Finset.mem_insert_of_mem hy, by
        have hxA : s.H.symm y ∈ s.A := by rw [s.hmap, s.H.apply_symm_apply]; exact hy
        have hEq : H' (s.H.symm y) = y := by rw [hfix _ hxA, s.H.apply_symm_apply]
        exact H'.injective (by simp [hEq])⟩,
      fun x ↦ (hd1 x).le, fun y ↦ (hd2 y).le⟩

/-- Odd back-and-forth step: absorb `b ∈ D₂` into the matched codomain `B`. -/
private lemma cdh_step_odd {X : Type*} [MetricSpace X] {D₁ D₂ : Set X}
    (hbump : ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        ∀ y ∈ V, ∃ h : X ≃ₜ X, h x = y ∧ ∀ z ∉ U, h z = z)
    (hD₁d : Dense D₁) (s : CDHState X D₁ D₂) {b : X} (hbD₂ : b ∈ D₂) (k : ℕ) :
    ∃ s' : CDHState X D₁ D₂,
      b ∈ s'.B ∧
      (∀ x ∈ s.A, x ∈ s'.A ∧ s'.H x = s.H x) ∧
      (∀ y ∈ s.B, y ∈ s'.B ∧ s'.H.symm y = s.H.symm y) ∧
      (∀ x, dist (s'.H x) (s.H x) ≤ (1 / 2 : ℝ) ^ k) ∧
      (∀ y, dist (s'.H.symm y) (s.H.symm y) ≤ (1 / 2 : ℝ) ^ k) := by
  classical
  by_cases hmem : b ∈ s.B
  · refine ⟨s, hmem, fun x hx ↦ ⟨hx, rfl⟩, fun y hy ↦ ⟨hy, rfl⟩,
      fun x ↦ by simp, fun y ↦ by simp⟩
  · obtain ⟨Hrev, a, haD₁, hHb, hfix, hd1, hd2⟩ :=
      cdh_step_extend hbump s.H.symm s.B hD₁d hmem (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k)
    let H' : X ≃ₜ X := Hrev.symm
    have hHa : H' a = b := Hrev.injective (by simp [H', hHb])
    have hfixA : ∀ x ∈ s.A, H' x = s.H x := fun x hxA ↦ by
      have hyB : s.H x ∈ s.B := (s.hmap x).1 hxA
      have h1 : Hrev (s.H x) = x := by rw [hfix (s.H x) hyB, s.H.symm_apply_apply]
      exact Hrev.injective (by simp [H', h1])
    refine ⟨⟨H', insert a s.A, insert b s.B,
      fun x hx ↦ by
        rcases Finset.mem_insert.1 hx with rfl | hxA
        · exact haD₁
        · exact s.hAD₁ x hxA,
      fun y hy ↦ by
        rcases Finset.mem_insert.1 hy with rfl | hyB
        · exact hbD₂
        · exact s.hBD₂ y hyB,
      fun x ↦ by
        simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hxA)
          · exact Or.inl hHa
          · rw [hfixA x hxA]; exact Or.inr ((s.hmap x).1 hxA)
        · rintro (hxb | hxB)
          · exact Or.inl (H'.injective (hxb.trans hHa.symm))
          · right
            have hyA : s.H.symm (H' x) ∈ s.A := by
              rw [s.hmap, s.H.apply_symm_apply]; exact hxB
            have hEq : H' (s.H.symm (H' x)) = H' x := by
              rw [hfixA _ hyA, s.H.apply_symm_apply]
            exact H'.injective hEq ▸ hyA⟩,
      Finset.mem_insert_self _ _,
      fun x hx ↦ ⟨Finset.mem_insert_of_mem hx, hfixA x hx⟩,
      fun y hy ↦ ⟨Finset.mem_insert_of_mem hy, by simpa [H'] using hfix y hy⟩,
      fun x ↦ (hd2 x).le, fun y ↦ (hd1 y).le⟩

/-- **Local-bump criterion for countable dense homogeneity**: every completely metrizable space
whose points can be moved arbitrarily inside every open neighborhood by autohomeomorphisms
supported in that neighborhood is countable dense homogeneous. -/
theorem cdh_of_local_bump_homeomorphs {X : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X]
    (hbump : ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        ∀ y ∈ V, ∃ h : X ≃ₜ X, h x = y ∧ ∀ z ∉ U, h z = z) :
    CountableDenseHomogeneousSpace X := by
  classical
  let _ := upgradeIsCompletelyMetrizable X
  refine ⟨fun D₁ D₂ hD₁c hD₁d hD₂c hD₂d ↦ ?_⟩
  by_cases hne : Nonempty X
  · have hD₁ne : D₁.Nonempty := hD₁d.nonempty_iff.2 hne
    have hD₂ne : D₂.Nonempty := hD₂d.nonempty_iff.2 hne
    obtain ⟨enum₁, henum₁⟩ := hD₁c.exists_eq_range hD₁ne
    obtain ⟨enum₂, henum₂⟩ := hD₂c.exists_eq_range hD₂ne
    have henum₁_mem : ∀ n, enum₁ n ∈ D₁ := fun n ↦ henum₁ ▸ ⟨n, rfl⟩
    have henum₂_mem : ∀ n, enum₂ n ∈ D₂ := fun n ↦ henum₂ ▸ ⟨n, rfl⟩
    let nextState : ℕ → CDHState X D₁ D₂ → CDHState X D₁ D₂ := fun k s ↦
      if k % 2 = 0 then (cdh_step_even hbump hD₂d s (henum₁_mem (k / 2)) k).choose
      else (cdh_step_odd hbump hD₁d s (henum₂_mem (k / 2)) k).choose
    let seq : ℕ → CDHState X D₁ D₂ :=
      Nat.rec ⟨Homeomorph.refl X, ∅, ∅, by simp, by simp, by simp⟩ nextState
    have hseq_props : ∀ k : ℕ,
        (∀ x ∈ (seq k).A, x ∈ (seq (k + 1)).A ∧ (seq (k + 1)).H x = (seq k).H x) ∧
        (∀ y ∈ (seq k).B, y ∈ (seq (k + 1)).B ∧ (seq (k + 1)).H.symm y = (seq k).H.symm y) ∧
        (∀ x, dist ((seq (k + 1)).H x) ((seq k).H x) ≤ (1 / 2 : ℝ) ^ k) ∧
        (∀ y, dist ((seq (k + 1)).H.symm y) ((seq k).H.symm y) ≤ (1 / 2 : ℝ) ^ k) := by
      intro k
      change (∀ x ∈ (seq k).A, x ∈ (nextState k (seq k)).A ∧
          (nextState k (seq k)).H x = (seq k).H x) ∧
        (∀ y ∈ (seq k).B, y ∈ (nextState k (seq k)).B ∧
          (nextState k (seq k)).H.symm y = (seq k).H.symm y) ∧
        (∀ x, dist ((nextState k (seq k)).H x) ((seq k).H x) ≤ (1 / 2 : ℝ) ^ k) ∧
        (∀ y, dist ((nextState k (seq k)).H.symm y) ((seq k).H.symm y) ≤ (1 / 2 : ℝ) ^ k)
      by_cases hpar : k % 2 = 0
      · simpa [nextState, hpar] using
          (cdh_step_even hbump hD₂d (seq k) (henum₁_mem (k / 2)) k).choose_spec.2
      · simpa [nextState, hpar] using
          (cdh_step_odd hbump hD₁d (seq k) (henum₂_mem (k / 2)) k).choose_spec.2
    have heven_mem : ∀ n : ℕ, enum₁ n ∈ (seq (2 * n + 1)).A := by
      intro n
      have hpar : (2 * n) % 2 = 0 := by omega
      have hdiv : (2 * n) / 2 = n := by omega
      change enum₁ n ∈ (nextState (2 * n) (seq (2 * n))).A
      have hspec := (cdh_step_even hbump hD₂d (seq (2 * n)) (henum₁_mem ((2 * n) / 2))
        (2 * n)).choose_spec.1
      simpa [nextState, hpar, hdiv] using hspec
    have hodd_mem : ∀ n : ℕ, enum₂ n ∈ (seq (2 * n + 2)).B := by
      intro n
      have hpar : (2 * n + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * n + 1) / 2 = n := by omega
      change enum₂ n ∈ (nextState (2 * n + 1) (seq (2 * n + 1))).B
      have hspec := (cdh_step_odd hbump hD₁d (seq (2 * n + 1)) (henum₂_mem ((2 * n + 1) / 2))
        (2 * n + 1)).choose_spec.1
      simpa [nextState, hpar, hdiv] using hspec
    obtain ⟨Hlim, hHlim_cont, hHlim_tend, hHlim_unif⟩ :=
      exists_uniform_limit_of_half_pow (f := fun k ↦ (seq k).H) (fun k ↦ (seq k).H.continuous)
        (fun k x ↦ (hseq_props k).2.2.1 x)
    obtain ⟨Glim, hGlim_cont, hGlim_tend, hGlim_unif⟩ :=
      exists_uniform_limit_of_half_pow (f := fun k ↦ (seq k).H.symm)
        (fun k ↦ (seq k).H.symm.continuous) (fun k y ↦ (hseq_props k).2.2.2 y)
    have hleft : ∀ x : X, Glim (Hlim x) = x := by
      intro x
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      have htend : Tendsto (fun m : ℕ ↦ 2 * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 htend) (ε / 2) (half_pos hε)
      have hGcont : Tendsto (fun n ↦ Glim ((seq n).H x)) atTop (𝓝 (Glim (Hlim x))) :=
        hGlim_cont.continuousAt.tendsto.comp (hHlim_tend x)
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 hGcont) (ε / 2) (half_pos hε)
      let N := max N₁ N₂
      have h1 : dist (Glim (Hlim x)) (Glim ((seq N).H x)) < ε / 2 := by
        rw [dist_comm]; exact hN₂ N (le_max_right _ _)
      have h2 : dist (Glim ((seq N).H x)) x ≤ 2 * (1 / 2 : ℝ) ^ N := by
        have := hGlim_unif N ((seq N).H x)
        rw [Homeomorph.symm_apply_apply, dist_comm] at this
        exact this
      have h3 : 2 * (1 / 2 : ℝ) ^ N < ε / 2 := by
        have := hN₁ N (le_max_left _ _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        exact this
      exact (dist_triangle (Glim (Hlim x)) (Glim ((seq N).H x)) x).trans (by linarith)
    have hright : ∀ y : X, Hlim (Glim y) = y := by
      intro y
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      have htend : Tendsto (fun m : ℕ ↦ 2 * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 htend) (ε / 2) (half_pos hε)
      have hHcont : Tendsto (fun n ↦ Hlim ((seq n).H.symm y)) atTop (𝓝 (Hlim (Glim y))) :=
        hHlim_cont.continuousAt.tendsto.comp (hGlim_tend y)
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 hHcont) (ε / 2) (half_pos hε)
      let N := max N₁ N₂
      have h1 : dist (Hlim (Glim y)) (Hlim ((seq N).H.symm y)) < ε / 2 := by
        rw [dist_comm]; exact hN₂ N (le_max_right _ _)
      have h2 : dist (Hlim ((seq N).H.symm y)) y ≤ 2 * (1 / 2 : ℝ) ^ N := by
        have := hHlim_unif N ((seq N).H.symm y)
        rw [Homeomorph.apply_symm_apply, dist_comm] at this
        exact this
      have h3 : 2 * (1 / 2 : ℝ) ^ N < ε / 2 := by
        have := hN₁ N (le_max_left _ _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        exact this
      exact (dist_triangle (Hlim (Glim y)) (Hlim ((seq N).H.symm y)) y).trans (by linarith)
    let hFinal : X ≃ₜ X :=
      { toFun := Hlim
        invFun := Glim
        left_inv := hleft
        right_inv := hright
        continuous_toFun := hHlim_cont
        continuous_invFun := hGlim_cont }
    have hstabA : ∀ k x, x ∈ (seq k).A →
        ∀ d, (seq (k + d)).H x = (seq k).H x ∧ x ∈ (seq (k + d)).A := by
      intro k x hx d
      induction d with
      | zero => exact ⟨rfl, hx⟩
      | succ d ih =>
        have hstep := (hseq_props (k + d)).1 x ih.2
        exact ⟨hstep.2.trans ih.1, hstep.1⟩
    have hstabB : ∀ k y, y ∈ (seq k).B →
        ∀ d, (seq (k + d)).H.symm y = (seq k).H.symm y ∧ y ∈ (seq (k + d)).B := by
      intro k y hy d
      induction d with
      | zero => exact ⟨rfl, hy⟩
      | succ d ih =>
        have hstep := (hseq_props (k + d)).2.1 y ih.2
        exact ⟨hstep.2.trans ih.1, hstep.1⟩
    refine ⟨hFinal, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hxD₁, rfl⟩
      rw [henum₁] at hxD₁
      obtain ⟨n, rfl⟩ := hxD₁
      have hmem : enum₁ n ∈ (seq (2 * n + 1)).A := heven_mem n
      have hlim_eq : Hlim (enum₁ n) = (seq (2 * n + 1)).H (enum₁ n) := by
        refine tendsto_nhds_unique (hHlim_tend (enum₁ n)) ?_
        refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨2 * n + 1, fun m hm ↦ ?_⟩)
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
        exact ((hstabA (2 * n + 1) (enum₁ n) hmem d).1).symm
      change Hlim (enum₁ n) ∈ D₂
      rw [hlim_eq]
      exact (seq (2 * n + 1)).hBD₂ _ (((seq (2 * n + 1)).hmap _).1 hmem)
    · intro hyD₂
      rw [henum₂] at hyD₂
      obtain ⟨n, rfl⟩ := hyD₂
      have hmem : enum₂ n ∈ (seq (2 * n + 2)).B := hodd_mem n
      have hlim_eq : Glim (enum₂ n) = (seq (2 * n + 2)).H.symm (enum₂ n) := by
        refine tendsto_nhds_unique (hGlim_tend (enum₂ n)) ?_
        refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨2 * n + 2, fun m hm ↦ ?_⟩)
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
        exact ((hstabB (2 * n + 2) (enum₂ n) hmem d).1).symm
      refine ⟨Glim (enum₂ n), ?_, hright (enum₂ n)⟩
      rw [hlim_eq]
      have hA : (seq (2 * n + 2)).H.symm (enum₂ n) ∈ (seq (2 * n + 2)).A := by
        rw [(seq (2 * n + 2)).hmap, Homeomorph.apply_symm_apply]
        exact hmem
      exact (seq (2 * n + 2)).hAD₁ _ hA
  · have _ : IsEmpty X := not_nonempty_iff.1 hne
    exact ⟨Homeomorph.refl X, by simp [eq_empty_of_isEmpty D₁, eq_empty_of_isEmpty D₂]⟩

/-- The radial tent bump function `ψ(z) = max 0 (1 - ‖z - x₀‖ / r)` on a normed space. -/
private def radialBump {E : Type*} [NormedAddCommGroup E] (x₀ : E) (r : ℝ) (z : E) : ℝ :=
  max 0 (1 - ‖z - x₀‖ / r)

private lemma continuous_radialBump {E : Type*} [NormedAddCommGroup E] (x₀ : E) (r : ℝ) :
    Continuous (radialBump x₀ r) :=
  continuous_const.max
    (continuous_const.sub ((continuous_id.sub continuous_const).norm.div_const r))

private lemma radialBump_self {E : Type*} [NormedAddCommGroup E] (x₀ : E) (r : ℝ) :
    radialBump x₀ r x₀ = 1 := by
  simp [radialBump]

private lemma radialBump_eq_zero_of_notMem_ball {E : Type*} [NormedAddCommGroup E]
    (x₀ : E) {r : ℝ} (hr : 0 < r) {z : E} (hz : z ∉ Metric.ball x₀ r) :
    radialBump x₀ r z = 0 := by
  rw [Metric.mem_ball, dist_eq_norm, not_lt] at hz
  have h1 : 1 ≤ ‖z - x₀‖ / r := (one_le_div hr).2 hz
  exact max_eq_left (by linarith)

private lemma abs_radialBump_sub_le {E : Type*} [NormedAddCommGroup E]
    (x₀ : E) {r : ℝ} (hr : 0 < r) (z w : E) :
    |radialBump x₀ r z - radialBump x₀ r w| ≤ ‖z - w‖ / r := by
  have h1 : |radialBump x₀ r z - radialBump x₀ r w| ≤
      |(1 - ‖z - x₀‖ / r) - (1 - ‖w - x₀‖ / r)| := by
    rw [radialBump, radialBump, max_comm 0, max_comm 0]
    exact abs_max_sub_max_le_abs _ _ _
  have h2 : (1 - ‖z - x₀‖ / r) - (1 - ‖w - x₀‖ / r) = (‖w - x₀‖ - ‖z - x₀‖) / r := by ring
  rw [h2, abs_div, abs_of_pos hr] at h1
  have h3 : |‖w - x₀‖ - ‖z - x₀‖| ≤ ‖z - w‖ := by
    have h4 := abs_norm_sub_norm_le (w - x₀) (z - x₀)
    have heq : (w - x₀) - (z - x₀) = w - z := by abel
    rw [heq, norm_sub_rev w z] at h4
    exact h4
  exact h1.trans (div_le_div_of_nonneg_right h3 hr.le)

/-- Banach-perturbation bump homeomorphism `z ↦ z + radialBump x₀ r z • v` on any complete real
normed space, moving `x₀` to `x₀ + v` and fixing the complement of `Metric.ball x₀ r` whenever
`‖v‖ ≤ r / 2`. -/
private def normedBumpHomeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (x₀ : E) (r : ℝ) (hr : 0 < r) (v : E) (hv : ‖v‖ ≤ r / 2) : E ≃ₜ E := by
  let f : E → E := fun z ↦ z + radialBump x₀ r z • v
  have hlip_pert : ∀ z w : E, ‖radialBump x₀ r z • v - radialBump x₀ r w • v‖ ≤
      (1 / 2 : ℝ) * ‖z - w‖ := by
    intro z w
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have h1 := abs_radialBump_sub_le x₀ hr z w
    calc |radialBump x₀ r z - radialBump x₀ r w| * ‖v‖
        ≤ (‖z - w‖ / r) * (r / 2) :=
          mul_le_mul h1 hv (norm_nonneg v) (div_nonneg (norm_nonneg _) hr.le)
      _ = (1 / 2 : ℝ) * ‖z - w‖ := by field_simp [hr.ne']
  let T : E → E → E := fun y z ↦ y - radialBump x₀ r z • v
  have hT_contr : ∀ y : E, ContractingWith (1 / 2 : ℝ≥0) (T y) := by
    intro y
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z w ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have heq : T y z - T y w = -(radialBump x₀ r z • v - radialBump x₀ r w • v) := by
      dsimp [T]; abel
    rw [heq, norm_neg]
    exact hlip_pert z w
  have _ : Nonempty E := ⟨x₀⟩
  let g : E → E := fun y ↦ (hT_contr y).fixedPoint (T y)
  have hright : ∀ y : E, f (g y) = y := fun y ↦ by
    have hfix : y - radialBump x₀ r (g y) • v = g y := (hT_contr y).fixedPoint_isFixedPt
    change g y + radialBump x₀ r (g y) • v = y
    exact (eq_add_of_sub_eq hfix).symm
  have hleft : ∀ z : E, g (f z) = z := fun z ↦ by
    have hfix : IsFixedPt (T (f z)) z := by
      change f z - radialBump x₀ r z • v = z
      dsimp [f]; abel
    exact ((hT_contr (f z)).fixedPoint_unique hfix).symm
  have hf_cont : Continuous f :=
    continuous_id.add ((continuous_radialBump x₀ r).smul continuous_const)
  have hg_cont : Continuous g := by
    refine LipschitzWith.continuous (K := 2) (LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : g y₁ = y₁ - radialBump x₀ r (g y₁) • v := ((hT_contr y₁).fixedPoint_isFixedPt).symm
    have h2 : g y₂ = y₂ - radialBump x₀ r (g y₂) • v := ((hT_contr y₂).fixedPoint_isFixedPt).symm
    have heq : g y₁ - g y₂ =
        (y₁ - y₂) - (radialBump x₀ r (g y₁) • v - radialBump x₀ r (g y₂) • v) := by
      conv_lhs => rw [h1, h2]
      abel
    have hle : ‖g y₁ - g y₂‖ ≤ ‖y₁ - y₂‖ + (1 / 2 : ℝ) * ‖g y₁ - g y₂‖ :=
      calc ‖g y₁ - g y₂‖
          = ‖(y₁ - y₂) - (radialBump x₀ r (g y₁) • v - radialBump x₀ r (g y₂) • v)‖ :=
            congrArg norm heq
        _ ≤ ‖y₁ - y₂‖ + ‖radialBump x₀ r (g y₁) • v - radialBump x₀ r (g y₂) • v‖ :=
            norm_sub_le _ _
        _ ≤ ‖y₁ - y₂‖ + (1 / 2 : ℝ) * ‖g y₁ - g y₂‖ :=
            add_le_add le_rfl (hlip_pert (g y₁) (g y₂))
    norm_num
    linarith
  exact
    { toFun := f
      invFun := g
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hf_cont
      continuous_invFun := hg_cont }

private lemma normedBumpHomeomorph_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (x₀ : E) (r : ℝ) (hr : 0 < r) (v : E) (hv : ‖v‖ ≤ r / 2) (z : E) :
    normedBumpHomeomorph x₀ r hr v hv z = z + radialBump x₀ r z • v := rfl

private lemma normedBumpHomeomorph_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (x₀ : E) (r : ℝ) (hr : 0 < r) (v : E) (hv : ‖v‖ ≤ r / 2) :
    normedBumpHomeomorph x₀ r hr v hv x₀ = x₀ + v := by
  simp [normedBumpHomeomorph_apply, radialBump_self]

private lemma normedBumpHomeomorph_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (x₀ : E) (r : ℝ) (hr : 0 < r) (v : E) (hv : ‖v‖ ≤ r / 2)
    {z : E} (hz : z ∉ Metric.ball x₀ r) :
    normedBumpHomeomorph x₀ r hr v hv z = z := by
  simp [normedBumpHomeomorph_apply, radialBump_eq_zero_of_notMem_ball x₀ hr hz]

/-- Every complete real normed space satisfies the local bump homeomorphism condition, hence is
countable dense homogeneous. -/
private theorem cdh_of_complete_normedSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : CountableDenseHomogeneousSpace E := by
  refine cdh_of_local_bump_homeomorphs fun x₀ U hUo hx₀U ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUo x₀ hx₀U
  refine ⟨Metric.ball x₀ (r / 2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr),
    (Metric.ball_subset_ball (by linarith)).trans hball, fun y hy ↦ ?_⟩
  have hv : ‖y - x₀‖ ≤ r / 2 := (dist_eq_norm y x₀ ▸ Metric.mem_ball.1 hy).le
  refine ⟨normedBumpHomeomorph x₀ r hr (y - x₀) hv, ?_, fun z hz ↦ ?_⟩
  · rw [normedBumpHomeomorph_self]; abel
  · exact normedBumpHomeomorph_eq_self x₀ r hr (y - x₀) hv (fun hzball ↦ hz (hball hzball))

/-- The Euclidean plane `ℝ × ℝ` is countable dense homogeneous. -/
theorem plane_countableDenseHomogeneous : CountableDenseHomogeneousSpace (ℝ × ℝ) :=
  cdh_of_complete_normedSpace (ℝ × ℝ)

/-- Open right half-circle `{z : Circle | 0 < (z : ℂ).re}`. -/
private def openRightHalfCircle : Set Circle := {z : Circle | 0 < (z : ℂ).re}

private lemma isOpen_openRightHalfCircle : IsOpen openRightHalfCircle :=
  isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)

/-- Homeomorphism between `Ioo (-1 : ℝ) 1` and the open right half-circle sending `0` to `1`. -/
private def openRightHalfCircleHomeomorph :
    Ioo (-1 : ℝ) 1 ≃ₜ openRightHalfCircle :=
  { toFun := fun y ↦
      ⟨⟨⟨Real.sqrt (1 - (y : ℝ) ^ 2), (y : ℝ)⟩, by
          rw [show ({ re := Real.sqrt (1 - (y : ℝ) ^ 2), im := (y : ℝ) } : ℂ) ∈
                Submonoid.unitSphere ℂ ↔
              ‖({ re := Real.sqrt (1 - (y : ℝ) ^ 2), im := (y : ℝ) } : ℂ)‖ = 1 by
            simp [Submonoid.unitSphere]]
          rw [Complex.norm_def, Complex.normSq_mk]
          have hnn : 0 ≤ 1 - (y : ℝ) ^ 2 := by nlinarith [y.property.1, y.property.2]
          have hsq : Real.sqrt (1 - (y : ℝ) ^ 2) * Real.sqrt (1 - (y : ℝ) ^ 2) =
              1 - (y : ℝ) ^ 2 := Real.mul_self_sqrt hnn
          rw [show Real.sqrt (1 - (y : ℝ) ^ 2) * Real.sqrt (1 - (y : ℝ) ^ 2) +
              (y : ℝ) * (y : ℝ) = 1 by nlinarith, Real.sqrt_one]⟩,
        Real.sqrt_pos.2 (by nlinarith [y.property.1, y.property.2])⟩
    invFun := fun z ↦
      ⟨(z.val : ℂ).im, by
        have hre : 0 < (z.val : ℂ).re := z.property
        have hnorm : (z.val : ℂ).re ^ 2 + (z.val : ℂ).im ^ 2 = 1 := by
          have := Circle.normSq_coe z.val
          rw [Complex.normSq_apply] at this
          nlinarith [this]
        have him_sq : (z.val : ℂ).im ^ 2 < 1 := by nlinarith
        exact ⟨by nlinarith, by nlinarith⟩⟩
    left_inv := fun y ↦ Subtype.ext rfl
    right_inv := fun z ↦ by
      apply Subtype.ext
      apply Subtype.ext
      apply Complex.ext
      · change Real.sqrt (1 - (z.val : ℂ).im ^ 2) = (z.val : ℂ).re
        have hre : 0 < (z.val : ℂ).re := z.property
        have hnorm : (z.val : ℂ).re ^ 2 + (z.val : ℂ).im ^ 2 = 1 := by
          have := Circle.normSq_coe z.val
          rw [Complex.normSq_apply] at this
          nlinarith [this]
        have heq : 1 - (z.val : ℂ).im ^ 2 = (z.val : ℂ).re ^ 2 := by linarith
        rw [heq, Real.sqrt_sq hre.le]
      · rfl
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      have hre : Continuous (fun y : Ioo (-1 : ℝ) 1 ↦ Real.sqrt (1 - (y : ℝ) ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_const.sub (continuous_subtype_val.pow 2))
      exact (Complex.equivRealProdCLM.symm.continuous.comp
        (hre.prodMk continuous_subtype_val)).congr fun y ↦ Complex.ext (by simp) (by simp)
    continuous_invFun := continuous_induced_rng.2
      (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_subtype_val)) }

/-- Glue a map that is continuous on an open set `W` and equals the identity outside a closed
subset `K ⊆ W` into a globally continuous map. -/
private lemma continuous_of_eq_id_outside_closed {X : Type*} [TopologicalSpace X]
    {W K : Set X} (hWo : IsOpen W) (hKc : IsClosed K) (hKW : K ⊆ W)
    {f : X → X} (hcontW : ContinuousOn f W) (hsupp : ∀ x ∉ K, f x = x) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hxW : x ∈ W
  · exact hcontW.continuousAt (hWo.mem_nhds hxW)
  · have hxKc : x ∈ Kᶜ := fun hxK ↦ hxW (hKW hxK)
    refine continuousAt_id.congr ?_
    filter_upwards [hKc.isOpen_compl.mem_nhds hxKc] with y hy
    exact (hsupp y hy).symm

/-- Open coordinate neighborhood of `(1, 1)` on the torus `Circle × Circle`. -/
private def torusChartDomain : Set (Circle × Circle) :=
  openRightHalfCircle ×ˢ openRightHalfCircle

private lemma isOpen_torusChartDomain : IsOpen torusChartDomain :=
  isOpen_openRightHalfCircle.prod isOpen_openRightHalfCircle

/-- Local chart `(-1, 1) × (-1, 1) ≃ₜ torusChartDomain` sending `(0, 0)` to `(1, 1)`. -/
private def torusChartHomeomorph :
    (Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1) ≃ₜ torusChartDomain :=
  (openRightHalfCircleHomeomorph.prodCongr openRightHalfCircleHomeomorph).trans
    (Homeomorph.Set.prod openRightHalfCircle openRightHalfCircle).symm

/-- Total extension of `torusChartHomeomorph` to `ℝ × ℝ`, equal to `(1, 1)` outside the box. -/
private def torusChart (q : ℝ × ℝ) : Circle × Circle :=
  if h : q.1 ∈ Ioo (-1 : ℝ) 1 ∧ q.2 ∈ Ioo (-1 : ℝ) 1 then
    (torusChartHomeomorph (⟨q.1, h.1⟩, ⟨q.2, h.2⟩)).val
  else (1, 1)

private lemma continuousOn_torusChart :
    ContinuousOn torusChart (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let eDom : (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 : Set (ℝ × ℝ)) →
      (Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1) :=
    fun q ↦ (⟨q.val.1, q.property.1⟩, ⟨q.val.2, q.property.2⟩)
  have heDom : Continuous eDom :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  refine (continuous_subtype_val.comp (torusChartHomeomorph.continuous.comp heDom)).congr fun q ↦ ?_
  change (torusChartHomeomorph (eDom q)).val = torusChart q.val
  dsimp only [torusChart, eDom]
  rw [dite_eq_left ⟨q.property.1, q.property.2⟩]

private lemma torusChart_apply {a : ℝ × ℝ} (ha : a.1 ∈ Ioo (-1 : ℝ) 1 ∧ a.2 ∈ Ioo (-1 : ℝ) 1) :
    torusChart a = (torusChartHomeomorph (⟨a.1, ha.1⟩, ⟨a.2, ha.2⟩)).val := by
  dsimp only [torusChart]
  rw [dite_eq_left ha]

private lemma torusChart_mem_domain {a : ℝ × ℝ}
    (ha : a.1 ∈ Ioo (-1 : ℝ) 1 ∧ a.2 ∈ Ioo (-1 : ℝ) 1) :
    torusChart a ∈ torusChartDomain := by
  rw [torusChart_apply ha]; exact (torusChartHomeomorph _).property

/-- Local bump homeomorphism at `(1, 1)` on the torus `Circle × Circle`. -/
private lemma torus_local_bump_one (U₀ : Set (Circle × Circle)) (hU₀o : IsOpen U₀)
    (h1U₀ : ((1, 1) : Circle × Circle) ∈ U₀) :
    ∃ V₀ : Set (Circle × Circle), IsOpen V₀ ∧ ((1, 1) : Circle × Circle) ∈ V₀ ∧ V₀ ⊆ U₀ ∧
      ∀ y ∈ V₀, ∃ h₀ : (Circle × Circle) ≃ₜ (Circle × Circle),
        h₀ (1, 1) = y ∧ ∀ z ∉ U₀, h₀ z = z := by
  classical
  let W := torusChartDomain
  have hWo : IsOpen W := isOpen_torusChartDomain
  let Φ := torusChartHomeomorph
  let zeroPt : Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 :=
    (⟨0, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩)
  have hΦ0 : (Φ zeroPt).val = (1, 1) := by
    apply Prod.ext <;> apply Subtype.ext <;> apply Complex.ext
    · change Real.sqrt (1 - (0 : ℝ) ^ 2) = 1; norm_num
    · rfl
    · change Real.sqrt (1 - (0 : ℝ) ^ 2) = 1; norm_num
    · rfl
  let inc : (Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1) → (ℝ × ℝ) := fun q ↦ (q.1.val, q.2.val)
  let chart := torusChart
  have hchart_on : ContinuousOn chart (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := continuousOn_torusChart
  have h1W : ((1, 1) : Circle × Circle) ∈ W := by
    rw [← hΦ0]; exact (Φ zeroPt).property
  have hU₀W : IsOpen (Φ ⁻¹' (Subtype.val ⁻¹' (U₀ ∩ W))) :=
    ((hU₀o.inter hWo).preimage continuous_subtype_val).preimage Φ.continuous
  have h0in : zeroPt ∈ Φ ⁻¹' (Subtype.val ⁻¹' (U₀ ∩ W)) := by
    change (Φ zeroPt).val ∈ U₀ ∩ W
    rw [hΦ0]
    exact ⟨h1U₀, h1W⟩
  have hnhd : (Φ ⁻¹' (Subtype.val ⁻¹' (U₀ ∩ W))) ∈ 𝓝 zeroPt := hU₀W.mem_nhds h0in
  rw [Metric.mem_nhds_iff] at hnhd
  obtain ⟨r₀, hr₀pos, hr₀⟩ := hnhd
  let r : ℝ := min (r₀ / 2) (1 / 2)
  have hrpos : 0 < r := lt_min (half_pos hr₀pos) (by norm_num)
  have hr_lt_r0 : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀pos)
  have hr_le_half : r ≤ 1 / 2 := min_le_right _ _
  have hclosed_in_box : ∀ q : ℝ × ℝ, q ∈ Metric.closedBall (0 : ℝ × ℝ) r →
      q.1 ∈ Ioo (-1 : ℝ) 1 ∧ q.2 ∈ Ioo (-1 : ℝ) 1 := by
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hq
    have h1 : |q.1| ≤ r := (le_max_left _ _).trans hq
    have h2 : |q.2| ≤ r := (le_max_right _ _).trans hq
    rw [abs_le] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hball_in_U0 : ∀ q : ℝ × ℝ, (hq : q ∈ Metric.closedBall (0 : ℝ × ℝ) r) →
      (Φ (⟨q.1, (hclosed_in_box q hq).1⟩, ⟨q.2, (hclosed_in_box q hq).2⟩)).val ∈ U₀ := by
    intro q hq
    let qBox : Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 :=
      (⟨q.1, (hclosed_in_box q hq).1⟩, ⟨q.2, (hclosed_in_box q hq).2⟩)
    have hdist : dist qBox zeroPt < r₀ := by
      rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq]
      rw [Metric.mem_closedBall, Prod.dist_eq] at hq
      exact lt_of_le_of_lt hq hr_lt_r0
    exact (hr₀ hdist).1
  let V_box : Set (Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1) := Metric.ball zeroPt (r / 2)
  let V₀ : Set (Circle × Circle) := Subtype.val '' (Φ '' V_box)
  have hV₀o : IsOpen V₀ := hWo.isOpenMap_subtype_val _ (Φ.isOpenMap _ Metric.isOpen_ball)
  have h1V₀ : ((1, 1) : Circle × Circle) ∈ V₀ :=
    ⟨Φ zeroPt, ⟨zeroPt, Metric.mem_ball_self (half_pos hrpos), rfl⟩, hΦ0⟩
  have hV₀_sub : V₀ ⊆ U₀ := by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    have hmem : inc q ∈ Metric.closedBall (0 : ℝ × ℝ) r := by
      rw [Metric.mem_closedBall, Prod.dist_eq]
      rw [Metric.mem_ball, Prod.dist_eq] at hq
      exact (hq.le).trans (by linarith)
    exact hball_in_U0 (inc q) hmem
  refine ⟨V₀, hV₀o, h1V₀, hV₀_sub, ?_⟩
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  have hv : ‖inc q‖ ≤ r / 2 := by
    rw [Metric.mem_ball, Prod.dist_eq] at hq
    have hle : max (dist q.1.val 0) (dist q.2.val 0) ≤ r / 2 := hq.le
    simpa [inc, Prod.norm_def, Real.dist_eq] using hle
  let hE : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := normedBumpHomeomorph (0 : ℝ × ℝ) r hrpos (inc q) hv
  have hE_supp : ∀ z : ℝ × ℝ, z ∉ Metric.ball (0 : ℝ × ℝ) r → hE z = z := fun z hz ↦
    normedBumpHomeomorph_eq_self (0 : ℝ × ℝ) r hrpos (inc q) hv hz
  have hE_props := homeomorph_support_props hE hE_supp
  have hE_box : ∀ z : ℝ × ℝ, z.1 ∈ Ioo (-1 : ℝ) 1 ∧ z.2 ∈ Ioo (-1 : ℝ) 1 →
      (hE z).1 ∈ Ioo (-1 : ℝ) 1 ∧ (hE z).2 ∈ Ioo (-1 : ℝ) 1 := by
    intro z hz
    by_cases hzb : z ∈ Metric.ball (0 : ℝ × ℝ) r
    · exact hclosed_in_box (hE z) (Metric.ball_subset_closedBall (hE_props.2.1 z hzb))
    · rw [hE_supp z hzb]; exact hz
  have hEsymm_box : ∀ z : ℝ × ℝ, z.1 ∈ Ioo (-1 : ℝ) 1 ∧ z.2 ∈ Ioo (-1 : ℝ) 1 →
      (hE.symm z).1 ∈ Ioo (-1 : ℝ) 1 ∧ (hE.symm z).2 ∈ Ioo (-1 : ℝ) 1 := by
    intro z hz
    by_cases hzb : z ∈ Metric.ball (0 : ℝ × ℝ) r
    · exact hclosed_in_box (hE.symm z) (Metric.ball_subset_closedBall (hE_props.2.2 z hzb))
    · rw [hE_props.1 z hzb]; exact hz
  let h₀Fun : (Circle × Circle) → (Circle × Circle) := fun z ↦
    if hz : z ∈ W then chart (hE (inc (Φ.symm ⟨z, hz⟩))) else z
  let h₀Inv : (Circle × Circle) → (Circle × Circle) := fun z ↦
    if hz : z ∈ W then chart (hE.symm (inc (Φ.symm ⟨z, hz⟩))) else z
  have hchart_val : ∀ (a : ℝ × ℝ) (ha : a.1 ∈ Ioo (-1 : ℝ) 1 ∧ a.2 ∈ Ioo (-1 : ℝ) 1),
      chart a = (Φ (⟨a.1, ha.1⟩, ⟨a.2, ha.2⟩)).val := fun _ ha ↦ torusChart_apply ha
  have hchart_memW : ∀ (a : ℝ × ℝ), a.1 ∈ Ioo (-1 : ℝ) 1 ∧ a.2 ∈ Ioo (-1 : ℝ) 1 →
      chart a ∈ W := fun _ ha ↦ torusChart_mem_domain ha
  have hinc_Φsymm : ∀ (a : ℝ × ℝ) (ha : a.1 ∈ Ioo (-1 : ℝ) 1 ∧ a.2 ∈ Ioo (-1 : ℝ) 1),
      inc (Φ.symm ⟨chart a, hchart_memW a ha⟩) = a := fun a ha ↦ by
    have hsub : (⟨chart a, hchart_memW a ha⟩ : W) = Φ (⟨a.1, ha.1⟩, ⟨a.2, ha.2⟩) :=
      Subtype.ext (hchart_val a ha)
    rw [hsub, Φ.symm_apply_apply]
  have hleft0 : ∀ z, h₀Inv (h₀Fun z) = z := by
    intro z
    by_cases hz : z ∈ W
    · have hbox0 : (inc (Φ.symm ⟨z, hz⟩)).1 ∈ Ioo (-1 : ℝ) 1 ∧
          (inc (Φ.symm ⟨z, hz⟩)).2 ∈ Ioo (-1 : ℝ) 1 :=
        ⟨(Φ.symm ⟨z, hz⟩).1.property, (Φ.symm ⟨z, hz⟩).2.property⟩
      have hbox1 := hE_box _ hbox0
      have hmem1 : chart (hE (inc (Φ.symm ⟨z, hz⟩))) ∈ W := hchart_memW _ hbox1
      simp only [h₀Fun, h₀Inv, hz, ↓reduceDIte, hmem1]
      rw [hinc_Φsymm _ hbox1, hE.symm_apply_apply, hchart_val _ hbox0]
      change (Φ (Φ.symm ⟨z, hz⟩)).val = z
      rw [Φ.apply_symm_apply]
    · simp [h₀Fun, h₀Inv, hz]
  have hright0 : ∀ z, h₀Fun (h₀Inv z) = z := by
    intro z
    by_cases hz : z ∈ W
    · have hbox0 : (inc (Φ.symm ⟨z, hz⟩)).1 ∈ Ioo (-1 : ℝ) 1 ∧
          (inc (Φ.symm ⟨z, hz⟩)).2 ∈ Ioo (-1 : ℝ) 1 :=
        ⟨(Φ.symm ⟨z, hz⟩).1.property, (Φ.symm ⟨z, hz⟩).2.property⟩
      have hbox1 := hEsymm_box _ hbox0
      have hmem1 : chart (hE.symm (inc (Φ.symm ⟨z, hz⟩))) ∈ W := hchart_memW _ hbox1
      simp only [h₀Fun, h₀Inv, hz, ↓reduceDIte, hmem1]
      rw [hinc_Φsymm _ hbox1, hE.apply_symm_apply, hchart_val _ hbox0]
      change (Φ (Φ.symm ⟨z, hz⟩)).val = z
      rw [Φ.apply_symm_apply]
    · simp [h₀Fun, h₀Inv, hz]
  let K : Set (Circle × Circle) := chart '' Metric.closedBall (0 : ℝ × ℝ) r
  have hKc : IsClosed K := by
    have hcmp : IsCompact (Metric.closedBall (0 : ℝ × ℝ) r) := isCompact_closedBall _ _
    have hsub : Metric.closedBall (0 : ℝ × ℝ) r ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 :=
      fun a ha ↦ hclosed_in_box a ha
    exact (hcmp.image_of_continuousOn (hchart_on.mono hsub)).isClosed
  have hKW : K ⊆ W := by rintro _ ⟨a, ha, rfl⟩; exact hchart_memW a (hclosed_in_box a ha)
  have hKU₀ : K ⊆ U₀ := by
    rintro _ ⟨a, ha, rfl⟩
    rw [hchart_val a (hclosed_in_box a ha)]; exact hball_in_U0 a ha
  have hsupp_K : ∀ z ∉ K, h₀Fun z = z := by
    intro z hzK
    by_cases hz : z ∈ W
    · have hnotball : inc (Φ.symm ⟨z, hz⟩) ∉ Metric.ball (0 : ℝ × ℝ) r := by
        intro hball
        apply hzK
        refine ⟨inc (Φ.symm ⟨z, hz⟩), Metric.ball_subset_closedBall hball, ?_⟩
        have hbox0 : (inc (Φ.symm ⟨z, hz⟩)).1 ∈ Ioo (-1 : ℝ) 1 ∧
            (inc (Φ.symm ⟨z, hz⟩)).2 ∈ Ioo (-1 : ℝ) 1 :=
          ⟨(Φ.symm ⟨z, hz⟩).1.property, (Φ.symm ⟨z, hz⟩).2.property⟩
        rw [hchart_val _ hbox0]
        change (Φ (Φ.symm ⟨z, hz⟩)).val = z
        rw [Φ.apply_symm_apply]
      simp only [h₀Fun, hz, ↓reduceDIte, hE_supp _ hnotball]
      have hbox0 : (inc (Φ.symm ⟨z, hz⟩)).1 ∈ Ioo (-1 : ℝ) 1 ∧
          (inc (Φ.symm ⟨z, hz⟩)).2 ∈ Ioo (-1 : ℝ) 1 :=
        ⟨(Φ.symm ⟨z, hz⟩).1.property, (Φ.symm ⟨z, hz⟩).2.property⟩
      rw [hchart_val _ hbox0]
      change (Φ (Φ.symm ⟨z, hz⟩)).val = z
      rw [Φ.apply_symm_apply]
    · simp [h₀Fun, hz]
  have hsupp_Kinv : ∀ z ∉ K, h₀Inv z = z := fun z hzK ↦ by
    calc h₀Inv z = h₀Inv (h₀Fun z) := by rw [hsupp_K z hzK]
      _ = z := hleft0 z
  have hinc_cont : Continuous inc :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hcontW_fwd : ContinuousOn h₀Fun W := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous (fun z : W ↦ hE (inc (Φ.symm z))) :=
      hE.continuous.comp (hinc_cont.comp Φ.symm.continuous)
    refine (hchart_on.comp_continuous h1 fun z ↦ hE_box _
      ⟨(Φ.symm z).1.property, (Φ.symm z).2.property⟩).congr fun z ↦ ?_
    simp [h₀Fun, z.property]
  have hcontW_inv : ContinuousOn h₀Inv W := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous (fun z : W ↦ hE.symm (inc (Φ.symm z))) :=
      hE.symm.continuous.comp (hinc_cont.comp Φ.symm.continuous)
    refine (hchart_on.comp_continuous h1 fun z ↦ hEsymm_box _
      ⟨(Φ.symm z).1.property, (Φ.symm z).2.property⟩).congr fun z ↦ ?_
    simp [h₀Inv, z.property]
  let h₀ : (Circle × Circle) ≃ₜ (Circle × Circle) :=
    { toFun := h₀Fun
      invFun := h₀Inv
      left_inv := hleft0
      right_inv := hright0
      continuous_toFun := continuous_of_eq_id_outside_closed hWo hKc hKW hcontW_fwd hsupp_K
      continuous_invFun := continuous_of_eq_id_outside_closed hWo hKc hKW hcontW_inv hsupp_Kinv }
  refine ⟨h₀, ?_, fun z hzU₀ ↦ hsupp_K z (fun hzK ↦ hzU₀ (hKU₀ hzK))⟩
  change h₀Fun (1, 1) = (Φ q).val
  simp only [h₀Fun, h1W, ↓reduceDIte]
  have hsub : (⟨(1, 1), h1W⟩ : W) = Φ zeroPt := Subtype.ext hΦ0.symm
  rw [hsub, Φ.symm_apply_apply]
  change chart (hE (0 : ℝ × ℝ)) = (Φ q).val
  have hE0 : hE (0 : ℝ × ℝ) = inc q := by
    simpa [hE] using normedBumpHomeomorph_self (0 : ℝ × ℝ) r hrpos (inc q) hv
  rw [hE0, hchart_val (inc q) ⟨q.1.property, q.2.property⟩]

/-- The torus `Circle × Circle` is countable dense homogeneous. -/
theorem torus_countableDenseHomogeneous : CountableDenseHomogeneousSpace (Circle × Circle) := by
  refine cdh_of_local_bump_homeomorphs fun p₀ U hUo hp₀U ↦ ?_
  let trans : (Circle × Circle) ≃ₜ (Circle × Circle) := Homeomorph.mulLeft p₀
  let U₀ : Set (Circle × Circle) := trans ⁻¹' U
  have hU₀o : IsOpen U₀ := hUo.preimage trans.continuous
  have h1U₀ : ((1, 1) : Circle × Circle) ∈ U₀ := by
    change p₀ * (1, 1) ∈ U
    simpa [Prod.mk_one_one] using hp₀U
  obtain ⟨V₀, hV₀o, h1V₀, hV₀U₀, hV₀bump⟩ := torus_local_bump_one U₀ hU₀o h1U₀
  refine ⟨trans '' V₀, trans.isOpenMap _ hV₀o,
    ⟨(1, 1), h1V₀, by change p₀ * (1, 1) = p₀; simp [Prod.mk_one_one]⟩,
    by rintro _ ⟨z, hz, rfl⟩; exact hV₀U₀ hz, fun y ⟨y₀, hy₀, hy⟩ ↦ ?_⟩
  subst hy
  obtain ⟨h₀, hh₀1, hh₀supp⟩ := hV₀bump y₀ hy₀
  refine ⟨trans.symm.trans (h₀.trans trans), ?_, fun z hzU ↦ ?_⟩
  · simp only [Homeomorph.trans_apply]
    have hsymm : trans.symm p₀ = (1, 1) := by
      apply trans.injective
      rw [trans.apply_symm_apply]
      change p₀ = p₀ * (1, 1)
      simp [Prod.mk_one_one]
    rw [hsymm, hh₀1]
  · simp only [Homeomorph.trans_apply]
    have hnotU₀ : trans.symm z ∉ U₀ := fun hmem ↦ hzU (by simpa [U₀] using hmem)
    rw [hh₀supp (trans.symm z) hnotU₀, trans.apply_symm_apply]

/-- The countable real power `ℕ → ℝ` is countable dense homogeneous. -/
theorem realPower_countableDenseHomogeneous : CountableDenseHomogeneousSpace (ℕ → ℝ) := by
  refine cdh_of_local_bump_homeomorphs fun x₀ U hUo hx₀U ↦ ?_
  have hmem : U ∈ 𝓝 x₀ := hUo.mem_nhds hx₀U
  rw [nhds_pi, Filter.mem_pi'] at hmem
  obtain ⟨s, t, ht, htsub⟩ := hmem
  have hrad : ∀ i : ℕ, i ∈ s → ∃ r : ℝ, 0 < r ∧ Metric.ball (x₀ i) r ⊆ t i := fun i _ ↦
    Metric.mem_nhds_iff.1 (ht i)
  let N : ℕ := s.sup id + 1
  have hltN : ∀ i ∈ s, i < N := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hpick : ∀ i : Fin N, ∃ r : ℝ, 0 < r ∧ (i.val ∈ s → Metric.ball (x₀ i.val) r ⊆ t i.val) := by
    intro i
    by_cases hi : i.val ∈ s
    · obtain ⟨r, hr, hsub⟩ := hrad i.val hi
      exact ⟨r, hr, fun _ ↦ hsub⟩
    · exact ⟨1, zero_lt_one, fun h ↦ (hi h).elim⟩
  choose rvec hrpos hrsub using hpick
  let r : ℝ := (Finset.univ.image rvec : Finset ℝ).min'
    ⟨rvec ⟨0, Nat.succ_pos _⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hr_pos : 0 < r := by
    have hr_mem : r ∈ (Finset.univ.image rvec : Finset ℝ) := Finset.min'_mem _ _
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hr_mem
    exact hi ▸ hrpos i
  have hr_le : ∀ i : Fin N, r ≤ rvec i := fun i ↦
    Finset.min'_le (Finset.univ.image rvec : Finset ℝ) (rvec i)
      (Finset.mem_image_of_mem rvec (Finset.mem_univ i))
  let proj : (ℕ → ℝ) → (Fin N → ℝ) := fun z i ↦ z i.val
  have hproj_cont : Continuous proj := continuous_pi fun i ↦ continuous_apply i.val
  have hB_sub : {z : ℕ → ℝ | proj z ∈ Metric.ball (proj x₀) r} ⊆ U := by
    intro z hz
    change proj z ∈ Metric.ball (proj x₀) r at hz
    apply htsub
    intro i hi
    have hiN : i < N := hltN i hi
    apply hrsub ⟨i, hiN⟩ hi
    rw [Metric.mem_ball] at hz ⊢
    exact ((dist_le_pi_dist (proj z) (proj x₀) ⟨i, hiN⟩).trans_lt hz).trans_le (hr_le ⟨i, hiN⟩)
  let V : Set (ℕ → ℝ) := proj ⁻¹' Metric.ball (proj x₀) (r / 2)
  have hVo : IsOpen V := Metric.isOpen_ball.preimage hproj_cont
  have hx₀V : x₀ ∈ V := Metric.mem_ball_self (half_pos hr_pos)
  have hVU : V ⊆ U := fun z hz ↦ hB_sub (Metric.ball_subset_ball (by linarith) hz)
  refine ⟨V, hVo, hx₀V, hVU, fun y hy ↦ ?_⟩
  let v : Fin N → ℝ := proj y - proj x₀
  have hv : ‖v‖ ≤ r / 2 := (dist_eq_norm (proj y) (proj x₀) ▸ Metric.mem_ball.1 hy).le
  let hFin : (Fin N → ℝ) ≃ₜ (Fin N → ℝ) := normedBumpHomeomorph (proj x₀) r hr_pos v hv
  let ψ : (Fin N → ℝ) → ℝ := radialBump (proj x₀) r
  let hFun : (ℕ → ℝ) → (ℕ → ℝ) := fun z k ↦
    if hk : k < N then hFin (proj z) ⟨k, hk⟩
    else z k + ψ (proj z) * (y k - x₀ k)
  let hInv : (ℕ → ℝ) → (ℕ → ℝ) := fun w k ↦
    if hk : k < N then hFin.symm (proj w) ⟨k, hk⟩
    else w k - ψ (hFin.symm (proj w)) * (y k - x₀ k)
  have hproj_fwd : ∀ z, proj (hFun z) = hFin (proj z) := fun z ↦ funext fun i ↦ by
    simp [proj, hFun, i.isLt]
  have hproj_inv : ∀ w, proj (hInv w) = hFin.symm (proj w) := fun w ↦ funext fun i ↦ by
    simp [proj, hInv, i.isLt]
  let h : (ℕ → ℝ) ≃ₜ (ℕ → ℝ) :=
    { toFun := hFun
      invFun := hInv
      left_inv := fun z ↦ funext fun k ↦ by
        by_cases hk : k < N
        · simp [hInv, hproj_fwd, hk, proj]
        · simp [hInv, hFun, hproj_fwd, hk]
      right_inv := fun w ↦ funext fun k ↦ by
        by_cases hk : k < N
        · simp [hFun, hproj_inv, hk, proj]
        · simp [hFun, hInv, hproj_inv, hk]
      continuous_toFun := continuous_pi fun k ↦ by
        by_cases hk : k < N
        · simp only [hFun, hk, ↓reduceDIte]
          exact (continuous_apply ⟨k, hk⟩).comp (hFin.continuous.comp hproj_cont)
        · simp only [hFun, hk, ↓reduceDIte]
          exact (continuous_apply k).add
            (((continuous_radialBump (proj x₀) r).comp hproj_cont).mul continuous_const)
      continuous_invFun := continuous_pi fun k ↦ by
        by_cases hk : k < N
        · simp only [hInv, hk, ↓reduceDIte]
          exact (continuous_apply ⟨k, hk⟩).comp (hFin.symm.continuous.comp hproj_cont)
        · simp only [hInv, hk, ↓reduceDIte]
          exact (continuous_apply k).sub
            (((continuous_radialBump (proj x₀) r).comp
              (hFin.symm.continuous.comp hproj_cont)).mul continuous_const) }
  refine ⟨h, funext fun k ↦ ?_, fun z hzU ↦ funext fun k ↦ ?_⟩
  · change hFun x₀ k = y k
    by_cases hk : k < N
    · simp only [hFun, hk, ↓reduceDIte]
      rw [normedBumpHomeomorph_self]
      change x₀ k + (y k - x₀ k) = y k
      ring
    · simp only [hFun, hk, ↓reduceDIte]
      dsimp only [ψ]
      rw [radialBump_self (proj x₀) r]
      ring
  · have hznotB : proj z ∉ Metric.ball (proj x₀) r := fun hzB ↦ hzU (hB_sub hzB)
    change hFun z k = z k
    by_cases hk : k < N
    · simp only [hFun, hk, ↓reduceDIte]
      rw [normedBumpHomeomorph_eq_self (proj x₀) r hr_pos v hv hznotB]
    · simp only [hFun, hk, ↓reduceDIte]
      dsimp only [ψ]
      rw [radialBump_eq_zero_of_notMem_ball (proj x₀) hr_pos hznotB]
      ring

end CDHFramework

/-! ### Part 2: Residual base-space facts (`CompactCubes`, interval sums, `IntervalTwoPoints`) -/

section ResidualBaseSpaces

/-- `CompactCubes` is not totally path-disconnected (it contains a copy of `[0, 1]`). -/
theorem compactCubes_not_totallyPathDisconnected :
    ¬TotallyPathDisconnectedSpace CompactCubes := by
  intro _
  let γ : Path (DisjointCubesConstruction.compactCubeMk 0 (fun _ ↦ 0))
      (DisjointCubesConstruction.compactCubeMk 0 (fun _ ↦ 1)) :=
    { toFun := fun t ↦ DisjointCubesConstruction.compactCubeMk 0 (fun _ ↦ t)
      continuous_toFun :=
        (CompactCubes.isClosedEmbedding_cube 0).continuous.comp
          (continuous_pi fun _ ↦ continuous_id)
      source' := rfl
      target' := rfl }
  have h01 := TotallyPathDisconnectedSpace.eq_of_joined _ _ ⟨γ⟩
  have hf := (CompactCubes.isClosedEmbedding_cube 0).injective h01
  exact zero_ne_one (congrFun hf 0)

/-- General obstruction to countable dense homogeneity: a separable `T₁` space with a nonempty
finite set of non-isolated points preserved by every autohomeomorphism is not CDH. -/
private theorem not_cdh_of_invariant_finite_nonisolated
    {X : Type*} [TopologicalSpace X] [SeparableSpace X] [T1Space X]
    (E : Set X) (hEne : E.Nonempty) (hEfin : E.Finite)
    (hEnoiso : ∀ p ∈ E, ¬IsOpen ({p} : Set X))
    (hEinv : ∀ h : X ≃ₜ X, ∀ p ∈ E, h p ∈ E) :
    ¬CountableDenseHomogeneousSpace X := by
  intro _
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
  let D₁ : Set X := D ∪ E
  let D₂ : Set X := D \ E
  have hD₁c : D₁.Countable := hDc.union hEfin.countable
  have hD₁d : Dense D₁ := hDd.mono subset_union_left
  have hD₂c : D₂.Countable := hDc.mono sdiff_subset
  have hD₂d : Dense D₂ := by
    rw [dense_iff_inter_open]
    intro U hUo hUne
    have hnot : ¬(U ⊆ E) := by
      intro hsub
      obtain ⟨x, hxU⟩ := hUne
      have hclosed : IsClosed (E \ {x}) := (hEfin.subset sdiff_subset).isClosed
      have hEq : U \ (E \ {x}) = {x} := by
        ext z
        constructor
        · rintro ⟨hzU, hz⟩
          by_contra hzx
          exact hz ⟨hsub hzU, hzx⟩
        · rintro rfl
          exact ⟨hxU, fun h ↦ h.2 rfl⟩
      have hopen : IsOpen ({x} : Set X) := hEq ▸ hUo.sdiff hclosed
      exact hEnoiso x (hsub hxU) hopen
    obtain ⟨y, hyU, hyE⟩ := not_subset.1 hnot
    obtain ⟨d, hdU, hdD⟩ := (dense_iff_inter_open.1 hDd) (U \ E) (hUo.sdiff hEfin.isClosed)
      ⟨y, hyU, hyE⟩
    exact ⟨d, hdU.1, hdD, hdU.2⟩
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out D₁ D₂ hD₁c hD₁d hD₂c hD₂d
  obtain ⟨p, hpE⟩ := hEne
  have hpD₂ : h p ∈ D₂ := hh ▸ ⟨p, Or.inr hpE, rfl⟩
  exact hpD₂.2 (hEinv h p hpE)

/-- Non-cut points of nontrivial connected components of a topological space. -/
private def nonCutEndpoints (X : Type*) [TopologicalSpace X] : Set X :=
  {p : X | ¬(connectedComponent p).Subsingleton ∧ IsPreconnected (connectedComponent p \ {p})}

private lemma homeomorph_maps_nonCutEndpoints {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X)
    {p : X} (hp : p ∈ nonCutEndpoints X) : h p ∈ nonCutEndpoints X := by
  have hcomp : h '' connectedComponent p = connectedComponent (h p) := by
    apply Subset.antisymm
    · exact (isConnected_connectedComponent.isPreconnected.image h
        h.continuous.continuousOn).subset_connectedComponent ⟨p, mem_connectedComponent, rfl⟩
    · intro y hy
      have hpre : h.symm y ∈ connectedComponent p := by
        have := (isConnected_connectedComponent.isPreconnected.image h.symm
          h.symm.continuous.continuousOn).subset_connectedComponent
          (x := p) ⟨h p, mem_connectedComponent, h.symm_apply_apply p⟩
        exact this ⟨y, hy, rfl⟩
      exact ⟨h.symm y, hpre, h.apply_symm_apply y⟩
  refine ⟨fun hsub ↦ hp.1 fun x hx y hy ↦ ?_, ?_⟩
  · exact h.injective (hsub (hcomp ▸ ⟨x, hx, rfl⟩) (hcomp ▸ ⟨y, hy, rfl⟩))
  · have hEq : connectedComponent (h p) \ {h p} = h '' (connectedComponent p \ {p}) := by
      rw [← hcomp]
      ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hne⟩
        exact ⟨x, ⟨hx, fun hEq ↦ hne (congrArg h hEq)⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, fun hEq ↦ hne (h.injective hEq)⟩
    rw [hEq]
    exact hp.2.image h h.continuous.continuousOn

private lemma connectedComponent_sum_inl {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (a : A) : connectedComponent (Sum.inl a : A ⊕ B) = Sum.inl '' connectedComponent a := by
  apply Subset.antisymm
  · have hcl : IsClopen (range (Sum.inl : A → A ⊕ B)) :=
      ⟨isClosed_range_inl, isOpen_range_inl⟩
    have hsub : connectedComponent (Sum.inl a : A ⊕ B) ⊆ range Sum.inl :=
      hcl.connectedComponent_subset ⟨a, rfl⟩
    intro x hx
    obtain ⟨a', rfl⟩ := hsub hx
    refine ⟨a', ?_, rfl⟩
    have hpre_conn : IsPreconnected (Sum.inl ⁻¹' connectedComponent (Sum.inl a : A ⊕ B)) := by
      have himg : Sum.inl '' (Sum.inl ⁻¹' connectedComponent (Sum.inl a : A ⊕ B)) =
          connectedComponent (Sum.inl a : A ⊕ B) := by
        rw [image_preimage_eq_inter_range, inter_eq_left.2 hsub]
      exact (Topology.IsOpenEmbedding.inl.isInducing.isPreconnected_image (s := _)).1
        (himg ▸ isConnected_connectedComponent.isPreconnected)
    exact hpre_conn.subset_connectedComponent mem_connectedComponent hx
  · exact (isConnected_connectedComponent.isPreconnected.image Sum.inl
      continuous_inl.continuousOn).subset_connectedComponent ⟨a, mem_connectedComponent, rfl⟩

private lemma connectedComponent_sum_inr {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (b : B) : connectedComponent (Sum.inr b : A ⊕ B) = Sum.inr '' connectedComponent b := by
  apply Subset.antisymm
  · have hcl : IsClopen (range (Sum.inr : B → A ⊕ B)) :=
      ⟨isClosed_range_inr, isOpen_range_inr⟩
    have hsub : connectedComponent (Sum.inr b : A ⊕ B) ⊆ range Sum.inr :=
      hcl.connectedComponent_subset ⟨b, rfl⟩
    intro x hx
    obtain ⟨b', rfl⟩ := hsub hx
    refine ⟨b', ?_, rfl⟩
    have hpre_conn : IsPreconnected (Sum.inr ⁻¹' connectedComponent (Sum.inr b : A ⊕ B)) := by
      have himg : Sum.inr '' (Sum.inr ⁻¹' connectedComponent (Sum.inr b : A ⊕ B)) =
          connectedComponent (Sum.inr b : A ⊕ B) := by
        rw [image_preimage_eq_inter_range, inter_eq_left.2 hsub]
      exact (Topology.IsOpenEmbedding.inr.isInducing.isPreconnected_image (s := _)).1
        (himg ▸ isConnected_connectedComponent.isPreconnected)
    exact hpre_conn.subset_connectedComponent mem_connectedComponent hx
  · exact (isConnected_connectedComponent.isPreconnected.image Sum.inr
      continuous_inr.continuousOn).subset_connectedComponent ⟨b, mem_connectedComponent, rfl⟩

private lemma nonCutEndpoints_sum {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] :
    nonCutEndpoints (A ⊕ B) = Sum.inl '' nonCutEndpoints A ∪ Sum.inr '' nonCutEndpoints B := by
  ext x
  cases x with
  | inl a =>
    simp only [nonCutEndpoints, mem_ofPred_eq, mem_union, mem_image, Sum.inl.injEq,
      exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
    rw [connectedComponent_sum_inl]
    have hsub_iff : (Sum.inl '' connectedComponent a : Set (A ⊕ B)).Subsingleton ↔
        (connectedComponent a).Subsingleton := by
      constructor
      · intro hs x hx y hy
        exact Sum.inl.inj (hs ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
      · rintro hs _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact congrArg Sum.inl (hs hx hy)
    have hdiff : (Sum.inl '' connectedComponent a : Set (A ⊕ B)) \ {Sum.inl a} =
        Sum.inl '' (connectedComponent a \ {a}) := by
      ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hne⟩
        exact ⟨x, ⟨hx, fun h ↦ hne (congrArg Sum.inl h)⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, fun h ↦ hne (Sum.inl.inj h)⟩
    rw [hsub_iff, hdiff, Topology.IsOpenEmbedding.inl.isInducing.isPreconnected_image]
  | inr b =>
    simp only [nonCutEndpoints, mem_ofPred_eq, mem_union, mem_image, reduceCtorEq, and_false,
      exists_false, Sum.inr.injEq, exists_eq_right, false_or]
    rw [connectedComponent_sum_inr]
    have hsub_iff : (Sum.inr '' connectedComponent b : Set (A ⊕ B)).Subsingleton ↔
        (connectedComponent b).Subsingleton := by
      constructor
      · intro hs x hx y hy
        exact Sum.inr.inj (hs ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
      · rintro hs _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact congrArg Sum.inr (hs hx hy)
    have hdiff : (Sum.inr '' connectedComponent b : Set (A ⊕ B)) \ {Sum.inr b} =
        Sum.inr '' (connectedComponent b \ {b}) := by
      ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hne⟩
        exact ⟨x, ⟨hx, fun h ↦ hne (congrArg Sum.inr h)⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, fun h ↦ hne (Sum.inr.inj h)⟩
    rw [hsub_iff, hdiff, Topology.IsOpenEmbedding.inr.isInducing.isPreconnected_image]

private lemma nonCutEndpoints_unitInterval : nonCutEndpoints unitInterval = {0, 1} := by
  ext t
  simp only [nonCutEndpoints, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  have hcomp : connectedComponent t = univ := PreconnectedSpace.connectedComponent_eq_univ t
  rw [hcomp, ← compl_eq_univ_sdiff]
  have hnotSub : ¬(univ : Set unitInterval).Subsingleton := fun h ↦
    zero_ne_one (h (mem_univ 0) (mem_univ 1))
  simp only [hnotSub, not_false_eq_true, true_and]
  constructor
  · intro hpc
    by_contra h
    push Not at h
    have hlt0 : (0 : unitInterval) < t := lt_of_le_of_ne t.property.1 (Ne.symm h.1)
    have hlt1 : t < (1 : unitInterval) := lt_of_le_of_ne t.property.2 h.2
    obtain ⟨x, _, hxlt, hxgt⟩ := hpc (Iio t) (Ioi t) isOpen_Iio isOpen_Ioi
      (fun x hx ↦ lt_or_gt_of_ne (Subtype.coe_ne_coe.2 hx))
      ⟨0, h.1.symm, hlt0⟩ ⟨1, h.2.symm, hlt1⟩
    exact lt_asymm hxlt hxgt
  · rintro (rfl | rfl)
    · have heq : ({(0 : unitInterval)}ᶜ : Set unitInterval) = Ioi (0 : unitInterval) := by
        ext x
        simp only [mem_compl_iff, mem_singleton_iff, mem_Ioi]
        exact ⟨fun h ↦ lt_of_le_of_ne x.property.1 (fun h' ↦ h h'.symm), fun h ↦ ne_of_gt h⟩
      rw [heq]; exact isPreconnected_Ioi
    · have heq : ({(1 : unitInterval)}ᶜ : Set unitInterval) = Iio (1 : unitInterval) := by
        ext x
        simp only [mem_compl_iff, mem_singleton_iff, mem_Iio]
        exact ⟨fun h ↦ lt_of_le_of_ne x.property.2 (fun h' ↦ h h'), fun h ↦ ne_of_lt h⟩
      rw [heq]; exact isPreconnected_Iio

private lemma nonCutEndpoints_bool : nonCutEndpoints Bool = ∅ := by
  ext b
  simp only [nonCutEndpoints, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hnot
  exfalso
  apply hnot
  have hcomp : connectedComponent b = {b} := connectedComponent_eq_singleton b
  rw [hcomp]
  exact subsingleton_singleton

private lemma unitInterval_not_isOpen_singleton (t : unitInterval) :
    ¬IsOpen ({t} : Set unitInterval) := by
  intro ho
  have hcl : IsClopen ({t} : Set unitInterval) := ⟨isClosed_singleton, ho⟩
  have huniv : ({t} : Set unitInterval) = univ := hcl.eq_univ (singleton_nonempty t)
  have h0 : (0 : unitInterval) = t := mem_singleton_iff.1 (huniv ▸ mem_univ 0)
  have h1 : (1 : unitInterval) = t := mem_singleton_iff.1 (huniv ▸ mem_univ 1)
  exact zero_ne_one (h0.trans h1.symm)

/-- The disjoint union of two closed unit intervals is not countable dense homogeneous. -/
theorem twoClosedIntervals_not_cdh :
    ¬CountableDenseHomogeneousSpace (unitInterval ⊕ unitInterval) := by
  refine not_cdh_of_invariant_finite_nonisolated (nonCutEndpoints (unitInterval ⊕ unitInterval))
    ?_ ?_ ?_ (fun h _ hp ↦ homeomorph_maps_nonCutEndpoints h hp)
  · rw [nonCutEndpoints_sum, nonCutEndpoints_unitInterval]
    exact ⟨Sum.inl 0, Or.inl ⟨0, Or.inl rfl, rfl⟩⟩
  · rw [nonCutEndpoints_sum, nonCutEndpoints_unitInterval]
    exact ((finite_singleton _).union (finite_singleton _)).image _
      |>.union (((finite_singleton _).union (finite_singleton _)).image _)
  · intro p hp hpo
    rw [nonCutEndpoints_sum, nonCutEndpoints_unitInterval] at hp
    rcases hp with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
    · apply unitInterval_not_isOpen_singleton t
      have hpre : Sum.inl ⁻¹' ({Sum.inl t} : Set (unitInterval ⊕ unitInterval)) = {t} := by
        ext s; simp
      exact hpre ▸ hpo.preimage continuous_inl
    · apply unitInterval_not_isOpen_singleton t
      have hpre : Sum.inr ⁻¹' ({Sum.inr t} : Set (unitInterval ⊕ unitInterval)) = {t} := by
        ext s; simp
      exact hpre ▸ hpo.preimage continuous_inr

/-- The disjoint union of three closed unit intervals is not countable dense homogeneous. -/
theorem threeClosedIntervals_not_cdh :
    ¬CountableDenseHomogeneousSpace ((unitInterval ⊕ unitInterval) ⊕ unitInterval) := by
  refine not_cdh_of_invariant_finite_nonisolated
    (nonCutEndpoints ((unitInterval ⊕ unitInterval) ⊕ unitInterval))
    ?_ ?_ ?_ (fun h _ hp ↦ homeomorph_maps_nonCutEndpoints h hp)
  · rw [nonCutEndpoints_sum, nonCutEndpoints_sum, nonCutEndpoints_unitInterval]
    exact ⟨Sum.inr 0, Or.inr ⟨0, Or.inl rfl, rfl⟩⟩
  · rw [nonCutEndpoints_sum, nonCutEndpoints_sum, nonCutEndpoints_unitInterval]
    have hfinI : ({(0 : unitInterval), 1} : Set unitInterval).Finite :=
      (finite_singleton _).union (finite_singleton _)
    exact ((hfinI.image _).union (hfinI.image _)).image _ |>.union (hfinI.image _)
  · intro p hp hpo
    rw [nonCutEndpoints_sum, nonCutEndpoints_sum, nonCutEndpoints_unitInterval] at hp
    rcases hp with ⟨_, ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩, rfl⟩ | ⟨t, _, rfl⟩
    · apply unitInterval_not_isOpen_singleton t
      have hpre : (Sum.inl ∘ Sum.inl) ⁻¹'
          ({Sum.inl (Sum.inl t)} : Set ((unitInterval ⊕ unitInterval) ⊕ unitInterval)) = {t} := by
        ext s; simp
      exact hpre ▸ hpo.preimage (continuous_inl.comp continuous_inl)
    · apply unitInterval_not_isOpen_singleton t
      have hpre : (Sum.inl ∘ Sum.inr) ⁻¹'
          ({Sum.inl (Sum.inr t)} : Set ((unitInterval ⊕ unitInterval) ⊕ unitInterval)) = {t} := by
        ext s; simp
      exact hpre ▸ hpo.preimage (continuous_inl.comp continuous_inr)
    · apply unitInterval_not_isOpen_singleton t
      have hpre : Sum.inr ⁻¹'
          ({Sum.inr t} : Set ((unitInterval ⊕ unitInterval) ⊕ unitInterval)) = {t} := by
        ext s; simp
      exact hpre ▸ hpo.preimage continuous_inr

/-- A closed interval together with two isolated points is not countable dense homogeneous. -/
theorem intervalTwoPoints_not_cdh :
    ¬CountableDenseHomogeneousSpace TopologyByExample.IntervalTwoPoints.Space := by
  refine not_cdh_of_invariant_finite_nonisolated
    (nonCutEndpoints TopologyByExample.IntervalTwoPoints.Space)
    ?_ ?_ ?_ (fun h _ hp ↦ homeomorph_maps_nonCutEndpoints h hp)
  · rw [nonCutEndpoints_sum, nonCutEndpoints_unitInterval, nonCutEndpoints_bool]
    exact ⟨Sum.inl 0, Or.inl ⟨0, Or.inl rfl, rfl⟩⟩
  · rw [nonCutEndpoints_sum, nonCutEndpoints_unitInterval, nonCutEndpoints_bool, image_empty,
      union_empty]
    exact ((finite_singleton _).union (finite_singleton _)).image _
  · intro p hp hpo
    rw [nonCutEndpoints_sum, nonCutEndpoints_unitInterval, nonCutEndpoints_bool, image_empty,
      union_empty] at hp
    rcases hp with ⟨t, _, rfl⟩
    apply unitInterval_not_isOpen_singleton t
    have hpre :
        Sum.inl ⁻¹' ({Sum.inl t} : Set TopologyByExample.IntervalTwoPoints.Space) = {t} := by
      ext s; simp
    exact hpre ▸ hpo.preimage continuous_inl

end ResidualBaseSpaces

end TopologyByExample.PolishSpaces

/-! ### Part 3: Compact connected strongly infinite-dimensional space `HilbertCubeWithTail` -/

namespace TopologyByExample

/-- The Hilbert cube `{0} × [0, 1]^ℕ` glued at `(0, 0)` to the closed unit interval
`[0, 1] × {0}`. -/
abbrev HilbertCubeWithTail : Type :=
  {p : unitInterval × (ℕ → unitInterval) // p.1 = 0 ∨ p.2 = 0}

namespace HilbertCubeWithTail

/-- The junction point `(0, 0)` of `HilbertCubeWithTail`. -/
def base : HilbertCubeWithTail := ⟨(0, 0), Or.inl rfl⟩

/-- Inclusion of the closed unit interval tail `[0, 1]` into `HilbertCubeWithTail`. -/
def inTail (t : unitInterval) : HilbertCubeWithTail := ⟨(t, 0), Or.inr rfl⟩

/-- Inclusion of the Hilbert cube `ℕ → unitInterval` into `HilbertCubeWithTail`. -/
def inCube (x : ℕ → unitInterval) : HilbertCubeWithTail := ⟨(0, x), Or.inl rfl⟩

/-- Retraction of `HilbertCubeWithTail` onto the tail `[0, 1]`. -/
def retTail (p : HilbertCubeWithTail) : unitInterval := p.val.1

/-- Retraction of `HilbertCubeWithTail` onto the Hilbert cube `ℕ → unitInterval`. -/
def retCube (p : HilbertCubeWithTail) : ℕ → unitInterval := p.val.2

private lemma isClosed_carrier :
    IsClosed {p : unitInterval × (ℕ → unitInterval) | p.1 = 0 ∨ p.2 = 0} :=
  (isClosed_eq continuous_fst continuous_const).union (isClosed_eq continuous_snd continuous_const)

private lemma continuous_inTail : Continuous inTail :=
  (continuous_id.prodMk continuous_const).subtype_mk _

private lemma continuous_inCube : Continuous inCube :=
  (continuous_const.prodMk continuous_id).subtype_mk _

private lemma continuous_retTail : Continuous retTail :=
  continuous_fst.comp continuous_subtype_val

private lemma continuous_retCube : Continuous retCube :=
  continuous_snd.comp continuous_subtype_val

/-- `HilbertCubeWithTail` is compact. -/
theorem compactSpace : CompactSpace HilbertCubeWithTail :=
  isCompact_iff_compactSpace.1 isClosed_carrier.isCompact

/-- `HilbertCubeWithTail` is Hausdorff. -/
theorem t2Space : T2Space HilbertCubeWithTail := inferInstance

/-- `HilbertCubeWithTail` is second-countable. -/
theorem secondCountableTopology : SecondCountableTopology HilbertCubeWithTail :=
  secondCountableTopology_induced HilbertCubeWithTail (unitInterval × (ℕ → unitInterval))
    Subtype.val

/-- `HilbertCubeWithTail` is separable. -/
theorem separableSpace : SeparableSpace HilbertCubeWithTail := by
  have _ : SecondCountableTopology HilbertCubeWithTail := secondCountableTopology
  exact inferInstance

/-- `HilbertCubeWithTail` is metrizable. -/
theorem metrizableSpace : MetrizableSpace HilbertCubeWithTail := by
  have _ : CompactSpace HilbertCubeWithTail := compactSpace
  have _ : SecondCountableTopology HilbertCubeWithTail := secondCountableTopology
  exact metrizableSpace_of_t3_secondCountable HilbertCubeWithTail

/-- `HilbertCubeWithTail` is completely metrizable. -/
theorem isCompletelyMetrizableSpace : IsCompletelyMetrizableSpace HilbertCubeWithTail := by
  have _ : CompactSpace HilbertCubeWithTail := compactSpace
  have _ : MetrizableSpace HilbertCubeWithTail := metrizableSpace
  let _ : MetricSpace HilbertCubeWithTail := metrizableSpaceMetric HilbertCubeWithTail
  exact inferInstance

/-- `HilbertCubeWithTail` is nontrivial. -/
theorem nontrivial : Nontrivial HilbertCubeWithTail :=
  ⟨⟨base, inTail 1, fun h ↦ zero_ne_one (congrArg (fun p : HilbertCubeWithTail ↦ p.val.1) h)⟩⟩

/-- `HilbertCubeWithTail` is contractible (by radial contraction to the junction point `(0, 0)`). -/
theorem contractibleSpace : ContractibleSpace HilbertCubeWithTail := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨base, ⟨{
    toFun := fun sp ↦
      ⟨(unitInterval.symm sp.1 * sp.2.val.1, fun n ↦ unitInterval.symm sp.1 * sp.2.val.2 n), by
        rcases sp.2.property with h1 | h2
        · left; simp [h1]
        · right; funext n; simp [h2]⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine ((unitInterval.continuous_symm.comp continuous_fst).mul
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk ?_
      exact continuous_pi fun n ↦ (unitInterval.continuous_symm.comp continuous_fst).mul
        ((continuous_apply n).comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
    map_zero_left := fun p ↦ by
      apply Subtype.ext
      apply Prod.ext
      · simp
      · funext n; simp
    map_one_left := fun p ↦ by
      apply Subtype.ext
      apply Prod.ext
      · simp [base]
      · funext n; simp [base] }⟩⟩

/-- Helper for `locallyConnectedSpace`: basic open boxes around the junction `(0, 0)` are
star-shaped, hence preconnected. -/
private lemma isPreconnected_basicBox_origin {p : HilbertCubeWithTail} (ht0 : p.val.1 = 0)
    (hx0 : p.val.2 = 0) {ε₀ δ₀ : ℝ} (hε₀pos : 0 < ε₀) (hδ₀pos : 0 < δ₀) (F : Finset ℕ) :
    IsPreconnected {q : HilbertCubeWithTail |
      q.val.1 ∈ Metric.ball p.val.1 ε₀ ∧ ∀ i ∈ F, q.val.2 i ∈ Metric.ball (p.val.2 i) δ₀} := by
  have hpc : IsPathConnected {q : HilbertCubeWithTail |
      q.val.1 ∈ Metric.ball p.val.1 ε₀ ∧ ∀ i ∈ F, q.val.2 i ∈ Metric.ball (p.val.2 i) δ₀} := by
    refine ⟨p, ⟨Metric.mem_ball_self hε₀pos, fun i _ ↦ Metric.mem_ball_self hδ₀pos⟩,
      fun q hq ↦ ?_⟩
    let γ : Path p q :=
      { toFun := fun s ↦ ⟨(s * q.val.1, fun n ↦ s * q.val.2 n), by
          rcases q.property with h1 | h2
          · left; simp [h1]
          · right; funext n; simp [h2]⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact (continuous_id.mul continuous_const).prodMk
            (continuous_pi fun n ↦ continuous_id.mul continuous_const)
        source' := by
          apply Subtype.ext; apply Prod.ext
          · simp [ht0]
          · funext n; simp [hx0]
        target' := by
          apply Subtype.ext; apply Prod.ext
          · simp
          · funext n; simp }
    refine ⟨γ, fun s ↦ ⟨?_, fun i hi ↦ ?_⟩⟩
    · change (s * q.val.1 : unitInterval) ∈ Metric.ball p.val.1 ε₀
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, ht0]
      have hq1 := hq.1
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, ht0] at hq1
      simp only [Set.Icc.coe_zero, sub_zero, Set.Icc.coe_mul] at hq1 ⊢
      rw [abs_of_nonneg (mul_nonneg s.property.1 q.val.1.property.1)]
      rw [abs_of_nonneg q.val.1.property.1] at hq1
      calc (s : ℝ) * (q.val.1 : ℝ) ≤ 1 * (q.val.1 : ℝ) :=
            mul_le_mul_of_nonneg_right s.property.2 q.val.1.property.1
        _ < ε₀ := by simpa using hq1
    · change (s * q.val.2 i : unitInterval) ∈ Metric.ball (p.val.2 i) δ₀
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hx0]
      have hqi := hq.2 i hi
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hx0] at hqi
      simp only [Pi.zero_apply, Set.Icc.coe_zero, sub_zero, Set.Icc.coe_mul] at hqi ⊢
      rw [abs_of_nonneg (mul_nonneg s.property.1 (q.val.2 i).property.1)]
      rw [abs_of_nonneg (q.val.2 i).property.1] at hqi
      calc (s : ℝ) * (q.val.2 i : ℝ) ≤ 1 * (q.val.2 i : ℝ) :=
            mul_le_mul_of_nonneg_right s.property.2 (q.val.2 i).property.1
        _ < δ₀ := by simpa using hqi
  exact hpc.isConnected.isPreconnected

/-- `HilbertCubeWithTail` is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace HilbertCubeWithTail := by
  classical
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro p U hU
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU
  obtain ⟨W, hWnhds, hWsub⟩ := hU
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hWnhds
  obtain ⟨W₁, hW₁, W₂, hW₂, hWprod⟩ := hWnhds
  obtain ⟨ε₀, hε₀pos, hε₀⟩ := Metric.mem_nhds_iff.1 hW₁
  rw [nhds_pi, Filter.mem_pi'] at hW₂
  obtain ⟨F, O, hO, hOsub⟩ := hW₂
  have hOball : ∀ i : ℕ, ∃ δ : ℝ, 0 < δ ∧ (i ∈ F → Metric.ball (p.val.2 i) δ ⊆ O i) := by
    intro i
    by_cases hi : i ∈ F
    · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (hO i)
      exact ⟨δ, hδ, fun _ ↦ hsub⟩
    · exact ⟨1, zero_lt_one, fun h ↦ (hi h).elim⟩
  choose δvec hδpos hδsub using hOball
  let δ₀ : ℝ := if hne : F.Nonempty then (F.image δvec : Finset ℝ).min' (hne.image _) else 1
  have hδ₀pos : 0 < δ₀ := by
    dsimp [δ₀]
    split_ifs with hne
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (Finset.min'_mem (F.image δvec : Finset ℝ) _)
      exact hi ▸ hδpos i
    · exact zero_lt_one
  have hδ₀le : ∀ i ∈ F, δ₀ ≤ δvec i := fun i hi ↦ by
    have hne : F.Nonempty := ⟨i, hi⟩
    simp only [δ₀, hne, ↓reduceDIte]
    exact Finset.min'_le (F.image δvec : Finset ℝ) (δvec i) (Finset.mem_image_of_mem δvec hi)
  have hV_mem : ∀ (ε δ : ℝ) (G : Finset ℕ), 0 < ε → 0 < δ → F ⊆ G →
      ε ≤ ε₀ → δ ≤ δ₀ →
      ({q : HilbertCubeWithTail |
        q.val.1 ∈ Metric.ball p.val.1 ε ∧ ∀ i ∈ G, q.val.2 i ∈ Metric.ball (p.val.2 i) δ} ∈ 𝓝 p) ∧
      ({q : HilbertCubeWithTail |
        q.val.1 ∈ Metric.ball p.val.1 ε ∧ ∀ i ∈ G, q.val.2 i ∈ Metric.ball (p.val.2 i) δ} ⊆ U) := by
    intro ε δ G hε hδ hFG hεle hδle
    have hopen : IsOpen {q : HilbertCubeWithTail |
        q.val.1 ∈ Metric.ball p.val.1 ε ∧ ∀ i ∈ G, q.val.2 i ∈ Metric.ball (p.val.2 i) δ} := by
      have h1 : IsOpen {q : HilbertCubeWithTail | q.val.1 ∈ Metric.ball p.val.1 ε} :=
        Metric.isOpen_ball.preimage continuous_retTail
      have h2 : IsOpen {q : HilbertCubeWithTail |
          ∀ i ∈ G, q.val.2 i ∈ Metric.ball (p.val.2 i) δ} := by
        have heq : {q : HilbertCubeWithTail | ∀ i ∈ G, q.val.2 i ∈ Metric.ball (p.val.2 i) δ} =
            ⋂ i ∈ G, {q : HilbertCubeWithTail | q.val.2 i ∈ Metric.ball (p.val.2 i) δ} := by
          ext q; simp
        rw [heq]
        exact isOpen_biInter_finset fun i _ ↦
          Metric.isOpen_ball.preimage ((continuous_apply i).comp continuous_retCube)
      exact h1.inter h2
    refine ⟨hopen.mem_nhds ⟨Metric.mem_ball_self hε, fun i _ ↦ Metric.mem_ball_self hδ⟩, ?_⟩
    intro q ⟨hq1, hq2⟩
    apply hWsub
    apply hWprod
    refine ⟨hε₀ (Metric.ball_subset_ball hεle hq1), hOsub fun i hi ↦ ?_⟩
    exact hδsub i hi (Metric.ball_subset_ball (hδle.trans (hδ₀le i hi)) (hq2 i (hFG hi)))
  -- Split into three cases: junction `(0, 0)`, strict cube `x ≠ 0`, or strict tail `t > 0`.
  by_cases ht0 : p.val.1 = 0
  · by_cases hx0 : p.val.2 = 0
    · obtain ⟨hVnhd, hVsub⟩ := hV_mem ε₀ δ₀ F hε₀pos hδ₀pos Subset.rfl le_rfl le_rfl
      exact ⟨_, hVnhd, isPreconnected_basicBox_origin ht0 hx0 hε₀pos hδ₀pos F, hVsub⟩
    · -- Case 2: `p.val.1 = 0` and `p.val.2 ≠ 0`; pick `k` with `p.val.2 k > 0`.
      have hex : ∃ k : ℕ, p.val.2 k ≠ 0 := by
        by_contra hall; push Not at hall; exact hx0 (funext hall)
      obtain ⟨k, hk⟩ := hex
      have hkpos : (0 : ℝ) < (p.val.2 k : ℝ) :=
        lt_of_le_of_ne (p.val.2 k).property.1 fun h ↦ hk (Subtype.ext h.symm)
      let G : Finset ℕ := insert k F
      let δ : ℝ := min δ₀ (p.val.2 k : ℝ)
      have hδpos' : 0 < δ := lt_min hδ₀pos hkpos
      let V : Set HilbertCubeWithTail := {q |
        q.val.1 ∈ Metric.ball p.val.1 ε₀ ∧ ∀ i ∈ G, q.val.2 i ∈ Metric.ball (p.val.2 i) δ}
      obtain ⟨hVnhd, hVsub⟩ := hV_mem ε₀ δ G hε₀pos hδpos' (Finset.subset_insert k F)
        le_rfl (min_le_left _ _)
      refine ⟨V, hVnhd, ?_, hVsub⟩
      have hpc : IsPathConnected V := by
        refine ⟨p, ⟨Metric.mem_ball_self hε₀pos, fun i _ ↦ Metric.mem_ball_self hδpos'⟩,
          fun q hq ↦ ?_⟩
        have hq1_zero : q.val.1 = 0 := by
          rcases q.property with h1 | h2
          · exact h1
          · exfalso
            have hqk := hq.2 k (Finset.mem_insert_self k F)
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, h2] at hqk
            simp only [Pi.zero_apply, Set.Icc.coe_zero, zero_sub, abs_neg,
              abs_of_pos hkpos] at hqk
            exact not_lt_of_ge (min_le_right δ₀ (p.val.2 k : ℝ)) hqk
        let γ : Path p q :=
          { toFun := fun s ↦ ⟨(0, fun n ↦
                ⟨(1 - (s : ℝ)) * (p.val.2 n : ℝ) + (s : ℝ) * (q.val.2 n : ℝ),
                  by nlinarith [s.property.1, s.property.2, (p.val.2 n).property.1,
                    (q.val.2 n).property.1],
                  by nlinarith [s.property.1, s.property.2, (p.val.2 n).property.2,
                    (q.val.2 n).property.2]⟩), Or.inl rfl⟩
            continuous_toFun := Continuous.subtype_mk
              (continuous_const.prodMk (continuous_pi fun n ↦
                Continuous.subtype_mk (by fun_prop) _)) _
            source' := by
              apply Subtype.ext; apply Prod.ext
              · exact ht0.symm
              · funext n; apply Subtype.ext; simp
            target' := by
              apply Subtype.ext; apply Prod.ext
              · exact hq1_zero.symm
              · funext n; apply Subtype.ext; simp }
        refine ⟨γ, fun s ↦ ⟨?_, fun i hi ↦ ?_⟩⟩
        · change (0 : unitInterval) ∈ Metric.ball p.val.1 ε₀
          rw [ht0]
          exact Metric.mem_ball_self hε₀pos
        · change |((1 - (s : ℝ)) * (p.val.2 i : ℝ) + (s : ℝ) * (q.val.2 i : ℝ)) -
              (p.val.2 i : ℝ)| < δ
          have hqi := hq.2 i hi
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hqi
          have hdiff : ((1 - (s : ℝ)) * (p.val.2 i : ℝ) + (s : ℝ) * (q.val.2 i : ℝ)) -
              (p.val.2 i : ℝ) = (s : ℝ) * ((q.val.2 i : ℝ) - (p.val.2 i : ℝ)) := by ring
          rw [hdiff, abs_mul, abs_of_nonneg s.property.1]
          calc (s : ℝ) * |(q.val.2 i : ℝ) - (p.val.2 i : ℝ)|
              ≤ 1 * |(q.val.2 i : ℝ) - (p.val.2 i : ℝ)| :=
                mul_le_mul_of_nonneg_right s.property.2 (abs_nonneg _)
            _ < δ := by simpa using hqi
      exact hpc.isConnected.isPreconnected
  · -- Case 3: `p.val.1 ≠ 0` (hence `p.val.2 = 0`); shrink `ε` below `p.val.1`.
    have hx0 : p.val.2 = 0 := p.property.resolve_left ht0
    have htpos : (0 : ℝ) < (p.val.1 : ℝ) :=
      lt_of_le_of_ne p.val.1.property.1 fun h ↦ ht0 (Subtype.ext h.symm)
    let ε : ℝ := min ε₀ (p.val.1 : ℝ)
    have hεpos' : 0 < ε := lt_min hε₀pos htpos
    let V : Set HilbertCubeWithTail := {q |
      q.val.1 ∈ Metric.ball p.val.1 ε ∧ ∀ i ∈ F, q.val.2 i ∈ Metric.ball (p.val.2 i) δ₀}
    obtain ⟨hVnhd, hVsub⟩ := hV_mem ε δ₀ F hεpos' hδ₀pos Subset.rfl (min_le_left _ _) le_rfl
    refine ⟨V, hVnhd, ?_, hVsub⟩
    have hpc : IsPathConnected V := by
      refine ⟨p, ⟨Metric.mem_ball_self hεpos', fun i _ ↦ Metric.mem_ball_self hδ₀pos⟩,
        fun q hq ↦ ?_⟩
      have hq2_zero : q.val.2 = 0 := by
        rcases q.property with h1 | h2
        · exfalso
          have hq1 := hq.1
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, h1] at hq1
          simp only [Set.Icc.coe_zero, zero_sub, abs_neg, abs_of_pos htpos] at hq1
          exact not_lt_of_ge (min_le_right ε₀ (p.val.1 : ℝ)) hq1
        · exact h2
      let γ : Path p q :=
        { toFun := fun s ↦ ⟨(⟨(1 - (s : ℝ)) * (p.val.1 : ℝ) + (s : ℝ) * (q.val.1 : ℝ),
              by nlinarith [s.property.1, s.property.2, p.val.1.property.1, q.val.1.property.1],
              by nlinarith [s.property.1, s.property.2, p.val.1.property.2, q.val.1.property.2]⟩,
            0), Or.inr rfl⟩
          continuous_toFun := Continuous.subtype_mk
            ((Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const) _
          source' := by
            apply Subtype.ext; apply Prod.ext
            · apply Subtype.ext; simp
            · exact hx0.symm
          target' := by
            apply Subtype.ext; apply Prod.ext
            · apply Subtype.ext; simp
            · exact hq2_zero.symm }
      refine ⟨γ, fun s ↦ ⟨?_, fun i _ ↦ ?_⟩⟩
      · change |((1 - (s : ℝ)) * (p.val.1 : ℝ) + (s : ℝ) * (q.val.1 : ℝ)) -
            (p.val.1 : ℝ)| < ε
        have hq1 := hq.1
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hq1
        have hdiff : ((1 - (s : ℝ)) * (p.val.1 : ℝ) + (s : ℝ) * (q.val.1 : ℝ)) -
            (p.val.1 : ℝ) = (s : ℝ) * ((q.val.1 : ℝ) - (p.val.1 : ℝ)) := by ring
        rw [hdiff, abs_mul, abs_of_nonneg s.property.1]
        calc (s : ℝ) * |(q.val.1 : ℝ) - (p.val.1 : ℝ)|
            ≤ 1 * |(q.val.1 : ℝ) - (p.val.1 : ℝ)| :=
              mul_le_mul_of_nonneg_right s.property.2 (abs_nonneg _)
          _ < ε := by simpa using hq1
      · change (0 : unitInterval) ∈ Metric.ball (p.val.2 i) δ₀
        rw [hx0]
        exact Metric.mem_ball_self hδ₀pos
    exact hpc.isConnected.isPreconnected

/-- `HilbertCubeWithTail` has the fixed-point property (wedge of two spaces with FPP). -/
theorem fixedPointProperty : FixedPointProperty HilbertCubeWithTail := by
  have hI : FixedPointProperty unitInterval := by
    have _ : FixedPointProperty (Fin 1 → unitInterval) :=
      PolishSpaces.fixedPointProperty_fin_unitInterval 1
    exact Homeomorph.fixedPointProperty_of_homeomorph (Homeomorph.funUnique (Fin 1) unitInterval)
  have hQ : FixedPointProperty (ℕ → unitInterval) := PolishSpaces.fixedPointProperty_hilbertCube
  refine ⟨fun f hf ↦ ?_⟩
  obtain ⟨t, ht⟩ := hI.out (retTail ∘ f ∘ inTail)
    (continuous_retTail.comp (hf.comp continuous_inTail))
  obtain ⟨x, hx⟩ := hQ.out (retCube ∘ f ∘ inCube)
    (continuous_retCube.comp (hf.comp continuous_inCube))
  change (f (inTail t)).val.1 = t at ht
  change (f (inCube x)).val.2 = x at hx
  by_cases ht0 : t = 0
  · by_cases hx0 : x = 0
    · refine ⟨base, Subtype.ext (Prod.ext ?_ ?_)⟩
      · simpa [base, inTail, ht0] using ht
      · simpa [base, inCube, hx0] using hx
    · refine ⟨inCube x, Subtype.ext (Prod.ext ?_ hx)⟩
      exact (f (inCube x)).property.resolve_right (by rwa [hx])
  · refine ⟨inTail t, Subtype.ext (Prod.ext ht ?_)⟩
    exact (f (inTail t)).property.resolve_left (by rwa [ht])

/-- `inCube` is a closed embedding of the Hilbert cube into `HilbertCubeWithTail`. -/
private lemma isClosedEmbedding_inCube : Topology.IsClosedEmbedding inCube :=
  continuous_inCube.isClosedEmbedding fun _ _ h ↦ congrArg (fun p : HilbertCubeWithTail ↦ p.val.2) h

/-- `HilbertCubeWithTail` is strongly infinite-dimensional (not Alexandroff weakly
infinite-dimensional). -/
theorem not_weaklyInfiniteDimensionalSpace :
    ¬WeaklyInfiniteDimensionalSpace HilbertCubeWithTail := fun _ ↦
  PolishSpaces.not_weaklyInfiniteDimensionalSpace_hilbertCube
    (PolishSpaces.weaklyInfiniteDimensionalSpace_of_isClosedEmbedding isClosedEmbedding_inCube)

/-- `HilbertCubeWithTail` has no countable dispersion set. -/
theorem not_hasCountableDispersionSet : ¬HasCountableDispersionSet HilbertCubeWithTail := by
  rintro ⟨D, hDc, hDtd⟩
  let π₀ : HilbertCubeWithTail → unitInterval := fun p ↦ p.val.2 0
  have hπc : (π₀ '' D).Countable := hDc.image π₀
  have hIunc : ¬(univ : Set unitInterval).Countable := fun hc ↦
    UnitInterval.not_countable_Ioo (zero_lt_one' unitInterval) (hc.mono (subset_univ _))
  have hex : ∃ a : unitInterval, a ∉ π₀ '' D := by
    by_contra hall
    push Not at hall
    exact hIunc (hπc.mono fun a _ ↦ hall a)
  obtain ⟨a, ha⟩ := hex
  let γ : unitInterval → HilbertCubeWithTail := fun s ↦ inCube (fun n ↦ if n = 0 then a else s)
  have hγ_cont : Continuous γ :=
    continuous_inCube.comp (continuous_pi fun n ↦ by
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte]; exact continuous_const
      · simp only [hn, ↓reduceIte]; exact continuous_id)
  have hsub : range γ ⊆ Dᶜ := by
    rintro _ ⟨s, rfl⟩ hmem
    exact ha ⟨γ s, hmem, by simp [π₀, γ, inCube]⟩
  have hss : (range γ).Subsingleton := hDtd _ hsub (isPreconnected_range hγ_cont)
  have h01 := hss ⟨0, rfl⟩ ⟨1, rfl⟩
  have hcoord : (0 : unitInterval) = 1 := by
    simpa [γ, inCube] using congrArg (fun p : HilbertCubeWithTail ↦ p.val.2 1) h01
  exact zero_ne_one hcoord

/-- `HilbertCubeWithTail` does not embed into `ℝ`. -/
theorem not_embeddableInRealLine : ¬EmbeddableInRealLine HilbertCubeWithTail := fun _ ↦
  not_hasCountableDispersionSet PolishSpaces.embeddableInRealLine_hasCountableDispersionSet

/-- `HilbertCubeWithTail` is not rigid (swapping the first two Hilbert-cube coordinates is a
nontrivial autohomeomorphism). -/
theorem not_rigidSpace : ¬RigidSpace HilbertCubeWithTail := by
  intro hrig
  let σ : Equiv.Perm ℕ := Equiv.swap 0 1
  let f : HilbertCubeWithTail → HilbertCubeWithTail := fun p ↦
    ⟨(p.val.1, fun n ↦ p.val.2 (σ n)), by
      rcases p.property with h1 | h2
      · exact Or.inl h1
      · right; funext n; simp [h2]⟩
  have hf_invol : ∀ p, f (f p) = p := fun p ↦ by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · funext n; simp [f, σ]
  have hf_cont : Continuous f :=
    Continuous.subtype_mk
      (continuous_retTail.prodMk (continuous_pi fun n ↦
        (continuous_apply (σ n)).comp continuous_retCube)) _
  let h : HilbertCubeWithTail ≃ₜ HilbertCubeWithTail :=
    { toFun := f
      invFun := f
      left_inv := hf_invol
      right_inv := hf_invol
      continuous_toFun := hf_cont
      continuous_invFun := hf_cont }
  have hid := hrig.out h
  let p₀ : HilbertCubeWithTail := inCube (fun n ↦ if n = 0 then 1 else 0)
  have hfix : h p₀ = p₀ := by rw [hid]; rfl
  have h01 := congrArg (fun p : HilbertCubeWithTail ↦ p.val.2 0) hfix
  simp [h, f, σ, p₀, inCube] at h01

/-- The set of cut points of a space: points whose complement is not preconnected. -/
private def cutPoints (X : Type*) [TopologicalSpace X] : Set X :=
  {p : X | ¬IsPreconnected ({p}ᶜ : Set X)}

private lemma homeomorph_image_cutPoints {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X) :
    h '' cutPoints X = cutPoints X := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ hpc
    apply hx
    have hEq : ({x}ᶜ : Set X) = h.symm '' ({h x}ᶜ : Set X) := by
      ext z
      constructor
      · intro hzx
        exact ⟨h z, fun hEq ↦ hzx (h.injective hEq), h.symm_apply_apply z⟩
      · rintro ⟨w, hwx, rfl⟩
        exact fun hEq ↦ hwx (by simpa using congrArg h hEq)
    rw [hEq]
    exact hpc.image h.symm h.symm.continuous.continuousOn
  · intro hy
    refine ⟨h.symm y, fun hpc ↦ hy ?_, h.apply_symm_apply y⟩
    have hEq : ({y}ᶜ : Set X) = h '' ({h.symm y}ᶜ : Set X) := by
      ext z
      constructor
      · intro hzy
        exact ⟨h.symm z, fun hEq ↦ hzy (by simpa using congrArg h hEq), h.apply_symm_apply z⟩
      · rintro ⟨w, hwy, rfl⟩
        exact fun hEq ↦ hwy (h.injective (by simpa using hEq))
    rw [hEq]
    exact hpc.image h h.continuous.continuousOn

private lemma mem_cutPoints_inTail {t : unitInterval} (ht1 : t ≠ 1) :
    inTail t ∈ cutPoints HilbertCubeWithTail := by
  intro hpc
  by_cases ht0 : t = 0
  · subst ht0
    let U : Set HilbertCubeWithTail := {q | q.val.1 ≠ 0}
    let V : Set HilbertCubeWithTail := {q | q.val.2 ≠ 0}
    have hUo : IsOpen U := isClosed_singleton.isOpen_compl.preimage continuous_retTail
    have hVo : IsOpen V := isClosed_singleton.isOpen_compl.preimage continuous_retCube
    have hcov : ({inTail 0}ᶜ : Set HilbertCubeWithTail) ⊆ U ∪ V := by
      intro q hq
      by_cases h1 : q.val.1 = 0
      · right
        intro h2
        exact hq (Subtype.ext (Prod.ext h1 h2))
      · exact Or.inl h1
    obtain ⟨q, _, hqU, hqV⟩ := hpc U V hUo hVo hcov
      ⟨inTail 1, fun h ↦ zero_ne_one (congrArg (fun p : HilbertCubeWithTail ↦ p.val.1) h.symm),
        one_ne_zero⟩
      ⟨inCube (fun _ ↦ 1),
        fun h ↦ zero_ne_one (congrFun (congrArg (fun p : HilbertCubeWithTail ↦ p.val.2) h.symm) 0),
        fun h ↦ one_ne_zero (congrFun h 0)⟩
    exact q.property.elim hqU hqV
  · have hlt0 : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.property.1 fun h ↦ ht0 (Subtype.ext h.symm)
    have hlt1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 fun h ↦ ht1 (Subtype.ext h)
    let U : Set HilbertCubeWithTail := {q | (q.val.1 : ℝ) < (t : ℝ)}
    let V : Set HilbertCubeWithTail := {q | (t : ℝ) < (q.val.1 : ℝ)}
    have hUo : IsOpen U :=
      isOpen_lt (continuous_subtype_val.comp continuous_retTail) continuous_const
    have hVo : IsOpen V :=
      isOpen_lt continuous_const (continuous_subtype_val.comp continuous_retTail)
    have hcov : ({inTail t}ᶜ : Set HilbertCubeWithTail) ⊆ U ∪ V := by
      intro q hq
      rcases lt_trichotomy (q.val.1 : ℝ) (t : ℝ) with h | h | h
      · exact Or.inl h
      · exfalso
        have hq1 : q.val.1 = t := Subtype.ext h
        have hq2 : q.val.2 = 0 := q.property.resolve_left (hq1 ▸ ht0)
        exact hq (Subtype.ext (Prod.ext hq1 hq2))
      · exact Or.inr h
    obtain ⟨q, _, hqU, hqV⟩ := hpc U V hUo hVo hcov
      ⟨base, fun h ↦ ht0 (congrArg (fun p : HilbertCubeWithTail ↦ p.val.1) h.symm), hlt0⟩
      ⟨inTail 1, fun h ↦ ht1 (congrArg (fun p : HilbertCubeWithTail ↦ p.val.1) h.symm), hlt1⟩
    exact lt_asymm (show (q.val.1 : ℝ) < (t : ℝ) from hqU) (show (t : ℝ) < (q.val.1 : ℝ) from hqV)

private lemma notMem_cutPoints_inTail_one :
    inTail 1 ∉ cutPoints HilbertCubeWithTail := by
  change ¬¬IsPreconnected ({inTail 1}ᶜ : Set HilbertCubeWithTail)
  rw [not_not]
  have hpc : IsPathConnected ({inTail 1}ᶜ : Set HilbertCubeWithTail) := by
    refine ⟨base, fun h ↦ zero_ne_one (congrArg (fun p : HilbertCubeWithTail ↦ p.val.1) h),
      fun q hq ↦ ?_⟩
    let γ : Path base q :=
      { toFun := fun s ↦ ⟨(s * q.val.1, fun n ↦ s * q.val.2 n), by
          rcases q.property with h1 | h2
          · left; simp [h1]
          · right; funext n; simp [h2]⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact (continuous_id.mul continuous_const).prodMk
            (continuous_pi fun n ↦ continuous_id.mul continuous_const)
        source' := by apply Subtype.ext; apply Prod.ext <;> [simp [base]; (funext n; simp [base])]
        target' := by apply Subtype.ext; apply Prod.ext <;> [simp; (funext n; simp)] }
    refine ⟨γ, fun s hEq ↦ ?_⟩
    have h1 : (s : ℝ) * (q.val.1 : ℝ) = 1 :=
      congrArg (fun p : HilbertCubeWithTail ↦ (p.val.1 : ℝ)) hEq
    have hq1_eq : (q.val.1 : ℝ) = 1 := by
      have hle : (s : ℝ) * (q.val.1 : ℝ) ≤ (q.val.1 : ℝ) := by
        nlinarith [s.property.2, q.val.1.property.1]
      linarith [q.val.1.property.2]
    have hq1 : q.val.1 = 1 := Subtype.ext hq1_eq
    have hq2 : q.val.2 = 0 := q.property.resolve_left (hq1 ▸ one_ne_zero)
    exact hq (Subtype.ext (Prod.ext hq1 hq2))
  exact hpc.isConnected.isPreconnected

private lemma notMem_cutPoints_inCube {x : ℕ → unitInterval} (hx : x ≠ 0) :
    inCube x ∉ cutPoints HilbertCubeWithTail := by
  change ¬¬IsPreconnected ({inCube x}ᶜ : Set HilbertCubeWithTail)
  rw [not_not]
  let c : ℕ → unitInterval := fun n ↦ if (x n : ℝ) < 1 / 2 then 1 else 0
  have hc_ne : ∀ n, c n ≠ x n := fun n hEq ↦ by
    dsimp [c] at hEq
    split_ifs at hEq with hlt
    · have : (1 : ℝ) = (x n : ℝ) := congrArg Subtype.val hEq
      linarith
    · have : (0 : ℝ) = (x n : ℝ) := congrArg Subtype.val hEq
      linarith
  have hjoin_cube : ∀ y : ℕ → unitInterval, y ≠ x →
      JoinedIn ({inCube x}ᶜ : Set HilbertCubeWithTail) (inCube y) (inCube c) := by
    intro y hyx
    have hex : ∃ k : ℕ, y k ≠ x k := by
      by_contra hall; push Not at hall; exact hyx (funext hall)
    obtain ⟨k₀, hk₀⟩ := hex
    let j₀ : ℕ := if k₀ = 0 then 1 else 0
    have hj₀k : j₀ ≠ k₀ := by dsimp [j₀]; split_ifs <;> omega
    let m : ℕ → unitInterval := Function.update c k₀ (y k₀)
    have hseg1 : JoinedIn ({inCube x}ᶜ : Set HilbertCubeWithTail) (inCube y) (inCube m) := by
      refine ⟨{
        toFun := fun s ↦ inCube fun n ↦
          ⟨(1 - (s : ℝ)) * (y n : ℝ) + (s : ℝ) * (m n : ℝ),
            by nlinarith [s.property.1, s.property.2, (y n).property.1, (m n).property.1],
            by nlinarith [s.property.1, s.property.2, (y n).property.2, (m n).property.2]⟩
        continuous_toFun := continuous_inCube.comp
          (continuous_pi fun n ↦ Continuous.subtype_mk (by fun_prop) _)
        source' := by
          apply Subtype.ext; apply Prod.ext
          · rfl
          · funext n; apply Subtype.ext; simp
        target' := by
          apply Subtype.ext; apply Prod.ext
          · rfl
          · funext n; apply Subtype.ext; simp },
        fun s hEq ↦ ?_⟩
      have hk : (1 - (s : ℝ)) * (y k₀ : ℝ) + (s : ℝ) * (m k₀ : ℝ) = (x k₀ : ℝ) :=
        congrArg (fun p : HilbertCubeWithTail ↦ (p.val.2 k₀ : ℝ)) hEq
      have hmk : m k₀ = y k₀ := Function.update_self k₀ (y k₀) c
      rw [hmk] at hk
      exact hk₀ (Subtype.ext (by linarith))
    have hseg2 : JoinedIn ({inCube x}ᶜ : Set HilbertCubeWithTail) (inCube m) (inCube c) := by
      refine ⟨{
        toFun := fun s ↦ inCube fun n ↦
          ⟨(1 - (s : ℝ)) * (m n : ℝ) + (s : ℝ) * (c n : ℝ),
            by nlinarith [s.property.1, s.property.2, (m n).property.1, (c n).property.1],
            by nlinarith [s.property.1, s.property.2, (m n).property.2, (c n).property.2]⟩
        continuous_toFun := continuous_inCube.comp
          (continuous_pi fun n ↦ Continuous.subtype_mk (by fun_prop) _)
        source' := by
          apply Subtype.ext; apply Prod.ext
          · rfl
          · funext n; apply Subtype.ext; simp
        target' := by
          apply Subtype.ext; apply Prod.ext
          · rfl
          · funext n; apply Subtype.ext; simp },
        fun s hEq ↦ ?_⟩
      have hj : (1 - (s : ℝ)) * (m j₀ : ℝ) + (s : ℝ) * (c j₀ : ℝ) = (x j₀ : ℝ) :=
        congrArg (fun p : HilbertCubeWithTail ↦ (p.val.2 j₀ : ℝ)) hEq
      have hmj : m j₀ = c j₀ := Function.update_of_ne hj₀k (y k₀) c
      rw [hmj] at hj
      exact hc_ne j₀ (Subtype.ext (by linarith))
    exact hseg1.trans hseg2
  have hbase_c : JoinedIn ({inCube x}ᶜ : Set HilbertCubeWithTail) base (inCube c) :=
    hjoin_cube 0 hx.symm
  have hpc : IsPathConnected ({inCube x}ᶜ : Set HilbertCubeWithTail) := by
    refine ⟨base, fun h ↦ hx (congrArg (fun p : HilbertCubeWithTail ↦ p.val.2) h.symm),
      fun q hq ↦ ?_⟩
    rcases q.property with h1 | h2
    · have hq_eq : q = inCube q.val.2 := Subtype.ext (Prod.ext h1 rfl)
      have hne : q.val.2 ≠ x := fun h ↦ hq (hq_eq.trans (congrArg inCube h))
      rw [hq_eq]
      exact hbase_c.trans (hjoin_cube q.val.2 hne).symm
    · have hq_eq : q = inTail q.val.1 := Subtype.ext (Prod.ext rfl h2)
      rw [hq_eq]
      refine ⟨{
        toFun := fun s ↦ inTail (s * q.val.1)
        continuous_toFun := continuous_inTail.comp (continuous_id.mul continuous_const)
        source' := by apply Subtype.ext; apply Prod.ext <;> simp [base, inTail]
        target' := by apply Subtype.ext; apply Prod.ext <;> simp [inTail] },
        fun s hEq ↦ hx (congrArg (fun p : HilbertCubeWithTail ↦ p.val.2) hEq.symm)⟩
  exact hpc.isConnected.isPreconnected

private lemma cutPoints_eq :
    cutPoints HilbertCubeWithTail = {p : HilbertCubeWithTail | p.val.2 = 0 ∧ p.val.1 ≠ 1} := by
  ext p
  constructor
  · intro hp
    rcases p.property with h1 | h2
    · by_cases hx0 : p.val.2 = 0
      · refine ⟨hx0, ?_⟩
        rw [h1]; exact zero_ne_one
      · exfalso
        have hp_eq : p = inCube p.val.2 := Subtype.ext (Prod.ext h1 rfl)
        exact notMem_cutPoints_inCube hx0 (hp_eq ▸ hp)
    · refine ⟨h2, fun h1 ↦ ?_⟩
      have hp_eq : p = inTail 1 := Subtype.ext (Prod.ext h1 h2)
      exact notMem_cutPoints_inTail_one (hp_eq ▸ hp)
  · rintro ⟨h2, h1⟩
    have hp_eq : p = inTail p.val.1 := Subtype.ext (Prod.ext rfl h2)
    rw [hp_eq]
    exact mem_cutPoints_inTail h1

/-- `HilbertCubeWithTail` is not homogeneous (its junction point is a cut point while the tip of
its tail is not). -/
theorem not_homogeneousSpace : ¬HomogeneousSpace HilbertCubeWithTail := by
  rintro ⟨hhom⟩
  obtain ⟨h, hh⟩ := hhom base (inTail 1)
  have hmem : inTail 1 ∈ cutPoints HilbertCubeWithTail := by
    rw [← homeomorph_image_cutPoints h]
    exact ⟨base, mem_cutPoints_inTail zero_ne_one, hh⟩
  exact notMem_cutPoints_inTail_one hmem

/-- `HilbertCubeWithTail` is not countable dense homogeneous (the tip `(1, 0)` of its tail is the
unique non-cut point in the closure of the set of cut points, hence fixed by every
autohomeomorphism). -/
theorem not_countableDenseHomogeneousSpace :
    ¬CountableDenseHomogeneousSpace HilbertCubeWithTail := by
  have _ : SeparableSpace HilbertCubeWithTail := separableSpace
  have hcl_diff : closure (cutPoints HilbertCubeWithTail) \ cutPoints HilbertCubeWithTail =
      {inTail 1} := by
    ext p
    constructor
    · rintro ⟨hpcl, hpnot⟩
      have hclosed : IsClosed {q : HilbertCubeWithTail | q.val.2 = 0} :=
        isClosed_eq continuous_retCube continuous_const
      have hsub : cutPoints HilbertCubeWithTail ⊆ {q : HilbertCubeWithTail | q.val.2 = 0} := by
        rw [cutPoints_eq]; exact fun _ h ↦ h.1
      have hp2 : p.val.2 = 0 := closure_minimal hsub hclosed hpcl
      have hp1 : p.val.1 = 1 := by
        by_contra hne
        exact hpnot (cutPoints_eq.symm ▸ ⟨hp2, hne⟩)
      exact Subtype.ext (Prod.ext hp1 hp2)
    · rintro rfl
      refine ⟨?_, notMem_cutPoints_inTail_one⟩
      rw [mem_closure_iff]
      intro U hUo h1U
      have hpre : IsOpen (inTail ⁻¹' U) := hUo.preimage continuous_inTail
      obtain ⟨ε, hεpos, hε⟩ := Metric.isOpen_iff.1 hpre 1 h1U
      let δ : ℝ := min (ε / 2) (1 / 2)
      have hδpos : 0 < δ := lt_min (half_pos hεpos) (by norm_num)
      have hδlt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hεpos)
      have hδle : δ ≤ 1 / 2 := min_le_right _ _
      let t : unitInterval := ⟨1 - δ, by linarith, by linarith⟩
      refine ⟨inTail t, ?_, mem_cutPoints_inTail (fun h ↦ by
        have := congrArg Subtype.val h; dsimp [t] at this; linarith)⟩
      apply hε
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |(1 - δ) - 1| < ε
      rw [show (1 - δ) - 1 = -δ by ring, abs_neg, abs_of_pos hδpos]
      exact hδlt
  have hinv : ∀ h : HilbertCubeWithTail ≃ₜ HilbertCubeWithTail,
      ∀ p ∈ ({inTail 1} : Set HilbertCubeWithTail),
        h p ∈ ({inTail 1} : Set HilbertCubeWithTail) := by
    intro h p hp
    rw [← hcl_diff] at hp ⊢
    refine ⟨?_, fun hcut ↦ hp.2 ?_⟩
    · have : h p ∈ h '' closure (cutPoints HilbertCubeWithTail) := ⟨p, hp.1, rfl⟩
      rwa [h.image_closure, homeomorph_image_cutPoints h] at this
    · have : h.symm (h p) ∈ h.symm '' cutPoints HilbertCubeWithTail := ⟨h p, hcut, rfl⟩
      rwa [homeomorph_image_cutPoints h.symm, h.symm_apply_apply] at this
  have hnoiso : ∀ p ∈ ({inTail 1} : Set HilbertCubeWithTail),
      ¬IsOpen ({p} : Set HilbertCubeWithTail) := by
    rintro _ rfl hopen
    have hpre : inTail ⁻¹' ({inTail 1} : Set HilbertCubeWithTail) = {1} := by
      ext t
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ congrArg (fun p : HilbertCubeWithTail ↦ p.val.1) h, fun h ↦ by rw [h]⟩
    have h1open : IsOpen ({(1 : unitInterval)} : Set unitInterval) :=
      hpre ▸ hopen.preimage continuous_inTail
    have hcl : IsClopen ({(1 : unitInterval)} : Set unitInterval) := ⟨isClosed_singleton, h1open⟩
    have huniv : ({(1 : unitInterval)} : Set unitInterval) = univ :=
      hcl.eq_univ (singleton_nonempty _)
    exact zero_ne_one (mem_singleton_iff.1 (huniv ▸ mem_univ (0 : unitInterval)))
  exact PolishSpaces.not_cdh_of_invariant_finite_nonisolated {inTail 1}
    (singleton_nonempty _) (finite_singleton _) hnoiso hinv

end HilbertCubeWithTail

end TopologyByExample
