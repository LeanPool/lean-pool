/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.PlanarExterior

/-! A pair of genuinely separated disks containing sufficiently nonhorizontal
barrier pieces loses projected length when the two groups cross. -/

@[expose] public section

namespace OpaqueSets

open PlanarOpaqueSets MeasureTheory Set
open scoped ENNReal BigOperators

private theorem shadow_variation (s : Seg) (α β : ℝ) :
    s.projLen β - s.projLen α ≤ s.len * |α - β| := by
  have h := abs_sub_abs_le_abs_sub (proj β (s.b - s.a)) (proj α (s.b - s.a))
  rw [abs_sub_comm (proj β (s.b - s.a))] at h
  have hh := h.trans (abs_proj_sub_le α β (s.b - s.a))
  rw [← dist_eq_norm, dist_comm s.b s.a] at hh
  simpa only [Seg.projLen, proj_sub, Seg.len] using hh

private theorem projected_near (α : ℝ) {p c : Space 2} {r : ℝ}
    (hp : p ∈ Metric.closedBall c r) : |proj α p - proj α c| ≤ r := by
  rw [← proj_sub]
  have hd := Metric.mem_closedBall.mp hp
  exact (abs_proj_le_norm _ _).trans (by simpa only [← dist_eq_norm] using hd)

private theorem scaled_list_lengths (k : ℝ) (F : List Seg) :
    (F.map (fun s => k * s.len)).sum = k * totalLen F := by
  induction F with
  | nil => simp [totalLen]
  | cons s F ih =>
    simp only [totalLen, List.map_cons, List.sum_cons, mul_add] at ih ⊢
    rw [ih]

/-- Crossing loss for two disks with centers separated in direction φ. Every
member of the two lists has projection perpendicular to φ at least
2δ times its length. On a window of angular half-width δ it therefore contributes at
least δ times its length to the crossing estimate. -/
theorem oriented_facing_disks_saving (A B : List Seg) (c : Space 2) (φ : ℝ)
    {r d δ η : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (hδ : 0 < δ) (hη : 0 < η)
    (hencA : ∀ s ∈ A, s.toSet ⊆ Metric.closedBall c r)
    (hencB : ∀ s ∈ B, s.toSet ⊆ Metric.closedBall (c + d • dirVec φ) r)
    (hangA : ∀ s ∈ A, 2 * δ * s.len ≤ s.projLen (φ + Real.pi / 2))
    (hangB : ∀ s ∈ B, 2 * δ * s.len ≤ s.projLen (φ + Real.pi / 2))
    (hlenA : η ≤ totalLen A) (hlenB : η ≤ totalLen B)
    (hsep : δ * η ≤ d * Real.sin δ - 2 * r) :
    let J := Icc (φ + Real.pi / 2 - δ) (φ + Real.pi / 2 + δ)
    (∫⁻ α in J, volume (unionProj A α ∪ unionProj B α)) +
      ENNReal.ofReal ((δ * η) ^ 2 / (d + 2 * r)) ≤
      (A.map (fun s => ∫⁻ α in J, ENNReal.ofReal (s.projLen α))).sum +
      (B.map (fun s => ∫⁻ α in J, ENNReal.ofReal (s.projLen α))).sum := by
  let l := φ + Real.pi / 2 - δ
  let u := φ + Real.pi / 2 + δ
  let q := c + d • dirVec φ
  have hD : 0 < d + 2 * r := by linarith
  have hproj (s : Seg) (h : 2 * δ * s.len ≤ s.projLen (φ + Real.pi / 2)) :
      0 ≤ δ * s.len ∧ ∀ α ∈ Icc l u, δ * s.len ≤ s.projLen α := by
    refine ⟨mul_nonneg hδ.le s.len_nonneg,?_⟩
    intro α hα
    have hdiff := shadow_variation s α (φ + Real.pi / 2)
    change φ + Real.pi / 2 - δ ≤ α ∧ α ≤ φ + Real.pi / 2 + δ at hα
    have hangle : |α - (φ + Real.pi / 2)| ≤ δ := abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hlen := mul_le_mul_of_nonneg_left hangle s.len_nonneg
    nlinarith
  have hdir (θ : ℝ) : proj θ (dirVec φ) = Real.cos (θ - φ) := by
    simp [proj, dirVec, Real.cos_sub]; ring
  have hcl : proj l q = proj l c + d * Real.sin δ := by
    rw [show q = c + d • dirVec φ by rfl, proj_add, proj_smul, hdir]
    simp [show l - φ = Real.pi / 2 - δ by dsimp [l]; ring, Real.cos_sub]
  have hcu : proj u q = proj u c - d * Real.sin δ := by
    rw [show q = c + d • dirVec φ by rfl, proj_add, proj_smul, hdir]
    simp [show u - φ = Real.pi / 2 + δ by dsimp [u]; ring, Real.cos_add, sub_eq_add_neg]
  have hcd : dist c q = d := by
    rw [dist_comm, dist_eq_norm]
    simp [q, norm_smul, Real.norm_eq_abs, abs_of_pos hd, norm_dirVec]
  have hgL : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall q r,
      proj l x + δ * η ≤ proj l y := by
    intro x hx y hy
    have hx' := (abs_le.mp (projected_near l hx)).2
    have hy' := (abs_le.mp (projected_near l hy)).1
    linarith
  have hgU : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall q r,
      proj u y + δ * η ≤ proj u x := by
    intro x hx y hy
    have hx' := (abs_le.mp (projected_near u hx)).1
    have hy' := (abs_le.mp (projected_near u hy)).2
    linarith
  have hdist : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall q r, dist x y ≤ d + 2 * r := by
    intro x hx y hy
    have hxy := (dist_triangle x c y).trans (add_le_add_right (dist_triangle c q y) (dist x c))
    rw [hcd, dist_comm q y] at hxy
    linarith [Metric.mem_closedBall.mp hx, Metric.mem_closedBall.mp hy]
  have hlr : l ≤ u := by dsimp [l, u]; linarith
  have h := asymmetric_weighted_crossing_of_dist (w_A := fun s => δ * s.len)
    (w_B := fun s => δ * s.len) hlr (mul_nonneg hδ.le hη.le) hD hencA hencB
    (fun s hs => hproj s (hangA s hs)) (fun s hs => hproj s (hangB s hs)) hgL hgU hdist
  rw [scaled_list_lengths, scaled_list_lengths,
    min_eq_right (mul_le_mul_of_nonneg_left hlenA hδ.le),
    min_eq_right (mul_le_mul_of_nonneg_left hlenB hδ.le)] at h
  simpa only [pow_two] using h

/-- Horizontal-coordinate specialization of the oriented crossing inequality. -/
theorem facing_disks_saving (A B : List Seg) (c : Space 2)
    {r d δ η : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (hδ : 0 < δ) (hη : 0 < η)
    (hencA : ∀ s ∈ A, s.toSet ⊆ Metric.closedBall c r)
    (hencB : ∀ s ∈ B, s.toSet ⊆ Metric.closedBall (c + mkE2 d 0) r)
    (hangA : ∀ s ∈ A, 2 * δ * s.len ≤ |s.b 1 - s.a 1|)
    (hangB : ∀ s ∈ B, 2 * δ * s.len ≤ |s.b 1 - s.a 1|)
    (hlenA : η ≤ totalLen A) (hlenB : η ≤ totalLen B)
    (hsep : δ * η ≤ d * Real.sin δ - 2 * r) :
    let J := Icc (Real.pi / 2 - δ) (Real.pi / 2 + δ)
    (∫⁻ α in J, volume (unionProj A α ∪ unionProj B α)) +
      ENNReal.ofReal ((δ * η) ^ 2 / (d + 2 * r)) ≤
      (A.map (fun s => ∫⁻ α in J, ENNReal.ofReal (s.projLen α))).sum +
      (B.map (fun s => ∫⁻ α in J, ENNReal.ofReal (s.projLen α))).sum := by
  have he : d • dirVec 0 = mkE2 d 0 := by
    ext i
    fin_cases i <;> simp [dirVec, PiLp.smul_apply]
  have hv (s : Seg) : s.projLen (0 + Real.pi / 2) = |s.b 1 - s.a 1| := by simp [Seg.projLen, proj]
  simpa only [zero_add] using oriented_facing_disks_saving A B c 0 hr hd hδ hη hencA
    (he.symm ▸ hencB) (fun s hs => (hv s).symm ▸ hangA s hs)
    (fun s hs => (hv s).symm ▸ hangB s hs) hlenA hlenB hsep

/-- High-angle pieces relative to an unoriented center line. -/
noncomputable def tiltedPieces (F : List Seg) (φ σ : ℝ) : List Seg :=
  F.filter (fun s => decide (σ ≤ |Real.sin (s.angle - φ)|))

private theorem sine_angle_separation (x y θ : ℝ) :
    |Real.sin (x - y)| ≤ |Real.sin (θ - x)| + |Real.sin (θ - y)| := by
  have he : x - y = (x - θ) + (θ - y) := by ring
  rw [he, Real.sin_add]
  calc
    _ ≤ |Real.sin (x - θ) * Real.cos (θ - y)| + |Real.cos (x - θ) * Real.sin (θ - y)| :=
      abs_add_le ..
    _ ≤ |Real.sin (x - θ)| + |Real.sin (θ - y)| := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
        (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
    _ = _ := by rw [← neg_sub θ x, Real.sin_neg, abs_neg]

private theorem two_tilted_lengths_cover (F : List Seg) {x y σ : ℝ}
    (hsep : 2 * σ ≤ |Real.sin (x - y)|) :
    totalLen F ≤ totalLen (tiltedPieces F x σ) + totalLen (tiltedPieces F y σ) := by
  classical
  induction F with
  | nil => simp [totalLen, tiltedPieces]
  | cons s F ih =>
    have h := (hsep.trans (sine_angle_separation x y s.angle))
    have hgood : σ ≤ |Real.sin (s.angle - x)| ∨ σ ≤ |Real.sin (s.angle - y)| := by
      by_contra! hn
      linarith [hn.1, hn.2]
    have add_piece (φ : ℝ) :
        totalLen (tiltedPieces (s :: F) φ σ) =
          (if σ ≤ |Real.sin (s.angle - φ)| then s.len else 0) + totalLen (tiltedPieces F φ σ) := by
      by_cases hs : σ ≤ |Real.sin (s.angle - φ)| <;> simp [tiltedPieces, totalLen, hs]
    have hmain : s.len ≤
        (if σ ≤ |Real.sin (s.angle - x)| then s.len else 0) +
          (if σ ≤ |Real.sin (s.angle - y)| then s.len else 0) := by
      rcases hgood with hx | hy
      · rw [ite_eq_left hx]
        exact le_add_of_nonneg_right (by split <;> first | exact s.len_nonneg | exact le_rfl)
      · rw [ite_eq_left hy]
        exact le_add_of_nonneg_left (by split <;> first | exact s.len_nonneg | exact le_rfl)
    rw [add_piece x, add_piece y]
    change s.len + totalLen F ≤ _
    linarith only [ih, hmain]

private theorem four_vertices_have_reciprocal (P : Fin 4 → Fin 4 → Prop)
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → P i j ∨ P i k) :
    ∃ i j, i < j ∧ P i j ∧ P j i := by
  classical
  by_contra hno
  let weight (i j : Fin 4) : ℕ := if P i j then 1 else 0
  have row (i j k l : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
      (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
      2 ≤ weight i j + weight i k + weight i l := by
    have a := h i j k hij hik hjk
    have b := h i j l hij hil hjl
    have c := h i k l hik hil hkl
    by_cases hj : P i j <;> by_cases hk : P i k <;> by_cases hl : P i l <;>
      simp [weight, hj, hk, hl] at a b c ⊢
  have pair (i j : Fin 4) (hij : i < j) : weight i j + weight j i ≤ 1 := by
    by_cases hi : P i j
    · have hj : ¬ P j i := fun hj => hno ⟨i, j, hij, hi, hj⟩
      simp [weight, hi, hj]
    · by_cases hj : P j i <;> simp [weight, hi, hj]
  have R0 := row 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have R1 := row 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have R2 := row 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have R3 := row 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have E01 := pair 0 1 (by decide)
  have E02 := pair 0 2 (by decide)
  have E03 := pair 0 3 (by decide)
  have E12 := pair 1 2 (by decide)
  have E13 := pair 1 3 (by decide)
  have E23 := pair 2 3 (by decide)
  omega

/-- Four regions of barrier mass greater than 2η force a reciprocal pair
of regions, each containing more than η of nonparallel pieces. Incidence
separation is measured by actual angles at a region. -/
theorem four_contact_tilted_pair (F : Fin 4 → List Seg) (φ : Fin 4 → Fin 4 → ℝ)
    {σ η : ℝ} (hmass : ∀ i, 2 * η < totalLen (F i))
    (hsep : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      2 * σ ≤ |Real.sin (φ i j - φ i k)|) :
    ∃ i j, i < j ∧ η < totalLen (tiltedPieces (F i) (φ i j) σ) ∧
      η < totalLen (tiltedPieces (F j) (φ j i) σ) := by
  apply four_vertices_have_reciprocal
  intro i j k hij hik hjk
  have hlen := two_tilted_lengths_cover (F i) (hsep i j k hij hik hjk)
  by_contra! hbad
  linarith [hmass i, hbad.1, hbad.2]

end OpaqueSets
