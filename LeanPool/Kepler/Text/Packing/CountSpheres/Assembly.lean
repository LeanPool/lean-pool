/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: FaceWedge, SphericalVoronoi, Assembly
module

public import LeanPool.Kepler.Geom.LuneVolume
public import LeanPool.Kepler.Text.Packing.CountSpheres.FacePolygon

/-! ### Section: `FaceWedge` -/

@[expose] public section

section

namespace Kepler.Text.CountSpheres

open Kepler.Geom Kepler.Text Kepler.Text.Fan.GaussBonnet Set
open scoped BigOperators

namespace CapConfig

/-- Complete cyclic polygon + triangulation + vertex-wedge structure for face `v`. -/
structure FacePoly (C : CapConfig) (v : V3) where
  /-- Number of vertices in the cyclic polygon. -/
  k : ℕ
  hk : 3 ≤ k
  hk_eq : k = (C.faceVerts v).ncard
  /-- Vertex at a given index in the cyclic polygon. -/
  p : ℕ → V3
  hper : ∀ i, p (i + k) = p i
  hmem : ∀ i, p i ∈ C.faceVerts v
  hinj : ∀ i < k, ∀ j < k, p i = p j → i = j
  hsurj : ∀ q ∈ C.faceVerts v, ∃ i < k, p i = q
  hdet : ∀ i, 0 < dotV (crossV (C.u v) (p i)) (p (i + 1))
  hsupp : ∀ i, ∃ w ∈ C.V, w ≠ v ∧ dotV (C.a w) (p i) = 1 ∧ dotV (C.a w) (p (i + 1)) = 1
  htri_sub : ∀ i, affGt ({0} : Set V3) {C.u v, p i, p (i + 1)} ⊆ C.openCone v
  htri_disj : ∀ i < k, ∀ j < k, i ≠ j →
    Disjoint (affGt ({0} : Set V3) {C.u v, p i, p (i + 1)})
      (affGt ({0} : Set V3) {C.u v, p j, p (j + 1)})
  hcover : ∀ x ∈ C.openCone v,
    (∀ i < k, dotV (crossV (C.u v) (p i)) x ≠ 0) →
    ∃ i < k, x ∈ affGt ({0} : Set V3) {C.u v, p i, p (i + 1)}
  hangle_sum : ∑ i ∈ Finset.range k, dihV 0 (C.u v) (p i) (p (i + 1)) = 2 * Real.pi
  hwedge_eq : ∀ i,
    {y : V3 | ∀ w ∈ C.active (p i), w ≠ v → dotV (C.a w) y < dotV (C.a v) y} =
      affGt ({0, p i} : Set V3) {p (i + k - 1), p (i + 1)}
  hwedge_split : ∀ i,
    Disjoint (affGt ({0, p i} : Set V3) {p (i + k - 1), C.u v})
      (affGt ({0, p i} : Set V3) {C.u v, p (i + 1)}) ∧
    affGt ({0, p i} : Set V3) {p (i + k - 1), C.u v} ⊆
      affGt ({0, p i} : Set V3) {p (i + k - 1), p (i + 1)} ∧
    affGt ({0, p i} : Set V3) {C.u v, p (i + 1)} ⊆
      affGt ({0, p i} : Set V3) {p (i + k - 1), p (i + 1)} ∧
    (∀ y ∈ affGt ({0, p i} : Set V3) {p (i + k - 1), p (i + 1)},
      dotV (crossV (p i) (C.u v)) y ≠ 0 →
      y ∈ affGt ({0, p i} : Set V3) {p (i + k - 1), C.u v} ∨
      y ∈ affGt ({0, p i} : Set V3) {C.u v, p (i + 1)})
  hnotcop_prev : ∀ i, ¬ Coplanar ({0, p i, p (i + k - 1), C.u v} : Set V3)
  hnotcop_next : ∀ i, ¬ Coplanar ({0, p i, C.u v, p (i + 1)} : Set V3)
  hnotcop_full : ∀ i, ¬ Coplanar ({0, p i, p (i + k - 1), p (i + 1)} : Set V3)

private lemma complex_cramer_div {u w z : ℂ} (hpos : 0 < cross2 u w) :
    z = ((cross2 z w / cross2 u w : ℝ) : ℂ) * u + ((cross2 u z / cross2 u w : ℝ) : ℂ) * w := by
  have hcram := cross2_cramer u w z
  have hdiv := congrArg (fun x : ℂ => ((cross2 u w : ℝ)⁻¹ : ℂ) * x) hcram
  simp only [Complex.real_smul] at hdiv
  have h_lhs : ((cross2 u w : ℝ)⁻¹ : ℂ) * (↑(cross2 u w) * z) = z := by
    rw [← mul_assoc]; norm_cast; rw [inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, one_mul]
  change ((cross2 u w : ℝ)⁻¹ : ℂ) * (↑(cross2 u w) * z) = _ at hdiv
  rw [h_lhs] at hdiv
  conv_lhs => rw [hdiv]
  simp only [cross2]; push_cast; ring

private lemma gt_pi_of_sin_sub_pos {α β : ℝ} (hsin : 0 < Real.sin (β - α)) (hle : β ≤ α) :
    Real.pi < α - β := by
  by_contra hle2; push Not at hle2
  have hsn := Real.sin_nonneg_of_mem_Icc (show α - β ∈ Set.Icc 0 Real.pi from ⟨by linarith, hle2⟩)
  rw [show β - α = -(α - β) by ring, Real.sin_neg] at hsin; linarith

private lemma sin_sub_pi_contra {α β : ℝ} (hlo : Real.pi < β - α) (hhi : β - α < 2 * Real.pi)
    (hsin : 0 < Real.sin (β - α)) : False := by
  have hsn := Real.sin_nonneg_of_mem_Icc
    (show β - α - Real.pi ∈ Set.Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
  rw [Real.sin_sub_pi] at hsn; linarith

namespace FaceSetup

variable {C : CapConfig} {v : V3} (S : C.FaceSetup v)

private lemma mono_Φ (i : ℕ) (hi : i < S.k) (j : ℕ) (hj : j < S.k) (hij : i ≤ j) :
    ang (S.Φ (S.p i)) ≤ ang (S.Φ (S.p j)) := S.hmono i hi j hj hij

private lemma step_Φ (i : ℕ) (hi : i < S.k) :
    let β := if i + 1 < S.k then ang (S.Φ (S.p (i + 1))) - ang (S.Φ (S.p i))
      else 2 * Real.pi + ang (S.Φ (S.p 0)) - ang (S.Φ (S.p i))
    0 < β ∧ β < Real.pi := S.hstep i hi

private lemma Φ_ne_zero {q : V3} (hq : q ∈ C.faceVerts v) : S.Φ q ≠ 0 := S.hΦ_ne q hq

/-! ## Section 1: Open-Triangle Decomposition & Radial Angle Sum -/

lemma tri_iff (i : ℕ) (x : V3) :
    x ∈ affGt ({0} : Set V3) {C.u v, S.p i, S.p (i + 1)} ↔
      0 < dotV (crossV (C.u v) (S.p i)) x ∧
      0 < dotV (crossV (S.p (i + 1)) (C.u v)) x ∧
      0 < dotV (crossV (S.p i) (S.p (i + 1))) x := by
  have hmem := mem_affGt_zero_triple_iff (S.hdet i) (y := x)
  rw [hmem]; tauto

lemma tri_sub (i : ℕ) : affGt ({0} : Set V3) {C.u v, S.p i, S.p (i + 1)} ⊆ C.openCone v := by
  intro x hx
  have hcr3 := cramer_3d (C.u v) (S.p i) (S.p (i + 1)) x
  have hdeti := S.hdet i
  have hmem := (S.tri_iff i x).mp hx
  set D := dotV (crossV (C.u v) (S.p i)) (S.p (i + 1))
  set c1 := dotV (crossV (S.p i) (S.p (i + 1))) x / D
  set c2 := dotV (crossV (S.p (i + 1)) (C.u v)) x / D
  set c3 := dotV (crossV (C.u v) (S.p i)) x / D
  have hx_eq : x = c1 • C.u v + c2 • S.p i + c3 • S.p (i + 1) := by
    have h := congrArg (fun z => D⁻¹ • z) hcr3
    simp only [smul_smul, inv_mul_cancel₀ hdeti.ne', one_smul, smul_add] at h
    simpa only [c1, c2, c3, div_eq_inv_mul] using h
  have hc1 : 0 < c1 := div_pos hmem.2.2 hdeti
  have hc2 : 0 < c2 := div_pos hmem.2.1 hdeti
  have hc3 : 0 < c3 := div_pos hmem.1 hdeti
  intro w hw hne
  rw [hx_eq]
  have hcu : C.u v = (Real.cos (C.theta v))⁻¹ • C.center v := by
    simp only [center, smul_smul, inv_mul_cancel₀ (C.cos_pos S.hv).ne', one_smul]
  rw [hcu, smul_smul]
  simp only [dotV_add_right, dotV_smul_right, (C.center_mem_face S.hv).2,
    (S.hmem i).1.2, (S.hmem (i + 1)).1.2]
  have hcw : dotV (C.a w) (C.center v) < 1 := C.center_strict S.hv hw hne.symm
  have hp1w : dotV (C.a w) (S.p i) ≤ 1 := (S.hmem i).1.1 w hw
  have hp2w : dotV (C.a w) (S.p (i + 1)) ≤ 1 := (S.hmem (i + 1)).1.1 w hw
  have hc1' : 0 < c1 * (Real.cos (C.theta v))⁻¹ := mul_pos hc1 (inv_pos.mpr (C.cos_pos S.hv))
  nlinarith

lemma tri_disj (i : ℕ) (hi : i < S.k) (j : ℕ) (hj : j < S.k) (hij : i ≠ j) :
    Disjoint (affGt ({0} : Set V3) {C.u v, S.p i, S.p (i + 1)})
      (affGt ({0} : Set V3) {C.u v, S.p j, S.p (j + 1)}) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hx_open : x ∈ C.openCone v := S.tri_sub i hxi
  have hav_pos : 0 < dotV (C.a v) x := by
    have hx_ne : x ≠ 0 := fun h => by
      have := ((S.tri_iff i x).mp hxi).1; rw [h, dotV_zero_right] at this; exact lt_irrefl 0 this
    obtain ⟨w0, hw0V, hw0pos⟩ := C.pos_support hx_ne
    by_cases hwv : w0 = v
    · rwa [← hwv]
    · exact lt_trans hw0pos (hx_open w0 hw0V hwv)
  set q := (dotV (C.a v) x)⁻¹ • x
  have hqv : dotV (C.a v) q = 1 := by rw [dotV_smul_right, inv_mul_cancel₀ hav_pos.ne']
  have hsign_i := (S.tri_iff i x).mp hxi
  have hsign_j := (S.tri_iff j x).mp hxj
  have hscale : ∀ a b : V3, dotV (crossV a b) q = (dotV (C.a v) x)⁻¹ * dotV (crossV a b) x :=
    fun a b => dotV_smul_right _ _ _
  have hci1 : 0 < cross2 (S.Φ (S.p i)) (S.Φ q) := by
    rw [← S.det_eq (S.hmem i).1.2 hqv, hscale]; exact mul_pos (inv_pos.mpr hav_pos) hsign_i.1
  have hci2 : 0 < cross2 (S.Φ q) (S.Φ (S.p (i + 1))) := by
    rw [← S.det_eq hqv (S.hmem (i + 1)).1.2,
      crossV_dot_cycle (C.u v) q (S.p (i + 1)), crossV_dot_cycle q (S.p (i + 1)) (C.u v), hscale]
    exact mul_pos (inv_pos.mpr hav_pos) hsign_i.2.1
  have hcj1 : 0 < cross2 (S.Φ (S.p j)) (S.Φ q) := by
    rw [← S.det_eq (S.hmem j).1.2 hqv, hscale]; exact mul_pos (inv_pos.mpr hav_pos) hsign_j.1
  have hcj2 : 0 < cross2 (S.Φ q) (S.Φ (S.p (j + 1))) := by
    rw [← S.det_eq hqv (S.hmem (j + 1)).1.2,
      crossV_dot_cycle (C.u v) q (S.p (j + 1)), crossV_dot_cycle q (S.p (j + 1)) (C.u v), hscale]
    exact mul_pos (inv_pos.mpr hav_pos) hsign_j.2.1
  have hq_ne : S.Φ q ≠ 0 := fun h => by rw [h, cross2] at hci1; simp at hci1
  have hsector : ∀ m < S.k, 0 < cross2 (S.Φ (S.p m)) (S.Φ q) → 0 < cross2 (S.Φ q) (S.Φ (S.p (m +
    1))) →
      (if m + 1 < S.k then ang (S.Φ (S.p m)) < ang (S.Φ q) ∧ ang (S.Φ q) < ang (S.Φ (S.p (m + 1)))
       else ang (S.Φ (S.p m)) < ang (S.Φ q) ∨ ang (S.Φ q) < ang (S.Φ (S.p 0))) := by
    intro m hm h1 h2
    have hm_ne : S.Φ (S.p m) ≠ 0 := S.Φ_ne_zero (S.hmem m)
    have hm1_ne : S.Φ (S.p (m + 1)) ≠ 0 := S.Φ_ne_zero (S.hmem (m + 1))
    have hs1 : 0 < Real.sin (ang (S.Φ q) - ang (S.Φ (S.p m))) :=
      pos_of_mul_pos_right ((cross2_eq_mul_sin_sub hm_ne hq_ne) ▸ h1)
        (mul_pos (norm_pos_iff.mpr hm_ne) (norm_pos_iff.mpr hq_ne)).le
    have hs2 : 0 < Real.sin (ang (S.Φ (S.p (m + 1))) - ang (S.Φ q)) :=
      pos_of_mul_pos_right ((cross2_eq_mul_sin_sub hq_ne hm1_ne) ▸ h2)
        (mul_pos (norm_pos_iff.mpr hq_ne) (norm_pos_iff.mpr hm1_ne)).le
    have hst := S.step_Φ m hm
    split
    · next hlt =>
      simp only [hlt, ↓reduceIte] at hst
      refine ⟨?_, ?_⟩
      · by_contra hle; push Not at hle
        have hgt := gt_pi_of_sin_sub_pos hs1 hle
        exact sin_sub_pi_contra (by linarith [hst.1])
          (by linarith [ang_lt_two_pi (S.Φ (S.p (m + 1))), ang_nonneg (S.Φ q)]) hs2
      · by_contra hle; push Not at hle
        have hgt := gt_pi_of_sin_sub_pos hs2 hle
        exact sin_sub_pi_contra (by linarith [hst.1])
          (by linarith [ang_lt_two_pi (S.Φ q), ang_nonneg (S.Φ (S.p m))]) hs1
    · next hge =>
      have hmk : m + 1 = S.k := by omega
      have hp0 : S.p (m + 1) = S.p 0 := by rw [hmk]; simpa using S.hper 0
      rw [hp0] at hs2
      by_contra hno; push Not at hno
      have h1gt := gt_pi_of_sin_sub_pos hs1 hno.1
      have h2gt := gt_pi_of_sin_sub_pos hs2 hno.2
      linarith [ang_lt_two_pi (S.Φ (S.p m)), ang_nonneg (S.Φ (S.p 0))]
  have hsi := hsector i hi hci1 hci2
  have hsj := hsector j hj hcj1 hcj2
  by_cases hi1 : i + 1 < S.k <;> by_cases hj1 : j + 1 < S.k
  · simp only [hi1, ↓reduceIte] at hsi; simp only [hj1, ↓reduceIte] at hsj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [S.mono_Φ (i + 1) hi1 j hj (by omega)]
    · linarith [S.mono_Φ (j + 1) hj1 i hi (by omega)]
  · simp only [hi1, ↓reduceIte] at hsi; simp only [hj1, ↓reduceIte] at hsj
    rcases hsj with h1 | h2
    · linarith [S.mono_Φ (i + 1) hi1 j hj (by omega)]
    · linarith [S.mono_Φ 0 S.hk_pos i hi (Nat.zero_le i)]
  · simp only [hi1, ↓reduceIte] at hsi; simp only [hj1, ↓reduceIte] at hsj
    rcases hsi with h1 | h2
    · linarith [S.mono_Φ (j + 1) hj1 i hi (by omega)]
    · linarith [S.mono_Φ 0 S.hk_pos j hj (Nat.zero_le j)]
  · omega

lemma tri_cover (x : V3) (hx : x ∈ C.openCone v)
    (hno : ∀ i < S.k, dotV (crossV (C.u v) (S.p i)) x ≠ 0) :
    ∃ i < S.k, x ∈ affGt ({0} : Set V3) {C.u v, S.p i, S.p (i + 1)} := by
  have hx_ne : x ≠ 0 := fun h => by
    have := hno 0 S.hk_pos; rw [h, dotV_zero_right] at this; exact this rfl
  have hav_pos : 0 < dotV (C.a v) x := by
    obtain ⟨w0, hw0V, hw0pos⟩ := C.pos_support hx_ne
    by_cases hwv : w0 = v
    · rwa [← hwv]
    · exact lt_trans hw0pos (hx w0 hw0V hwv)
  set q := (dotV (C.a v) x)⁻¹ • x
  have hqv : dotV (C.a v) q = 1 := by rw [dotV_smul_right, inv_mul_cancel₀ hav_pos.ne']
  have hq_face : q ∈ C.face v := ⟨fun w hw => by
    by_cases hwv : w = v
    · subst hwv; exact hqv.le
    · rw [dotV_smul_right, ← div_eq_inv_mul, div_le_one hav_pos]; exact (hx w hw hwv).le, hqv⟩
  have hq_ne : S.Φ q ≠ 0 := fun h => by
    have h0 : dotV (crossV (C.u v) (S.p 0)) x = 0 := by
      have h1 : dotV (crossV (C.u v) (S.p 0)) q = 0 := by
        rw [S.det_eq (S.hmem 0).1.2 hqv, h, cross2]; simp
      rw [dotV_smul_right] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_pos.mpr hav_pos).ne'
    exact hno 0 S.hk_pos h0
  have hnot_eq : ∀ i < S.k, ang (S.Φ q) ≠ ang (S.Φ (S.p i)) := fun i hi heq => by
    have h0 : dotV (crossV (C.u v) (S.p i)) q = 0 := by
      rw [S.det_eq (S.hmem i).1.2 hqv,
        cross2_eq_mul_sin_sub (S.Φ_ne_zero (S.hmem i)) hq_ne, heq, sub_self, Real.sin_zero,
          mul_zero]
    rw [dotV_smul_right] at h0
    exact hno i hi ((mul_eq_zero.mp h0).resolve_left (inv_pos.mpr hav_pos).ne')
  have hex_sec : ∃ i < S.k, 0 < cross2 (S.Φ (S.p i)) (S.Φ q) ∧ 0 < cross2 (S.Φ q) (S.Φ (S.p (i +
    1))) := by
    have hk_pos := S.hk_pos
    by_cases hwrap : ang (S.Φ q) < ang (S.Φ (S.p 0)) ∨ ang (S.Φ (S.p (S.k - 1))) < ang (S.Φ q)
    · have hst := S.step_Φ (S.k - 1) (by omega)
      simp only [show ¬(S.k - 1 + 1 < S.k) by omega, ↓reduceIte] at hst
      refine ⟨S.k - 1, by omega, ?_, ?_⟩
      · rw [cross2_eq_mul_sin_sub (S.Φ_ne_zero (S.hmem (S.k - 1))) hq_ne]
        refine mul_pos (mul_pos (norm_pos_iff.mpr (S.Φ_ne_zero (S.hmem (S.k - 1))))
          (norm_pos_iff.mpr hq_ne)) ?_
        rcases hwrap with h1 | h2
        · rw [show ang (S.Φ q) - ang (S.Φ (S.p (S.k - 1))) =
              (2 * Real.pi + ang (S.Φ q) - ang (S.Φ (S.p (S.k - 1)))) - 2 * Real.pi by ring,
            Real.sin_sub_two_pi]
          exact Real.sin_pos_of_pos_of_lt_pi
            (by linarith [ang_nonneg (S.Φ q), ang_lt_two_pi (S.Φ (S.p (S.k - 1)))]) (by linarith
              [hst.2])
        · exact Real.sin_pos_of_pos_of_lt_pi (by linarith)
            (by linarith [ang_lt_two_pi (S.Φ q), ang_nonneg (S.Φ (S.p 0)), hst.2])
      · have hp0 : S.p (S.k - 1 + 1) = S.p 0 := by
          rw [show S.k - 1 + 1 = S.k by omega]; simpa using S.hper 0
        rw [hp0, cross2_eq_mul_sin_sub hq_ne (S.Φ_ne_zero (S.hmem 0))]
        refine mul_pos (mul_pos (norm_pos_iff.mpr hq_ne)
          (norm_pos_iff.mpr (S.Φ_ne_zero (S.hmem 0)))) ?_
        rcases hwrap with h1 | h2
        · exact Real.sin_pos_of_pos_of_lt_pi (by linarith)
            (by linarith [ang_nonneg (S.Φ q), ang_lt_two_pi (S.Φ (S.p (S.k - 1))), hst.2])
        · rw [show ang (S.Φ (S.p 0)) - ang (S.Φ q) =
              (2 * Real.pi + ang (S.Φ (S.p 0)) - ang (S.Φ q)) - 2 * Real.pi by ring,
            Real.sin_sub_two_pi]
          exact Real.sin_pos_of_pos_of_lt_pi
            (by linarith [ang_lt_two_pi (S.Φ q), ang_nonneg (S.Φ (S.p 0))]) (by linarith [hst.2])
    · push Not at hwrap
      let S_le := (Finset.range S.k).filter (fun i => ang (S.Φ (S.p i)) ≤ ang (S.Φ q))
      have h0_mem : 0 ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_pos, hwrap.1⟩
      let i := S_le.max' ⟨0, h0_mem⟩
      have hi_mem := Finset.max'_mem S_le ⟨0, h0_mem⟩
      have hi_lt : i < S.k := Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1
      have hi_le : ang (S.Φ (S.p i)) ≤ ang (S.Φ q) := (Finset.mem_filter.mp hi_mem).2
      have hi_lt1 : i + 1 < S.k := by
        by_contra hge
        have hik : i = S.k - 1 := by omega
        rw [hik] at hi_le
        exact hnot_eq (S.k - 1) (by omega) (le_antisymm hwrap.2 hi_le)
      have hlt_next : ang (S.Φ q) < ang (S.Φ (S.p (i + 1))) := by
        by_contra hle; push Not at hle
        have hmem1 : i + 1 ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt1, hle⟩
        have hmax := Finset.le_max' S_le (i + 1) hmem1
        omega
      have hlt_prev : ang (S.Φ (S.p i)) < ang (S.Φ q) :=
        lt_of_le_of_ne hi_le (hnot_eq i hi_lt).symm
      have hst := S.step_Φ i hi_lt
      simp only [hi_lt1, ↓reduceIte] at hst
      refine ⟨i, hi_lt, ?_, ?_⟩
      · rw [cross2_eq_mul_sin_sub (S.Φ_ne_zero (S.hmem i)) hq_ne]
        exact mul_pos (mul_pos (norm_pos_iff.mpr (S.Φ_ne_zero (S.hmem i))) (norm_pos_iff.mpr hq_ne))
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hst.2]))
      · rw [cross2_eq_mul_sin_sub hq_ne (S.Φ_ne_zero (S.hmem (i + 1)))]
        exact mul_pos (mul_pos (norm_pos_iff.mpr hq_ne) (norm_pos_iff.mpr (S.Φ_ne_zero (S.hmem (i +
          1)))))
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hst.2]))
  obtain ⟨i, hi, hc1, hc2⟩ := hex_sec
  refine ⟨i, hi, (S.tri_iff i x).mpr ⟨?_, ?_, ?_⟩⟩
  · have h1 : dotV (crossV (C.u v) (S.p i)) q = cross2 (S.Φ (S.p i)) (S.Φ q) :=
      S.det_eq (S.hmem i).1.2 hqv
    rw [dotV_smul_right] at h1
    exact pos_of_mul_pos_right (h1.symm ▸ hc1) (inv_pos.mpr hav_pos).le
  · have h2 : dotV (crossV (S.p (i + 1)) (C.u v)) q = cross2 (S.Φ q) (S.Φ (S.p (i + 1))) := by
      rw [crossV_dot_cycle (S.p (i + 1)) (C.u v) q]
      exact S.det_eq hqv (S.hmem (i + 1)).1.2
    rw [dotV_smul_right] at h2
    exact pos_of_mul_pos_right (h2.symm ▸ hc2) (inv_pos.mpr hav_pos).le
  · have h3 : dotV (crossV (S.p i) (S.p (i + 1))) q =
        Real.cos (C.theta v) * cross2 (S.Φ (S.p (i + 1)) - S.Φ (S.p i)) (S.Φ q - S.Φ (S.p i)) :=
      S.triple_eq (S.hmem i).1.2 (S.hmem (i + 1)).1.2 hqv
    have hstrict_edge : 0 < cross2 (S.Φ (S.p (i + 1)) - S.Φ (S.p i)) (S.Φ q - S.Φ (S.p i)) := by
      refine lt_of_le_of_ne (S.hedge_nonneg i q hq_face) fun heq0 => ?_
      obtain ⟨wi, hwiV, hwine, hwi1, hwi2⟩ := S.hsupp i
      have hd_ne : S.Φ (S.p (i + 1)) - S.Φ (S.p i) ≠ 0 := fun h => by
        have := S.hcross_pos i
        change 0 < cross2 (S.Φ (S.p i)) (S.Φ (S.p (i + 1))) at this
        rw [sub_eq_zero.mp h, cross2] at this; ring_nf at this; exact lt_irrefl 0 this
      obtain ⟨t, ht⟩ := exists_real_smul_of_cross2_eq_zero hd_ne heq0.symm
      have hq_aff : q = (1 - t) • S.p i + t • S.p (i + 1) := by
        rw [← S.Ψ_Φ hqv, ← S.Ψ_Φ (q := (1 - t) • S.p i + t • S.p (i + 1))
          (by rw [dotV_add_right, dotV_smul_right, dotV_smul_right,
            (S.hmem i).1.2, (S.hmem (i + 1)).1.2]; ring)]
        congr 1
        rw [S.Φ_lin (1 - t) t (S.p i) (S.p (i + 1)) (by ring),
          show S.Φ q = S.Φ (S.p i) + (t : ℂ) * (S.Φ (S.p (i + 1)) - S.Φ (S.p i)) by rw [← ht]; ring]
        push_cast; ring
      have hq_wi : dotV (C.a wi) q = 1 := by
        rw [hq_aff, dotV_add_right, dotV_smul_right, dotV_smul_right, hwi1, hwi2]; ring
      have hlt_wi : dotV (C.a wi) q < 1 := by
        rw [dotV_smul_right, ← div_eq_inv_mul, div_lt_one hav_pos]; exact hx wi hwiV hwine
      linarith
    rw [dotV_smul_right] at h3
    exact pos_of_mul_pos_right (h3.symm ▸ mul_pos (C.cos_pos S.hv) hstrict_edge) (inv_pos.mpr
      hav_pos).le

lemma angle_sum : ∑ i ∈ Finset.range S.k, dihV 0 (C.u v) (S.p i) (S.p (i + 1)) = 2 * Real.pi := by
  have hproj : ∀ q : V3, dotV (C.a v) q = 1 →
      q - dotV q (C.u v) • C.u v = (S.Φ q).re • S.e1 + (S.Φ q).im • S.e2 := fun q hq => by
    have hqu : dotV q (C.u v) = Real.cos (C.theta v) := by
      rw [dotV_comm]
      rw [C.dotV_a_eq, ← div_eq_inv_mul, div_eq_one_iff_eq (C.cos_pos S.hv).ne'] at hq
      exact hq
    rw [hqu]
    conv_lhs => rw [← S.Ψ_Φ hq]
    simp only [Ψ, center]; abel
  have hdot_proj : ∀ q1 q2 : V3, dotV (C.a v) q1 = 1 → dotV (C.a v) q2 = 1 →
      dotV (q1 - dotV q1 (C.u v) • C.u v) (q2 - dotV q2 (C.u v) • C.u v) =
        (S.Φ q1).re * (S.Φ q2).re + (S.Φ q1).im * (S.Φ q2).im := fun q1 q2 h1 h2 => by
    rw [hproj q1 h1, hproj q2 h2]
    simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
      S.h11, S.h22, S.h12, dotV_comm S.e2 S.e1]; ring
  have hnorm_proj : ∀ q : V3, dotV (C.a v) q = 1 → ‖q - dotV q (C.u v) • C.u v‖ = ‖S.Φ q‖ := fun q
    hq => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← dotV_self_eq_norm_sq, hdot_proj q q hq hq, Complex.sq_norm, Complex.normSq_apply]
  have hdih_step : ∀ i < S.k, dihV 0 (C.u v) (S.p i) (S.p (i + 1)) =
      if i + 1 < S.k then ang (S.Φ (S.p (i + 1))) - ang (S.Φ (S.p i))
      else 2 * Real.pi + ang (S.Φ (S.p 0)) - ang (S.Φ (S.p i)) := fun i hi => by
    have hst := S.step_Φ i hi
    rw [dihV_zero_unit S.h33,
      hdot_proj (S.p i) (S.p (i + 1)) (S.hmem i).1.2 (S.hmem (i + 1)).1.2,
      hnorm_proj (S.p i) (S.hmem i).1.2, hnorm_proj (S.p (i + 1)) (S.hmem (i + 1)).1.2,
      dot2_div_norm_eq_cos_sub (S.Φ_ne_zero (S.hmem i)) (S.Φ_ne_zero (S.hmem (i + 1)))]
    split
    · next hlt =>
      simp only [hlt, ↓reduceIte] at hst; exact Real.arccos_cos hst.1.le hst.2.le
    · next hge =>
      have hik : i + 1 = S.k := by omega
      have hp0 : S.p (i + 1) = S.p 0 := by rw [hik]; simpa using S.hper 0
      rw [hp0]; simp only [hge, ↓reduceIte] at hst
      rw [show ang (S.Φ (S.p 0)) - ang (S.Φ (S.p i)) =
          (2 * Real.pi + ang (S.Φ (S.p 0)) - ang (S.Φ (S.p i))) - 2 * Real.pi by ring,
        Real.cos_sub_two_pi]
      exact Real.arccos_cos hst.1.le hst.2.le
  rw [Finset.sum_congr rfl fun i hi => hdih_step i (Finset.mem_range.mp hi)]
  have h1 : ∀ m : ℕ, 0 < m → m ≤ S.k →
      ∑ i ∈ Finset.range m, (if i + 1 < S.k then ang (S.Φ (S.p (i + 1))) - ang (S.Φ (S.p i))
        else 2 * Real.pi + ang (S.Φ (S.p 0)) - ang (S.Φ (S.p i))) =
        if m < S.k then ang (S.Φ (S.p m)) - ang (S.Φ (S.p 0)) else 2 * Real.pi := by
    intro m; induction m with
    | zero => intro h; omega
    | succ n ih =>
      intro _ hn; rw [Finset.sum_range_succ]
      by_cases hn0 : n = 0
      · subst hn0; simp only [Finset.range_zero, Finset.sum_empty, zero_add]; split <;> simp_all
      · have hlt' : n < S.k := by omega
        rw [ih (by omega) (by omega)]; simp only [hlt', ↓reduceIte]; split <;> ring
  simpa using h1 S.k S.hk_pos le_rfl

/-! ## Section 2: Vertex Tangent Wedge, Wedge Split & Non-Coplanarity -/

lemma corner_pos (i : ℕ) :
    0 < cross2 (S.Φ (S.p (i + 1)) - S.Φ (S.p i)) (S.Φ (S.p (i + S.k - 1)) - S.Φ (S.p i)) := by
  have hge := S.hedge_nonneg i (S.p (i + S.k - 1)) (S.hmem (i + S.k - 1)).1
  refine lt_of_le_of_ne hge fun heq0 => ?_
  set z0 := S.Φ (S.p (i + S.k - 1)); set z1 := S.Φ (S.p i); set z2 := S.Φ (S.p (i + 1))
  have h01 : 0 < cross2 z0 z1 := by
    have h := S.hcross_pos (i + S.k - 1)
    change 0 < cross2 (S.Φ (S.p (i + S.k - 1))) (S.Φ (S.p (i + S.k - 1 + 1))) at h
    rw [S.p_prev_succ i] at h; exact h
  have h12 : 0 < cross2 z1 z2 := S.hcross_pos i
  have hid : cross2 (z2 - z1) (z0 - z1) = cross2 z1 z2 + cross2 z0 z1 - cross2 z0 z2 := by
    simp only [cross2, Complex.sub_re, Complex.sub_im]; ring
  have h02 : cross2 z0 z2 = cross2 z0 z1 + cross2 z1 z2 := by linarith [hid, heq0]
  have h02_pos : 0 < cross2 z0 z2 := by linarith
  have hfrac : cross2 z1 z2 / cross2 z0 z2 + cross2 z0 z1 / cross2 z0 z2 = 1 := by
    rw [← add_div, add_comm, ← h02, div_self h02_pos.ne']
  have hp1_eq : S.p i = (cross2 z1 z2 / cross2 z0 z2) • S.p (i + S.k - 1) +
      (cross2 z0 z1 / cross2 z0 z2) • S.p (i + 1) := by
    rw [← S.Ψ_Φ (S.hmem i).1.2,
      ← S.Ψ_Φ (q := (cross2 z1 z2 / cross2 z0 z2) • S.p (i + S.k - 1) +
        (cross2 z0 z1 / cross2 z0 z2) • S.p (i + 1))
        (by rw [dotV_add_right, dotV_smul_right, dotV_smul_right,
          (S.hmem (i + S.k - 1)).1.2, (S.hmem (i + 1)).1.2]; linarith [hfrac])]
    congr 1
    rw [S.Φ_lin _ _ _ _ hfrac]
    have hc := complex_cramer_div h02_pos (z := z1)
    change z1 = ((cross2 z1 z2 / cross2 z0 z2 : ℝ) : ℂ) * z0 +
      ((cross2 z0 z1 / cross2 z0 z2 : ℝ) : ℂ) * z2
    conv_lhs => rw [hc]
  have hmem_seg : S.p i ∈ openSegment ℝ (S.p (i + S.k - 1)) (S.p (i + 1)) :=
    ⟨cross2 z1 z2 / cross2 z0 z2, cross2 z0 z1 / cross2 z0 z2,
      div_pos h12 h02_pos, div_pos h01 h02_pos, hfrac, hp1_eq.symm⟩
  exact S.p_ne_prev i ((S.hmem i).2 (S.hmem (i + S.k - 1)).1 (S.hmem (i + 1)).1 hmem_seg)

lemma affGt_char (i : ℕ) {q1 q2 : V3} (hq1 : dotV (C.a v) q1 = 1) (hq2 : dotV (C.a v) q2 = 1)
    (hq1p : q1 ≠ S.p i) (hq2p : q2 ≠ S.p i) (y : V3) :
    y ∈ affGt ({0, S.p i} : Set V3) {q1, q2} ↔
      ∃ s1 s2 : ℝ, 0 < s1 ∧ 0 < s2 ∧
        y - dotV (C.a v) y • S.p i = s1 • (q1 - S.p i) + s2 • (q2 - S.p i) := by
  have hdis : Disjoint ({0, S.p i} : Set V3) {q1, q2} := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
    · rw [← h, dotV_zero_right] at hq1; norm_num at hq1
    · rw [← h, dotV_zero_right] at hq2; norm_num at hq2
    · exact hq1p h.symm
    · exact hq2p h.symm
  rw [affGt2_2 hdis]; simp only [Set.mem_ofPred_eq, smul_zero, zero_add]
  constructor
  · rintro ⟨_, t2, t3, t4, ht3, ht4, -, rfl⟩
    have hdot : dotV (C.a v) (t2 • S.p i + t3 • q1 + t4 • q2) = t2 + t3 + t4 := by
      simp only [dotV_add_right, dotV_smul_right, (S.hmem i).1.2, hq1, hq2]; ring
    refine ⟨t3, t4, ht3, ht4, ?_⟩; rw [hdot]; module
  · rintro ⟨s1, s2, hs1, hs2, heq⟩
    set c := dotV (C.a v) y
    refine ⟨1 - c, c - s1 - s2, s1, s2, hs1, hs2, by ring, ?_⟩
    have h1 : y = c • S.p i + (s1 • (q1 - S.p i) + s2 • (q2 - S.p i)) := by rw [← heq]; abel
    rw [h1]; module

lemma affGt_u_eq_center_r (i : ℕ) {q1 : V3} (hq1 : dotV (C.a v) q1 = 1) (hq1p : q1 ≠ S.p i) :
    affGt ({0, S.p i} : Set V3) {q1, C.u v} = affGt ({0, S.p i} : Set V3) {q1, C.center v} := by
  have hu_ne_0 : C.u v ≠ 0 := fun h => by
    have := C.norm_u S.hv; rw [h, norm_zero] at this; norm_num at this
  have hu_ne_pi : C.u v ≠ S.p i := fun h => by
    have h1 : dotV (C.a v) (C.u v) = 1 := h ▸ (S.hmem i).1.2
    rw [C.dotV_a_eq, S.h33, mul_one, inv_eq_one] at h1
    have hlt : Real.cos (C.theta v) < 1 := by
      calc Real.cos (C.theta v) < Real.cos 0 :=
            Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
              ⟨(C.htpos v S.hv).1.le, by linarith [(C.htpos v S.hv).2, Real.pi_pos]⟩ (C.htpos v
                S.hv).1
        _ = 1 := Real.cos_zero
    linarith
  have hc_ne_0 : C.center v ≠ 0 := fun h => by
    have := (C.center_mem_face S.hv).2; rw [h, dotV_zero_right] at this; norm_num at this
  have hdis1 : Disjoint ({0, S.p i} : Set V3) {q1, C.u v} := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
    · rw [← h, dotV_zero_right] at hq1; norm_num at hq1
    · exact hu_ne_0 h.symm
    · exact hq1p h.symm
    · exact hu_ne_pi h.symm
  have hdis2 : Disjoint ({0, S.p i} : Set V3) {q1, C.center v} := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
    · rw [← h, dotV_zero_right] at hq1; norm_num at hq1
    · exact hc_ne_0 h.symm
    · exact hq1p h.symm
    · exact S.center_ne_p i h.symm
  rw [affGt2_2 hdis1, affGt2_2 hdis2]
  ext y; simp only [Set.mem_ofPred_eq, smul_zero, zero_add]
  have hcos_pos := C.cos_pos S.hv
  constructor
  · rintro ⟨_, t2, t3, t4, ht3, ht4, -, rfl⟩
    refine ⟨1 - t2 - t3 - t4 / Real.cos (C.theta v), t2, t3, t4 / Real.cos (C.theta v),
      ht3, div_pos ht4 hcos_pos, by ring, ?_⟩
    simp only [center, smul_smul, div_mul_cancel₀ _ hcos_pos.ne']
  · rintro ⟨_, t2, t3, t4, ht3, ht4, -, rfl⟩
    refine ⟨1 - t2 - t3 - t4 * Real.cos (C.theta v), t2, t3, t4 * Real.cos (C.theta v),
      ht3, mul_pos ht4 hcos_pos, by ring, ?_⟩
    simp only [center, smul_smul]

lemma affGt_u_eq_center_l (i : ℕ) {q2 : V3} (hq2 : dotV (C.a v) q2 = 1) (hq2p : q2 ≠ S.p i) :
    affGt ({0, S.p i} : Set V3) {C.u v, q2} = affGt ({0, S.p i} : Set V3) {C.center v, q2} := by
  rw [Set.pair_comm (C.u v) q2, Set.pair_comm (C.center v) q2]
  exact S.affGt_u_eq_center_r i hq2 hq2p

private lemma cross2_ray_off_edge {i j : ℕ} {ε : ℝ} {z : V3}
    (hmem_face : S.p i + ε • z ∈ C.face v)
    (hε_strict : ∀ w ∈ C.V, w ≠ v → dotV (C.a w) (S.p i + ε • z) < 1)
    (hd_ne : S.Φ (S.p (j + 1)) - S.Φ (S.p j) ≠ 0)
    (h0 : cross2 (S.Φ (S.p (j + 1)) - S.Φ (S.p j)) (S.Φ (S.p i + ε • z) - S.Φ (S.p j)) = 0) :
    False := by
  obtain ⟨wi, hwiV, hwine, hwi1, hwi2⟩ := S.hsupp j
  obtain ⟨t, ht⟩ := exists_real_smul_of_cross2_eq_zero hd_ne h0
  have haff : S.p i + ε • z = (1 - t) • S.p j + t • S.p (j + 1) := by
    rw [← S.Ψ_Φ hmem_face.2, ← S.Ψ_Φ (q := (1 - t) • S.p j + t • S.p (j + 1))
      (by rw [dotV_add_right, dotV_smul_right, dotV_smul_right,
        (S.hmem j).1.2, (S.hmem (j + 1)).1.2]; ring)]
    congr 1; rw [S.Φ_lin (1 - t) t (S.p j) (S.p (j + 1)) (by ring)]
    have : S.Φ (S.p i + ε • z) = S.Φ (S.p j) + (t : ℂ) * (S.Φ (S.p (j + 1)) - S.Φ (S.p j)) := by
      rw [← ht]; ring
    rw [this]; push_cast; ring
  have h1 := hε_strict wi hwiV hwine
  rw [haff, dotV_add_right, dotV_smul_right, dotV_smul_right, hwi1, hwi2] at h1; linarith

lemma wedge_eq (i : ℕ) :
    {y : V3 | ∀ w ∈ C.active (S.p i), w ≠ v → dotV (C.a w) y < dotV (C.a v) y} =
      affGt ({0, S.p i} : Set V3) {S.p (i + S.k - 1), S.p (i + 1)} := by
  ext y
  rw [S.affGt_char i (S.hmem (i + S.k - 1)).1.2 (S.hmem (i + 1)).1.2 (S.p_ne_prev i) (S.p_ne_next
    i)]
  set z := y - dotV (C.a v) y • S.p i
  have hzv : dotV (C.a v) z = 0 := by
    simp only [z, dotV_sub_right, dotV_smul_right, (S.hmem i).1.2]; ring
  have hzw_eq : ∀ w ∈ C.active (S.p i), dotV (C.a w) z = dotV (C.a w) y - dotV (C.a v) y := by
    intro w hw; simp only [z, dotV_sub_right, dotV_smul_right, (Finset.mem_filter.mp hw).2]; ring
  have hzp_eq : dotV (C.a v) (S.p i + z) = 1 := by
    rw [dotV_add_right, (S.hmem i).1.2, hzv, add_zero]
  set dz : ℂ := S.Φ (S.p i + z) - S.Φ (S.p i)
  set dprev : ℂ := S.Φ (S.p (i + S.k - 1)) - S.Φ (S.p i)
  set dnext : ℂ := S.Φ (S.p (i + 1)) - S.Φ (S.p i)
  have hcnr : 0 < cross2 dnext dprev := S.corner_pos i
  have hdz_iff : ∀ s1 s2 : ℝ, z = s1 • (S.p (i + S.k - 1) - S.p i) + s2 • (S.p (i + 1) - S.p i) ↔
      dz = (s1 : ℂ) * dprev + (s2 : ℂ) * dnext := fun s1 s2 => by
    have hz_vec : z = dz.re • S.e1 + dz.im • S.e2 := by
      have h := S.diff_eq_Φ hzp_eq (S.hmem i).1.2; simpa [dz] using h
    have hpv_vec : S.p (i + S.k - 1) - S.p i = dprev.re • S.e1 + dprev.im • S.e2 :=
      S.diff_eq_Φ (S.hmem (i + S.k - 1)).1.2 (S.hmem i).1.2
    have hnx_vec : S.p (i + 1) - S.p i = dnext.re • S.e1 + dnext.im • S.e2 :=
      S.diff_eq_Φ (S.hmem (i + 1)).1.2 (S.hmem i).1.2
    constructor
    · intro heq
      have h1 : dz.re • S.e1 + dz.im • S.e2 =
          (s1 * dprev.re + s2 * dnext.re) • S.e1 + (s1 * dprev.im + s2 * dnext.im) • S.e2 := by
        rw [← hz_vec, heq, hpv_vec, hnx_vec]; module
      have hr1 := congrArg (fun x => dotV x S.e1) h1
      have hr2 := congrArg (fun x => dotV x S.e2) h1
      simp only [dotV_add_left, dotV_smul_left, S.h11, S.h22, S.h12, dotV_comm S.e2 S.e1] at hr1 hr2
      apply Complex.ext <;> simp <;> linarith
    · intro heq
      rw [hz_vec, hpv_vec, hnx_vec, heq]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]; module
  have hcone_iff : (∃ s1 s2 : ℝ, 0 < s1 ∧ 0 < s2 ∧ dz = (s1 : ℂ) * dprev + (s2 : ℂ) * dnext) ↔
      0 < cross2 dnext dz ∧ 0 < cross2 dz dprev := by
    constructor
    · rintro ⟨s1, s2, hs1, hs2, hdz⟩
      rw [hdz]
      have h1 : cross2 dnext ((s1 : ℂ) * dprev + (s2 : ℂ) * dnext) = s1 * cross2 dnext dprev := by
        simp only [cross2, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      have h2 : cross2 ((s1 : ℂ) * dprev + (s2 : ℂ) * dnext) dprev = s2 * cross2 dnext dprev := by
        simp only [cross2, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [h1, h2]; exact ⟨mul_pos hs1 hcnr, mul_pos hs2 hcnr⟩
    · rintro ⟨hc1, hc2⟩
      refine ⟨cross2 dnext dz / cross2 dnext dprev, cross2 dz dprev / cross2 dnext dprev,
        div_pos hc1 hcnr, div_pos hc2 hcnr, ?_⟩
      have hc := complex_cramer_div hcnr (z := dz)
      conv_lhs => rw [hc]
      simp only [cross2]; push_cast; ring
  constructor
  · intro hy
    have hneg_act : ∀ w ∈ C.active (S.p i), w ≠ v → dotV (C.a w) z < 0 := fun w hw hne => by
      rw [hzw_eq w hw]; linarith [hy w hw hne]
    let R := C.V.filter (fun w => dotV (C.a w) (S.p i) ≠ 1)
    have hex_ε : ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ C.V, w ≠ v → dotV (C.a w) (S.p i + ε • z) < 1 := by
      by_cases hR : R.Nonempty
      · let δ := R.inf' hR (fun w => 1 - dotV (C.a w) (S.p i))
        let M := R.sup' hR (fun w => |dotV (C.a w) z|) + 1
        have hδ : 0 < δ := (Finset.lt_inf'_iff hR).mpr fun w hw =>
          sub_pos.mpr (lt_of_le_of_ne ((S.hmem i).1.1 w (Finset.mem_filter.mp hw).1)
            (Finset.mem_filter.mp hw).2)
        have hM : 0 < M := by
          obtain ⟨_, hw0⟩ := id hR
          linarith [le_trans (abs_nonneg _) (Finset.le_sup' (f := fun w => |dotV (C.a w) z|) hw0)]
        refine ⟨δ / (2 * M), by positivity, fun w hw hne => ?_⟩
        rw [dotV_add_right, dotV_smul_right]
        by_cases hact : dotV (C.a w) (S.p i) = 1
        · rw [hact]; nlinarith [hneg_act w (Finset.mem_filter.mpr ⟨hw, hact⟩) hne,
            show (0 : ℝ) < δ / (2 * M) by positivity]
        · have hwR : w ∈ R := Finset.mem_filter.mpr ⟨hw, hact⟩
          have h1 : δ ≤ 1 - dotV (C.a w) (S.p i) := Finset.inf'_le _ hwR
          have h2 : |dotV (C.a w) z| ≤ M := by
            linarith [Finset.le_sup' (f := fun w => |dotV (C.a w) z|) hwR]
          have h3 : (δ / (2 * M)) * dotV (C.a w) z ≤ δ / 2 := calc
            (δ / (2 * M)) * dotV (C.a w) z ≤ (δ / (2 * M)) * |dotV (C.a w) z| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
            _ ≤ (δ / (2 * M)) * M := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = δ / 2 := by field_simp [hM.ne']
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hR
        refine ⟨1, zero_lt_one, fun w hw hne => ?_⟩
        have hact : dotV (C.a w) (S.p i) = 1 := by
          by_contra hna
          have : w ∈ R := Finset.mem_filter.mpr ⟨hw, hna⟩
          rw [hR] at this; exact Finset.notMem_empty w this
        rw [dotV_add_right, one_smul, hact]; linarith [hneg_act w (Finset.mem_filter.mpr ⟨hw, hact⟩)
          hne]
    obtain ⟨ε, hε, hε_strict⟩ := hex_ε
    have hmem_face : S.p i + ε • z ∈ C.face v := ⟨fun w hw => by
      by_cases hvw : w = v
      · subst hvw; rw [dotV_add_right, dotV_smul_right, (S.hmem i).1.2, hzv, mul_zero, add_zero]
      · exact (hε_strict w hw hvw).le,
      by rw [dotV_add_right, dotV_smul_right, (S.hmem i).1.2, hzv, mul_zero, add_zero]⟩
    have hΦ_eps : S.Φ (S.p i + ε • z) - S.Φ (S.p i) = (ε : ℂ) * dz := by
      apply Complex.ext <;>
        simp only [Φ, dz, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im,
          show S.p i + ε • z - C.center v = (S.p i - C.center v) + ε • z by abel,
          show S.p i + z - C.center v = (S.p i - C.center v) + z by abel,
          dotV_add_left, dotV_smul_left] <;> ring
    have hc1 : 0 < cross2 dnext dz := by
      have hge := S.hedge_nonneg i (S.p i + ε • z) hmem_face
      change 0 ≤ cross2 dnext (S.Φ (S.p i + ε • z) - S.Φ (S.p i)) at hge
      have hscale : cross2 dnext ((ε : ℂ) * dz) = ε * cross2 dnext dz := by
        simp [cross2]
        ring
      rw [hΦ_eps, hscale] at hge
      refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right hge hε) (Ne.symm fun h0 => ?_)
      have hd_ne : dnext ≠ 0 := fun hd => S.p_ne_next i (by
        rw [← S.Ψ_Φ (S.hmem (i + 1)).1.2, ← S.Ψ_Φ (S.hmem i).1.2, sub_eq_zero.mp hd])
      exact S.cross2_ray_off_edge (j := i) hmem_face hε_strict hd_ne
        (by change cross2 dnext (S.Φ (S.p i + ε • z) - S.Φ (S.p i)) = 0
            rw [hΦ_eps, hscale, h0, mul_zero])
    have hc2 : 0 < cross2 dz dprev := by
      have hp_eq := S.p_prev_succ i
      have hge := S.hedge_nonneg (i + S.k - 1) (S.p i + ε • z) hmem_face
      change 0 ≤ cross2 (S.Φ (S.p (i + S.k - 1 + 1)) - S.Φ (S.p (i + S.k - 1)))
        (S.Φ (S.p i + ε • z) - S.Φ (S.p (i + S.k - 1))) at hge
      rw [hp_eq] at hge
      have hrew : cross2 (S.Φ (S.p i) - S.Φ (S.p (i + S.k - 1)))
          (S.Φ (S.p i + ε • z) - S.Φ (S.p (i + S.k - 1))) = ε * cross2 dz dprev := by
        have h1 : S.Φ (S.p i + ε • z) - S.Φ (S.p (i + S.k - 1)) = (ε : ℂ) * dz - dprev := by
          rw [← hΦ_eps]; simp only [dprev]; ring
        have h2 : S.Φ (S.p i) - S.Φ (S.p (i + S.k - 1)) = -dprev := by simp only [dprev]; ring
        rw [h1, h2]; simp only [cross2, Complex.sub_re, Complex.sub_im, Complex.neg_re,
          Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im];
            ring
      rw [hrew] at hge
      refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right hge hε) (Ne.symm fun h0 => ?_)
      have hd_ne : S.Φ (S.p (i + S.k - 1 + 1)) - S.Φ (S.p (i + S.k - 1)) ≠ 0 := fun hd =>
        S.p_ne_prev i (by
        rw [← S.Ψ_Φ (S.hmem (i + S.k - 1)).1.2, ← S.Ψ_Φ (S.hmem i).1.2]
        rw [hp_eq] at hd; exact congrArg S.Ψ (sub_eq_zero.mp hd).symm)
      exact S.cross2_ray_off_edge (j := i + S.k - 1) hmem_face hε_strict hd_ne
        (by rw [hp_eq, hrew, h0, mul_zero])
    obtain ⟨s1, s2, hs1, hs2, hdz_eq⟩ := hcone_iff.mpr ⟨hc1, hc2⟩
    exact ⟨s1, s2, hs1, hs2, (hdz_iff s1 s2).mpr hdz_eq⟩
  · rintro ⟨s1, s2, hs1, hs2, hz_eq⟩ w hw hne
    have hwV : w ∈ C.V := (Finset.mem_filter.mp hw).1
    have hw1 : dotV (C.a w) (S.p i) = 1 := (Finset.mem_filter.mp hw).2
    have h1 : dotV (C.a w) (S.p (i + S.k - 1) - S.p i) ≤ 0 := by
      rw [dotV_sub_right, hw1]; linarith [(S.hmem (i + S.k - 1)).1.1 w hwV]
    have h2 : dotV (C.a w) (S.p (i + 1) - S.p i) ≤ 0 := by
      rw [dotV_sub_right, hw1]; linarith [(S.hmem (i + 1)).1.1 w hwV]
    have hlt0 : dotV (C.a w) z < 0 := by
      rw [hz_eq, dotV_add_right, dotV_smul_right, dotV_smul_right]
      have hle0 : s1 * dotV (C.a w) (S.p (i + S.k - 1) - S.p i) +
          s2 * dotV (C.a w) (S.p (i + 1) - S.p i) ≤ 0 := by nlinarith
      refine lt_of_le_of_ne hle0 fun heq0 => ?_
      have hb1 : dotV (C.a w) (S.p (i + S.k - 1) - S.p i) = 0 := by nlinarith
      have hb2 : dotV (C.a w) (S.p (i + 1) - S.p i) = 0 := by nlinarith
      have hcw_lt : dotV (C.a w) (C.center v) < 1 := C.center_strict S.hv hwV hne.symm
      set t1 := cross2 dnext (-S.Φ (S.p i)) / cross2 dnext dprev
      set t2 := cross2 (-S.Φ (S.p i)) dprev / cross2 dnext dprev
      have hce : C.center v - S.p i = t1 • (S.p (i + S.k - 1) - S.p i) + t2 • (S.p (i + 1) - S.p i)
        := by
        have hdiv := complex_cramer_div hcnr (z := -S.Φ (S.p i))
        have hφ : S.Φ (C.center v) - S.Φ (S.p i) = (t1 : ℂ) * dprev + (t2 : ℂ) * dnext := by
          rw [S.Φ_center, zero_sub]
          conv_lhs => rw [hdiv]
          simp only [t1, t2, cross2]; push_cast; ring
        rw [S.diff_eq_Φ (C.center_mem_face S.hv).2 (S.hmem i).1.2,
          S.diff_eq_Φ (S.hmem (i + S.k - 1)).1.2 (S.hmem i).1.2,
          S.diff_eq_Φ (S.hmem (i + 1)).1.2 (S.hmem i).1.2, hφ]
        simp only [dprev, dnext, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]; module
      have hdot0 : dotV (C.a w) (C.center v - S.p i) = 0 := by
        rw [hce, dotV_add_right, dotV_smul_right, dotV_smul_right, hb1, hb2]; ring
      rw [dotV_sub_right, hw1] at hdot0; linarith
    rw [hzw_eq w hw] at hlt0; linarith

lemma wedge_split (i : ℕ) :
    Disjoint (affGt ({0, S.p i} : Set V3) {S.p (i + S.k - 1), C.u v})
      (affGt ({0, S.p i} : Set V3) {C.u v, S.p (i + 1)}) ∧
    affGt ({0, S.p i} : Set V3) {S.p (i + S.k - 1), C.u v} ⊆
      affGt ({0, S.p i} : Set V3) {S.p (i + S.k - 1), S.p (i + 1)} ∧
    affGt ({0, S.p i} : Set V3) {C.u v, S.p (i + 1)} ⊆
      affGt ({0, S.p i} : Set V3) {S.p (i + S.k - 1), S.p (i + 1)} ∧
    (∀ y ∈ affGt ({0, S.p i} : Set V3) {S.p (i + S.k - 1), S.p (i + 1)},
      dotV (crossV (S.p i) (C.u v)) y ≠ 0 →
      y ∈ affGt ({0, S.p i} : Set V3) {S.p (i + S.k - 1), C.u v} ∨
      y ∈ affGt ({0, S.p i} : Set V3) {C.u v, S.p (i + 1)}) := by
  rw [S.affGt_u_eq_center_r i (S.hmem (i + S.k - 1)).1.2 (S.p_ne_prev i),
    S.affGt_u_eq_center_l i (S.hmem (i + 1)).1.2 (S.p_ne_next i)]
  set dprev := S.Φ (S.p (i + S.k - 1)) - S.Φ (S.p i)
  set dnext := S.Φ (S.p (i + 1)) - S.Φ (S.p i)
  set dcen := S.Φ (C.center v) - S.Φ (S.p i)
  have hcnr : 0 < cross2 dnext dprev := S.corner_pos i
  have h01 : 0 < cross2 dcen dprev := by
    have h := S.hcross_pos (i + S.k - 1)
    change 0 < cross2 (S.Φ (S.p (i + S.k - 1))) (S.Φ (S.p (i + S.k - 1 + 1))) at h
    rw [S.p_prev_succ i] at h
    have heq : cross2 dcen dprev = cross2 (S.Φ (S.p (i + S.k - 1))) (S.Φ (S.p i)) := by
      simp only [dcen, dprev, S.Φ_center, cross2, Complex.sub_re, Complex.sub_im,
        Complex.zero_re, Complex.zero_im]; ring
    linarith
  have h12 : 0 < cross2 dnext dcen := by
    have h : 0 < cross2 (S.Φ (S.p i)) (S.Φ (S.p (i + 1))) := S.hcross_pos i
    have heq : cross2 dnext dcen = cross2 (S.Φ (S.p i)) (S.Φ (S.p (i + 1))) := by
      simp only [dcen, dnext, S.Φ_center, cross2, Complex.sub_re, Complex.sub_im,
        Complex.zero_re, Complex.zero_im]; ring
    linarith
  have hcen_comb : ∃ a1 a2 : ℝ, 0 < a1 ∧ 0 < a2 ∧
      C.center v - S.p i = a1 • (S.p (i + S.k - 1) - S.p i) + a2 • (S.p (i + 1) - S.p i) := by
    set a1 := cross2 dnext dcen / cross2 dnext dprev
    set a2 := cross2 dcen dprev / cross2 dnext dprev
    refine ⟨a1, a2, div_pos h12 hcnr, div_pos h01 hcnr, ?_⟩
    have hφ : dcen = (a1 : ℂ) * dprev + (a2 : ℂ) * dnext := by
      have hdiv := complex_cramer_div hcnr (z := dcen)
      conv_lhs => rw [hdiv]
      simp only [a1, a2, cross2]; push_cast; ring
    rw [S.diff_eq_Φ (C.center_mem_face S.hv).2 (S.hmem i).1.2,
      S.diff_eq_Φ (S.hmem (i + S.k - 1)).1.2 (S.hmem i).1.2,
      S.diff_eq_Φ (S.hmem (i + 1)).1.2 (S.hmem i).1.2]
    change dcen.re • S.e1 + dcen.im • S.e2 =
      a1 • (dprev.re • S.e1 + dprev.im • S.e2) + a2 • (dnext.re • S.e1 + dnext.im • S.e2)
    rw [hφ]; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]; module
  obtain ⟨a1, a2, ha1, ha2, hcen_eq⟩ := hcen_comb
  have hsign_prev : 0 < dotV (crossV (S.p i) (C.u v)) (S.p (i + S.k - 1) - S.p i) := by
    rw [dotV_sub_right, crossV_dot_self_left, sub_zero,
      crossV_anticomm (S.p i) (C.u v), dotV_neg_left,
      S.det_eq (S.hmem i).1.2 (S.hmem (i + S.k - 1)).1.2]
    have h := S.hcross_pos (i + S.k - 1)
    change 0 < cross2 (S.Φ (S.p (i + S.k - 1))) (S.Φ (S.p (i + S.k - 1 + 1))) at h
    rw [S.p_prev_succ i] at h
    simp only [cross2] at h ⊢; linarith
  have hsign_next : dotV (crossV (S.p i) (C.u v)) (S.p (i + 1) - S.p i) < 0 := by
    rw [dotV_sub_right, crossV_dot_self_left, sub_zero,
      crossV_anticomm (S.p i) (C.u v), dotV_neg_left,
      S.det_eq (S.hmem i).1.2 (S.hmem (i + 1)).1.2]
    have h : 0 < cross2 (S.Φ (S.p i)) (S.Φ (S.p (i + 1))) := S.hcross_pos i
    linarith
  have hsign_cen : dotV (crossV (S.p i) (C.u v)) (C.center v - S.p i) = 0 := by
    rw [dotV_sub_right, crossV_dot_self_left, sub_zero, center, dotV_smul_right,
      crossV_dot_self_right, mul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro y hy1 hy2
    obtain ⟨s1, _, hs1, _, heq1⟩ := (S.affGt_char i (S.hmem (i + S.k - 1)).1.2 (C.center_mem_face
      S.hv).2
      (S.p_ne_prev i) (S.center_ne_p i) y).mp hy1
    obtain ⟨_, t2, _, ht2, heq2⟩ := (S.affGt_char i (C.center_mem_face S.hv).2 (S.hmem (i + 1)).1.2
      (S.center_ne_p i) (S.p_ne_next i) y).mp hy2
    have hv1 : 0 < dotV (crossV (S.p i) (C.u v)) (y - dotV (C.a v) y • S.p i) := by
      rw [heq1, dotV_add_right, dotV_smul_right, dotV_smul_right, hsign_cen, mul_zero, add_zero]
      exact mul_pos hs1 hsign_prev
    have hv2 : dotV (crossV (S.p i) (C.u v)) (y - dotV (C.a v) y • S.p i) < 0 := by
      rw [heq2, dotV_add_right, dotV_smul_right, dotV_smul_right, hsign_cen, mul_zero, zero_add]
      exact mul_neg_of_pos_of_neg ht2 hsign_next
    linarith
  · intro y hy
    obtain ⟨s1, s2, hs1, hs2, heq⟩ := (S.affGt_char i (S.hmem (i + S.k - 1)).1.2 (C.center_mem_face
      S.hv).2
      (S.p_ne_prev i) (S.center_ne_p i) y).mp hy
    rw [S.affGt_char i (S.hmem (i + S.k - 1)).1.2 (S.hmem (i + 1)).1.2 (S.p_ne_prev i) (S.p_ne_next
      i)]
    refine ⟨s1 + s2 * a1, s2 * a2, by nlinarith, mul_pos hs2 ha2, ?_⟩
    rw [heq, hcen_eq]; module
  · intro y hy
    obtain ⟨s1, s2, hs1, hs2, heq⟩ := (S.affGt_char i (C.center_mem_face S.hv).2 (S.hmem (i +
      1)).1.2
      (S.center_ne_p i) (S.p_ne_next i) y).mp hy
    rw [S.affGt_char i (S.hmem (i + S.k - 1)).1.2 (S.hmem (i + 1)).1.2 (S.p_ne_prev i) (S.p_ne_next
      i)]
    refine ⟨s1 * a1, s1 * a2 + s2, mul_pos hs1 ha1, by nlinarith, ?_⟩
    rw [heq, hcen_eq]; module
  · intro y hy hne0
    obtain ⟨s1, s2, hs1, hs2, heq⟩ := (S.affGt_char i (S.hmem (i + S.k - 1)).1.2 (S.hmem (i +
      1)).1.2
      (S.p_ne_prev i) (S.p_ne_next i) y).mp hy
    have hdot_y : dotV (crossV (S.p i) (C.u v)) y =
        s1 * dotV (crossV (S.p i) (C.u v)) (S.p (i + S.k - 1) - S.p i) +
        s2 * dotV (crossV (S.p i) (C.u v)) (S.p (i + 1) - S.p i) := by
      have h := congrArg (fun x => dotV (crossV (S.p i) (C.u v)) x) heq
      conv_lhs at h => rw [dotV_sub_right, dotV_smul_right, crossV_dot_self_left, mul_zero,
        sub_zero]
      rw [dotV_add_right, dotV_smul_right, dotV_smul_right] at h
      exact h
    have hratio : a1 * dotV (crossV (S.p i) (C.u v)) (S.p (i + S.k - 1) - S.p i) +
        a2 * dotV (crossV (S.p i) (C.u v)) (S.p (i + 1) - S.p i) = 0 := by
      have h := congrArg (fun x => dotV (crossV (S.p i) (C.u v)) x) hcen_eq
      rw [hsign_cen, dotV_add_right, dotV_smul_right, dotV_smul_right] at h
      exact h.symm
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · right
      rw [S.affGt_char i (C.center_mem_face S.hv).2 (S.hmem (i + 1)).1.2 (S.center_ne_p i)
        (S.p_ne_next i)]
      refine ⟨s1 / a1, s2 - s1 * a2 / a1, div_pos hs1 ha1, ?_, ?_⟩
      · have hkey : s1 * a2 < s2 * a1 := by nlinarith [hdot_y, hratio, hsign_prev, hsign_next]
        rw [sub_pos, div_lt_iff₀ ha1]; exact hkey
      · rw [heq, hcen_eq, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ ha1.ne',
          show s1 / a1 * a2 = s1 * a2 / a1 by ring]; module
    · left
      rw [S.affGt_char i (S.hmem (i + S.k - 1)).1.2 (C.center_mem_face S.hv).2 (S.p_ne_prev i)
        (S.center_ne_p i)]
      refine ⟨s1 - s2 * a1 / a2, s2 / a2, ?_, div_pos hs2 ha2, ?_⟩
      · have hkey : s2 * a1 < s1 * a2 := by nlinarith [hdot_y, hratio, hsign_prev, hsign_next]
        rw [sub_pos, div_lt_iff₀ ha2]; exact hkey
      · rw [heq, hcen_eq, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ ha2.ne',
          show s2 / a2 * a1 = s2 * a1 / a2 by ring]; module

lemma notcop_prev (i : ℕ) : ¬ Coplanar ({0, S.p i, S.p (i + S.k - 1), C.u v} : Set V3) := by
  have hdet1 : 0 < dotV (crossV (C.u v) (S.p (i + S.k - 1))) (S.p i) := by
    have h := S.hdet (i + S.k - 1); rwa [S.p_prev_succ i] at h
  have hdet2 : dotV (crossV (S.p i) (S.p (i + S.k - 1))) (C.u v) ≠ 0 := by
    rw [crossV_anticomm, dotV_neg_left, crossV_dot_cycle (S.p (i + S.k - 1)) (S.p i) (C.u v),
      crossV_dot_cycle (S.p i) (C.u v) (S.p (i + S.k - 1))]; linarith
  exact not_coplanar_of_triple_ne_zero hdet2

lemma notcop_next (i : ℕ) : ¬ Coplanar ({0, S.p i, C.u v, S.p (i + 1)} : Set V3) := by
  have hdet2 : dotV (crossV (S.p i) (C.u v)) (S.p (i + 1)) ≠ 0 := by
    rw [crossV_anticomm, dotV_neg_left]; linarith [S.hdet i]
  exact not_coplanar_of_triple_ne_zero hdet2

lemma notcop_full (i : ℕ) : ¬ Coplanar ({0, S.p i, S.p (i + S.k - 1), S.p (i + 1)} : Set V3) := by
  have htri : dotV (crossV (S.p i) (S.p (i + S.k - 1))) (S.p (i + 1)) =
      -(Real.cos (C.theta v) * cross2 (S.Φ (S.p (i + 1)) - S.Φ (S.p i))
        (S.Φ (S.p (i + S.k - 1)) - S.Φ (S.p i))) := by
    rw [S.triple_eq (S.hmem i).1.2 (S.hmem (i + S.k - 1)).1.2 (S.hmem (i + 1)).1.2]
    simp only [cross2]; ring
  exact not_coplanar_of_triple_ne_zero (by
    rw [htri]
    linarith [mul_pos (C.cos_pos S.hv) (S.corner_pos i)])

end FaceSetup

/-- Complete `FacePoly C v` structure for every `v ∈ C.V`. -/
theorem exists_facePoly (C : CapConfig) (v : V3) (hv : v ∈ C.V) : Nonempty (C.FacePoly v) := by
  obtain ⟨S⟩ := C.exists_faceSetup v hv
  exact ⟨{
    k := S.k, hk := S.hk, hk_eq := S.hk_eq, p := S.p, hper := S.hper, hmem := S.hmem,
    hinj := S.hinj, hsurj := S.hsurj, hdet := S.hdet, hsupp := S.hsupp,
    htri_sub := S.tri_sub, htri_disj := S.tri_disj, hcover := S.tri_cover,
    hangle_sum := S.angle_sum, hwedge_eq := S.wedge_eq, hwedge_split := S.wedge_split,
    hnotcop_prev := S.notcop_prev, hnotcop_next := S.notcop_next, hnotcop_full := S.notcop_full
  }⟩

end CapConfig
end Kepler.Text.CountSpheres
end

/-! ### Section: `SphericalVoronoi` -/
section

namespace Kepler.Text.CountSpheres

open Kepler.Geom Kepler.Text Kepler.Text.Fan.GaussBonnet MeasureTheory Set
open scoped BigOperators

namespace CapConfig

/-! ## Section 1: Volume & Solid-Angle Helpers -/

private lemma volume_unit_ball_real :
    volume.real (Metric.ball (0 : V3) 1) = 4 * Real.pi / 3 := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three (0 : V3) 1,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma dihV_symm_last (z w w1 w2 : V3) : dihV z w w1 w2 = dihV z w w2 w1 := by
  simp only [dihV, arcV, sub_zero, WithLp.ofLp_zero]
  rw [dotProduct_comm, mul_comm (dist _ _)]

private def maxCone (C : CapConfig) (S : Finset V3) (v : V3) : Set V3 :=
  {x : V3 | ∀ w ∈ S, w ≠ v → dotV (C.a w) x < dotV (C.a v) x}

private lemma isOpen_maxCone (C : CapConfig) (S : Finset V3) (v : V3) : IsOpen (C.maxCone S v) := by
  have heq : C.maxCone S v = ⋂ w ∈ S.erase v, {x : V3 | dotV (C.a w) x < dotV (C.a v) x} := by
    ext x; simp only [maxCone, Set.mem_iInter, Finset.mem_erase, Set.mem_ofPred_eq]
    exact ⟨fun h w ⟨hne, hw⟩ => h w hw hne, fun h w hw hne => h w ⟨hne, hw⟩⟩
  rw [heq]
  exact isOpen_biInter_finset fun w _ =>
    isOpen_lt (dotV_continuous_right (C.a w)) (dotV_continuous_right (C.a v))

private lemma sum_vol_ball_maxCone (C : CapConfig) {S : Finset V3} (hSV : S ⊆ C.V) (hSne :
  S.Nonempty) :
    ∑ v ∈ S, volume.real (Metric.ball (0 : V3) 1 ∩ C.maxCone S v) = 4 * Real.pi / 3 := by
  have hdisj : Set.PairwiseDisjoint (S : Set V3) (fun v => Metric.ball (0 : V3) 1 ∩ C.maxCone S v)
    := by
    intro v hv w hw hvw
    rw [Function.onFun, Set.disjoint_left]
    intro x hxv hxw
    linarith [hxv.2 w hw hvw.symm, hxw.2 v hv hvw]
  have hmeas : ∀ v ∈ S, MeasurableSet (Metric.ball (0 : V3) 1 ∩ C.maxCone S v) := fun v _ =>
    Metric.isOpen_ball.measurableSet.inter (C.isOpen_maxCone S v).measurableSet
  let B : Set V3 := ⋃ v ∈ S, ⋃ w ∈ S.erase v, {x : V3 | dotV (C.a v - C.a w) x = 0}
  have hB_null : volume B = 0 := by
    refine (measure_biUnion_null_iff (Finset.countable_toSet S)).mpr fun v hv => ?_
    refine (measure_biUnion_null_iff (Finset.countable_toSet (S.erase v))).mpr fun w hw => ?_
    exact volume_dotV_eq_zero (sub_ne_zero.mpr
      (C.a_ne_a (hSV hv) (hSV (Finset.mem_of_mem_erase hw)) (Finset.ne_of_mem_erase hw).symm))
  have hcover : Metric.ball (0 : V3) 1 \ B ⊆ ⋃ v ∈ S, (Metric.ball 0 1 ∩ C.maxCone S v) := by
    intro x ⟨hxB, hxnot⟩
    obtain ⟨v, hvS, hvmax⟩ := Finset.exists_max_image S (fun u => dotV (C.a u) x) hSne
    refine Set.mem_biUnion hvS ⟨hxB, fun w hw hne => ?_⟩
    refine lt_of_le_of_ne (hvmax w hw) fun heq => hxnot ?_
    refine Set.mem_biUnion hvS (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne, hw⟩) ?_)
    simp only [Set.mem_ofPred_eq, dotV_sub_left, heq, sub_self]
  have hunion_vol : volume (⋃ v ∈ S, (Metric.ball (0 : V3) 1 ∩ C.maxCone S v)) =
      volume (Metric.ball (0 : V3) 1) := by
    refine le_antisymm (measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)) ?_
    calc volume (Metric.ball (0 : V3) 1)
        = volume (Metric.ball (0 : V3) 1 \ B) := (measure_sdiff_null hB_null).symm
      _ ≤ volume (⋃ v ∈ S, (Metric.ball (0 : V3) 1 ∩ C.maxCone S v)) := measure_mono hcover
  have hfin : ∀ v ∈ S, volume (Metric.ball (0 : V3) 1 ∩ C.maxCone S v) ≠ ⊤ := fun v _ =>
    ne_top_of_le_ne_top (measure_ball_lt_top.ne) (measure_mono Set.inter_subset_left)
  rw [← MeasureTheory.measureReal_biUnion_finset hdisj hmeas hfin, Measure.real_def,
    hunion_vol, ← Measure.real_def, volume_unit_ball_real]

lemma isOpen_openCone (C : CapConfig) (v : V3) : IsOpen (C.openCone v) :=
  C.isOpen_maxCone C.V v

lemma smul_mem_openCone (C : CapConfig) {v : V3} {x : V3} (hx : x ∈ C.openCone v)
    {t : ℝ} (ht : 0 < t) : t • x ∈ C.openCone v := by
  intro w hw hne
  rw [dotV_smul_right, dotV_smul_right]
  exact mul_lt_mul_of_pos_left (hx w hw hne) ht

/-- Solid angles of the open Voronoi cones partition the sphere and sum to `4π`. -/
lemma sum_sol_openCone_eq_four_pi (C : CapConfig) :
    ∑ v ∈ C.V, sol 0 (C.openCone v) = 4 * Real.pi := by
  have hVne : C.V.Nonempty := Finset.card_pos.mp (by have := C.hcard; omega)
  have hsum_vol := C.sum_vol_ball_maxCone Subset.rfl hVne
  calc ∑ v ∈ C.V, sol 0 (C.openCone v)
      = ∑ v ∈ C.V, (3 * volume.real (Metric.ball (0 : V3) 1 ∩ C.openCone v)) :=
        Finset.sum_congr rfl fun v _ => by
          rw [Set.inter_comm]
          exact sol_zero_of_isOpen_cone (C.isOpen_openCone v) (fun y hy t ht => C.smul_mem_openCone
            hy ht)
    _ = 3 * ∑ v ∈ C.V, volume.real (Metric.ball (0 : V3) 1 ∩ C.maxCone C.V v) :=
        (Finset.mul_sum _ _ _).symm
    _ = 3 * (4 * Real.pi / 3) := by rw [hsum_vol]
    _ = 4 * Real.pi := by ring

/-! ## Section 2: Face Triangulation & Girard's Formula -/

lemma sol_openCone_eq_sum_tri (C : CapConfig) {v : V3} (fp : C.FacePoly v) :
    sol 0 (C.openCone v) =
      ∑ i ∈ Finset.range fp.k, sol 0 (affGt ({0} : Set V3) {C.u v, fp.p i, fp.p (i + 1)}) := by
  let T : ℕ → Set V3 := fun i => affGt ({0} : Set V3) {C.u v, fp.p i, fp.p (i + 1)}
  have hTopen : ∀ i, IsOpen (T i) := fun i => isOpen_affGt_zero_triple (fp.hdet i)
  have hTcone : ∀ i, ∀ y ∈ T i, ∀ t : ℝ, 0 < t → t • y ∈ T i := fun i y hy t ht => by
    have hmem := (mem_affGt_zero_triple_iff (fp.hdet i) (y := y)).mp hy
    exact (mem_affGt_zero_triple_iff (fp.hdet i) (y := t • y)).mpr
      ⟨by rw [dotV_smul_right]; exact mul_pos ht hmem.1,
       by rw [dotV_smul_right]; exact mul_pos ht hmem.2.1,
       by rw [dotV_smul_right]; exact mul_pos ht hmem.2.2⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range fp.k : Set ℕ) (fun i => T i ∩ Metric.ball 0 1) :=
    by
    intro i hi j hj hij
    rw [Function.onFun]
    exact (fp.htri_disj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij).mono
      Set.inter_subset_left Set.inter_subset_left
  have hmeas : ∀ i ∈ Finset.range fp.k, MeasurableSet (T i ∩ Metric.ball (0 : V3) 1) := fun i _ =>
    (hTopen i).measurableSet.inter Metric.isOpen_ball.measurableSet
  let B : Set V3 := ⋃ i ∈ Finset.range fp.k, {x : V3 | dotV (crossV (C.u v) (fp.p i)) x = 0}
  have hB_null : volume B = 0 := by
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun i _ => ?_
    exact volume_dotV_eq_zero fun h0 => by
      have := fp.hdet i; rw [h0, dotV_zero_left] at this; exact lt_irrefl 0 this
  have hunion_vol : volume (⋃ i ∈ Finset.range fp.k, (T i ∩ Metric.ball (0 : V3) 1)) =
      volume (C.openCone v ∩ Metric.ball (0 : V3) 1) := by
    refine le_antisymm
      (measure_mono (Set.iUnion₂_subset fun i _ => Set.inter_subset_inter_left _ (fp.htri_sub i)))
        ?_
    calc volume (C.openCone v ∩ Metric.ball (0 : V3) 1)
        = volume ((C.openCone v ∩ Metric.ball (0 : V3) 1) \ B) := (measure_sdiff_null hB_null).symm
      _ ≤ volume (⋃ i ∈ Finset.range fp.k, (T i ∩ Metric.ball (0 : V3) 1)) := by
        refine measure_mono fun x ⟨⟨hxC, hxB⟩, hxnot⟩ => ?_
        have hno : ∀ i < fp.k, dotV (crossV (C.u v) (fp.p i)) x ≠ 0 := fun i hi h0 =>
          hxnot (Set.mem_biUnion (Finset.mem_range.mpr hi) h0)
        obtain ⟨i, hi, hxi⟩ := fp.hcover x hxC hno
        exact Set.mem_biUnion (Finset.mem_range.mpr hi) ⟨hxi, hxB⟩
  have hfin : ∀ i ∈ Finset.range fp.k, volume (T i ∩ Metric.ball (0 : V3) 1) ≠ ⊤ := fun i _ =>
    ne_top_of_le_ne_top (measure_ball_lt_top.ne) (measure_mono Set.inter_subset_right)
  have hsum_vol : ∑ i ∈ Finset.range fp.k, volume.real (T i ∩ Metric.ball (0 : V3) 1) =
      volume.real (C.openCone v ∩ Metric.ball (0 : V3) 1) := by
    rw [← MeasureTheory.measureReal_biUnion_finset hdisj hmeas hfin, Measure.real_def,
      Measure.real_def, hunion_vol]
  rw [sol_zero_of_isOpen_cone (C.isOpen_openCone v) (fun y hy t ht => C.smul_mem_openCone hy ht),
    ← hsum_vol, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (sol_zero_of_isOpen_cone (hTopen i) (hTcone i)).symm

/-- Dihedral angle additivity at vertex `fp.p i` via Carathéodory separation +
`volume_ball_affGt_simple`. -/
lemma dihV_split (C : CapConfig) {v : V3} (hv : v ∈ C.V) (fp : C.FacePoly v) (i : ℕ) :
    dihV 0 (fp.p i) (fp.p (i + fp.k - 1)) (C.u v) +
      dihV 0 (fp.p i) (C.u v) (fp.p (i + 1)) =
    dihV 0 (fp.p i) (fp.p (i + fp.k - 1)) (fp.p (i + 1)) := by
  obtain ⟨_, hsub1, hsub2, hcov⟩ := fp.hwedge_split i
  let A := Metric.ball (0 : V3) 1 ∩ affGt ({0, fp.p i} : Set V3) {fp.p (i + fp.k - 1), C.u v}
  let B := Metric.ball (0 : V3) 1 ∩ affGt ({0, fp.p i} : Set V3) {C.u v, fp.p (i + 1)}
  let D := Metric.ball (0 : V3) 1 ∩ affGt ({0, fp.p i} : Set V3) {fp.p (i + fp.k - 1), fp.p (i + 1)}
  let n : V3 := crossV (fp.p i) (C.u v)
  let H : Set V3 := {y : V3 | dotV n y = 0}
  let U : Set V3 := {y : V3 | 0 < dotV n y}
  have hU_meas : MeasurableSet U := (isOpen_lt continuous_const (dotV_continuous_right
    n)).measurableSet
  have hn_prev : 0 < dotV n (fp.p (i + fp.k - 1)) := by
    have hk : 0 < fp.k := by have := fp.hk; omega
    have hp_eq : fp.p (i + fp.k - 1 + 1) = fp.p i := by
      rw [show i + fp.k - 1 + 1 = i + fp.k by omega, fp.hper]
    have h := fp.hdet (i + fp.k - 1); rw [hp_eq] at h
    simpa only [n] using (by rw [crossV_dot_cycle (fp.p i) (C.u v) (fp.p (i + fp.k - 1))]; exact h)
  have hn_next : dotV n (fp.p (i + 1)) < 0 := by
    simp only [n]; rw [crossV_anticomm, dotV_neg_left]; linarith [fp.hdet i]
  have hH_null : volume H = 0 :=
    volume_dotV_eq_zero fun h0 => by rw [h0, dotV_zero_left] at hn_next; linarith
  have hu_dot : 1 < dotV (C.a v) (C.u v) := by
    rw [C.dotV_a_eq, C.dotV_u_self hv, mul_one, one_lt_inv₀ (C.cos_pos hv)]
    calc Real.cos (C.theta v) < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
            ⟨(C.htpos v hv).1.le, by linarith [(C.htpos v hv).2, Real.pi_pos]⟩ (C.htpos v hv).1
      _ = 1 := Real.cos_zero
  have hA_sub_U : A ⊆ U := by
    intro y ⟨_, hy⟩
    have hdis : Disjoint ({0, fp.p i} : Set V3) {fp.p (i + fp.k - 1), C.u v} := by
      rw [Set.disjoint_left]; intro z hz1 hz2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
      · have h1 := (fp.hmem (i + fp.k - 1)).1.2; rw [← h, dotV_zero_right] at h1; norm_num at h1
      · rw [← h, dotV_zero_right] at hu_dot; linarith
      · rw [← h, crossV_dot_self_left] at hn_prev; exact lt_irrefl 0 hn_prev
      · have h1 := (fp.hmem i).1.2; rw [h] at h1; linarith
    rw [affGt2_2 hdis] at hy
    obtain ⟨_, _, t3, _, ht3, -, -, rfl⟩ := hy
    change 0 < dotV n _
    simp only [n, smul_zero, zero_add, dotV_add_right, dotV_smul_right,
      crossV_dot_self_left, crossV_dot_self_right, mul_zero, zero_add, add_zero]
    exact mul_pos ht3 hn_prev
  have hB_disj_U : Disjoint B U := by
    rw [Set.disjoint_left]; intro y ⟨_, hy⟩ hyU
    have hdis : Disjoint ({0, fp.p i} : Set V3) {C.u v, fp.p (i + 1)} := by
      rw [Set.disjoint_left]; intro z hz1 hz2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
      · rw [← h, dotV_zero_right] at hu_dot; linarith
      · have h1 := (fp.hmem (i + 1)).1.2; rw [← h, dotV_zero_right] at h1; norm_num at h1
      · have h1 := (fp.hmem i).1.2; rw [h] at h1; linarith
      · rw [← h, crossV_dot_self_left] at hn_next; exact lt_irrefl 0 hn_next
    rw [affGt2_2 hdis] at hy
    obtain ⟨_, _, _, t4, -, ht4, -, rfl⟩ := hy
    change 0 < dotV n _ at hyU
    simp only [n, smul_zero, zero_add, dotV_add_right, dotV_smul_right,
      crossV_dot_self_left, crossV_dot_self_right, mul_zero, zero_add, add_zero] at hyU
    nlinarith
  have hinter : (A ∪ B) ∩ U = A := by
    ext y; constructor
    · rintro ⟨hA | hB, hyU⟩
      · exact hA
      · exact (Set.disjoint_left.mp hB_disj_U hB hyU).elim
    · intro hA; exact ⟨Or.inl hA, hA_sub_U hA⟩
  have hdiff : (A ∪ B) \ U = B := by
    ext y; constructor
    · rintro ⟨hA | hB, hnotU⟩
      · exact (hnotU (hA_sub_U hA)).elim
      · exact hB
    · intro hB; exact ⟨Or.inr hB, fun hyU => Set.disjoint_left.mp hB_disj_U hB hyU⟩
  have hvol_eq : volume (A ∪ B) = volume D := by
    refine le_antisymm
      (measure_mono (Set.union_subset (Set.inter_subset_inter_right _ hsub1)
        (Set.inter_subset_inter_right _ hsub2))) ?_
    calc volume D = volume (D \ H) := (measure_sdiff_null hH_null).symm
      _ ≤ volume (A ∪ B) := by
        refine measure_mono fun y ⟨⟨hyB, hyW⟩, hyH⟩ => ?_
        rcases hcov y hyW hyH with h1 | h2
        · exact Or.inl ⟨hyB, h1⟩
        · exact Or.inr ⟨hyB, h2⟩
  have hsum : volume A + volume B = volume D := by
    have hcar := measure_inter_add_sdiff (μ := volume) (A ∪ B) hU_meas
    rw [hinter, hdiff, hvol_eq] at hcar
    exact hcar
  have hA := volume_ball_affGt_simple (r := 1) zero_le_one (fp.hnotcop_prev i)
  have hB := volume_ball_affGt_simple (r := 1) zero_le_one (fp.hnotcop_next i)
  have hD := volume_ball_affGt_simple (r := 1) zero_le_one (fp.hnotcop_full i)
  change volume A = ENNReal.ofReal (dihV 0 (fp.p i) (fp.p (i + fp.k - 1)) (C.u v) * 2 * 1 ^ 3 / 3)
    at hA
  change volume B = ENNReal.ofReal (dihV 0 (fp.p i) (C.u v) (fp.p (i + 1)) * 2 * 1 ^ 3 / 3) at hB
  change volume D = ENNReal.ofReal (dihV 0 (fp.p i) (fp.p (i + fp.k - 1)) (fp.p (i + 1)) * 2 * 1 ^ 3
    / 3) at hD
  rw [hA, hB, hD] at hsum
  have hnn1 : 0 ≤ dihV 0 (fp.p i) (fp.p (i + fp.k - 1)) (C.u v) * 2 * 1 ^ 3 / 3 := by
    have : 0 ≤ dihV 0 (fp.p i) (fp.p (i + fp.k - 1)) (C.u v) := Real.arccos_nonneg _; positivity
  have hnn2 : 0 ≤ dihV 0 (fp.p i) (C.u v) (fp.p (i + 1)) * 2 * 1 ^ 3 / 3 := by
    have : 0 ≤ dihV 0 (fp.p i) (C.u v) (fp.p (i + 1)) := Real.arccos_nonneg _; positivity
  have hnn3 : 0 ≤ dihV 0 (fp.p i) (fp.p (i + fp.k - 1)) (fp.p (i + 1)) * 2 * 1 ^ 3 / 3 := by
    have : 0 ≤ dihV 0 (fp.p i) (fp.p (i + fp.k - 1)) (fp.p (i + 1)) := Real.arccos_nonneg _;
      positivity
  rw [← ENNReal.ofReal_add hnn1 hnn2] at hsum
  have heq := (ENNReal.ofReal_eq_ofReal_iff (add_nonneg hnn1 hnn2) hnn3).mp hsum
  linarith

/-- Girard's theorem for a single Voronoi face `C.openCone v`. -/
lemma sol_openCone_eq_girard (C : CapConfig) {v : V3} (hv : v ∈ C.V) (fp : C.FacePoly v) :
    sol 0 (C.openCone v) =
      (∑ i ∈ Finset.range fp.k, dihV 0 (fp.p i) (fp.p (i + fp.k - 1)) (fp.p (i + 1))) -
      ((fp.k : ℝ) - 2) * Real.pi := by
  have hk : 0 < fp.k := by have := fp.hk; omega
  rw [C.sol_openCone_eq_sum_tri fp]
  have htri : ∀ i ∈ Finset.range fp.k,
      sol 0 (affGt ({0} : Set V3) {C.u v, fp.p i, fp.p (i + 1)}) =
        dihV 0 (C.u v) (fp.p i) (fp.p (i + 1)) +
        dihV 0 (fp.p i) (C.u v) (fp.p (i + 1)) +
        dihV 0 (fp.p (i + 1)) (fp.p i) (C.u v) - Real.pi := fun i _ => by
    rw [sol_affGt_zero_triple (fp.hdet i),
      dihV_symm_last 0 (fp.p i) (fp.p (i + 1)) (C.u v),
      dihV_symm_last 0 (fp.p (i + 1)) (C.u v) (fp.p i)]
  rw [Finset.sum_congr rfl htri]
  have hshift : ∑ i ∈ Finset.range fp.k, dihV 0 (fp.p (i + 1)) (fp.p i) (C.u v) =
      ∑ j ∈ Finset.range fp.k, dihV 0 (fp.p j) (fp.p (j + fp.k - 1)) (C.u v) := by
    refine Finset.sum_bij (fun i _ => (i + 1) % fp.k)
      (fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ hk))
      (fun i hi j hj heq => ?_) (fun j hj => ?_) (fun i hi => ?_)
    · have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      by_cases hi1 : i + 1 < fp.k <;> by_cases hj1 : j + 1 < fp.k
      · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at heq; omega
      · have : j + 1 = fp.k := by omega
        rw [Nat.mod_eq_of_lt hi1, this, Nat.mod_self] at heq; omega
      · have : i + 1 = fp.k := by omega
        rw [Nat.mod_eq_of_lt hj1, this, Nat.mod_self] at heq; omega
      · omega
    · have hj' := Finset.mem_range.mp hj
      refine ⟨(j + fp.k - 1) % fp.k, Finset.mem_range.mpr (Nat.mod_lt _ hk), ?_⟩
      by_cases hj0 : j = 0
      · subst hj0; rw [zero_add, Nat.mod_eq_of_lt (by omega : fp.k - 1 < fp.k),
          show fp.k - 1 + 1 = fp.k by omega, Nat.mod_self]
      · rw [show j + fp.k - 1 = (j - 1) + fp.k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : j - 1 < fp.k), show j - 1 + 1 = j by omega,
          Nat.mod_eq_of_lt hj']
    · have hi' := Finset.mem_range.mp hi
      have h1 : fp.p ((i + 1) % fp.k) = fp.p (i + 1) := by
        by_cases hi1 : i + 1 < fp.k
        · rw [Nat.mod_eq_of_lt hi1]
        · have : i + 1 = fp.k := by omega
          rw [this, Nat.mod_self]; simpa using (fp.hper 0).symm
      have h2 : fp.p ((i + 1) % fp.k + fp.k - 1) = fp.p i := by
        by_cases hi1 : i + 1 < fp.k
        · rw [Nat.mod_eq_of_lt hi1, show i + 1 + fp.k - 1 = i + fp.k by omega, fp.hper]
        · have : i + 1 = fp.k := by omega
          rw [this, Nat.mod_self, zero_add]; congr 1; omega
      rw [h1, h2]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  rw [fp.hangle_sum, hshift]
  have hcomb : ∑ i ∈ Finset.range fp.k, dihV 0 (fp.p i) (C.u v) (fp.p (i + 1)) +
      ∑ j ∈ Finset.range fp.k, dihV 0 (fp.p j) (fp.p (j + fp.k - 1)) (C.u v) =
      ∑ i ∈ Finset.range fp.k, dihV 0 (fp.p i) (fp.p (i + fp.k - 1)) (fp.p (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [add_comm, C.dihV_split hv fp i]
  linarith

/-! ## Section 3: Vertex Angle Sum = `2π` & Euler Degree Bound `∑ k ≤ 6|V| - 12` -/

open Classical in
/-- Interior angle at a vertex of the spherical-cap face polygon. -/
noncomputable def cornerAngle (C : CapConfig) (FP : ∀ v ∈ C.V, C.FacePoly v) (v p : V3) : ℝ :=
  if hv : v ∈ C.V then
    if hp : p ∈ C.faceVerts v then
      let fp := FP v hv
      let idx := Classical.choose (fp.hsurj p hp)
      dihV 0 (fp.p idx) (fp.p (idx + fp.k - 1)) (fp.p (idx + 1))
    else 0
  else 0

/-- At each polytope vertex `p ∈ C.verts`, the face corner angles of all incident faces
`v ∈ C.active p` sum to `2π`. -/
lemma vertex_angle_sum_two_pi (C : CapConfig)
    (FP : ∀ v ∈ C.V, C.FacePoly v) {p : V3} (hp : p ∈ C.verts) :
    ∑ v ∈ C.active p, C.cornerAngle FP v p = 2 * Real.pi := by
  have hAne : (C.active p).Nonempty := Finset.card_pos.mp (by
    have := C.active_card_ge_three hp
    omega)
  have hsum_vol : ∑ v ∈ C.active p, volume.real (Metric.ball (0 : V3) 1 ∩ C.maxCone (C.active p) v)
    =
      4 * Real.pi / 3 := C.sum_vol_ball_maxCone (Finset.filter_subset _ _) hAne
  have hterm : ∀ v ∈ C.active p,
      volume.real (Metric.ball (0 : V3) 1 ∩ C.maxCone (C.active p) v) =
        C.cornerAngle FP v p * 2 / 3 := by
    intro v hvA
    have hv : v ∈ C.V := (Finset.mem_filter.mp hvA).1
    have hpF : p ∈ C.faceVerts v := by
      rw [C.faceVerts_eq_verts_inter_face v hv]
      exact ⟨hp, hp.1, (Finset.mem_filter.mp hvA).2⟩
    simp only [cornerAngle, hv, hpF, ↓reduceDIte]
    set fp := FP v hv
    set idx := Classical.choose (fp.hsurj p hpF)
    have hidx_eq : fp.p idx = p := (Classical.choose_spec (fp.hsurj p hpF)).2
    have hW_eq : C.maxCone (C.active p) v =
        affGt ({0, fp.p idx} : Set V3) {fp.p (idx + fp.k - 1), fp.p (idx + 1)} := by
      simpa only [maxCone, hidx_eq] using fp.hwedge_eq idx
    rw [Measure.real_def, hW_eq, volume_ball_affGt_simple (r := 1) zero_le_one (fp.hnotcop_full
      idx)]
    have hnn : 0 ≤ dihV 0 (fp.p idx) (fp.p (idx + fp.k - 1)) (fp.p (idx + 1)) * 2 * 1 ^ 3 / 3 := by
      have : 0 ≤ dihV 0 (fp.p idx) (fp.p (idx + fp.k - 1)) (fp.p (idx + 1)) := Real.arccos_nonneg _
      positivity
    rw [ENNReal.toReal_ofReal hnn]; ring
  have hsum2 : (∑ v ∈ C.active p, C.cornerAngle FP v p) * 2 / 3 = 4 * Real.pi / 3 := by
    rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_congr rfl hterm, hsum_vol]
  linarith

/-! ## Section 4: Per-Face Area Lower Bound via `sol_triangle_ge_symm` + `jensen_rspa_le` -/

lemma sol_openCone_ge_rspa (C : CapConfig) {v : V3} (hv : v ∈ C.V) (fp : C.FacePoly v) :
    max 0 (regularSphericalPolygonAreaP22 (Real.cos (C.theta v)) fp.k) ≤ sol 0 (C.openCone v) := by
  have hsol_nn : 0 ≤ sol 0 (C.openCone v) := by
    rw [sol_zero_of_isOpen_cone (C.isOpen_openCone v) (fun y hy t ht => C.smul_mem_openCone hy ht)]
    exact mul_nonneg (by norm_num) MeasureTheory.measureReal_nonneg
  refine max_le hsol_nn ?_
  rw [C.sol_openCone_eq_sum_tri fp]
  let β : ℕ → ℝ := fun i => dihV 0 (C.u v) (fp.p i) (fp.p (i + 1))
  have htri_bound : ∀ i < fp.k,
      β i ∈ Set.Icc 0 Real.pi ∧
      β i - 2 * Real.arcsin (Real.cos (C.theta v) * Real.sin (β i / 2)) ≤
        sol 0 (affGt ({0} : Set V3) {C.u v, fp.p i, fp.p (i + 1)}) := by
    intro i _
    obtain ⟨w, hwV, hne, hwp1, hwp2⟩ := fp.hsupp i
    set d := C.a v - C.a w
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr (C.a_ne_a hv hwV hne.symm)
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    set n := ‖d‖⁻¹ • d
    have hn_norm : ‖n‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀ hd_pos.ne']
    have hp1n : dotV n (fp.p i) = 0 := by
      simp only [n, d, dotV_smul_left, dotV_sub_left, (fp.hmem i).1.2, hwp1, sub_self, mul_zero]
    have hp2n : dotV n (fp.p (i + 1)) = 0 := by
      simp only [n, d, dotV_smul_left, dotV_sub_left, (fp.hmem (i + 1)).1.2, hwp2, sub_self,
        mul_zero]
    have hp_u_pos : ∀ q : V3, dotV (C.a v) q = 1 → 0 < dotV (C.u v) q := fun q hq => by
      rw [C.dotV_a_eq, ← div_eq_inv_mul, div_eq_one_iff_eq (C.cos_pos hv).ne'] at hq
      rw [hq]; exact C.cos_pos hv
    have hp1u := hp_u_pos (fp.p i) (fp.hmem i).1.2
    have hp2u := hp_u_pos (fp.p (i + 1)) (fp.hmem (i + 1)).1.2
    have hnu_pos : 0 < dotV n (C.u v) := by
      have hcu : C.u v = (Real.cos (C.theta v))⁻¹ • C.center v := by
        simp only [center, smul_smul, inv_mul_cancel₀ (C.cos_pos hv).ne', one_smul]
      rw [hcu, dotV_smul_right, dotV_smul_left, dotV_sub_left, (C.center_mem_face hv).2]
      exact mul_pos (inv_pos.mpr (C.cos_pos hv))
        (mul_pos (inv_pos.mpr hd_pos) (sub_pos.mpr (C.center_strict hv hwV hne.symm)))
    have hnu_le : dotV n (C.u v) ≤ 1 := by
      have h := abs_real_inner_le_norm n (C.u v)
      rw [inner_eq_dotV, hn_norm, C.norm_u hv, mul_one] at h; exact (abs_le.mp h).2
    have hnu_lt : dotV n (C.u v) < 1 := by
      refine lt_of_le_of_ne hnu_le fun heq1 => ?_
      have hsub0 : dotV (n - C.u v) (n - C.u v) = 0 := by
        rw [dotV_sub_left, dotV_sub_right, dotV_sub_right,
          dotV_self_eq_norm_sq, hn_norm, C.dotV_u_self hv, dotV_comm (C.u v) n, heq1]; norm_num
      have hneq : n = C.u v :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (dotV_self_eq_norm_sq _ ▸ hsub0)))
      rw [hneq] at hp1n; linarith
    have hs_ge : Real.sin (C.theta v) ≤ dotV n (C.u v) := by
      by_contra hlt; push Not at hlt
      set s := dotV n (C.u v)
      have hc2_pos : 0 < 1 - s ^ 2 := by nlinarith
      set c := Real.sqrt (1 - s ^ 2)
      have hc_pos : 0 < c := Real.sqrt_pos.mpr hc2_pos
      set m := c⁻¹ • (C.u v - s • n)
      have hnn_dot : dotV n n = 1 := by rw [dotV_self_eq_norm_sq, hn_norm]; norm_num
      have hdm : dotV (C.u v - s • n) (C.u v - s • n) = 1 - s ^ 2 := by
        have hs_eq : dotV n (C.u v) = s := rfl
        simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right,
          C.dotV_u_self hv, hnn_dot, dotV_comm (C.u v) n, hs_eq]; ring
      have hm_norm : ‖m‖ = 1 := by
        apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        rw [← dotV_self_eq_norm_sq]
        simp only [m, dotV_smul_left, dotV_smul_right, hdm]
        have hc_sq : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hc2_pos.le
        field_simp [hc_pos.ne']; linarith
      have hmn : dotV n m = 0 := by
        simp only [m, dotV_smul_right, dotV_sub_right, dotV_self_eq_norm_sq, hn_norm]; ring
      have hmu : dotV (C.u v) m = c := by
        simp only [m, dotV_smul_right, dotV_sub_right, C.dotV_u_self hv, dotV_comm (C.u v) n]
        have hc_sq : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hc2_pos.le
        have : 1 - s * s = c * c := by linarith
        rw [this]; field_simp [hc_pos.ne']
      have hcos_lt_c : Real.cos (C.theta v) < c := by
        have hsq : Real.cos (C.theta v) ^ 2 < c ^ 2 := by
          rw [Real.sq_sqrt hc2_pos.le]
          have h1 := Real.sin_sq_add_cos_sq (C.theta v)
          nlinarith [C.sin_pos hv]
        nlinarith [C.cos_pos hv]
      have hdom := C.cap_strict_dom hv hwV hne.symm hm_norm (by rw [hmu]; exact hcos_lt_c)
      have hdm0 : dotV d m = 0 := by
        have : dotV n m = ‖d‖⁻¹ * dotV d m := dotV_smul_left _ _ _
        rw [hmn] at this
        exact (mul_eq_zero.mp this.symm).resolve_left (inv_pos.mpr hd_pos).ne'
      rw [dotV_sub_left] at hdm0
      linarith [hdom.1, hdom.2]
    have hres := sol_triangle_ge_symm (C.norm_u hv) hn_norm (C.htpos v hv).1 (C.htpos v hv).2
      hs_ge hnu_lt hp1n hp2n hp1u hp2u (fp.hdet i)
    exact ⟨⟨hres.1.le, hres.2.1.le⟩, hres.2.2⟩
  have hcos_lt : Real.cos (C.theta v) < 1 := by
    calc Real.cos (C.theta v) < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
            ⟨(C.htpos v hv).1.le, by linarith [(C.htpos v hv).2, Real.pi_pos]⟩ (C.htpos v hv).1
      _ = 1 := Real.cos_zero
  calc regularSphericalPolygonAreaP22 (Real.cos (C.theta v)) fp.k
      ≤ ∑ i ∈ Finset.range fp.k, (β i - 2 * Real.arcsin (Real.cos (C.theta v) * Real.sin (β i / 2)))
        :=
        jensen_rspa_le (C.cos_pos hv) hcos_lt (by have := fp.hk; omega) β
          (fun i hi => (htri_bound i hi).1) fp.hangle_sum
    _ ≤ ∑ i ∈ Finset.range fp.k, sol 0 (affGt ({0} : Set V3) {C.u v, fp.p i, fp.p (i + 1)}) :=
        Finset.sum_le_sum fun i hi => (htri_bound i (Finset.mem_range.mp hi)).2

/-! ## Section 5: Main Spherical Voronoi Counting Theorem -/

theorem exists_spherical_voronoi_counts (C : CapConfig) :
    ∃ k : V3 → ℕ,
      (∀ v ∈ C.V, 3 ≤ k v) ∧
      (∑ v ∈ C.V, k v) ≤ 6 * C.V.card - 12 ∧
      (∑ v ∈ C.V, max 0 (regularSphericalPolygonAreaP22 (Real.cos (C.theta v)) (k v))) ≤
        4 * Real.pi := by
  let FP : ∀ v ∈ C.V, C.FacePoly v := fun v hv => Classical.choice (C.exists_facePoly v hv)
  let k : V3 → ℕ := fun v => if hv : v ∈ C.V then (FP v hv).k else 3
  refine ⟨k, fun v hv => by simp only [k, hv, ↓reduceDIte]; exact (FP v hv).hk, ?_, ?_⟩
  · let Wfin : Finset V3 := C.verts_finite.toFinset
    have hmem_to_filter : ∀ v (hv : v ∈ C.V) (fp : C.FacePoly v) i,
        fp.p i ∈ Wfin.filter (fun p => v ∈ C.active p) := fun v hv fp i => by
      have hmem := fp.hmem i
      rw [C.faceVerts_eq_verts_inter_face v hv] at hmem
      exact Finset.mem_filter.mpr ⟨C.verts_finite.mem_toFinset.mpr hmem.1,
        Finset.mem_filter.mpr ⟨hv, hmem.2.2⟩⟩
    have hfilter_surj : ∀ v (hv : v ∈ C.V) (fp : C.FacePoly v) p,
        p ∈ Wfin.filter (fun p => v ∈ C.active p) →
        ∃ i, ∃ (_ : i ∈ Finset.range fp.k), fp.p i = p := fun v hv fp p hpF => by
      have hpV : p ∈ C.verts := C.verts_finite.mem_toFinset.mp (Finset.mem_filter.mp hpF).1
      have hpA : dotV (C.a v) p = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpF).2).2
      have hpfv : p ∈ C.faceVerts v := by
        rw [C.faceVerts_eq_verts_inter_face v hv]; exact ⟨hpV, hpV.1, hpA⟩
      obtain ⟨i, hi, rfl⟩ := fp.hsurj p hpfv
      exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
    have hface_bij : ∀ v (hv : v ∈ C.V),
        (∑ i ∈ Finset.range (FP v hv).k,
          dihV 0 ((FP v hv).p i) ((FP v hv).p (i + (FP v hv).k - 1)) ((FP v hv).p (i + 1))) =
        ∑ p ∈ Wfin.filter (fun p => v ∈ C.active p), C.cornerAngle FP v p := fun v hv => by
      set fp := FP v hv
      refine Finset.sum_bij (fun i _ => fp.p i) (fun i _ => hmem_to_filter v hv fp i)
        (fun i hi j hj heq => fp.hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) heq)
        (hfilter_surj v hv fp) fun i hi => ?_
      have hmem := fp.hmem i
      simp only [cornerAngle, hv, hmem, ↓reduceDIte]
      set idx := Classical.choose (fp.hsurj (fp.p i) hmem)
      have hspec := Classical.choose_spec (fp.hsurj (fp.p i) hmem)
      rw [fp.hinj idx hspec.1 i (Finset.mem_range.mp hi) hspec.2]
    have hface_card : ∀ v (hv : v ∈ C.V),
        k v = (Wfin.filter (fun p => v ∈ C.active p)).card := fun v hv => by
      simp only [k, hv, ↓reduceDIte]
      set fp := FP v hv
      rw [(Finset.card_range fp.k).symm]
      exact Finset.card_bij (fun i _ => fp.p i) (fun i _ => hmem_to_filter v hv fp i)
        (fun i hi j hj heq => fp.hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) heq)
        (hfilter_surj v hv fp)
    have hact_sub : ∀ p : V3, C.active p ⊆ C.V := fun p => Finset.filter_subset _ _
    have hinc_eq : ∑ v ∈ C.V, k v = ∑ p ∈ Wfin, (C.active p).card := calc
      ∑ v ∈ C.V, k v = ∑ v ∈ C.V, ∑ p ∈ Wfin, (if v ∈ C.active p then 1 else 0) :=
        Finset.sum_congr rfl fun v hv => by rw [hface_card v hv, Finset.card_filter]
      _ = ∑ p ∈ Wfin, ∑ v ∈ C.V, (if v ∈ C.active p then 1 else 0) := Finset.sum_comm
      _ = ∑ p ∈ Wfin, (C.active p).card := Finset.sum_congr rfl fun p _ => by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hact_sub
          p)]
    have h3W : 3 * Wfin.card ≤ ∑ v ∈ C.V, k v := by
      rw [hinc_eq]
      calc 3 * Wfin.card = ∑ _p ∈ Wfin, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ p ∈ Wfin, (C.active p).card := Finset.sum_le_sum fun p hp =>
            C.active_card_ge_three (C.verts_finite.mem_toFinset.mp hp)
    have hang_double : (∑ v ∈ C.V, ∑ p ∈ Wfin.filter (fun p => v ∈ C.active p), C.cornerAngle FP v
      p) =
        2 * Real.pi * (Wfin.card : ℝ) := by
      rw [Finset.sum_congr rfl fun v _ => by rw [Finset.sum_filter], Finset.sum_comm]
      have h2 : ∀ p ∈ Wfin,
          (∑ v ∈ C.V, if v ∈ C.active p then C.cornerAngle FP v p else 0) = 2 * Real.pi := fun p hpW
            => by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hact_sub p)]
        exact C.vertex_angle_sum_two_pi FP (C.verts_finite.mem_toFinset.mp hpW)
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]; ring
    have h4pi : (4 * Real.pi : ℝ) =
        2 * Real.pi * (Wfin.card : ℝ) - Real.pi * ((∑ v ∈ C.V, k v : ℕ) : ℝ) +
          2 * Real.pi * (C.V.card : ℝ) := by
      have hgir : ∑ v ∈ C.V, sol 0 (C.openCone v) =
          ∑ v ∈ C.V, ((∑ p ∈ Wfin.filter (fun p => v ∈ C.active p), C.cornerAngle FP v p) -
            ((k v : ℝ) - 2) * Real.pi) :=
        Finset.sum_congr rfl fun v hv => by
          rw [C.sol_openCone_eq_girard hv (FP v hv), hface_bij v hv]
          simp only [k, hv, ↓reduceDIte]
      rw [C.sum_sol_openCone_eq_four_pi, Finset.sum_sub_distrib, hang_double] at hgir
      have hsumk : ∑ v ∈ C.V, ((k v : ℝ) - 2) * Real.pi =
          Real.pi * ((∑ v ∈ C.V, k v : ℕ) : ℝ) - 2 * Real.pi * (C.V.card : ℝ) := by
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
          nsmul_eq_mul, Nat.cast_sum]
        ring
      linarith
    have hreal_euler : 2 * (Wfin.card : ℝ) + 2 * (C.V.card : ℝ) - ((∑ v ∈ C.V, k v : ℕ) : ℝ) = 4 :=
      mul_left_cancel₀ Real.pi_ne_zero (by linarith : Real.pi * _ = Real.pi * 4)
    have hnat_euler : 2 * Wfin.card + 2 * C.V.card = (∑ v ∈ C.V, k v) + 4 := by
      have h : ((2 * Wfin.card + 2 * C.V.card : ℕ) : ℝ) = (((∑ v ∈ C.V, k v) + 4 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_ofNat]
        linarith
      exact Nat.cast_injective h
    have hV13 := C.hcard
    omega
  · calc ∑ v ∈ C.V, max 0 (regularSphericalPolygonAreaP22 (Real.cos (C.theta v)) (k v))
        ≤ ∑ v ∈ C.V, sol 0 (C.openCone v) := Finset.sum_le_sum fun v hv => by
          simp only [k, hv, ↓reduceDIte]; exact C.sol_openCone_ge_rspa hv (FP v hv)
      _ = 4 * Real.pi := C.sum_sol_openCone_eq_four_pi

end CapConfig
end Kepler.Text.CountSpheres
end

/-! ### Section: `Assembly` -/
section

namespace Kepler.Text

open Kepler.Geom Kepler.Text.CountSpheres
open scoped BigOperators

private lemma not_localAnnulus_to_lfun_sum {V : Set V3} (hfin : V.Finite)
    (hV : V ⊆ ballAnnulus) (hloc : ¬ localAnnulusInequality V) :
    12 < ∑ v ∈ hfin.toFinset, lfun (‖v‖ / 2) := by
  unfold localAnnulusInequality at hloc
  rw [setSum, dite_eq_left hfin] at hloc
  push Not at hloc
  have heq : ∑ v ∈ hfin.toFinset, lmfun (hl [0, v]) = ∑ v ∈ hfin.toFinset, lfun (‖v‖ / 2) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvA := (ckq_in_ball_annulus v).mp (hV (hfin.mem_toFinset.mp hv))
    rw [cs_hl_center, cs_lmfun_eq_lfun (by linarith [hvA.2.1])]
  linarith

/-- HOL `DLWCHEM` (`counting_spheres.hl:7063`) — direct spherical Voronoi proof. -/
theorem DLWCHEM_full (V : Set V3) (hP : Packing V) (hpa : packIneqDefAP22)
    (hV : V ⊆ ballAnnulus) (hloc : ¬ localAnnulusInequality V) :
    V.ncard = 13 ∨ V.ncard = 14 ∨ V.ncard = 15 := by
  classical
  have hfin : V.Finite := fat_lemma1 V hP hV
  have h13 : 13 ≤ V.ncard := cs_lmfun_ineq_center_imp_13 V hfin hV hloc
  obtain ⟨V', hV'a, hV'p, hV'ws, hV'fin, hWV, -, hV'loc, hV'13⟩ :=
    cs_saturate_ball_annulus V ∅ 2 hP hV hloc (Set.empty_subset _)
      ⟨le_refl 2, show (2 : ℝ) ≤ 2 * h0 from by norm_num [h0]⟩
      fun a _ ha _ _ => absurd ha (Set.notMem_empty a)
  let Vfin : Finset V3 := hV'fin.toFinset
  have hVfin_coe : (Vfin : Set V3) = V' := hV'fin.coe_toFinset
  have hcard13 : 13 ≤ Vfin.card := by
    rwa [← Set.ncard_eq_toFinset_card V' hV'fin]
  let θ : V3 → ℝ := fun v => acs (‖v‖ / 4) - Real.pi / 6
  let C : CapConfig :=
    { V := Vfin
      theta := θ
      r := 2
      hV := by rwa [hVfin_coe]
      hP := by rwa [hVfin_coe]
      hws := by rwa [hVfin_coe]
      hr := ⟨le_refl 2, by norm_num [h0]⟩
      hcard := hcard13
      htheta := fun v hv w hw hvw => by
        have hv' : v ∈ V' := hV'fin.mem_toFinset.mp hv
        have hw' : w ∈ V' := hV'fin.mem_toFinset.mp hw
        exact cs_YSSKQOY_VECTOR v w (hV'a hv') (hV'a hw')
          (le_of_not_gt fun h => hvw (hV'p v hv' w hw' h))
      htpos := fun v hv => cs_THETA_BOUNDS v (hV'a (hV'fin.mem_toFinset.mp hv)) }
  obtain ⟨k, hk3, hksum, hasum⟩ := C.exists_spherical_voronoi_counts
  have hcos_eq : ∀ v ∈ Vfin,
      Real.cos (θ v) = ‖v‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2 := by
    intro v hv
    have hvn := (ckq_in_ball_annulus v).mp (hV'a (hV'fin.mem_toFinset.mp hv))
    have hh0 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
    have h1 := cs_cosg (‖v‖ / 2) ⟨by linarith [hvn.1], by linarith [hvn.2.1, hh0]⟩
    simpa only [θ, show ‖v‖ / 2 / 2 = ‖v‖ / 4 by ring] using h1
  have hasum' : ∑ v ∈ Vfin, max 0 (regularSphericalPolygonAreaP22
      (‖v‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2) (k v)) ≤ 4 * Real.pi := by
    refine le_trans (le_of_eq ?_) hasum
    exact Finset.sum_congr rfl fun v hv => by rw [hcos_eq v hv]
  have hksum' : ∑ v ∈ Vfin, (k v : ℝ) ≤ ((6 * Vfin.card - 12 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hksum
  have hn16 : Vfin.card < 16 :=
    cs_DLWCHEM_sum k hpa (by omega)
      (fun v hv => by
        have hvn := (ckq_in_ball_annulus v).mp (hV'a (hV'fin.mem_toFinset.mp hv))
        exact ⟨hk3 v hv, by linarith [hvn.1], by linarith [hvn.2.1]⟩)
      hksum' hasum' (not_localAnnulus_to_lfun_sum hV'fin hV'a hV'loc)
  have hV'16 : V'.ncard < 16 := by rwa [Set.ncard_eq_toFinset_card V' hV'fin]
  have hV16 : V.ncard < 16 := lt_of_le_of_lt (Set.ncard_le_ncard hWV hV'fin) hV'16
  omega

/-- HOL `XULJEPR` (`counting_spheres.hl:7191`) — direct spherical Voronoi proof. -/
theorem XULJEPR_full (V : Set V3) (hP : Packing V) (hV : V ⊆ ballAnnulus)
    (hpa : packIneqDefAP22)
    (hv : ∃ v ∈ V, ‖v‖ = 2 ∧ ∀ u ∈ V, u ≠ v → 2 * h0 ≤ dist u v) :
    localAnnulusInequality V := by
  classical
  by_contra hloc
  obtain ⟨v0, hv0V, hv0n, hfar⟩ := hv
  obtain ⟨V', hV'a, hV'p, hV'ws, hV'fin, hWV, hV'sep, hV'loc, hV'13⟩ :=
    cs_saturate_ball_annulus V {v0} (2 * h0) hP hV hloc
      (fun a ha => by rw [Set.mem_singleton_iff.mp ha]; exact hv0V)
      ⟨show (2 : ℝ) ≤ 2 * h0 from by norm_num [h0], le_refl _⟩
      (by
        intro a w ha hw hlt
        have ha0 : a = v0 := Set.mem_singleton_iff.mp ha
        subst ha0; by_contra hne
        have hle : 2 * h0 ≤ dist w a := hfar w hw fun he => hne he.symm
        rw [dist_comm a w] at hlt; linarith)
  have hfarV' : ∀ w ∈ V', w ≠ v0 → 2 * h0 ≤ dist w v0 := by
    intro w hw' hne; by_contra hlt
    exact hne (hV'sep v0 w (Set.mem_singleton v0) hw'
      (show dist v0 w < 2 * h0 from by rw [dist_comm]; exact not_le.mp hlt)).symm
  let Vfin : Finset V3 := hV'fin.toFinset
  have hVfin_coe : (Vfin : Set V3) = V' := hV'fin.coe_toFinset
  have hcard13 : 13 ≤ Vfin.card := by rwa [← Set.ncard_eq_toFinset_card V' hV'fin]
  let θ : V3 → ℝ := fun z => if z = v0 then (0.797 : ℝ) else acs (‖z‖ / 4) - Real.pi / 6
  let C : CapConfig :=
    { V := Vfin
      theta := θ
      r := 2 * h0
      hV := by rwa [hVfin_coe]
      hP := by rwa [hVfin_coe]
      hws := by rwa [hVfin_coe]
      hr := ⟨by norm_num [h0], le_refl _⟩
      hcard := hcard13
      htheta := fun v hv w hw hvw =>
        cs_YSSKQOY_VECTOR2_ALT V' v w v0 hV'a hV'p
          (hV'fin.mem_toFinset.mp hv) (hV'fin.mem_toFinset.mp hw) hvw hfarV' hpa hv0n
      htpos := fun v hv => by
        dsimp only [θ]
        by_cases hvv0 : v = v0
        · rw [ite_eq_left hvv0]; exact ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
        · rw [ite_eq_right hvv0]; exact cs_THETA_BOUNDS v (hV'a (hV'fin.mem_toFinset.mp hv)) }
  obtain ⟨k, hk3, hksum, hasum⟩ := C.exists_spherical_voronoi_counts
  have hcos_eq : ∀ v ∈ Vfin, Real.cos (θ v) =
      if v = v0 then Real.cos 0.797
      else ‖v‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2 := by
    intro v hv
    dsimp only [θ]
    by_cases hvv0 : v = v0
    · simp only [ite_eq_left hvv0]
    · simp only [ite_eq_right hvv0]
      have hvn := (ckq_in_ball_annulus v).mp (hV'a (hV'fin.mem_toFinset.mp hv))
      have hh0 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
      have h1 := cs_cosg (‖v‖ / 2) ⟨by linarith [hvn.1], by linarith [hvn.2.1, hh0]⟩
      simpa only [show ‖v‖ / 2 / 2 = ‖v‖ / 4 by ring] using h1
  have hasum' : ∑ v ∈ Vfin, max 0 (regularSphericalPolygonAreaP22
      (if v = v0 then Real.cos 0.797
        else ‖v‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2) (k v)) ≤ 4 * Real.pi := by
    refine le_trans (le_of_eq ?_) hasum
    exact Finset.sum_congr rfl fun v hv => by rw [hcos_eq v hv]
  have hksum' : ∑ v ∈ Vfin, (k v : ℝ) ≤ ((6 * Vfin.card - 12 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hksum
  exact cs_XULJEPR_sum (V := Vfin) k v0 hpa (hV'fin.mem_toFinset.mpr (hWV hv0V))
    (show 12 < Vfin.card by omega) hv0n
    (fun v hv => by
      have hvn := (ckq_in_ball_annulus v).mp (hV'a (hV'fin.mem_toFinset.mp hv))
      exact ⟨hk3 v hv, by linarith [hvn.1], by linarith [hvn.2.1]⟩)
    hksum' hasum' (not_localAnnulus_to_lfun_sum hV'fin hV'a hV'loc)

end Kepler.Text
end
