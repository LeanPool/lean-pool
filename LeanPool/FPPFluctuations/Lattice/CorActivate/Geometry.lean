/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorFill.Certificate
import LeanPool.FPPFluctuations.Lattice.CorCross.Geometry
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice

/-! A common horizontal translation puts a tube strictly between the two
faces while keeping both endpoints close to their original positions. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem corActivate_column_add (k : ℤ) (x y : Vertex 1) :
    corColumn k (x + y) = corColumn k x + corColumn k y := by
  simp only [corColumn, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

theorem corActivate_radius_horizontal (k d : ℤ) :
    corRadius k (corVtx k d 0) = d.natAbs := by
  simp [corRadius]

theorem corActivate_tube_zero_right {k : ℤ} {z : Vertex 1} {h : ℝ} (hh : 0 ≤ h) :
    (0 : Vertex 1) ∈ corTube k z h ∧ z ∈ corTube k z h := by
  constructor
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [corPointRadius] using hh⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [corPointRadius] using hh⟩

private theorem corActivate_tube_column_bounds {k : ℤ} {z u a : Vertex 1} {h : ℝ}
    (hu : u - a ∈ corTube k z h) :
    (corColumn k a : ℝ) + min 0 (corColumn k z : ℝ) - h ≤ (corColumn k u : ℝ) ∧
      (corColumn k u : ℝ) ≤ (corColumn k a : ℝ) + max 0 (corColumn k z : ℝ) + h := by
  obtain ⟨t, ht, htu⟩ := hu
  have ha := (le_max_left _ _).trans htu
  change |((u - a).1 : ℝ) - t * (z.1 : ℝ) + (k : ℝ) *
    (((u - a).2 0 : ℝ) - t * (z.2 0 : ℝ))| ≤ h at ha
  have hc : |(corColumn k u : ℝ) - corColumn k a - t * (corColumn k z : ℝ)| ≤ h := by
    convert ha using 1
    simp only [corColumn, Int.cast_add, Int.cast_mul, Prod.fst_sub, Prod.snd_sub,
      Pi.sub_apply, Int.cast_sub]
    ring_nf
  obtain ⟨hl, hr⟩ := abs_le.mp hc
  by_cases hz : 0 ≤ (corColumn k z : ℝ)
  · rw [min_eq_left hz, max_eq_right hz]
    have h₁ := mul_nonneg ht.1 hz
    have h₂ := mul_le_of_le_one_left hz ht.2
    exact ⟨by linarith only [hl, h₁], by linarith only [hr, h₂]⟩
  · have hz' := le_of_not_ge hz
    rw [min_eq_right hz', max_eq_left hz']
    have h₁ := mul_nonpos_of_nonneg_of_nonpos ht.1 hz'
    have h₂ := mul_le_mul_of_nonpos_right ht.2 hz'
    exact ⟨by linarith only [hl, h₂], by linarith only [hr, h₁]⟩

theorem corActivate_exists_tube_shift {k N : ℤ} {x y : Vertex 1} {l : ℕ} {h : ℝ}
    (_hh : 0 ≤ h) (hm : ⌈h⌉₊ + 1 ≤ l) (hN : 3 * (l : ℤ) ≤ N)
    (hx : corInStrip k 0 N x) (hy : corInStrip k 0 N y) (hz : corRadius k (y - x) = l) :
    ∃ d : ℤ, d.natAbs ≤ ⌈h⌉₊ + 1 ∧
      ∀ v : Vertex 1, v - (x + corVtx k d 0) ∈ corTube k (y - x) h →
        (0 < corColumn k v ∧ corColumn k v < N) ∧ v ∈ corBox k x (3 * l) := by
  let m : ℤ := (⌈h⌉₊ : ℤ) + 1
  let s := corColumn k x
  let t := corColumn k y
  let lo := m - min s t
  let hi := N - m - max s t
  let d := max lo (min 0 hi)
  have hc : |t - s| ≤ (l : ℤ) := by
    rw [← corColumn_sub, ← Int.natCast_natAbs, ← hz]
    exact_mod_cast (le_max_left (corColumn k (y - x)).natAbs _)
  have hm' : m ≤ (l : ℤ) := by dsimp only [m]; exact_mod_cast hm
  obtain ⟨hsl, hsr⟩ := hx
  obtain ⟨htl, htr⟩ := hy
  change 0 ≤ s at hsl
  change s ≤ N at hsr
  change 0 ≤ t at htl
  change t ≤ N at htr
  have hspan : max s t - min s t ≤ (l : ℤ) := by
    rcases le_total s t with H | H
    · simpa only [max_eq_right H, min_eq_left H] using (abs_le.mp hc).2
    · rw [max_eq_left H, min_eq_right H]
      have hh := (abs_le.mp hc).1
      omega
  have hlohi : lo ≤ hi := by dsimp only [lo, hi]; omega
  have hlo : lo ≤ d := le_max_left ..
  have hhi : d ≤ hi := max_le hlohi (min_le_right ..)
  have hdm : d.natAbs ≤ ⌈h⌉₊ + 1 := by
    have h1 : 0 ≤ min s t := le_min hsl htl
    have h2 : max s t ≤ N := max_le hsr htr
    have h3 : 0 ≤ m := by dsimp only [m]; positivity
    have h4 : |d| ≤ m := by
      apply abs_le.mpr
      dsimp only [d, lo, hi]
      omega
    rw [← Int.natCast_natAbs] at h4
    dsimp only [m] at h4
    exact_mod_cast h4
  refine ⟨d, hdm, fun v hv => ⟨?_, ?_⟩⟩
  · have hcm : h < (m : ℝ) := by
      have hh' := Nat.le_ceil h
      push_cast [m]
      linarith only [hh']
    have hb := corActivate_tube_column_bounds hv
    rw [corActivate_column_add, corColumn_corVtx, Int.cast_add, corColumn_sub, Int.cast_sub] at hb
    have hmin : (s : ℝ) + min 0 ((t : ℝ) - s) = (min s t : ℤ) := by
      rcases le_total s t with H | H
      · rw [min_eq_left H, min_eq_left (sub_nonneg.mpr (by exact_mod_cast H))]
        ring
      · rw [min_eq_right H, min_eq_right (sub_nonpos.mpr (by exact_mod_cast H))]
        ring
    have hmax : (s : ℝ) + max 0 ((t : ℝ) - s) = (max s t : ℤ) := by
      rcases le_total s t with H | H
      · rw [max_eq_right H, max_eq_right (sub_nonneg.mpr (by exact_mod_cast H))]
        ring
      · rw [max_eq_left H, max_eq_left (sub_nonpos.mpr (by exact_mod_cast H))]
        ring
    have hld : (m : ℝ) ≤ (min s t : ℤ) + d := by
      exact_mod_cast (show m ≤ min s t + d by dsimp only [lo] at hlo; omega)
    have hrd : (max s t : ℤ) + (d : ℝ) ≤ (N : ℝ) - m := by
      exact_mod_cast (show max s t + d ≤ N - m by dsimp only [hi] at hhi; omega)
    change (s : ℝ) + d + min 0 ((t : ℝ) - s) - h ≤ (corColumn k v : ℝ) ∧
      (corColumn k v : ℝ) ≤ (s : ℝ) + d + max 0 ((t : ℝ) - s) + h at hb
    constructor
    · exact_mod_cast (show 0 < (corColumn k v : ℝ) from by linarith only [hb.1, hmin, hld, hcm])
    · exact_mod_cast (show (corColumn k v : ℝ) < (N : ℝ) from by
        linarith only [hb.2, hmax, hrd, hcm])
  · have hhl : h ≤ (corRadius k (y - x) : ℝ) := by
      rw [hz]
      exact (Nat.le_ceil h).trans (by exact_mod_cast (show ⌈h⌉₊ ≤ l by omega))
    have htube := corCross_tube_subset_box hhl hv
    change corRadius k (v - (x + corVtx k d 0) - 0) ≤ 2 * corRadius k (y - x) at htube
    rw [sub_zero, hz] at htube
    have hshift : corRadius k (x + corVtx k d 0 - x) ≤ l := by
      rw [add_sub_cancel_left, corActivate_radius_horizontal]
      exact hdm.trans hm
    have H := corCoarse_radius_sub_le_add k x (x + corVtx k d 0) v
    change corRadius k (v - x) ≤ 3 * l
    omega

theorem corActivate_internalEdges_subset_fill {k N : ℤ} {x : Vertex 1} {r : ℕ}
    {B : Set (Vertex 1)} (hB : ∀ v ∈ B, (0 < corColumn k v ∧ corColumn k v < N) ∧
      v ∈ corBox k x r) :
    corInternalEdges B ⊆ corFillEdges k N x r := by
  intro e he
  refine ⟨⟨fun v hv => ⟨(hB v (he v hv)).1.1.le, (hB v (he v hv)).1.2.le⟩, ?_⟩,
    fun v hv => (hB v (he v hv)).2⟩
  rintro ⟨i, hi, hall⟩
  have hex : ∃ v, v ∈ (e : Sym2 (Vertex 1)) := by
    induction (e : Sym2 (Vertex 1)) using Sym2.inductionOn with
    | _ v w => exact ⟨v, Sym2.mem_mk_left _ _⟩
  obtain ⟨v, hv⟩ := hex
  have hv' := (hB v (he v hv)).1
  have hv'' := hall v hv
  simp only [mem_insert_iff, mem_singleton_iff] at hi
  omega

end FPPLattice
