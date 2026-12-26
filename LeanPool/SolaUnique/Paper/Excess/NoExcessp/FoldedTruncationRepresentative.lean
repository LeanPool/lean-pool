/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.Foldlem.Capacity
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation
public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension

/-! # No Excessp: Folded Truncation Representative -/

public section

open MeasureTheory

namespace PLaplace.Paper.no_excessp

private theorem fold_congr {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) (hO : IsFoldPatch Ω Ψ O)
    {f g : (Fin (k + 1) → ℝ) → ℝ}
    (h : f =ᵐ[volume.restrict (Ω : Set (Fin (k + 1) → ℝ))] g) :
    foldFunction Ω Ψ O hO f =ᵐ[volume] foldFunction Ω Ψ O hO g := by
  obtain ⟨hs, ⟨_, _, hl⟩, hu, -, -⟩ := hO.1
  have hr : reflectLast ⁻¹' Ψ.source = Ψ.source := by rw [hs, X8_reflect_box]
  have hr' (y) (hy : y ∈ Ψ.source) : reflectLast y ∈ Ψ.source :=
    show y ∈ reflectLast ⁻¹' Ψ.source from hr.symm ▸ hy
  have hf := X8_ae_comp (s := Ψ.source) (g := Ψ) (fun _ hN => X8_null_fwd hl hN)
    ((ae_restrict_iff' Ω.isOpen.measurableSet).mp h)
  have he : ∀ᵐ y ∂volume, y ∈ Ψ.source → 0 < y (Fin.last k) → f (Ψ y) = g (Ψ y) := by
    filter_upwards [hf] with y hy hys hyp
    apply hy hys
    rw [← hs] at hu
    exact (show Ψ y ∈ Ψ.target ∩ (Ω : Set (Fin (k + 1) → ℝ)) from
      hu ▸ Set.mem_image_of_mem Ψ (show y ∈ Ψ.source ∩ {y | 0 < y (Fin.last k)} from
        ⟨hys, hyp⟩)).2
  have her := X8_ae_comp (s := Set.univ) (g := reflectLast)
    (fun _ hN => measure_mono_null Set.inter_subset_right (X8_reflect_null hN)) he
  have hface : ∀ᵐ y ∂(volume : Measure (Fin (k + 1) → ℝ)), y (Fin.last k) ≠ 0 := by
    rw [ae_iff]
    simpa using X8_volume_face (k := k)
  filter_upwards [he, her, hface] with y h1 h2 h3
  unfold foldFunction
  split_ifs with hy hz
  · have hys : y ∈ Ψ.source := by
      rcases hy with ⟨x, hx, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      · exact Ψ.map_target (hO.2.1 hx).1
      · exact hr' _ (Ψ.map_target (hO.2.1 hx).1)
    exact h1 hys (lt_of_le_of_ne hz (Ne.symm h3))
  · apply h2 (Set.mem_univ _)
    · rcases hy with ⟨x, hx, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      · exact hr' _ (Ψ.map_target (hO.2.1 hx).1)
      · exact hr' _ (hr' _ (Ψ.map_target (hO.2.1 hx).1))
    · rw [X8_reflectLast_last]
      exact neg_pos.mpr (not_le.mp hz)
  · rfl

private theorem fold_trunc {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) (hO : IsFoldPatch Ω Ψ O)
    (j : ℝ) (hj : 0 < j) (u : (Fin (k + 1) → ℝ) → ℝ) :
    foldFunction Ω Ψ O hO (fun x => trunc j hj (u x)) =
      fun y => trunc j hj (foldFunction Ω Ψ O hO u y) := by
  funext y
  unfold foldFunction
  split_ifs <;> try rfl
  simp [trunc, hj.le, neg_nonpos.mpr hj.le]

/-- `no-excessp#folded-truncation-representative`. The identification
holds throughout the folded patch, including its reflecting face, off a single polar set. -/
theorem folded_truncation_representative {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) (hO : IsFoldPatch Ω Ψ O)
    (Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hQ : (Q : Set (Fin (k + 1) → ℝ)) = foldedPatch Ω Ψ O hO)
    (u ut wt : (Fin (k + 1) → ℝ) → ℝ)
    (hu : ∀ (j : ℕ) (hj : (0 : ℝ) < j), ∃ U : SobolevSpace Ω p,
      U.value =ᵐ[volume.restrict (Ω : Set (Fin (k + 1) → ℝ))] (fun x => trunc j hj (u x)) ∧
      IsQuasiRepOn p .neumann Ω hΩb hΩL U (fun x => trunc j hj (ut x)))
    (hw : ∀ (j : ℕ) (hj : (0 : ℝ) < j),
      IsQuasiContinuousOn p (Q : Set (Fin (k + 1) → ℝ)) (fun x => trunc j hj (wt x)) ∧
      (fun x => trunc j hj (wt x)) =ᵐ[volume.restrict (Q : Set (Fin (k + 1) → ℝ))]
        fun x => trunc j hj (foldFunction Ω Ψ O hO u x)) :
    QuasiEverywhereOn p (Q : Set (Fin (k + 1) → ℝ))
      (fun y => wt y = foldFunction Ω Ψ O hO ut y) := by
  let v := foldFunction Ω Ψ O hO ut
  let E := fun j : ℕ => {x | x ∈ (Q : Set (Fin (k + 1) → ℝ)) ∧
    trunc (↑j + 1) (by positivity) (wt x) ≠ trunc (↑j + 1) (by positivity) (v x)}
  have hE : ∀ j, IsPolar p (E j) := by
    intro j
    have hj : (0 : ℝ) < ↑(j + 1) := by positivity
    obtain ⟨U, hv, hr⟩ := hu (j + 1) hj
    obtain ⟨hc, he⟩ := hw (j + 1) hj
    have hU : MemLp U.value ⊤ (volume.restrict (Ω : Set (Fin (k + 1) → ℝ))) := by
      refine memLp_top_of_bound (Lp.aestronglyMeasurable _) ↑(j + 1) ?_
      filter_upwards [hv] with x hx
      rw [hx, Real.norm_eq_abs]
      exact abs_trunc_le_height _ hj _
    have ha := fold_congr Ω Ψ O hO hv
    rw [fold_trunc] at ha
    have hf := (foldlem.capacity Ω hΩb hΩL p hp hpn Ψ O hO Q hQ).2.2.2
      U hU _ hr _ hc (he.trans (ae_restrict_of_ae ha.symm))
    rw [fold_trunc] at hf
    simpa only [QuasiEverywhereOn, Nat.cast_add, Nat.cast_one, E, v] using hf
  apply isPolar_mono _ (isPolar_iUnion (by linarith : 1 < p) hE)
  rintro x ⟨hx, hne⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (max |wt x| |v x|)
  refine Set.mem_iUnion.mpr ⟨j, hx, ?_⟩
  have ht (t : ℝ) (h : |t| < j) : trunc (↑j + 1) (by positivity) t = t := by
    obtain ⟨hl, hr⟩ := abs_lt.mp h
    exact (show max (-(↑j + 1 : ℝ)) (min t (↑j + 1)) = t by
      rw [min_eq_left (by linarith : t ≤ ↑j + 1), max_eq_right (by linarith)])
  rw [ht _ (lt_of_le_of_lt (le_max_left _ _) hj), ht _ (lt_of_le_of_lt (le_max_right _ _) hj)]
  exact hne

end PLaplace.Paper.no_excessp

end
