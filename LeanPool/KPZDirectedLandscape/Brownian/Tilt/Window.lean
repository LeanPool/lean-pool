/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Window.Coordinates
import all LeanPool.KPZDirectedLandscape.Brownian.Tilt.CellDensity

/-! The endpoint change of measure on a forward Brownian window. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.Brownian

private theorem tilt_sum_sub {n : ℕ} (v : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (v i.succ - v i.castSucc)) = v (Fin.last n) - v 0 := by
  rw [← tiltPrefix_sub v (Fin.last n)]
  unfold tiltPrefix
  simp only [Fin.val_last, Fin.isLt, ite_true]

private theorem window_cell_weights {n : ℕ} (p : Fin (n + 1) → ℝ) (hp : Monotone p)
    (m : ℝ) (f : C(ℝ, ℝ)) :
    (∏ i, cellWeight (tiltGap p i) m (tiltIncrements p f i)) =
      ENNReal.ofReal (Real.exp (m / 2 * (f (p (Fin.last n)) - f (p 0)) -
        m ^ 2 * (p (Fin.last n) - p 0) / 4)) := by
  simp only [cellWeight, tiltIncrements, coe_tiltGap hp]
  rw [ofReal_exp_sum_cells]
  have hterm (i : Fin n) : m ^ 2 * (p i.succ - p i.castSucc) / 4 =
      (m ^ 2 / 4) * (p i.succ - p i.castSucc) := by ring
  simp_rw [hterm]
  have hsum : (∑ i : Fin n, (f (p i.succ) - f (p i.castSucc))) =
      f (p (Fin.last n)) - f (p 0) := tilt_sum_sub (f ∘ p)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, tilt_sum_sub p]
  congr 2
  ring

theorem map_window_eq_withDensity {W V : PathLaw} {m : ℝ}
    (hW : isTwoSidedWiener₂ W) (hV : isTwoSidedBrownian 2 m V)
    (s : ℝ) (T : ℝ≥0) :
    (V : Measure C(ℝ, ℝ)).map (window s T) =
      ((W : Measure C(ℝ, ℝ)).map (window s T)).withDensity
        (fun f => ENNReal.ofReal
          (Real.exp (m / 2 * f ⟨T, T.val_nonneg, le_rfl⟩ - m ^ 2 * T / 4)))
          := by
  classical
  let e : Icc (0 : ℝ) (T : ℝ) := ⟨T, T.val_nonneg, le_rfl⟩
  let d (f : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    ENNReal.ofReal (Real.exp (m / 2 * f e - m ^ 2 * T / 4))
  have hd : Measurable d :=
    (((measurable_const.mul (ContinuousMap.measurable_eval e)).sub
      measurable_const).exp).ennreal_ofReal
  have : IsProbabilityMeasure ((V : Measure C(ℝ, ℝ)).map (window s T)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_window s T).aemeasurable).2 inferInstance
  change _ = ((W : Measure C(ℝ, ℝ)).map (window s T)).withDensity d
  apply eq_of_tilt_lintegrals
  intro k a g hg
  let J := insert s (insert (s + T) (Finset.univ.image fun i => s + (a i : ℝ)))
  obtain ⟨n, p, hp⟩ := exists_tilt_partition J (Finset.insert_nonempty _ _)
  have hsite (i : Fin (n + 1)) : p i ∈ J := by
    change p i ∈ (J : Set ℝ)
    rw [← hp]
    exact mem_range_self i
  have hindex (x : ℝ) (hx : x ∈ J) : ∃ i, p i = x := by
    exact show x ∈ range p from hp.symm ▸ hx
  obtain ⟨j₀, hj₀⟩ := hindex s (Finset.mem_insert_self _ _)
  obtain ⟨j₁, hj₁⟩ := hindex (s + T)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hbounds (x : ℝ) (hx : x ∈ J) : s ≤ x ∧ x ≤ s + T := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_rfl, le_add_of_nonneg_right T.val_nonneg⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_add_of_nonneg_right T.val_nonneg, le_rfl⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨le_add_of_nonneg_right (a i).property.1, add_le_add le_rfl (a i).property.2⟩
  have hzero : p 0 = s :=
    le_antisymm (hj₀ ▸ p.monotone (Fin.zero_le j₀)) (hbounds _ (hsite 0)).1
  have hlast : p (Fin.last n) = s + T :=
    le_antisymm (hbounds _ (hsite _)).2 (hj₁ ▸ p.monotone (Fin.le_last j₁))
  have ha (i : Fin k) : ∃ j, p j = s + (a i : ℝ) :=
    hindex _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
  choose ix hix using ha
  let read (w : Fin n → ℝ) (i : Fin k) := tiltPrefix w (ix i)
  have hread : Measurable read := Measurable.of_eval fun i => measurable_tiltPrefix (ix i)
  have hcoords (f : C(ℝ, ℝ)) :
      read (tiltIncrements p f) = fun i => window s T f (a i) := by
    funext i
    change tiltPrefix (fun j => (f ∘ p) j.succ - (f ∘ p) j.castSucc) (ix i) =
      f (s + (a i : ℝ)) - f s
    rw [tiltPrefix_sub]
    simp only [Function.comp_apply, hix, hzero]
  have hweight (f : C(ℝ, ℝ)) :
      (∏ i, cellWeight (tiltGap p i) m (tiltIncrements p f i)) = d (window s T f) := by
    rw [window_cell_weights p p.monotone, hlast, hzero]
    change ENNReal.ofReal (Real.exp (m / 2 * (f (s + T) - f s) - m ^ 2 * (s + T - s) / 4)) =
      ENNReal.ofReal (Real.exp (m / 2 * (f (s + T) - f s) - m ^ 2 * T / 4))
    rw [add_sub_cancel_left]
  let test (f : C(Icc (0 : ℝ) (T : ℝ), ℝ)) := g (fun i => f (a i))
  have ht : Measurable test := hg.comp (Measurable.of_eval fun i => ContinuousMap.measurable_eval _)
  change (∫⁻ f, test f ∂(V : Measure C(ℝ, ℝ)).map (window s T)) =
    ∫⁻ f, test f ∂(((W : Measure C(ℝ, ℝ)).map (window s T)).withDensity d)
  rw [lintegral_map ht (measurable_window s T), lintegral_withDensity_eq_lintegral_mul _ hd ht,
    lintegral_map (hd.mul ht) (measurable_window s T)]
  have he := lintegral_tilt_cells hW p p.monotone (fun _ => m) (measurable_tiltIncrements p)
    (map_tiltIncrements hV p p.monotone) (hg.comp hread)
  simpa only [Function.comp_apply, hcoords, hweight, Pi.mul_apply, test] using he

end KPZDirectedLandscape.Brownian
