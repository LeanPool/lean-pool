/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.CompactHistory

/-! # Quadratic deficit on the nineteen sites -/

@[expose] public section

noncomputable section
namespace Dent.Transient
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Filter
open Dent.Dynamic (inside inc outer)

@[fun_prop] theorem cont_wt : Continuous wt := by
  change Continuous (fun z => wt z)
  simp only [wt, Complex.normSq_apply]
  fun_prop

/-- Signed difference between vacuum density and local axial density. -/
def deficit (s : Slice) (i : Site) := 361 - wt (s.c i)
theorem scale_deficit (t : ℝ) (x : Slice) (i : Site) :
    deficit (encode t x) i = t^2 * (-delta t (x.c i)) := by
  rw [mul_neg, ← density_scale]
  simp [deficit, encode]

/-- Continuous coefficient of the squared launch amplitude in the deficit. -/
def depthCoeff (n : ℕ) (i : Site) (t : ℝ) := -delta t ((series n t).c i)
theorem newms (n) : Smooth (series n) := continuous_solution _ _ n
theorem newgain_cont (n i) : Continuous (depthCoeff n i) := by
  have a := (newms n i).2
  unfold depthCoeff delta
  fun_prop

theorem newd_eq (n i t) : deficit (track t n) i = t^2 * depthCoeff n i t :=
  scale_deficit t _ _

theorem scaledDepth {i : Site} {n r : ℕ} {a : Col}
    (w : holds (series n 0) n r a) (hi : inside r i) :
    361^n * depthCoeff n i 0 = (pairs a.f i : ℝ) := by
  have z := (w i hi).2.2
  simp only [depthCoeff, delta, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
  linarith only [z]

theorem rising {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (e : f 0 < g 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), f t < g t :=
  (hf.tendsto 0).eventually_lt (hg.tendsto 0) e

theorem opens {f : ℝ → ℝ} (hc : Continuous f) (hp : 0 < f 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < f t := rising continuous_const hc hp

/-- The centre and all eighteen C19 neighbours. -/
def ball : Finset Site := insert O (Finset.univ.image (nb O))

theorem here : O ∈ ball := Finset.mem_insert_self _ _
theorem member (j) : nb O j ∈ ball :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)

theorem gather (g : Dent.Site → ℝ) :
    ∑ i ∈ ball, g i = g O + ∑ k, g (nb O k) := by
  have x : O ∉ Finset.univ.image (nb O) := by
    simp [Finset.mem_image, face0]
  rw [ball, Finset.sum_insert x, Finset.sum_image (Point.nb_unique O).injOn]

end Dent.Transient
