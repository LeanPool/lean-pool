/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.ExteriorRegion

/-! Product-geometry exterior matching criterion on arbitrary entangled row
arrays. Exact rectangle Parseval, union bounds, and an upper-window subset
give a coefficient-uniform *relative* estimate against actual exterior mass. -/

@[expose] public section
noncomputable section
namespace U22P
open MeasureTheory Set
variable {Y Z ι : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [Fintype ι]
variable {μ : Measure Y} {ν : Measure Z} [SFinite μ] [SFinite ν]

omit [MeasurableSpace Z] [SFinite μ] in
private theorem row_sub (u : ι → Lp ℂ 2 μ) (z w : ι → Z → ℂ) :
    (fun p => rowField u z p-rowField u w p) = rowField u (fun j s => z j s-w j s) := by
  ext p; simp only [rowField,rowMix,sub_mul,Finset.sum_sub_distrib]

theorem tensor_exterior_budget (u : ι → Lp ℂ 2 μ) (ho : Orthonormal ℂ u)
    (L : Set Y) (D P W : Set Z) (B : Set (Y × Z))
    (hL : MeasurableSet L) (hD : MeasurableSet D) (hP : MeasurableSet P) (hW : MeasurableSet W)
    (hB : MeasurableSet B) (upper : (univ ×ˢ W) ⊆ B) (pos : W ⊆ P)
    (region : ∀ x ∈ B, x.2 ∉ P → x.2 ∈ D ∨ x.1 ∈ L)
    {e a b d g : ℝ} (he : 0 ≤ e) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (leak : ∀ q : ι → ℂ, massOn μ L (rowMix u q) ≤ e*∑ j, ‖q j‖^2)
    (v z h : ι → Z → ℂ) (hv : ∀ i, MemLp (v i) 2 ν)
    (hz : ∀ i, MemLp (z i) 2 ν) (hh : ∀ i, MemLp (h i) 2 ν)
    (crop : ∀ i, massOn ν univ (fun s => v i s-z i s) ≤ a*massOn ν W (h i))
    (matchPos : ∀ i, massOn ν P (fun s => z i s-h i s) ≤ b*massOn ν W (h i))
    (deep : ∀ i, massOn ν D (z i) ≤ d*massOn ν W (h i))
    (full : ∀ i, massOn ν univ (z i) ≤ g*massOn ν W (h i)) :
    let T := (univ ×ˢ P).indicator (rowField u h)
    massOn (μ.prod ν) B (fun p => rowField u v p-T p) ≤
      2*(a+b+d+e*g)*massOn (μ.prod ν) B T := by
  dsimp only
  let U := fun (G : Set Z) => (univ : Set Y) ×ˢ G
  let E := L ×ˢ (univ : Set Z)
  have i2 {z : ι → Z → ℂ} (m : ∀ j, MemLp (z j) 2 ν) : Integrable (fun p => ‖rowField u z
      p‖^2) (μ.prod ν) :=
    let h := rowField_memLp u m
    (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have vs (i : ι) : MemLp (fun s => v i s-z i s) 2 ν := (hv i).sub (hz i)
  have gs (i : ι) : MemLp (fun s => z i s-h i s) 2 ν := (hz i).sub (hh i)
  have out := mass_exterior_cover (μ:=μ.prod ν) B (U P) (U D) E hB (MeasurableSet.univ.prod hP)
    (MeasurableSet.univ.prod hD) (hL.prod MeasurableSet.univ) (fun x hx hx' => by
      have px : x.2∉P := fun he => hx' ⟨mem_univ _,he⟩
      rcases region x hx px with dx|lx
      · exact Or.inl ⟨mem_univ _,dx⟩
      · exact Or.inr ⟨lx,mem_univ _⟩) (rowField u v) (rowField u z) (rowField u h)
      (by simpa only [rowField,rowMix,sub_mul, Finset.sum_sub_distrib] using i2 vs)
          (by simpa only [rowField,rowMix,sub_mul,Finset.sum_sub_distrib] using i2 gs) (i2 hz)
  rw [row_sub u v z,row_sub u z h] at out
  have univEq : (univ : Set (Y × Z)) = U univ := by simp [U]
  rw [univEq,rowField_rect_iso u ho vs,rowField_rect_iso u ho gs,rowField_rect_iso u ho hz] at out
  have last := rowField_rect_leak u L he leak hz (univ : Set Z)
  have low := mass_window_exterior B (U P) (U W) upper (Set.prod_mono_right pos)
    (MeasurableSet.univ.prod hP) (MeasurableSet.univ.prod hW) (rowField u h) (i2 hh)
  rw [rowField_rect_iso u ho hh] at low
  have sums (f : ι → ℝ) (j : ℝ) (bound : ∀ i, f i ≤ j*massOn ν W (h i)) :
      ∑ i, f i ≤ j*∑ i, massOn ν W (h i) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ => bound i)
  have hlast := last.trans (mul_le_mul_of_nonneg_left (sums _ g full) he)
  apply (mul_le_mul_of_nonneg_left low (show 0≤2*(a+b+d+e*g) by positivity)).trans'
  nlinarith only [out,hlast,sums _ a crop,sums _ b matchPos,sums _ d deep]

end U22P
