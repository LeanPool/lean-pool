/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Changed.Span

/-! Signed wildcard inversion localizes the actual changed fourth-order
ternary density, including measured zeros. No nonzero collar rate is
assumed and no positive-word-only replacement is made. -/

@[expose] public section

noncomputable section
open C185General C185Grade C185Square MeasureTheory Polynomial Finset Filter
open scoped Topology
namespace C185Changed

/-- Signed change of the fourth-order cell coefficient from the false to the true material. -/
def cellChange (P : Pair) {m : ℕ} (y : Cell m) : ℝ :=
    coeffAt P true y 4-coeffAt P false y 4

theorem signed_mass_change (P : Pair) {m : ℕ} (y : Cell m) :
    cellChange P y = ∑ a : Cell m, signed y a * gap P a := by
  unfold cellChange coeffAt cellPoly
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,←Finset.sum_sub_distrib,
    gap,fourth,test,Polynomial.coeff_sub,←mul_sub]

theorem nonzero_signed_requires {m : ℕ} (a y : Cell m) (h : signed y a ≠ 0)
    {i : Fin m} (hi : y i ≠ 0) : a i=y i := by
  by_contra! w
  have t : sign (y i) (a i)=0 := by simp [sign,hi,w]
  exact h (prod_eq_zero (mem_univ i) t)

open scoped Classical in
theorem signed_mass_change_single_runs (P : Pair) (M : submatch P) {m : ℕ} (y : Cell m) :
    let eligible := {a : Cell m | ∃ L k, ∃ fit : k+L ≤ m, ∃ w : Word L,
        0<L ∧ L ≤ 8 ∧ e w ≤ 4 ∧ Located a w k fit}
    cellChange P y = ∑ a ∈ univ.filter (fun a => a∈eligible), signed y a * gap P a := by
  classical
  intro eligible
  rw [signed_mass_change]
  symm
  apply sum_subset (filter_subset _ _)
  intro a _ ha
  have z : gap P a=0 := by
    by_contra! nn
    obtain ⟨L,k,fit,w,lp,hL,hc,run,_⟩ := changed_run_witness P M m a nn
    exact ha (mem_filter.mpr ⟨mem_univ _,⟨L,k,fit,w,lp,hL,hc,run⟩⟩)
  rw [z,mul_zero]

/-- The changed fourth coefficient of a full ternary cell can only come
from a single placed genuine positive run of length at most eight.
The actual nonzero letters of the cell lie in that run, with their
orientations preserved; internal measured zeros are not ruled out. -/
theorem changed_cell_witness (P : Pair) (M : submatch P) {m : ℕ} (y : Cell m)
    (h : cellChange P y ≠ 0) :
    ∃ (a : Cell m) (L k : ℕ), ∃ fit : k+L ≤ m, ∃ w : Word L,
      0<L ∧ L ≤ 8 ∧ e w ≤ 4 ∧ Located a w k fit ∧
      gap P a=runGap P w ∧ runGap P w≠0 ∧
      ∀ i : Fin m, y i≠0 → k ≤ i.val ∧ i.val<k+L ∧ a i=y i := by
  classical
  have exists_a : ∃ a : Cell m,signed y a * gap P a≠0 := by
    by_contra! a
    exact h ((signed_mass_change P y).trans (sum_eq_zero fun a' _ => a a'))
  obtain ⟨a,un⟩ := exists_a
  have signs : signed y a≠0 := fun e=>un (by rw [e,zero_mul])
  have g : gap P a≠0 := fun e=>un (by rw [e,mul_zero])
  obtain ⟨L,k,fit,w,lp,b,ec,loc,eq⟩ := changed_run_witness P M m a g
  refine ⟨a,L,k,fit,w,lp,b,ec,loc,eq,eq ▸ g,?_⟩
  intro i nz
  have s := nonzero_signed_requires a y signs nz
  obtain ⟨a,b⟩ := within_located loc (s ▸ nz)
  exact ⟨a,b,s⟩

theorem distant_cells_same_fourth (P : Pair) (M : submatch P) {m : ℕ}
    (y : Cell m) {i j : Fin m} (ai : y i ≠ 0) (aj : y j ≠ 0) (d : i.val + 8 ≤ j.val) :
    cellChange P y=0 := by
  by_contra! h
  obtain ⟨_,L,k,_,_,_,b,_,_,_,_,loc⟩ := changed_cell_witness P M y h
  have l := loc i ai
  have r := loc j aj
  omega

/-- The signed fourth coefficient is the true normalized difference of
the two independent-height ternary densities, even for abundant cells. -/
theorem physical_signed_rate (P : Pair) (M : submatch P) {m : ℕ} (y : Cell m) :
    Tendsto (fun s : ℝ =>
      (cellMass m (P true).μ s y-cellMass m (P false).μ s y)/s^4)
      (𝓝[>] 0) (𝓝 (cellChange P y)) := by
  let p := cellPoly (P true).μ (P true).slope y
  let q := cellPoly (P false).μ (P false).slope y
  have F : Fits (min (P true).radius (P false).radius)
      (fun s => cellMass m (P true).μ s y-cellMass m (P false).μ s y) (p-q) := by
    obtain ⟨A,ha,e⟩ := cell_fits (P true).tail y
    obtain ⟨B,hb,f⟩ := cell_fits (P false).tail y
    refine ⟨A+B,add_nonneg ha hb,?_⟩
    intro s hs h1 hmin
    rw [eval_sub,show cellMass m (P true).μ s y-cellMass m (P false).μ s y-(p.eval s-q.eval s) =
      (cellMass m (P true).μ s y-p.eval s)-(cellMass m (P false).μ s y-q.eval s) by ring,add_mul]
    exact (abs_sub ..).trans (add_le_add
      (e s hs h1 (hmin.trans (min_le_left _ _)))
      (f s hs h1 (hmin.trans (min_le_right _ _))))
  have lows (j : ℕ) (hj : j<4) : (p-q).coeff j=0 := by
    rw [coeff_sub]
    exact sub_eq_zero.mpr (cell_low_equal M y j hj)
  have h := fitted_limit F (lt_min (P true).tail.radius (P false).tail.radius) 4 le_rfl lows
  simpa only [cellChange,coeffAt,coeff_sub,p,q] using h

theorem distant_cells_vanish_at_critical (P : Pair) (M : submatch P) {m : ℕ}
    (y : Cell m) {i j : Fin m} (ai : y i ≠ 0) (aj : y j ≠ 0) (d : i.val + 8 ≤ j.val) :
    Tendsto (fun s : ℝ =>
      (cellMass m (P true).μ s y-cellMass m (P false).μ s y)/s^4) (𝓝[>] 0) (𝓝 0) := by
  have q := physical_signed_rate P M y
  rwa [distant_cells_same_fourth P M y ai aj d] at q

end C185Changed
