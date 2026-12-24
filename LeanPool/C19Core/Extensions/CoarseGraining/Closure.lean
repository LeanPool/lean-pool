/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Downstream LeanPool port of gpartin/C19Core at commit
08d4e14fc0b26857a08f631224cb58794a5abeae. The upstream C19Core source is
MIT-licensed; its attribution is retained in the repository notices.
-/
module

public import LeanPool.C19Core.Extensions.CoarseGraining.Governing

/-! LeanPool C19Core coarse-graining module. -/

@[expose] public section

namespace C19Core.CoarseGraining
open BigOperators LeanDirac
noncomputable section

variable {Site Edge Block : Type} [Fintype Site] [Fintype Edge]

/-- Real amplitudes along the same fixed director, with constant chi. -/
def axial (p : Site → ℝ) (c : ℝ) : State Site :=
  ⟨fun i => c3ScaleReal (p i) (basis 0), fun _ => c3ScaleReal c (basis 0)⟩

/-- Exported C19Core declaration: axial_density. -/
theorem axial_density (x : ℝ) : density (c3ScaleReal x (basis 0)) = x^2 := by
  simp [density, c3ScaleReal, Fin.sum_univ_three, basis, Complex.normSq]
  ring

/-- Exported C19Core declaration: axial_wedge. -/
theorem axial_wedge (x y : ℝ) :
    wedge (c3ScaleReal x (basis 0)) (c3ScaleReal y (basis 0)) = 0 := by
  funext j
  fin_cases j <;> simp [wedge, c3ScaleReal, basis]

/-- Exported C19Core declaration: adjoint_zero. -/
theorem adjoint_zero (x : C3) : wedgeAdjoint x 0 = 0 := by
  funext j
  fin_cases j <;> simp [wedgeAdjoint]

omit [Fintype Site] in
/-- Exported C19Core declaration: axial_gradient. -/
theorem axial_gradient (p : Site → ℝ) (c : ℝ) (bond : Edge → Bond Site) (i : Site) :
    siteGradient (axial p c) bond i = onsiteGradient (axial p c) i := by
  classical
  have hz (e : Bond Site) :
      bondAreaDifference (axial p c) e = 0 ∧ chiBondDifference (axial p c) e = 0 := by
    simp [bondAreaDifference, chiBondDifference, axial, axial_wedge, difference_eq_sub]
  have he (e : Bond Site) (j : Site) : endpointGradient (axial p c) e j = 0 := by
    have hs (a : ℝ) : c3ScaleReal a 0 = 0 := by funext k; simp [c3ScaleReal]
    simp [endpointGradient, areaGradient, springGradient, (hz e).1, (hz e).2,
      adjoint_zero, hs]
  simp [siteGradient, he]

/-- Exported C19Core declaration: moment. -/
def moment (blocks : Partition Site Block) (p : Site → ℝ) (order : ℕ) (b : Block) : ℂ :=
  blocks.mean (fun i => (p i : ℂ)^order) b

/-- Exported C19Core declaration: axial_centered_moments. -/
theorem axial_centered_moments (blocks : Partition Site Block) (previous p : Site → ℝ)
    (previousChi c h : ℝ)
    (bond : Edge → Bond Site) (b : Block) :
    let coarse := blocks.fields (LeanGauge.advance h bond (axial previous previousChi) (axial p c))
    coarse.psi b 0 = 2 * moment blocks p 1 b - moment blocks previous 1 b -
      (h : ℂ)^2 * ((c : ℂ)^2 * moment blocks p 1 b + moment blocks p 3 b) ∧
    coarse.chi b 0 = 2 * (c : ℂ) - (previousChi : ℂ) -
      (h : ℂ)^2 * ((c : ℂ) * (moment blocks p 2 b +
        3 * ((c : ℂ)^2 - 19^2)^5 / 19^8)) := by
  dsimp only
  have hp (i : Site) :
      (LeanGauge.advance h bond (axial previous previousChi) (axial p c)).psi i 0 =
        2 * (p i : ℂ) - (previous i : ℂ) -
          (h : ℂ)^2 * ((c : ℂ)^2 * (p i : ℂ) + (p i : ℂ)^3) := by
    have hg := congrArg (fun v => v.1 0) (acceleration_eq_neg_gradient (axial p c) bond i)
    change (LeanGauge.acceleration (axial p c) bond).psi i 0 = _ at hg
    simp only [LeanGauge.advance, hg, axial_gradient, onsiteGradient]
    simp [axial, axial_density, c3ScaleReal, basis]
    ring
  have hc (i : Site) :
      (LeanGauge.advance h bond (axial previous previousChi) (axial p c)).chi i 0 =
      2 * (c : ℂ) - (previousChi : ℂ) - (h : ℂ)^2 * ((c : ℂ) * ((p i : ℂ)^2 +
        3 * ((c : ℂ)^2 - 19^2)^5 / 19^8)) := by
    have hg := congrArg (fun v => v.2 0) (acceleration_eq_neg_gradient (axial p c) bond i)
    change (LeanGauge.acceleration (axial p c) bond).chi i 0 = _ at hg
    simp only [LeanGauge.advance, hg, axial_gradient, onsiteGradient]
    simp [axial, axial_density, c3ScaleReal, basis]
    ring
  simp [Partition.fields, hp, hc, moment, mean_sub, mean_add, mean_mul,
    Partition.mean_const]

/-- Exported C19Core declaration: axial_one_step. -/
theorem axial_one_step (blocks : Partition Site Block) (p : Site → ℝ) (c h : ℝ)
    (bond : Edge → Bond Site) (b : Block) :
    let q := axial p c
    let coarse := blocks.fields (LeanGauge.advance h bond q q)
    coarse.psi b 0 = moment blocks p 1 b -
      (h : ℂ)^2 * ((c : ℂ)^2 * moment blocks p 1 b + moment blocks p 3 b) ∧
    coarse.chi b 0 = (c : ℂ) -
      (h : ℂ)^2 * ((c : ℂ) * (moment blocks p 2 b +
        3 * ((c : ℂ)^2 - 19^2)^5 / 19^8)) := by
  have hstep := axial_centered_moments blocks p p c c h bond b
  constructor
  · rw [hstep.1]
    ring
  · rw [hstep.2]
    ring

section PeriodicWitness

/-- Exported C19Core declaration: WitnessSite. -/
abbrev WitnessSite := PeriodicCubicSite 2

/-- Exported C19Core declaration: wholeBlock. -/
def wholeBlock : Partition WitnessSite Unit :=
  ⟨fun _ => (), fun _ => ⟨fun _ => 0, rfl⟩⟩

/-- Exported C19Core declaration: splitAmplitude. -/
def splitAmplitude (i : WitnessSite) : ℝ := if i 0 = 0 then 0 else 2

/-- Exported C19Core declaration: entire_sites. -/
private theorem entire_sites : wholeBlock.sites () = Finset.univ := by
  ext i
  simp [wholeBlock]

/-- Exported C19Core declaration: upper_card. -/
private theorem upper_card : (Finset.univ.filter (fun i : WitnessSite => i 0 ≠ 0)).card = 4 := by
  decide

/-- Exported C19Core declaration: split_moment. -/
theorem split_moment (n : ℕ) (hn : 0 < n) : moment wholeBlock splitAmplitude n () = 2^n/2 := by
  classical
  unfold moment Partition.mean
  rw [entire_sites, show wholeBlock.volume () = 8 by
    simp [Partition.volume, entire_sites]]
  have hz : (0 : ℂ)^n = 0 := zero_pow (Nat.ne_of_gt hn)
  have hs (i : WitnessSite) : (splitAmplitude i : ℂ)^n =
      if i 0 ≠ 0 then (2 : ℂ)^n else 0 := by
    by_cases hi : i 0 = 0 <;> simp [splitAmplitude, hi, hz]
  simp_rw [hs]
  rw [← Finset.sum_filter]
  simp [upper_card]
  ring

/-- Exported C19Core declaration: equal_initial_block_fields. -/
theorem equal_initial_block_fields :
    wholeBlock.fields (axial (fun _ => 1) 19) =
      wholeBlock.fields (axial splitAmplitude 19) := by
  apply state_ext
  · funext b j
    cases b
    have hm := split_moment 1 (by decide)
    simp [moment] at hm
    fin_cases j <;>
      simp [Partition.fields, axial, c3ScaleReal, basis, Partition.mean_const, hm]
  · rfl

/-- Identical previous and current block averages allow different next values in both rows. -/
theorem means_do_not_close (h : ℝ) (hh : h ≠ 0) :
    let first : State WitnessSite := axial (fun _ => 1) 19
    let second : State WitnessSite := axial splitAmplitude 19
    let bond := c19Bond (periodicC19Geometry 2)
    let firstNext := wholeBlock.fields (LeanGauge.advance h bond first first)
    let secondNext := wholeBlock.fields (LeanGauge.advance h bond second second)
    wholeBlock.fields first = wholeBlock.fields second ∧
      firstNext.psi () 0 ≠ secondNext.psi () 0 ∧
      firstNext.chi () 0 ≠ secondNext.chi () 0 := by
  dsimp only
  refine ⟨equal_initial_block_fields, ?_, ?_⟩
  all_goals
    have flat := axial_one_step wholeBlock (fun _ => 1) 19 h
      (c19Bond (periodicC19Geometry 2)) ()
    have split := axial_one_step wholeBlock splitAmplitude 19 h
      (c19Bond (periodicC19Geometry 2)) ()
    have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
    simp only [moment, Partition.mean_const, Fin.isValue] at flat
  · rw [flat.1, split.1, split_moment 1 (by decide), split_moment 3 (by decide)]
    norm_num [hh, hh']
  · rw [flat.2, split.2, split_moment 2 (by decide)]
    norm_num [hh, hh']

/-- Exported C19Core declaration: no_exact_average_step. -/
theorem no_exact_average_step (h : ℝ) (hh : h ≠ 0) :
    ¬ ∃ step : State Unit → State Unit → State Unit, ∀ old now : State WitnessSite,
      step (wholeBlock.fields old) (wholeBlock.fields now) =
        wholeBlock.fields (LeanGauge.advance h (c19Bond (periodicC19Geometry 2)) old now) := by
  rintro ⟨step, hstep⟩
  have h := means_do_not_close h hh
  dsimp only at h
  obtain ⟨hav, hpsi, _⟩ := h
  have hfirst := hstep (axial (fun _ => 1) 19) (axial (fun _ => 1) 19)
  have hsecond := hstep (axial splitAmplitude 19) (axial splitAmplitude 19)
  rw [hav, hsecond] at hfirst
  exact hpsi (congrArg (fun q : State Unit => q.psi () 0) hfirst.symm)

end PeriodicWitness
end
end C19Core.CoarseGraining
