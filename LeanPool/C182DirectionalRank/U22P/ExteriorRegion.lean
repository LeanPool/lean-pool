/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.TensorRowEnergy

/-! Error on an actual measurable exterior. The target equals its model
field only on the positive normal half-space and is zero elsewhere. The
negative portion is required to lie in a union of the deep-normal side
and the transverse leakage side (these may overlap). No disjointness of
these bounds, nor a product shape for the full exterior, is assumed. -/

@[expose] public section
noncomputable section
namespace U22P
open MeasureTheory Set
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem two_sq (z w : ℂ) : ‖z+w‖^2 ≤ 2*‖z‖^2+2*‖w‖^2 := by
  have h := norm_add_le z w
  nlinarith only [(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h,sq_nonneg (‖z‖-‖w‖)]

theorem mass_exterior_cover (B P D L : Set X) (hB : MeasurableSet B) (hP : MeasurableSet P)
    (hD : MeasurableSet D) (hL : MeasurableSet L) (cover : ∀ x ∈ B, x ∉ P → x ∈ D ∨ x ∈ L)
    (v g h : X → ℂ) (vg : Integrable (fun x => ‖v x - g x‖ ^ 2) μ)
    (gh : Integrable (fun x => ‖g x - h x‖ ^ 2) μ) (gg : Integrable (fun x => ‖g x‖ ^ 2) μ) :
    massOn μ B (fun x => v x-P.indicator h x) ≤
      2*massOn μ univ (fun x => v x-g x)+2*massOn μ P (fun x => g x-h x)+
      2*massOn μ D g+2*massOn μ L g := by
  let U := fun x => ‖v x-g x‖^2
  let A := P.indicator fun x => ‖g x-h x‖^2
  let C := D.indicator fun x => ‖g x‖^2
  let F := L.indicator fun x => ‖g x‖^2
  have plus (x : X) : ‖v x-h x‖^2 ≤ 2*U x+2*‖g x-h x‖^2 := by
    simpa [U] using two_sq (v x-g x) (g x-h x)
  have zero' (x : X) : ‖v x‖^2 ≤ 2*U x+2*‖g x‖^2 := by simpa [U] using two_sq (v x-g x) (g x)
  have nn (S : Set X) (f : X → ℂ) (x) : 0 ≤ S.indicator (fun t => ‖f t‖^2) x :=
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have nnC (x : X) : 0≤C x := nn _ _ _
  have nnF (x : X) : 0≤F x := nn _ _ _
  have pt (x : X) : B.indicator (fun x => ‖v x-P.indicator h x‖^2) x ≤
      2*U x+2*A x+2*C x+2*F x := by
    by_cases bx : x ∈ B
    · rw [Set.indicator_of_mem bx]
      by_cases px : x ∈ P
      · simp only [Set.indicator_of_mem px,A]; linarith only [plus x,nnC x,nnF x]
      · simp only [Set.indicator_of_notMem px,A,sub_zero,mul_zero,add_zero]
        rcases cover x bx px with cx|fx
        · rw [show C x=‖g x‖^2 from Set.indicator_of_mem cx _]; linarith only [zero' x,nnF x]
        · rw [show F x=‖g x‖^2 from Set.indicator_of_mem fx _]; linarith only [zero' x,nnC x]
    · rw [Set.indicator_of_notMem bx]
      have a : 0≤A x := nn P (fun x => g x-h x) x
      have u : 0≤U x := sq_nonneg _
      linarith only [a,u,nnC x,nnF x]
  have iU : Integrable (fun x => 2*U x) μ := vg.const_mul 2
  have iA : Integrable (fun x => 2*A x) μ := (gh.indicator hP).const_mul 2
  have iC : Integrable (fun x => 2*C x) μ := (gg.indicator hD).const_mul 2
  have iF : Integrable (fun x => 2*F x) μ := (gg.indicator hL).const_mul 2
  unfold massOn; rw [←integral_indicator hB,setIntegral_univ]
  have res := integral_mono_of_nonneg (μ:=μ) (.of_forall (nn B (fun x => v x-P.indicator h x)))
    (((iU.add iA).add iC).add iF) (.of_forall pt)
  change _ ≤ ∫ x, (2*U x+2*A x+2*C x+2*F x) ∂μ at res
  have iUA : Integrable (fun x => 2*U x+2*A x) μ := iU.add iA
  have iUAC : Integrable (fun x => 2*U x+2*A x+2*C x) μ := iUA.add iC
  rw [integral_add iUAC iF,integral_add iUA iC,integral_add iU iA] at res
  simpa only [U,A,C,F,integral_const_mul,integral_indicator hP,integral_indicator hD,
      integral_indicator hL] using res

theorem mass_window_exterior (B P W : Set X) (hBW : W ⊆ B) (hPW : W ⊆ P)
    (hP : MeasurableSet P) (hW : MeasurableSet W) (h : X → ℂ) (hh : Integrable (fun x => ‖h x‖ ^
        2) μ) :
    massOn μ W h ≤ massOn μ B (P.indicator h) := by
  have t : Integrable (fun x => ‖P.indicator h x‖^2) μ := by
    apply (hh.indicator hP).congr; filter_upwards with x
    by_cases p : x∈P <;> simp [p]
  have e : massOn μ W h = massOn μ W (P.indicator h) := by
    apply setIntegral_congr_fun hW
    intro x hx; dsimp only; rw [Set.indicator_of_mem (hPW hx)]
  rw [e]
  apply setIntegral_mono_set t.integrableOn (.of_forall fun _ => sq_nonneg _) (.of_forall hBW)

end U22P
