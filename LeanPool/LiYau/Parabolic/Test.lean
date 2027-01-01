/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ChartEquation
public import LeanPool.LiYau.Vector.WeightedCorrection

/-! # The space-time adjoint on complex test functions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
namespace LiYau.VectorForm.Parabolic
noncomputable section
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => ℝ × X
local notation "J" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field 𝓘(ℝ, X) X}

/-- The space-time vector with the given field as its spatial component. -/
def space (v : Field J X) (z : D) : D := (0,v.val z.2)
/-- The unit vector in the time direction. -/
def time (_ : D) : D := (1,0)

/-- The Fréchet derivative evaluated in the given vector field direction. -/
def along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : D → D) (f : D → F) (z : D) : F := fderiv ℝ f z (V z)

theorem space_smooth (v : Field J X) : ContDiff ℝ ∞ (space v) := by
  have a : ContDiff ℝ ∞ (fun x => (v.val x : X)) :=
    contMDiff_vectorSpace_iff_contDiff.mp v.property
  exact contDiff_const.prodMk (a.comp contDiff_snd)

theorem along_smooth {V : D → D} (a : ContDiff ℝ ∞ V) {f : D → ℂ}
    (c : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (along V f) :=
  (c.fderiv_right (by simp)).clm_apply a

theorem along_comp (V : D → D) (l : ℂ →L[ℝ] ℝ) {f : D → ℂ} (c : ContDiff ℝ ∞ f) :
    along V (l ∘ f) = l ∘ along V f := by
  ext z
  unfold along
  rw [fderiv_comp _ l.differentiableAt (c.differentiable (by simp) _),l.fderiv]
  rfl

theorem along_space (v : Field J X) {f : D → ℝ} (c : ContDiff ℝ ∞ f) (z : D) :
    horizontal v (fun x => f (z.1,x)) z.2 = along (space v) f z := by
  have h := (c.differentiable (by simp) z).hasFDerivAt.comp z.2
    ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2))
  unfold horizontal
  rw [mvfderiv_eq_fderiv]
  change fderiv ℝ (f ∘ fun x => (z.1,id x)) z.2 _ = _
  rw [h.fderiv]
  rfl

theorem along_time {f : D → ℝ} (c : ContDiff ℝ ∞ f) (z : D) :
    dt (Function.curry f) z.1 z.2 = along time f z := by
  have h := (c.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
  exact h.deriv


variable [FiniteDimensional ℝ X] [Fintype ι]

/-- The time derivative plus the corrected sum of spatial second derivatives on test
functions. -/
def adj (Y : ι → Field J X) (f : D → ℂ) (z : D) : ℂ :=
  along time f z + ∑ i, (along (space (Y i)) (along (space (Y i)) f) z -
    (euclideanCorrection Y i z.2 : ℂ) * along (space (Y i)) f z)

theorem adj_comp (Y : ι → Field J X) (l : ℂ →L[ℝ] ℝ) {f : D → ℂ} (c : ContDiff ℝ ∞ f)
    (z : D) :
    adjointTest Y (euclideanCorrection Y) (Function.curry (l ∘ f)) z = l (adj Y f z) := by
  have b := l.contDiff.comp c
  rw [adjointTest,along_time b,along_comp _ l c,adj,map_add,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have g := along_smooth (space_smooth (Y i)) c
  have a : horizontal (Y i) (Function.curry (l ∘ f) z.1) =
      fun x => (l ∘ along (space (Y i)) f) (z.1,x) := by
    funext x
    exact (along_space (Y i) b (z.1,x)).trans (congrFun (along_comp _ l c) (z.1,x))
  rw [a,along_space (Y i) (l.contDiff.comp g),along_comp _ l g,map_sub,
    ← Complex.real_smul,map_smul]
  rfl


variable [MeasurableSpace X] {ν : Measure X}
  {w : ℝ → X → ℝ} {T : ℝ} {U : Set X}

theorem adj_integral (p : ChartEquation ν Y T U w) {f : D → ℂ}
    (c : ContDiff ℝ ∞ f) (k : HasCompactSupport f) (j : tsupport f ⊆ Ioo 0 T ×ˢ U) :
    (∫ z, adj Y f z * (w.uncurry z : ℂ) ∂(Measure.prod (volume : Measure ℝ) ν)) = 0 := by
  have t (l : ℂ →L[ℝ] ℝ) :
      Integrable (fun z => l (adj Y f z * (w.uncurry z : ℂ)))
        (Measure.prod (volume : Measure ℝ) ν) ∧
        (∫ z, l (adj Y f z * (w.uncurry z : ℂ)) ∂(Measure.prod (volume : Measure ℝ) ν)) = 0 := by
    have d : ContMDiff Q S ∞ (l ∘ f) := by
      intro z
      have m : ContMDiffAt Q 𝓘(ℝ,ℝ × X) ∞ id z :=
        (contMDiffAt_prod_module_iff _).mpr ⟨contMDiffAt_fst,contMDiffAt_snd⟩
      exact (contMDiffAt_iff_contDiffAt.mpr (l.contDiff.comp c).contDiffAt).comp z m
    have b : tsupport (l ∘ f) ⊆ tsupport f := by
      apply closure_mono
      intro z h
      exact fun q => h (by simp [q])
    have e : (fun z => l (adj Y f z * (w.uncurry z : ℂ))) =
        adjointTest Y (euclideanCorrection Y) (Function.curry (l ∘ f)) * w.uncurry := by
      ext z
      rw [Pi.mul_apply,adj_comp Y l c,mul_comm,← Complex.real_smul,map_smul,smul_eq_mul,mul_comm]
    rw [e]
    exact p.2 (Function.curry (l ∘ f)) d (k.comp_left (map_zero l)) (b.trans j)
  have a : Integrable (fun z => adj Y f z * (w.uncurry z : ℂ)) (Measure.prod
    (volume : Measure ℝ) ν) := by
    have h := (t Complex.reCLM).1.ofReal.add ((t Complex.imCLM).1.ofReal.mul_const Complex.I)
    exact h.congr (ae_of_all _ fun z => Complex.re_add_im _)
  apply Complex.ext
  · exact (Complex.reCLM.integral_comp_comm a).symm.trans (t Complex.reCLM).2
  exact (Complex.imCLM.integral_comp_comm a).symm.trans (t Complex.imCLM).2

end
end LiYau.VectorForm.Parabolic
