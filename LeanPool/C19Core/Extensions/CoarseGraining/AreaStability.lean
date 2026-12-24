/-
Adapted from gpartin/C19Core at commit 08d4e14fc0b26857a08f631224cb58794a5abeae.
The upstream source is MIT-licensed; this downstream copy preserves the source attribution.
-/

/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Core.Extensions.CoarseGraining.AreaLongWave
public import LeanPool.C19Core.Extensions.CoarseGraining.CenteredStability
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! LeanPool C19Core coarse-graining module. -/

set_option linter.style.longLine false

@[expose] public section
namespace C19Core.CoarseGraining
open BigOperators LeanDirac
noncomputable section

variable {Site : Type}

section Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : WithTop ℕ∞}

/-- Exported C19Core declaration: smooth_wedge. -/
private theorem smooth_wedge {u v : E → C3}
    (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (fun x => wedge (u x) (v x)) := by
  have huj := contDiff_pi.mp hu
  have hvj := contDiff_pi.mp hv
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact ((huj 0).mul (hvj 1)).sub ((huj 1).mul (hvj 0))
  · exact ((huj 0).mul (hvj 2)).sub ((huj 2).mul (hvj 0))
  · exact ((huj 1).mul (hvj 2)).sub ((huj 2).mul (hvj 1))

/-- Exported C19Core declaration: smooth_star. -/
private theorem smooth_star {f : E → ℂ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => star (f x)) :=
  Complex.conjCLE.contDiff.comp hf

/-- Exported C19Core declaration: smooth_adjoint. -/
private theorem smooth_adjoint {u z : E → C3}
    (hu : ContDiff ℝ n u) (hz : ContDiff ℝ n z) :
    ContDiff ℝ n (fun x => wedgeAdjoint (u x) (z x)) := by
  have huj (j : Fin 3) : ContDiff ℝ n (fun x => star (u x j)) :=
    smooth_star (contDiff_pi.mp hu j)
  have hzj := contDiff_pi.mp hz
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact ((huj 1).neg.mul (hzj 0)).sub ((huj 2).mul (hzj 1))
  · exact ((huj 0).mul (hzj 0)).sub ((huj 2).mul (hzj 2))
  · exact ((huj 0).mul (hzj 1)).add ((huj 1).mul (hzj 2))

/-- Exported C19Core declaration: smooth_density. -/
private theorem smooth_density {u : E → C3} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (fun x => density (u x)) := by
  unfold density
  apply ContDiff.sum
  intro j _
  have hj := contDiff_pi.mp hu j
  simp only [Complex.normSq_apply]
  have hre : ContDiff ℝ n (fun x => (u x j).re) := Complex.reCLM.contDiff.comp hj
  have him : ContDiff ℝ n (fun x => (u x j).im) := Complex.imCLM.contDiff.comp hj
  fun_prop

/-- Exported C19Core declaration: smooth_scale. -/
private theorem smooth_scale {a : E → ℝ} {u : E → C3}
    (ha : ContDiff ℝ n a) (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (fun x => c3ScaleReal (a x) (u x)) := by
  apply contDiff_pi.mpr
  intro j
  exact (Complex.ofRealCLM.contDiff.comp ha).mul (contDiff_pi.mp hu j)

/-- Exported C19Core declaration: smooth_channels. -/
theorem smooth_channels {p : E → SiteVector} (hp : ContDiff ℝ n p) :
    ContDiff ℝ n (fun x => channels (p x)) :=
  (smooth_wedge hp.snd hp.fst).prodMk hp.snd

/-- Exported C19Core declaration: smooth_localForce. -/
private theorem smooth_localForce {p : E → SiteVector} (hp : ContDiff ℝ n p) :
    ContDiff ℝ n (fun x => localForce (p x)) := by
  have hf := smooth_density hp.fst
  have hg := smooth_density hp.snd
  have h₁ : ContDiff ℝ n (fun x => density (p x).2 + density (p x).1) := hg.add hf
  have h₂ : ContDiff ℝ n (fun x =>
      density (p x).1 + 3 * (density (p x).2 - 19^2)^5 / 19^8) := by fun_prop
  exact ((smooth_scale h₁ hp.fst).prodMk (smooth_scale h₂ hp.snd)).neg

/-- Exported C19Core declaration: smooth_response. -/
private theorem smooth_response {p d : E → SiteVector}
    (hp : ContDiff ℝ n p) (hd : ContDiff ℝ n d) :
    ContDiff ℝ n (fun x => transportResponse (p x) (d x)) :=
  (smooth_scale contDiff_const (smooth_adjoint hp.snd hd.fst)).prodMk
    ((smooth_scale contDiff_const (smooth_adjoint hp.fst hd.fst)).neg.add hd.snd)

end Smooth

/-- The force only sees the center and the 18 neighbors, independently of total grid size. -/
abbrev ForcePatch := Option C19Neighbor → SiteVector

/-- Exported C19Core declaration: patchForce. -/
def patchForce (q : ForcePatch) : SiteVector :=
  localForce (q none) + transportResponse (q none)
    (∑ n, (2 * c19Weight n) • (channels (q (some n)) - channels (q none)))

/-- Exported C19Core declaration: forcePatch. -/
def forcePatch (g : C19Lattice Site) (q : VectorLayer Site) (i : Site) : ForcePatch
  | none => q i
  | some n => q (g.neighbor i n)

/-- Exported C19Core declaration: vectorForce_eq_patch. -/
theorem vectorForce_eq_patch (g : C19Lattice Site) (q : VectorLayer Site) (i : Site) :
    vectorForce g q i = patchForce (forcePatch g q i) := rfl

/-- Exported C19Core declaration: patchForce_smooth. -/
theorem patchForce_smooth : ContDiff ℝ 1 patchForce := by
  have hq (n : Option C19Neighbor) : ContDiff ℝ 1 (fun q : ForcePatch => q n) :=
    contDiff_pi.mp contDiff_id n
  have hsum : ContDiff ℝ 1 (fun q : ForcePatch =>
      ∑ n, (2 * c19Weight n) • (channels (q (some n)) - channels (q none))) := by
    apply ContDiff.sum
    intro n _
    exact ((smooth_channels (hq (some n))).sub (smooth_channels (hq none))).const_smul
      (2 * c19Weight n)
  exact (smooth_localForce (hq none)).add (smooth_response (hq none) hsum)

/-- Exported C19Core declaration: subpatch_bound. -/
private theorem subpatch_bound [Fintype Site] (g : C19Lattice Site) (q : VectorLayer Site) (i : Site) :
    ‖forcePatch g q i‖ ≤ ‖q‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro n
  cases n <;> exact norm_le_pi_norm q _

/-- One real Lipschitz constant serves every finite C19 geometry on the same amplitude ball. -/
theorem vectorForce_lipschitz (M : ℝ) :
    ∃ L ≥ 0, ∀ {S : Type} [Fintype S] (g : C19Lattice S) (q r : VectorLayer S),
      ‖q‖ ≤ M → ‖r‖ ≤ M → ‖vectorForce g q - vectorForce g r‖ ≤ L * ‖q - r‖ := by
  obtain ⟨K, hK⟩ := patchForce_smooth.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : ForcePatch) M) (isCompact_closedBall (0 : ForcePatch) M)
  refine ⟨(K : ℝ), K.coe_nonneg, ?_⟩
  intro S _ g q r hq hr
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hqi : forcePatch g q i ∈ Metric.closedBall (0 : ForcePatch) M := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using (subpatch_bound g q i).trans hq
  have hri : forcePatch g r i ∈ Metric.closedBall (0 : ForcePatch) M := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using (subpatch_bound g r i).trans hr
  have hD : ‖forcePatch g q i - forcePatch g r i‖ ≤ ‖q-r‖ := by
    have he : forcePatch g (q-r) i = forcePatch g q i - forcePatch g r i := by
      funext n
      cases n <;> rfl
    rw [← he]
    exact subpatch_bound g (q-r) i
  change ‖vectorForce g q i - vectorForce g r i‖ ≤ _
  rw [vectorForce_eq_patch, vectorForce_eq_patch]
  exact (by simpa only [dist_eq_norm] using hK.dist_le_mul _ hqi _ hri : _ ≤ _).trans
    (mul_le_mul_of_nonneg_left hD K.coe_nonneg)

end
end C19Core.CoarseGraining
