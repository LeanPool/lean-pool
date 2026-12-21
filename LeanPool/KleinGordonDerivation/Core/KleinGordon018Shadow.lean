/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module
public import LeanPool.KleinGordonDerivation.Core.KleinGordon012GeneralConvergence

/-! # A finite-horizon nonlinear comparison on real orthogonal histories
The history must solve both native equations. No condition on chi being
uniform in time or space is used. The sector and size bounds are hypotheses. -/
@[expose] public section
namespace KleinGordonFormal.Shadow
noncomputable section
open TrivSqZeroExt

/-- Cell with orthogonal real matter and background components. -/
def siteCell (p r : ℝ) : Cell ℝ :=
  ⟨(polarization (p,0)).psi, (vacuumCell r).chi⟩

/-- Embed two scalar profiles into the two native fields. -/
def fields (p r : Site → ℝ) : Field ℝ := fun x => siteCell (p x) (r x)

/-- Unit variation along the matter polarization. -/
def probe := polarization (1, 0)

private theorem local_load (p r : ℝ) :
    (onsite (inlHom ℝ ℝ) (jetCell (siteCell p r) probe)).snd = (r ^ 2 + p ^ 2) * p := by
  simp [onsite,jetCell,jetVec,C3.zip,siteCell,probe,polarization,vacuumCell,
    C3.zero,square,rho,pairNorm]
  ring

private theorem area_load (p r u v : ℝ) (b : Bond) :
    (bondEnergy (inlHom ℝ ℝ) b (jetCell (siteCell p r) probe)
      (constantCell (siteCell u v))).snd =
      (b.weight : ℝ) / 361 * r * (r * p - v * u) := by
  simp [bondEnergy,constantCell,jetCell,jetVec,C3.zip,C3.sub,siteCell,
    probe,polarization,vacuumCell,Cell.zero,C3.zero,square,rho,pairNorm,cross,cmul,csub,chi0]
  ring

private theorem spring_load (p r u v : ℝ) (b : Bond) :
    (chiSpringEnergy (inlHom ℝ ℝ) b (jetCell (siteCell p r) probe)
      (constantCell (siteCell u v))).snd = 0 := by
  simp [chiSpringEnergy,constantCell,jetCell,jetVec,C3.zip,C3.sub,siteCell,
    probe,polarization,vacuumCell,Cell.zero,C3.zero,square,rho,pairNorm]

private theorem summed (p r : Site → ℝ) (x : Site) (bs : List Bond) :
    (bs.map fun b => 2 * ((b.weight : ℝ) / 361 * r x *
      (r x * p x - r (shift x b) * p (shift x b)))).sum =
    -2 * r x / 361 * (bs.map fun b => (b.weight : ℝ) *
      (r (shift x b) * p (shift x b) - r x * p x)).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem native_force (p r : Site → ℝ) (x : Site) :
    -potentialVariation (fields p r) x probe =
      r x / 361 * scalarForce chi0 (fun i => r i * p i) x - (p x) ^ 3 := by
  unfold potentialVariation incidentPotential
  simp only [fields, snd_add, snd_sum_eq, List.map_map, Function.comp_def,
    local_load, bondEnergy_swap _ _ (constantCell _), area_load,
    chiSpringEnergy_swap _ _ (constantCell _), spring_load, add_zero]
  simp only [← two_mul]
  rw [summed]
  norm_num [scalarForce,square,chi0]
  ring

/-- Difference between the nonlinear matter force and its scalar tangent. -/
def defect (p r : Site → ℝ) (x : Site) :=
  r x / 361 * scalarForce chi0 (fun i => r i*p i) x - (p x)^3 - scalarForce chi0 p x

theorem residual_eq (dt : ℝ) (hd : 0 < dt) (p r : ℕ → Site → ℝ) (n : ℕ)
    (live : nativeUpdate dt (fields (p n) (r n)) (fields (p (n + 1)) (r (n + 1)))
      (fields (p (n + 2)) (r (n + 2)))) :
    centeredResidual dt p n = defect (p (n + 1)) (r (n + 1)) := by
  obtain ⟨a,ha,hstep⟩ := live
  funext x
  have ac := ha x probe
  rw [native_force] at ac
  simp [cellPairing,probe,polarization,C3.zero] at ac
  have h := congrArg (fun z : Cell ℝ => z.psi.b.1) (hstep x)
  simp only [fields, siteCell, polarization, centeredCell, C3.zip, mul_zero, sub_self,
    zero_add, ac] at h
  unfold centeredResidual defect
  rw [h]
  field_simp
  ring

private theorem scalar_mul (p : Site → ℝ) (c : ℝ) (x : Site) :
    scalarForce chi0 (fun i => c * p i) x = c * scalarForce chi0 p x := by
  have aux (bs : List Bond) :
      (bs.map fun b => (b.weight : ℝ) * (c*p (shift x b) - c*p x)).sum =
      c * (bs.map fun b => (b.weight : ℝ) * (p (shift x b) - p x)).sum := by
    induction bs with
    | nil => simp
    | cons b bs ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  rw [scalarForce,aux,scalarForce]
  ring

/-- Pointwise force error budget in terms of the profile bounds. -/
def budget (P D : ℝ) := (19 + D) / 361 * (457 * (D * P)) + D / 19 * (457 * P) + P ^ 3

theorem defect_bound {p r : Site → ℝ} {P D : ℝ}
    (hp : UniformBound p P) (hr : UniformBound (fun i => r i - 19) D) :
    UniformBound (defect p r) (budget P D) := by
  have hP := uniformBound_nonnegative hp
  have hD := uniformBound_nonnegative hr
  let z := fun i => r i*p i - 19*p i
  have hz : UniformBound z (D*P) := by
    intro i
    dsimp [z]
    rw [← sub_mul,abs_mul]
    exact mul_le_mul (hr i) (hp i) (abs_nonneg _) hD
  intro x
  have a := scalarForce_uniform_bound z _ hz x
  have b := scalarForce_uniform_bound p _ hp x
  rw [force_lipschitz_value] at a b
  have c : |r x| ≤ 19+D := by
    have e : |r x - 19| ≤ D := hr x
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp e).1,(abs_le.mp e).2])
  have eq : defect p r x = r x/361 * scalarForce chi0 z x +
      (r x-19)/19 * scalarForce chi0 p x - (p x)^3 := by
    unfold z defect
    rw [scalarForce_sub (fun i => r i*p i) (fun i => 19*p i),scalar_mul]
    ring
  rw [eq]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_mul,abs_mul ((r x-19)/19),abs_div,abs_div]
    norm_num
    exact add_le_add (mul_le_mul (div_le_div_of_nonneg_right c (by norm_num))
      a (abs_nonneg _) (by positivity)) (mul_le_mul
      (div_le_div_of_nonneg_right (hr x) (by norm_num)) b (abs_nonneg _) (by positivity))
  · rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hp x) 3

/-- No assumptions about the fields outside the horizon. The bound covers
the observed position and backward time difference, including initial error. -/
theorem finite_shadow (dt P D E T : ℝ) (p r v : ℕ → Site → ℝ) (N : ℕ)
    (hd : 0 < dt) (hu : dt ≤ 1) (hP : 0 ≤ P) (hD : 0 ≤ D) (he : 0 ≤ E)
    (live : ∀ n < N, nativeUpdate dt (fields (p n) (r n)) (fields (p (n + 1)) (r (n + 1)))
      (fields (p (n + 2)) (r (n + 2))))
    (caps : ∀ n < N, UniformBound (p (n + 1)) P ∧ UniformBound (fun i => r (n + 1) i - 19) D)
    (lin : ∀ n < N, ∀ x, v (n + 2) x = scalarNext chi0 dt (v n) (v (n + 1)) x)
    (initial : PhaseErrorBound (phaseFromLayers dt p 0) (phaseFromLayers dt v 0) E)
    (horizon : (N : ℝ) * dt ≤ T) :
    ∀ n ≤ N, PhaseErrorBound (phaseFromLayers dt p n) (phaseFromLayers dt v n)
      (Real.exp (458 * T) * (E + T * budget P D)) := by
  have hb : 0 ≤ budget P D := by unfold budget; positivity
  have steps (n : ℕ) (hn : n ≤ N) :
      PhaseErrorBound (phaseFromLayers dt p n) (phaseFromLayers dt v n)
        (iterationError dt E (budget P D) n) := by
    induction n with
    | zero => simpa [iterationError] using initial
    | succ n ih =>
      have lt : n < N := hn
      have b : UniformBound (centeredResidual dt p n) (budget P D) := by
        rw [residual_eq dt hd p r n (live n lt)]
        exact defect_bound (caps n lt).1 (caps n lt).2
      have hz : centeredResidual dt v n = fun _ => 0 := by
        funext x
        exact (centeredResidual_eq_zero_iff dt v n x hd.ne').2 (lin n lt x)
      rw [phaseFromLayers_forced_step dt p n hd.ne',phaseFromLayers_forced_step dt v n hd.ne',hz]
      exact phaseErrorBound_mono
        (phaseStep_error_bound dt _ _ _ _ _ hd.le hu
          (iterationError_nonnegative dt E (budget P D) n hd.le he hb) hb (ih lt.le) b)
        (iterationError_step dt E (budget P D) n hd.le hb)
  intro n hn
  have h := iterationError_finite_time_bound dt E (budget P D) T n hd.le he hb
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hd.le).trans horizon)
  rw [force_lipschitz_value] at h
  norm_num at h
  exact phaseErrorBound_mono (steps n hn) h

end
end KleinGordonFormal.Shadow
