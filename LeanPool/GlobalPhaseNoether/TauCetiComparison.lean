/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg D. Partin
-/

/-
Adapted from gpartin/LeanNoetherDerivation at exact revision
6ed82a87e2aa2c52260d053ceddfafefcb3e60da.
The upstream repository is MIT-licensed; preserve its existing notice.
-/
module

public import LeanPool.GlobalPhaseNoether.PhaseContraction
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import TauCeti.Geometry.Symplectic.Hamiltonian.Noether

/-! A real finite-coordinate realization of the unchanged C19 Lagrangian.
The classical continuous-time Euler–Lagrange equation in native variations is
identified with the Fréchet equation used by the independent TauCeti theorem.
No assertion about exact continuous charge conservation for arbitrary
discrete Verlet histories is made here. -/

@[expose] public section

namespace LeanNoether.TauCetiComparison
noncomputable section
open LeanDirac BigOperators ContinuousLinearMap
variable {Site : Type} [Fintype Site]

/-- Field, site, component and real/imaginary coordinate, in that order. -/
abbrev Index (S : Type) := Fin 2 × S × Fin 3 × Fin 2
/-- The finite real-coordinate vector space of the full native two-field state. -/
abbrev E (S : Type) := Coordinate (Index S)

/-- Recover a complex native component from the paired real coordinates. -/
def readComplex (q : E Site) (b : Fin 2) (s : Site) (j : Fin 3) : ℂ :=
  (q (b, s, j, 0) : ℂ) + (q (b, s, j, 1) : ℂ) * Complex.I

/-- Recover both native field configurations from the real-coordinate state. -/
def asState (q : E Site) : State Site := ⟨readComplex q 0, readComplex q 1⟩
/-- Recover the two native field velocities from the real-coordinate vector. -/
def asVelocity (v : E Site) : Velocity Site := ⟨readComplex v 0, readComplex v 1⟩

omit [Fintype Site] in
theorem state_line (q d : E Site) (ε : ℝ) :
    asState (q + ε • d) = stateLine (asState q) (asState d) ε := by
  unfold asState stateLine
  congr 1 <;> funext s j <;>
    simp [readComplex, c3Line, c3Add, c3ScaleReal, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul] <;> ring

omit [Fintype Site] in
theorem velocity_line (v d : E Site) (ε : ℝ) :
    asVelocity (v + ε • d) = velocityLineCanonical (asVelocity v) (asVelocity d) ε := by
  unfold asVelocity velocityLineCanonical
  congr 1 <;> funext s j <;>
    simp [readComplex, c3Line, c3Add, c3ScaleReal, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul] <;> ring

/-- The Lagrangian on the real coordinate product is definitionally the
complete native action, specialized only to the standard coefficients. -/
def nativeL (g : C19Lattice Site) (_ : ℝ) (x : E Site × E Site) : ℝ :=
  substrateC19Lagrangian chi0 1 (asState x.1) (asVelocity x.2) g

theorem nativeL_normalized (g : C19Lattice Site) (t : ℝ) (q v : E Site) :
    nativeL g t (q,v) =
      normalizedSubstrateC19Lagrangian (asState q) (asVelocity v) g := by
  exact (normalized_substrate_action_uses_equal_grade_kinetic_weight
    (asState q) (asVelocity v) g).symm

omit [Fintype Site] in
private theorem coordinate_density_differentiable [Finite Site] (b : Fin 2) (i : Site) :
    Differentiable ℝ (fun x : E Site => density (readComplex x b i)) := by
  let : Fintype Site := Fintype.ofFinite Site
  unfold density
  apply Differentiable.fun_sum
  intro j _
  suffices h : Differentiable ℝ (fun x : E Site =>
      x (b, i, j, 0) * x (b, i, j, 0) + x (b, i, j, 1) * x (b, i, j, 1)) by
    simpa [readComplex, Complex.normSq, Complex.mul_re, Complex.mul_im] using h
  fun_prop

private theorem native_kinetic_differentiable :
    Differentiable ℝ (fun v : E Site => LeanDirac.kinetic 1 (asVelocity v)) := by
  have hp : Differentiable ℝ (fun v : E Site => ∑ i, density (readComplex v 0 i)) := by
    apply Differentiable.fun_sum
    intro i _
    exact coordinate_density_differentiable 0 i
  have hc : Differentiable ℝ (fun v : E Site => ∑ i, density (readComplex v 1 i)) := by
    apply Differentiable.fun_sum
    intro i _
    exact coordinate_density_differentiable 1 i
  simp only [LeanDirac.kinetic, asVelocity, one_mul, div_eq_mul_inv]
  exact Differentiable.fun_add (hp.mul_const (2 : ℝ)⁻¹) (hc.mul_const (2 : ℝ)⁻¹)

omit [Fintype Site] in
private theorem native_site_differentiable [Finite Site] (i : Site) :
    Differentiable ℝ (fun q : E Site => substrateSitePotential chi0 (asState q) i) := by
  let : Fintype Site := Fintype.ofFinite Site
  have hp := coordinate_density_differentiable (Site := Site) 0 i
  have hc := coordinate_density_differentiable (Site := Site) 1 i
  unfold substrateSitePotential substrateRadialWell
  change Differentiable ℝ (fun q : E Site =>
    (density (readComplex q 1 i) - chi0 ^ 2) ^ 6 / (4 * chi0 ^ 8) +
    density (readComplex q 1 i) * density (readComplex q 0 i) / 2 +
    density (readComplex q 0 i) ^ 2 / 4)
  have hr := (Differentiable.fun_pow (hc.sub_const (chi0^2)) 6).mul_const (4*chi0^8)⁻¹
  have hi := (Differentiable.fun_mul hc hp).mul_const (2 : ℝ)⁻¹
  have hm := (Differentiable.fun_pow hp 2).mul_const (4 : ℝ)⁻¹
  simp only [div_eq_mul_inv]
  exact Differentiable.fun_add (Differentiable.fun_add hr hi) hm

omit [Fintype Site] in
private theorem native_area_differentiable [Finite Site] (e : Bond Site) :
    Differentiable ℝ (fun q : E Site => exteriorAreaBond chi0 (asState q) e) := by
  let : Fintype Site := Fintype.ofFinite Site
  unfold exteriorAreaBond
  apply Differentiable.const_mul
  unfold density
  apply Differentiable.fun_sum
  intro j _
  let reWedge (x : E Site) (s : Site) (a b : Fin 3) : ℝ :=
    (x (1, s, a, 0) * x (0, s, b, 0) - x (1, s, a, 1) * x (0, s, b, 1)) -
      (x (1, s, b, 0) * x (0, s, a, 0) - x (1, s, b, 1) * x (0, s, a, 1))
  let imWedge (x : E Site) (s : Site) (a b : Fin 3) : ℝ :=
    (x (1, s, a, 0) * x (0, s, b, 1) + x (1, s, a, 1) * x (0, s, b, 0)) -
      (x (1, s, b, 0) * x (0, s, a, 1) + x (1, s, b, 1) * x (0, s, a, 0))
  have hp (a b : Fin 3) : Differentiable ℝ (fun x : E Site =>
      (reWedge x e.target a b - reWedge x e.source a b) *
        (reWedge x e.target a b - reWedge x e.source a b) +
      (imWedge x e.target a b - imWedge x e.source a b) *
        (imWedge x e.target a b - imWedge x e.source a b)) := by
    unfold reWedge imWedge
    fun_prop
  fin_cases j
  · simpa [asState, wedge, difference, readComplex, Complex.normSq,
      Complex.mul_re, Complex.mul_im, reWedge, imWedge] using hp 0 1
  · simpa [asState, wedge, difference, readComplex, Complex.normSq,
      Complex.mul_re, Complex.mul_im, reWedge, imWedge] using hp 0 2
  · simpa [asState, wedge, difference, readComplex, Complex.normSq,
      Complex.mul_re, Complex.mul_im, reWedge, imWedge] using hp 1 2

omit [Fintype Site] in
private theorem native_spring_differentiable [Finite Site] (e : Bond Site) :
    Differentiable ℝ (fun q : E Site => substrateChiSpringBond (asState q) e) := by
  let : Fintype Site := Fintype.ofFinite Site
  unfold substrateChiSpringBond
  apply Differentiable.const_mul
  unfold density
  apply Differentiable.fun_sum
  intro j _
  suffices h : Differentiable ℝ (fun x : E Site =>
      (x (1, e.target, j, 0) - x (1, e.source, j, 0)) *
        (x (1, e.target, j, 0) - x (1, e.source, j, 0)) +
      (x (1, e.target, j, 1) - x (1, e.source, j, 1)) *
        (x (1, e.target, j, 1) - x (1, e.source, j, 1))) by
    simpa [asState, difference, readComplex, Complex.normSq, Complex.mul_re, Complex.mul_im] using h
  fun_prop

private theorem native_potential_differentiable (g : C19Lattice Site) :
    Differentiable ℝ (fun q : E Site => substrateC19Potential chi0 (asState q) g) := by
  unfold substrateC19Potential substratePotential
  apply Differentiable.add
  · apply Differentiable.add
    · apply Differentiable.fun_sum
      intro i _
      exact native_site_differentiable i
    · apply Differentiable.fun_sum
      intro e _
      exact native_area_differentiable (c19Bond g e)
  · apply Differentiable.fun_sum
    intro e _
    exact native_spring_differentiable (c19Bond g e)

theorem nativeL_differentiable (g : C19Lattice Site) (t : ℝ) :
    Differentiable ℝ (nativeL g t) := by
  change Differentiable ℝ (fun x : E Site × E Site =>
    LeanDirac.kinetic 1 (asVelocity x.2) - substrateC19Potential chi0 (asState x.1) g)
  exact ((native_kinetic_differentiable (Site := Site)).comp differentiable_snd).sub
    ((native_potential_differentiable g).comp differentiable_fst)

/-- The unit kinetic metric has its literal finite real coordinate dot product
as the native canonical momentum. -/
theorem canonical_eq_dot (v d : E Site) :
    canonicalKineticMomentum 1 (asVelocity v) (asVelocity d) = dot v d := by
  simp [canonicalKineticMomentum, psiCanonicalMomentum, chiCanonicalMomentum,
    asVelocity, readComplex, c3RealPair, dot, Fintype.sum_prod_type,
    Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]

/-- The real linear kinetic momentum functional on a native velocity. -/
def momentumLinear (v : E Site) : E Site →ₗ[ℝ] ℝ where
  toFun d := dot v d
  map_add' x y := dot_add_right v x y
  map_smul' r x := dot_smul_right r v x

/-- The continuous real linear kinetic momentum functional. -/
def momentum (v : E Site) : E Site →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (momentumLinear v)

@[simp] theorem momentum_apply (v d : E Site) : momentum v d = dot v d := rfl

/-- The continuous linear map sending a native velocity to its momentum functional. -/
def momentumMap : E Site →L[ℝ] (E Site →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := momentum
      map_add' := by
        intro x y
        ext d
        change dot (x + y) d = dot x d + dot y d
        exact dot_add_left x y d
      map_smul' := by
        intro r x
        ext d
        change dot (r • x) d = r * dot x d
        exact dot_smul_left r x d }

@[simp] theorem momentumMap_apply (v : E Site) : momentumMap v = momentum v := rfl

private theorem affine_line_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x d : F) : HasDerivAt (fun ε : ℝ => x + ε • d) d 0 := by
  have h : HasDerivAt (fun ε : ℝ => ε • d) d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d)
  exact h.const_add x

private theorem line_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : F → ℝ) (x d : F) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun ε : ℝ => f (x + ε • d)) (fderiv ℝ f x d) 0 := by
  have hEq : x = (fun ε : ℝ => x + ε • d) 0 := by simp only [zero_smul, add_zero]
  have hF : HasFDerivAt f (fderiv ℝ f x) x := hf.hasFDerivAt
  exact hF.comp_hasDerivAt_of_eq 0 (affine_line_deriv x d) hEq

/-- The Fréchet slice in the independent theorem is the native canonical
momentum; prove this by agreement on every real coordinate direction. -/
theorem velocity_fderiv (g : C19Lattice Site) (t : ℝ) (q v : E Site) :
    fderiv ℝ (fun u => nativeL g t (q,u)) v = momentum v := by
  apply ContinuousLinearMap.ext
  intro d
  have hf : DifferentiableAt ℝ (fun u => nativeL g t (q,u)) v :=
    ((nativeL_differentiable g t).comp (by fun_prop)) v
  have hF := line_deriv (fun u => nativeL g t (q,u)) v d hf
  have hK := (canonical_momentum_is_kinetic_directional_derivative 1
    (asVelocity v) (asVelocity d)).sub_const
    (substrateC19Potential chi0 (asState q) g)
  rw [canonical_eq_dot] at hK
  have hK' : HasDerivAt (fun ε : ℝ => nativeL g t (q, v + ε • d)) (dot v d) 0 := by
    simpa [nativeL, substrateC19Lagrangian, substrateLagrangian,
      substrateC19Potential, velocity_line] using hK
  exact hF.unique hK'

/-- The configuration slice of the very same action gives the negative full
native potential variation, including all directed area and spring bonds. -/
theorem configuration_fderiv (g : C19Lattice Site) (t : ℝ) (q v d : E Site) :
    fderiv ℝ (fun y => nativeL g t (y,v)) q d =
      -substratePotentialFirstVariation chi0 (asState q) (asState d) (c19Bond g) := by
  have hf : DifferentiableAt ℝ (fun y => nativeL g t (y,v)) q :=
    ((nativeL_differentiable g t).comp (by fun_prop)) q
  have hF := line_deriv (fun y => nativeL g t (y,v)) q d hf
  have hP := (substrate_potential_hasDerivAt chi0 (asState q) (asState d)
    (c19Bond g)).const_sub (LeanDirac.kinetic 1 (asVelocity v))
  have hP' : HasDerivAt (fun ε : ℝ => nativeL g t (q + ε • d,v))
      (-substratePotentialFirstVariation chi0 (asState q) (asState d) (c19Bond g)) 0 := by
    simpa [nativeL, substrateC19Lagrangian, substrateLagrangian, state_line] using hP
  exact hF.unique hP'

/-- Native continuous acceleration equation expressed in the actual kinetic
pairing and native potential first variation, before introducing TauCeti. -/
def nativeForceEquation (g : C19Lattice Site) (q a : E Site) : Prop :=
  ∀ d : E Site, dot a d =
    -substratePotentialFirstVariation chi0 (asState q) (asState d) (c19Bond g)

/-- A continuously differentiable velocity satisfying the native acceleration
equation satisfies the imported Fréchet Euler–Lagrange path condition. -/
theorem native_euler_lagrange (g : C19Lattice Site) (q v : ℝ → E Site)
    (a : E Site) (t : ℝ) (hv : HasDerivAt v a t)
    (hforce : nativeForceEquation g (q t) a) :
    HasDerivAt (fun s => fderiv ℝ (fun u => nativeL g s (q s,u)) (v s))
      (fderiv ℝ (fun y => nativeL g t (y,v t)) (q t)) t := by
  have hm := (momentumMap (Site := Site)).hasFDerivAt.comp_hasDerivAt t hv
  have he : momentum a = fderiv ℝ (fun y => nativeL g t (y,v t)) (q t) := by
    ext d
    rw [momentum_apply, configuration_fderiv]
    exact hforce d
  simp only [momentumMap_apply] at hm
  rw [he] at hm
  simpa only [velocity_fderiv, Function.comp_def, momentumMap_apply] using hm

/-- The real-coordinate components of the native global phase variation. -/
def phaseRaw (q : E Site) (i : Index Site) : ℝ :=
  if i.2.2.2 = 0 then -q (i.1, i.2.1, i.2.2.1, 1)
  else q (i.1, i.2.1, i.2.2.1, 0)

/-- The real linear infinitesimal phase-rotation map. -/
def phaseLinear : E Site →ₗ[ℝ] E Site where
  toFun q := phaseRaw q
  map_add' q d := by
    funext i
    by_cases hi : i.2.2.2 = 0 <;> simp [phaseRaw, hi, Pi.add_apply, add_comm]
  map_smul' r q := by
    funext i
    by_cases hi : i.2.2.2 = 0 <;> simp [phaseRaw, hi, Pi.smul_apply, smul_eq_mul]

/-- The continuous real linear realization of the native phase-rotation map. -/
def phaseCLM : E Site →L[ℝ] E Site := LinearMap.toContinuousLinearMap phaseLinear

@[simp] theorem phaseCLM_apply (q : E Site) : phaseCLM q = phaseRaw q := rfl

theorem phase_state (q : E Site) :
    asState (phaseCLM q) = commonPhaseTangent (asState q) := by
  unfold asState commonPhaseTangent
  congr 1 <;> funext s j <;> apply Complex.ext <;>
    simp [readComplex, phaseRaw, Complex.mul_re, Complex.mul_im]

theorem phase_velocity (v : E Site) :
    asVelocity (phaseCLM v) = commonPhaseVelocityTangent (asVelocity v) := by
  unfold asVelocity commonPhaseVelocityTangent
  congr 1 <;> funext s j <;> apply Complex.ext <;>
    simp [readComplex, phaseRaw, Complex.mul_re, Complex.mul_im]

/-- The generator of the physical global phase variation at a time and state. -/
def phaseGenerator (x : ℝ × E Site) : E Site := phaseCLM x.2

theorem phaseGenerator_hasFDerivAt (x : ℝ × E Site) :
    HasFDerivAt phaseGenerator
      (phaseCLM.comp (ContinuousLinearMap.snd ℝ ℝ (E Site))) x :=
  (phaseCLM (Site := Site)).hasFDerivAt.comp x hasFDerivAt_snd

private theorem phase_line_eq (g : C19Lattice Site) (t : ℝ) (q v : E Site) :
    (fun ε : ℝ => nativeL g t ((q,v) + ε • (phaseCLM q, phaseCLM v))) =
      (fun ε : ℝ => substrateLagrangian chi0 1
        (stateLine (asState q) (commonPhaseTangent (asState q)) ε)
        (velocityLineCanonical (asVelocity v) (commonPhaseVelocityTangent (asVelocity v)) ε)
        (c19Bond g)) := by
  funext ε
  change nativeL g t (q + ε • phaseCLM q, v + ε • phaseCLM v) = _
  rw [nativeL, substrateC19Lagrangian, state_line, velocity_line, phase_state, phase_velocity]

private theorem phase_line_zero (g : C19Lattice Site) (t : ℝ) (q v : E Site) :
    HasDerivAt (fun ε : ℝ => nativeL g t ((q,v) + ε • (phaseCLM q, phaseCLM v))) 0 0 := by
  rw [phase_line_eq]
  exact substrate_lagrangian_phase_directional_derivative_zero chi0 1
    (asState q) (asVelocity v) (c19Bond g)

/-- The full native directional variation already verified in the owner is
 the independent theorem's first-prolongation Fréchet variation. -/
theorem native_lagrangianVariation_zero (g : C19Lattice Site) (t : ℝ) (q v : E Site) :
    TauCeti.lagrangianVariation (nativeL g) phaseGenerator t (q,v) = 0 := by
  rw [TauCeti.lagrangianVariation_apply, (phaseGenerator_hasFDerivAt (t,q)).fderiv]
  change fderiv ℝ (nativeL g t) (q,v) (phaseCLM q, phaseCLM v) = 0
  exact (line_deriv (nativeL g t) (q,v) (phaseCLM q, phaseCLM v)
    (nativeL_differentiable g t (q,v))).unique (phase_line_zero g t q v)

/-- Common phase charge is the actual native kinetic pairing with the two
phase tangents, not a positive particle density or the physical electric
charge. -/
def nativeCharge (q v : E Site) : ℝ :=
  canonicalKineticMomentum 1 (asVelocity v) (commonPhaseVelocityTangent (asVelocity q))

theorem charge_identification (g : C19Lattice Site) (q v : E Site) (t : ℝ) :
    TauCeti.noetherCharge (nativeL g) phaseGenerator (fun _ => 0) t (q,v) =
      nativeCharge q v := by
  rw [TauCeti.noetherCharge_apply]
  change fderiv ℝ (fun u => nativeL g t (q,u)) v (phaseCLM q) - 0 = nativeCharge q v
  rw [velocity_fderiv, momentum_apply, sub_zero, ← canonical_eq_dot v (phaseCLM q),
    phase_velocity]; rfl

/-- Independent TauCeti continuous Noether theorem, applied to a curve that
solves the native force equation on an open preconnected time interval. -/
theorem native_continuous_phase_charge_conserved (g : C19Lattice Site)
    (q v a : ℝ → E Site) {s : Set ℝ} (hs : IsOpen s) (hp : IsPreconnected s)
    (hq : ∀ t ∈ s, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ s, HasDerivAt v (a t) t)
    (hforce : ∀ t ∈ s, nativeForceEquation g (q t) (a t))
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ s) (h₁ : t₁ ∈ s) :
    nativeCharge (q t₀) (v t₀) = nativeCharge (q t₁) (v t₁) := by
  have key := TauCeti.noetherCharge_eq_of_eulerLagrange
    (L := nativeL g) (ξ := phaseGenerator) (B := fun _ => 0)
    hs hp hq
    (fun t ht => native_euler_lagrange g q v (a t) t (hv t ht) (hforce t ht))
    (fun t _ => nativeL_differentiable g t (q t,v t))
    (fun t _ => (phaseGenerator_hasFDerivAt (t,q t)).differentiableAt)
    (fun _ _ => differentiableAt_const _)
    (fun t _ => by rw [native_lagrangianVariation_zero]; simp)
    h₀ h₁
  simpa only [charge_identification] using key

/-- Exact uniform occupied matter mode with chi zero. This is a classical
solution of the full native finite action, including all directed bonds,
not a physical vacuum model. Its phase charge is nonzero. -/
def uniformQ (t : ℝ) : E Site :=
  fun i => if i.1 = 0 ∧ i.2.2.1 = 0 then
    if i.2.2.2 = 0 then Real.cos t else Real.sin t else 0

/-- The velocity of the prepared uniform rotating unit-charge witness. -/
def uniformV (t : ℝ) : E Site :=
  fun i => if i.1 = 0 ∧ i.2.2.1 = 0 then
    if i.2.2.2 = 0 then -Real.sin t else Real.cos t else 0

/-- The acceleration of the same prepared uniform rotating state. -/
def uniformA (t : ℝ) : E Site := -uniformQ t

omit [Fintype Site] in
theorem uniform_position_deriv (t : ℝ) :
    HasDerivAt (uniformQ (Site := Site)) (uniformV t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  by_cases hi : i.1 = 0 ∧ i.2.2.1 = 0
  · by_cases hri : i.2.2.2 = 0
    · simpa [uniformQ, uniformV, hi, hri] using Real.hasDerivAt_cos t
    · simpa [uniformQ, uniformV, hi, hri] using Real.hasDerivAt_sin t
  · simpa [uniformQ, uniformV, hi] using hasDerivAt_const t (0 : ℝ)

omit [Fintype Site] in
theorem uniform_velocity_deriv (t : ℝ) :
    HasDerivAt (uniformV (Site := Site)) (uniformA t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  by_cases hi : i.1 = 0 ∧ i.2.2.1 = 0
  · by_cases hri : i.2.2.2 = 0
    · have hneg : HasDerivAt (fun x : ℝ => -Real.sin x) (-Real.cos t) t :=
        (Real.hasDerivAt_sin t).neg
      simpa [uniformA, uniformQ, uniformV, hi, hri] using hneg
    · simpa [uniformA, uniformQ, uniformV, hi, hri] using Real.hasDerivAt_cos t
  · simpa [uniformA, uniformQ, uniformV, hi] using hasDerivAt_const t (0 : ℝ)

omit [Fintype Site] in
private theorem uniform_chi (t : ℝ) (s : Site) :
    (asState (uniformQ t)).chi s = 0 := by
  funext j
  simp [asState, readComplex, uniformQ]

omit [Fintype Site] in
private theorem uniform_psi (t : ℝ) (s : Site) :
    (asState (uniformQ t)).psi s =
      ![(Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I, 0, 0] := by
  funext j
  fin_cases j <;> simp [asState, readComplex, uniformQ]

omit [Fintype Site] in
private theorem uniform_density [Finite Site] (t : ℝ) (s : Site) :
    density ((asState (uniformQ t)).psi s) = 1 := by
  let : Fintype Site := Fintype.ofFinite Site
  rw [uniform_psi]
  simp [density, Fin.sum_univ_three, Complex.normSq, Complex.mul_re, Complex.mul_im,
    -Complex.ofReal_cos, -Complex.ofReal_sin]
  nlinarith [Real.sin_sq_add_cos_sq t]

private theorem wedge_zero_left (u : C3) : wedge 0 u = 0 := by
  funext j
  fin_cases j <;> simp [wedge]

omit [Fintype Site] in
private theorem uniform_site_variation [Finite Site] (t : ℝ) (d : E Site) (i : Site) :
    substrateSitePotentialFirstVariation chi0 (asState (uniformQ t)) (asState d) i =
      c3RealPair ((asState (uniformQ t)).psi i) ((asState d).psi i) := by
  let : Fintype Site := Fintype.ofFinite Site
  have hz : density (0 : C3) = 0 := by simp [density]
  simp [substrateSitePotentialFirstVariation, uniform_chi, uniform_density,
    substrateRadialWellFirstVariation, c3RealPair, hz]

omit [Fintype Site] in
private theorem uniform_area_variation [Finite Site] (t : ℝ) (d : E Site) (e : Bond Site) :
    exteriorAreaBondFirstVariation chi0 (asState (uniformQ t)) (asState d) e = 0 := by
  let : Fintype Site := Fintype.ofFinite Site
  simp [exteriorAreaBondFirstVariation, bondAreaDifference, uniform_chi,
    wedge_zero_left, difference, c3RealPair]

omit [Fintype Site] in
private theorem uniform_spring_variation [Finite Site] (t : ℝ) (d : E Site) (e : Bond Site) :
    substrateChiSpringBondFirstVariation (asState (uniformQ t)) (asState d) e = 0 := by
  let : Fintype Site := Fintype.ofFinite Site
  simp [substrateChiSpringBondFirstVariation, chiBondDifference, uniform_chi,
    difference, c3RealPair]

private theorem uniform_full_variation (g : C19Lattice Site) (t : ℝ) (d : E Site) :
    substratePotentialFirstVariation chi0 (asState (uniformQ t))
      (asState d) (c19Bond g) = canonicalKineticMomentum 1 (asVelocity (uniformQ t))
        (asVelocity d) := by
  unfold substratePotentialFirstVariation
  simp_rw [uniform_site_variation, uniform_area_variation, uniform_spring_variation]
  simp [canonicalKineticMomentum, psiCanonicalMomentum, chiCanonicalMomentum,
    asVelocity, asState, readComplex, uniformQ, c3RealPair]

/-- Direct action check: the full first variation on the uniform state is
precisely the matter kinetic-coordinate pairing with the configuration.
Every bond term vanishes because chi is identically zero. -/
theorem uniform_force (g : C19Lattice Site) (t : ℝ) :
    nativeForceEquation g (uniformQ t) (uniformA t) := by
  intro d
  rw [uniform_full_variation, canonical_eq_dot]
  simp [uniformA, dot, neg_mul, Finset.sum_neg_distrib]

theorem uniform_phase_velocity (t : ℝ) :
    phaseCLM (uniformQ (Site := Site) t) = uniformV t := by
  funext i
  rcases i with ⟨b,s,j,r⟩
  fin_cases r <;> by_cases h : b = 0 ∧ j = 0 <;> simp [phaseRaw, uniformQ, uniformV, h]

/-- At t=0 a one-site homogeneous solution has unit native phase charge.
The explicit independent-charge witness avoids a zero-solution-only comparison. -/
theorem uniform_unit_charge_zero :
    nativeCharge (uniformQ (Site := Unit) 0) (uniformV 0) = 1 := by
  unfold nativeCharge
  rw [← phase_velocity, canonical_eq_dot, uniform_phase_velocity]
  norm_num [dot, uniformV, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]

theorem uniform_unit_charge (g : C19Lattice Unit) (t : ℝ) :
    nativeCharge (uniformQ (Site := Unit) t) (uniformV t) = 1 := by
  have hc := native_continuous_phase_charge_conserved g uniformQ uniformV uniformA
    isOpen_univ isPreconnected_univ
    (fun t _ => uniform_position_deriv t) (fun t _ => uniform_velocity_deriv t)
    (fun t _ => uniform_force g t) (t₀ := t) (t₁ := 0) (Set.mem_univ _) (Set.mem_univ _)
  exact hc.trans uniform_unit_charge_zero

end
end LeanNoether.TauCetiComparison
