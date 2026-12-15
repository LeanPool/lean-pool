/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Model

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace A62U5.Deck
open Matrix UpperHalfPlane MeasureTheory Set Metric
open scoped MatrixGroups UpperHalfPlane ENNReal
noncomputable section
local instance : Fact (Even (Fintype.card (Fin 2))) := ⟨by decide⟩

/-- Invertible real two-by-two matrices. -/
abbrev RGL := GL (Fin 2) ℝ

/-- The orbit quotient of the upper half-plane by the host subgroup. -/
abbrev HostSurface (Γ : Subgroup PGL(2, ℝ)) := Quotient (MulAction.orbitRel Γ ℍ)

/-- Positive determinant sign is intrinsic on PGL; this hypothesis on the
*whole* group suffices for the five-mark case. Seven needs no sign premise. -/
def PositiveHost (Γ : Subgroup PGL(2, ℝ)) := ∀ g : Γ, ProjGenLinGroup.signDet g.val=1

private theorem quotient_difference (g : RGL) (z w : ℍ) :
    num g z / denom g z - num g w / denom g w =
      (g.det.val:ℂ)*((z:ℂ)-w)/(denom g z*denom g w) := by
  field_simp [denom_ne_zero]
  simp only [num,denom,GeneralLinearGroup.val_det_apply,Matrix.det_fin_two]
  push_cast
  ring

/-- Both holomorphic and antiholomorphic real projective transformations
preserve the hyperbolic metric, directly from the fractional linear action. -/
theorem isometry_GL (g : RGL) : Isometry ((g • ·) : ℍ → ℍ) := by
  apply Isometry.of_dist_eq
  intro z w
  apply Real.cosh_strictMonoOn.injOn (Set.mem_Ici.mpr dist_nonneg) (Set.mem_Ici.mpr dist_nonneg)
  simp only [cosh_dist,Complex.dist_eq,coe_smul,←map_sub,norm_σ,quotient_difference,
    norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,im_smul_eq_div_normSq,
    Complex.normSq_eq_norm_sq]
  field_simp [abs_ne_zero.mpr g.det.ne_zero,denom_ne_zero,z.im_ne_zero,w.im_ne_zero]
  rw [mul_div_cancel_left₀ _ (abs_ne_zero.mpr g.det.ne_zero)]

/-- Derive a normalized GL realization of *each* PGL label; no need to lift the
entire group into GL as a homomorphism (and no freely chosen new labels). -/
theorem exists_normalized (p : PGL(2,ℝ)) :
    ∃ g : RGL, |g.det.val|=1 ∧ ProjGenLinGroup.mk g = p := by
  obtain ⟨G,rfl⟩ := ProjGenLinGroup.mk_surjective p
  let r := Real.sqrt |G.det.val|
  have hr : 0<r := Real.sqrt_pos.mpr (abs_pos.mpr G.det.ne_zero)
  have hr2 : r^2=|G.det.val| := Real.sq_sqrt (abs_nonneg _)
  let u : ℝˣ := Units.mk0 r⁻¹ (inv_ne_zero hr.ne')
  refine ⟨GeneralLinearGroup.scalar (Fin 2) u * G,?_,by simp⟩
  rw [map_mul,Units.val_mul,GeneralLinearGroup.det_scalar,Fintype.card_fin,Units.val_pow_eq_pow_val,
    abs_mul,abs_of_nonneg (sq_nonneg _)]
  change (r⁻¹)^2 * |G.det.val|=1
  rw [←hr2,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]

theorem subgroup_dist (Γ : Subgroup PGL(2, ℝ)) (g : Γ) (u v : ℍ) :
    dist (g • u) (g • v) = dist u v := by
  obtain ⟨A,_,hA⟩ := exists_normalized g.val
  change dist (g.val • u) (g.val • v)=_
  rw [←hA,pglMk_smul,pglMk_smul]
  exact (isometry_GL A).dist_eq u v

theorem surfaceCont (Γ : Subgroup PGL(2, ℝ)) : ContinuousConstSMul Γ ℍ :=
  ⟨fun g => (Isometry.of_dist_eq (subgroup_dist Γ g)).continuous⟩
attribute [local instance] surfaceCont

private theorem orbit_closed (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] (u : ℍ) :
    IsClosed (MulAction.orbit Γ u) := by
  let q := Quotient.mk (MulAction.orbitRel Γ ℍ)
  have H : MulAction.orbit Γ u=q ⁻¹' {q u} := by
    ext x
    exact (MulAction.orbitRel_apply.symm.trans Quotient.eq.symm)
  rw [H]; exact isClosed_singleton.preimage continuous_quotient_mk'

theorem nearest_orbit (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] (u v : ℍ) :
    ∃ g : Γ, infDist u (MulAction.orbit Γ v)=dist u (g • v) := by
  obtain ⟨y,hy,H⟩ := (orbit_closed Γ v).exists_infDist_eq_dist ⟨v,MulAction.mem_orbit_self v⟩ u
  obtain ⟨g,rfl⟩ := MulAction.mem_orbit_iff.mp hy
  exact ⟨g,H⟩

private theorem infDist_shift (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] (u v : ℍ) (a
  b : Γ) :
    infDist (a • u) (MulAction.orbit Γ (b • v))=infDist u (MulAction.orbit Γ v) := by
  have one (x y : ℍ) (k m : Γ) :
      infDist (k • x) (MulAction.orbit Γ (m • y)) ≤ infDist x (MulAction.orbit Γ y) := by
    obtain ⟨t,H⟩ := nearest_orbit Γ x y
    rw [H,←subgroup_dist Γ k x (t • y)]
    apply infDist_le_dist_of_mem
    exact MulAction.mem_orbit_iff.mpr ⟨k*t*m⁻¹,by simp [mul_smul]⟩
  exact le_antisymm (one u v a b) (by simpa using one (a • u) (b • v) a⁻¹ b⁻¹)

/-- The usual closed-quotient distance min_γ d(u,γv), defined on the
actual orbit quotient, independent of both representatives. -/
def orbitDistance (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ]
    (p q : HostSurface Γ) : ℝ :=
  Quotient.liftOn₂ p q (fun u v => infDist u (MulAction.orbit Γ v)) (by
    intro u v x y hu hv
    obtain ⟨a,rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hu)
    obtain ⟨b,rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hv)
    exact infDist_shift Γ _ _ _ _)

/-- The assertion that every pair of quotient points is at orbit distance at most `D`. -/
def DiamLe (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] (D : ℝ) :=
  ∀ p q : HostSurface Γ, orbitDistance Γ p q ≤ D

/-- Four real port coordinates with positive imaginary parts. -/
abbrev chartSet : Set (Fin 4 → ℝ) := {x | 0<x 1 ∧ 0<x 3}
/-- The subtype of valid coordinates of an ordered pair of upper-half-plane ports. -/
abbrev Chart := chartSet

/-- Recover the first upper-half-plane port from its chart coordinates. -/
def leftPort (x : Chart) : ℍ := ⟨⟨x.val 0,x.val 1⟩,x.property.1⟩
/-- Recover the second upper-half-plane port from its chart coordinates. -/
def rightPort (x : Chart) : ℍ := ⟨⟨x.val 2,x.val 3⟩,x.property.2⟩

/-- Project both chart ports to their orbits on the host surface. -/
def quotientPorts (Γ : Subgroup PGL(2, ℝ)) (x : Chart) : HostSurface Γ × HostSurface Γ :=
  (Quotient.mk _ (leftPort x), Quotient.mk _ (rightPort x))

/-- Lebesgue measure pulled back along the chart inclusion. -/
def chartLeb : Measure Chart := volume.comap ((↑) : Chart → Fin 4 → ℝ)

/-- The Borel measurable structure on the host quotient. -/
@[instance_reducible] def surfaceMS (Γ : Subgroup PGL(2, ℝ)) : MeasurableSpace (HostSurface Γ) :=
  borel _
attribute [local instance] surfaceMS

theorem surfaceBS (Γ : Subgroup PGL(2, ℝ)) : BorelSpace (HostSurface Γ) := ⟨rfl⟩

/-- The diameter-based step bound for the oriented or general chain. -/
def stepCost (o : Bool) (D : ℝ) := if o then 2*D else 4*D
/-- The width bound for fitting the required chain inside the observation window. -/
def gateWidth (o : Bool) (L : ℕ) (D : ℝ) := 2*D+((L:ℝ)+2)*stepCost o D

end
end A62U5.Deck
