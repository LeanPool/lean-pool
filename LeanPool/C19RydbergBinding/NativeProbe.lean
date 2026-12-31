/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19FieldSectors.Stage2.MeasuredBalance
public import LeanPool.C19Core.Extensions.InfiniteDynamics

/-! # Exact transverse variation of the two-field update -/

@[expose] public section

namespace Rydberg.Native

open Stage1Native Stage1Native.SharedAction LeanEinstein.Stage1.InfiniteDynamics
open scoped ComplexConjugate Topology
open Filter
noncomputable section

/-- Scalar complex profiles on the infinite cubic lattice. -/
abbrev Profile := CubicSite → ℂ

/-- Embed one axial component and one transverse component in a complex triplet. -/
def plane (axial transverse : ℂ) : C3 := ![transverse, 0, axial]

/-- Embed two axial and two transverse profiles into the native state. -/
def pair (p c u v : Profile) : Field :=
  ⟨fun x => plane (p x) (u x), fun x => plane (c x) (v x)⟩

/-- The scalar C19 operator associated with the infinite cubic geometry. -/
abbrev stencil := scalarC19Laplacian infiniteGeometry

/-- First variation of the bond-generating exterior product in the transverse direction. -/
def area (p c u v : Profile) : Profile := fun i => c i * u i - p i * v i

/-- Exact transverse matter stiffness on an axial background. -/
def matter (p c u v : Profile) (i : CubicSite) : ℂ :=
  ((Complex.normSq (p i) + Complex.normSq (c i) : ℝ) : ℂ) * u i +
    (2 / 361) * conj (c i) * stencil (area p c u v) i

/-- Exact transverse regulator stiffness, including the full native spring. -/
def restoring (p c u v : Profile) (i : CubicSite) : ℂ :=
  ((Complex.normSq (p i) + 3 * (Complex.normSq (c i) - 361) ^ 5 / 19 ^ 8 : ℝ) : ℂ) * v i +
    2 * stencil v i - (2 / 361) * conj (p i) * stencil (area p c u v) i

private theorem plane_density (a b : ℂ) :
    density (plane a b) = Complex.normSq a + Complex.normSq b := by
  simp [density, Fin.sum_univ_three, plane, add_comm]

private theorem stencil_scale (t : ℂ) (f : Profile) (x : CubicSite) :
    stencil (fun i => t * f i) x = t * stencil f x := by
  simp only [scalarC19Laplacian, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem planeArea (p c u v : Profile) (t : ℝ) (x : CubicSite) :
    areaLap (pair p c (fun i => (t : ℂ) * u i) (fun i => (t : ℂ) * v i)) x 1 =
      -(t : ℂ) * stencil (area p c u v) x := by
  change stencil (fun i => wedge (plane (c i) ((t : ℂ) * v i))
    (plane (p i) ((t : ℂ) * u i)) 1) x = _
  have e : (fun i => wedge (plane (c i) ((t : ℂ) * v i)) (plane (p i) ((t : ℂ) * u i)) 1) =
      fun i => -(t : ℂ) * area p c u v i := by
    funext i
    simp [wedge, plane, area]
    ring
  rw [e, stencil_scale]

private def rho (f z : Profile) (x : CubicSite) (t : ℝ) : ℝ :=
  Complex.normSq (f x) + t ^ 2 * Complex.normSq (z x)

private theorem plane_density_scale (f z : Profile) (x : CubicSite) (t : ℝ) :
    density (plane (f x) ((t : ℂ) * z x)) = rho f z x t := by
  rw [plane_density, Complex.normSq_mul, Complex.normSq_ofReal]
  simp [rho, pow_two]

private theorem factor_matter (p c u v : Profile) (x : CubicSite) (t : ℝ) :
    gradP (pair p c (fun i => (t : ℂ) * u i) (fun i => (t : ℂ) * v i)) x 0 =
      (t : ℂ) * (((rho p u x t + rho c v x t : ℝ) : ℂ) * u x +
        (2 / 361) * conj (c x) * stencil (area p c u v) x) := by
  let q := pair p c (fun i => (t : ℂ) * u i) (fun i => (t : ℂ) * v i)
  change gradP q x 0 = _
  have a : q.psi x = plane (p x) ((t : ℂ) * u x) := rfl
  have b : q.chi x = plane (c x) ((t : ℂ) * v x) := rfl
  have z : areaLap q x 1 = -(t : ℂ) * stencil (area p c u v) x := planeArea p c u v t x
  unfold gradP matterGradient
  rw [a, b, plane_density_scale, plane_density_scale]
  simp [LeanDirac.c3Add, LeanDirac.c3ScaleReal, adj, plane, z]
  ring

private theorem factor_restoring (p c u v : Profile) (x : CubicSite) (t : ℝ) :
    gradC (pair p c (fun i => (t : ℂ) * u i) (fun i => (t : ℂ) * v i)) x 0 =
      (t : ℂ) * (((rho p u x t + 3 * (rho c v x t - 361) ^ 5 / 19 ^ 8 : ℝ) : ℂ) * v x +
        2 * stencil v x - (2 / 361) * conj (p x) * stencil (area p c u v) x) := by
  let q := pair p c (fun i => (t : ℂ) * u i) (fun i => (t : ℂ) * v i)
  change gradC q x 0 = _
  have a : q.psi x = plane (p x) ((t : ℂ) * u x) := rfl
  have b : q.chi x = plane (c x) ((t : ℂ) * v x) := rfl
  have z : areaLap q x 1 = -(t : ℂ) * stencil (area p c u v) x := planeArea p c u v t x
  have l : lap q.chi x 0 = (t : ℂ) * stencil v x := stencil_scale t v x
  unfold gradC regulatorGradient
  rw [a, b, plane_density_scale, plane_density_scale]
  simp [LeanDirac.c3Add, LeanDirac.c3ScaleReal, adj, plane, z, l]
  ring

/-- The two transverse gradients are extracted from the same exact native
step. The area load contains the perturbations of both fields. -/
theorem transverse_gradient_derivatives (p c u v : Profile) (x : CubicSite) :
    HasDerivAt (fun t : ℝ => gradP (pair p c (fun i => (t : ℂ) * u i)
      (fun i => (t : ℂ) * v i)) x 0) (matter p c u v x) 0 ∧
    HasDerivAt (fun t : ℝ => gradC (pair p c (fun i => (t : ℂ) * u i)
      (fun i => (t : ℂ) * v i)) x 0) (restoring p c u v x) 0 := by
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    exact Complex.ofRealCLM.hasDerivAt
  constructor
  · simp_rw [factor_matter]
    let f (t : ℝ) : ℂ := ((rho p u x t + rho c v x t : ℝ) : ℂ) * u x +
      (2 / 361) * conj (c x) * stencil (area p c u v) x
    have hf : DifferentiableAt ℝ f 0 := by unfold f rho; fun_prop
    change HasDerivAt ((fun t : ℝ => (t : ℂ)) * f) (matter p c u v x) 0
    simpa [f, rho, matter, add_comm] using ht.mul hf.hasDerivAt
  · simp_rw [factor_restoring]
    let f (t : ℝ) : ℂ := ((rho p u x t + 3 * (rho c v x t - 361) ^ 5 / 19 ^ 8 : ℝ) : ℂ) * v x +
      2 * stencil v x - (2 / 361) * conj (p x) * stencil (area p c u v) x
    have hf : DifferentiableAt ℝ f 0 := by unfold f rho; fun_prop
    change HasDerivAt ((fun t : ℝ => (t : ℂ)) * f) (restoring p c u v x) 0
    simpa [f, rho, restoring] using ht.mul hf.hasDerivAt

/-- Both tangent rows come from one synchronous update with the same
old and current background layers. -/
theorem transverse_native_step (h : ℝ) (p₀ c₀ p c u₀ v₀ u v : Profile) (x : CubicSite) :
    let old t := pair p₀ c₀ (fun i => (t : ℂ) * u₀ i) (fun i => (t : ℂ) * v₀ i)
    let now t := pair p c (fun i => (t : ℂ) * u i) (fun i => (t : ℂ) * v i)
    HasDerivAt (fun t : ℝ => (next h (old t) (now t)).psi x 0)
      (2 * u x - u₀ x - (h : ℂ) ^ 2 * matter p c u v x) 0 ∧
    HasDerivAt (fun t : ℝ => (next h (old t) (now t)).chi x 0)
      (2 * v x - v₀ x - (h : ℂ) ^ 2 * restoring p c u v x) 0 := by
  dsimp only
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  obtain ⟨hp, hc⟩ := transverse_gradient_derivatives p c u v x
  have lin (z : ℂ) : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z 0 := by
    simpa only [one_mul] using ht.mul_const z
  constructor
  · convert (((lin (u x)).const_mul 2).sub (lin (u₀ x))).sub (hp.const_mul ((h : ℂ) ^ 2)) using 1
    rfl
  · convert (((lin (v x)).const_mul 2).sub (lin (v₀ x))).sub (hc.const_mul ((h : ℂ) ^ 2)) using 1
    rfl

theorem held_clock_requires_harmonic_area (p c u : Profile) (i : CubicSite)
    (hp : p i ≠ 0) (h : restoring p c u (fun _ => 0) i = 0) :
    stencil (fun x => c x * u x) i = 0 := by
  have z : stencil (fun _ => (0 : ℂ)) i = 0 := by simp [scalarC19Laplacian]
  simp only [restoring, mul_zero, z, add_zero, zero_sub, neg_eq_zero] at h
  have hp' : conj (p i) ≠ 0 := by
    simpa only [map_ne_zero] using hp
  have hA : area p c u (fun _ => 0) = fun x => c x * u x := by
    funext x
    simp [area]
  rw [← hA]
  exact ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hp'))

theorem point_source_background :
    ∀ᶠ s : ℝ in 𝓝 0, LeanEinstein.Stage1.FreelyEvolves (1 / 19)
      (LeanEinstein.Stage2.history s) ∧
      ∀ n i, (LeanEinstein.Stage2.history s n).psi i 2 ≠ 0 := by
  filter_upwards [LeanEinstein.Stage2.point_histories] with s hs
  refine ⟨hs.1, fun n i hz => ?_⟩
  have hd := (hs.2 n).1 i
  have zz : (LeanEinstein.Stage2.history s n).psi i = c3Zero := by
    funext j
    fin_cases j
    · simp [LeanEinstein.Stage2.history, LeanEinstein.Stage2.bodyHistory,
        LeanEinstein.V37WeakSourceBalance.rotatingLayers, haloDirection, basis,
        c3ScaleComplex, LeanDirac.c3Zero]
    · simp [LeanEinstein.Stage2.history, LeanEinstein.Stage2.bodyHistory,
        LeanEinstein.V37WeakSourceBalance.rotatingLayers, haloDirection, basis,
        c3ScaleComplex, LeanDirac.c3Zero]
    · exact hz
  simp [zz, density, LeanDirac.c3Zero] at hd

theorem stencil_eigen_profile (f : Profile) (symbol : ℂ) (hf : ∀ i, stencil f i = symbol * f i)
    (p c u v : ℂ) (i : CubicSite) :
    stencil (area (fun _ => p) (fun _ => c) (fun x => u * f x) (fun x => v * f x)) i =
      (c * u - p * v) * symbol * f i := by
  have he : area (fun _ => p) (fun _ => c) (fun x => u * f x) (fun x => v * f x) =
      fun x => (c * u - p * v) * f x := by
    funext x
    simp only [area]
    ring
  rw [he, stencil_scale, hf]
  ring

/-- At a homogeneous occupied slice, keeping both transverse fields
gives an exact kinetic block, with off-diagonal entries of the same
stencil order as the diagonal entries. -/
theorem homogeneous_area_block (p c : ℝ) (u v symbol : ℂ) (f : Profile)
    (hf : ∀ i, stencil f i = symbol * f i) (i : CubicSite) :
    let P : Profile := fun _ => p
    let C : Profile := fun _ => c
    let U : Profile := fun x => u * f x
    let V : Profile := fun x => v * f x
    matter P C U V i =
      (((p ^ 2 + c ^ 2 : ℝ) : ℂ) * u + (2 / 361) * c * symbol * (c * u - p * v)) * f i ∧
    restoring P C U V i =
      ((((p ^ 2 + 3 * (c ^ 2 - 361) ^ 5 / 19 ^ 8 : ℝ) : ℂ) + 2 * symbol) * v -
        (2 / 361) * p * symbol * (c * u - p * v)) * f i := by
  dsimp only
  have hA := stencil_eigen_profile f symbol hf (p : ℂ) (c : ℂ) u v i
  have hV : stencil (fun x => v * f x) i = v * (symbol * f i) := by rw [stencil_scale, hf]
  constructor
  · simp only [matter, hA, Complex.normSq_ofReal, Complex.conj_ofReal]
    push_cast
    ring
  · simp only [restoring, hA, hV, Complex.normSq_ofReal, Complex.conj_ofReal]
    push_cast
    ring

/-- In the co-rotating exterior test, a finite scaled clock detuning
cannot suppress the transverse χ response as the stencil symbol goes
to zero. The mixed term has the same long-wave order as the spring. -/
theorem long_wave_feedback_survives (a b : ℂ) (ha : a ≠ 0)
    (d v : ℕ → ℂ) (hd : Tendsto d atTop (𝓝 b))
    (balance : ∀ᶠ n in atTop, d n * v n = a) :
    ¬ Tendsto v atTop (𝓝 0) := by
  intro hv
  have hzero : Tendsto (fun n => d n * v n) atTop (𝓝 0) := by
    simpa using hd.mul hv
  have hnonzero : Tendsto (fun n => d n * v n) atTop (𝓝 a) :=
    tendsto_const_nhds.congr' (balance.mono fun _ hn => hn.symm)
  exact ha (tendsto_nhds_unique hnonzero hzero)

end
end Rydberg.Native
