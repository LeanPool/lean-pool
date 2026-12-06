/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.Stage2.PopulatedFamily

/-! # Corkscrew -/

@[expose] public section

namespace LeanEinstein.Corkscrew
noncomputable section
open Stage1Native Stage1Native.SharedAction BigOperators Filter Topology
open scoped Stage2
open Stage2 (Site)
open FlatClock (incident)

/-- Components perpendicular to z turn through the four lateral face normals as
the phase advances. The third component keeps the full χ magnitude at 19. -/
def field (a s b θ : ℝ) : C3 :=
  ![((a*Real.cos θ : ℝ):ℂ), ((s*a*Real.sin θ : ℝ):ℂ), (b:ℂ)]

/-- Native circular-wave history with vanishing Ψ and axial phase varying in space and time. -/
def history (a s b k ω : ℝ) (n : ℕ) : State Site :=
  ⟨fun _ => c3Zero, fun i => field a s b (k*(i 2:ℝ)-n*ω)⟩

theorem fixed_density (a s b θ : ℝ) (hand : s ^ 2 = 1) (radius : a ^ 2 + b ^ 2 = 361) :
    density (field a s b θ)=361 := by
  simp [field,density,Fin.sum_univ_three,Complex.normSq_ofReal,-Complex.ofReal_cos,
    -Complex.ofReal_sin]
  linear_combination a^2*(Real.sin_sq_add_cos_sq θ) + a^2*(Real.sin θ)^2*hand + radius

/-- Exact sum over the eighteen directed C19 neighbors, for arbitrary layer data. -/
private theorem axial (f : ℤ → ℂ) (i : Site) :
    scalarC19Laplacian infiniteGeometry (fun j => f (j 2)) i =
      6*(2*f (i 2)-f (i 2+1)-f (i 2-1)) := by
  norm_num [scalarC19Laplacian,infiniteGeometry,Fin.sum_univ_succ,c19Weight,c19Coord,sub_eq_add_neg]
  ring

private theorem even_difference (a s b θ δ : ℝ) (j : Fin 3) :
    field a s b (θ+δ) j-2*field a s b θ j+field a s b (θ-δ) j =
      ((2*(Real.cos δ-1):ℝ):ℂ)*field a s 0 θ j := by
  fin_cases j <;> simp [field,Real.cos_add,Real.cos_sub,Real.sin_add,Real.sin_sub]
    <;> ring

/-- Derive the time recurrence for every component from the spatial C19 symbol. -/
theorem native_balance (a s b k ω h : ℝ) (disp : 1 - Real.cos ω = 12 * h ^ 2 * (1 - Real.cos k))
    (n : ℕ) (i : Site) (j : Fin 3) :
    let q := history a s b k ω
    (q (n+2)).chi i j-2*(q (n+1)).chi i j+(q n).chi i j =
    ((-(2*h^2):ℝ):ℂ)*scalarC19Laplacian infiniteGeometry (fun l => (q (n+1)).chi l j) i := by
  intro q
  let θ := k*(i 2:ℝ)-((n:ℝ)+1)*ω
  change field a s b _ j-2*field a s b _ j+field a s b _ j =
    _*scalarC19Laplacian infiniteGeometry (fun l => field a s b (k*(l 2:ℝ)-((n+1:ℕ):ℝ)*ω) j) i
  rw [axial (fun z => field a s b (k*(z:ℝ)-((n+1:ℕ):ℝ)*ω) j)]
  push_cast
  rw [show k*(i 2:ℝ)-((n:ℝ)+2)*ω=θ-ω by dsimp [θ];ring,
    show k*(i 2:ℝ)-(n:ℝ)*ω=θ+ω by dsimp [θ];ring,
    show k*((i 2:ℝ)+1)-((n:ℝ)+1)*ω=θ+k by dsimp [θ];ring,
    show k*((i 2:ℝ)-1)-((n:ℝ)+1)*ω=θ-k by dsimp [θ];ring]
  change field a s b (θ-ω) j-2*field a s b θ j+field a s b (θ+ω) j = _
  have coeff : (2*(Real.cos ω-1):ℝ) = 12*h^2*(2*(Real.cos k-1)) := by linarith
  have c : ((2*(Real.cos ω-1):ℝ):ℂ) = 12*(h:ℂ)^2*((2*(Real.cos k-1):ℝ):ℂ) := by
    exact_mod_cast coeff
  linear_combination (even_difference a s b θ ω j) -
    (12*(h:ℂ)^2)*(even_difference a s b θ k j) + field a s 0 θ j*c

/-- Full Euler test against independent complex Ψ and χ variations at every site and layer. -/
theorem free_wave (a s b k ω h : ℝ) (hand : s ^ 2 = 1) (radius : a ^ 2 + b ^ 2 = 361)
    (disp : 1 - Real.cos ω = 12 * h ^ 2 * (1 - Real.cos k)) (n : ℕ) :
    let q := history a s b k ω
    EulerStepForSitePotential (Stage1.incidentPotential infiniteGeometry) 1 h (q n) (q (n+1)) (q
      (n+2)) := by
  intro q
  rw [← show incident 19 = Stage1.incidentPotential infiniteGeometry from funext fun s => funext
    fun i => funext fun p => funext fun c => Stage1.incident_is_native s i p c]
  intro i u v
  let mid := q (n+1)
  have den : density (mid.chi i)=361 := fixed_density _ _ _ _ hand radius
  have empty (l) : mid.psi l=c3Zero := rfl
  have wedge0 (l) : wedge (mid.chi l) (mid.psi l)=c3Zero := by
    rw [empty]; funext j; fin_cases j <;> simp [wedge,c3Zero]
  have hd := v37_site_slope 19 mid i u v
  dsimp only at hd
  simp only [wedge0,scalarC19Laplacian,sub_self,mul_zero,Finset.sum_const_zero] at hd
  have wz (x : C3) : c3RealPair (fun _ => 0) x = 0 := by simp [c3RealPair]
  have zz : density c3Zero=0 := by simp [density,c3Zero]
  simp only [wz,empty,zz,c3_real_pair_zero_left,mul_zero,zero_mul,add_zero,zero_add] at hd
  have well := (((density_line_hasDerivAt (mid.chi i) v).sub_const (19^2)).pow 6).div_const (4*19^8)
  have line : c3Line (mid.chi i) v 0=mid.chi i := by funext j; simp [c3Line,c3Add,c3ScaleReal]
  rw [line,den] at well
  norm_num at well
  refine ⟨chiSpatialIncidentVariation infiniteGeometry mid.chi i v,?_,?_⟩
  · change HasDerivAt (fun t => incident 19 mid i (c3Line (mid.psi i) u t) (c3Line (mid.chi i) v
      t)) _ 0
    rw [empty]
    convert hd.fun_add well using 1 <;> norm_num [incident,FlatClock.well]
  · have sec : (fun j => (q (n+2)).chi i j-2*(q (n+1)).chi i j+(q n).chi i j) =
        c3ScaleReal (-(2*h^2)) (fun j => scalarC19Laplacian infiniteGeometry (fun l => mid.chi l
          j) i) :=
      funext (native_balance a s b k ω h disp n i)
    rw [sec,c3_real_pair_scale_left,spring_empty_force_pair]
    have zp : (fun j => (q (n+2)).psi i j-2*(q (n+1)).psi i j+(q n).psi i j)=c3Zero := by
      funext j; simp [q,history,c3Zero]
    rw [zp,c3_real_pair_zero_left]; ring

/-- At the source timestep 1/19 every axial wavenumber has a real phase
advance fixed by the action, including a quarter turn per spatial layer. -/
theorem source_step_dispersion (k : ℝ) :
    1-Real.cos (Real.arccos (1-12*(1/19:ℝ)^2*(1-Real.cos k))) =
      12*(1/19:ℝ)^2*(1-Real.cos k) := by
  rw [Real.cos_arccos (by linarith [Real.neg_one_le_cos k]) (by linarith [Real.cos_le_one k])]
  ring

/-- Assign the two real transverse χ components to the corresponding outgoing
x and y faces. This readout tests an aligned internal/spatial frame.
It supplies no force. All faces within a z layer have the same amplitudes. -/
def face (a s b k ω : ℝ) (j : Fin 3) (n : ℕ) (z : ℤ) :=
  field a s b (k*(z:ℝ)-n*ω) j

/-- Forward time difference of a face amplitude divided by the timestep. -/
def electric (A : ℕ → ℤ → ℂ) (h : ℝ) (n : ℕ) (z : ℤ) := (A (n+1) z-A n z)/(h:ℂ)
/-- Forward axial difference of a face amplitude at fixed time. -/
def circulation (A : ℕ → ℤ → ℂ) (n : ℕ) (z : ℤ) := A n (z+1)-A n z

/-- Signed differences for an axial transverse Fourier mode. Up to the common
choice of electric sign and face orientation, these are the two staggered
curl updates. Both differences are computed from the freely evolving state. -/
theorem face_pair_update (a s b k ω h : ℝ) (hh : h ≠ 0)
    (disp : 1 - Real.cos ω = 12 * h ^ 2 * (1 - Real.cos k)) (j : Fin 3) (n : ℕ) (z : ℤ) :
    let A := face a s b k ω j
    circulation A (n+1) z-circulation A n z =
      (h:ℂ)*(electric A h n (z+1)-electric A h n z) ∧
    electric A h (n+1) z-electric A h n z =
      (12*(h:ℂ))*(circulation A (n+1) z-circulation A (n+1) (z-1)) := by
  intro A
  have hC : (h:ℂ)≠0 := by exact_mod_cast hh
  have bal := native_balance a s b k ω h disp n (fun _ => z) j
  change A (n+2) z-2*A (n+1) z+A n z =
    _*scalarC19Laplacian infiniteGeometry (fun i => A (n+1) (i 2)) (fun _ => z) at bal
  rw [axial] at bal
  push_cast at bal
  constructor
  · unfold circulation electric; field_simp; ring
  · unfold electric circulation
    rw [sub_add_cancel]
    field_simp [hC]
    linear_combination bal

/-- A quarter spatial turn gives a nonzero face circulation in vacuum. -/
theorem quarter_turn_face (a s b ω : ℝ) :
    circulation (face a s b (Real.pi/2) ω 0) 0 0 = -(a:ℂ) ∧
    circulation (face a s b (Real.pi/2) ω 1) 0 0 = ((s*a:ℝ):ℂ) := by
  simp [circulation,face,field, -Complex.ofReal_cos,-Complex.ofReal_sin]

/-- A fully specified quarter-turn specimen with either handedness, for all times. -/
theorem four_face_free (right : Bool) (n : ℕ) :
    let k := Real.pi/2
    let h : ℝ := 1/19
    let q := history 1 (if right then 1 else -1) (Real.sqrt 360) k
      (Real.arccos (1-12*h^2*(1-Real.cos k)))
    EulerStepForSitePotential (Stage1.incidentPotential infiniteGeometry) 1 h (q n) (q (n+1)) (q
      (n+2)) := by
  apply free_wave
  · cases right <;> norm_num
  · rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤360)]; norm_num
  · exact source_step_dispersion _

end
end LeanEinstein.Corkscrew
