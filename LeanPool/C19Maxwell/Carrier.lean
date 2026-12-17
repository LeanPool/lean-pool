/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMaxwellDerivation. -/
module

public import LeanPool.C19Maxwell.Dispersion

/-! Plane waves in the unchanged infinite-lattice action. Each site carries
the original two complex triples. Polarization is encoded at preparation. -/

@[expose] public section

namespace LeanEinstein.Wave
noncomputable section
open Filter Topology
open Stage1Native Stage1Native.SharedAction
open FlatClock (incident)
open LeanDirac (c19PhaseAngle c19TransportSymbol latticePhase)

/-- Two transverse amplitudes and a constant background at the native vacuum radius. -/
structure Mode (k : V) where
  /-- First transverse amplitude. -/
  u : V
  /-- Second transverse amplitude. -/
  v : V
  /-- Constant component orthogonal to both amplitudes. -/
  bias : V
  transverseU : inner3 k u = 0
  transverseV : inner3 k v = 0
  orthU : inner3 bias u = 0
  orthV : inner3 bias v = 0
  radius : inner3 bias bias + inner3 u u + inner3 v v = 361

variable {k : V} (m : Mode k)

/-- Face observation in a fixed real frame. -/
def profile (θ : ℝ) (j : Fin 3) : ℝ :=
  m.bias j + m.u j * Real.cos θ + m.v j * Real.sin θ

/-- Phase derivative of the real carrier. -/
def tangent (θ : ℝ) (j : Fin 3) : ℝ :=
  -(m.u j * Real.sin θ) + m.v j * Real.cos θ

/-- The two quadratures form a single complex field of constant density. -/
def carrier (θ : ℝ) (j : Fin 3) : ℂ :=
  ⟨profile m θ j, -tangent m θ j⟩

private theorem square (θ : ℝ) (j : Fin 3) :
    Complex.normSq (carrier m θ j) =
    (m.bias j)^2 + (m.u j)^2 + (m.v j)^2 +
    2 * m.bias j * m.u j * Real.cos θ + 2 * m.bias j * m.v j * Real.sin θ := by
  simp only [Complex.normSq_apply, carrier, profile, tangent]
  linear_combination ((m.u j)^2 + (m.v j)^2) * Real.sin_sq_add_cos_sq θ

theorem carrier_density (θ : ℝ) : density (carrier m θ) = 361 := by
  simp only [density, Fin.sum_univ_three, square]
  have a := m.orthU
  have b := m.orthV
  have c := m.radius
  unfold inner3 at a b c
  linear_combination c + 2 * Real.cos θ * a + 2 * Real.sin θ * b

/-- A vacuum launch on all lattice sites and layers, with refinement parameter e. -/
def history (e : ℝ) (n : ℕ) : State CubicSite :=
  ⟨fun _ => c3Zero, fun i =>
    carrier m (latticePhase (scale e k) i - n * phaseStep k e)⟩

private theorem pair (θ δ : ℝ) (j : Fin 3) :
    2*carrier m θ j - carrier m (θ+δ) j - carrier m (θ-δ) j =
    ((2*(1-Real.cos δ) : ℝ) : ℂ) * (carrier m θ j - (m.bias j : ℂ)) := by
  apply Complex.ext <;>
    simp [carrier, profile, tangent, Complex.mul_re, Complex.mul_im,
      -Complex.ofReal_cos, Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub] <;> ring

private def reverse : LeanDirac.C19Neighbor ≃ LeanDirac.C19Neighbor where
  toFun := LeanDirac.c19Reverse
  invFun := LeanDirac.c19Reverse
  left_inv := by intro d; fin_cases d <;> rfl
  right_inv := by intro d; fin_cases d <;> rfl

private theorem opposite (p : V) (d : LeanDirac.C19Neighbor) :
    c19PhaseAngle p (reverse d) = -c19PhaseAngle p d := by
  change c19PhaseAngle p (LeanDirac.c19Reverse d) = _
  simp [c19PhaseAngle, LeanDirac.c19_reverse_coord, Finset.sum_neg_distrib]

/-- Pair each neighbor with its reverse in the actual directed spring. -/
theorem spatial_balance (p : V) (t : ℝ) (i : CubicSite) (j : Fin 3) :
    2 * scalarC19Laplacian infiniteGeometry
      (fun l => carrier m (latticePhase p l - t) j) i =
    (c19TransportSymbol p : ℂ) * (carrier m (latticePhase p i - t) j - (m.bias j : ℂ)) := by
  let θ := latticePhase p i - t
  let f := fun d => (LeanDirac.c19Weight d : ℂ) *
    (carrier m θ j - carrier m (θ + c19PhaseAngle p d) j)
  have hf : scalarC19Laplacian infiniteGeometry
      (fun l => carrier m (latticePhase p l - t) j) i = ∑ d, f d := by
    apply Finset.sum_congr rfl
    intro d _
    change (LeanDirac.c19Weight d : ℂ) * (carrier m θ j -
      carrier m (latticePhase p (LeanDirac.infiniteC19Neighbor i d) - t) j) = _
    rw [LeanDirac.lattice_phase_neighbor, add_sub_right_comm]
  rw [hf, two_mul]
  conv_lhs => rhs; rw [← reverse.sum_comp f]
  rw [← Finset.sum_add_distrib, c19TransportSymbol, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  have hw : LeanDirac.c19Weight (reverse d) = LeanDirac.c19Weight d :=
    LeanDirac.c19_reverse_weight d
  unfold f
  rw [hw, opposite, LeanDirac.c19Character, LeanDirac.normSq_one_sub_exp_I, ← sub_eq_add_neg,
    Complex.ofReal_mul]
  change _ = _ * _ * (carrier m θ j - _)
  linear_combination (LeanDirac.c19Weight d : ℂ) * pair m θ (c19PhaseAngle p d) j

theorem recurrence (e : ℝ) (n : ℕ) (i : CubicSite) (j : Fin 3) :
    let q := history m e
    (q (n+2)).chi i j - 2*(q (n+1)).chi i j + (q n).chi i j =
    ((-(2*tick^2):ℝ):ℂ) * scalarC19Laplacian infiniteGeometry
      (fun l => (q (n+1)).chi l j) i := by
  let p := scale e k
  let w := phaseStep k e
  let t := ((n:ℝ)+1)*w
  let θ := latticePhase p i - t
  intro q
  dsimp only [q, history]
  push_cast
  rw [show latticePhase (scale e k) i - ((n:ℝ)+2)*phaseStep k e = θ-w by
        unfold θ t w p; ring,
      show latticePhase (scale e k) i - (n:ℝ)*phaseStep k e = θ+w by
        unfold θ t w p; ring]
  have z : ((2*(1-Real.cos w):ℝ):ℂ) = (tick:ℂ)^2 * c19TransportSymbol p := by
    rw [show 2*(1-Real.cos w) = tick^2*c19TransportSymbol p from phase_exact k e]
    push_cast; rfl
  have h := pair m θ w j
  rw [z] at h
  change carrier m (θ-w) j - 2*carrier m θ j + carrier m (θ+w) j = _
  linear_combination -h + (tick:ℂ)^2 * spatial_balance m p t i j

/-- A sufficient condition obtained from the full incident variation, including
both ends of every bond and independent tests in both fields. -/
theorem vacuum_euler (q : ℕ → State CubicSite) (h : ℝ)
    (emptyAt : ∀ n i, (q n).psi i = c3Zero)
    (denAt : ∀ n i, density ((q n).chi i) = 361)
    (bal : ∀ n i j, (q (n + 2)).chi i j - 2 * (q (n + 1)).chi i j + (q n).chi i j =
      ((-(2 * h ^ 2) : ℝ) : ℂ) * scalarC19Laplacian infiniteGeometry
        (fun l => (q (n + 1)).chi l j) i) :
    Stage1.FreelyEvolves h q := by
  intro n
  rw [← show incident 19 = Stage1.incidentPotential infiniteGeometry from
    funext fun s => funext fun i => funext fun p => funext fun c =>
      Stage1.incident_is_native s i p c]
  intro i u v
  let mid := q (n+1)
  have den : density (mid.chi i)=361 := denAt _ _
  have empty (l) : mid.psi l=c3Zero := emptyAt _ _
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
  · change HasDerivAt (fun t => incident 19 mid i
        (c3Line (mid.psi i) u t) (c3Line (mid.chi i) v t)) _ 0
    rw [empty]
    convert hd.fun_add well using 1 <;> norm_num [incident,FlatClock.well]
  · have sec : (fun j => (q (n+2)).chi i j-2*(q (n+1)).chi i j+(q n).chi i j) =
        c3ScaleReal (-(2*h^2))
          (fun j => scalarC19Laplacian infiniteGeometry (fun l => mid.chi l j) i) :=
      funext (bal n i)
    rw [sec,c3_real_pair_scale_left,spring_empty_force_pair]
    have zp : (fun j => (q (n+2)).psi i j-2*(q (n+1)).psi i j+(q n).psi i j)=c3Zero := by
      funext j; simp [emptyAt,c3Zero]
    rw [zp,c3_real_pair_zero_left]; ring

theorem native_wave (e : ℝ) : Stage1.FreelyEvolves tick (history m e) :=
  vacuum_euler _ _ (fun _ _ => rfl) (fun _ _ => carrier_density m _) (recurrence m e)

end
end LeanEinstein.Wave
