/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMaxwellDerivation. -/
module

public import LeanPool.C19Maxwell.Response
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery

public import LeanPool.C19Maxwell.Vacuum
public import LeanPool.C19Maxwell.Sampling

/-! Packet transport and summable vacuum fields with controlled sampled differences. -/

@[expose] public section

namespace MaxwellPackets
noncomputable section
open LeanEinstein LeanEinstein.Wave Filter Topology
open Stage1Native Stage1Native.SharedAction

variable {I : Type} [Fintype I] {k : I → V} (m : (r : I) → Mode (k r)) (a : I → ℝ)

/-- Add amplitudes in the original state before measuring either field. -/
def total (e : ℝ) (n : ℕ) : State CubicSite :=
  ⟨fun _ => c3Zero, fun i j => ∑ r, (a r : ℂ) * (history (m r) e n).chi i j⟩

theorem packetStep (e : ℝ) (n : ℕ) (i : CubicSite) (j : Fin 3) :
    (total m a e (n + 2)).chi i j - 2 * (total m a e (n + 1)).chi i j + (total m a e n).chi i j =
    ((-(2 * tick ^ 2) : ℝ) : ℂ) * scalarC19Laplacian infiniteGeometry
      (fun l => (total m a e (n + 1)).chi l j) i := by
  simp only [total, scalarC19Laplacian, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h := congrArg (fun z : ℂ => (a r : ℂ) * z) (recurrence (m r) e n i j)
  dsimp only [scalarC19Laplacian] at h
  simp only [Finset.mul_sum] at h
  refine Eq.trans ?_ (h.trans ?_)
  · ring
  exact Finset.sum_congr rfl fun d _ => by ring

theorem native (e : ℝ) (hd : ∀ n i, density ((total m a e n).chi i) = 361) :
    Stage1.FreelyEvolves tick (total m a e) := by
  exact vacuum_euler _ _ (fun _ _ => rfl) hd (packetStep m a e)

/-- Finite superposition of phase profiles at a spacetime point. -/
def field (f : I → ℝ → V) (x : V) (t : ℝ) : V :=
  fun j => ∑ r, a r * f r (phase (k r) x t) j

/-- Electric field of the finite mode family. -/
def electricAt := field (k := k) a (fun r => electric (m r))

/-- Magnetic field of the finite mode family. -/
def magneticAt := field (k := k) a (fun r => magnetic (m r))

/-- Negative time difference of the real chi sample at the resolved scale. -/
def measuredE (e : ℝ) (n : ℕ) (i : CubicSite) (j : Fin 3) :=
  -(((total m a e (n+1)).chi i j).re - ((total m a e n).chi i j).re) / (e*tick)

/-- Forward spatial difference of a real chi component on the selected face. -/
def measuredFace (e : ℝ) (n : ℕ) (i : CubicSite) (b j : Fin 3) :=
  (((total m a e n).chi (Stage2.CorkscrewMaxwell.shift i b 1) j).re -
    ((total m a e n).chi i j).re) / e

theorem readout {x : V} {t : ℝ} (s : Samples x t) (j : Fin 3) :
    Tendsto (fun l => measuredE m a (s.e l) (s.layer l) (s.site l) j)
      atTop (𝓝 (electricAt m a x t j)) ∧
    Tendsto (fun l => spin (measuredFace m a (s.e l) (s.layer l) (s.site l)) j)
      atTop (𝓝 (magneticAt m a x t j)) := by
  constructor
  · apply (tendsto_finsetSum Finset.univ (fun r _ =>
      (sampled_electric s (m r) j).const_mul (a r))).congr'
    refine Eventually.of_forall fun l => ?_
    simp only [measuredE, total, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by unfold timeSignal; ring
  · apply (tendsto_finsetSum Finset.univ (fun r _ =>
      (sampled_magnetic s (m r) j).const_mul (a r))).congr'
    refine Eventually.of_forall fun l => ?_
    fin_cases j <;>
      simp only [spin, antisymmetricComponents, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
        measuredFace, total, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, ← Finset.sum_sub_distrib, Finset.sum_div] <;>
      exact Finset.sum_congr rfl fun r _ => by unfold spatialSignal; ring

/-- Derivatives on physical coordinate lines, taken after summing the modes. -/
def grad (F : V → ℝ → V) (x : V) (t : ℝ) (b j : Fin 3) :=
  deriv (fun h => F (fun l => x l + if l = b then h else 0) t j) 0

/-- Time derivative of a field component at the observation event. -/
def rate (F : V → ℝ → V) (x : V) (t : ℝ) (j : Fin 3) :=
  deriv (fun h => F x (t+h) j) 0

/-- Trace of a three-dimensional array. -/
def trace3 (g : Fin 3 → V) := g 0 0 + g 1 1 + g 2 2

private theorem lines (f : I → ℝ → V) (x : V) (t : ℝ)
    (hf : ∀ r θ j, DifferentiableAt ℝ (fun y => f r y j) θ) :
    (∀ b j, grad (field (k := k) a f) x t b j =
      ∑ r, a r * gradient (k r) (f r) (phase (k r) x t) b j) ∧
    (∀ j, rate (field (k := k) a f) x t j =
      ∑ r, a r * dt (k r) (f r) (phase (k r) x t) j) := by
  have go (d : I → ℝ) (j : Fin 3) : deriv (fun h : ℝ =>
      ∑ r, a r * f r (phase (k r) x t + h * d r) j) 0 =
      ∑ r, a r * partialAt (fun y => f r y j) (phase (k r) x t) (d r) := by
    have hh (r : I) : DifferentiableAt ℝ
        (fun h => f r (phase (k r) x t + h * d r) j) 0 :=
      (hf r _ j).comp 0 (by fun_prop : DifferentiableAt ℝ
        (fun h : ℝ => phase (k r) x t + h * d r) 0)
    exact (HasDerivAt.fun_sum (u := Finset.univ)
      (fun r _ => (hh r).hasDerivAt.const_mul (a r))).deriv
  constructor
  · intro b j
    simp only [grad, field, fun r h => (phase_lines (k r) x t h b).1]
    exact go (fun r => k r b) j
  · intro j
    simp only [rate, field, fun r h => (phase_lines (k r) x t h 0).2]
    exact go (fun r => -freq (k r)) j

/-- Four continuum vacuum equations for arbitrary finite real linear combinations.
No common propagation axis or common frequency is assumed. -/
theorem four (x : V) (t : ℝ) :
    trace3 (grad (electricAt m a) x t) = 0 ∧
    trace3 (grad (magneticAt m a) x t) = 0 ∧
    (∀ j, rate (magneticAt m a) x t j = -spin (grad (electricAt m a) x t) j) ∧
    (∀ j, rate (electricAt m a) x t j = 12 * spin (grad (magneticAt m a) x t) j) := by
  obtain ⟨ge,te⟩ := lines (k := k) a (fun r => electric (m r)) x t
    (fun r θ j => (electric_deriv (m r) θ j).differentiableAt)
  obtain ⟨gb,tb⟩ := lines (k := k) a (fun r => magnetic (m r)) x t
    (fun r θ j => (magnetic_deriv (m r) θ j).differentiableAt)
  have hv (r : I) := vacuum (m r) (phase (k r) x t)
  unfold electricAt magneticAt
  refine ⟨?_,?_,?_,?_⟩
  · simp only [trace3, ge, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ (hv r).1
  · simp only [trace3, gb, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ (hv r).2.1
  · intro j
    rw [tb]
    simp only [fun r => (hv r).2.2.1 j]
    fin_cases j <;>
      simp [curl, spin, antisymmetricComponents, ge, mul_sub, Finset.sum_sub_distrib]
  · intro j
    rw [te]
    simp only [fun r => (hv r).2.2.2 j]
    fin_cases j <;>
      simp [curl, spin, antisymmetricComponents, gb, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_left_comm]

open LeanEinstein.FlatClock (incident)

/-- A necessary radial test at every force-evaluation layer. -/
theorem densityOfStep (q : ℕ → State CubicSite)
    (emptyAt : ∀ n i, (q n).psi i = c3Zero)
    (bal : ∀ n i j, (q (n + 2)).chi i j - 2 * (q (n + 1)).chi i j + (q n).chi i j =
      ((-(2 * tick ^ 2) : ℝ) : ℂ) * scalarC19Laplacian infiniteGeometry
        (fun l => (q (n + 1)).chi l j) i)
    (free : Stage1.FreelyEvolves tick q)
    (n : ℕ) (i : CubicSite) :
    density ((q (n + 1)).chi i) = 0 ∨ density ((q (n + 1)).chi i) = 361 := by
  let u := c3Zero
  let v := (q (n+1)).chi i
  have he := free n
  rw [← show incident 19 = Stage1.incidentPotential infiniteGeometry from
    funext fun s => funext fun i => funext fun p => funext fun c =>
      Stage1.incident_is_native s i p c] at he
  obtain ⟨g,hg,hbal⟩ := he i u v
  let mid := q (n+1)
  have empty (l) : mid.psi l=c3Zero := emptyAt _ _
  have wedge0 (l) : wedge (mid.chi l) (mid.psi l)=c3Zero := by
    rw [empty]; funext j; fin_cases j <;> simp [wedge, c3Zero, LeanDirac.c3Zero]
  have hd := v37_site_slope 19 mid i u v
  dsimp only at hd
  simp only [wedge0,scalarC19Laplacian,sub_self,mul_zero,Finset.sum_const_zero] at hd
  have wz (x : C3) : c3RealPair (fun _ => 0) x = 0 := by
    simp [c3RealPair, LeanDirac.c3RealPair]
  have zz : density c3Zero=0 := by simp [density, c3Zero, LeanDirac.c3Zero]
  simp only [wz,empty,zz,c3_real_pair_zero_left,mul_zero,zero_mul,add_zero,zero_add] at hd
  have well := (((density_line_hasDerivAt (mid.chi i) v).sub_const (19^2)).pow 6).div_const (4*19^8)
  have line : c3Line (mid.chi i) v 0=mid.chi i := by
    funext j
    simp [c3Line, LeanDirac.c3Line, LeanDirac.c3Add, LeanDirac.c3ScaleReal]
  rw [line] at well
  have grad : HasDerivAt (fun t => incident 19 mid i (c3Line (mid.psi i) u t)
      (c3Line (mid.chi i) v t))
      (chiSpatialIncidentVariation infiniteGeometry mid.chi i v +
       6 * (density v - 361)^5 * (2 * density v) / (4*19^8)) 0 := by
    rw [empty]
    convert hd.fun_add well using 1 <;> norm_num [incident,FlatClock.well,v,mid,c3_real_pair_self]
  have gg := grad.unique hg
  have sec : (fun j => (q (n+2)).chi i j-2*(q (n+1)).chi i j+(q n).chi i j) =
      c3ScaleReal (-(2*tick^2)) (fun j => scalarC19Laplacian infiniteGeometry
        (fun l => mid.chi l j) i) :=
    funext (bal n i)
  have zp : (fun j => (q (n+2)).psi i j-2*(q (n+1)).psi i j+(q n).psi i j)=c3Zero := by
    funext j; simp [emptyAt, c3Zero, LeanDirac.c3Zero]
  change c3RealPair (fun j => (q (n+2)).psi i j - 2*(q (n+1)).psi i j + (q n).psi i j) u +
    1*c3RealPair (fun j => (q (n+2)).chi i j - 2*(q (n+1)).chi i j + (q n).chi i j) v
      + tick^2*g = 0 at hbal
  rw [zp,c3_real_pair_zero_left,sec,c3_real_pair_scale_left,← gg,spring_empty_force_pair] at hbal
  have z : density v * (density v - 361)^5 = 0 := by
    rw [show tick = (1 / 19 : ℝ) from rfl] at hbal
    linear_combination (19^10 / 3) * hbal
  exact (mul_eq_zero.mp z).imp_right fun h => sub_eq_zero.mp (by simpa using h)

theorem densityTest (e : ℝ) (free : Stage1.FreelyEvolves tick (total m a e))
    (n : ℕ) (i : CubicSite) :
    density ((total m a e (n + 1)).chi i) = 0 ∨ density ((total m a e (n + 1)).chi i) = 361 :=
  densityOfStep _ (fun _ _ => rfl) (packetStep m a e) free n i

-- Adapt the original vacuum_euler argument to permit zero-density nodes.
theorem radial_euler (q : ℕ → State CubicSite) (h : ℝ)
    (emptyAt : ∀ n i, (q n).psi i = c3Zero)
    (denAt : ∀ n i, density ((q (n + 1)).chi i) = 0 ∨ density ((q (n + 1)).chi i) = 361)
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
  have den : density (mid.chi i) = 0 ∨ density (mid.chi i) = 361 := denAt n i
  have empty (l) : mid.psi l=c3Zero := emptyAt _ _
  have wedge0 (l) : wedge (mid.chi l) (mid.psi l)=c3Zero := by
    rw [empty]; funext j; fin_cases j <;> simp [wedge, c3Zero, LeanDirac.c3Zero]
  have hd := v37_site_slope 19 mid i u v
  dsimp only at hd
  simp only [wedge0,scalarC19Laplacian,sub_self,mul_zero,Finset.sum_const_zero] at hd
  have wz (x : C3) : c3RealPair (fun _ => 0) x = 0 := by
    simp [c3RealPair, LeanDirac.c3RealPair]
  have zz : density c3Zero=0 := by simp [density, c3Zero, LeanDirac.c3Zero]
  simp only [wz,empty,zz,c3_real_pair_zero_left,mul_zero,zero_mul,add_zero,zero_add] at hd
  have well := (((density_line_hasDerivAt (mid.chi i) v).sub_const (19^2)).pow 6).div_const (4*19^8)
  have line : c3Line (mid.chi i) v 0=mid.chi i := by
    funext j
    simp [c3Line, LeanDirac.c3Line, LeanDirac.c3Add, LeanDirac.c3ScaleReal]
  rw [line] at well
  refine ⟨chiSpatialIncidentVariation infiniteGeometry mid.chi i v,?_,?_⟩
  · change HasDerivAt (fun t => incident 19 mid i (c3Line (mid.psi i) u t)
    (c3Line (mid.chi i) v t)) _ 0
    rw [empty]
    rcases den with zero | full
    · have vanish : mid.chi i = c3Zero := by
        funext j
        have sz := (Finset.sum_eq_zero_iff_of_nonneg
          (fun b (_ : b ∈ Finset.univ) => Complex.normSq_nonneg (mid.chi i b))).mp zero j
            (Finset.mem_univ j)
        exact Complex.normSq_eq_zero.mp sz
      rw [vanish, c3_real_pair_zero_left] at well
      rw [vanish] at hd ⊢
      convert hd.fun_add well using 1 <;> norm_num [incident,FlatClock.well]
    · rw [full] at well
      convert hd.fun_add well using 1 <;> norm_num [incident,FlatClock.well]
  · have sec : (fun j => (q (n+2)).chi i j-2*(q (n+1)).chi i j+(q n).chi i j) =
        c3ScaleReal (-(2*h^2)) (fun j => scalarC19Laplacian infiniteGeometry
          (fun l => mid.chi l j) i) :=
      funext (bal n i)
    rw [sec,c3_real_pair_scale_left,spring_empty_force_pair]
    have zp : (fun j => (q (n+2)).psi i j-2*(q (n+1)).psi i j+(q n).psi i j)=c3Zero := by
      funext j; simp [emptyAt, c3Zero, LeanDirac.c3Zero]
    rw [zp,c3_real_pair_zero_left]; ring

/-- Exact classification of free histories among finite transverse sums.
The force only samples the middle of each triple of layers. -/
theorem compatible (e : ℝ) :
    Stage1.FreelyEvolves tick (total m a e) ↔
      ∀ n i, density ((total m a e (n + 1)).chi i) = 0 ∨
        density ((total m a e (n + 1)).chi i) = 361 :=
  ⟨densityTest m a e, fun h => radial_euler _ _ (fun _ _ => rfl) h (packetStep m a e)⟩

/-- Two independent wave numbers, along x and y with y and z polarizations. -/
def axes (r s : ℝ) : Bool → V
  | false => ![r, 0, 0]
  | true => ![0, s, 0]

/-- Two polarized modes selected by the Boolean index. -/
def pair (r s : ℝ) : (b : Bool) → Mode (axes r s b)
  | false => ⟨![0, 19, 0], 0, 0, by simp [axes, inner3], by simp [inner3],
      by simp [inner3], by simp [inner3], by norm_num [inner3]⟩
  | true => ⟨![0, 0, 19], 0, 0, by simp [axes, inner3], by simp [inner3],
      by simp [inner3], by simp [inner3], by norm_num [inner3]⟩

/-- Assign separate real weights to the two modes. -/
def weights (p q : ℝ) : Bool → ℝ
  | false => p
  | true => q

theorem pairDensity (r s p q e : ℝ) (n : ℕ) (i : CubicSite) :
    density ((total (pair r s) (weights p q) e n).chi i) = 361 * (p ^ 2 + q ^ 2) := by
  let θ (b : Bool) := LeanDirac.latticePhase (scale e (axes r s b)) i -
    n * phaseStep (axes r s b) e
  have hd : (total (pair r s) (weights p q) e n).chi i =
      fun j => (q : ℂ)*carrier (pair r s true) (θ true) j +
        (p : ℂ)*carrier (pair r s false) (θ false) j := by
    funext j
    simp [total,history,weights,θ,add_comm]
  rw [hd]
  simp [density, Fin.sum_univ_three,Complex.normSq_apply,carrier,profile,tangent,pair]
  linear_combination 361 * q^2 * Real.sin_sq_add_cos_sq (θ true) +
    361 * p^2 * Real.sin_sq_add_cos_sq (θ false)

/-- The condition concerns the initial amplitudes only. No rescaling during evolution. -/
theorem crossing (r s p q : ℝ) (unit : p ^ 2 + q ^ 2 = 1) (e : ℝ) :
    Stage1.FreelyEvolves tick (total (pair r s) (weights p q) e) :=
  native _ _ _ fun n i => by rw [pairDensity, unit, mul_one]

theorem doubleRejected (r s e : ℝ) :
    ¬Stage1.FreelyEvolves tick (total (pair r s) (weights 1 1) e) := by
  intro h
  have z := densityTest _ _ _ h 0 (fun _ => 0)
  norm_num [pairDensity] at z

end
end MaxwellPackets

namespace MaxwellPackets.Series
noncomputable section
open LeanEinstein LeanEinstein.Wave Filter Topology
open Stage1Native Stage1Native.SharedAction

variable {I : Type} {k : I → V} (m : (r : I) → Mode (k r)) (a : I → ℝ)

/-- Add the modes before applying any readout or testing the local potential. -/
def state (e : ℝ) (n : ℕ) : State CubicSite :=
  ⟨fun _ => c3Zero, fun i j => ∑' r, (a r : ℂ) * (history (m r) e n).chi i j⟩

theorem samples (ha : Summable a) (e : ℝ) (n : ℕ) (i : CubicSite) (j : Fin 3) :
    HasSum (fun r => (a r : ℂ) * (history (m r) e n).chi i j)
      ((state m a e n).chi i j) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded (ha.norm.mul_right 19) fun r => ?_
  rw [norm_mul, Complex.norm_real]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let v := (history (m r) e n).chi i
  have hv : density v = 361 := carrier_density (m r) _
  have le : Complex.normSq (v j) ≤ density v :=
    Finset.single_le_sum (f := fun b => Complex.normSq (v b))
      (fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
  rw [hv, Complex.normSq_eq_norm_sq] at le
  change ‖v j‖ ≤ 19
  nlinarith

theorem step (ha : Summable a) (e : ℝ) (n : ℕ) (i : CubicSite) (j : Fin 3) :
    (state m a e (n + 2)).chi i j - 2 * (state m a e (n + 1)).chi i j + (state m a e n).chi i j =
    ((-(2 * tick ^ 2) : ℝ) : ℂ) * scalarC19Laplacian infiniteGeometry
      (fun l => (state m a e (n + 1)).chi l j) i := by
  have h := samples m a ha e
  have hl := ((h (n+2) i j).sub ((h (n+1) i j).mul_left 2)).add (h n i j)
  have hr := (hasSum_sum (s := Finset.univ) (fun d _ =>
    ((h (n+1) i j).sub (h (n+1) (infiniteGeometry.neighbor i d) j)).mul_left
      (c19Weight d : ℂ))).mul_left ((-(2*tick^2) : ℝ) : ℂ)
  refine hl.unique (hr.congr_fun fun r => ?_)
  have he := congrArg (fun z : ℂ => (a r : ℂ) * z) (recurrence (m r) e n i j)
  dsimp only [scalarC19Laplacian] at he
  refine Eq.trans ?_ (he.trans ?_)
  · ring
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

theorem compatible (ha : Summable a) (e : ℝ) :
    Stage1.FreelyEvolves tick (state m a e) ↔
    ∀ n i, density ((state m a e (n + 1)).chi i) = 0 ∨
      density ((state m a e (n + 1)).chi i) = 361 :=
  ⟨densityOfStep _ (fun _ _ => rfl) (step m a ha e),
    fun hd => radial_euler _ _ (fun _ _ => rfl) hd (step m a ha e)⟩

/-- Componentwise series of weighted phase profiles. -/
def field (f : I → ℝ → V) (x : V) (t : ℝ) : V :=
  fun j => ∑' r, a r * f r (phase (k r) x t) j

/-- Electric series associated with the mode family. -/
def E := field (k := k) a (fun r => electric (m r))

/-- Magnetic series associated with the mode family. -/
def B := field (k := k) a (fun r => magnetic (m r))

/-- Resolved electric sample of the packet history. -/
def voltage (e : ℝ) (n : ℕ) (i : CubicSite) (j : Fin 3) :=
  -(((state m a e (n+1)).chi i j).re - ((state m a e n).chi i j).re) / (e*tick)

/-- Resolved face difference of the packet history. -/
def face (e : ℝ) (n : ℕ) (i : CubicSite) (b j : Fin 3) :=
  (((state m a e n).chi (Stage2.CorkscrewMaxwell.shift i b 1) j).re -
    ((state m a e n).chi i j).re) / e

private theorem spinSum {g : I → Fin 3 → V} {G : Fin 3 → V}
    (h : ∀ b j, HasSum (fun r => a r * g r b j) (G b j)) (j : Fin 3) :
    HasSum (fun r => a r * spin (g r) j) (spin G j) := by
  fin_cases j
  · exact ((h 1 2).sub (h 2 1)).congr_fun fun _ => mul_sub _ _ _
  · exact ((h 2 0).sub (h 0 2)).congr_fun fun _ => mul_sub _ _ _
  · exact ((h 0 1).sub (h 1 0)).congr_fun fun _ => mul_sub _ _ _

theorem signals (ha : Summable a) (e : ℝ) (n : ℕ) (i : CubicSite) (j : Fin 3) :
    HasSum (fun r => a r * timeSignal (m r) e n i j) (voltage m a e n i j) ∧
    HasSum (fun r => a r * spin (spatialSignal (m r) e n i) j)
      (spin (face m a e n i) j) := by
  have h (p l b) := Complex.hasSum_re (samples m a ha e p l b)
  have f (b c) : HasSum (fun r => a r * spatialSignal (m r) e n i b c)
      (face m a e n i b c) := by
    refine (((h n (Stage2.CorkscrewMaxwell.shift i b 1) c).sub
      (h n i c)).div_const e).congr_fun fun r => ?_
    simp [spatialSignal]
    ring
  constructor
  · refine ((((h (n+1) i j).sub (h n i j)).neg).div_const (e*tick)).congr_fun fun r => ?_
    simp [timeSignal]
    ring
  exact spinSum a f j

/-- Uniform summable tails in the measured differences suffice. The statement
does not assume convergence of either infinite readout. -/
theorem readout (ha : Summable a) {x : V} {t : ℝ} (s : Samples x t) (j : Fin 3)
    {u : I → ℝ} (hu : Summable u)
    (bound : ∀ᶠ l in atTop, ∀ r,
      ‖a r * timeSignal (m r) (s.e l) (s.layer l) (s.site l) j‖ ≤ u r ∧
      ‖a r * spin (spatialSignal (m r) (s.e l) (s.layer l) (s.site l)) j‖ ≤ u r) :
    Tendsto (fun l => voltage m a (s.e l) (s.layer l) (s.site l) j)
      atTop (𝓝 (E m a x t j)) ∧
    Tendsto (fun l => spin (face m a (s.e l) (s.layer l) (s.site l)) j)
      atTop (𝓝 (B m a x t j)) := by
  have h l := signals m a ha (s.e l) (s.layer l) (s.site l) j
  constructor
  · exact (tendsto_tsum_of_dominated_convergence hu
      (fun r => (sampled_electric s (m r) j).const_mul (a r))
      (bound.mono fun _ h r => (h r).1)).congr' (Eventually.of_forall fun l => (h l).1.tsum_eq)
  · exact (tendsto_tsum_of_dominated_convergence hu
      (fun r => (sampled_magnetic s (m r) j).const_mul (a r))
      (bound.mono fun _ h r => (h r).2)).congr' (Eventually.of_forall fun l => (h l).2.tsum_eq)

/-- Summability at the base point and uniform control of each line derivative. -/
def Regular (f : I → ℝ → V) (x : V) (t : ℝ) : Prop :=
  ∀ j, Summable (fun r => a r * f r (phase (k r) x t) j) ∧
    ∃ u : I → ℝ, Summable u ∧ ∀ r h d, (d = -freq (k r) ∨ ∃ b, d = k r b) →
      ‖a r * deriv (fun z => f r (phase (k r) x t + z * d) j) h‖ ≤ u r

theorem derivatives (f : I → ℝ → V) (x : V) (t : ℝ)
    (hf : ∀ r θ j, DifferentiableAt ℝ (fun y => f r y j) θ)
    (reg : Regular (k := k) a f x t) :
    (∀ b j, HasSum (fun r => a r * gradient (k r) (f r) (phase (k r) x t) b j)
      (grad (field (k := k) a f) x t b j)) ∧
    (∀ j, HasSum (fun r => a r * dt (k r) (f r) (phase (k r) x t) j)
      (rate (field (k := k) a f) x t j)) := by
  have go (d : I → ℝ) (j : Fin 3) (hd : ∀ r, d r = -freq (k r) ∨ ∃ b, d r = k r b) :
      HasSum (fun r => a r * partialAt (fun y => f r y j) (phase (k r) x t) (d r))
        (deriv (fun h : ℝ => ∑' r, a r * f r (phase (k r) x t + h * d r) j) 0) := by
    obtain ⟨h0,u,hu,hb⟩ := reg j
    let g (r : I) (z : ℝ) := f r (phase (k r) x t + z * d r) j
    have hg (r : I) (y : ℝ) : DifferentiableAt ℝ (g r) y :=
      (hf r _ j).comp y (by fun_prop : DifferentiableAt ℝ
        (fun z : ℝ => phase (k r) x t + z * d r) y)
    have bound : ∀ r y, ‖a r * deriv (g r) y‖ ≤ u r := fun r y => hb r y _ (hd r)
    have base : Summable (fun r => a r * g r 0) := by simpa [g] using h0
    have h := hasDerivAt_tsum (g := fun r y => a r * g r y)
      (g' := fun r y => a r * deriv (g r) y) hu
      (fun r y => (hg r y).hasDerivAt.const_mul _) bound base 0
    exact h.deriv.symm ▸ (Summable.of_norm_bounded hu (fun r => bound r 0)).hasSum
  constructor
  · intro b j
    simp only [grad, field, fun r h => (phase_lines (k r) x t h b).1]
    exact go (fun r => k r b) j (fun _ => Or.inr ⟨b,rfl⟩)
  · intro j
    simp only [rate, field, fun r h => (phase_lines (k r) x t h 0).2]
    exact go (fun r => -freq (k r)) j (fun _ => Or.inl rfl)

theorem four (x : V) (t : ℝ)
    (he : Regular (k := k) a (fun r => electric (m r)) x t)
    (hb : Regular (k := k) a (fun r => magnetic (m r)) x t) :
    trace3 (grad (E m a) x t) = 0 ∧
    trace3 (grad (B m a) x t) = 0 ∧
    (∀ j, rate (B m a) x t j = -spin (grad (E m a) x t) j) ∧
    (∀ j, rate (E m a) x t j = 12 * spin (grad (B m a) x t) j) := by
  obtain ⟨ge,te⟩ := derivatives (k := k) a _ x t
    (fun r θ j => (electric_deriv (m r) θ j).differentiableAt) he
  obtain ⟨gb,tb⟩ := derivatives (k := k) a _ x t
    (fun r θ j => (magnetic_deriv (m r) θ j).differentiableAt) hb
  have hv (r : I) := vacuum (m r) (phase (k r) x t)
  refine ⟨?_,?_,?_,?_⟩
  · refine (((ge 0 0).add (ge 1 1)).add (ge 2 2)).unique (hasSum_zero.congr_fun fun r => ?_)
    rw [← mul_add, ← mul_add]
    exact mul_eq_zero_of_right _ (hv r).1
  · refine (((gb 0 0).add (gb 1 1)).add (gb 2 2)).unique (hasSum_zero.congr_fun fun r => ?_)
    rw [← mul_add, ← mul_add]
    exact mul_eq_zero_of_right _ (hv r).2.1
  · intro j
    refine (tb j).unique ((spinSum a ge j).neg.congr_fun fun r => ?_)
    rw [(hv r).2.2.1 j, mul_neg]
    rfl
  · intro j
    refine (te j).unique (((spinSum a gb j).mul_left 12).congr_fun fun r => ?_)
    rw [(hv r).2.2.2 j, mul_left_comm]
    rfl

/-- A changing medium may realize the same continuum signals. Only the local
envelope on the sampled windows has to be small compared with the spacing. -/
theorem inMedium (ha : Summable a) {x : V} {t : ℝ} (s : Samples x t) (j : Fin 3)
    {u : I → ℝ} (hu : Summable u)
    (bound : ∀ᶠ l in atTop, ∀ r,
      ‖a r * timeSignal (m r) (s.e l) (s.layer l) (s.site l) j‖ ≤ u r ∧
      ‖a r * spin (spatialSignal (m r) (s.e l) (s.layer l) (s.site l)) j‖ ≤ u r)
    (q : ℕ → Live.Path) (free : ∀ l, Stage1.FreelyEvolves tick (q l))
    (v w : ℕ → CubicSite → ℝ) (f : ℕ → ℕ → CubicSite → ℝ)
    (first : ∀ l i b, |Live.err (q l) (state m a (s.e l)) 0 i b| ≤ v l i)
    (second : ∀ l i b, |Live.err (q l) (state m a (s.e l)) 1 i b| ≤ w l i)
    (force : ∀ l n i b, |Live.load (q l (n + 1)) i b| ≤ f l n i)
    (r : ℕ → ℝ)
    (window : ∀ l, Live.Window (Live.envelope (v l) (w l) (f l)) (s.layer l) (s.site l) (r l))
    (small : Tendsto (fun l => r l / s.e l) atTop (𝓝 0)) :
    Tendsto (fun l => Live.electricSample (q l) (s.e l) (s.layer l) (s.site l) j)
      atTop (𝓝 (E m a x t j)) ∧
    Tendsto (fun l => Live.magneticSample (q l) (s.e l) (s.layer l) (s.site l) j)
      atTop (𝓝 (B m a x t j)) := by
  have h l := Live.observe (Live.propagate (free l) (p := state m a (s.e l))
    (step m a ha (s.e l)) (first l) (second l) (force l)) (s.positive l) (window l) j
  have approx {a b : ℕ → ℝ} {z : ℝ} (hb : Tendsto b atTop (𝓝 z)) (c : ℝ)
      (d : ∀ l, |a l - b l| ≤ c * (r l / s.e l)) : Tendsto a atTop (𝓝 z) := by
    have hz : Tendsto (fun l => c * (r l / s.e l)) atTop (𝓝 0) := by
      simpa using small.const_mul c
    have lwr : Tendsto (fun l => b l - c * (r l / s.e l)) atTop (𝓝 z) := by
      simpa using hb.sub hz
    have upr : Tendsto (fun l => b l + c * (r l / s.e l)) atTop (𝓝 z) := by
      simpa using hb.add hz
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le lwr upr
      (fun l => by linarith [(abs_le.mp (d l)).1]) (fun l => by linarith [(abs_le.mp (d l)).2])
  have base := readout m a ha s j hu bound
  exact ⟨approx base.1 38 (fun l => (h l).1),approx base.2 4 (fun l => (h l).2)⟩

end
end MaxwellPackets.Series
