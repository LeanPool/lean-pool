/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.Comparison

/-! # Local clock inference on C19. Exterior -/

@[expose] public section

noncomputable section
namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

open V37WeakSourceBalance

/-- Agreement of both local field components. -/
def matchesAt (x y : Slice) (i : Dent.Site) := x.p i = y.p i ∧ x.c i = y.c i

theorem propagate {x y v w : Slice} (hx : ∀ᶠ i in cofinite, matchesAt x v i)
    (hy : ∀ᶠ i in cofinite, matchesAt y w i) :
    (∀ᶠ i in cofinite, matchesAt (advance x y) (advance v w) i) ∧
    (∀ᶠ i in cofinite, matchesAt (step h x y) (step h v w) i) := by
  have near : ∀ᶠ i in cofinite, ∀ d, matchesAt y w (nb i d) := by
    apply Filter.eventually_all.mpr
    intro d
    have inj : Function.Injective (fun i => nb i d) :=
      Function.LeftInverse.injective (g := fun i => nb i (c19Reverse d))
        (fun i => infiniteGeometry.neighbor_reverse i d)
    exact inj.tendsto_cofinite.eventually hy
  suffices b : ∀ᶠ i in cofinite, matchesAt (advance x y) (advance v w) i ∧
      matchesAt (step h x y) (step h v w) i from ⟨b.mono fun _ e => e.1,b.mono fun _ e => e.2⟩
  filter_upwards [hx,hy,near] with i a b c
  have g : lap y.c i = lap w.c i := by
    rw [mean_lap,mean_lap,b.2]; simp only [fun d => (c d).2]
  have l : lap (area y) i = lap (area w) i := by
    rw [mean_lap,mean_lap]; simp only [area,b.1,b.2,fun d => (c d).1,fun d => (c d).2]
  simp only [matchesAt,step,ap,ac,advance,a.1,a.2,b.1,b.2,g,l,and_self]

/-- Equality off a finite subset at one time. -/
def localized (s r : ℕ → Slice) (n : ℕ) := ∀ᶠ i in cofinite, matchesAt (s n) (r n) i

theorem finite_support {s r : ℕ → Slice} (u : localized s r 0) (v : localized s r 1)
    (eq : (∀ n, s (n + 2) = advance (s n) (s (n + 1)) ∧
      r (n + 2) = advance (r n) (r (n + 1))) ∨
      (∀ n, s (n + 2) = step h (s n) (s (n + 1)) ∧
      r (n + 2) = step h (r n) (r (n + 1))))
    (n : ℕ) : localized s r n := by
  induction n using Nat.twoStepInduction with
  | zero => exact u
  | one => exact v
  | more n a b =>
    unfold localized
    rcases eq with e|e
    · rw [(e n).1,(e n).2]; exact (propagate a b).1
    · rw [(e n).1,(e n).2]; exact (propagate a b).2

/-- At fixed finite time an initially compact disturbance cannot change a
nonzero asymptotic 1/r coefficient. A joint time-distance limit is different. -/
theorem distant {s r : ℕ → Slice} {n : ℕ} (e : localized s r n)
    (read : ℂ → ℝ) :
    Tendsto (fun i => latticeRadius i * (read ((s n).c i) - read ((r n).c i)))
      cofinite (𝓝 0) := by
  apply (tendsto_const_nhds (x := (0:ℝ))).congr'
  filter_upwards [e] with i b
  simp [b.2]

theorem outer_control (q s : ℝ) (n : ℕ) : localized (path q s) (path q 0) n := by
  have c : ∀ᶠ i : Dent.Site in cofinite, i ≠ O := by
    rw [eventually_cofinite]
    simp
  apply finite_support _ _ (Or.inl fun k => ⟨by rw [path,stream],by rw [path,stream]⟩)
  · filter_upwards [c] with i hi
    exact ⟨(untouched q s i hi).1,(unmarked q s i).1⟩
  · filter_upwards [c] with i hi
    exact ⟨(untouched q s i hi).2,(unmarked q s i).2.1⟩

theorem zero_tail (q s : ℝ) (n : ℕ) :
    Tendsto (fun i => latticeRadius i *
      (V37CycleClockLoad.clock (state (path q 0 n)) i -
        V37CycleClockLoad.clock (state (path q s n)) i))
      cofinite (𝓝 0) := by
  apply (tendsto_const_nhds (x := (0:ℝ))).congr'
  filter_upwards [outer_control q s n] with i e
  simp [V37CycleClockLoad.clock,V37CycleClockLoad.y,state,e.2]

end Dent.Inference

namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

open V37WeakSourceBalance

theorem control (n : ℕ) :
    history 0 n = rotatingLayers h K (fun _ => r) (fun _ => bath) n := by
  have rp : (fun i => radius 0 (c19SliceKernel i)) = fun _ => r := by
    funext i; simp [radius,r]
  have pp : (fun i => population 0 (c19SliceKernel i) (FlatClock.L c19SliceKernel i)) =
      fun _ => bath := by
    funext i; simp [population,K,radius]
  unfold history bodyHistory
  rw [rp,pp]; rfl

theorem control_energy (q : ℝ) :
    actual q 0 = nativeEnergy (history 0 1) (history 0 2) O := by
  have e := (orbit_readout (fun _ => r) (fun _ => bath) (fun _ => by unfold r; norm_num)
    (fun _ => background_interior.1.le) (fun _ => background_interior.2.2.2.le) 1 O).2
  rw [control,control,measured]
  unfold h at *
  rw [e]
  simp only [meter,shift0,pk,ck,well,J,U,V,Y,ratio,bulk,sub_self,OfNat.ofNat_ne_zero,
    ne_eq,not_false_eq_true,zero_pow,mul_zero,Finset.sum_const_zero]
  norm_num [a,b,j,f,h,V2.centeredPhaseRateSq,K,w,r]
  ring

/-- Ordinary point sources matched to the two independently read central
energy slopes have different far coefficients. No dynamic tail is assumed. -/
def factor (q : ℝ) := eRate q / (12*D/χref)

/-- Ordinary point response matched to the central energy derivative. -/
def matchedDent (q : ℝ) (i : Dent.Site) := deriv (fun s => relativeDent (s*factor q) 1 i) 0
theorem lifted (p : ℝ) (g : ℝ → ℝ) (k : ℝ) (d : HasDerivAt g k 0) :
    deriv (fun s => g (s*p)) 0 = k*p := by
  have h : HasDerivAt g k ((0:ℝ)*p) := by simpa using d
  have hh := (h.comp 0 ((hasDerivAt_id' (0:ℝ)).mul_const p)).deriv
  simp only [one_mul,Function.comp_def] at hh
  exact hh

attribute [local irreducible] factor eRate actual history relativeDent
theorem match_source (q : ℝ) :
    deriv (fun s => nativeEnergy (history (s*factor q) 1) (history (s*factor q) 2) O) 0 =
      deriv (actual q) 0 ∧
    decode (matchedDent q) O = deriv (actual q) 0 ∧
    Tendsto (fun i => latticeRadius i*matchedDent q i) cofinite
      (𝓝 (deriv (actual q) 0 / (4*Real.pi*(12*D)))) := by
  have m := measured_point_response 1
  have g : 12*D/χref*factor q = eRate q := by
    rw [factor,mul_div_cancel₀ _ (by have := background_interior.2.1; positivity)]
  have p (i) : matchedDent q i = deriv (fun s => relativeDent s 1 i) 0 * factor q := by
    rw [matchedDent,(m.2.1 i).deriv]
    exact lifted (factor q) _ _ (m.2.1 i)
  have c := (point_calibration 1).1 O
  rw [(m.1 O).deriv,ite_eq_left (show O = 0 by rfl)] at c
  rw [(dMeter q).deriv]
  refine ⟨?_,?_,?_⟩
  · exact (lifted (factor q) _ _ (m.1 O)).trans (by rw [ite_eq_left (show O = 0 by rfl),g])
  · rw [← g,← c]
    simp only [decode,FlatClock.L,radialLaplacian,p,← sub_mul,← mul_assoc,← Finset.sum_mul]
  · have t := m.2.2.mul_const (factor q)
    simp only [p,← mul_assoc]
    rw [← g, mul_div_right_comm]
    simpa only [← mul_assoc] using t

/-- One local excess on the reference background, with the independently
energy-matched ordinary point-source estimate and its far-field limit. -/
theorem local_clock_excess_with_calibration :
    ∃ s : ℝ, 0 < s ∧ Reading s ∧
      actual 5 0 = nativeEnergy (history 0 1) (history 0 2) O ∧
      decode (matchedDent 5) O = deriv (actual 5) 0 ∧
      Tendsto (fun i => latticeRadius i*matchedDent 5 i) cofinite
        (𝓝 (deriv (actual 5) 0 / (4*Real.pi*(12*D)))) ∧
      ∀ n, Tendsto (fun i => latticeRadius i *
        (V37CycleClockLoad.clock (state (path 5 0 n)) i -
          V37CycleClockLoad.clock (state (path 5 s n)) i)) cofinite (𝓝 0) := by
  obtain ⟨s,p,m⟩ := exists_local_excess
  exact ⟨s,p,m,control_energy 5,(match_source 5).2.1,(match_source 5).2.2,zero_tail 5 s⟩

end Dent.Inference
