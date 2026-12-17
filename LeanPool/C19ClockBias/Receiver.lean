/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.Exterior

/-! # Local clock inference on C19. Receiver -/

@[expose] public section

noncomputable section
namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

/-- Three successive ratios, representing four local samples of one material wave.
The middle ratio is reversed so its magnitude measures the previous intensity. -/
structure Trace where
  /-- First complex sample divided by the second, giving the earlier backward ratio. -/
  prior : ℂ
  /-- Second sample divided by the third, linking the two clock readings. -/
  middle : ℂ
  /-- Fourth sample divided by the third, giving the later forward ratio. -/
  later : ℂ

/-- Three complex ratios with a shared middle comparison. -/
def record (a b c d : ℂ) : Trace := ⟨a/b, b/c, d/c⟩

/-- Common gain and phase, even site dependent, do not affect a local record. -/
theorem gain_cancel (a b c d g : ℂ) (hg : g ≠ 0) :
    record (g*a) (g*b) (g*c) (g*d) = record a b c d := by
  simp only [record,mul_div_mul_left _ _ hg]

/-- Reconstructed square of the earlier normalized clock. -/
def beforeSq (t : Trace) : ℝ :=
  2 - (t.prior + t.middle⁻¹).re - h^2 * bath * wt t.middle

/-- Reconstructed square of the release clock. -/
def afterSq (t : Trace) : ℝ :=
  2 - (t.middle + t.later).re - h^2 * bath

/-- Nonnegative normalized magnitudes recovered from the material signal. -/
def readPair (t : Trace) := (Real.sqrt (beforeSq t), Real.sqrt (afterSq t))

/-- Fractional drop relative to the previous local reading. -/
def localDrop (t : Trace) := 1 - (readPair t).2 / (readPair t).1

/-- Single-site estimate using the neighbor identity at release. -/
def localEstimate (t : Trace) := 48*D*localDrop t

/-- This uses only Psi. No direct chi access, site lookup at a distance, or
launch label enters the expression. The acquisition window is supplied. -/
def sensor (s : ℕ → Slice) (n : ℕ) (i : Dent.Site) :=
  record ((s n).p i) ((s (n + 1)).p i) ((s (n + 2)).p i) ((s (n + 3)).p i)

theorem turn (x y : Slice) (i : Dent.Site) (p : y.p i ≠ 0) :
    ((x.p i)/(y.p i) + (advance x y).p i/(y.p i)).re =
      2 - h^2*(wt (y.c i)+wt (y.p i)) := by
  have e : x.p i + (advance x y).p i =
      ((2-h^2*(wt (y.c i)+wt (y.p i)):ℝ):ℂ)*y.p i := by
    simp only [advance]; push_cast; ring
  rw [← add_div,e,mul_div_cancel_right₀ _ p,Complex.ofReal_re]

theorem clock_sq (x : Slice) (i : Dent.Site) :
    Real.sqrt (h^2 * wt (x.c i)) = V37CycleClockLoad.clock (state x) i := by
  change _ = Real.sqrt (density (cz _))/19
  rw [den_c,Real.sqrt_mul (sq_nonneg h),Real.sqrt_sq (show 0 ≤ h by unfold h; norm_num)]
  unfold h; ring

/-- Exact readout in the aligned sector, using the known reference population
on the second central sample as the intensity standard. -/
theorem recover (x y : Slice) (i : Dent.Site) (p : y.p i ≠ 0)
    (ref : wt ((advance x y).p i) = bath) :
    let z := advance x y
    let t := record (x.p i) (y.p i) (z.p i) ((advance y z).p i)
    readPair t = (V37CycleClockLoad.clock (state y) i,
      V37CycleClockLoad.clock (state z) i) := by
  have b := background_interior.1
  have u : (advance x y).p i ≠ 0 := by
    intro e; rw [e] at ref
    exact b.ne (by simpa [wt] using ref)
  have w : bath * wt (y.p i / (advance x y).p i) = wt (y.p i) := by
    unfold wt at *
    rw [map_div₀,ref,mul_div_cancel₀ _ b.ne']
  dsimp only [readPair,beforeSq,afterSq,record]
  rw [inv_div,turn x y i p,turn y (advance x y) i u,ref,mul_assoc (h^2) bath,w,
    ← clock_sq,← clock_sq]
  congr 2 <;> ring

theorem second_population (q s i) : wt ((path q s 2).p i) = bath := by
  rw [release]; exact wpP

theorem material (q s : ℝ) (hs : 0 ≤ s) (i : Dent.Site) : (path q s 1).p i ≠ 0 := by
  change P * boost q (mark i s) ≠ 0
  have b : 0 < P := Real.sqrt_pos.2 background_interior.1
  apply mul_ne_zero (Complex.ofReal_ne_zero.mpr b.ne')
  intro e
  have k := congrArg Complex.re e
  change 1+mark i s = 0 at k
  unfold mark at k; split at k <;> linarith

theorem sensor_pair (q s : ℝ) (hs : 0 ≤ s) (i : Dent.Site) :
    readPair (sensor (path q s) 0 i) =
      (V37CycleClockLoad.clock (state (path q s 1)) i,
       V37CycleClockLoad.clock (state (path q s 2)) i) :=
  recover (pre q s) (hit q s) i (material q s hs i) (second_population q s i)

theorem baseline (q s : ℝ) (i : Dent.Site) :
    V37CycleClockLoad.clock (state (path q s 1)) i = χref/19 := by
  rw [← clock_sq]
  change Real.sqrt (h^2 * wt (r:ℂ)) = _
  rw [wt,Complex.normSq_ofReal,← sq,Real.sqrt_mul (sq_nonneg h),
    Real.sqrt_sq (show 0 ≤ h by unfold h; norm_num),
    Real.sqrt_sq (show 0 ≤ r by unfold r; norm_num)]
  unfold r h; ring

theorem local_read (q s : ℝ) (hs : 0 ≤ s) (i : Dent.Site) :
    localDrop (sensor (path q s) 0 i) = observed q s i := by
  rw [localDrop,sensor_pair q s hs,baseline]; rfl

/-- For this one-site preparation every neighboring clock equals the pre-event
local reference. This shortcut is not asserted for a general spatial profile. -/
theorem center_estimate (q s : ℝ) (hs : 0 ≤ s) :
    localEstimate (sensor (path q s) 0 O) = decode (observed q s) O := by
  rw [localEstimate,local_read q s hs,central,read,show mark O s = s by simp [mark]]

end Dent.Inference

namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

/-- Signed area of two successive material samples. A positive value excludes
a stopped oscillator, a collinear flip and a vanishing sample. -/
theorem tick_conservation (x y : Slice) (i : Dent.Site) :
    charge y (advance x y) i = charge x y i := by
  simp only [charge,advance,Complex.mul_im,Complex.mul_re,Complex.sub_im,Complex.add_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,pow_two,
    Complex.re_ofNat,Complex.im_ofNat]
  ring

theorem turn_eq (q s i n) :
    charge (path q s n) (path q s (n + 1)) i = charge (hit q s) (after q s) i := by
  have e (k) : path q s (k+2) = advance (path q s k) (path q s (k+1)) := by
    rw [path,stream]
  induction n with
  | zero =>
    have k := tick_conservation (pre q s) (hit q s) i
    rw [← show path q s 2 = advance (pre q s) (hit q s) by rfl,release] at k
    exact k.symm
  | succ n ih => rw [e,tick_conservation,ih]

theorem handed (q s i n) :
    charge (path q s n) (path q s (n + 1)) i =
      bath * wave.im * (1 + mark i s - q * a * mark i s) := by
  rw [turn_eq,← p2]
  simp [charge,hit,after,boost,Complex.mul_re,Complex.mul_im,show wave.re = a by rfl]
  ring

theorem ticking {s : ℝ} (hs : 0 < s) (small : s < 1 / 10)
    {q : ℝ} (sign : q = 5 ∨ q = -5)
    (i : Dent.Site) (n : ℕ) : 0 < charge (path q s n) (path q s (n + 1)) i := by
  have phase : 0 < wave.im := by
    change 0 < h*Real.sqrt (V2.centeredPhaseRateSq h f)
    exact mul_pos (by unfold h; norm_num) (Real.sqrt_pos.2 background_interior.2.2.2)
  have band : 0 < a ∧ a < 1 := by
    norm_num [a,h,f,r,bath,Stage2.slope,w]
  rw [handed]
  apply mul_pos (mul_pos background_interior.1 phase)
  have p := mul_pos hs band.1
  have b := mul_lt_of_lt_one_right hs band.2
  unfold mark
  split
  · rcases sign with rfl|rfl <;> linarith
  · norm_num

/-- A trigger obtainable from the same pair of Psi samples. It identifies the
perturbed site within the prepared window, without a site label in the trigger. -/
def triggered (t : Trace) := 1 < wt t.middle

theorem middle_power (q s i) :
    wt (sensor (path q s) 0 i).middle = wt ((hit q s).p i) / bath := by
  change wt ((hit q s).p i / (path q s 2).p i) = _
  rw [wt,map_div₀,← wt,← wt,second_population]

theorem identifies (q s : ℝ) (hs : 0 < s) (i : Dent.Site) :
    triggered (sensor (path q s) 0 i) ↔ i = O := by
  rw [triggered,middle_power,lt_div_iff₀ background_interior.1,one_mul]
  have rest (j) : wt ((hit q 0).p j) = bath := by
    simp [hit,mark,boost_norm]
  by_cases e : i = O
  · subst i
    have u : wt ((hit q 0).p O) < wt ((hit q s).p O) := initial_excess q s hs
    rw [rest] at u
    exact iff_of_true u rfl
  · have z : (hit q s).p i = (hit q 0).p i := (untouched q s i e).2
    rw [z,rest]
    simp [e]

/-- Clock reconstruction loses phase information which the local record retains. -/
theorem distinguish (s : ℝ) (hs : 0 < s) :
    (sensor (path 5 s) 0 O).middle ≠ (sensor (path (-5) s) 0 O).middle := by
  have eq (q) : (sensor (path q s) 0 O).middle * wave = boost q s := by
    change ((hit q s).p O / (path q s 2).p O) * wave = _
    rw [release]
    simp only [hit,mark,ite_true,after]
    have p := (Real.sqrt_pos.2 background_interior.1).ne'
    have w : wave ≠ 0 := by intro e; have := wp; simp [wt,e] at this
    rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (show P ≠ 0 from p)),div_mul_cancel₀ _ w]
  intro same
  have m := eq 5
  rw [same,eq] at m
  have g := congrArg Complex.im m
  change wave.im * -5 * s = wave.im * 5 * s at g
  have v : 0 < wave.im := mul_pos (show 0 < h by unfold h; norm_num)
    (Real.sqrt_pos.2 background_interior.2.2.2)
  linarith only [mul_pos v hs,g]

end Dent.Inference

namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

/-- Four consecutive material samples at one site. -/
abbrev Samples := ℂ × ℂ × ℂ × ℂ

/-- Raw local window beginning at the first committed layer. -/
def input (y : ℕ → Slice) (i : Dent.Site) : Samples :=
  ((y 0).p i, (y 1).p i, (y 2).p i, (y 3).p i)

/-- Ratio representation of a raw window. -/
def sampleTrace (p : Samples) := record p.1 p.2.1 p.2.2.1 p.2.2.2

/-- Estimate from the local ratio record. -/
def report (p : Samples) := localEstimate (sampleTrace p)

theorem report_cont (p : Samples) (b : p.2.1 ≠ 0) (c : p.2.2.1 ≠ 0)
    (live : (readPair (sampleTrace p)).1 ≠ 0) : ContinuousAt report p := by
  have old : ContinuousAt (fun x : Samples => x.1 / x.2.1) p :=
    continuousAt_fst.div continuousAt_snd.fst b
  have mid : ContinuousAt (fun x : Samples => x.2.1 / x.2.2.1) p :=
    continuousAt_snd.fst.div continuousAt_snd.snd.fst c
  have new : ContinuousAt (fun x : Samples => x.2.2.2 / x.2.2.1) p :=
    continuousAt_snd.snd.snd.div continuousAt_snd.snd.fst c
  have nz : p.2.1 / p.2.2.1 ≠ 0 := div_ne_zero b c
  have v : ContinuousAt (fun x => (readPair (sampleTrace x)).1) p := by
    simp only [readPair,sampleTrace,record,beforeSq,wt,Complex.normSq_apply]
    fun_prop
  have w : ContinuousAt (fun x => (readPair (sampleTrace x)).2) p := by
    simp only [readPair,sampleTrace,record,afterSq]
    fun_prop
  exact continuousAt_const.mul (continuousAt_const.sub (w.div v live))

theorem read_exact (q s : ℝ) (hs : 0 ≤ s) :
    report (input (path q s) O) = decode (observed q s) O := center_estimate q s hs

theorem error_budget {s f g k : ℝ} (p : 0 < s)
    (hi : f < 2100 * s) (lo : 29000 * s < g)
    (x : 4900 * s < k) (y : k < 5000 * s)
    {u v : ℝ} (du : |u - k| < 600 * s) (dv : |v - k| < 600 * s) :
    2*f < u ∧ v < g := by
  rw [abs_lt] at du dv
  constructor <;> linarith

/-- A noise radius in the four complex samples. It can shrink with the signal.
No uniform precision or sample timing accuracy is assumed. -/
theorem reliable (q s : ℝ) (hs : 0 < s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Samples, dist x (input (path q s) O) < δ →
      |report x - decode (observed q s) O| < 600 * s := by
  have c : (path q s 2).p O ≠ 0 := by
    intro e
    have u := second_population q s O
    rw [e] at u
    exact background_interior.1.ne (by simpa [wt] using u)
  have r : (readPair (sensor (path q s) 0 O)).1 ≠ 0 := by
    rw [sensor_pair q s hs.le,baseline]; norm_num
  have a := report_cont (input (path q s) O) (material q s hs.le O) c r
  obtain ⟨δ,d,hδ⟩ := Metric.continuousAt_iff.mp a (600 * s) (by positivity)
  refine ⟨δ,d,fun x hx => ?_⟩
  have t := hδ hx
  rwa [Real.dist_eq,read_exact q s hs.le] at t

end Dent.Inference
