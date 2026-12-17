/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.Receiver

/-! # Local clock inference on C19. Inference -/

@[expose] public section

noncomputable section
namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

open V37WeakSourceBalance

/-- For the two opposite initial phases, allow independent errors in all four
local complex samples. The radius may depend on the launch. -/
def Stable (s : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x y : Samples,
    dist x (input (path 5 s) O) < δ → dist y (input (path (-5) s) O) < δ →
    2 * excess 5 s < report x ∧ report y < excess (-5) s

theorem both_noise (s : ℝ) (hs : 0 < s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : Samples,
    dist x (input (path 5 s) O) < δ → dist y (input (path (-5) s) O) < δ →
    |report x - apparent s| < 600 * s ∧ |report y - apparent s| < 600 * s := by
  obtain ⟨i,hi,pi⟩ := reliable 5 s hs
  obtain ⟨j,hj,pj⟩ := reliable (-5) s hs
  refine ⟨min i j,lt_min hi hj,fun x y dx dy => ⟨pi x (dx.trans_le (min_le_left _ _)),?_⟩⟩
  have g := pj y (dy.trans_le (min_le_right _ _))
  rw [same_clocks] at g
  exact g

attribute [local irreducible] path actual observed decode input report sensor

theorem stable_window :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Stable s := by
  obtain ⟨a,b,c,d,e,f⟩ := rates
  filter_upwards [bounds (dDecode 5) a b,bounds (dMeter 5) c d,
    bounds (dMeter (-5)) e f,self_mem_nhdsWithin] with s k u v hs
  change 0 < s at hs
  rw [quiet,sub_zero] at k
  obtain ⟨δ,hδ,e⟩ := both_noise s hs
  refine ⟨δ,hδ,fun x y dx dy => ?_⟩
  obtain ⟨a,b⟩ := e x y dx dy
  exact error_budget (f := excess 5 s) (g := excess (-5) s) (k := apparent s)
    hs u.2 v.1 k.1 k.2 a b

/-- Every observable below uses ratios of the local material wave. Clock
values are reconstructed from a marked four-sample window. -/
structure MaterialReadout (s : ℝ) : Prop where
  dynamics : Reading s
  turns : ∀ q : ℝ, q = 5 ∨ q = -5 → ∀ i n,
    0 < charge (path q s n) (path q s (n + 1)) i
  event : ∀ q i, triggered (sensor (path q s) 0 i) ↔ i = O
  clocks : ∀ q i, readPair (sensor (path q s) 0 i) =
    (V37CycleClockLoad.clock (state (path q s 1)) i,
     V37CycleClockLoad.clock (state (path q s 2)) i)
  localComparison : ∀ q, localDrop (sensor (path q s) 0 O) =
    1 - V37CycleClockLoad.clock (state (path q s 2)) O /
      V37CycleClockLoad.clock (state (path q s 2)) R
  reports : ∀ q, report (input (path q s) O) = decode (observed q s) O
  equalEstimate : report (input (path 5 s) O) = report (input (path (-5) s) O)
  distinctRecords : (sensor (path 5 s) 0 O).middle ≠ (sensor (path (-5) s) 0 O).middle
  overestimate : 2 * excess 5 s < report (input (path 5 s) O)
  underestimate : report (input (path (-5) s) O) < excess (-5) s
  robust : Stable s

theorem material_window :
    ∀ᶠ s in 𝓝[>] (0:ℝ), MaterialReadout s := by
  have small : ∀ᶠ s in 𝓝[>] (0:ℝ), s < 1 / 10 :=
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 10) :
      ∀ᶠ s in 𝓝 (0:ℝ), s < 1 / 10).filter_mono nhdsWithin_le_nhds
  filter_upwards [residual_clock_bias,stable_window,small,self_mem_nhdsWithin] with s m r b p
  change 0 < s at p
  refine ⟨m,fun _ h => ticking p b h,fun q => identifies q s p,fun q => sensor_pair q s p.le,
    fun q => (local_read q s p.le O).trans (two_clock q s),
    fun q => read_exact q s p.le,?_,distinguish s p,?_,?_,r⟩
  · exact (read_exact 5 s p.le).trans ((congrArg (fun t => decode t O)
      m.indistinguishable).symm.trans (read_exact (-5) s p.le).symm)
  · exact lt_of_lt_of_eq m.bias.2.1 (read_exact 5 s p.le).symm
  · exact lt_of_eq_of_lt ((read_exact (-5) s p.le).trans (congrArg
      (fun t => decode t O) m.indistinguishable)) m.bias.2.2

/-- Local reconstruction with a positive ordinary calibration and a fixed-time
far-field check. The limiting coefficient belongs to the matched ordinary body. -/
theorem material_clock_inference :
    ∃ s : ℝ, 0 < s ∧ MaterialReadout s ∧
      actual 5 0 = nativeEnergy (history 0 1) (history 0 2) O ∧
      0 < deriv (actual 5) 0 ∧
      decode (matchedDent 5) O = deriv (actual 5) 0 ∧
      Tendsto (fun i => latticeRadius i*matchedDent 5 i) cofinite
        (𝓝 (deriv (actual 5) 0 / (4*Real.pi*(12*D)))) ∧
      ∀ n, Tendsto (fun i => latticeRadius i *
        (V37CycleClockLoad.clock (state (path 5 0 n)) i -
          V37CycleClockLoad.clock (state (path 5 s n)) i)) cofinite (𝓝 0) := by
  obtain ⟨s,p,m⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    material_window).exists
  have rate : 0 < deriv (actual 5) 0 := by
    rw [(dMeter 5).deriv]
    exact lt_trans (by norm_num : (0:ℝ) < 1900) rates.2.2.1
  exact ⟨s,p,m,control_energy 5,rate,(match_source 5).2.1,(match_source 5).2.2,zero_tail 5 s⟩

end Dent.Inference

namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

/-- Local scalar observations of the material field. The last two entries are
squared increments, proportional to the two consecutive kinetic readings. -/
structure Pulses where
  /-- Material intensity one layer before the clock reading. -/
  past : ℝ
  /-- Material intensity on the layer whose clock is reconstructed. -/
  present : ℝ
  /-- Material intensity one layer after the clock reading. -/
  future : ℝ
  /-- Squared modulus of the material field change from the first sample to the middle one. -/
  left : ℝ
  /-- Squared modulus of the material field change from the middle sample to the last one. -/
  right : ℝ

/-- Three intensities and two squared increments. -/
def pulses (a b c : ℂ) : Pulses := ⟨wt a, wt b, wt c, wt (b-a), wt (c-b)⟩

/-- Absolute native intensity units. No supplied reference population or phase. -/
def clockFrom (m : Pulses) : ℝ :=
  Real.sqrt (2 - ((m.past + m.present - m.left) / (2*m.present) +
    (m.future + m.present - m.right) / (2*m.present)) - h^2*m.present)

theorem component (a b : ℂ) :
    (wt a + wt b - wt (a-b)) / (2*wt b) = (a/b).re := by
  rw [Complex.div_re]
  simp only [wt,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  rw [show a.re*a.re+a.im*a.im+(b.re*b.re+b.im*b.im)-
      ((a.re-b.re)*(a.re-b.re)+(a.im-b.im)*(a.im-b.im)) =
      2*(a.re*b.re+a.im*b.im) by ring, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0), add_div]

/-- Works on arbitrary adjacent layers of the aligned sector whenever the
middle sample is live. It does not require a return to the background. -/
theorem scalar_read (x y : Slice) (i : Dent.Site) (p : y.p i ≠ 0) :
    clockFrom (pulses (x.p i) (y.p i) ((advance x y).p i)) =
      V37CycleClockLoad.clock (state y) i := by
  have symm : wt (y.p i - x.p i) = wt (x.p i - y.p i) := by
    rw [← neg_sub (x.p i) (y.p i),wt,Complex.normSq_neg]; rfl
  simp only [clockFrom,pulses,symm,component,← Complex.add_re,turn x y i p]
  rw [← clock_sq]
  congr 1
  ring

/-- Magnitude reconstructed at the middle layer of a local window. -/
def localClock (y : ℕ → Slice) (n : ℕ) (i : Dent.Site) : ℝ :=
  clockFrom (pulses ((y n).p i) ((y (n + 1)).p i) ((y (n + 2)).p i))

/-- Local source estimate formed from two overlapping scalar windows. -/
def source (y : ℕ → Slice) (i : Dent.Site) :=
  48*D*(1 - localClock y 1 i / localClock y 0 i)

theorem scalar_history (q s : ℝ) (m : MaterialReadout s) (hq : q = 5 ∨ q = -5)
    (i : Dent.Site) (n : ℕ) :
    localClock (path q s) n i = V37CycleClockLoad.clock (state (path q s (n + 1))) i := by
  have p : (path q s (n + 1)).p i ≠ 0 := by
    intro e
    have k := m.turns q hq i n
    simp [charge,e] at k
  unfold localClock
  rw [show path q s (n + 2) = advance (path q s n) (path q s (n + 1)) by rw [path,stream]]
  exact scalar_read _ _ _ p

theorem scalar_estimate (q s : ℝ) (hs : 0 < s) (m : MaterialReadout s)
    (hq : q = 5 ∨ q = -5) :
    source (path q s) O = report (input (path q s) O) := by
  rw [source,scalar_history q s m hq,scalar_history q s m hq]
  change _ = localEstimate (sensor (path q s) 0 O)
  rw [localEstimate,localDrop,sensor_pair q s hs.le]

attribute [local irreducible] path source report input excess

/-- The same bias is observable with local scalar data alone. -/
theorem scalar_witness :
    ∃ s : ℝ, 0 < s ∧ MaterialReadout s ∧
      0 < excess 5 s ∧ 2 * excess 5 s < source (path 5 s) O ∧
      source (path 5 s) O = source (path (-5) s) O ∧
      source (path (-5) s) O < excess (-5) s := by
  obtain ⟨s,p,m,_⟩ := material_clock_inference
  have a := scalar_estimate 5 s p m (.inl rfl)
  have b := scalar_estimate (-5) s p m (.inr rfl)
  exact ⟨s,p,m,m.dynamics.bias.1,lt_of_lt_of_eq m.overestimate a.symm,
    a.trans (m.equalEstimate.trans b.symm),lt_of_eq_of_lt b m.underestimate⟩

end Dent.Inference
