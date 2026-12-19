/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.Inference

/-! # Sensitivity of the material estimate to launch and timing

The two periods are inferred from the same four samples as the original
report. Fractional timing errors are applied only to these periods.
-/

@[expose] public section

noncomputable section
namespace Dent.Inference.Timing
open LeanEinstein LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 Topology

/-- The launch parameter changes the odd (kinetic) part of the source
response. The inferred clock slope is independent of it. -/
def sensitivity := (eRate (-5) - eRate 5) / 10

/-- Launch parameter where the inferred and actual slopes agree. -/
def threshold := (eRate 0 - inferredRate) / sensitivity

theorem affine (q : ℝ) : eRate q = eRate 0 - sensitivity * q := by
  unfold sensitivity eRate pRate
  ring

attribute [local irreducible] eRate inferredRate sensitivity path actual observed decode input
  report D

theorem crossing : 0 < sensitivity ∧ 3 < threshold ∧ threshold < 5 := by
  obtain ⟨l,u,pl,pu,ml,mu⟩ := rates
  have p : 0 < sensitivity := by rw [sensitivity]; linarith
  have e := affine 5
  refine ⟨p,(lt_div_iff₀ p).mpr ?_,(div_lt_iff₀ p).mpr ?_⟩ <;>
    linarith [show sensitivity = (eRate (-5) - eRate 5)/10 by rw [sensitivity]]

theorem gap_rate (q : ℝ) :
    HasDerivAt (fun s => decode (observed q s) O - excess q s)
      (sensitivity * (q - threshold)) 0 := by
  have eq : sensitivity * (q - threshold) = inferredRate - eRate q := by
    rw [affine q,threshold,mul_sub,mul_div_cancel₀ _ crossing.1.ne']
    ring
  rw [eq]
  exact (dDecode q).sub ((dMeter q).sub_const _)

/-- A measured period is the ideal period times 1 plus its fractional error.
Hence the frequency ratio gets the reciprocal order of factors. -/
def timed (p : Samples) (early late : ℝ) :=
  let z := readPair (sampleTrace p)
  48*D*(1 - (z.2/z.1)*((1+early)/(1+late)))

theorem common (p : Samples) {d : ℝ} (h : -1 < d) : timed p d d = report p := by
  simp only [timed,div_self (show 1+d ≠ 0 by linarith),mul_one]
  rw [report,localEstimate,localDrop]

theorem exact_error (p : Samples) {u v : ℝ} (hv : -1 < v) :
    timed p u v - report p = (48 * D - report p) * ((v - u) / (1 + v)) := by
  unfold timed
  rw [report,localEstimate,localDrop]
  dsimp only
  have nz : 1+v ≠ 0 := by linarith
  generalize (readPair (sampleTrace p)).2 / (readPair (sampleTrace p)).1 = x
  field_simp
  ring

theorem timing_bound (p : Samples) {u v ε : ℝ}
    (hu : |u| ≤ ε) (hv : |v| ≤ ε) (small : ε < 1) :
    |timed p u v - report p| ≤ |48 * D - report p| * (2 * ε / (1 - ε)) := by
  have lo := (abs_le.mp hv).1
  rw [exact_error p (show -1 < v by linarith),abs_mul,abs_div,
    abs_of_pos (show 0 < 1+v by linarith)]
  have top : |v-u| ≤ 2*ε := (abs_sub _ _).trans (by linarith)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (div_le_div_of_nonneg_right top (by linarith : 0 ≤ 1+v)).trans
    (div_le_div_of_nonneg_left (by linarith [abs_nonneg u]) (by linarith) (by linarith))

/-- Admissible timing scale obtained from the distance to the slope crossing. -/
def scale (q : ℝ) := |sensitivity * (q - threshold)| / (384 * D)

theorem positive_scale {q : ℝ} (ne : q ≠ threshold) : 0 < scale q :=
  div_pos (abs_pos.mpr (mul_ne_zero crossing.1.ne' (sub_ne_zero.mpr ne)))
    (mul_pos (by norm_num) background_interior.2.1)

/-- Four receiver samples at the origin from the indicated launch. -/
def samples (q s : ℝ) := input (path q s) O

theorem active (q : ℝ) : ∀ᶠ s in 𝓝[>] (0 : ℝ),
    0 < (readPair (sampleTrace (samples q s))).1 ∧
    0 < (readPair (sampleTrace (samples q s))).2 ∧
    0 < report (samples q s) ∧ report (samples q s) < 48 * D := by
  have dp := background_interior.2.1
  have cut : ∀ᶠ s in 𝓝[>] (0:ℝ), s < 48*D/5000 :=
    (gt_mem_nhds (by positivity : 0 < 48*D/5000) :
      ∀ᶠ s in 𝓝 (0:ℝ), s < 48*D/5000).filter_mono nhdsWithin_le_nhds
  filter_upwards [bounds (dDecode q) rates.1 rates.2.1, cut,
    self_mem_nhdsWithin] with s z top pos
  change 0 < s at pos
  rw [quiet,sub_zero] at z
  have hr : 0 < report (samples q s) ∧ report (samples q s) < 48*D := by
    rw [samples,read_exact q s pos.le]
    constructor <;> linarith
  have first : 0 < (readPair (sampleTrace (samples q s))).1 := by
    unfold samples input sampleTrace
    change 0 < (readPair (sensor (path q s) 0 O)).1
    rw [sensor_pair q s pos.le,baseline]
    norm_num
  refine ⟨first,?_,hr⟩
  have lt := hr.2
  rw [report,localEstimate,localDrop] at lt
  by_contra! h
  have nn := div_nonpos_of_nonpos_of_nonneg h first.le
  nlinarith [mul_nonpos_of_nonneg_of_nonpos dp.le nn]

/-- Sign of the measured bias for any fixed off-threshold launch.
Timing errors may vary independently on each reading and at each s. -/
theorem robust_bias (q : ℝ) (ne : q ≠ threshold) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ u v : ℝ, |u| ≤ scale q * s → |v| ≤ scale q * s →
      (threshold < q → excess q s < timed (samples q s) u v) ∧
      (q < threshold → timed (samples q s) u v < excess q s) := by
  let g := sensitivity * (q - threshold)
  have pos : 0 < |g| := abs_pos.mpr (mul_ne_zero crossing.1.ne' (sub_ne_zero.mpr ne))
  have band := bounds (gap_rate q) (show g - |g|/2 < g by linarith)
    (show g < g + |g|/2 by linarith)
  have sp := positive_scale ne
  have cut : ∀ᶠ s in 𝓝[>] (0:ℝ), s < (1/2)/scale q :=
    (gt_mem_nhds (by positivity : 0 < (1/2)/scale q) :
      ∀ᶠ s in 𝓝 (0:ℝ), s < (1/2)/scale q).filter_mono nhdsWithin_le_nhds
  filter_upwards [band,active q,cut,self_mem_nhdsWithin] with s e ok cut' hs
  change 0 < s at hs
  simp only [quiet,excess,sub_self,sub_zero] at e
  have eq : report (samples q s) = decode (observed q s) O := read_exact q s hs.le
  rw [← eq] at e
  have half : scale q*s < 1/2 := by rw [mul_comm]; exact (lt_div_iff₀ sp).mp cut'
  have dp := background_interior.2.1
  intro u v hu hv
  have err := timing_bound (samples q s) hu hv (by linarith)
  obtain ⟨_,_,lo,hi⟩ := ok
  rw [abs_of_pos (sub_pos.mpr hi)] at err
  have suf : 2*(scale q*s)/(1-scale q*s) ≤ 4*(scale q*s) := by
    apply (div_le_iff₀ (by linarith : 0 < 1-scale q*s)).mpr
    nlinarith [mul_nonneg (mul_pos sp hs).le (sub_pos.mpr half).le]
  have tol : |timed (samples q s) u v - report (samples q s)| ≤ |g|/2*s := by
    refine err.trans ((mul_le_mul (sub_le_self _ lo.le) suf
      (div_nonneg (by positivity) (by linarith)) (by positivity)).trans ?_)
    unfold scale g
    exact le_of_eq (by field_simp; ring)
  unfold excess
  constructor
  · intro hq
    have gp : 0 < g := mul_pos crossing.1 (sub_pos.mpr hq)
    rw [abs_of_pos gp] at e tol
    linarith only [e.1,(abs_le.mp tol).1]
  · intro hq
    have gn : g < 0 := mul_neg_of_pos_of_neg crossing.1 (sub_neg.mpr hq)
    rw [abs_of_neg gn] at e tol
    linarith only [e.2,(abs_le.mp tol).2]

/-- The original opposite launches admit one strictly positive shared
relative-error allowance per signal. The errors need not agree. -/
theorem opposite :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), MaterialReadout s ∧
      ∀ u v w z : ℝ, |u| ≤ c * s → |v| ≤ c * s → |w| ≤ c * s → |z| ≤ c * s →
        excess 5 s < timed (samples 5 s) u v ∧
        timed (samples (-5) s) w z < excess (-5) s := by
  have hi := crossing.2.2
  have lo : -5 < threshold := by linarith [crossing.2.1]
  refine ⟨min (scale 5) (scale (-5)),lt_min (positive_scale hi.ne') (positive_scale lo.ne),?_⟩
  filter_upwards [material_window,robust_bias 5 hi.ne',robust_bias (-5) lo.ne,
    self_mem_nhdsWithin] with s mat left right hs
  change 0 < s at hs
  refine ⟨mat,?_⟩
  intro u v w z hu hv hw hz
  have a := mul_le_mul_of_nonneg_right (min_le_left (scale 5) (scale (-5))) hs.le
  have b := mul_le_mul_of_nonneg_right (min_le_right (scale 5) (scale (-5))) hs.le
  exact ⟨(left u v (hu.trans a) (hv.trans a)).1 hi,
    (right w z (hw.trans b) (hz.trans b)).2 lo⟩

end Dent.Inference.Timing
