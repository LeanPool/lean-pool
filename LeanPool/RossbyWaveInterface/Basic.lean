/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
/-! # Rossby wave interface: dispersion profile

Known relation, stated plainly: a barotropic
Rossby wave on a beta plane has frequency
omega = -beta * k / (k^2 + l^2 + mu), where beta
is the declared meridional gradient, k and l are
the declared zonal and meridional wavenumbers,
and mu is the declared inverse-square deformation
radius. The zonal phase speed is therefore
-beta / (k^2 + l^2 + mu), always westward, and
the zonal group velocity is
beta * (k^2 - l^2 - mu) / (k^2 + l^2 + mu)^2,
eastward for long waves and westward for short
waves. The Rossby wave record is cited
qualitatively only; no measured value is used
anywhere, and no DOI is asserted for it in this
package. Candidate: an interface of spectral
width sigma broadens the denominator in
quadrature, k^2 + l^2 + mu + sigma^2. Then the
phase stays westward at every width, the group
velocity reverses sign exactly at
sigma^2 = k^2 - l^2 - mu, and the width is read
from where the packet propagation flips. That
exact reversal threshold in the width is the
discriminator. Distinct from ToomreDiskInterface
(rotating-disk stability band) and
KelvinHelmholtzInterface (shear-layer growth):
here width is read from a propagation direction
reversal at fixed wavenumbers. Interval
feasibility built in from the start.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known Rossby
relation and the specified dynamics. No values are
assigned and no data is invented. Greg D. Partin's
C19 foundation is credited distinctly in the card
and formalization; Partin is not a coauthor and no
C19 result is used. Background: Joseph Bolle,
Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0,
distinct from this Apache-2.0 source. Exact `Rat`
throughout; squared quantities are carried
directly, no root and no floating point.
-/

namespace LeanPool.RossbyWaveInterface

public section
/-! ## Rational helpers -/

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -a := by grind
    have h3 := Rat.mul_nonneg h2 h2
    grind

theorem sq_pos_of_ne {a : Rat} (h : a ≠ 0) :
    0 < a * a := by
  have hnn := sq_nonneg a
  by_cases he : a * a = 0
  · have h2 : a = a⁻¹ * (a * a) := by grind
    rw [he] at h2
    grind
  · grind

theorem div_pos_of_pos_of_pos
    {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  rw [Rat.lt_div_iff hb]
  grind

theorem div_neg_of_neg_of_pos
    {a b : Rat} (ha : a < 0) (hb : 0 < b) :
    a / b < 0 := by
  rw [Rat.div_lt_iff hb]
  grind

theorem div_lt_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a / c < b ↔ a < b * c := by
  rw [Rat.div_lt_iff hc]

theorem lt_div_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a < b / c ↔ a * c < b := by
  rw [Rat.lt_div_iff hc]

theorem div_le_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    by_cases he : a / c = b
    · have h2 : a = b * c := by
        have h3 := congrArg (fun x => x * c) he
        rw [Rat.div_mul_cancel (by grind : c ≠ 0)] at h3
        exact h3
      grind
    · have hlt : a / c < b := by grind
      rw [Rat.div_lt_iff hc] at hlt
      grind
  · intro h
    by_cases he : a = b * c
    · have h2 : a / c = b := by
        rw [he]
        have hne : c ≠ 0 := by grind
        grind
      grind
    · have hlt : a < b * c := by grind
      have h3 := (Rat.div_lt_iff hc).mpr hlt
      grind

theorem le_div_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    by_cases he : a = b / c
    · have h2 : a * c = b := by
        rw [he]
        have hne : c ≠ 0 := by grind
        grind
      grind
    · have hlt : a < b / c := by grind
      rw [Rat.lt_div_iff hc] at hlt
      grind
  · intro h
    by_cases he : a * c = b
    · have h2 : a = b / c := by
        rw [← he]
        have hne : c ≠ 0 := by grind
        grind
      grind
    · have hlt : a * c < b := by grind
      have h3 := (Rat.lt_div_iff hc).mpr hlt
      grind

theorem div_lt_div_of_pos {a b c d : Rat} (hb : 0 < b)
    (hd : 0 < d) : a / b < c / d ↔ a * d < c * b := by
  rw [Rat.div_lt_iff hb]
  have e : c / d * b = (c * b) / d := by
    have hdne : d ≠ 0 := by grind
    grind
  rw [e, Rat.lt_div_iff hd]

theorem div_le_div_of_pos {a b c d : Rat} (hb : 0 < b)
    (hd : 0 < d) : a / b ≤ c / d ↔ a * d ≤ c * b := by
  rw [div_le_iff_of_pos hb]
  have e : c / d * b = (c * b) / d := by
    have hdne : d ≠ 0 := by grind
    grind
  rw [e, le_div_iff_of_pos hd]

theorem nat_cast_nonneg (n : Nat) : (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h]; grind

theorem nat_cast_pos {n : Nat} (hn : 0 < n) :
    (0 : Rat) < n := by
  induction n with
  | zero => omega
  | succ k _ =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h]
    have hnn := nat_cast_nonneg k
    grind

theorem exists_nat_gt (x : Rat) : ∃ n : Nat, x < n := by
  by_cases hx : x < 1
  · exact ⟨1, by grind⟩
  · have h1 : x ≤ (Rat.ceil x : Rat) := Rat.le_ceil
    have hceil : (0 : Int) ≤ Rat.ceil x := by
      by_cases hc : 0 ≤ Rat.ceil x
      · exact hc
      · have hle : Rat.ceil x ≤ -1 := by omega
        have h2 : ((Rat.ceil x : Rat)) ≤ ((-1 : Int) : Rat) :=
          Rat.intCast_le_intCast.mpr hle
        grind
    refine ⟨(Rat.ceil x).toNat + 1, ?_⟩
    have h3 : (((Rat.ceil x).toNat : Rat))
        = (Rat.ceil x : Rat) := by
      have hh : (((Rat.ceil x).toNat : Int)) = Rat.ceil x :=
        Int.toNat_of_nonneg hceil
      have h4 : (((Rat.ceil x).toNat : Rat))
          = ((((Rat.ceil x).toNat : Int)) : Rat) := rfl
      rw [h4, hh]
    have h5 : ((((Rat.ceil x).toNat + 1 : Nat)) : Rat)
        = ((Rat.ceil x).toNat : Rat) + 1 := by simp
    rw [h5, h3]
    grind

theorem mul_ne_zero_of_ne {x y : Rat}
    (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h
  have h2 : y = x⁻¹ * (x * y) := by grind
  rw [h] at h2
  grind

theorem mul_le_mul_of_nonneg_rat {a b c d : Rat}
    (h1 : a ≤ b) (h2 : c ≤ d) (ha : 0 ≤ a)
    (hc : 0 ≤ c) : a * c ≤ b * d := by
  have e1 : a * c ≤ b * c :=
    Rat.mul_le_mul_of_nonneg_right h1 hc
  have e2 : b * c ≤ b * d :=
    Rat.mul_le_mul_of_nonneg_left h2 (by grind)
  grind

theorem sq_lt_sq_of_nonneg {a b : Rat}
    (ha : 0 ≤ a) (h : a < b) : a * a < b * b := by
  have h1 : a * a ≤ a * b :=
    Rat.mul_le_mul_of_nonneg_left (by grind) ha
  have h2 : a * b < b * b :=
    Rat.mul_lt_mul_of_pos_right h (by grind)
  grind

theorem sq_le_sq_of_nonneg {a b : Rat}
    (ha : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b := by
  exact mul_le_mul_of_nonneg_rat h h ha ha

/-! ## Candidate definitions -/

/-- Spectral denominator: zonal and meridional
wavenumber squares, declared inverse-square
deformation radius, and candidate interface width
squared, added in quadrature. -/
@[expose] def denom (k l mu sigma : Rat) : Rat :=
  k * k + l * l + mu + sigma * sigma

/-- Sharp spectral denominator at zero width. -/
@[expose] def sharpDenom (k l mu : Rat) : Rat :=
  k * k + l * l + mu

/-- Rossby frequency at declared beta gradient:
minus beta times zonal wavenumber over the
broadened denominator. -/
@[expose] def omega (B k l mu sigma : Rat) : Rat :=
  -B * k / denom k l mu sigma

/-- Zonal phase speed: minus beta over the
broadened denominator, westward at every width. -/
@[expose] def phaseSpeed (B k l mu sigma : Rat) : Rat :=
  -B / denom k l mu sigma

/-- Zonal group velocity: beta times the excess of
zonal wavenumber square over the transverse part,
over the denominator squared. -/
@[expose] def groupVel (B k l mu sigma : Rat) : Rat :=
  B * (k * k - (l * l + mu + sigma * sigma))
    / (denom k l mu sigma * denom k l mu sigma)

/-- Transverse part of the denominator: everything
except the zonal wavenumber square. -/
@[expose] def transverse (l mu sigma : Rat) : Rat :=
  l * l + mu + sigma * sigma

/-- Squared-width threshold for group reversal:
zonal square minus the sharp transverse part. -/
@[expose] def thresholdSq (k l mu : Rat) : Rat :=
  k * k - (l * l + mu)

/-- Width squared recovered from a phase-speed
readout: minus beta over readout minus the sharp
denominator. -/
@[expose] def recSigmaSq (B c k l mu : Rat) : Rat :=
  -B / c - sharpDenom k l mu

/-- Beta recovered from a phase-speed readout:
minus readout times denominator. -/
@[expose] def recBeta (c k l mu sigma : Rat) : Rat :=
  -c * denom k l mu sigma

/-- Accumulated phase over n steps at fixed
readouts: n times the frequency. -/
@[expose] def phaseAccum (B k l mu sigma : Rat)
    (n : Nat) : Rat :=
  (n : Rat) * omega B k l mu sigma

/-- Accumulated packet displacement over n steps:
n times the group velocity. -/
@[expose] def packetDisp (B k l mu sigma : Rat)
    (n : Nat) : Rat :=
  (n : Rat) * groupVel B k l mu sigma

/-- Width ramp: starting width plus n declared
increments. -/
@[expose] def widthRamp (s0 d : Rat) (n : Nat) : Rat :=
  s0 + (n : Rat) * d

/-- Zonal wavenumber ramp: starting wavenumber
plus n declared increments. -/
@[expose] def waveRamp (k0 d : Rat) (n : Nat) : Rat :=
  k0 + (n : Rat) * d

/-- Accumulated frequency under a beta ramp,
defined by recursion on steps: at step n the
gradient is B + n * d. -/
@[expose] def betaRampAccum (B d k l mu sigma : Rat) :
    Nat → Rat
  | 0 => 0
  | n + 1 => betaRampAccum B d k l mu sigma n
      + omega (B + (n : Rat) * d) k l mu sigma

theorem denom_def (k l mu sigma : Rat) :
    denom k l mu sigma
      = k * k + l * l + mu + sigma * sigma := rfl

theorem sharpDenom_def (k l mu : Rat) :
    sharpDenom k l mu = k * k + l * l + mu := rfl

theorem omega_def (B k l mu sigma : Rat) :
    omega B k l mu sigma
      = -B * k / denom k l mu sigma := rfl

theorem phaseSpeed_def (B k l mu sigma : Rat) :
    phaseSpeed B k l mu sigma
      = -B / denom k l mu sigma := rfl

theorem groupVel_def (B k l mu sigma : Rat) :
    groupVel B k l mu sigma
      = B * (k * k - (l * l + mu + sigma * sigma))
        / (denom k l mu sigma
          * denom k l mu sigma) := rfl

theorem transverse_def (l mu sigma : Rat) :
    transverse l mu sigma
      = l * l + mu + sigma * sigma := rfl

theorem thresholdSq_def (k l mu : Rat) :
    thresholdSq k l mu = k * k - (l * l + mu) := rfl

theorem recSigmaSq_def (B c k l mu : Rat) :
    recSigmaSq B c k l mu
      = -B / c - sharpDenom k l mu := rfl

theorem recBeta_def (c k l mu sigma : Rat) :
    recBeta c k l mu sigma
      = -c * denom k l mu sigma := rfl

theorem phaseAccum_def (B k l mu sigma : Rat)
    (n : Nat) :
    phaseAccum B k l mu sigma n
      = (n : Rat) * omega B k l mu sigma := rfl

theorem packetDisp_def (B k l mu sigma : Rat)
    (n : Nat) :
    packetDisp B k l mu sigma n
      = (n : Rat) * groupVel B k l mu sigma := rfl

theorem widthRamp_def (s0 d : Rat) (n : Nat) :
    widthRamp s0 d n = s0 + (n : Rat) * d := rfl

theorem waveRamp_def (k0 d : Rat) (n : Nat) :
    waveRamp k0 d n = k0 + (n : Rat) * d := rfl

theorem betaRampAccum_zero (B d k l mu sigma : Rat) :
    betaRampAccum B d k l mu sigma 0 = 0 := rfl

theorem betaRampAccum_succ (B d k l mu sigma : Rat)
    (n : Nat) :
    betaRampAccum B d k l mu sigma (n + 1)
      = betaRampAccum B d k l mu sigma n
        + omega (B + (n : Rat) * d) k l mu sigma := rfl

/-! ## Denominator structure -/

theorem denom_eq_sharp_add {k l mu sigma : Rat} :
    denom k l mu sigma
      = sharpDenom k l mu + sigma * sigma := by
  unfold denom sharpDenom; grind

theorem denom_eq_zonal_add_transverse
    {k l mu sigma : Rat} :
    denom k l mu sigma
      = k * k + transverse l mu sigma := by
  unfold denom transverse; grind

theorem transverse_eq_sharp_add {l mu sigma : Rat} :
    transverse l mu sigma
      = (l * l + mu) + sigma * sigma := by
  unfold transverse; grind

theorem denom_nonneg {k l mu sigma : Rat}
    (hmu : 0 ≤ mu) : 0 ≤ denom k l mu sigma := by
  unfold denom
  have h1 := sq_nonneg k
  have h2 := sq_nonneg l
  have h3 := sq_nonneg sigma
  grind

theorem denom_pos_of_sigma {k l mu sigma : Rat}
    (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    0 < denom k l mu sigma := by
  unfold denom
  have h1 := sq_nonneg k
  have h2 := sq_nonneg l
  have h3 := sq_pos_of_ne hs
  grind

theorem denom_pos_of_k {k l mu sigma : Rat}
    (hmu : 0 ≤ mu) (hk : k ≠ 0) :
    0 < denom k l mu sigma := by
  unfold denom
  have h1 := sq_pos_of_ne hk
  have h2 := sq_nonneg l
  have h3 := sq_nonneg sigma
  grind

theorem sharpDenom_nonneg {k l mu : Rat}
    (hmu : 0 ≤ mu) : 0 ≤ sharpDenom k l mu := by
  unfold sharpDenom
  have h1 := sq_nonneg k
  have h2 := sq_nonneg l
  grind

theorem sharpDenom_pos_of_k {k l mu : Rat}
    (hmu : 0 ≤ mu) (hk : k ≠ 0) :
    0 < sharpDenom k l mu := by
  unfold sharpDenom
  have h1 := sq_pos_of_ne hk
  have h2 := sq_nonneg l
  grind

theorem transverse_nonneg {l mu sigma : Rat}
    (hmu : 0 ≤ mu) : 0 ≤ transverse l mu sigma := by
  unfold transverse
  have h1 := sq_nonneg l
  have h2 := sq_nonneg sigma
  grind

theorem transverse_pos_of_sigma {l mu sigma : Rat}
    (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    0 < transverse l mu sigma := by
  unfold transverse
  have h1 := sq_nonneg l
  have h2 := sq_pos_of_ne hs
  grind

theorem denom_gt_sharp {k l mu sigma : Rat}
    (hs : sigma ≠ 0) :
    sharpDenom k l mu < denom k l mu sigma := by
  rw [denom_eq_sharp_add]
  have h := sq_pos_of_ne hs
  grind

theorem denom_ge_sharp {k l mu sigma : Rat} :
    sharpDenom k l mu ≤ denom k l mu sigma := by
  rw [denom_eq_sharp_add]
  have h := sq_nonneg sigma
  grind

theorem denom_zero_width {k l mu : Rat} :
    denom k l mu 0 = sharpDenom k l mu := by
  unfold denom sharpDenom; grind

theorem denom_even_sigma {k l mu sigma : Rat} :
    denom k l mu (-sigma) = denom k l mu sigma := by
  unfold denom; grind

theorem denom_even_k {k l mu sigma : Rat} :
    denom (-k) l mu sigma = denom k l mu sigma := by
  unfold denom; grind

theorem denom_even_l {k l mu sigma : Rat} :
    denom k (-l) mu sigma = denom k l mu sigma := by
  unfold denom; grind

theorem denom_swap_k_l {k l mu sigma : Rat} :
    denom k l mu sigma = denom l k mu sigma := by
  unfold denom; grind

theorem thresholdSq_add_transverse_sharp
    {k l mu : Rat} :
    thresholdSq k l mu + (l * l + mu) = k * k := by
  unfold thresholdSq; grind

theorem denom_ge_zonal {k l mu sigma : Rat}
    (hmu : 0 ≤ mu) :
    k * k ≤ denom k l mu sigma := by
  unfold denom
  have h1 := sq_nonneg l
  have h2 := sq_nonneg sigma
  grind

theorem denom_ge_transverse {k l mu sigma : Rat} :
    transverse l mu sigma ≤ denom k l mu sigma := by
  rw [denom_eq_zonal_add_transverse]
  have h := sq_nonneg k
  grind

theorem denom_ge_sigma_sq {k l mu sigma : Rat}
    (hmu : 0 ≤ mu) :
    sigma * sigma ≤ denom k l mu sigma := by
  unfold denom
  have h1 := sq_nonneg k
  have h2 := sq_nonneg l
  grind

theorem denom_ge_mu {k l mu sigma : Rat} :
    mu ≤ denom k l mu sigma := by
  unfold denom
  have h1 := sq_nonneg k
  have h2 := sq_nonneg l
  have h3 := sq_nonneg sigma
  grind

/-! ## Phase speed and frequency -/

theorem phaseSpeed_neg {B k l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    phaseSpeed B k l mu sigma < 0 := by
  unfold phaseSpeed
  exact div_neg_of_neg_of_pos (by grind)
    (denom_pos_of_sigma hmu hs)

theorem phaseSpeed_ne_zero {B k l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    phaseSpeed B k l mu sigma ≠ 0 := by
  have h : phaseSpeed B k l mu sigma < 0 :=
    phaseSpeed_neg hB hmu hs
  grind

theorem omega_eq_k_mul_phase {B k l mu sigma : Rat}
    (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    omega B k l mu sigma
      = k * phaseSpeed B k l mu sigma := by
  unfold omega phaseSpeed
  have hd : denom k l mu sigma ≠ 0 := by
    have h : 0 < denom k l mu sigma :=
      denom_pos_of_sigma hmu hs
    grind
  grind

theorem omega_neg_of_k_pos {B k l mu sigma : Rat}
    (hB : 0 < B) (hk : 0 < k) (hmu : 0 ≤ mu)
    (hs : sigma ≠ 0) :
    omega B k l mu sigma < 0 := by
  rw [omega_eq_k_mul_phase hmu hs]
  have hc : phaseSpeed B k l mu sigma < 0 :=
    phaseSpeed_neg hB hmu hs
  have h := Rat.mul_pos hk (show (0:Rat)
    < -phaseSpeed B k l mu sigma by grind)
  grind

theorem omega_pos_of_k_neg {B k l mu sigma : Rat}
    (hB : 0 < B) (hk : k < 0) (hmu : 0 ≤ mu)
    (hs : sigma ≠ 0) :
    0 < omega B k l mu sigma := by
  rw [omega_eq_k_mul_phase hmu hs]
  have hc : phaseSpeed B k l mu sigma < 0 :=
    phaseSpeed_neg hB hmu hs
  have h := Rat.mul_pos (show (0:Rat) < -k by grind)
    (show (0:Rat) < -phaseSpeed B k l mu sigma
      by grind)
  grind

theorem omega_zero_k {B l mu sigma : Rat} :
    omega B 0 l mu sigma = 0 := by
  unfold omega; grind

theorem omega_eq_zero_iff {B k l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    omega B k l mu sigma = 0 ↔ k = 0 := by
  constructor
  · intro h
    by_cases hk : k = 0
    · exact hk
    · rw [omega_eq_k_mul_phase hmu hs] at h
      have hc : phaseSpeed B k l mu sigma ≠ 0 :=
        phaseSpeed_ne_zero hB hmu hs
      have h2 : k = k * phaseSpeed B k l mu sigma
          / phaseSpeed B k l mu sigma := by grind
      rw [h] at h2
      grind
  · intro h
    rw [h]
    exact omega_zero_k

theorem omega_odd_k {B k l mu sigma : Rat} :
    omega B (-k) l mu sigma
      = -omega B k l mu sigma := by
  unfold omega
  rw [denom_even_k]
  grind

theorem phaseSpeed_even_k {B k l mu sigma : Rat} :
    phaseSpeed B (-k) l mu sigma
      = phaseSpeed B k l mu sigma := by
  unfold phaseSpeed
  rw [denom_even_k]

theorem phaseSpeed_even_sigma {B k l mu sigma : Rat} :
    phaseSpeed B k l mu (-sigma)
      = phaseSpeed B k l mu sigma := by
  unfold phaseSpeed
  rw [denom_even_sigma]

theorem omega_even_sigma {B k l mu sigma : Rat} :
    omega B k l mu (-sigma)
      = omega B k l mu sigma := by
  unfold omega
  rw [denom_even_sigma]

theorem phaseSpeed_mul_denom {B k l mu sigma : Rat}
    (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    phaseSpeed B k l mu sigma * denom k l mu sigma
      = -B := by
  unfold phaseSpeed
  have hd : denom k l mu sigma ≠ 0 := by
    have h : 0 < denom k l mu sigma :=
      denom_pos_of_sigma hmu hs
    grind
  grind

theorem neg_phaseSpeed_mul_denom
    {B k l mu sigma : Rat}
    (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    -phaseSpeed B k l mu sigma * denom k l mu sigma
      = B := by
  have h : phaseSpeed B k l mu sigma
        * denom k l mu sigma = -B :=
    phaseSpeed_mul_denom hmu hs
  grind

theorem phaseSpeed_eq_of_denom_eq
    {B k l mu s1 s2 : Rat}
    (h : denom k l mu s1 = denom k l mu s2) :
    phaseSpeed B k l mu s1
      = phaseSpeed B k l mu s2 := by
  unfold phaseSpeed
  rw [h]

theorem phaseSpeed_sharp {B k l mu : Rat} :
    phaseSpeed B k l mu 0
      = -B / sharpDenom k l mu := by
  unfold phaseSpeed
  rw [denom_zero_width]

theorem phaseSpeed_gt_sharp {B k l mu sigma : Rat}
    (hB : 0 < B) (hk : k ≠ 0) (hmu : 0 ≤ mu)
    (hs : sigma ≠ 0) :
    phaseSpeed B k l mu 0
      < phaseSpeed B k l mu sigma := by
  unfold phaseSpeed
  rw [denom_zero_width]
  have hsharp : 0 < sharpDenom k l mu :=
    sharpDenom_pos_of_k hmu hk
  have hden : 0 < denom k l mu sigma :=
    denom_pos_of_sigma hmu hs
  rw [div_lt_div_of_pos hsharp hden]
  have hgt := denom_gt_sharp (k := k) (l := l)
    (mu := mu) hs
  have h := Rat.mul_lt_mul_of_pos_left hgt hB
  grind

theorem phaseSpeed_diff_sharp {B k l mu sigma : Rat}
    (hk : k ≠ 0) (hmu : 0 ≤ mu) (_hs : sigma ≠ 0) :
    phaseSpeed B k l mu sigma
        - phaseSpeed B k l mu 0
      = B * (sigma * sigma)
        / (sharpDenom k l mu * denom k l mu sigma) := by
  unfold phaseSpeed
  rw [denom_zero_width, denom_eq_sharp_add]
  have hsharp : sharpDenom k l mu ≠ 0 := by
    have h : 0 < sharpDenom k l mu :=
      sharpDenom_pos_of_k hmu hk
    grind
  have hden : sharpDenom k l mu + sigma * sigma ≠ 0 := by
    have h1 : 0 < sharpDenom k l mu :=
      sharpDenom_pos_of_k hmu hk
    have h2 := sq_nonneg sigma
    grind
  grind

theorem phaseSpeed_half_at_equal {B k l mu sigma : Rat}
    (h : sigma * sigma = sharpDenom k l mu) :
    phaseSpeed B k l mu sigma
      = phaseSpeed B k l mu 0 / 2 := by
  unfold phaseSpeed
  rw [denom_zero_width, denom_eq_sharp_add, h]
  by_cases hd : sharpDenom k l mu = 0
  · rw [hd]
    grind
  · grind

theorem neg_phaseSpeed_le {B k l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    -phaseSpeed B k l mu sigma
      ≤ B / (sigma * sigma) := by
  unfold phaseSpeed
  have hden : 0 < denom k l mu sigma :=
    denom_pos_of_sigma hmu hs
  have hsq : 0 < sigma * sigma := sq_pos_of_ne hs
  have hge : sigma * sigma ≤ denom k l mu sigma :=
    denom_ge_sigma_sq hmu
  rw [show -(-B / denom k l mu sigma)
      = B / denom k l mu sigma by grind]
  rw [div_le_div_of_pos hden hsq]
  have h := Rat.mul_le_mul_of_nonneg_left hge
    (by grind : (0:Rat) ≤ B)
  grind

theorem omega_sq_le {B k l mu sigma : Rat}
    (_hmu : 0 ≤ mu) (_hs : sigma ≠ 0)
    (ht : 0 < transverse l mu sigma) :
    omega B k l mu sigma * omega B k l mu sigma
      ≤ B * B / (4 * transverse l mu sigma) := by
  unfold omega
  rw [denom_eq_zonal_add_transverse]
  have hD : (0:Rat) < k * k + transverse l mu sigma := by
    have h1 := sq_nonneg k
    grind
  have hgap : 0 ≤ (k * k - transverse l mu sigma)
      * (k * k - transverse l mu sigma) :=
    sq_nonneg _
  have hkey : 4 * (k * k) * transverse l mu sigma
      ≤ (k * k + transverse l mu sigma)
        * (k * k + transverse l mu sigma) := by
    grind
  have hsq : (-B * k / (k * k + transverse l mu sigma))
        * (-B * k / (k * k + transverse l mu sigma))
      = (B * B) * (k * k)
        / ((k * k + transverse l mu sigma)
          * (k * k + transverse l mu sigma)) := by
    have hne : k * k + transverse l mu sigma ≠ 0 := by
      grind
    grind
  rw [hsq, div_le_div_of_pos (Rat.mul_pos hD hD)
    (Rat.mul_pos (by grind : (0:Rat) < 4) ht)]
  have hB2 := sq_nonneg B
  have h := Rat.mul_le_mul_of_nonneg_left hkey hB2
  grind

theorem omega_sq_eq_bound_iff {B k l mu sigma : Rat}
    (hB : 0 < B) (_hmu : 0 ≤ mu) (_hs : sigma ≠ 0)
    (ht : 0 < transverse l mu sigma) :
    omega B k l mu sigma * omega B k l mu sigma
        = B * B / (4 * transverse l mu sigma)
      ↔ k * k = transverse l mu sigma := by
  unfold omega
  rw [denom_eq_zonal_add_transverse]
  have hD : (0:Rat) < k * k + transverse l mu sigma := by
    have h1 := sq_nonneg k
    grind
  have hsq : (-B * k / (k * k + transverse l mu sigma))
        * (-B * k / (k * k + transverse l mu sigma))
      = (B * B) * (k * k)
        / ((k * k + transverse l mu sigma)
          * (k * k + transverse l mu sigma)) := by
    have hne : k * k + transverse l mu sigma ≠ 0 := by
      grind
    grind
  rw [hsq]
  constructor
  · intro h
    have h2 : (B * B) * (k * k)
          * (4 * transverse l mu sigma)
        = B * B * ((k * k + transverse l mu sigma)
          * (k * k + transverse l mu sigma)) := by
      have h3 := congrArg
        (fun x => x * ((k * k + transverse l mu sigma)
          * (k * k + transverse l mu sigma)
          * (4 * transverse l mu sigma))) h
      have hne1 : (k * k + transverse l mu sigma)
          * (k * k + transverse l mu sigma) ≠ 0 :=
        mul_ne_zero_of_ne (by grind) (by grind)
      have hne2 : 4 * transverse l mu sigma ≠ 0 :=
        mul_ne_zero_of_ne (by grind) (by grind)
      grind
    have hB2 : B * B ≠ 0 := mul_ne_zero_of_ne
      (by grind) (by grind)
    have h4 : (k * k) * (4 * transverse l mu sigma)
        = (k * k + transverse l mu sigma)
          * (k * k + transverse l mu sigma) := by
      have h5 : (B * B)
            * ((k * k) * (4 * transverse l mu sigma))
          = (B * B) * ((k * k + transverse l mu sigma)
            * (k * k + transverse l mu sigma)) := by
        grind
      have h6 : (k * k) * (4 * transverse l mu sigma)
          = (B * B)⁻¹ * ((B * B)
            * ((k * k) * (4 * transverse l mu sigma))) := by
        grind
      rw [h5] at h6
      grind
    have hgap : (k * k - transverse l mu sigma)
        * (k * k - transverse l mu sigma) = 0 := by
      grind
    by_cases hgoal : k * k = transverse l mu sigma
    · exact hgoal
    · have hpos := sq_pos_of_ne
        (show k * k - transverse l mu sigma ≠ 0 by
          grind)
      grind
  · intro h
    rw [h]
    have hne : transverse l mu sigma ≠ 0 := by grind
    grind

/-! ## Group velocity -/

theorem groupVel_even_sigma {B k l mu sigma : Rat} :
    groupVel B k l mu (-sigma)
      = groupVel B k l mu sigma := by
  unfold groupVel
  rw [denom_even_sigma]
  grind

theorem groupVel_even_k {B k l mu sigma : Rat} :
    groupVel B (-k) l mu sigma
      = groupVel B k l mu sigma := by
  unfold groupVel
  rw [denom_even_k]
  grind

theorem groupVel_sub_phase {B k l mu sigma : Rat}
    (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    groupVel B k l mu sigma
        - phaseSpeed B k l mu sigma
      = 2 * B * (k * k)
        / (denom k l mu sigma
          * denom k l mu sigma) := by
  unfold groupVel phaseSpeed denom
  have hd : k * k + l * l + mu + sigma * sigma ≠ 0 := by
    have h := denom_pos_of_sigma (k := k) (l := l)
      (mu := mu) hmu hs
    unfold denom at h
    grind
  grind

theorem groupVel_add_phase {B k l mu sigma : Rat}
    (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    groupVel B k l mu sigma
        + phaseSpeed B k l mu sigma
      = -2 * B * transverse l mu sigma
        / (denom k l mu sigma
          * denom k l mu sigma) := by
  unfold groupVel phaseSpeed denom transverse
  have hd : k * k + l * l + mu + sigma * sigma ≠ 0 := by
    have h := denom_pos_of_sigma (k := k) (l := l)
      (mu := mu) hmu hs
    unfold denom at h
    grind
  grind

theorem phase_lt_group {B k l mu sigma : Rat}
    (hB : 0 < B) (hk : k ≠ 0) (hmu : 0 ≤ mu)
    (hs : sigma ≠ 0) :
    phaseSpeed B k l mu sigma
      < groupVel B k l mu sigma := by
  have h := groupVel_sub_phase (B := B) (k := k)
    (l := l) (mu := mu) (sigma := sigma) hmu hs
  have hpos : (0:Rat) < 2 * B * (k * k)
      / (denom k l mu sigma * denom k l mu sigma) := by
    apply div_pos_of_pos_of_pos
    · have h1 := sq_pos_of_ne hk
      have h2 := Rat.mul_pos hB h1
      grind
    · have hd : 0 < denom k l mu sigma :=
        denom_pos_of_sigma hmu hs
      exact Rat.mul_pos hd hd
  grind

theorem group_lt_neg_phase {B k l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    groupVel B k l mu sigma
      < -phaseSpeed B k l mu sigma := by
  have h := groupVel_add_phase (B := B) (k := k)
    (l := l) (mu := mu) (sigma := sigma) hmu hs
  have ht := transverse_pos_of_sigma (l := l)
    (mu := mu) hmu hs
  have hneg : -2 * B * transverse l mu sigma
        / (denom k l mu sigma * denom k l mu sigma)
      < 0 := by
    apply div_neg_of_neg_of_pos
    · have h1 := Rat.mul_pos hB ht
      grind
    · have hd : 0 < denom k l mu sigma :=
        denom_pos_of_sigma hmu hs
      exact Rat.mul_pos hd hd
  grind

theorem group_between_phase {B k l mu sigma : Rat}
    (hB : 0 < B) (hk : k ≠ 0) (hmu : 0 ≤ mu)
    (hs : sigma ≠ 0) :
    phaseSpeed B k l mu sigma
        < groupVel B k l mu sigma
      ∧ groupVel B k l mu sigma
        < -phaseSpeed B k l mu sigma :=
  ⟨phase_lt_group hB hk hmu hs,
    group_lt_neg_phase hB hmu hs⟩

theorem groupVel_pos_iff {B k l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    0 < groupVel B k l mu sigma
      ↔ sigma * sigma < thresholdSq k l mu := by
  unfold groupVel thresholdSq
  have hd := denom_pos_of_sigma (k := k) (l := l)
    (mu := mu) hmu hs
  rw [lt_div_iff_of_pos (Rat.mul_pos hd hd)]
  constructor
  · intro h
    by_cases hgoal : sigma * sigma
        < k * k - (l * l + mu)
    · exact hgoal
    · have h2 : k * k - (l * l + mu + sigma * sigma)
          ≤ 0 := by grind
      have h3 : B * (k * k
            - (l * l + mu + sigma * sigma)) ≤ 0 := by
        have h4 := Rat.mul_le_mul_of_nonneg_left h2
          (by grind : (0:Rat) ≤ B)
        grind
      grind
  · intro h
    have h2 : (0:Rat)
        < k * k - (l * l + mu + sigma * sigma) := by
      grind
    have h3 := Rat.mul_pos hB h2
    grind

theorem groupVel_eq_zero_iff {B k l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    groupVel B k l mu sigma = 0
      ↔ sigma * sigma = thresholdSq k l mu := by
  unfold groupVel thresholdSq
  have hd : denom k l mu sigma
      * denom k l mu sigma ≠ 0 :=
    mul_ne_zero_of_ne
      (by have h : 0 < denom k l mu sigma :=
        denom_pos_of_sigma hmu hs; grind)
      (by have h : 0 < denom k l mu sigma :=
        denom_pos_of_sigma hmu hs; grind)
  constructor
  · intro h
    have h2 : B * (k * k - (l * l + mu + sigma * sigma))
        = 0 := by
      have h3 := congrArg
        (fun x => x * (denom k l mu sigma
          * denom k l mu sigma)) h
      grind
    by_cases hgoal : sigma * sigma
        = k * k - (l * l + mu)
    · exact hgoal
    · have h4 : k * k - (l * l + mu + sigma * sigma)
          ≠ 0 := by grind
      have h5 := mul_ne_zero_of_ne (by grind : B ≠ 0) h4
      grind
  · intro h
    have h2 : k * k - (l * l + mu + sigma * sigma)
        = 0 := by grind
    rw [h2]
    grind

theorem groupVel_neg_iff {B k l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    groupVel B k l mu sigma < 0
      ↔ thresholdSq k l mu < sigma * sigma := by
  unfold groupVel thresholdSq
  have hd := denom_pos_of_sigma (k := k) (l := l)
    (mu := mu) hmu hs
  rw [div_lt_iff_of_pos (Rat.mul_pos hd hd)]
  constructor
  · intro h
    by_cases hgoal : k * k - (l * l + mu)
        < sigma * sigma
    · exact hgoal
    · have h2 : (0:Rat)
          ≤ k * k - (l * l + mu + sigma * sigma) := by
        grind
      have h3 := Rat.mul_nonneg
        (by grind : (0:Rat) ≤ B) h2
      grind
  · intro h
    have h2 : k * k - (l * l + mu + sigma * sigma)
        < 0 := by grind
    have h3 : B * (k * k - (l * l + mu + sigma * sigma))
        < 0 := by
      have h4 := Rat.mul_pos hB
        (show (0:Rat)
          < -(k * k - (l * l + mu + sigma * sigma))
          by grind)
      grind
    grind

theorem groupVel_pos_of_long {B k l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : sigma ≠ 0)
    (h : sigma * sigma < thresholdSq k l mu) :
    0 < groupVel B k l mu sigma :=
  (groupVel_pos_iff hB hmu hs).mpr h

theorem groupVel_neg_of_wide {B k l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : sigma ≠ 0)
    (h : thresholdSq k l mu < sigma * sigma) :
    groupVel B k l mu sigma < 0 :=
  (groupVel_neg_iff hB hmu hs).mpr h

theorem thresholdSq_pos_iff {k l mu : Rat} :
    0 < thresholdSq k l mu
      ↔ l * l + mu < k * k := by
  unfold thresholdSq; grind

theorem groupVel_sharp_pos_iff {B k l mu : Rat}
    (hB : 0 < B) (hk : k ≠ 0) (hmu : 0 ≤ mu) :
    0 < groupVel B k l mu 0
      ↔ l * l + mu < k * k := by
  unfold groupVel
  have hd := denom_pos_of_k (l := l) (mu := mu)
    (sigma := (0:Rat)) hmu hk
  rw [lt_div_iff_of_pos (Rat.mul_pos hd hd)]
  constructor
  · intro h
    by_cases hgoal : l * l + mu < k * k
    · exact hgoal
    · have h2 : k * k - (l * l + mu + 0 * 0) ≤ 0 := by
        grind
      have h3 := Rat.mul_le_mul_of_nonneg_left h2
        (by grind : (0:Rat) ≤ B)
      grind
  · intro h
    have h2 : (0:Rat) < k * k - (l * l + mu + 0 * 0) := by
      grind
    have h3 := Rat.mul_pos hB h2
    grind

theorem groupVel_at_zero_k {B l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    groupVel B 0 l mu sigma < 0 := by
  apply groupVel_neg_of_wide hB hmu hs
  unfold thresholdSq
  have h1 := sq_nonneg l
  have h2 := sq_pos_of_ne hs
  grind

theorem groupVel_eq_neg_phase_of_transverse_zero
    {B k : Rat} (hk : k ≠ 0) :
    groupVel B k 0 0 0 = -phaseSpeed B k 0 0 0 := by
  unfold groupVel phaseSpeed denom
  have hne : k * k ≠ 0 := mul_ne_zero_of_ne hk hk
  grind

/-! ## Cross-readout recovery -/

theorem sq_eq_sq_of_pos {a b : Rat}
    (ha : 0 < a) (hb : 0 < b) (h : a * a = b * b) :
    a = b := by
  by_cases he : a = b
  · exact he
  · have hfact : (a - b) * (a + b) = 0 := by grind
    have hsum : a + b ≠ 0 := by grind
    have hdiff : a - b ≠ 0 := by grind
    have hne := mul_ne_zero_of_ne hdiff hsum
    grind

theorem lt_of_sq_lt_sq_of_nonneg {a b : Rat}
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a < b * b) :
    a < b := by
  by_cases he : a < b
  · exact he
  · have hle : b ≤ a := by grind
    have h2 := sq_le_sq_of_nonneg hb hle
    grind

theorem recSigmaSq_phase {B k l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    recSigmaSq B (phaseSpeed B k l mu sigma) k l mu
      = sigma * sigma := by
  unfold recSigmaSq phaseSpeed denom sharpDenom
  have hd : k * k + l * l + mu + sigma * sigma ≠ 0 := by
    have h : 0 < denom k l mu sigma :=
      denom_pos_of_sigma hmu hs
    unfold denom at h
    grind
  have hBne : B ≠ 0 := by grind
  grind

theorem recBeta_phase {B k l mu sigma : Rat}
    (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    recBeta (phaseSpeed B k l mu sigma) k l mu sigma
      = B := by
  unfold recBeta phaseSpeed
  have hd : denom k l mu sigma ≠ 0 := by
    have h : 0 < denom k l mu sigma :=
      denom_pos_of_sigma hmu hs
    grind
  grind

theorem phaseSpeed_eq_iff_rec {B c k l mu sigma : Rat}
    (hB : 0 < B) (hc : c ≠ 0) (hmu : 0 ≤ mu)
    (hs : sigma ≠ 0) :
    phaseSpeed B k l mu sigma = c
      ↔ recSigmaSq B c k l mu = sigma * sigma := by
  constructor
  · intro h
    rw [← h]
    exact recSigmaSq_phase hB hmu hs
  · intro h
    unfold recSigmaSq sharpDenom at h
    unfold phaseSpeed denom
    have hd : k * k + l * l + mu + sigma * sigma
        ≠ 0 := by
      have hpos : 0 < denom k l mu sigma :=
        denom_pos_of_sigma hmu hs
      unfold denom at hpos
      grind
    have hBne : B ≠ 0 := by grind
    grind

theorem recSigmaSq_two_wavenumbers
    {B k1 k2 l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    recSigmaSq B (phaseSpeed B k1 l mu sigma) k1 l mu
      = recSigmaSq B (phaseSpeed B k2 l mu sigma)
        k2 l mu := by
  rw [recSigmaSq_phase hB hmu hs,
    recSigmaSq_phase hB hmu hs]

theorem two_wavenumber_identity
    {B k1 k2 l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    -B / phaseSpeed B k1 l mu sigma
        - (-B / phaseSpeed B k2 l mu sigma)
      = k1 * k1 - k2 * k2 := by
  have h1 := recSigmaSq_phase (B := B) (k := k1)
    (l := l) (mu := mu) (sigma := sigma) hB hmu hs
  have h2 := recSigmaSq_phase (B := B) (k := k2)
    (l := l) (mu := mu) (sigma := sigma) hB hmu hs
  unfold recSigmaSq sharpDenom at h1 h2
  grind

theorem phaseSpeed_beta_ratio
    {B1 B2 k l mu sigma : Rat}
    (hB1 : B1 ≠ 0) (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    phaseSpeed B2 k l mu sigma
        / phaseSpeed B1 k l mu sigma
      = B2 / B1 := by
  unfold phaseSpeed
  have hd : denom k l mu sigma ≠ 0 := by
    have h : 0 < denom k l mu sigma :=
      denom_pos_of_sigma hmu hs
    grind
  grind

theorem omega_beta_ratio
    {B1 B2 k l mu sigma : Rat}
    (hB1 : B1 ≠ 0) (hk : k ≠ 0) (hmu : 0 ≤ mu)
    (hs : sigma ≠ 0) :
    omega B2 k l mu sigma / omega B1 k l mu sigma
      = B2 / B1 := by
  unfold omega
  have hd : denom k l mu sigma ≠ 0 := by
    have h : 0 < denom k l mu sigma :=
      denom_pos_of_sigma hmu hs
    grind
  grind

theorem omega_k_ratio
    {B k1 k2 l mu sigma : Rat}
    (hB : B ≠ 0) (hk1 : k1 ≠ 0) (hmu : 0 ≤ mu)
    (hs : sigma ≠ 0)
    (hden : denom k1 l mu sigma
      = denom k2 l mu sigma) :
    omega B k2 l mu sigma / omega B k1 l mu sigma
      = k2 / k1 := by
  unfold omega
  rw [← hden]
  have hd : denom k1 l mu sigma ≠ 0 := by
    have h : 0 < denom k1 l mu sigma :=
      denom_pos_of_sigma hmu hs
    grind
  grind

theorem recBeta_eq_of_phase {B c k l mu sigma : Rat}
    (h : phaseSpeed B k l mu sigma = c)
    (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    recBeta c k l mu sigma = B := by
  rw [← h]
  exact recBeta_phase hmu hs

theorem beta_eq_of_phase_eq
    {B1 B2 k l mu sigma : Rat}
    (hmu : 0 ≤ mu) (hs : sigma ≠ 0)
    (h : phaseSpeed B1 k l mu sigma
      = phaseSpeed B2 k l mu sigma) :
    B1 = B2 := by
  have h1 := recBeta_phase (B := B1) (k := k) (l := l)
    (mu := mu) (sigma := sigma) hmu hs
  have h2 := recBeta_phase (B := B2) (k := k) (l := l)
    (mu := mu) (sigma := sigma) hmu hs
  rw [h] at h1
  grind

/-! ## Width identification and monotonicity -/

theorem denom_lt_of_sigma_lt {k l mu s1 s2 : Rat}
    (hs1 : 0 ≤ s1) (h : s1 < s2) :
    denom k l mu s1 < denom k l mu s2 := by
  unfold denom
  have hsq := sq_lt_sq_of_nonneg hs1 h
  grind

theorem denom_le_of_sigma_le {k l mu s1 s2 : Rat}
    (hs1 : 0 ≤ s1) (h : s1 ≤ s2) :
    denom k l mu s1 ≤ denom k l mu s2 := by
  unfold denom
  have hsq := sq_le_sq_of_nonneg hs1 h
  grind

theorem denom_eq_iff_sigma_sq_eq {k l mu s1 s2 : Rat} :
    denom k l mu s1 = denom k l mu s2
      ↔ s1 * s1 = s2 * s2 := by
  unfold denom
  constructor <;> intro h <;> grind

theorem phaseSpeed_mono_sigma {B k l mu s1 s2 : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu)
    (hs1 : 0 < s1) (h : s1 < s2) :
    phaseSpeed B k l mu s1
      < phaseSpeed B k l mu s2 := by
  unfold phaseSpeed
  have hd1 : 0 < denom k l mu s1 :=
    denom_pos_of_sigma hmu (by grind)
  have hd2 : 0 < denom k l mu s2 :=
    denom_pos_of_sigma hmu (by grind)
  rw [div_lt_div_of_pos hd1 hd2]
  have hden := denom_lt_of_sigma_lt (k := k) (l := l)
    (mu := mu) (by grind : (0:Rat) ≤ s1) h
  have hmul := Rat.mul_lt_mul_of_pos_left hden hB
  grind

theorem phaseSpeed_inj_sigma {B k l mu s1 s2 : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu)
    (hs1 : 0 < s1) (hs2 : 0 < s2)
    (h : phaseSpeed B k l mu s1
      = phaseSpeed B k l mu s2) :
    s1 = s2 := by
  have hrec1 := recSigmaSq_phase (B := B) (k := k)
    (l := l) (mu := mu) (sigma := s1) hB hmu
    (by grind)
  have hrec2 := recSigmaSq_phase (B := B) (k := k)
    (l := l) (mu := mu) (sigma := s2) hB hmu
    (by grind)
  rw [h] at hrec1
  have hsq : s1 * s1 = s2 * s2 := by grind
  exact sq_eq_sq_of_pos hs1 hs2 hsq

theorem omega_inj_sigma {B k l mu s1 s2 : Rat}
    (hB : 0 < B) (hk : k ≠ 0) (hmu : 0 ≤ mu)
    (hs1 : 0 < s1) (hs2 : 0 < s2)
    (h : omega B k l mu s1 = omega B k l mu s2) :
    s1 = s2 := by
  rw [omega_eq_k_mul_phase hmu (by grind : s1 ≠ 0),
    omega_eq_k_mul_phase hmu (by grind : s2 ≠ 0)] at h
  have hphase : phaseSpeed B k l mu s1
      = phaseSpeed B k l mu s2 := by
    have h2 : phaseSpeed B k l mu s1
        = (k * phaseSpeed B k l mu s1) / k := by grind
    rw [h] at h2
    have h3 : (k * phaseSpeed B k l mu s2) / k
        = phaseSpeed B k l mu s2 := by grind
    grind
  exact phaseSpeed_inj_sigma hB hmu hs1 hs2 hphase

theorem phaseSpeed_mono_mu {B k l mu1 mu2 sigma : Rat}
    (hB : 0 < B) (hmu1 : 0 ≤ mu1) (hs : sigma ≠ 0)
    (h : mu1 < mu2) :
    phaseSpeed B k l mu1 sigma
      < phaseSpeed B k l mu2 sigma := by
  unfold phaseSpeed denom
  have hd1 : (0:Rat)
      < k * k + l * l + mu1 + sigma * sigma := by
    have hpos : 0 < denom k l mu1 sigma :=
      denom_pos_of_sigma hmu1 hs
    unfold denom at hpos
    exact hpos
  have hd2 : (0:Rat)
      < k * k + l * l + mu2 + sigma * sigma := by
    grind
  rw [div_lt_div_of_pos hd1 hd2]
  have hmul := Rat.mul_lt_mul_of_pos_left
    (show k * k + l * l + mu1 + sigma * sigma
      < k * k + l * l + mu2 + sigma * sigma by grind) hB
  grind

theorem phaseSpeed_antitone_beta
    {B1 B2 k l mu sigma : Rat}
    (hmu : 0 ≤ mu) (hs : sigma ≠ 0) (h : B1 < B2) :
    phaseSpeed B2 k l mu sigma
      < phaseSpeed B1 k l mu sigma := by
  unfold phaseSpeed
  have hd : 0 < denom k l mu sigma :=
    denom_pos_of_sigma hmu hs
  rw [div_lt_div_of_pos hd hd]
  have hmul := Rat.mul_lt_mul_of_pos_right h hd
  grind

theorem phaseSpeed_mono_k_sq {B k1 k2 l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : sigma ≠ 0)
    (h : k1 * k1 < k2 * k2) :
    phaseSpeed B k1 l mu sigma
      < phaseSpeed B k2 l mu sigma := by
  unfold phaseSpeed denom
  have hd1 : (0:Rat)
      < k1 * k1 + l * l + mu + sigma * sigma := by
    have hpos : 0 < denom k1 l mu sigma :=
      denom_pos_of_sigma hmu hs
    unfold denom at hpos
    exact hpos
  have hd2 : (0:Rat)
      < k2 * k2 + l * l + mu + sigma * sigma := by
    grind
  rw [div_lt_div_of_pos hd1 hd2]
  have hmul := Rat.mul_lt_mul_of_pos_left
    (show k1 * k1 + l * l + mu + sigma * sigma
      < k2 * k2 + l * l + mu + sigma * sigma by grind) hB
  grind

theorem phaseSpeed_mono_l_sq {B k l1 l2 mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : sigma ≠ 0)
    (h : l1 * l1 < l2 * l2) :
    phaseSpeed B k l1 mu sigma
      < phaseSpeed B k l2 mu sigma := by
  unfold phaseSpeed denom
  have hd1 : (0:Rat)
      < k * k + l1 * l1 + mu + sigma * sigma := by
    have hpos : 0 < denom k l1 mu sigma :=
      denom_pos_of_sigma hmu hs
    unfold denom at hpos
    exact hpos
  have hd2 : (0:Rat)
      < k * k + l2 * l2 + mu + sigma * sigma := by
    grind
  rw [div_lt_div_of_pos hd1 hd2]
  have hmul := Rat.mul_lt_mul_of_pos_left
    (show k * k + l1 * l1 + mu + sigma * sigma
      < k * k + l2 * l2 + mu + sigma * sigma by grind) hB
  grind

theorem recSigmaSq_mono_readout {B c1 c2 k l mu : Rat}
    (hB : 0 < B) (hc2 : c2 < 0) (h : c1 < c2) :
    recSigmaSq B c1 k l mu
      < recSigmaSq B c2 k l mu := by
  unfold recSigmaSq
  have e1 : -B / c1 = B / (-c1) := by
    have hne : c1 ≠ 0 := by grind
    grind
  have e2 : -B / c2 = B / (-c2) := by
    have hne : c2 ≠ 0 := by grind
    grind
  rw [e1, e2]
  have hpos1 : (0:Rat) < -c1 := by grind
  have hpos2 : (0:Rat) < -c2 := by grind
  have hlt : B / (-c1) < B / (-c2) := by
    rw [div_lt_div_of_pos hpos1 hpos2]
    have hmul := Rat.mul_lt_mul_of_pos_left
      (show -c2 < -c1 by grind) hB
    grind
  grind

theorem recSigmaSq_mono_beta {B1 B2 c k l mu : Rat}
    (hc : c < 0) (h : B1 < B2) :
    recSigmaSq B1 c k l mu
      < recSigmaSq B2 c k l mu := by
  unfold recSigmaSq
  have e1 : -B1 / c = B1 / (-c) := by
    have hne : c ≠ 0 := by grind
    grind
  have e2 : -B2 / c = B2 / (-c) := by
    have hne : c ≠ 0 := by grind
    grind
  rw [e1, e2]
  have hpos : (0:Rat) < -c := by grind
  have hlt : B1 / (-c) < B2 / (-c) := by
    rw [div_lt_div_of_pos hpos hpos]
    have hmul := Rat.mul_lt_mul_of_pos_right h hpos
    grind
  grind

theorem thresholdSq_mono_k_sq {k1 k2 l mu : Rat}
    (h : k1 * k1 < k2 * k2) :
    thresholdSq k1 l mu < thresholdSq k2 l mu := by
  unfold thresholdSq; grind

theorem thresholdSq_antitone_mu {k l mu1 mu2 : Rat}
    (h : mu1 < mu2) :
    thresholdSq k l mu2 < thresholdSq k l mu1 := by
  unfold thresholdSq; grind

theorem omega_gt_sharp_of_k_pos
    {B k l mu sigma : Rat}
    (hB : 0 < B) (hk : 0 < k) (hmu : 0 ≤ mu)
    (hs : sigma ≠ 0) :
    omega B k l mu 0 < omega B k l mu sigma := by
  rw [omega_eq_k_mul_phase hmu hs]
  have hphase : phaseSpeed B k l mu 0
        < phaseSpeed B k l mu sigma :=
    phaseSpeed_gt_sharp hB (show k ≠ 0 by grind)
      hmu hs
  have hsharp : omega B k l mu 0
      = k * phaseSpeed B k l mu 0 := by
    unfold omega phaseSpeed
    rw [denom_zero_width]
    have hd : sharpDenom k l mu ≠ 0 := by
      have hpos : 0 < sharpDenom k l mu :=
        sharpDenom_pos_of_k hmu (by grind)
      grind
    grind
  rw [hsharp]
  exact Rat.mul_lt_mul_of_pos_left hphase hk

theorem groupVel_lt_of_sigma_sq_lt
    {B k l mu s1 s2 : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu)
    (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0)
    (h1 : s1 * s1 < thresholdSq k l mu)
    (h2 : thresholdSq k l mu < s2 * s2) :
    groupVel B k l mu s2 < 0
      ∧ 0 < groupVel B k l mu s1 :=
  ⟨groupVel_neg_of_wide hB hmu hs2 h2,
    groupVel_pos_of_long hB hmu hs1 h1⟩

/-! ## Main declarations: Basic -/

theorem dispersion_profile_exact
    {B k l mu sigma : Rat}
    (hB : 0 < B) (hk : 0 < k) (hmu : 0 ≤ mu)
    (hs : 0 < sigma) :
    phaseSpeed B k l mu sigma < 0
      ∧ omega B k l mu sigma < 0
      ∧ omega B k l mu sigma
        = k * phaseSpeed B k l mu sigma
      ∧ phaseSpeed B k l mu 0
        < phaseSpeed B k l mu sigma
      ∧ phaseSpeed B k l mu sigma
          * denom k l mu sigma = -B
      ∧ omega B k l mu sigma * omega B k l mu sigma
        ≤ B * B / (4 * transverse l mu sigma)
      ∧ phaseSpeed B k l mu sigma
          < groupVel B k l mu sigma
      ∧ groupVel B k l mu sigma
          < -phaseSpeed B k l mu sigma
      ∧ recSigmaSq B (phaseSpeed B k l mu sigma)
          k l mu = sigma * sigma
      ∧ recBeta (phaseSpeed B k l mu sigma)
          k l mu sigma = B := by
  have hsne : sigma ≠ 0 := by grind
  have ht : 0 < transverse l mu sigma :=
    transverse_pos_of_sigma hmu hsne
  exact ⟨phaseSpeed_neg hB hmu hsne,
    omega_neg_of_k_pos hB hk hmu hsne,
    omega_eq_k_mul_phase hmu hsne,
    phaseSpeed_gt_sharp hB (by grind) hmu hsne,
    phaseSpeed_mul_denom hmu hsne,
    omega_sq_le hmu hsne ht,
    phase_lt_group hB (by grind) hmu hsne,
    group_lt_neg_phase hB hmu hsne,
    recSigmaSq_phase hB hmu hsne,
    recBeta_phase hmu hsne⟩

theorem phase_group_sign_exact
    {B k l mu sigma : Rat}
    (hB : 0 < B) (hk : 0 < k) (hmu : 0 ≤ mu)
    (hs : 0 < sigma) :
    phaseSpeed B k l mu sigma < 0
      ∧ omega B k l mu sigma < 0
      ∧ (0 < groupVel B k l mu sigma
        ↔ sigma * sigma < thresholdSq k l mu)
      ∧ (groupVel B k l mu sigma = 0
        ↔ sigma * sigma = thresholdSq k l mu)
      ∧ (groupVel B k l mu sigma < 0
        ↔ thresholdSq k l mu < sigma * sigma)
      ∧ (omega B k l mu sigma = 0 ↔ k = 0)
      ∧ phaseSpeed B k l mu sigma
          < groupVel B k l mu sigma
      ∧ groupVel B k l mu sigma
          < -phaseSpeed B k l mu sigma := by
  have hsne : sigma ≠ 0 := by grind
  exact ⟨phaseSpeed_neg hB hmu hsne,
    omega_neg_of_k_pos hB hk hmu hsne,
    groupVel_pos_iff hB hmu hsne,
    groupVel_eq_zero_iff hB hmu hsne,
    groupVel_neg_iff hB hmu hsne,
    omega_eq_zero_iff hB hmu hsne,
    phase_lt_group hB (by grind) hmu hsne,
    group_lt_neg_phase hB hmu hsne⟩

theorem group_reversal_threshold
    {B k l mu s1 s2 : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu)
    (hs1 : 0 < s1) (hs2 : 0 < s2)
    (h1 : s1 * s1 < thresholdSq k l mu)
    (h2 : thresholdSq k l mu < s2 * s2) :
    0 < groupVel B k l mu s1
      ∧ groupVel B k l mu s2 < 0
      ∧ phaseSpeed B k l mu s1 < 0
      ∧ phaseSpeed B k l mu s2 < 0
      ∧ s1 < s2
      ∧ phaseSpeed B k l mu s1
        < phaseSpeed B k l mu s2 := by
  have hsq : s1 * s1 < s2 * s2 := by grind
  have hlt : s1 < s2 :=
    lt_of_sq_lt_sq_of_nonneg (by grind) (by grind) hsq
  exact ⟨groupVel_pos_of_long hB hmu (by grind) h1,
    groupVel_neg_of_wide hB hmu (by grind) h2,
    phaseSpeed_neg hB hmu (by grind),
    phaseSpeed_neg hB hmu (by grind),
    hlt,
    phaseSpeed_mono_sigma hB hmu hs1 hlt⟩

theorem cross_readout_consistency
    {B k l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : 0 < sigma) :
    recSigmaSq B (phaseSpeed B k l mu sigma) k l mu
        = sigma * sigma
      ∧ recBeta (phaseSpeed B k l mu sigma)
          k l mu sigma = B
      ∧ (∀ k2 : Rat,
          recSigmaSq B (phaseSpeed B k2 l mu sigma)
              k2 l mu
            = recSigmaSq B (phaseSpeed B k l mu sigma)
              k l mu)
      ∧ (∀ k2 : Rat,
          -B / phaseSpeed B k l mu sigma
              - (-B / phaseSpeed B k2 l mu sigma)
            = k * k - k2 * k2)
      ∧ (∀ B2 : Rat, B2 ≠ 0 →
          phaseSpeed B2 k l mu sigma
              / phaseSpeed B k l mu sigma
            = B2 / B)
      ∧ omega B k l mu sigma
        = k * phaseSpeed B k l mu sigma := by
  have hsne : sigma ≠ 0 := by grind
  exact ⟨recSigmaSq_phase hB hmu hsne,
    recBeta_phase hmu hsne,
    fun k2 => recSigmaSq_two_wavenumbers hB hmu hsne,
    fun k2 => two_wavenumber_identity hB hmu hsne,
    fun B2 _hB2 => phaseSpeed_beta_ratio
      (by grind : B ≠ 0) hmu hsne,
    omega_eq_k_mul_phase hmu hsne⟩

theorem width_identification
    {B k l mu s1 s2 : Rat}
    (hB : 0 < B) (hk : k ≠ 0) (hmu : 0 ≤ mu)
    (hs1 : 0 < s1) (hs2 : 0 < s2) :
    (phaseSpeed B k l mu s1
        = phaseSpeed B k l mu s2 → s1 = s2)
      ∧ (omega B k l mu s1 = omega B k l mu s2
        → s1 = s2)
      ∧ (s1 < s2 → phaseSpeed B k l mu s1
          < phaseSpeed B k l mu s2)
      ∧ recSigmaSq B (phaseSpeed B k l mu s1) k l mu
          = s1 * s1
      ∧ recSigmaSq B (phaseSpeed B k l mu s2) k l mu
          = s2 * s2
      ∧ (s1 * s1 < thresholdSq k l mu
          → thresholdSq k l mu < s2 * s2
          → 0 < groupVel B k l mu s1
            ∧ groupVel B k l mu s2 < 0) := by
  exact ⟨fun h => phaseSpeed_inj_sigma hB hmu hs1 hs2 h,
    fun h => omega_inj_sigma hB hk hmu hs1 hs2 h,
    fun h => phaseSpeed_mono_sigma hB hmu hs1 h,
    recSigmaSq_phase hB hmu (by grind),
    recSigmaSq_phase hB hmu (by grind),
    fun h1 h2 => ⟨groupVel_pos_of_long hB hmu
        (by grind) h1,
      groupVel_neg_of_wide hB hmu (by grind) h2⟩⟩

theorem monotonicity_exact
    {B k l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : 0 < sigma) :
    (∀ s1 s2 : Rat, 0 < s1 → s1 < s2
        → phaseSpeed B k l mu s1
          < phaseSpeed B k l mu s2)
      ∧ (∀ mu1 mu2 : Rat, 0 ≤ mu1 → mu1 < mu2
          → phaseSpeed B k l mu1 sigma
            < phaseSpeed B k l mu2 sigma)
      ∧ (∀ B1 B2 : Rat, B1 < B2
          → phaseSpeed B2 k l mu sigma
            < phaseSpeed B1 k l mu sigma)
      ∧ (∀ k1 k2 : Rat, k1 * k1 < k2 * k2
          → phaseSpeed B k1 l mu sigma
            < phaseSpeed B k2 l mu sigma)
      ∧ (∀ l1 l2 : Rat, l1 * l1 < l2 * l2
          → phaseSpeed B k l1 mu sigma
            < phaseSpeed B k l2 mu sigma)
      ∧ (∀ c1 c2 : Rat, c2 < 0 → c1 < c2
          → recSigmaSq B c1 k l mu
            < recSigmaSq B c2 k l mu) := by
  have hsne : sigma ≠ 0 := by grind
  exact ⟨fun s1 s2 hs1 h =>
      phaseSpeed_mono_sigma hB hmu hs1 h,
    fun mu1 mu2 hmu1 h =>
      phaseSpeed_mono_mu hB hmu1 hsne h,
    fun B1 B2 h =>
      phaseSpeed_antitone_beta hmu hsne h,
    fun k1 k2 h =>
      phaseSpeed_mono_k_sq hB hmu hsne h,
    fun l1 l2 h =>
      phaseSpeed_mono_l_sq hB hmu hsne h,
    fun c1 c2 hc2 h =>
      recSigmaSq_mono_readout hB hc2 h⟩
