/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.NeutrinoDensityResonance.Attainment
public import LeanPool.NeutrinoDensityResonance.Basic
public import LeanPool.NeutrinoDensityResonance.Evolution
public import LeanPool.NeutrinoDensityResonance.Regimes

/-! # Width-constrained jump dynamics and physical scope

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared input.

Reviewer tie-in: `jumpBound` on its own is only a
score, `1 / (1 + gamma)`. This module ties the width
law to the population dynamics by specifying the
admissible jump fraction as half that score,
`widthJump = jumpBound gamma / 2`. Half is forced by
the dynamics, not chosen for looks: the population
step `popStep J p = p + J * (1 - 2 * p)` keeps a
population fraction inside the unit interval exactly
in the admissible range `0 ≤ J ≤ 1 / 2`, and the
width law lands strictly inside that range at every
positive width. The resulting evolution is a genuine
dynamics: closed form, complement conservation,
offset shrinking by the exact factor
`gamma / (1 + gamma)`, tolerance attainment, no exact
finite arrival, and wider interface strictly smaller
jump fraction with strictly slower offset decay.
At and past the threshold width the jump fraction is
at most one quarter, exactly.

The pair form is the proportional-transfer relaxation
of PreparedStability: one step on the pair
`(p, 1 - p)` is
`(p - t * ((p - (1 - p)) / 2), (1 - p) + t * ((p - (1 - p)) / 2))`
with transfer factor `t = 2 * J`, sum conserved and
difference multiplied by `1 - t`. That identification
is proved here in the same formula. It is stated
locally rather than imported, because
PreparedStability is not yet merged into the pool and
importing it would stack this project on an unmerged
one; when it lands, this pair step is its
`relaxStep (2 * J)` restricted to complementary
populations.

Physical-input scope is also proved, not just noted.
The signed cosine readout needs a supplied positive
rational gap whose square is the gap squared; with a
negative supplied gap the sign flips, so positivity
is load-bearing, and existence of a rational gap is
a hypothesis, not a theorem of this package.
Density recovery from a potential needs a known
nonzero coupling: at zero coupling distinct densities
give the same potential. The driven jump formula is
pure algebra and unrestricted: driving `p = 1 / 4` to
target `1` in one step requires `J = 3 / 2`, outside
the admissible range; admissibility holds exactly
when the target lies between the start and the equal
split. The ramp bracket can overshoot below zero
potential when the step exceeds the current
potential, so a physical ramp needs that extra
hypothesis. The antineutrino obstruction is scoped
to positive vacuum term and positive matter
potential: at negative vacuum term the antineutrino
channel resonates exactly, so the sign hypotheses
are sharp.

Conventional relations credited directly: the
two-flavor matter mixing relations used in Basic
(detuning, gap squared, effective mixing squared,
matter potential proportional to density, opposite
sign for antineutrinos) are the standard MSW
relations as summarized in the Particle Data Group
review of neutrino oscillations. They are credited
as conventional physics, not claimed as new. The
width adiabaticity law, the jump score, its halving
into an admissible jump fraction, the ramp, and the
population step are separate candidate model
assumptions being tested, not conventional results
and not a derived Landau-Zener probability. -/

namespace LeanPool.NeutrinoDensityResonance

public section

/-- Admissible jump fraction specified by the width
law: half the jump score. -/
@[expose] def widthJump (D s sigma delta : Rat) : Rat :=
  jumpBound (adiabaticGamma D s sigma delta) / 2

/-- Pair population step on complementary fractions. -/
@[expose] def pairPopStep (J p : Rat) : Rat × Rat :=
  (popStep J p, popStep J (1 - p))

theorem widthJump_pos {D s sigma delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hsig : 0 < sigma)
    (hdel : 0 < delta) :
    0 < widthJump D s sigma delta := by
  unfold widthJump
  have hg := gamma_pos hD hs hsig hdel
  have hb := jumpBound_pos (show (0 : Rat)
    ≤ adiabaticGamma D s sigma delta by grind)
  grind

theorem widthJump_lt_half {D s sigma delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hsig : 0 < sigma)
    (hdel : 0 < delta) :
    widthJump D s sigma delta < 1 / 2 := by
  unfold widthJump
  have hg := gamma_pos hD hs hsig hdel
  have hb := jumpBound_lt_one hg
  grind

theorem widthJump_factor {D s sigma delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hsig : 0 < sigma)
    (hdel : 0 < delta) :
    1 - 2 * widthJump D s sigma delta
      = adiabaticGamma D s sigma delta
        / (1 + adiabaticGamma D s sigma delta) := by
  unfold widthJump jumpBound
  have hg := gamma_pos hD hs hsig hdel
  have hne : (1 : Rat)
      + adiabaticGamma D s sigma delta ≠ 0 := by grind
  grind

theorem widthJump_factor_pos {D s sigma delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hsig : 0 < sigma)
    (hdel : 0 < delta) :
    0 < 1 - 2 * widthJump D s sigma delta := by
  have h := widthJump_lt_half hD hs hsig hdel
  grind

theorem widthJump_factor_lt_one {D s sigma delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hsig : 0 < sigma)
    (hdel : 0 < delta) :
    1 - 2 * widthJump D s sigma delta < 1 := by
  have h := widthJump_pos hD hs hsig hdel
  grind

theorem widthJump_antitone_sigma {D s sigma1 sigma2 delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (h1 : 0 < sigma1)
    (hdel : 0 < delta) (h : sigma1 < sigma2) :
    widthJump D s sigma2 delta
      < widthJump D s sigma1 delta := by
  unfold widthJump
  have hb := width_comparison_jump hD hs h1 hdel h
  grind

theorem widthJump_le_quarter_iff {D s sigma delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hsig : 0 < sigma)
    (hdel : 0 < delta) :
    widthJump D s sigma delta ≤ 1 / 4
      ↔ sigmaStar D s delta ≤ sigma := by
  unfold widthJump
  have hg := gamma_pos hD hs hsig hdel
  have hb : jumpBound (adiabaticGamma D s sigma delta)
        ≤ 1 / 2
      ↔ sigmaStar D s delta ≤ sigma := by
    rw [jumpBound_le_half_iff (by grind : (0 : Rat)
      ≤ adiabaticGamma D s sigma delta)]
    exact gamma_ge_one_iff hD hs hdel
  constructor <;> intro hh
  · exact hb.mp (by grind)
  · have := hb.mpr hh
    grind

theorem popStep_mem_unit {J p : Rat}
    (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1 / 2)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ popStep J p ∧ popStep J p ≤ 1 := by
  rw [popStep_eq]
  have h1 := Rat.mul_nonneg
    (show (0 : Rat) ≤ 1 - 2 * J by grind) hp0
  have h2 := Rat.mul_nonneg
    (show (0 : Rat) ≤ 1 - 2 * J by grind)
    (show (0 : Rat) ≤ 1 - p by grind)
  have h3 : (1 - 2 * J) * p ≤ 1 - 2 * J := by grind
  constructor <;> grind

theorem popIter_mem_unit {J p0 : Rat}
    (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1 / 2)
    (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (n : Nat) :
    0 ≤ popIter J p0 n ∧ popIter J p0 n ≤ 1 := by
  induction n with
  | zero => exact ⟨hp0, hp1⟩
  | succ k ih =>
    rw [popIter_succ]
    exact popStep_mem_unit hJ0 hJ1 ih.1 ih.2

theorem pairPopStep_relax_form (J p : Rat) :
    pairPopStep J p
      = (p - (2 * J) * ((p - (1 - p)) / 2),
          (1 - p) + (2 * J) * ((p - (1 - p)) / 2)) := by
  unfold pairPopStep popStep
  congr 1 <;> grind

theorem pairPopStep_sum (J p : Rat) :
    (pairPopStep J p).1 + (pairPopStep J p).2 = 1 := by
  unfold pairPopStep
  have h := popStep_complement J p
  grind

theorem pairPopStep_diff (J p : Rat) :
    (pairPopStep J p).1 - (pairPopStep J p).2
      = (1 - 2 * J) * (p - (1 - p)) := by
  unfold pairPopStep popStep
  grind

theorem driven_jump_example :
    (1 - 1 / 4 : Rat) / (1 - 2 * (1 / 4)) = 3 / 2 := by
  grind

theorem driven_jump_admissible_iff {p target : Rat}
    (hp : p < 1 / 2) :
    (0 ≤ (target - p) / (1 - 2 * p)
      ∧ (target - p) / (1 - 2 * p) ≤ 1 / 2)
      ↔ p ≤ target ∧ target ≤ 1 / 2 := by
  have hden : (0 : Rat) < 1 - 2 * p := by grind
  constructor
  · rintro ⟨h0, h1⟩
    rw [le_div_of_pos hden] at h0
    rw [div_le_of_pos hden] at h1
    constructor <;> grind
  · rintro ⟨h0, h1⟩
    constructor
    · rw [le_div_of_pos hden]
      grind
    · rw [div_le_of_pos hden]
      grind

theorem density_recovery_needs_coupling :
    matterPotential 0 1 = matterPotential 0 2
      ∧ (1 : Rat) ≠ 2 := by
  unfold matterPotential
  grind

theorem cosM_negative_gap_flips {D c A gap : Rat}
    (hgap : gap < 0) (h : A < resonancePotential D c) :
    cosM D c A gap < 0 := by
  unfold cosM
  have hdet : 0 < detuning D c A :=
    detuning_pos_iff.mpr h
  have hpos : 0 < detuning D c A / (-gap) :=
    div_pos_of_pos_of_pos hdet (by grind)
  have he : detuning D c A / gap
      = -(detuning D c A / (-gap)) := by grind
  rw [he]
  grind

theorem ramp_bracket_overshoot_negative {A0 d : Rat}
    {n : Nat} (h : rampPotential A0 d n < d) :
    rampPotential A0 d (n + 1) < 0 := by
  rw [rampPotential_succ]
  grind

theorem anti_resonates_of_neg_vacuum {D c A : Rat}
    (_hA : 0 < A) (hvac : D * c = -A) :
    detuning D c (antiPotential A) = 0 := by
  rw [anti_detuning, hvac]
  grind

/-! ## Main results: width dynamics and scope -/

theorem width_constrained_jump_dynamics {D s sigma delta
    p0 eps : Rat}
    (hD : 0 < D) (hs : 0 < s) (hsig : 0 < sigma)
    (hdel : 0 < delta) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (hp : p0 ≠ 1 / 2) (heps : 0 < eps) (n : Nat) :
    0 < widthJump D s sigma delta
      ∧ widthJump D s sigma delta < 1 / 2
      ∧ 1 - 2 * widthJump D s sigma delta
        = adiabaticGamma D s sigma delta
          / (1 + adiabaticGamma D s sigma delta)
      ∧ (widthJump D s sigma delta ≤ 1 / 4
        ↔ sigmaStar D s delta ≤ sigma)
      ∧ popIter (widthJump D s sigma delta) p0 n
        = 1 / 2 + powR
            (1 - 2 * widthJump D s sigma delta) n
            * (p0 - 1 / 2)
      ∧ popIter (widthJump D s sigma delta) p0 n
          + popIter (widthJump D s sigma delta)
              (1 - p0) n = 1
      ∧ 0 ≤ popIter (widthJump D s sigma delta) p0 n
      ∧ popIter (widthJump D s sigma delta) p0 n ≤ 1
      ∧ (∃ m : Nat,
          absR (popIter (widthJump D s sigma delta)
            p0 m - 1 / 2) < eps)
      ∧ (∀ m : Nat, 0 < m
          → popIter (widthJump D s sigma delta) p0 m
            ≠ 1 / 2)
      ∧ absR (popIter (widthJump D s sigma delta)
            p0 (n + 1) - 1 / 2)
          < absR (popIter (widthJump D s sigma delta)
            p0 n - 1 / 2) := by
  have hJ0 := widthJump_pos hD hs hsig hdel
  have hJ1 := widthJump_lt_half hD hs hsig hdel
  have hmem := popIter_mem_unit (by grind : (0 : Rat)
    ≤ widthJump D s sigma delta) (by grind) hp0 hp1 n
  refine ⟨hJ0, hJ1,
    widthJump_factor hD hs hsig hdel,
    widthJump_le_quarter_iff hD hs hsig hdel,
    popIter_closed _ p0 n,
    popIter_conservation _ p0 n,
    hmem.1, hmem.2,
    survival_tolerance hJ0 hJ1 heps,
    fun m hm => survival_never_exact hp (by grind) hm,
    popIter_offset_strict_shrink hJ0 hJ1 hp n⟩

theorem pair_relaxation_identification {D s sigma1 sigma2
    delta p : Rat}
    (hD : 0 < D) (hs : 0 < s) (h1 : 0 < sigma1)
    (hdel : 0 < delta) (hsigma : sigma1 < sigma2) :
    pairPopStep (widthJump D s sigma1 delta) p
        = (p - (2 * widthJump D s sigma1 delta)
              * ((p - (1 - p)) / 2),
            (1 - p) + (2 * widthJump D s sigma1 delta)
              * ((p - (1 - p)) / 2))
      ∧ (pairPopStep (widthJump D s sigma1 delta) p).1
          + (pairPopStep (widthJump D s sigma1 delta)
              p).2 = 1
      ∧ (pairPopStep (widthJump D s sigma1 delta) p).1
          - (pairPopStep (widthJump D s sigma1 delta)
              p).2
        = (1 - 2 * widthJump D s sigma1 delta)
            * (p - (1 - p))
      ∧ widthJump D s sigma2 delta
          < widthJump D s sigma1 delta
      ∧ 1 - 2 * widthJump D s sigma1 delta
          < 1 - 2 * widthJump D s sigma2 delta := by
  have hanti := widthJump_antitone_sigma hD hs h1 hdel
    hsigma
  refine ⟨pairPopStep_relax_form _ p,
    pairPopStep_sum _ p,
    pairPopStep_diff _ p,
    hanti, by grind⟩

theorem physical_input_scope {D c s k A gap p target A0 d
    rho : Rat} {n : Nat}
    (hD : 0 < D) (hc : 0 < c) (hs : 0 < s)
    (hgap : 0 < gap)
    (hgapSq : gap * gap = gapSq D c s A)
    (hk : k ≠ 0) (hp : p < 1 / 2) :
    0 < s ∧
    A = resonancePotential D c - cosM D c A gap * gap
      ∧ cosM D c A gap * cosM D c A gap
        = cosSqM D c s A
      ∧ (∀ gap' : Rat, gap' < 0
          → A < resonancePotential D c
          → cosM D c A gap' < 0)
      ∧ (matterPotential k rho
            = resonancePotential D c
          → rho = resonanceDensity D c k)
      ∧ matterPotential 0 1 = matterPotential 0 2
      ∧ (1 : Rat) ≠ 2
      ∧ (1 - 1 / 4 : Rat) / (1 - 2 * (1 / 4)) = 3 / 2
      ∧ ¬ (3 / 2 : Rat) ≤ 1 / 2
      ∧ ((0 ≤ (target - p) / (1 - 2 * p)
            ∧ (target - p) / (1 - 2 * p) ≤ 1 / 2)
          ↔ p ≤ target ∧ target ≤ 1 / 2)
      ∧ (rampPotential A0 d n < d
          → rampPotential A0 d (n + 1) < 0)
      ∧ (∀ A' : Rat, 0 < A' → D * c = -A'
          → detuning D c (antiPotential A') = 0)
      ∧ (∀ A' : Rat, 0 < A'
          → detuning D c (antiPotential A') ≠ 0) := by
  refine ⟨hs, potential_from_cosM (by grind),
    cosM_sq hgapSq (by grind),
    fun gap' hg' hA => cosM_negative_gap_flips hg' hA,
    fun h => by
      unfold matterPotential resonanceDensity
        resonancePotential at *
      grind,
    density_recovery_needs_coupling.1,
    density_recovery_needs_coupling.2,
    driven_jump_example,
    by grind,
    driven_jump_admissible_iff hp,
    fun h => ramp_bracket_overshoot_negative h,
    fun A' hA' hvac => anti_resonates_of_neg_vacuum
      hA' hvac,
    fun A' hA' => anti_no_resonance hD hc hA'⟩
