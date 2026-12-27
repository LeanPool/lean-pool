/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# Discrete soliton: basic definitions

Candidate model only. Claims only what Lean proves.

This project formalizes a specified model, declared
here in full: the stationary discrete nonlinear
Schrodinger equation (DNLS) for a real signed
amplitude sequence `u : Nat -> Rat` on a half-line,

  `mu * u (n+1) = -C * (u (n+2) + u n)
                    + gamma * (u (n+1))^3`

for every `n`, with coupling `C`, cubic coefficient
`gamma`, and frequency (chemical potential) `mu`.
The sign convention is fixed once and used
throughout: `gamma > 0` is called focusing and
`gamma < 0` defocusing, because at fixed `mu` a
focusing cubic term raises the on-site energy cost
of amplitude in the Hamiltonian below and supports
the bright branches proved in `Stationary`. Real
amplitudes only: a complex phase is not formalized,
and `|u|^2 * u` is `u^3` for signed real `u`, which
is why no absolute value appears. All arithmetic is
exact over `Rat`; no floating point and no Mathlib.
Squared amplitudes are carried as squares: existence
statements are about a positive squared amplitude
`s` with `gamma * s = mu + C` and the like, never
about a square root, which `Rat` does not supply.

Background records: Joseph Bolle, main paper,
Zenodo DOI 10.5281/zenodo.24525538 (CC BY 4.0
background, distinct from this Apache-2.0 Lean
source by Joe Bolle with Kai). The C19 lattice
foundation is Greg D. Partin's construction
(c19-core), credited distinctly; Partin is not a
coauthor here, and no derivation of DNLS dynamics
from C19 is claimed. The DNLS model is a declared
candidate model for a localized lattice excitation;
whether the candidate theory's excitations obey it,
and with what `C`, `gamma`, and `mu`, is not proved
here and is fenced as such throughout.

Overlap fence, stated plainly. PreparedStability
proves stability of a prepared state under its own
splitting and relaxation dynamics; StringModes
proves linear string mode frequencies, spacing, and
oscillator energy. This project proves neither:
there is no prepared-state splitting, no relaxation
iterate, and no string tension or mode frequency
here. Its subject is the nonlinear stationary
equation itself: amplitude-width relations on the
dimer, trimer, and tail, focusing versus defocusing
existence regimes, geometric tail decay by
induction, finite-sum norm and energy identities,
the Peierls-type site-versus-bond pinning energy
difference, a reduced-model stability sign
criterion, and kill criteria. Linear tails appear
only as the `gamma = 0` comparison that locates the
band edge the nonlinear branch must leave.
-/

namespace LeanPool.DiscreteSoliton

public section

/-! ## Squares, cubes, and order helpers

Core `Rat` supplies positivity of products; the
square and monotonicity facts used throughout are
derived once here. -/

/-- Square of a signed amplitude. Norms are sums of
squares; the sign of an amplitude is separate
content and is never folded into its square. -/
@[expose] def sq (x : Rat) : Rat := x * x

/-- Cube of a signed amplitude: for real `u` the
DNLS cubic term `|u|^2 * u` is exactly `u^3`. -/
@[expose] def cube (x : Rat) : Rat := x * x * x

theorem sq_nonneg (x : Rat) : 0 ≤ sq x := by
  unfold sq
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -x := by grind
    have := Rat.mul_nonneg h2 h2
    grind

theorem sq_pos_of_ne {x : Rat} (h : x ≠ 0) :
    0 < sq x := by
  have h1 := sq_nonneg x
  unfold sq at h1 ⊢
  by_cases hlt : 0 < x * x
  · exact hlt
  · have h2 : x * x = 0 := by grind
    rw [Rat.mul_eq_zero] at h2
    grind

theorem sq_eq_zero_iff {x : Rat} :
    sq x = 0 ↔ x = 0 := by
  unfold sq
  rw [Rat.mul_eq_zero]
  grind

theorem sq_neg (x : Rat) : sq (-x) = sq x := by
  unfold sq; grind

theorem cube_neg (x : Rat) : cube (-x) = -cube x := by
  unfold cube; grind

theorem cube_eq_sq_mul (x : Rat) :
    cube x = sq x * x := by
  unfold cube sq; grind

theorem sq_cube (x : Rat) :
    sq (cube x) = sq x * sq x * sq x := by
  unfold cube sq; grind

theorem mul_le_mul_of_nonneg {a b c : Rat}
    (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc

theorem mul_lt_mul_of_pos {a b c : Rat}
    (h : a < b) (hc : 0 < c) : a * c < b * c :=
  Rat.mul_lt_mul_of_pos_right h hc

theorem mul_nonpos_of_nonpos_of_nonneg
    {a b : Rat} (ha : a ≤ 0) (hb : 0 ≤ b) :
    a * b ≤ 0 := by
  have h := Rat.mul_nonneg (show (0 : Rat) ≤ -a by grind) hb
  grind

theorem mul_neg_of_neg_of_pos {a b : Rat}
    (ha : a < 0) (hb : 0 < b) : a * b < 0 := by
  have h := Rat.mul_pos (show (0 : Rat) < -a by grind) hb
  grind

theorem mul_neg_of_pos_of_neg {a b : Rat}
    (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have h := Rat.mul_pos ha (show (0 : Rat) < -b by grind)
  grind

/-- Two-term square bound `(a + b)^2 ≤ 2 a^2 + 2 b^2`,
the workhorse for tail propagation bounds. -/
theorem sq_add_le (a b : Rat) :
    sq (a + b) ≤ 2 * sq a + 2 * sq b := by
  have h := sq_nonneg (a - b)
  unfold sq at h ⊢
  grind

/-- Three-term square bound, used for the recurrence
step where hopping, frequency, and cubic terms meet. -/
theorem sq_add_add_le (a b c : Rat) :
    sq (a + b + c)
      ≤ 3 * sq a + 3 * sq b + 3 * sq c := by
  have h1 := sq_nonneg (a - b)
  have h2 := sq_nonneg (b - c)
  have h3 := sq_nonneg (a - c)
  unfold sq at h1 h2 h3 ⊢
  grind

theorem sq_le_sq_of_nonneg_le {a b : Rat}
    (ha : 0 ≤ a) (h : a ≤ b) : sq a ≤ sq b := by
  have h1 := Rat.mul_le_mul_of_nonneg_right h ha
  have hb : 0 ≤ b := by grind
  have h2 := Rat.mul_le_mul_of_nonneg_left h hb
  unfold sq
  grind

/-- Division comparisons in the non-strict form used
throughout, derived from the strict core forms. -/
theorem le_div_of_mul_le {a b c : Rat} (hc : 0 < c)
    (h : a * c ≤ b) : a ≤ b / c := by
  by_cases hlt : b / c < a
  · rw [Rat.div_lt_iff hc] at hlt; grind
  · grind

theorem div_le_of_le_mul {a b c : Rat} (hc : 0 < c)
    (h : a ≤ b * c) : a / c ≤ b := by
  by_cases hlt : b < a / c
  · rw [Rat.lt_div_iff hc] at hlt; grind
  · grind

theorem div_pos_of_pos_of_pos {a b : Rat}
    (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.lt_div_iff hb]; grind

theorem div_neg_of_neg_of_pos {a b : Rat}
    (ha : a < 0) (hb : 0 < b) : a / b < 0 := by
  rw [Rat.div_lt_iff hb]; grind

/-! ## The specified model

Parameters are plain rationals. `C` is the hopping
coupling, `gamma` the cubic coefficient (focusing
when positive in this convention), `mu` the
stationary frequency. -/

/-- Stationary DNLS equation on the half-line,
centred at site `n + 1` so both neighbours exist.
This is the specified model; everything else in the
project is a finite chain, a dimer, a trimer, or a
tail of this equation. -/
@[expose] def statEq (C gamma mu : Rat)
    (u : Nat -> Rat) : Prop :=
  ∀ n : Nat, mu * u (n + 1)
    = -C * (u (n + 2) + u n) + gamma * cube (u (n + 1))

/-- The linear comparison equation, `gamma = 0`. Its
geometric solutions locate the band; the nonlinear
branch must leave the band, proved in `Tail`. -/
@[expose] def linEq (C mu : Rat)
    (u : Nat -> Rat) : Prop :=
  ∀ n : Nat, mu * u (n + 1) = -C * (u (n + 2) + u n)

/-- Residual at site `n + 1`: zero exactly on
solutions. Falsification criteria are stated as
residual or sign conditions, never as closeness. -/
@[expose] def statResid (C gamma mu : Rat)
    (u : Nat -> Rat) (n : Nat) : Rat :=
  mu * u (n + 1) + C * (u (n + 2) + u n)
    - gamma * cube (u (n + 1))

theorem statEq_iff_resid (C gamma mu : Rat)
    (u : Nat -> Rat) :
    statEq C gamma mu u
      ↔ ∀ n, statResid C gamma mu u n = 0 := by
  unfold statEq statResid
  constructor
  · intro h n; have := h n; grind
  · intro h n; have := h n; grind

theorem linEq_of_statEq_zero_gamma {C mu : Rat}
    {u : Nat -> Rat} (h : statEq C 0 mu u) :
    linEq C mu u := by
  intro n
  have := h n
  unfold cube at this
  grind

/-- Dimer: two sites, each the other's only
neighbour. The smallest chain with a bond, hence
the smallest chain where site-centred and
bond-centred profiles differ. -/
@[expose] def dimerEq (C gamma mu u v : Rat) : Prop :=
  mu * u = -C * v + gamma * cube u
    ∧ mu * v = -C * u + gamma * cube v

/-- Symmetric trimer `(a, b, a)` with open ends: an
end site sees one neighbour, the centre sees two.
The centre-to-end ratio carries the width. -/
@[expose] def trimerEq (C gamma mu a b : Rat) : Prop :=
  mu * a = -C * b + gamma * cube a
    ∧ mu * b = -C * (a + a) + gamma * cube b

/-- Squared amplitude of the symmetric dimer branch,
`(mu + C) / gamma`. A squared amplitude, not an
amplitude: no square root is taken or needed. -/
@[expose] def symSq (C gamma mu : Rat) : Rat :=
  (mu + C) / gamma

/-- Squared amplitude of the antisymmetric dimer
branch, `(mu - C) / gamma`. -/
@[expose] def antiSq (C gamma mu : Rat) : Rat :=
  (mu - C) / gamma

/-- Squared amplitude of a single isolated site,
`mu / gamma`, the anti-continuum `C = 0` limit the
two dimer branches split away from. -/
@[expose] def siteSq (gamma mu : Rat) : Rat :=
  mu / gamma

/-! ## Norms and Hamiltonians, finite forms

The Hamiltonian whose gradient is the stationary
equation: hopping `-C * u * v` per bond and
`(gamma / 4) * u^4` per site. The factor `1 / 4` is
forced by differentiating `u^4` to `4 u^3`; the
identity `mu * N = 2 * H + (gamma / 2) * Q` in
`Energy` checks the factors against each other. -/

@[expose] def normSq2 (u v : Rat) : Rat :=
  sq u + sq v

@[expose] def quartic2 (u v : Rat) : Rat :=
  sq (sq u) + sq (sq v)

@[expose] def hamDimer (C gamma u v : Rat) : Rat :=
  -C * (u * v) + (gamma / 4) * quartic2 u v

/-- Site-centred profile energy: one occupied site,
no occupied bond. -/
@[expose] def hamSite (gamma A : Rat) : Rat :=
  (gamma / 4) * sq (sq A)

/-- Bond-centred profile energy: two equally
occupied sites sharing one bond. -/
@[expose] def hamBond (C gamma B : Rat) : Rat :=
  hamDimer C gamma B B

theorem normSq2_nonneg (u v : Rat) :
    0 ≤ normSq2 u v := by
  unfold normSq2
  have h1 := sq_nonneg u
  have h2 := sq_nonneg v
  grind

theorem normSq2_pos_of_ne {u v : Rat} (h : u ≠ 0) :
    0 < normSq2 u v := by
  unfold normSq2
  have h1 := sq_pos_of_ne h
  have h2 := sq_nonneg v
  grind

theorem normSq2_eq_zero_iff {u v : Rat} :
    normSq2 u v = 0 ↔ u = 0 ∧ v = 0 := by
  unfold normSq2
  have h1 := sq_nonneg u
  have h2 := sq_nonneg v
  constructor
  · intro h
    have hu : sq u = 0 := by grind
    have hv : sq v = 0 := by grind
    rw [sq_eq_zero_iff] at hu hv
    exact ⟨hu, hv⟩
  · intro h
    obtain ⟨hu, hv⟩ := h
    unfold sq
    grind

theorem quartic2_nonneg (u v : Rat) :
    0 ≤ quartic2 u v := by
  unfold quartic2
  have h1 := sq_nonneg (sq u)
  have h2 := sq_nonneg (sq v)
  grind

theorem hamSite_eq (gamma A : Rat) :
    hamSite gamma A = (gamma / 4) * sq (sq A) := rfl

theorem hamBond_eq (C gamma B : Rat) :
    hamBond C gamma B
      = -C * sq B + (gamma / 2) * sq (sq B) := by
  unfold hamBond hamDimer quartic2 sq
  grind

/-! ## Symmetries of the specified model

Sign flip, shift, and amplitude scaling are exact
symmetries with exact parameter transforms. They
delimit what a measurement of one solution can and
cannot fix: amplitude scale trades against `gamma`,
so `gamma` needs an independent determination. -/

theorem statEq_neg {C gamma mu : Rat}
    {u : Nat -> Rat} (h : statEq C gamma mu u) :
    statEq C gamma mu (fun n => -u n) := by
  intro n
  have := h n
  simp only []
  unfold cube at this ⊢
  grind

theorem statEq_shift {C gamma mu : Rat}
    {u : Nat -> Rat} (h : statEq C gamma mu u) :
    statEq C gamma mu (fun n => u (n + 1)) := by
  intro n
  have := h (n + 1)
  simp only []
  have e1 : n + 1 + 1 = n + 2 := by omega
  have e2 : n + 1 + 2 = n + 2 + 1 := by omega
  rw [e1, e2] at this
  exact this

/-- Amplitude scaling: `k * u` solves the equation
with `gamma` replaced by `gamma / k^2`. Amplitude
and nonlinearity are not separately identifiable
from one profile shape. -/
theorem statEq_scale {C gamma mu k : Rat}
    {u : Nat -> Rat} (hk : k ≠ 0)
    (h : statEq C gamma mu u) :
    statEq C (gamma / sq k) mu (fun n => k * u n) := by
  intro n
  have := h n
  simp only []
  unfold cube at this ⊢
  unfold sq
  grind

theorem dimerEq_neg {C gamma mu u v : Rat}
    (h : dimerEq C gamma mu u v) :
    dimerEq C gamma mu (-u) (-v) := by
  obtain ⟨h1, h2⟩ := h
  unfold cube at h1 h2
  unfold dimerEq cube
  constructor <;> grind

theorem dimerEq_swap {C gamma mu u v : Rat}
    (h : dimerEq C gamma mu u v) :
    dimerEq C gamma mu v u := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h2, h1⟩

theorem dimerEq_zero (C gamma mu : Rat) :
    dimerEq C gamma mu 0 0 := by
  unfold dimerEq cube
  constructor <;> grind

theorem statEq_zero (C gamma mu : Rat) :
    statEq C gamma mu (fun _ => 0) := by
  intro n
  unfold cube
  grind

/-- Constant profile: the `r = 1` band-edge case.
A nonzero constant solution forces
`gamma * A^2 = mu + 2 * C`, the symmetric-branch
relation shifted by the second neighbour. -/
theorem const_profile_relation {C gamma mu A : Rat}
    (hA : A ≠ 0)
    (h : statEq C gamma mu (fun _ => A)) :
    gamma * sq A = mu + 2 * C := by
  have h0 := h 0
  simp only [] at h0
  unfold cube at h0
  unfold sq
  have h : A * (gamma * (A * A) - (mu + 2 * C)) = 0 := by
    grind
  rw [Rat.mul_eq_zero] at h
  grind

theorem const_profile_of_relation {C gamma mu A : Rat}
    (h : gamma * sq A = mu + 2 * C) :
    statEq C gamma mu (fun _ => A) := by
  intro n
  simp only []
  unfold sq at h
  unfold cube
  grind

/-- Single isolated site (`C = 0` dimer, one site
empty): nonzero amplitude forces `gamma * A^2 = mu`.
This is the anti-continuum anchor both dimer
branches split from as `C` turns on. -/
theorem single_site_relation {gamma mu A : Rat}
    (hA : A ≠ 0) (h : dimerEq 0 gamma mu A 0) :
    gamma * sq A = mu := by
  obtain ⟨h1, -⟩ := h
  unfold cube at h1
  unfold sq
  have h : A * (gamma * (A * A) - mu) = 0 := by grind
  rw [Rat.mul_eq_zero] at h
  grind

theorem single_site_of_relation {gamma mu A : Rat}
    (h : gamma * sq A = mu) :
    dimerEq 0 gamma mu A 0 := by
  unfold sq at h
  unfold dimerEq cube
  constructor <;> grind

end

end LeanPool.DiscreteSoliton
