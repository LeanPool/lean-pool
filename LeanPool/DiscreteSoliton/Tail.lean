/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DiscreteSoliton.Basic

/-!
# Discrete soliton: tails and decay

Candidate model only. Claims only what Lean proves.

A localized profile decays geometrically in its
tail, and the tail ratio is where width lives. This
module proves the exact statements behind that
sentence. A geometric profile `A, A r, A r^2, ...`
solves the linear equation iff
`mu * r = -C * (1 + r^2)`, and for `C > 0` a
decaying unstaggered tail `0 < r < 1` forces
`mu < -2 * C`, strictly below the linear band
`[-2 * C, 2 * C]`, while a staggered tail
`-1 < r < 0` forces `mu > 2 * C`, strictly above
it. The band edges are exactly the non-decaying
ratios `r = 1` and `r = -1`. A soliton frequency
inside the band cannot have a geometric tail; that
is a falsifiable prediction of the model.

The nonlinear equation admits no exact geometric
profile at all when `gamma ≠ 0`, `A ≠ 0`, and
`r^2 ≠ 1`: the cubic term scales as `r^(3n)` against
the linear terms' `r^n`, and two consecutive sites
already contradict each other. Geometric decay is
therefore a tail bound, not an ansatz, and it is
proved as one: a one-step squared-amplitude
contraction `sq (u (n+1)) ≤ q * sq (u n)` propagates
by induction to `sq (u n) ≤ q^n * sq (u 0)` and to a
finite norm bound `(1 - q) * norm ≤ sq (u 0)`. The
recurrence itself supplies the one-step bound with
explicit constants, so the contraction hypothesis
is checkable from the equation, not assumed blind.

Background: Joseph Bolle, Zenodo
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's (c19-core), credited distinctly, not a
coauthor. Overlap fence: StringModes proves linear
string frequencies; the linear tail here is the DNLS
band comparison, a different equation, and no
StringModes or PreparedStability main is re-proved.
-/

namespace LeanPool.DiscreteSoliton

public section

/-! ## Geometric profiles and finite sums -/

/-- Geometric profile `A * r^n`, defined recursively
so each step is definitional. -/
@[expose] def geom (A r : Rat) : Nat -> Rat
  | 0 => A
  | n + 1 => r * geom A r n

theorem geom_zero (A r : Rat) : geom A r 0 = A := rfl

theorem geom_succ (A r : Rat) (n : Nat) :
    geom A r (n + 1) = r * geom A r n := rfl

theorem geom_one (A r : Rat) : geom A r 1 = r * A := rfl

theorem geom_two (A r : Rat) :
    geom A r 2 = r * (r * A) := rfl

/-- Rational power by recursion, for decay factors. -/
@[expose] def rpow (q : Rat) : Nat -> Rat
  | 0 => 1
  | n + 1 => q * rpow q n

theorem rpow_zero (q : Rat) : rpow q 0 = 1 := rfl

theorem rpow_succ (q : Rat) (n : Nat) :
    rpow q (n + 1) = q * rpow q n := rfl

theorem rpow_nonneg {q : Rat} (hq : 0 ≤ q) :
    ∀ n, 0 ≤ rpow q n := by
  intro n
  induction n with
  | zero => show (0:Rat) ≤ 1; grind
  | succ n ih =>
    rw [rpow_succ]
    exact Rat.mul_nonneg hq ih

theorem rpow_pos {q : Rat} (hq : 0 < q) :
    ∀ n, 0 < rpow q n := by
  intro n
  induction n with
  | zero => show (0:Rat) < 1; grind
  | succ n ih =>
    rw [rpow_succ]
    exact Rat.mul_pos hq ih

theorem rpow_le_one {q : Rat}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ n, rpow q n ≤ 1 := by
  intro n
  induction n with
  | zero => show (1:Rat) ≤ 1; grind
  | succ n ih =>
    rw [rpow_succ]
    have h := Rat.mul_le_mul_of_nonneg_right ih hq0
    grind

/-- Finite norm sum `sq (u 0) + ... + sq (u (N-1))`.
Finite sums only: no infinite series is claimed. -/
@[expose] def normUpTo (u : Nat -> Rat) : Nat -> Rat
  | 0 => 0
  | N + 1 => normUpTo u N + sq (u N)

/-- Finite quartic sum, the nonlinear energy density
summed over the same window. -/
@[expose] def quarticUpTo (u : Nat -> Rat) : Nat -> Rat
  | 0 => 0
  | N + 1 => quarticUpTo u N + sq (sq (u N))

/-- Finite bond sum `u 0 * u 1 + ... + u (N-1) * u N`. -/
@[expose] def bondUpTo (u : Nat -> Rat) : Nat -> Rat
  | 0 => 0
  | N + 1 => bondUpTo u N + u N * u (N + 1)

/-- Finite geometric sum `1 + q + ... + q^(N-1)`. -/
@[expose] def geomSum (q : Rat) : Nat -> Rat
  | 0 => 0
  | N + 1 => geomSum q N + rpow q N

theorem normUpTo_zero (u : Nat -> Rat) :
    normUpTo u 0 = 0 := rfl

theorem geomSum_zero (q : Rat) : geomSum q 0 = 0 := rfl

theorem normUpTo_succ (u : Nat -> Rat) (N : Nat) :
    normUpTo u (N + 1) = normUpTo u N + sq (u N) := rfl

theorem normUpTo_nonneg (u : Nat -> Rat) :
    ∀ N, 0 ≤ normUpTo u N := by
  intro N
  induction N with
  | zero => show (0:Rat) ≤ 0; grind
  | succ N ih =>
    rw [normUpTo_succ]
    have := sq_nonneg (u N)
    grind

theorem normUpTo_mono (u : Nat -> Rat) (N : Nat) :
    normUpTo u N ≤ normUpTo u (N + 1) := by
  rw [normUpTo_succ]
  have := sq_nonneg (u N)
  grind

theorem quarticUpTo_nonneg (u : Nat -> Rat) :
    ∀ N, 0 ≤ quarticUpTo u N := by
  intro N
  induction N with
  | zero => show (0:Rat) ≤ 0; grind
  | succ N ih =>
    show 0 ≤ quarticUpTo u N + sq (sq (u N))
    have := sq_nonneg (sq (u N))
    grind

theorem geomSum_nonneg {q : Rat} (hq : 0 ≤ q) :
    ∀ N, 0 ≤ geomSum q N := by
  intro N
  induction N with
  | zero => show (0:Rat) ≤ 0; grind
  | succ N ih =>
    show 0 ≤ geomSum q N + rpow q N
    have := rpow_nonneg hq N
    grind

/-- Closed form of the finite geometric sum, in the
multiplied form that needs no division:
`(1 - q) * geomSum q N = 1 - q^N`. -/
theorem geomSum_closed (q : Rat) :
    ∀ N, (1 - q) * geomSum q N = 1 - rpow q N := by
  intro N
  induction N with
  | zero => show (1 - q) * 0 = 1 - 1; grind
  | succ N ih =>
    show (1 - q) * (geomSum q N + rpow q N)
      = 1 - rpow q (N + 1)
    rw [rpow_succ]
    grind

theorem sq_geom (A r : Rat) :
    ∀ n, sq (geom A r n) = sq A * rpow (sq r) n := by
  intro n
  induction n with
  | zero => show sq A = sq A * 1; grind
  | succ n ih =>
    rw [geom_succ, rpow_succ]
    unfold sq at ih ⊢
    grind

theorem normUpTo_geom (A r : Rat) :
    ∀ N, normUpTo (geom A r) N
      = sq A * geomSum (sq r) N := by
  intro N
  induction N with
  | zero => show (0:Rat) = sq A * 0; grind
  | succ N ih =>
    rw [normUpTo_succ, ih, sq_geom]
    show sq A * geomSum (sq r) N
        + sq A * rpow (sq r) N
      = sq A * (geomSum (sq r) N + rpow (sq r) N)
    grind

/-! ## Linear tail: ratio determines frequency -/

/-- Main: a nonzero geometric profile solves the
linear equation iff `mu * r = -C * (1 + r^2)`. The
tail ratio and the frequency determine each other;
there is no free width parameter in the tail. -/
theorem geometric_tail_linear {C mu A r : Rat}
    (hA : A ≠ 0) (hr : r ≠ 0) :
    linEq C mu (geom A r)
      ↔ mu * r = -C * (1 + sq r) := by
  constructor
  · intro h
    have h0 := h 0
    have e0 : geom A r (0 + 1) = r * A := rfl
    have e2 : geom A r (0 + 2) = r * (r * A) := rfl
    have e3 : geom A r 0 = A := rfl
    rw [e0, e2, e3] at h0
    unfold sq
    have h : A * (mu * r + C * (1 + r * r)) = 0 := by
      grind
    rw [Rat.mul_eq_zero] at h
    grind
  · intro h n
    have e1 : geom A r (n + 1) = r * geom A r n :=
      geom_succ A r n
    have e2 : geom A r (n + 2)
        = r * (r * geom A r n) := geom_succ A r (n + 1)
    rw [e1, e2]
    unfold sq at h
    have hmul : (mu * r) * geom A r n
        = (-C * (1 + r * r)) * geom A r n := by
      rw [h]
    grind

theorem geom_band_edge_pos {C mu A : Rat} (hA : A ≠ 0) :
    linEq C mu (geom A 1) ↔ mu = -2 * C := by
  have h := geometric_tail_linear (C := C) (mu := mu) hA (r := 1) (by grind)
  unfold sq at h
  constructor
  · intro hl; rw [h] at hl; grind
  · intro hm; rw [h]; grind

theorem geom_band_edge_neg {C mu A : Rat} (hA : A ≠ 0) :
    linEq C mu (geom A (-1)) ↔ mu = 2 * C := by
  have h := geometric_tail_linear (C := C) (mu := mu) hA (r := -1) (by grind)
  unfold sq at h
  constructor
  · intro hl; rw [h] at hl; grind
  · intro hm; rw [h]; grind

/-- Main: band exclusion for decaying tails. With
`C > 0`, an unstaggered decaying tail ratio
`0 < r < 1` satisfying the linear tail relation
forces `mu < -2 * C`, strictly below the band; a
staggered decaying ratio `-1 < r < 0` forces
`mu > 2 * C`, strictly above it. Inside the band
`[-2 * C, 2 * C]` no decaying geometric tail exists
in either sign pattern. The gap is strict because
`(1 - r)^2 > 0` for `r ≠ 1`. -/
theorem tail_band_exclusion {C mu r : Rat}
    (hC : 0 < C)
    (hrel : mu * r = -C * (1 + sq r)) :
    (0 < r -> r < 1 -> mu < -2 * C)
      ∧ (-1 < r -> r < 0 -> 2 * C < mu)
      ∧ (r = 1 -> mu = -2 * C)
      ∧ (r = -1 -> mu = 2 * C) := by
  unfold sq at hrel
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hr0 hr1
    have hsq : 0 < (1 - r) * (1 - r) := by
      have := sq_pos_of_ne (show (1 - r) ≠ 0 by grind)
      unfold sq at this
      exact this
    have hprod : (mu + 2 * C) * r
        = -C * ((1 - r) * (1 - r)) := by grind
    have hneg : (mu + 2 * C) * r < 0 := by
      rw [hprod]
      have h1 := Rat.mul_pos hC hsq
      grind
    by_cases hlt : mu < -2 * C
    · exact hlt
    · exfalso
      have hge : 0 ≤ mu + 2 * C := by grind
      have := Rat.mul_nonneg hge (Rat.le_of_lt hr0)
      grind
  · intro hr1 hr0
    have hsq : 0 < (1 + r) * (1 + r) := by
      have := sq_pos_of_ne (show (1 + r) ≠ 0 by grind)
      unfold sq at this
      exact this
    have hprod : (mu - 2 * C) * r
        = -C * ((1 + r) * (1 + r)) := by grind
    have hneg : (mu - 2 * C) * r < 0 := by
      rw [hprod]
      have h1 := Rat.mul_pos hC hsq
      grind
    by_cases hlt : 2 * C < mu
    · exact hlt
    · exfalso
      have hle : mu - 2 * C ≤ 0 := by grind
      have := mul_nonpos_of_nonpos_of_nonneg hle
        (show (0:Rat) ≤ -r by grind)
      grind
  · intro hr; subst hr; grind
  · intro hr; subst hr; grind

/-! ## Nonlinear obstruction: no exact geometric soliton -/

/-- Main: with `gamma ≠ 0`, `A ≠ 0`, `r ≠ 0`, and
`r^2 ≠ 1`, the geometric profile does not solve the
nonlinear stationary equation. Two consecutive sites
already contradict: subtracting `r` times the first
site equation from the second leaves
`gamma * A^3 * r^4 * (1 - r^2) = 0`. Geometric decay
is a tail bound, never an exact ansatz. -/
theorem nonlinear_geometric_obstruction
    {C gamma mu A r : Rat}
    (hgamma : gamma ≠ 0) (hA : A ≠ 0) (hr : r ≠ 0)
    (hr2 : sq r ≠ 1) :
    ¬ statEq C gamma mu (geom A r) := by
  intro h
  have h0 := h 0
  have h1 := h 1
  have e0 : geom A r (0 + 1) = r * A := rfl
  have e02 : geom A r (0 + 2) = r * (r * A) := rfl
  have e00 : geom A r 0 = A := rfl
  rw [e0, e02, e00] at h0
  have e3 : geom A r 3 = r * (r * (r * A)) := rfl
  have e2 : geom A r 2 = r * (r * A) := rfl
  have e1 : geom A r 1 = r * A := rfl
  rw [e3, e2, e1] at h1
  unfold cube at h0 h1
  unfold sq at hr2
  have hkey : gamma * (A * A * A) * (r * r * r * r)
      * (1 - r * r) = 0 := by grind
  grind

/-- Site relation in ratio form: at a site with
nonzero amplitude, frequency is hopping ratio plus
nonlinear shift `gamma * sq (u (n+1))`. As amplitude
decays the shift dies and the linear tail relation
is recovered; the shift sign is the focusing sign. -/
theorem tail_site_relation {C gamma mu : Rat}
    {u : Nat -> Rat} (h : statEq C gamma mu u)
    (n : Nat) (hu : u (n + 1) ≠ 0) :
    mu = -C * ((u (n + 2) + u n) / u (n + 1))
      + gamma * sq (u (n + 1)) := by
  have hn := h n
  unfold cube at hn
  unfold sq
  grind

/-! ## Decay by induction -/

theorem sq_decay_step_iterate {u : Nat -> Rat}
    {q : Rat} (hq : 0 ≤ q)
    (hstep : ∀ n, sq (u (n + 1)) ≤ q * sq (u n)) :
    ∀ n, sq (u n) ≤ rpow q n * sq (u 0) := by
  intro n
  induction n with
  | zero => rw [rpow_zero]; grind
  | succ n ih =>
    have h1 := hstep n
    have h2 := Rat.mul_le_mul_of_nonneg_left ih hq
    rw [rpow_succ]
    grind

theorem normUpTo_decay_bound {u : Nat -> Rat}
    {q : Rat} (hq : 0 ≤ q)
    (hstep : ∀ n, sq (u (n + 1)) ≤ q * sq (u n)) :
    ∀ N, normUpTo u N ≤ sq (u 0) * geomSum q N := by
  intro N
  induction N with
  | zero => rw [normUpTo_zero, geomSum_zero]; grind
  | succ N ih =>
    rw [normUpTo_succ]
    show normUpTo u N + sq (u N)
      ≤ sq (u 0) * (geomSum q N + rpow q N)
    have hN := sq_decay_step_iterate hq hstep N
    grind

/-- Main: geometric tail decay by induction, with
finite norm control. A one-step squared contraction
with factor `q` in `[0, 1]` propagates to every site
and every finite window, and the whole window norm
obeys `(1 - q) * normUpTo u N ≤ sq (u 0)`: total
tail mass is bounded by the first site divided by
the contraction gap, with no infinite sum invoked. -/
theorem tail_decay_induction {u : Nat -> Rat}
    {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hstep : ∀ n, sq (u (n + 1)) ≤ q * sq (u n)) :
    (∀ n, sq (u n) ≤ rpow q n * sq (u 0))
      ∧ (∀ N, normUpTo u N ≤ sq (u 0) * geomSum q N)
      ∧ (∀ N, (1 - q) * normUpTo u N ≤ sq (u 0)) := by
  refine ⟨sq_decay_step_iterate hq0 hstep,
    normUpTo_decay_bound hq0 hstep, ?_⟩
  intro N
  have hbound := normUpTo_decay_bound hq0 hstep N
  have hgap : 0 ≤ 1 - q := by grind
  have hmul := Rat.mul_le_mul_of_nonneg_left hbound hgap
  have hclosed := geomSum_closed q N
  have hrpow := rpow_nonneg hq0 N
  have hsq0 := sq_nonneg (u 0)
  have hprod : (1 - q) * (sq (u 0) * geomSum q N)
      = sq (u 0) * (1 - rpow q N) := by grind
  have hle : sq (u 0) * (1 - rpow q N) ≤ sq (u 0) := by
    have h := Rat.mul_le_mul_of_nonneg_left
      (show 1 - rpow q N ≤ 1 by grind) hsq0
    grind
  grind

/-! ## The recurrence supplies the step bound -/

theorem sq_mul (a b : Rat) :
    sq (a * b) = sq a * sq b := by
  unfold sq; grind

/-- Main: recurrence step bound with explicit
constants. On any stationary solution,
`sq C * sq (u (n+2))` is at most three times the sum
of frequency, hopping, and cubic contributions at
the previous sites. When the previous ratio and the
amplitude are small enough that the bracket is a
contraction factor below `sq C`, this is exactly
the one-step hypothesis of `tail_decay_induction`,
checkable from the equation rather than assumed. -/
theorem recurrence_tail_step_bound
    {C gamma mu : Rat} {u : Nat -> Rat}
    (h : statEq C gamma mu u) (n : Nat) :
    sq C * sq (u (n + 2))
      ≤ 3 * (sq mu * sq (u (n + 1))
        + sq C * sq (u n)
        + sq gamma * sq (cube (u (n + 1)))) := by
  have hn := h n
  have heq : C * u (n + 2)
      = -(mu * u (n + 1)) + -(C * u n)
        + gamma * cube (u (n + 1)) := by grind
  have hsq := sq_add_add_le (-(mu * u (n + 1)))
    (-(C * u n)) (gamma * cube (u (n + 1)))
  rw [← heq] at hsq
  simp only [sq_mul, sq_neg] at hsq
  grind

/-- Contraction criterion read off the step bound:
if the previous site is already contracted by `K`
against the current one and the current squared
amplitude is at most `delta`, the cubic contribution
is at most `sq gamma * sq delta * sq (u (n+1))`, so
the whole bracket is a multiple of the current
squared amplitude with an explicit coefficient. -/
theorem recurrence_contraction_coefficient
    {C gamma mu K delta : Rat} {u : Nat -> Rat}
    (h : statEq C gamma mu u) (n : Nat)
    (hK : sq (u n) ≤ K * sq (u (n + 1)))
    (hdelta : sq (u (n + 1)) ≤ delta) :
    sq C * sq (u (n + 2))
      ≤ 3 * (sq mu + sq C * K + sq gamma * sq delta)
        * sq (u (n + 1)) := by
  have hbound := recurrence_tail_step_bound h n
  have hsq1 := sq_nonneg (u (n + 1))
  have hcubic : sq (cube (u (n + 1)))
      = sq (sq (u (n + 1))) * sq (u (n + 1)) := by
    rw [sq_cube]
    unfold sq
    grind
  have hdelta_sq : sq (sq (u (n + 1))) ≤ sq delta :=
    sq_le_sq_of_nonneg_le hsq1 hdelta
  have hg := sq_nonneg gamma
  have hC := sq_nonneg C
  have hterm1 : sq C * sq (u n)
      ≤ sq C * (K * sq (u (n + 1))) :=
    Rat.mul_le_mul_of_nonneg_left hK hC
  have hterm2 : sq gamma * sq (cube (u (n + 1)))
      ≤ sq gamma * (sq delta * sq (u (n + 1))) := by
    rw [hcubic]
    have h := Rat.mul_le_mul_of_nonneg_right
      hdelta_sq hsq1
    have h2 := Rat.mul_le_mul_of_nonneg_left h hg
    grind
  grind

end

end LeanPool.DiscreteSoliton
