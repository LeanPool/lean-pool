/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.ScaleBridge.Replication
public import LeanPool.ScaleBridge.ThreeFront

/-!
# Scale bridge — the anchor fence and the missing scale

Candidate only. Claims only what is proved below.
Lean core only (`Rat`), no Mathlib.

Background only: Joseph Bolle, "The Scale Bridge Problem
in the Superfluid Bubble Universe: From Lattice Mass to
Physical Mass", Zenodo DOI 10.5281/zenodo.24612245. That
published PDF is CC BY 4.0; it is cited for background and
declared inputs only. This original Lean development does
not formalize the PDF as a whole.

Declared inputs from that background record: canonical
lattice mass `19` in native units; electron mass
`511 / 1000` MeV presently an anchor setting the physical
scale, not an output; sector forms `rA(x) = (511/1000) * x`
and `rB(x) = (1/10^7) * (1 + x/20)` MeV at density ratio
`x = rho / rho_lab`, with critical ratio `10 / 19`. These are
chosen inputs. Nothing here derives a lattice density
observable, a trap mode from density, or the physical scale.

Proved: the fence any real bridge must respect. A scale
chosen from the anchor returns the anchor for every anchor
value, so that return is an identity, not a prediction; a
chosen scale hits any target, including `190` or `511/1000`,
so hitting one proves nothing; once the anchor is declared
the calibration is unique, and an independently produced
scale predicts the anchor exactly when it equals
`511 / 19000`, with relative error transferring unchanged.
No ratio-only estimator can return the physical mass, by the
dimensionless obstruction. Trap-mode readout
`sum |amp| ^ 4` for a normalized mode is trapped between
`1 / n` and `1` for `n` sites, so a threshold rule using it
must live in that range before any fitting.

Capstone: the missing scale is one obstruction seen four
ways — dimensionless data cannot recover an absolute
quantity, `k*w` cannot recover absolute width, bounce cannot
recover absolute impedance, and atom count cannot recover
girth without declared density. Each is proved in its module;
the final theorem collects them as the statement of what a
scale bridge still owes: one dimensionful input not chosen
from its own answer.
-/

namespace LeanPool.ScaleBridge

public section

/-! ## Declared inputs -/

/-- Canonical lattice mass on record, native units. Input. -/
@[expose] def latticeMass : Rat := 19

/-- Electron-mass anchor on record, MeV. Input, not output. -/
@[expose] def electronAnchor : Rat := 511 / 1000

/-- Declared sector A mass form, MeV, at density ratio `x`. -/
@[expose] def sectorA (x : Rat) : Rat := (511 / 1000) * x

/-- Declared sector B mass form, MeV, at density ratio `x`. -/
@[expose] def sectorB (x : Rat) : Rat :=
  (1 / 10000000) * (1 + (1 / 20) * x)

/-! ## The circularity fence -/

/-- Defining the scale from an anchor and applying it to the
lattice mass returns the anchor, for every anchor value.
Returning `511 / 1000` this way is an identity. A bridge must
produce the scale without the anchor. -/
theorem anchor_roundtrip_is_identity (a : Rat) :
    latticeMass * (a / latticeMass) = a := by
  unfold latticeMass
  grind

/-- Any target can be hit by a chosen scale. Hitting `190`
or `511 / 1000` by choosing the scale therefore proves
nothing; the scale must come from elsewhere. -/
theorem chosen_scale_hits_any_target (t : Rat) :
    ∃ s : Rat, latticeMass * s = t :=
  ⟨t / 19, by unfold latticeMass; grind⟩

/-- Once the anchor is declared, the calibration scale is
unique, and it is `511 / 19000` MeV per lattice unit. -/
theorem calibration_unique {s₁ s₂ : Rat}
    (h1 : latticeMass * s₁ = electronAnchor)
    (h2 : latticeMass * s₂ = electronAnchor) :
    s₁ = s₂ := by
  unfold latticeMass electronAnchor at h1 h2
  grind

theorem calibration_value :
    latticeMass * (511 / 19000) = electronAnchor := by
  unfold latticeMass electronAnchor
  grind

/-- Bridge characterization: an independently produced scale
`s` predicts mass `19 * s`, and the prediction equals the
anchor exactly when `s = 511 / 19000`. This equivalence is
the whole remaining obligation, stated without hiding it:
derive that scale from a lattice observable, with the anchor
nowhere in its constants, or the bridge is not closed. -/
theorem bridge_characterization (s : Rat) :
    latticeMass * s = electronAnchor ↔ s = 511 / 19000 := by
  unfold latticeMass electronAnchor
  constructor <;> intro h <;> grind

/-- Relative error in an independently produced scale
transfers to the predicted mass unchanged: scale off by
factor `1 + e` is mass off by factor `1 + e`, exactly. -/
theorem bridge_relative_error (e : Rat) :
    latticeMass * ((511 / 19000) * (1 + e))
      = electronAnchor * (1 + e) := by
  unfold latticeMass electronAnchor
  grind

/-- No ratio-only bridge: an estimator whose input observable
is scale-invariant cannot return the physical mass
`19 * s` at two different scales. Dimensionless agreement
never supplies the dimensionful factor. -/
theorem no_ratio_only_bridge {F D : Rat → Rat}
    (hF : ∀ s x : Rat, s ≠ 0 → F (s * x) = F x)
    (hD : ∀ s : Rat, D (F (latticeMass * s)) = latticeMass * s) :
    False := by
  have h1 := hD 1
  have h2 := hD 2
  have h3 : F (latticeMass * 2) = F (latticeMass * 1) := by
    have e1 : latticeMass * 2 = 2 * (latticeMass * 1) := by grind
    rw [e1, hF 2 (latticeMass * 1) (by grind)]
  rw [h3] at h2
  unfold latticeMass at h1 h2
  grind

/-! ## Declared sector forms, read exactly -/

theorem sectorA_at_lab : sectorA 1 = electronAnchor := by
  unfold sectorA electronAnchor
  grind

theorem sectorB_at_lab : sectorB 1 = 21 / 200000000 := by
  unfold sectorB
  grind

/-- Critical density ratio on record: `5 / 9.5 = 10 / 19`.
Input. -/
theorem critical_ratio : (5 : Rat) / (95 / 10) = 10 / 19 := by
  grind

theorem sectorA_at_critical : sectorA (10 / 19) = 511 / 1900 := by
  unfold sectorA
  grind

theorem sectorB_at_critical :
    sectorB (10 / 19) = 39 / 380000000 := by
  unfold sectorB
  grind

/-- Sector mass ratio at lab density from the declared
forms: `102200000 / 21`, about 4.87 million. A readout of
chosen forms, not a derived hierarchy. -/
theorem sector_ratio_at_lab :
    sectorA 1 / sectorB 1 = 102200000 / 21 := by
  unfold sectorA sectorB
  grind

theorem sectorA_pos {x : Rat} (hx : 0 < x) : 0 < sectorA x := by
  unfold sectorA
  exact Rat.mul_pos (by grind) hx

theorem sectorB_pos {x : Rat} (hx : 0 ≤ x) : 0 < sectorB x := by
  unfold sectorB
  apply Rat.mul_pos (by grind)
  have h : 0 ≤ (1 / 20 : Rat) * x := Rat.mul_nonneg (by grind) hx
  grind

/-- Both declared sector forms are strictly increasing in
density ratio. -/
theorem sectorA_strict_mono {x y : Rat} (h : x < y) :
    sectorA x < sectorA y := by
  unfold sectorA
  exact Rat.mul_lt_mul_of_pos_left h (by grind)

theorem sectorB_strict_mono {x y : Rat} (h : x < y) :
    sectorB x < sectorB y := by
  unfold sectorB
  have h1 : (1 : Rat) + (1 / 20) * x < 1 + (1 / 20) * y := by
    have := Rat.mul_lt_mul_of_pos_left h
      (by grind : (0 : Rat) < 1 / 20)
    grind
  exact Rat.mul_lt_mul_of_pos_left h1 (by grind)

/-- The declared forms cross exactly once, at density ratio
`20 / 102199999`: below it sector B is heavier, above it
sector A is. The crossing is arithmetic of the chosen forms,
stated so no one mistakes the lab-density hierarchy for a
theorem about all densities. -/
theorem sector_crossing_iff {x : Rat} :
    sectorA x = sectorB x ↔ x = 20 / 102199999 := by
  unfold sectorA sectorB
  constructor <;> intro h <;> grind

theorem sectorA_gt_sectorB_of_gt {x : Rat}
    (h : 20 / 102199999 < x) :
    sectorB x < sectorA x := by
  unfold sectorA sectorB
  grind

/-! ## Trap-mode readout: inverse participation -/

/-- Two-site readout `sum |amp| ^ 4`, written with squares
so no absolute value or root is needed. -/
@[expose] def ipr2 (a b : Rat) : Rat :=
  (a * a) * (a * a) + (b * b) * (b * b)

/-- Sum of squares of a finite mode. -/
@[expose] def sumSq : List Rat → Rat
  | [] => 0
  | x :: xs => x * x + sumSq xs

/-- Sum of fourth powers of a finite mode: the general
inverse-participation readout. -/
@[expose] def sumFourth : List Rat → Rat
  | [] => 0
  | x :: xs => (x * x) * (x * x) + sumFourth xs

theorem sumSq_nonneg (xs : List Rat) : 0 ≤ sumSq xs := by
  induction xs with
  | nil => unfold sumSq; grind
  | cons x xs ih =>
    unfold sumSq
    have h := sq_nonneg x
    grind

theorem sumFourth_nonneg (xs : List Rat) : 0 ≤ sumFourth xs := by
  induction xs with
  | nil => unfold sumFourth; grind
  | cons x xs ih =>
    unfold sumFourth
    have h := sq_nonneg (x * x)
    grind

/-- Upper bound in general: `sumFourth ≤ (sumSq) ^ 2`, by
induction, since the cross term is nonnegative. For a
normalized mode the readout is at most `1`, with equality
only in the localized limit the two-site case exhibits. -/
theorem sumFourth_le_sumSq_sq (xs : List Rat) :
    sumFourth xs ≤ (sumSq xs) ^ 2 := by
  induction xs with
  | nil => unfold sumFourth sumSq; grind
  | cons x xs ih =>
    unfold sumFourth sumSq
    have h1 := sumSq_nonneg xs
    have h2 := sq_nonneg x
    have hcross : 0 ≤ 2 * (x * x) * sumSq xs :=
      Rat.mul_nonneg (Rat.mul_nonneg (by grind) h2) h1
    grind

/-- Deviation identity: sum of `(amp^2 - t) ^ 2` over the
mode expands to `sumFourth - 2 * t * sumSq + n * t ^ 2`.
This is the engine of the lower bound. -/
theorem sumSqDev_identity (xs : List Rat) (t : Rat) :
    (List.map (fun x => (x * x - t) * (x * x - t)) xs).sum
      = sumFourth xs - 2 * t * sumSq xs
        + (xs.length : Rat) * (t * t) := by
  induction xs with
  | nil =>
    unfold sumFourth sumSq
    simp only [List.map_nil, List.sum_nil, List.length_nil]
    grind
  | cons x xs ih =>
    unfold sumFourth sumSq
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have hcast : ((xs.length + 1 : Nat) : Rat)
        = (xs.length : Rat) + 1 := by grind
    rw [hcast]
    grind

theorem sum_map_sq_nonneg (xs : List Rat) (t : Rat) :
    0 ≤ (List.map (fun x => (x * x - t) * (x * x - t)) xs).sum := by
  induction xs with
  | nil => grind
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := sq_nonneg (x * x - t)
    grind

/-- Positive natural cast is positive (core helper). -/
theorem natCast_pos_of_ne {k : Nat} (h : k ≠ 0) :
    (0 : Rat) < (k : Rat) := by
  match k with
  | 0 => grind
  | m + 1 =>
    have h1 : (((m + 1 : Nat)) : Rat) = (m : Rat) + 1 := by grind
    have h2 : (0 : Rat) ≤ (m : Rat) := by grind
    grind

/-- Normalized finite mode bounds: if `sumSq = 1` over `n`
sites with `n > 0`, then `1 / n ≤ sumFourth ≤ 1`. The
readout is trapped; a no-fit threshold rule using it must
respect this range, and a threshold above `1` passes no
normalized mode at all. -/
theorem ipr_bounds {xs : List Rat} (hn : xs.length ≠ 0)
    (h : sumSq xs = 1) :
    1 / (xs.length : Rat) ≤ sumFourth xs ∧ sumFourth xs ≤ 1 := by
  generalize hn_eq : (xs.length : Rat) = n
  have hlen : (0 : Rat) < (xs.length : Rat) :=
    natCast_pos_of_ne hn
  constructor
  · have hdev := sum_map_sq_nonneg xs (1 / n)
    rw [sumSqDev_identity, h, hn_eq] at hdev
    have hn' : n ≠ 0 := by
      have hpos := hlen
      rw [hn_eq] at hpos
      grind
    have heq : n * ((1 / n) * (1 / n)) = 1 / n := by grind
    grind
  · have hup := sumFourth_le_sumSq_sq xs
    rw [h] at hup
    grind

/-- Threshold fence: above `1`, no normalized mode passes;
at or below `1 / n`, every normalized mode passes. A
threshold with content must lie strictly between, and its
value cannot be set by fitting to the answer. -/
theorem threshold_above_one_impossible {xs : List Rat} {thr : Rat}
    (hn : xs.length ≠ 0) (h : sumSq xs = 1) (hthr : 1 < thr) :
    sumFourth xs < thr := by
  have hup := (ipr_bounds hn h).2
  grind

theorem threshold_below_inv_length_always {xs : List Rat} {thr : Rat}
    (hn : xs.length ≠ 0) (h : sumSq xs = 1)
    (hthr : thr ≤ 1 / (xs.length : Rat)) :
    thr ≤ sumFourth xs := by
  have hlo := (ipr_bounds hn h).1
  grind

/-- Two-site specialization: normalized readout in
`[1/2, 1]`, localized value `1`, even-split value `1/2`, and
the cross-term identity showing readout and cross term carry
the same information at two sites. -/
theorem ipr2_bounds {a b : Rat} (h : a * a + b * b = 1) :
    1 / 2 ≤ ipr2 a b ∧ ipr2 a b ≤ 1 := by
  have hdiff := sq_nonneg (a * a - b * b)
  have hprod : 0 ≤ (a * a) * (b * b) :=
    Rat.mul_nonneg (sq_nonneg a) (sq_nonneg b)
  have hid1 : 2 * ipr2 a b
      = (a * a + b * b) * (a * a + b * b)
        + (a * a - b * b) * (a * a - b * b) := by
    unfold ipr2
    grind
  have hid2 : (a * a + b * b) * (a * a + b * b)
      = ipr2 a b + 2 * ((a * a) * (b * b)) := by
    unfold ipr2
    grind
  rw [h] at hid1 hid2
  constructor <;> grind

theorem ipr2_localized {a : Rat} (h : a * a = 1) :
    ipr2 a 0 = 1 := by
  unfold ipr2
  grind

theorem ipr2_even_split {a b : Rat}
    (ha : a * a = 1 / 2) (hb : b * b = 1 / 2) :
    ipr2 a b = 1 / 2 := by
  unfold ipr2
  grind

theorem ipr2_cross_term {a b : Rat} (h : a * a + b * b = 1) :
    (a * a) * (b * b) = (1 - ipr2 a b) / 2 := by
  have hid : (a * a + b * b) * (a * a + b * b)
      = ipr2 a b + 2 * ((a * a) * (b * b)) := by
    unfold ipr2
    grind
  rw [h] at hid
  grind

theorem ipr2_scale (t a b : Rat) :
    ipr2 (t * a) (t * b) = (t * t) * (t * t) * ipr2 a b := by
  unfold ipr2
  grind

/-! ## Capstone: one obstruction, four faces -/

/-- The missing scale, collected. Dimensionless observables
cannot recover a nonzero absolute quantity; `k*w` cannot
recover absolute width; bounce cannot recover absolute
impedance; atom count (mass) cannot recover girth without
declared density; and an anchor-chosen scale returning the
anchor is an identity. A scale bridge closes exactly when it
supplies the one dimensionful input these statements show is
missing, produced without the anchor. Until then the scale
stays anchored, and that is a theorem about the current
inputs, not a mood. -/
theorem scale_missing_obstruction :
    (∀ F D : Rat → Rat,
        (∀ s x : Rat, s ≠ 0 → F (s * x) = F x) →
        (∀ x : Rat, D (F x) = x) → False)
      ∧ (∀ c : Rat, kwOf c 1 1 = kwOf c 2 2 ∧ (1 : Rat) ≠ 2)
      ∧ (bounceOfPair 2 1 = bounceOfPair 4 2 ∧ (2 : Rat) ≠ 4)
      ∧ (∀ v c : Rat, c ≠ 0 →
          massOf 8 v 1 = massOf 1 v 2 ∧ girthOf c 1 ≠ girthOf c 2)
      ∧ (∀ a : Rat, latticeMass * (a / latticeMass) = a) := by
  refine ⟨?_, same_kw_different_width,
    same_bounce_different_impedance,
    fun v c hc => same_mass_different_radius v c hc,
    anchor_roundtrip_is_identity⟩
  intro F D hF hD
  have h := dimensionless_cannot_recover_scale hF hD (x := 1)
  grind

end

end LeanPool.ScaleBridge
