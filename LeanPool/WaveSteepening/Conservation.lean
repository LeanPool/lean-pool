/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.WaveSteepening.Basic

/-!
# Conservation over a finite segment

Candidate model only. Claims only what Lean proves.

Steepening redistributes; it does not create. The
conservative site update moves each site by `-lam`
times the flux difference across it, so over any
finite segment the interior fluxes telescope away and
the total changes by exactly `-lam` times the boundary
flux difference. Equal boundary flux, in particular
equal endpoint values, conserves the total exactly,
even while the gradient inside steepens toward shock.
The signed jump total telescopes the same way to the
endpoint difference. These are exact rational
identities by induction, with the sign of any total
change read off the boundary flux.
-/

namespace LeanPool.WaveSteepening

public section

/-- Flux differences telescope: the segment sum is the
boundary flux difference, interior terms cancel in
pairs. Induction on the segment length. -/
theorem totalFluxDiff_telescopes (u : Nat -> Rat)
    (n : Nat) :
    totalFluxDiff u n = flux (u n) - flux (u 0) := by
  induction n with
  | zero => unfold totalFluxDiff; grind
  | succ n ih =>
    unfold totalFluxDiff
    rw [ih]; grind

/-- Signed jumps telescope to the endpoint difference:
total compression across a segment is fixed by its
endpoints, however it concentrates inside. -/
theorem totalJump_telescopes (u : Nat -> Rat)
    (n : Nat) :
    totalJump u n = u n - u 0 := by
  induction n with
  | zero => unfold totalJump; grind
  | succ n ih =>
    unfold totalJump
    rw [ih]; grind

/-- Main: conservation telescoping. The total over a
finite segment after one conservative update equals
the total before minus `lam` times the boundary flux
difference; the flux-difference sum and the jump sum
telescope alongside. Interior steepening, however
violent, contributes nothing to the total: only what
crosses the boundary counts. -/
theorem conservation_telescoping (lam : Rat)
    (u : Nat -> Rat) (n : Nat) :
    segmentTotal (fun i => siteUpdate lam u i) n
        = segmentTotal u n
          - lam * (flux (u n) - flux (u 0))
      ∧ totalFluxDiff u n = flux (u n) - flux (u 0)
      ∧ totalJump u n = u n - u 0 := by
  refine ⟨?_, totalFluxDiff_telescopes u n,
    totalJump_telescopes u n⟩
  induction n with
  | zero => unfold segmentTotal; grind
  | succ n ih =>
    rw [segmentTotal_succ, segmentTotal_succ, ih]
    unfold siteUpdate; grind

/-- Main: boundary-flux conservation and its sign
regimes. Equal boundary flux conserves the segment
total exactly; equal endpoint values are a sufficient
special case; with `lam ≠ 0` conservation holds iff
boundary fluxes agree, so no interior rearrangement
can fake it. With `lam > 0`, net outflux strictly
drains the total and net influx strictly raises it. -/
theorem conservation_boundary_flux {lam : Rat}
    (u : Nat -> Rat) (n : Nat) :
    (flux (u n) = flux (u 0) →
        segmentTotal (fun i => siteUpdate lam u i) n
          = segmentTotal u n)
      ∧ (u n = u 0 →
          segmentTotal (fun i => siteUpdate lam u i) n
            = segmentTotal u n)
      ∧ (lam ≠ 0 →
          (segmentTotal (fun i => siteUpdate lam u i) n
              = segmentTotal u n
            ↔ flux (u n) = flux (u 0)))
      ∧ (0 < lam → flux (u 0) < flux (u n) →
          segmentTotal (fun i => siteUpdate lam u i) n
            < segmentTotal u n)
      ∧ (0 < lam → flux (u n) < flux (u 0) →
          segmentTotal u n
            < segmentTotal (fun i => siteUpdate lam u i)
                n) := by
  have h := (conservation_telescoping lam u n).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hf; rw [h, hf]; grind
  · intro hu; rw [h, hu]; grind
  · intro hlam
    rw [h]
    constructor
    · intro heq; grind
    · intro hf; rw [hf]; grind
  · intro hlam hf
    rw [h]
    have := Rat.mul_pos hlam
      (show (0 : Rat) < flux (u n) - flux (u 0) by grind)
    grind
  · intro hlam hf
    rw [h]
    have := Rat.mul_pos hlam
      (show (0 : Rat) < flux (u 0) - flux (u n) by grind)
    grind

/-- Segment totals split over concatenation: the total
over `n + m` sites is the first segment plus the
shifted second segment. Bookkeeping is exact at every
cut, which is what makes boundary accounting local. -/
theorem segmentTotal_split (u : Nat -> Rat)
    (n m : Nat) :
    segmentTotal u (n + m)
      = segmentTotal u n
        + segmentTotal (fun i => u (n + i)) m := by
  induction m with
  | zero => unfold segmentTotal; grind
  | succ m ih =>
    have h1 : n + (m + 1) = (n + m) + 1 := by omega
    rw [h1, segmentTotal_succ, segmentTotal_succ, ih]
    grind

theorem segmentTotal_const (c : Rat) (n : Nat) :
    segmentTotal (fun _ => c) n = (n : Rat) * c := by
  induction n with
  | zero => unfold segmentTotal; grind
  | succ n ih =>
    unfold segmentTotal
    rw [ih]
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
      grind
    rw [hcast]; grind

theorem segmentTotal_add (u v : Nat -> Rat) (n : Nat) :
    segmentTotal (fun i => u i + v i) n
      = segmentTotal u n + segmentTotal v n := by
  induction n with
  | zero => unfold segmentTotal; grind
  | succ n ih =>
    unfold segmentTotal
    rw [ih]; grind

theorem segmentTotal_smul (k : Rat) (u : Nat -> Rat)
    (n : Nat) :
    segmentTotal (fun i => k * u i) n
      = k * segmentTotal u n := by
  induction n with
  | zero => unfold segmentTotal; grind
  | succ n ih =>
    unfold segmentTotal
    rw [ih]; grind

/-- Two successive updates: the total change is `-lam`
times the sum of the two boundary flux differences,
first of the original field, then of the updated
field. Conservation accounting composes step by step;
steepening inside still contributes nothing. -/
theorem conservation_two_steps (lam : Rat)
    (u : Nat -> Rat) (n : Nat) :
    segmentTotal
        (fun i => siteUpdate lam
          (fun j => siteUpdate lam u j) i) n
      = segmentTotal u n
        - lam * ((flux (u n) - flux (u 0))
          + (flux (siteUpdate lam u n)
            - flux (siteUpdate lam u 0))) := by
  have h1 := (conservation_telescoping lam u n).1
  have h2 := (conservation_telescoping lam
    (fun j => siteUpdate lam u j) n).1
  rw [h2, h1]; grind

/-- Average change over a nonempty segment: the mean
moves by `-(lam / n)` times the boundary flux
difference. A long segment dilutes boundary flux; it
does not amplify it. -/
theorem segment_average_change {lam : Rat}
    (u : Nat -> Rat) {n : Nat} (hn : 0 < n) :
    (segmentTotal (fun i => siteUpdate lam u i) n
        - segmentTotal u n) / (n : Rat)
      = -(lam / (n : Rat))
        * (flux (u n) - flux (u 0)) := by
  have h := (conservation_telescoping lam u n).1
  rw [h]
  have hn' : (n : Rat) ≠ 0 := by
    have : (0 : Rat) < (n : Rat) := by exact_mod_cast hn
    grind
  grind

/-- A constant field conserves trivially at every
segment length, matching its fixed-point property:
no gradient, no flux difference, no change. -/
theorem conservation_const_field (lam c : Rat)
    (n : Nat) :
    segmentTotal (fun i => siteUpdate lam (fun _ => c) i) n
      = segmentTotal (fun _ => c) n := by
  have h := (conservation_boundary_flux
    (lam := lam) (fun _ => c) n).2.1
  exact h rfl

end

end LeanPool.WaveSteepening
