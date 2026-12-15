/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Ax.ChartClockCut
public import LeanPool.C179Clock.C179Ax.PhysicalBranch

/-! # Rational Window

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Ax.RationalWindow
open A62U5.Deck Set Polynomial Matrix ChartClockCut
open scoped MatrixGroups UpperHalfPlane

/-- The rational parameter is written as positive coprime naturals without
choosing a new line or passing through a different comparison problem. -/
private theorem ratio (r : ℚ) (hr : 0 < r) :
    ∃ m q:ℕ,0<m ∧ 0<q ∧ m.Coprime q ∧ (r:ℝ)=(m:ℝ)/q := by
  have hn := Rat.num_pos.mpr hr
  refine ⟨r.num.natAbs,r.den,Int.natAbs_pos.mpr hn.ne',r.pos,r.reduced,?_⟩
  have h : (r.num.natAbs:ℤ)=r.num := Int.natAbs_of_nonneg hn.le
  have hrn : ((r.num.natAbs:ℕ):ℝ)=(r.num:ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z:ℤ => (z:ℝ)) h
  rw [Rat.cast_def,hrn]

/-- Convert the affine identity through one true matched recorder point into
the actual, unlabelled positive-coprime rational passing inequalities required by
the original 12-mark comparison. The hypotheses only give *polynomial* agreement
on the complete 26D/50D gate, never pre-matched affine pairs. -/
theorem from_clock_line (Γ Δ : Subgroup PGL(2, ℝ)) (u v a b : ℍ) (o : Bool) (D t : ℝ) (hD : 0 ≤ D)
    (P Q : ℝ[X]) (hp : ∀ x, 0 ≤ x → 0 < P.derivative.eval x)
    (hq : ∀ x, 0 ≤ x → 0 < Q.derivative.eval x)
    (r : ℚ) (x₀ y₀ : ℝ) (hx : 0 ≤ x₀) (hy : 0 ≤ y₀)
    (line : P = Q.comp (C (r : ℝ) * X + C (y₀ - (r : ℝ) * x₀)))
    (window : ∀ w : Δ, dist a (w • b) ∈ Icc t (t + (if o then 26 * D else 50 * D)) →
      ∃ g : Γ, P.eval (dist u (g • v)) = Q.eval (dist a (w • b))) :
    ∃ m q : ℕ, 0 < m ∧ 0 < q ∧ m.Coprime q ∧ (r : ℝ) = (m : ℝ) / q ∧
      ∀ w : Δ, dist a (w • b) ∈ Icc t (t + (if o then 24 * D else 46 * D)) →
        ∃ g : Γ, dist a (w • b) = ((m : ℝ) / q) * dist u (g • v) + (y₀ - (r : ℝ) * x₀) := by
  obtain ⟨positive,matched⟩ := PhysicalBranch.all_matches hx hy hp hq line
  obtain ⟨m,q,hm,hq',cop,frac⟩ := ratio r positive
  refine ⟨m,q,hm,hq',cop,frac,?_⟩
  intro w hit
  obtain ⟨g,hg⟩ := window w (width_subset o D t hD hit)
  exact ⟨g,by rw [←frac];exact matched _ _ dist_nonneg dist_nonneg hg⟩

end C179Ax.RationalWindow
