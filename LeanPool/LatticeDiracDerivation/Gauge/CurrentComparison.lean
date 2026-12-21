/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
2ce82fd4a2d33f4f4d908b6f029d44d41c8ab724.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Gauge.MatterRouting

/-! # Source comparison, neutral tests and periodic obstruction -/

@[expose] public section
namespace LeanGauge.Matter
open LeanDirac
noncomputable section
variable {S E : Type}

variable [AddCommGroup S] [Fintype S]

/-- Any divergence of periodic face data has zero total charge. -/
theorem closed_charge (e : Face.Steps S) (h : ℝ) (s t : State S) :
    ∑ x, Face.charge e h s t x = 0 := by
  unfold Face.charge Face.divergence
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  unfold Face.minus
  rw [Finset.sum_sub_distrib]
  have eq := Equiv.sum_comp (Equiv.subRight (e i)) (Face.electric h s t i)
  exact sub_eq_zero.mpr eq.symm

theorem global_obstruction (e : Face.Steps S) (h q : ℝ) (hq : q ≠ 0) (s t : State S)
    (charged : ∑ x, charge h s t x ≠ 0) :
    ¬ ∀ x, Face.charge e h s t x = q * charge h s t x := by
  intro he
  have z := closed_charge e h s t
  simp only [he, ← Finset.mul_sum] at z
  exact (mul_ne_zero hq charged) z

omit [AddCommGroup S] [Fintype S] in
theorem vacuum_flux (s : State S) (matter : ∀ x, s.psi x = 0) (b : Bond S) :
    flux s b = 0 := by
  simp [flux, area, matter, wedge, Fin.sum_univ_succ, cross]

/-- Both current and charge agree trivially in the transverse vacuum preparation. -/
theorem light_agreement (e : Face.Steps S) (G : C19Lattice S) (h : ℝ) (s t : State S)
    (matter : ∀ x, s.psi x = 0) (radius : ∀ x, density (s.chi x) = 361)
    (trans : ∀ x, Face.divergence e (Face.A s) x = 0)
    (transNext : ∀ x, Face.divergence e (Face.A t) x = 0)
    (matchL : ∀ j x, Face.lap19 G (Face.A s j) x = 12 * Face.lap e (Face.A s j) x)
    (x : S) (j : Fin 3) :
    Face.charge e h s t x = 0 ∧ charge h s t x = 0 ∧
    Face.current e G s j x = 0 ∧ routed e G s j x = 0 := by
  refine ⟨?_, ?_, Face.vacuum_current e G s j x matter radius trans (matchL j x), ?_⟩
  · have eq : Face.charge e h s t x =
        (Face.divergence e (Face.A s) x - Face.divergence e (Face.A t) x) / h := by
      simp only [Face.charge, Face.divergence, ← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      unfold Face.minus Face.electric
      ring
    rw [eq, trans, transNext, sub_zero, zero_div]
  · simp [charge, matter, cross]
  · simp [routed, vacuum_flux s matter]

omit [AddCommGroup S] [Fintype S] in
/-- Uniform matter at the vacuum radius has no phase transport. -/
theorem uniform_flux (u : ℝ) (b : Bond S) : flux (uniformPair S 19 u) b = 0 := by
  have same (i : Fin 3) : area (uniformPair S 19 u) i b.target =
      area (uniformPair S 19 u) i b.source := rfl
  have self (z : ℂ) : cross z z = 0 := by
    simp [cross, Complex.mul_im]
    ring
  simp only [flux, same, self, Finset.sum_const_zero, mul_zero]

/-- The independent face current measures the radial reaction even on uniform data. -/
theorem uniform_response (e : Face.Steps S) (G : C19Lattice S) (u : ℝ) (x : S) :
    Face.current e G (uniformPair S 19 u) 0 x = -19 * u^2 := by
  have acc := Face.acceleration_readout G (uniformPair S 19 u) 0 x
  have zero : ∀ y, Face.divergence e (Face.A (uniformPair S 19 u)) y = 0 := by
    intro y
    simp [Face.divergence, Face.minus, Face.A, uniformPair]
  unfold Face.current
  rw [show Face.plus e 0 (Face.divergence e (Face.A (uniformPair S 19 u))) x = 0 by
    simp [Face.plus, zero]]
  have lap : Face.lap e (Face.A (uniformPair S 19 u) 0) x = 0 := by
    simp [Face.lap, Face.minus, Face.plus, Face.A, uniformPair]
  have a : Face.A (acceleration (uniformPair S 19 u) (c19Bond G)) 0 x = -19 * u^2 := by
    unfold Face.A
    rw [uniform_radial, Complex.ofReal_re]
    norm_num
    ring
  rw [lap]
  linarith

/-- At identical initial layers both charges vanish. No rescaling fits the currents. -/
theorem neutral_mismatch (e : Face.Steps S) (G : C19Lattice S) (h q : ℝ) (x : S) :
    let s := uniformPair S 19 1
    Face.charge e h s s x = 0 ∧ charge h s s x = 0 ∧
      Face.current e G s 0 x ≠ q * routed e G s 0 x := by
  intro s
  refine ⟨by simp [Face.charge, Face.divergence, Face.electric, Face.minus], ?_, ?_⟩
  · simp [charge, s, uniformPair, Fin.sum_univ_succ, cross]
  · norm_num [s, uniform_response, routed, uniform_flux]

/-- Rotate the previous matter layer by minus a quarter turn. -/
def previous (S : Type) : State S := twist (uniformPair S 19 1) (fun _ => -Complex.I)

omit [AddCommGroup S] [Fintype S] in
theorem charged_pair (h : ℝ) (x : S) :
    charge h (previous S) (uniformPair S 19 1) x = 1 / h := by
  simp [charge, previous, uniformPair, twist, Fin.sum_univ_succ, cross]

/-- No nonzero scale can equate the two charges at any step of this trajectory. -/
theorem persistent_mismatch [Nonempty S] (e : Face.Steps S) (G : C19Lattice S)
    (h q : ℝ) (hh : h ≠ 0) (hq : q ≠ 0) (s : ℕ → State S)
    (p : s 0 = previous S) (u : s 1 = uniformPair S 19 1)
    (step : ∀ n, s (n + 2) = advance h (c19Bond G) (s n) (s (n + 1))) (n : ℕ) :
    ¬ ∀ x, Face.charge e h (s n) (s (n + 1)) x = q * charge h (s n) (s (n + 1)) x := by
  apply global_obstruction e h q hq
  induction n with
  | zero =>
    rw [p, show (0:ℕ) + 1 = 1 by rfl, u]
    simp [charged_pair, hh, Fintype.card_ne_zero]
  | succ k ih =>
    rw [total_charge h hh (s k) (s (k + 1)) (s (k + 2)) (c19Bond G) (step k)]
    exact ih

/-- Construct the trajectory by iteration so that the counterexample has actual solutions. -/
theorem mismatch_exists [Nonempty S] (e : Face.Steps S) (G : C19Lattice S)
    (h : ℝ) (hh : h ≠ 0) :
    ∃ s : ℕ → State S, (∀ n, s (n + 2) = advance h (c19Bond G) (s n) (s (n + 1))) ∧
      ∀ (n : ℕ) (q : ℝ), q ≠ 0 →
        ¬ ∀ x, Face.charge e h (s n) (s (n + 1)) x = q * charge h (s n) (s (n + 1)) x := by
  let pair := Nat.rec (motive := fun _ => State S × State S)
    (previous S, uniformPair S 19 1) (fun _ a => (a.2, advance h (c19Bond G) a.1 a.2))
  let s := fun n => (pair n).1
  have step (n : ℕ) : s (n + 2) = advance h (c19Bond G) (s n) (s (n + 1)) := rfl
  exact ⟨s, step, fun n q hq => persistent_mismatch e G h q hh hq s rfl rfl step n⟩

end
end LeanGauge.Matter
