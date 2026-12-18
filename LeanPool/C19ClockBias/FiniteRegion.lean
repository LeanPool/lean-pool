/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.Balance

/-! # Cancellation of internal bonds and finite propagation

Initial data agree with the uniform solution outside a finite cube. No later
step imposes a boundary condition. The observation cube includes the entire
domain of influence and a rim so that no flux terms are discarded.
-/

@[expose] public section

noncomputable section
namespace Dent.Dynamic
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate
open LeanEinstein.Stage2 (nativeEnergy)

namespace Region

/-- Finite set of observation sites. -/
abbrev Patch := Finset Dent.Site
/-- Real site observable. -/
abbrev Deficit := Dent.Site → ℝ
/-- Directed bond with an owning site. -/
abbrev Bond := Dent.Site × C19Neighbor

/-- Signed difference across the specified bond. -/
def flux (d : Deficit) (e : Bond) :=
  bondDifference d e.1 e.2

/-- Same geometric bond with endpoints reversed. -/
def back (e : Bond) : Bond := (nb e.1 e.2, c19Reverse e.2)

theorem twice (e : Bond) : back (back e) = e := by
  have k : ∀ j, c19Reverse (c19Reverse j) = j := LeanDirac.c19_reverse_involutive
  simp [back, nb, infiniteGeometry.neighbor_reverse, k]

theorem opp (d : Deficit) (e : Bond) : flux d (back e) = -flux d e := by
  have k : ∀ j, c19Weight (c19Reverse j) = c19Weight j := LeanDirac.c19_reverse_weight
  simp only [flux, bondDifference, back, nb, infiniteGeometry.neighbor_reverse, k]
  ring

/-- Oriented bonds with both ends in the region. -/
def internal (A : Patch) :=
  (A ×ˢ (Finset.univ : Finset C19Neighbor)).filter fun e => (back e).1 ∈ A

/-- Reversal preserves the set of internal directed bonds. -/
theorem inside (A : Patch) (e : Bond) (he : e ∈ internal A) : back e ∈ internal A := by
  simp only [internal, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
    twice] at he ⊢
  exact he.symm

theorem cancel (A : Patch) (d : Deficit) : ∑ e ∈ internal A, flux d e = 0 := by
  have g : ∑ e ∈ internal A, flux d e = ∑ e ∈ internal A, -flux d e := by
    exact Finset.sum_bij' (fun e _ => back e) (fun e _ => back e) (inside A) (inside A)
      (fun e _ => twice e) (fun e _ => twice e) (fun e _ => by rw [opp, neg_neg])
  rw [Finset.sum_neg_distrib] at g
  linarith

end Region

/-- Membership test for a closed coordinate cube. -/
def inside (n : ℕ) (i : Site) := ∀ a, |i a| ≤ (n:ℤ)
instance (n : ℕ) (i : Site) : Decidable (inside n i) := by unfold inside; infer_instance

theorem inc {n m : ℕ} {i : Site} (hi : inside n i) (h : n ≤ m) : inside m i :=
  fun a => (hi a).trans (by omega)
theorem outer {n : ℕ} {i : Site} (hi : inside n i) (d : C19Neighbor) :
    inside (n+1) (nb i d) := by
  have offsets : ∀ a d, |c19Coord a d| ≤ 1 := by decide
  intro a
  change |i a + c19Coord a d| ≤ _
  exact (abs_add_le _ _).trans (by have := hi a; have := offsets a d; omega)

/-- Agreement of all amplitudes at a site. -/
def EqualAt (x y : Duo) (i : Site) :=
  x.p i = y.p i ∧ x.u i = y.u i ∧ x.c i = y.c i

theorem lap_eq {f g : Field} {i : Site} (hi : f i = g i) (hn : ∀ j, f (nb i j) = g (nb i j)) :
    lap f i = lap g i := by
  simp only [mean_lap, hi, hn]

theorem tick_eq {x y v w : Duo} {i : Site} (a : EqualAt x v i) (b : EqualAt y w i)
    (c : ∀ d, EqualAt y w (nb i d)) : EqualAt (tick x y) (tick v w) i := by
  have l : lap y.c i = lap w.c i := lap_eq b.2.2 fun j => (c j).2.2
  have p : lap (area (row y)) i = lap (area (row w)) i :=
    lap_eq (congrArg₂ (· * ·) b.2.2 b.1) fun j => congrArg₂ (· * ·) (c j).2.2 (c j).1
  have u : lap (area (probe y)) i = lap (area (probe w)) i :=
    lap_eq (congrArg₂ (· * ·) b.2.2 b.2.1) fun j => congrArg₂ (· * ·) (c j).2.2 (c j).2.1
  simp only [EqualAt, tick, left, right, reaction, ap, ac, p, u]
  simp only [row, probe, a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2, l, and_self]

/-- Initial data extended by the uniform background outside the given cube. -/
def clip (k : ℕ) (s : Duo) : Duo :=
  ⟨fun i => if inside k i then s.p i else 0,
   fun i => if inside k i then s.u i else 0,
   fun i => if inside k i then s.c i else 19⟩

/-- Uniform stationary background. -/
def quiet : Duo := ⟨fun _ => 0, fun _ => 0, fun _ => 19⟩
theorem still : tick quiet quiet = quiet := by
  simp [tick, quiet, left, right, reaction, ap, ac, probe, row, wt, area, lap, scalarC19Laplacian,
    Complex.normSq_apply]
  norm_num

/-- Finite enumeration of the coordinate cube. -/
def enclosure (r : ℕ) : Finset Site :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(r:ℤ)) r)

theorem mem_box (r : ℕ) (i : Site) : i ∈ enclosure r ↔ inside r i := by
  simp only [enclosure, Fintype.mem_piFinset, Finset.mem_Icc, inside, abs_le]

theorem zero_transfer (A : Finset Site) (f : Field)
    (a : ∀ i ∈ A, ∀ j, nb i j ∉ A → wt (f i) = wt (f (nb i j))) :
    ∑ i ∈ A, transfer f i = 0 := by
  have k := Region.cancel A (fun i => wt (f i))
  rw [Region.internal, Finset.sum_filter, Finset.sum_product] at k
  simp only [Region.back, Region.flux] at k
  rw [← k]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
  by_cases m : nb i j ∈ A
  · simp [m]
  · simp [m, bondDifference, a i hi j m]

theorem zero_edge (A : Finset Site) (y : Duo)
    (a : ∀ i ∈ A, ∀ j, nb i j ∉ A →
      (y.p i = 0 ∧ y.u i = 0) ∧ (y.p (nb i j) = 0 ∧ y.u (nb i j) = 0)) :
    ∑ i ∈ A, edge y i = 0 := by
  have r : ∑ i ∈ A, transfer (area (row y)) i = 0 := by
    apply zero_transfer
    intro i hi j hj
    obtain ⟨l, u⟩ := a i hi j hj
    simp [area, row, l.1, u.1]
  have p : ∑ i ∈ A, transfer (area (probe y)) i = 0 := by
    apply zero_transfer
    intro i hi j hj
    obtain ⟨l, u⟩ := a i hi j hj
    simp [area, probe, l.2, u.2]
  simp only [edge, ← Finset.sum_div, Finset.sum_add_distrib, r, p, add_zero, zero_div]

theorem support (k : ℕ) (a b : Duo) (n : ℕ) :
    ∀ {i}, ¬ inside (k+n) i → EqualAt (history (clip k a) (clip k b) n) quiet i := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro i hi
    rw [Nat.add_zero] at hi
    simp [history, EqualAt, clip, quiet, hi]
  | one =>
    intro i hi
    have z : ¬ inside k i := fun h => hi (inc h (by omega))
    simp [history, EqualAt, clip, quiet, z]
  | more n l m =>
    intro i hi
    have a1 := l (i := i) (fun b => hi (inc b (by omega)))
    have a2 := m (i := i) (fun b => hi (inc b (by omega)))
    rw [← still]
    refine tick_eq a1 a2 ?_
    intro j
    apply m
    intro w
    have z := outer w (c19Reverse j)
    unfold nb at z
    rw [infiniteGeometry.neighbor_reverse] at z
    exact hi (inc z (by omega))

/-- Instantaneous signed error relative to the full site energy. -/
def excess (w : ℕ → Duo) (n : ℕ) i :=
  observed (w n) (w (n+1)) (w (n+2)) i -
    nativeEnergy (fields (w (n+1))) (fields (w (n+2))) i
/-- Endpoint observable at the start of the sampled interval. -/
def reserve (w : ℕ → Duo) (n : ℕ) i := endpoint (w n) (w (n+1)) i
/-- Nonnegative contribution paid at the sample. -/
def chargeOff (w : ℕ → Duo) (n : ℕ) i := stored (w (n+1)) (w (n+2)) i
/-- Free history of a pair of compact perturbations. -/
def whole (k : ℕ) (a b : Duo) := history (clip k a) (clip k b)

theorem rim (k a b n r) (hr : k + n + 2 ≤ r) :
    ∑ i ∈ enclosure r, edge (whole k a b (n+1)) i = 0 := by
  apply zero_edge
  intro i _ j hj
  have t : ¬inside r (nb i j) := fun h => hj ((mem_box _ _).mpr h)
  have center := support k a b (n+1) (i := i) (fun v => t (inc (outer v j) (by omega)))
  have neighbor := support k a b (n+1) (i := nb i j) (fun v => t (inc v (by omega)))
  exact ⟨⟨center.1, center.2.1⟩, ⟨neighbor.1, neighbor.2.1⟩⟩

/-- Sum over the entire observation cube. -/
def sumAt (r : ℕ) (f : Site → ℝ) := ∑ i ∈ enclosure r, f i
theorem instant (k a b n r) (hr : k + n + 2 ≤ r) :
    let w := whole k a b
    sumAt r (excess w n) + sumAt r (chargeOff w n) =
      sumAt r (reserve w n) - sumAt r (reserve w (n+1)) := by
  let w := whole k a b
  have e (i) : excess w n i + chargeOff w n i =
      reserve w n i - reserve w (n+1) i + edge (w (n+1)) i := by
    have step : w (n+2) = tick (w n) (w (n+1)) := rfl
    rw [excess, chargeOff, reserve, reserve, step, local_balance]; ring
  change sumAt r (excess w n) + sumAt r (chargeOff w n) = _
  simp only [sumAt, ← Finset.sum_add_distrib, e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, rim k a b n r hr, add_zero]

theorem window (k a b N r) (hr : k + N + 1 ≤ r) :
    let w := whole k a b
    (∑ n ∈ Finset.range N, sumAt r (excess w n)) +
      (∑ n ∈ Finset.range N, sumAt r (chargeOff w n)) =
      sumAt r (reserve w 0) - sumAt r (reserve w N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    dsimp only
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h := instant k a b n r (by omega)
    have j := ih (by omega)
    dsimp only at h j
    linarith only [h, j]

/-- Necessary and sufficient test for positive accumulated error in a complete region. -/
theorem criterion (k a b N r) (hr : k + N + 1 ≤ r) :
    let w := whole k a b
    0 < (∑ n ∈ Finset.range N, sumAt r (excess w n)) ↔
      sumAt r (reserve w N) + (∑ n ∈ Finset.range N, sumAt r (chargeOff w n)) <
        sumAt r (reserve w 0) := by
  have e := window k a b N r hr
  dsimp only at e ⊢
  constructor <;> intro h <;> linarith only [e, h]

theorem no_cycle_surplus (k a b N r) (hr : k + N + 1 ≤ r) :
    let w := whole k a b
    sumAt r (reserve w 0) ≤ sumAt r (reserve w N) →
      (∑ n ∈ Finset.range N, sumAt r (excess w n)) ≤ 0 := by
  let w := whole k a b
  have p : 0 ≤ ∑ n ∈ Finset.range N, sumAt r (chargeOff w n) :=
    Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun i _ =>
      (show 0 ≤ 3*(powerAt (w (n+1)) i)^2/4 by positivity).trans (paid _ _ _)
  have e := window k a b N r hr
  dsimp only at e ⊢
  intro h
  unfold w at p
  linarith only [p, h, e]

end Dent.Dynamic
