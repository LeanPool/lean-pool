/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
import Mathlib.Algebra.BigOperators.Field
public import LeanPool.BinaryMovieApproximation.A62U12.ZKProject

/-! Stationary occupation and boundary Palm law of the assembled finite generator.
The generator is written in observable form: true jumps contribute rate times
the observable increment, so all virtual self transitions vanish. -/

@[expose] public section
noncomputable section
namespace A62U12.Palm
variable {W M L : Type*} [Fintype W] [Fintype M] [Fintype L]
  {X : M → L → Type*} [∀ m l, Fintype (X m l)]
/-- Register machine coupling marked branch clocks to a transition kernel on register states. -/
structure Machine (W M L : Type*) [Fintype W] [Fintype M] [DecidableEq M] [Fintype L]
    (X : M → L → Type*) [∀ m l, Fintype (X m l)] where
  /-- Branch clock selected by the mark and branch label. -/
  D : (m : M) → (l : L) → Branch (X m l)
  /-- Mark carried by a register state. -/
  mark : W → M
  /-- Normalizer assigned to each mark. -/
  p : M → ℝ
  ppos : ∀ m, 0 < p m
  weights : ∀ m, ∑ l, ∑ i, (D m l).start i = p m
  /-- Transition kernel between register states. -/
  reg : W → W → ℝ
  reg0 : ∀ u v, 0 ≤ reg u v
  row1 : ∀ u, ∑ v, reg u v = 1
  /-- Stationary weights on register states. -/
  ν : W → ℝ
  nu0 : ∀ u, 0 ≤ ν u
  nu1 : ∑ u, ν u = 1
  inv : ∀ v, ∑ u, ν u*reg u v = ν v
  markLaw : ∀ m, ∑ u, (if mark u=m then ν u else 0) = p m

variable [DecidableEq M] (A : Machine W M L X)
/-- Site occupation weight formed from the register weight and tilted branch occupation. -/
def Machine.π (u : W) (l : L) (i : X (A.mark u) l) :=
    (A.ν u / A.p (A.mark u)) * (A.D (A.mark u) l).occ i
/-- Entrance mass of a site in the chosen branch, normalized by its mark weight. -/
def Machine.entry (u : W) (l : L) (i : X (A.mark u) l) :=
    (A.D (A.mark u) l).start i / A.p (A.mark u)
/-- Expected observable at entry, summed over all branches at register state `u`. -/
def Machine.restart (v : (u : W) → (l : L) → X (A.mark u) l → ℝ) (u : W) :=
    ∑ l, ∑ i, A.entry u l i * v u l i
/-- Expected restart value after one register transition. -/
def Machine.next (v : (u : W) → (l : L) → X (A.mark u) l → ℝ) (u : W) :=
    ∑ w, A.reg u w * A.restart v w
/-- Generator combining motion inside a branch with exit and restart. -/
def Machine.gen (v : (u : W) → (l : L) → X (A.mark u) l → ℝ)
    (u : W) (l : L) (i : X (A.mark u) l) :=
    (A.D (A.mark u) l).motion (v u l) i +
    (A.D (A.mark u) l).exit i * (A.next v u - v u l i)

theorem Machine.entry_law (u : W) : ∑ l, ∑ i, A.entry u l i = 1 := by
  simp only [Machine.entry,← Finset.sum_div,A.weights,div_self (A.ppos _).ne']

theorem Machine.exit_flux (u : W) :
    (∑ l, ∑ i, A.π u l i * (A.D (A.mark u) l).exit i) = A.ν u := by
  simp only [Machine.π,mul_assoc,← Finset.mul_sum,Branch.exit_mass,A.weights]
  field_simp [(A.ppos _).ne']

theorem Machine.register_pair_flux (u w : W) :
    (∑ l, ∑ i, A.π u l i * ((A.D (A.mark u) l).exit i * A.reg u w)) =
      A.ν u * A.reg u w := by
  simp only [← mul_assoc,← Finset.sum_mul,A.exit_flux]

theorem Machine.arrival_flux (w : W) (k : L) (j : X (A.mark w) k) :
    (∑ u, ∑ l, ∑ i, A.π u l i * ((A.D (A.mark u) l).exit i * A.reg u w * A.entry w k j)) =
      A.ν w * A.entry w k j := by
  simp only [← mul_assoc,← Finset.sum_mul,A.exit_flux,A.inv]

theorem Machine.cross_intensity :
    (∑ u, ∑ l, ∑ i, A.π u l i * (A.D (A.mark u) l).exit i) = 1 := by
  simp only [A.exit_flux,A.nu1]

theorem Machine.pi_nonneg (w : W) (l : L) (i : X (A.mark w) l) : 0 ≤ A.π w l i := by
  let D := A.D (A.mark w) l
  have hh := green_law D.K D.a D.stochastic D.nonneg D.unitStart D.startNonneg D.rateNonneg
  exact mul_nonneg (div_nonneg (A.nu0 _) (A.ppos _).le) (mul_nonneg (hh.2 i) (D.pos i).le)

theorem Machine.pi_mass : (∑ u, ∑ l, ∑ i, A.π u l i) = ∑ m, ∑ l, ∑ i, (A.D m l).occ i := by
  classical
  let s (m : M) := ∑ l, ∑ i, (A.D m l).occ i
  have split (u : W) :
      ∑ m, (if A.mark u=m then A.ν u else 0)*(s m / A.p m) =
        A.ν u / A.p (A.mark u) * s (A.mark u) := by
    simp [ite_mul]; ring
  calc
    _ = ∑ u, A.ν u/A.p (A.mark u)*s (A.mark u) := by simp [Machine.π,s,Finset.mul_sum]
    _ = ∑ m, ∑ u, (if A.mark u=m then A.ν u else 0)*(s m / A.p m) := by
      simp only [← split]; rw [Finset.sum_comm]
    _ = _ := by simp only [← Finset.sum_mul,A.markLaw]; apply Finset.sum_congr rfl
                intro m _; field_simp [(A.ppos m).ne']; rfl

theorem Machine.stationary (v : (u : W) → (l : L) → X (A.mark u) l → ℝ) :
    (∑ u, ∑ l, ∑ i, A.π u l i * A.gen v u l i) = 0 := by
  have local_eq (u : W) : (∑ l, ∑ i, A.π u l i * A.gen v u l i) =
      -A.ν u * A.restart v u + A.ν u * A.next v u := by
    let c := A.ν u / A.p (A.mark u)
    have loc (l : L) (i : X (A.mark u) l) :
        A.π u l i * A.gen v u l i =
          c*((A.D (A.mark u) l).occ i * ((A.D (A.mark u) l).motion (v u l) i -
            (A.D (A.mark u) l).exit i * v u l i)) +
          (A.π u l i * (A.D (A.mark u) l).exit i) * A.next v u := by
      simp only [c,Machine.gen,Machine.π]; ring
    simp only [loc,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
      A.exit_flux,Branch.weak_balance,Machine.restart,Machine.entry]
    congr 1
    simp only [Finset.mul_sum,Finset.sum_neg_distrib, mul_neg]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro i _; dsimp [c]; ring
  simp only [local_eq, Finset.sum_add_distrib, neg_mul,Finset.sum_neg_distrib]
  have hn : (∑ u, A.ν u * A.next v u) = ∑ w, A.ν w * A.restart v w := by
    simp only [Machine.next,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]; simp only [← Finset.sum_mul,A.inv]
  rw [hn]; ring
end A62U12.Palm
