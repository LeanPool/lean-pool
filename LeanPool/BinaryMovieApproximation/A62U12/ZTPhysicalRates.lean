/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZSInternalEntropy

/-! Flattening the actual internal/exit/register/restart generator. The raw
array B below need not have zero row sum, nor be a reference Markov law. -/

@[expose] public section
noncomputable section
namespace A62U12.Physical
open A62U12.Palm A62U12.Stopped
variable {W M L : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype L]
  {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
/-- Physical site consisting of a register state, a branch label and an internal state. -/
abbrev Site := Σ s : W × L, X (A.mark s.1) s.2
/-- Conditioning potential at the internal state of a physical site. -/
def pot (x : Site A) := (A.D (A.mark x.1.1) x.1.2).h x.2
/-- Original branch entrance weight of a physical site. -/
def initial (x : Site A) := (A.D (A.mark x.1.1) x.1.2).a x.2
/-- Exit-source weight of a physical site before conditioning. -/
def score (x : Site A) := (A.D (A.mark x.1.1) x.1.2).b x.2
/-- Normalizer of the register mark carried by a site. -/
def prob (x : Site A) := A.p (A.mark x.1.1)
/-- Stationary occupation weight of a physical site. -/
def rho (x : Site A) := A.π x.1.1 x.1.2 x.2
/-- Original internal jump rate, zero unless both sites share a register and branch. -/
def baseInner (x y : Site A) : ℝ := by
  classical
  exact if e : y.1=x.1 then q (A.D (A.mark x.1.1) x.1.2).toClock x.2 (e ▸ y.2) else 0
/-- Internal jump rate tilted by the ratio of destination and source potentials. -/
def inner (x y : Site A) := baseInner A x y * pot A y / pot A x
/-- Rate for exit, change of register and entry at the destination site. -/
def cross (x y : Site A) :=
  (A.D (A.mark x.1.1) x.1.2).exit x.2 * A.reg x.1.1 y.1.1 * A.entry y.1.1 y.1.2 y.2
/-- Full physical transition rate, adding internal motion and branch crossings. -/
def physical (x y : Site A) := inner A x y + cross A x y
/-- Unconditioned crossing weight from exit source, register choice and normalized destination
entrance. -/
def rawCross (x y : Site A) := score A x * A.reg x.1.1 y.1.1 * initial A y / prob A y
/-- Unconditioned rate combining same-branch jumps and crossing weights. -/
def raw (x y : Site A) := baseInner A x y + rawCross A x y
omit [∀ m l, DecidableEq (X m l)] in
theorem pot_pos (x : Site A) : 0 < pot A x := (A.D _ _).pos _
theorem physical_conjugate (x y : Site A) :
    physical A x y = raw A x y * pot A y / pot A x := by
  simp only [physical,raw,inner,cross,rawCross,pot,prob,score,initial,
    Branch.exit,Machine.entry,Branch.start]; ring
theorem raw_nonneg (x y : Site A) : 0 ≤ raw A x y := by
  apply add_nonneg
  · unfold baseInner; split <;> first | exact q_nonneg _ _ _ | exact le_rfl
  · exact div_nonneg (mul_nonneg (mul_nonneg ((A.D _ _).exitNonneg _) (A.reg0 _ _))
      ((A.D _ _).startNonneg _)) (A.ppos _).le

omit [∀ m l, DecidableEq (X m l)] in
theorem sum_site (f : Site A → ℝ) :
    (∑ x, f x) = ∑ u, ∑ l, ∑ i, f ⟨(u,l),i⟩ := by
  rw [Fintype.sum_sigma,Fintype.sum_prod_type]

theorem inner_row (v : Site A → ℝ) (s : W × L) (i : X (A.mark s.1) s.2) :
    (∑ y, inner A ⟨s,i⟩ y * (v y - v ⟨s,i⟩)) =
      (A.D (A.mark s.1) s.2).motion (fun j => v ⟨s,j⟩) i := by
  classical
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single s]
  · unfold Branch.motion
    apply Finset.sum_congr rfl; intro j _
    have eqb : baseInner A ⟨s,i⟩ ⟨s,j⟩ = q (A.D (A.mark s.1) s.2).toClock i j := by
      simp [baseInner]
    rw [inner,eqb]
    by_cases e : j=i
    · subst j; simp
    · simp only [pot,Branch.inside,tilt]; unfold q; simp only [e,↓reduceIte]; ring
  · intro t _ hts; apply Finset.sum_eq_zero; intro j _; simp [inner,baseInner,hts]
  · simp

omit [∀ m l, DecidableEq (X m l)] in
theorem cross_row (f : Site A → ℝ) (x : Site A) :
    (∑ y, cross A x y * f y) =
      (A.D (A.mark x.1.1) x.1.2).exit x.2 * A.next (fun u l i => f ⟨(u,l),i⟩) x.1.1 := by
  simp only [sum_site A,cross,Machine.next,Machine.restart,Finset.mul_sum,mul_assoc]
omit [∀ m l, DecidableEq (X m l)] in
theorem total_cross_row (x : Site A) : (∑ y,
    cross A x y) = (A.D (A.mark x.1.1) x.1.2).exit x.2 := by
  simpa only [mul_one,Machine.next,Machine.restart,A.entry_law,A.row1] using
    cross_row A (fun _ => 1) x
theorem generator_row (v : Site A → ℝ) (x : Site A) :
    (∑ y, physical A x y * (v y-v x)) = A.gen (fun u l i => v ⟨(u,l),i⟩) x.1.1 x.1.2 x.2 := by
  rcases x with ⟨⟨u,l⟩,i⟩
  simp only [physical,add_mul,Finset.sum_add_distrib,inner_row,Machine.gen]
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,cross_row,total_cross_row]
theorem stationary_gradient (v : Site A → ℝ) :
    (∑ x, rho A x * ∑ y, physical A x y * (v y-v x)) = 0 := by
  simp_rw [generator_row A v]; rw [sum_site]; exact A.stationary _
omit [∀ m l, DecidableEq (X m l)] in
theorem unit_boundary_traffic : (∑ x, rho A x * ∑ y, cross A x y) = 1 := by
  simp_rw [total_cross_row A]; rw [sum_site]; exact A.cross_intensity
end A62U12.Physical
