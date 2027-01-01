/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Exclusion.Addition

/-! # Locality, invariant plane and free arrival -/

@[expose] public section

noncomputable section

namespace C19Bell
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction C19Born

private theorem lap_eq {p q : Site → C3} {x : Site}
    (hc : p x = q x) (hn : ∀ d, p (infiniteGeometry.neighbor x d) =
      q (infiniteGeometry.neighbor x d)) : lap p x = lap q x := by
  funext j
  unfold lap scalarC19Laplacian
  apply Finset.sum_congr rfl
  intro d _
  simp only [hc, hn d]

/-- Both on-site forces and the two spatial terms use the same incoming sites. -/
theorem step_local (h : ℝ) {p q r s : C19Born.Field} {x : Site}
    (hp : cell p x = cell r x) (hq : cell q x = cell s x)
    (hn : ∀ d, cell q (infiniteGeometry.neighbor x d) =
      cell s (infiniteGeometry.neighbor x d)) :
    cell (C19Born.next h p q) x = cell (C19Born.next h r s) x := by
  simp only [cell, Prod.mk.injEq] at hp hq hn
  have a : areaLap q x = areaLap s x := by
    unfold areaLap InfiniteDynamics.W
    apply lap_eq
    · rw [hq.1, hq.2]
    · intro d
      rw [(hn d).1, (hn d).2]
  have c : lap q.chi x = lap s.chi x := lap_eq hq.2 fun d => (hn d).2
  simp only [cell, C19Born.next, gradP, gradC, hp.1, hp.2, hq.1, hq.2, a, c]

open C19Born C19Born.Angles C19Pauli LeanEinstein.Stage1
open LeanDirac (UniformCell2 CubicalCell4)
open LeanEinstein.V37Substrate (C3)

/-- A site with no local matter retains the constant axial substrate. -/
theorem vacant_axial (h : ℝ) {p q : C19Born.Field} {x : Site}
    (empty : q.psi x = 0) (previous : p.chi x = Receiver.axial)
    (background : q.chi = fun _ => Receiver.axial) :
    (C19Born.next h p q).chi x = Receiver.axial := by
  have laplacian_zero : lap q.chi x = 0 := by
    rw [background]
    funext j
    simp [lap, scalarC19Laplacian]
  change advance h (p.chi x) (q.chi x) (gradC q x) = _
  rw [gradC, empty, laplacian_zero, previous, background]
  unfold InfiniteDynamics.regulatorGradient
  funext j
  fin_cases j <;> norm_num [advance, c3Add, LeanDirac.c3Add,
    c3ScaleReal, LeanDirac.c3ScaleReal, Receiver.axial, adj, density,
    Fin.sum_univ_succ, Complex.normSq_apply]

/-- Transverse components at a given site and layer. -/
def pairAt (f : History) (k : ℕ) (x : Site) := Receiver.transverse ((f k).psi x)

/-- Signed turn from two consecutive transverse samples. -/
def localCharge (h : ℝ) (f : History) (k : ℕ) (x : Site) :=
  Live.charge h (pairAt f k x) (pairAt f (k+1) x)

namespace Corner
open LeanEinstein.V37Substrate

/-- Multiply every field component by the same complex scalar. -/
def times (a : ℂ) (v : C3) : C3 := fun j => a * v j

end Corner
end C19Bell

namespace C19Bell.Arrival
open LeanEinstein.V37Substrate LeanEinstein.Stage1 C19Born C19Pauli
open Stage1Native Stage1Native.SharedAction
open C19Born.Optics (quarter tip overlap)
open LeanDirac (UniformCell2)
open Complex (I)
open scoped ComplexConjugate

/-- The matter plane and its complementary substrate axis. -/
def transverse (q : C19Born.Field) := ∀ x, q.psi x 2 = 0 ∧ q.chi x 0 = 0 ∧ q.chi x 1 = 0

theorem plane {q : C19Born.Field} (hq : transverse q) (x : Site) :
    InfiniteDynamics.W q x 0 = 0 ∧ areaLap q x 0 = 0 ∧
    gradP q x 2 = 0 ∧ gradC q x 0 = 0 ∧ gradC q x 1 = 0 := by
  have w (y) : wedge (q.chi y) (q.psi y) 0 = 0 := by
    simp [wedge,(hq y).2.1,(hq y).2.2]
  have a : areaLap q x 0 = 0 := by simp [areaLap,lap,scalarC19Laplacian,w]
  have z0 (y) := (hq y).2.1
  have z1 (y) := (hq y).2.2
  have l0 : lap q.chi x 0 = 0 := by simp [lap,scalarC19Laplacian,z0]
  have l1 : lap q.chi x 1 = 0 := by simp [lap,scalarC19Laplacian,z1]
  exact ⟨w x,a,by simp [gradP,InfiniteDynamics.matterGradient,c3Add,LeanDirac.c3Add,
      c3ScaleReal,LeanDirac.c3ScaleReal,adj,z0,z1,(hq x).1],
    by simp [gradC,InfiniteDynamics.regulatorGradient,c3Add,LeanDirac.c3Add,
      c3ScaleReal,LeanDirac.c3ScaleReal,adj,z0,l0,a,(hq x).1],
    by simp [gradC,InfiniteDynamics.regulatorGradient,c3Add,LeanDirac.c3Add,
      c3ScaleReal,LeanDirac.c3ScaleReal,adj,z1,l1,a,(hq x).1]⟩

theorem invariant {h : ℝ} {f : History} (hf : FreelyEvolves h f)
    (h0 : transverse (f 0)) (h1 : transverse (f 1)) : ∀ n, transverse (f n) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n a b =>
    intro x
    obtain ⟨_,_,p,c,d⟩ := plane b x
    rw [unique_step (hf n) (next_step h _ _)]
    simp [C19Born.next,advance,(a x).1,(a x).2.1,(a x).2.2,
      (b x).1,(b x).2.1,(b x).2.2,p,c,d]

/-- Two sources on opposite faces of the origin. -/
def sides (u v : UniformCell2) : C19Born.Field :=
  ⟨fun x => if x = tip 0 then Action.lift2 u else
     if x = tip 1 then Action.lift2 v else 0, fun _ => Receiver.axial⟩

/-- Free evolution of the facing sources. -/
def flight (h : ℝ) (u v : UniformCell2) :=
  run h (sides (quarter u) (quarter v)) (sides u v)

theorem live (h : ℝ) (u v : UniformCell2) :
    FreelyEvolves h (flight h u v) := free _ _ _

theorem axial (h : ℝ) (u v : UniformCell2) (n : ℕ) :
    transverse (flight h u v n) := by
  have t (a b : UniformCell2) : transverse (sides a b) := by
    intro x
    simp [sides,Receiver.axial]
    split_ifs <;> rfl
  exact invariant (live h u v) (t _ _) (t _ _) n

private theorem vacant (h : ℝ) (u v b : UniformCell2) (x : Site)
    (a : x ≠ tip 0) (c : x ≠ tip 1)
    (force : ∀ j, areaLap (sides u v) x j =
      -wedge Receiver.axial (Action.lift2 b) j) :
    let q := flight h u v 2
    q.chi x = Receiver.axial ∧
    q.psi x = Corner.times (2*(h:ℂ)^2) (Action.lift2 b) := by
  intro q
  have z (r s : UniformCell2) : (sides r s).psi x = 0 := by simp [sides,a,c]
  have e : q = C19Born.next h (sides (quarter u) (quarter v)) (sides u v) :=
    unique_step (live h u v 0) (next_step h _ _)
  rw [e]
  constructor
  · exact vacant_axial h (z u v) rfl rfl
  · change advance h _ _ (gradP (sides u v) x) = _
    rw [gradP,z,z]
    unfold InfiniteDynamics.matterGradient
    funext j
    fin_cases j <;> simp only [advance,c3Add,LeanDirac.c3Add,
      c3ScaleReal,LeanDirac.c3ScaleReal,adj,force] <;>
      norm_num [sides,Receiver.axial,wedge,Action.lift2,Corner.times,map_ofNat] <;> ring

theorem edge (h : ℝ) (u v : UniformCell2) :
    let q := flight h u v 2
    q.chi (tip 9) = Receiver.axial ∧
    q.psi (tip 9) = Corner.times (4*(h:ℂ)^2) (Action.lift2 u) := by
  have k := vacant h u v (u+u) (tip 9) (by decide) (by decide)
  have a : ∀ d : C19Neighbor, infiniteGeometry.neighbor (tip 9) d = tip 0 ↔ d = 3 := by decide
  have b : ∀ d : C19Neighbor, infiniteGeometry.neighbor (tip 9) d ≠ tip 1 := by decide
  have z : wedge Receiver.axial 0 = 0 := by funext i; fin_cases i <;> simp [wedge]
  have e : tip 9 ≠ tip 0 := by decide
  have f : tip 9 ≠ tip 1 := by decide
  specialize k (by
    intro j
    unfold areaLap InfiniteDynamics.W lap scalarC19Laplacian
    rw [Finset.sum_eq_single 3]
    · fin_cases j <;> norm_num [sides,a,e,f,c19Weight,LeanDirac.c19Weight,wedge,
        Receiver.axial,Action.lift2] <;> ring
    · intro d _ hd
      simp [sides,a d,b d,e,f,hd,z]
    · simp)
  refine ⟨k.1,k.2.trans ?_⟩
  funext j
  fin_cases j <;> simp [Corner.times,Action.lift2] <;> ring

/-- Collinearity in the two transverse coordinates. -/
def along (u : UniformCell2) (p : C3) := u 0 * p 1 = u 1 * p 0

private theorem preserves (u : UniformCell2) {q : C19Born.Field}
    (t : transverse q) (s : ∀ x, along u (q.psi x)) (x : Site) :
    along u (gradP q x) := by
  have w (y : Site) : u 0 * InfiniteDynamics.W q y 2 = u 1 * InfiniteDynamics.W q y 1 := by
    simp only [InfiniteDynamics.W,wedge,(t y).1,mul_zero,zero_sub]
    unfold along at s
    linear_combination -(q.chi y 2) * s y
  have eq : u 0 * areaLap q x 2 = u 1 * areaLap q x 1 := by
    unfold areaLap InfiniteDynamics.W lap scalarC19Laplacian
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    dsimp only
    linear_combination (c19Weight d : ℂ) * (w x - w (infiniteGeometry.neighbor x d))
  unfold along at *
  simp only [gradP,InfiniteDynamics.matterGradient,c3Add,LeanDirac.c3Add,
      c3ScaleReal,LeanDirac.c3ScaleReal,adj,
    (plane t x).2.1,mul_zero,zero_sub]
  linear_combination ((density (q.chi x) + density (q.psi x) : ℝ) : ℂ) * s x -
    ((2/19^2 : ℝ) : ℂ) * conj (q.chi x 2) * eq

/-- A collinear launch stays collinear at every site for all updates,
regardless of amplitude and the complex factor between inputs. -/
theorem locked (h : ℝ) (u v : UniformCell2) (e : Exchange.det u v = 0) (n : ℕ) :
    ∀ x, along u ((flight h u v n).psi x) := by
  have eq := sub_eq_zero.mp e
  induction n using Nat.twoStepInduction with
  | zero =>
    intro x
    change along u ((sides (quarter u) (quarter v)).psi x)
    simp only [sides]
    split_ifs <;> simp only [along,Action.lift2,quarter,Pi.zero_apply,mul_zero] <;>
      first | ring1 | linear_combination I * eq
  | one =>
    intro x
    change along u ((sides u v).psi x)
    simp only [sides]
    split_ifs <;> simp [along,Action.lift2,eq,mul_comm]
  | more n a b =>
    intro x
    have c := preserves u (axial h u v (n+1)) b x
    rw [unique_step (live h u v n) (next_step h _ _)]
    unfold along at *
    simp only [C19Born.next,advance]
    linear_combination 2 * b x - a x - (h:ℂ)^2 * c

/-- Both arguments are committed field layers at the very same site. -/
def memory (p q : C19Born.Field) (x : Site) : ℂ := wedge (p.psi x) (q.psi x) 0

end C19Bell.Arrival
