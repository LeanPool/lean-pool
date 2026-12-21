/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZYStationaryCost

/-! Time-biased endpoint payment for constant-rate chosen prefixes. The identity
is global: the change of expected internal jump count within a tilted branch
need not itself equal its time-payment. -/

@[expose] public section
noncomputable section
namespace A62U12.Work
open A62U12.Palm A62U12.Stopped A62U12.Physical
variable {Z : Type*} [Fintype Z]
/-- Restart a clock from its Green occupation law without changing its kernel or rate. -/
def renew (F : Clock Z) : Clock Z :=
  { F with a := F.g
           unitStart := (green_law F.K F.a F.stochastic F.nonneg F.unitStart F.startNonneg
             F.rateNonneg).1
           startNonneg := (green_law F.K F.a F.stochastic F.nonneg F.unitStart F.startNonneg
             F.rateNonneg).2 }
theorem second_law (F : Clock Z) :
    (∑ z, (renew F).g z) = 1 ∧ ∀ z, 0 ≤ (renew F).g z :=
  green_law _ _ (renew F).stochastic (renew F).nonneg (renew F).unitStart (renew
    F).startNonneg F.rateNonneg

variable {W M L : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype L]
  {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X) (F : Clock Z)
/-- Projection conditions transferring entrance weights and clock dynamics from a common clock
to the branches. -/
structure Lift (pr : (m : M) → (l : L) → Z → X m l) : Prop where
  init : ∀ m l (v : X m l → ℝ), (∑ z, F.a z * v (pr m l z)) = ∑ i, (A.D m l).a i * v i
  gen : ∀ m l (v : X m l → ℝ) z, F.res (v ∘ pr m l) z = (A.D m l).toClock.res v (pr m l z)
  part : ∀ z, ∑ m, ∑ l, (A.D m l).b (pr m l z) = 1
variable {A F} {pr : (m : M) → (l : L) → Z → X m l}
omit [∀ m l, DecidableEq (X m l)] in
theorem branch_time (P : Lift A F pr) (m : M) (l : L) :
    (∑ i, (A.D m l).occ i) = ∑ z, (renew F).g z * (A.D m l).b (pr m l z) := by
  let D := A.D m l
  have eq (z : Z) : (renew F).res (D.h ∘ pr m l) z = D.b (pr m l z) :=
    (P.gen m l D.h z).trans (D.harmonic _)
  rw [← show (∑ z, (renew F).g z * (renew F).res (D.h ∘ pr m l) z) =
       ∑ z, (renew F).g z * (A.D m l).b (pr m l z) by simp only [eq,D]]
  rw [(renew F).green_pair]
  exact (projected_green F D.toClock (pr m l) (P.init m l) (P.gen m l) D.h).symm

variable (A) in
theorem physical_hazard (x : Site A) :
    (∑ y, Physical.inner A x y) + (A.D _ _).exit x.2 = hazard (A.D _ _).toClock x.2 := by
  classical
  rcases x with ⟨s,i⟩
  let D := A.D (A.mark s.1) s.2
  rw [Fintype.sum_sigma, Finset.sum_eq_single s]
  · have e (j : X (A.mark s.1) s.2) :
        Physical.inner A ⟨s,i⟩ ⟨s,j⟩ = nextJump D i j * hazard D.toClock i := by
      simp only [Physical.inner,baseInner, ↓reduceDIte, pot,jump_tilt,tilt,jump,D]
      field_simp [(hazard_pos (A.D _ _).toClock i).ne',((A.D _ _).pos i).ne']
    simp_rw [e]; rw [← Finset.sum_mul]
    have h := congrArg (fun z => z*hazard D.toClock i) (transformed_event_row D i)
    simpa [finish,add_mul,(hazard_pos D.toClock i).ne',D] using h
  · intro t _ h; apply Finset.sum_eq_zero; intro j _; simp [Physical.inner,baseInner,h]
  · simp

variable (A) in
omit [∀ m l, DecidableEq (X m l)] in
theorem pooled_payment (r : L → ℝ) :
    (∑ x, rho A x * r x.1.2) = ∑ m, ∑ l, (∑ i, (A.D m l).occ i)*r l := by
  classical
  let s (m : M) := ∑ l, (∑ i, (A.D m l).occ i)*r l
  have split (u : W) : ∑ m, (if A.mark u=m then A.ν u else 0)*(s m / A.p m) =
      A.ν u / A.p (A.mark u) * s (A.mark u) := by simp [ite_mul]; ring
  calc
    _ = ∑ u, A.ν u/A.p (A.mark u)*s (A.mark u) := by
      simp only [sum_site,rho,Machine.π,s,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    _ = ∑ m, ∑ u, (if A.mark u=m then A.ν u else 0)*(s m / A.p m) := by
      simp only [←split]; rw [Finset.sum_comm]
    _ = _ := by simp only [←Finset.sum_mul,A.markLaw]; apply Finset.sum_congr rfl
                intro m _; field_simp [(A.ppos m).ne']; rfl

theorem traffic_endpoint (P : Lift A F pr) (r : L → ℝ)
    (hr : ∀ m l i, (∑ j, q (A.D m l).toClock i j) = r l) :
    traffic A = ∑ z, (renew F).g z * (∑ l, (∑ m, (A.D m l).b (pr m l z))*r l) := by
  have row (x : Site A) : (∑ y, Physical.inner A x y) + (∑ y, cross A x y) = 1+r x.1.2 := by
    rw [total_cross_row,physical_hazard,hazard,hr]
  have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => congrArg (rho A x * ·) (row x))
  simp only [mul_add,Finset.sum_add_distrib,mul_one,unit_boundary_traffic] at h
  have norm : (∑ x, rho A x) = 1 := by
    rw [sum_site]; exact (stationary_palm_certificate A F pr P.init P.gen P.part).1.1
  rw [norm,pooled_payment] at h
  have ht : traffic A = ∑ m, ∑ l, (∑ i, (A.D m l).occ i)*r l := by unfold traffic; linarith only [h]
  rw [ht,Finset.sum_comm]; simp_rw [branch_time P,Finset.sum_mul]
  calc
    _ = ∑ l, ∑ z, ∑ m, (renew F).g z * (A.D m l).b (pr m l z) * r l :=
      Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum,mul_assoc]
end A62U12.Work
