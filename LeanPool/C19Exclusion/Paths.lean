/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Exclusion.Propagation
public import LeanPool.C19Exclusion.Modes

/-! # Ordered paths and exact C19 weights -/

@[expose] public section

noncomputable section

namespace C19Bell.Whole
open LeanEinstein.V37Substrate LeanEinstein.Stage1 C19Born
open Stage1Native Stage1Native.SharedAction
open C19Born.Optics (tip)
open LeanDirac (CubicalCorner cubicalBit0 cubicalBit1 cubicalBit2)

/-- Translate both fields by the same displacement. -/
def shift (a : Site) (q : C19Born.Field) : C19Born.Field :=
  ⟨fun x => q.psi (x-a), fun x => q.chi (x-a)⟩

theorem translated {h : ℝ} {f : History} (hf : FreelyEvolves h f) (a : Site) (n : ℕ) :
    run h (shift a (f 0)) (shift a (f 1)) n = shift a (f n) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n l r =>
    unfold run at l r ⊢
    rw [InfiniteDynamics.evolve,l,r,unique_step (hf n) (next_step h _ _)]
    apply (State.mk.injEq ..).mpr
    have loc (x : Site) :
        cell (C19Born.next h (shift a (f n)) (shift a (f (n+1)))) x =
        cell (C19Born.next h (f n) (f (n+1))) (x-a) := by
      have e (d : C19Neighbor) :
          infiniteGeometry.neighbor x d - a = infiniteGeometry.neighbor (x-a) d := by
        funext j
        change x j + c19Coord j d - a j = x j - a j + c19Coord j d
        omega
      have st (v : Site → C3) : lap (fun y => v (y-a)) x = lap v (x-a) := by
        funext j
        simp only [lap,scalarC19Laplacian,e]
      have w : areaLap (shift a (f (n+1))) x = areaLap (f (n+1)) (x-a) :=
        st (Count.W (f (n+1)))
      have c : lap (shift a (f (n+1))).chi x = lap (f (n+1)).chi (x-a) :=
        st (f (n+1)).chi
      simp only [cell,C19Born.next,gradP,gradC,w,c]
      rfl
    exact ⟨funext fun x => congrArg Prod.fst (loc x),funext fun x => congrArg Prod.snd (loc x)⟩

/-- Neighbor of the observation site. -/
abbrev atD (d : C19Neighbor) := Count.nb (tip 0) d

/-- Weight of all second legs through a specified neighbor. -/
def routeWeight (d : C19Neighbor) : ℝ :=
  ∑ e : C19Neighbor, if Count.nb (atD d) e = tip 1 then c19Weight e else 0

/-- Sum of products of the two bond weights. One face-face path
contributes four. Four edge-edge paths contribute one each. -/
theorem weights : ∑ d : C19Neighbor, c19Weight d * routeWeight d = 8 := by
  have path (d : C19Neighbor) : routeWeight d =
      if d = 1 then 2 else if d = 6 ∨ d = 7 ∨ d = 10 ∨ d = 11 then 1 else 0 := by
    let back : C19Neighbor → C19Neighbor := fun i =>
      if i = 6 then 7 else if i = 7 then 6 else if i = 10 then 11 else if i = 11 then 10 else 1
    have unique : ∀ i j, j ≠ back i → Count.nb (atD i) j ≠ tip 1 := by
      intro i
      fin_cases i <;> decide
    unfold routeWeight
    rw [Finset.sum_eq_single (back d)]
    · have check : ∀ i, Count.nb (atD i) (back i) = tip 1 ↔
          i = 1 ∨ i = 6 ∨ i = 7 ∨ i = 10 ∨ i = 11 := by decide
      simp only [check d]
      fin_cases d <;> norm_num [back,c19Weight,LeanDirac.c19Weight]
    · intro j _ ne
      simp [unique d j ne]
    · simp
  simp only [path]
  norm_num [Fin.sum_univ_succ,c19Weight,LeanDirac.c19Weight]

end C19Bell.Whole

namespace C19Bell.Whole
open LeanDirac C19Heisenberg C19Pauli C19Born
open Creation (electron)

theorem electron_linear (copy : Bool) (k : LatticeMomentum) (c : ℂ) (v : UniformCell2) :
    electron copy k (fun j => c*v j) = fun j => c*electron copy k v j := by
  have s : spinor k (fun j => c*v j) = fun j => c*spinor k v j := by
    unfold spinor canonicalSpectralMomentumReadout
    rw [canonical_spectral_readout_positive_phase _ _ _ _ _ (shell_pos _).ne',
        canonical_spectral_readout_positive_phase _ _ _ _ _ (shell_pos _).ne']
    funext j
    fin_cases j <;> simp [normalizedPositiveFrequencyEmbedding,positivePauliSpatial] <;> ring
  unfold electron
  rw [s]
  simpa only [zero_mul,add_zero] using embed_linear copy c 0 (spinor k v) (spinor k v)

end C19Bell.Whole

namespace C19Bell.SharedCorner
open LeanEinstein.V37Substrate LeanEinstein.Stage1 C19Born C19Pauli
open Stage1Native Stage1Native.SharedAction
open C19Born.Optics (tip overlap)
open LeanDirac (UniformCell2)
open Arrival (memory rot)
open scoped ComplexConjugate
open Whole (atD routeWeight shift)

/-- Two distinct launch sites in the common axial reference field. -/
def seed (u v : UniformCell2) : C19Born.Field :=
  ⟨fun x => if x = tip 8 then Action.lift2 u else
     if x = tip 1 then Action.lift2 v else 0, fun _ => Receiver.axial⟩

/-- Free run with a common initial phase step on the two sites. -/
def flow (h : ℝ) (u v : UniformCell2) :=
  run h (seed (rot u) (rot v)) (seed u v)

theorem live (h : ℝ) (u v : UniformCell2) : FreelyEvolves h (flow h u v) := free _ _ _

theorem charged (h : ℝ) (u v : UniformCell2) :
    localCharge h (flow h u v) 0 (tip 8) = Angles.size u / h ∧
    localCharge h (flow h u v) 0 (tip 1) = Angles.size v / h := by
  constructor <;> simp [flow,localCharge,pairAt,run,InfiniteDynamics.evolve,seed,
      show tip 1 ≠ tip 8 by decide,
      Receiver.transverse,Live.charge,rot,Action.lift2,
      Angles.size,LeanDirac.uniformCell2Density,Fin.sum_univ_two,
      Complex.mul_im,Complex.normSq_apply] <;> ring

theorem alone (h : ℝ) (u : UniformCell2) (n : ℕ) :
    flow h u 0 n = shift (tip 3) (Arrival.flight h u 0 n) := by
  have s (a : UniformCell2) : seed a 0 = shift (tip 3) (Arrival.sides a 0) := by
    apply (State.mk.injEq ..).mpr
    refine ⟨?_,rfl⟩
    funext x
    have e : x - tip 3 = tip 0 ↔ x = tip 8 := by
      rw [sub_eq_iff_eq_add,show tip 0 + tip 3 = tip 8 by decide]
    have z : Action.lift2 0 = 0 := by funext j; fin_cases j <;> rfl
    simp [Arrival.sides,e,z]
  rw [← Whole.translated (Arrival.live h u 0)]
  have r : rot 0 = 0 := by funext j; simp [rot]
  change run h (seed (rot u) (rot 0)) (seed u 0) n =
    run h (shift (tip 3) (Arrival.sides (rot u) (rot 0))) (shift (tip 3) (Arrival.sides u 0)) n
  rw [r,s,s]

theorem silent (h : ℝ) (u v : UniformCell2) (x : Site) (z : x ≠ tip 1)
    (a : ∀ d, Count.nb x d ≠ tip 1) :
    cell (flow h u v 2) x = cell (flow h u 0 2) x := by
  apply step_local h (p := seed (rot u) (rot v)) (q := seed u v)
    (r := seed (rot u) (rot 0)) (s := seed u 0)
  · simp [cell,seed,z]
  · simp [cell,seed,z]
  · intro d
    simp [cell,seed,Count.nb] at a ⊢
    simp [a d]

theorem early (h : ℝ) (u v : UniformCell2) :
    (flow h u v 2).chi (tip 0) = Receiver.axial ∧
    (flow h u v 2).psi (tip 0) = Corner.times (4*(h:ℂ)^2) (Action.lift2 u) := by
  have e := silent h u v (tip 0) (by decide) (by decide)
  rw [alone] at e
  simp only [cell,shift,show tip 0 - tip 3 = tip 9 by decide,Prod.mk.injEq] at e
  rw [e.1,e.2]
  exact Arrival.edge h u 0

theorem second (h : ℝ) (u v : UniformCell2) :
    flow h u v 2 = C19Born.next h (seed (rot u) (rot v)) (seed u v) :=
  unique_step (live h u v 0) (next_step h _ _)

theorem vacant (h : ℝ) (u v : UniformCell2) (x : Site) (p : x ≠ tip 8) (q : x ≠ tip 1) :
    (flow h u v 2).chi x = Receiver.axial := by
  have l : lap (seed u v).chi x = 0 := by
    funext i
    simp [lap,scalarC19Laplacian,seed]
  rw [second]
  change advance h Receiver.axial Receiver.axial (gradC (seed u v) x) = _
  rw [gradC,show (seed u v).psi x = 0 by simp [seed,p,q],l]
  unfold InfiniteDynamics.regulatorGradient
  funext i
  fin_cases i <;> norm_num [advance,seed,c3Add,LeanDirac.c3Add,
      c3ScaleReal,LeanDirac.c3ScaleReal,Receiver.axial,adj,density,
    Fin.sum_univ_succ,Complex.normSq_apply]

theorem occupied (h : ℝ) (u v : UniformCell2) :
    cell (flow h u v 2) (tip 8) = cell (flow h u 0 2) (tip 8) :=
  silent h u v (tip 8) (by decide) (by decide)

theorem same_lap (h : ℝ) (u v : UniformCell2) :
    lap (flow h u v 2).chi (tip 0) = lap (flow h u 0 2).chi (tip 0) := by
  have e (d : C19Neighbor) :
      (flow h u v 2).chi (atD d) = (flow h u 0 2).chi (atD d) := by
    by_cases p : atD d = tip 8
    · rw [p]
      exact (Prod.mk.inj (occupied h u v)).2
    have q : atD d ≠ tip 1 := by fin_cases d <;> decide
    rw [vacant h u v _ p q,vacant h u 0 _ p q]
  unfold atD Count.nb at e
  funext j
  simp only [lap,scalarC19Laplacian,e,(early h u v).1,(early h u 0).1]

end C19Bell.SharedCorner
