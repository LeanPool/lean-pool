/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Dipole.OrbitLaw

/-! Strict finite Ising odds in the actual original Gibbs model, including
the possible omitted zero-magnetization sector. -/

@[expose] public section

noncomputable section
namespace C183Dipole
variable {L : ℕ} [NeZero L]

open Classical Finset C183X in
/-- Flips every spin in a configuration. -/
def invert (a : Mark L) := rowAction (fun _=>false) a
open Classical Finset C183X in
/-- The sum of all spins on the torus. -/
def magnet (a : Mark L) := ∑ x, ∑ y,spin (a x y)
open Classical Finset C183X in
/-- The sum of nearest-neighbor spin products in the two forward coordinate directions. -/
def exchange (a : Mark L) :=
  ∑ x,∑ y,(spin (a x y)*spin (a (x+1) y)+spin (a x y)*spin (a x (y+1)))
open Classical Finset C183X in
/-- The sum of products of the mark-induced physical field and the spins. -/
def interaction (t : ℝ) (a σ : Mark L) :=
  ∑ x,∑ y,physicalField t a x y*spin (σ x y)
open Classical Finset C183X in
/-- The Gibbs exponent combining exchange and field interaction at inverse temperature `β`. -/
def nativeExponent (β J t : ℝ) (a σ : Mark L) :=
  β*J*exchange σ+β*interaction t a σ

open Classical Finset C183X in
/-- The Gibbs partition sum restricted to strictly positive or strictly negative magnetization. -/
def strictPartition (β J t : ℝ) (a : Mark L) (side : Bool) :=
  ∑ σ : Mark L, if 0<spin side*magnet σ then Real.exp (nativeExponent β J t a σ) else 0

open Classical Finset C183X in
/-- The log ratio of the positive to the negative magnetization partition sums. -/
def actualOdds (β J t : ℝ) (a : Mark L) :=
  Real.log (strictPartition β J t a true/strictPartition β J t a false)

open Classical Finset C183X in
omit [NeZero L] in
theorem invert_spin (a : Mark L) (x y : ZMod L) : spin (invert a x y)= -spin (a x y) := by
  change spin (turn false (a x y))=_
  rw [spin_turn,show spin false=(-1:ℝ) from rfl]
  ring

open Classical Finset C183X in
theorem magnet_invert (a : Mark L) : magnet (invert a)= -magnet a := by
  simp only [magnet,invert_spin,sum_neg_distrib]

open Classical Finset C183X in
theorem exchange_invert (a : Mark L) : exchange (invert a)=exchange a := by
  simp only [exchange,invert_spin,neg_mul_neg]

open Classical Finset C183X in
omit [NeZero L] in
theorem native_field_invert (t : ℝ) (a : Mark L) (x y : ZMod L) :
    physicalField t (invert a) x y= -physicalField t a x y := by
  simp [invert,field_action,spin]

open Classical Finset C183X in
theorem native_energy_invert (β J t : ℝ) (a σ : Mark L) :
    nativeExponent β J t (invert a) (invert σ)=nativeExponent β J t a σ := by
  simp only [nativeExponent,exchange_invert,interaction,native_field_invert,invert_spin,neg_mul_neg]

open Classical Finset C183X in
theorem strict_positive (β J t : ℝ) (a : Mark L) (side : Bool) :
    0<strictPartition β J t a side := by
  let σ : Mark L := fun _ _=>side
  have hn : (0:ℝ)<Fintype.card (ZMod L) := by exact_mod_cast Fintype.card_pos
  have hh : 0<spin side*magnet σ := by
    have eq : spin side*magnet σ=(Fintype.card (ZMod L):ℝ)^2 := by
      simp only [magnet,σ,sum_const,card_univ,nsmul_eq_mul]
      calc
        _ = (Fintype.card (ZMod L):ℝ)^2*spin side^2 := by ring
        _ = _ := by rw [spin_square,mul_one]
    rw [eq]
    positivity
  unfold strictPartition
  have ls := single_le_sum (f:=fun σ : Mark L =>
    if 0<spin side*magnet σ then Real.exp (nativeExponent β J t a σ) else 0)
    (fun s _=>by split <;> positivity) (mem_univ σ)
  have hpos : 0<(if 0<spin side*magnet σ then Real.exp (nativeExponent β J t a σ) else 0) := by
    rw [ite_eq_left hh]
    exact Real.exp_pos _
  exact hpos.trans_le ls

open Classical Finset C183X in
theorem strict_partition_invert (β J t : ℝ) (a : Mark L) (side : Bool) :
    strictPartition β J t (invert a) side = strictPartition β J t a (!side) := by
  let e : Mark L≃Mark L := (rowAction_involution (fun _=>false)).toPerm invert
  unfold strictPartition
  rw [←e.sum_comp (fun σ=>
    if 0<spin side*magnet σ then Real.exp (nativeExponent β J t (invert a) σ) else 0)]
  apply sum_congr rfl
  intro σ _
  have s : spin side*(-magnet σ)=spin (!side)*magnet σ := by cases side <;> simp [spin]
  change (if 0<spin side*magnet (invert σ)
    then Real.exp (nativeExponent β J t (invert a) (invert σ)) else 0)=_
  rw [magnet_invert,native_energy_invert,s]

open Classical Finset C183X in
theorem native_odds_invert (β J t : ℝ) (a : Mark L) :
    actualOdds β J t (invert a)= -actualOdds β J t a := by
  have p := strict_positive β J t a true
  have m := strict_positive β J t a false
  unfold actualOdds
  rw [strict_partition_invert,strict_partition_invert]
  change Real.log (strictPartition β J t a false/strictPartition β J t a true)=_
  rw [Real.log_div m.ne' p.ne',Real.log_div p.ne' m.ne']
  ring

open Classical Finset C183X in
/-- The permutation of an absolute-field fiber induced by a row action. -/
def fiberTurn (t : ℝ) (a : Mark L) (s : Code L) :
    {b : Mark L // absField t b=absField t a} ≃ {b : Mark L // absField t b=absField t a} :=
  (show Function.Involutive (fun b : {b : Mark L // absField t b=absField t a} =>
    ⟨rowAction s b.val,(abs_action t _ _).trans b.property⟩) from
      fun b => Subtype.ext (rowAction_involution s b.val)).toPerm _

open Classical Finset C183X in
theorem inside_fiber_invariant (t : ℝ) (a : Mark L) (s : Code L) (f : Mark L → ℝ) :
    conditionalFair t a (fun b=>f (rowAction s b))=conditionalFair t a f :=
  avg_equiv (fiberTurn t a s) (fun b=>f b.val)

open Classical Finset C183X in
theorem actual_conditional_odds_symmetric (β J t : ℝ) (a : Mark L) (f : ℝ → ℝ) :
    conditionalFair t a (fun b=>f (actualOdds β J t b))=
      conditionalFair t a (fun b=>f (-actualOdds β J t b)) := by
  have h := inside_fiber_invariant t a (fun _=>false) (fun b=>f (actualOdds β J t b))
  change conditionalFair t a (fun b=>f (actualOdds β J t (invert b)))=_ at h
  simp_rw [native_odds_invert] at h
  exact h.symm

open Classical Finset C183X in
theorem actual_favored_sign_equiprobable (β J t : ℝ) (a : Mark L) :
    conditionalFair t a (fun b=>if 0<actualOdds β J t b then 1 else 0)=
      conditionalFair t a (fun b=>if actualOdds β J t b<0 then 1 else 0) := by
  simpa only [neg_pos] using actual_conditional_odds_symmetric β J t a
    (fun r=>if 0<r then 1 else 0)

end C183Dipole
