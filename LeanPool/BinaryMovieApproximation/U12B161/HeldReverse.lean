/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B161.BoundaryBlock

/-! Reversal of an entire microscopic block record, including the
residence time attached to each microstate. The left and right outward
orders are literal reverses, not independent assumptions on the target. -/

@[expose] public section
namespace U12B161
open A62U12.Ideal A62U12.Path Set
noncomputable section


variable {X : Type*}

/-- Product of edge weights along the route from `i` through the listed intermediate states to
`j`. -/
def bridgeWeight (q : X → X → ℝ) (i j : X) : List X → ℝ
  | [] => q i j
  | z :: ls => q i z * bridgeWeight q z j ls

theorem bridge_snoc (q : X → X → ℝ) (i j z : X) (ls : List X) :
    bridgeWeight q i j (ls ++ [z]) = bridgeWeight q i z ls * q z j := by
  induction ls generalizing i with
  | nil => rfl
  | cons a ls ih => simp only [List.cons_append, bridgeWeight, ih, mul_assoc]

theorem bridge_reversed (q : X → X → ℝ) (i j : X) (ls : List X) :
    bridgeWeight q j i ls.reverse = bridgeWeight (fun x y => q y x) i j ls := by
  induction ls generalizing i j with
  | nil => rfl
  | cons a ls ih => simp only [List.reverse_cons, bridge_snoc, ih, bridgeWeight, mul_comm]

/-- A full microscopic record before the last unspent waiting time.
The supplied intermediate microstates are paired with their own full
residence times. -/
def departures (j : X) (first : ℝ) : List (X×ℝ)→List (ℝ×X)
  | []=>[(first,j)]
  | (z,s)::ls=>(first,z)::departures j s ls

theorem departures_arrive (i j : X) (l : ℝ) (ls : List (X × ℝ)) :
    lastState i (departures j l ls)=j := by
  induction ls generalizing i l with
  | nil => rfl
  | cons a ls ih => exact ih a.1 a.2

/-- Residence times remain attached to their microstates when the
held order is reversed; these are real completed color-visit blocks. -/
def visitDuration (q : List (X × ℝ)) : ℝ := (q.map Prod.snd).sum

theorem visitDuration_reverse (q : List (X × ℝ)) : visitDuration q.reverse=visitDuration q := by
  simp [visitDuration,List.map_reverse,List.sum_reverse]

/-- Reverse the visit list and reverse the ordered samples inside each visit. -/
def reversedVisits (l : List (List (X × ℝ))) : List (List (X×ℝ)) :=
  l.reverse.map List.reverse

theorem reversedVisits_durations (l : List (List (X × ℝ))) :
    (reversedVisits l).map visitDuration=(l.map visitDuration).reverse := by
  rw [reversedVisits,List.map_map,List.map_reverse]
  rw [show (visitDuration ∘ List.reverse : List (X×ℝ)→ℝ)=visitDuration by
    funext q
    exact visitDuration_reverse q]

theorem reversedVisits_flatten (l : List (List (X × ℝ))) :
    (reversedVisits l).flatten=l.flatten.reverse := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [reversedVisits,List.reverse_cons,List.map_append,List.flatten_append,List.map_cons,
      List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,List.reverse_append]
    rw [←ih]
    rfl

/-- A single common outward-order predicate, even if it is not a
rectangle in visit-time coordinates, is symmetric under reversal.
Left chronological data must first be read outward. -/
def sameFlankGate (S : Set (List ℝ)) (l r : List (List (X × ℝ))) : Prop :=
  (l.map visitDuration).reverse∈S ∧ (r.map visitDuration)∈S

theorem original_same_gate_reverses (S : Set (List ℝ)) (l r : List (List (X × ℝ))) :
    sameFlankGate S (reversedVisits r) (reversedVisits l)↔sameFlankGate S l r := by
  simp only [sameFlankGate,reversedVisits_durations,List.reverse_reverse,and_comm]

variable [Fintype X] [DecidableEq X] (C : Rival X)

/-- Product of no-jump survival factors for the state-duration list. -/
def middleHold (ls : List (X × ℝ)) : ℝ :=
  (ls.map (fun z=>Real.exp (-exits C z.1*z.2))).prod

omit [DecidableEq X] in
theorem middle_hold_reverse (ls : List (X × ℝ)) : middleHold C ls.reverse=middleHold C ls := by
  simp [middleHold,List.map_reverse,List.prod_reverse]

omit [DecidableEq X] in
theorem literal_horizon_word (i j : X) (l r : ℝ) (ls : List (X × ℝ)) :
    horizonD C 0 r i (departures j l ls)=
      Real.exp (-exits C i*l)*middleHold C ls*Real.exp (-exits C j*r)*
        bridgeWeight C.rate i j (ls.map Prod.fst) := by
  induction ls generalizing i l with
  | nil => simp only [departures,horizonD,zero_mul,add_zero,perturbed,mul_one,middleHold,
      List.map_nil,List.prod_nil,bridgeWeight];ring
  | cons a ls ih =>
    rcases a with ⟨z,s⟩
    simp only [departures,horizonD,zero_mul,add_zero,perturbed,mul_one,ih,middleHold,
      List.map_cons,List.prod_cons,bridgeWeight]
    ring

omit [DecidableEq X] in
theorem bridge_reverse_gauge (i j : X) (ls : List X) :
    bridgeWeight (reversedRival C).rate i j ls=
      (C.π j/C.π i)*bridgeWeight (fun x y=>C.rate y x) i j ls := by
  induction ls generalizing i with
  | nil =>
    change C.π j*C.rate j i/C.π i=(C.π j/C.π i)*C.rate j i
    ring
  | cons a ls ih =>
    simp only [bridgeWeight,ih]
    change (C.π a*C.rate a i/C.π i)*((C.π j/C.π a)*_)=_
    field_simp [(C.positive i).ne',(C.positive a).ne']

variable (d : X → Bool)

omit [DecidableEq X] in
theorem held_block_reversal (i j : Inside d) (l r : ℝ) (ls : List (X × ℝ)) :
    blockTraceDensity (reversedRival C) d i j r (departures j l ls)=
      blockTraceDensity C d j i l (departures i r ls.reverse) := by
  classical
  unfold blockTraceDensity
  rw [reverse_entrance_weight C d,literal_horizon_word,literal_horizon_word,
    reversed_escape_eq,reversed_escape_eq,bridge_reverse_gauge C,List.map_reverse,
    bridge_reversed,middle_hold_reverse]
  have h : middleHold (reversedRival
    C) ls=middleHold C ls := by simp only [middleHold,reversed_escape_eq]
  have e : totalExit (reversedRival C) d j=entering C d j/C.π j := by
    rw [eq_div_iff (C.positive _).ne',mul_comm,reverse_exit_weight C d]
  rw [h,e]
  field_simp [(C.positive i).ne',(C.positive j).ne']

omit [DecidableEq X] in
/-- Pointwise geometric affinity against the literal reverse block,
using both orientations of every held-state/time pair. -/
theorem held_block_affinity (i j : Inside d) (l r : ℝ) (ls : List (X × ℝ)) :
    Real.sqrt (blockTraceDensity C d i j r (departures j l ls))*
      Real.sqrt (blockTraceDensity C d j i l (departures i r ls.reverse))=
      boundaryRoot C d i*rootTrace C r i (departures j l ls)*boundaryRoot C d j := by
  classical
  rw [←held_block_reversal C d]
  exact full_block_trace_affinity C d i j r _ (departures_arrive (i:X) j l ls)

end
end U12B161
