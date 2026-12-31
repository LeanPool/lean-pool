/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounter
public import LeanPool.SignedSwitchChoices.TraceCounterStep
public import LeanPool.SignedSwitchChoices.TraceCounterWhite

/-!
# The corrected switch inequality and a necessary condition for equality

The proof uses no switch-distance formula.
-/

@[expose] public section
namespace TraceCounter
variable {n : Nat} {G G' H : Graph n} {P : List (Walk n)} {a b c d : Fin n}
  {p q k : Nat} {e f : Edge n}

/-- The sharp replacement for the extra gain in Case 1.
This holds for every partition after the switch. -/
theorem correctedGain (h : Instance G G' H a b c d) (col : RedWhite G H a b c d)
    (m : Maximum G H p) (hp : Partition G' H P)
    (t : Together P (edge a c) (edge b d)) : P.length ≤ p := by
  obtain ⟨he,hf,ne,_⟩ := redWhiteNew h col
  have bnd := sharedPotential h m hp he hf ne t
  unfold potential at bnd
  rw [redWhiteHalf h col] at bnd
  omega

theorem sharpGain (n : Nat) :
    (∀ (G G' H : Graph n) (a b c d : Fin n) (p q : Nat),
      Instance G G' H a b c d → RedWhite G H a b c d →
      Maximum G H p → Maximum G' H q →
      (∃ P, Partition G' H P ∧ P.length = q ∧ Together P (edge a c) (edge b d)) →
      q ≤ p) ∧ ¬ GainClaim 4 := by
  refine ⟨?_,Four.refuteGain⟩
  rintro _ _ _ _ _ _ _ _ _ h col m _ ⟨P,hp,rfl,t⟩
  exact correctedGain h col m hp t

/-- In absolute value a switch changes the potential by at most one. -/
theorem bothWays (h : Instance G G' H a b c d) :
    MaxStep G G' H ∧ MaxStep G' G H :=
  ⟨lemmaSix h,lemmaSix (reverseInstance h)⟩

/-- A path of exactly the specified number of switches, with a simple graph after every step. -/
inductive SwitchPath : Graph n → Graph n → Nat → Prop where
  /-- A path with no switches ends at the identical edge list. -/
  | done (G : Graph n) : SwitchPath G G 0
  /-- Prepend a switch whose result is simple and starts the remaining path to H. -/
  | step {G G' H : Graph n} {a b c d : Fin n} {k : Nat}
      (sg' : Simple G') (sw : Switch G G' a b c d) (tail : SwitchPath G' H k) :
      SwitchPath G H (k+1)

/-- The maximum-based potential is a lower bound on every path. -/
theorem pathLower (t : SwitchPath G H k) (sg : Simple G) (sh : Simple H)
    (hd : SameDegrees G H) (m : Maximum G H p) : potential G H p ≤ (k : Int) := by
  induction t generalizing p with
  | done G =>
    have empty : diff G G = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e
      rw [discrepancy]
      simp
    simp [potential, half, empty]
  | @step G G' H a b c d k sg' sw tail ih =>
    have h : Instance G G' H a b c d := ⟨sg,sg',sh,hd,sw⟩
    have hd' := (switchChecks h).2.1
    obtain ⟨q,hq⟩ := maximumExists sg' sh hd'
    have j := lemmaSix h p q m hq
    unfold Step at j
    specialize ih sg' sh hd' hq
    omega

/-- On a path attaining the bound, no maximizing partition can put
two distinct new discrepancies on the same trail. -/
theorem mustSeparate (h : Instance G G' H a b c d) (m : Maximum G H p)
    (opt : Maximum G' H P.length) (hp : Partition G' H P)
    (he : e ∈ red (diff G' H) (diff G H)) (hf : f ∈ red (diff G' H) (diff G H))
    (ne : e ≠ f) (tail : SwitchPath G' H k) (tight : potential G H p = (k : Int) + 1) :
    ¬ Together P e f := by
  intro t
  have same := sharedPotential h m hp he hf ne t
  have low := pathLower tail h.2.1 h.2.2.1 (switchChecks h).2.1 opt
  omega

end TraceCounter
