/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section5.EligibleLevel
public import LeanPool.AbstractElementaryCategoricity.Section5.Lim
public import LeanPool.AbstractElementaryCategoricity.Section4.ClosedLevels
public import Mathlib.Order.Basic
public import Mathlib.SetTheory.Cardinal.Basic

/-! # Eligible subclass -/

@[expose] public section

namespace AEC
section

universe u

open Cardinal Set

/-- A class of cardinals is closed under strictly increasing countable suprema. -/
class CountablySupClosed (T : Set Cardinal.{u}) : Prop where
  sup : ∀ f : ℕ → Cardinal.{u}, (∀ n, f n ∈ T) → StrictMono f → sSup (Set.range f) ∈ T

/-- **Convention 5.3.** The input eligible class `S` contains a fixed definable unbounded
subclass `T` closed under suprema of strictly increasing countable sequences. -/
def EligibleSubclass (S T : Set Cardinal.{u}) : Prop :=
  T ⊆ S ∧ (∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧ CountablySupClosed T

/-- Threshold refinement: “a threshold only removes an initial segment.” -/
def eligibleTail (T : Set Cardinal.{u}) (α : Cardinal.{u}) : Set Cardinal.{u} :=
  {μ ∈ T | α ≤ μ}

namespace EligibleSubclass

theorem mem_source {S T : Set Cardinal.{u}} (h : EligibleSubclass S T)
    {μ : Cardinal.{u}} (hμ : μ ∈ T) : μ ∈ S :=
  h.1 hμ

/-- Countable-sup closure of a tail: a strictly increasing sequence in the tail has
`sSup` still above the threshold. -/
theorem countablySupClosed_tail {T : Set Cardinal.{u}} (h : CountablySupClosed T)
    (α : Cardinal.{u}) : CountablySupClosed (eligibleTail T α) where
  sup f hf hstrict := by
    have hfT : ∀ n, f n ∈ T := fun n => (hf n).1
    refine ⟨h.sup f hfT hstrict, ?_⟩
    exact (hf 0).2.trans <| le_csSup bddAbove_of_small (mem_range_self 0)

/-- Unboundedness of a tail: pick above `max(κ, α)`. -/
theorem unbounded_tail {T : Set Cardinal.{u}}
    (hunb : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T) (α κ : Cardinal.{u}) :
    ∃ μ, κ ≤ μ ∧ μ ∈ eligibleTail T α := by
  obtain ⟨μ, hle, hμ⟩ := hunb (κ ⊔ α)
  exact ⟨μ, le_sup_left.trans hle, hμ, le_sup_right.trans hle⟩

/-- Convention 5.3: a threshold only removes an initial segment. -/
theorem tail {S T : Set Cardinal.{u}} (h : EligibleSubclass S T) (α : Cardinal.{u}) :
    EligibleSubclass S (eligibleTail T α) := by
  refine ⟨fun μ hμ => h.1 hμ.1, fun κ => unbounded_tail h.2.1 α κ,
    countablySupClosed_tail h.2.2 α⟩

/-- Prop 5.7 convenience: given an eligible subclass and a naming threshold, the tail
above that threshold remains an eligible subclass. -/
theorem aboveNamingThreshold {S T0 : Set Cardinal.{u}}
    (hT0 : EligibleSubclass S T0) (α : Cardinal.{u}) :
    EligibleSubclass S (eligibleTail T0 α) :=
  tail hT0 α

/-- Climb a countable strictly increasing sequence inside an unbounded class `T`. -/
noncomputable def climb (T : Set Cardinal.{u})
    (hunb : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T) (κ : Cardinal.{u}) :
    ℕ → Cardinal.{u}
  | 0 => Classical.choose (hunb κ)
  | n + 1 => Classical.choose (hunb (Order.succ (climb T hunb κ n)))

theorem climb_mem {T : Set Cardinal.{u}}
    (hunb : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T) (κ : Cardinal.{u}) (n : ℕ) :
    climb T hunb κ n ∈ T := by
  induction n with
  | zero =>
    exact (Classical.choose_spec (hunb κ)).2
  | succ n _ =>
    exact (Classical.choose_spec (hunb (Order.succ (climb T hunb κ n)))).2

theorem climb_ge {T : Set Cardinal.{u}}
    (hunb : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T) (κ : Cardinal.{u}) :
    κ ≤ climb T hunb κ 0 :=
  (Classical.choose_spec (hunb κ)).1

theorem climb_strictMono {T : Set Cardinal.{u}}
    (hunb : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T) (κ : Cardinal.{u}) :
    StrictMono (climb T hunb κ) :=
  strictMono_nat_of_lt_succ fun n => by
    have hle : Order.succ (climb T hunb κ n) ≤ climb T hunb κ (n + 1) :=
      (Classical.choose_spec (hunb (Order.succ (climb T hunb κ n)))).1
    exact (Order.lt_succ _).trans_le hle

/-- The countable supremum of a strictly increasing sequence in `T` is a limit point of `T`. -/
theorem sSup_range_mem_Lim {T : Set Cardinal.{u}}
    (f : ℕ → Cardinal.{u}) (hf : ∀ n, f n ∈ T) (hstrict : StrictMono f) :
    sSup (range f) ∈ Lim T := by
  let μ : Cardinal.{u} := sSup (range f)
  have hle_ci : ∀ n, f n ≤ μ := fun n => le_csSup bddAbove_of_small (mem_range_self n)
  have hlt : ∀ n, f n < μ := fun n =>
    (hstrict (Nat.lt_succ_self n)).trans_le (hle_ci (n + 1))
  have hrange : range f ⊆ T ∩ Iio μ := by
    rintro _ ⟨n, rfl⟩
    exact ⟨hf n, hlt n⟩
  have hbdd : BddAbove (T ∩ Iio μ) := ⟨μ, fun _ ha => ha.2.le⟩
  have hle : sSup (T ∩ Iio μ) ≤ μ :=
    csSup_le ⟨f 0, hrange (mem_range_self 0)⟩ fun _ ha => ha.2.le
  have hge : μ ≤ sSup (T ∩ Iio μ) :=
    csSup_le_csSup hbdd (range_nonempty f) hrange
  exact ⟨hle.antisymm hge, lt_of_le_of_lt bot_le (hlt 0)⟩

/-- Limit-point refinement remains countably-sup-closed. -/
theorem countablySupClosed_lim {T : Set Cardinal.{u}} (h : CountablySupClosed T) :
    CountablySupClosed (T ∩ Lim T) where
  sup f hf hstrict := by
    have hfT : ∀ n, f n ∈ T := fun n => (hf n).1
    exact ⟨h.sup f hfT hstrict, sSup_range_mem_Lim f hfT hstrict⟩

/-- A subclass of an eligible subclass, eligible over the intermediate class, is eligible
over the original class. -/
theorem trans {S T U : Set Cardinal.{u}} (hTU : EligibleSubclass T U)
    (hST : EligibleSubclass S T) : EligibleSubclass S U :=
  ⟨fun _μ hμ => hST.1 (hTU.1 hμ), hTU.2.1, hTU.2.2⟩

/-- The intersection of two eligible subclasses is an eligible subclass. -/
theorem inter {S T₁ T₂ : Set Cardinal.{u}} (h₁ : EligibleSubclass S T₁)
    (h₂ : EligibleSubclass S T₂) : EligibleSubclass S (T₁ ∩ T₂) := by
  refine ⟨fun μ hμ => h₁.1 hμ.1, fun κ => ?_, ⟨?_⟩⟩
  · -- Alternate between the two classes and take the countable supremum.
    let alt : ℕ → Cardinal.{u} :=
      Nat.rec (Classical.choose (h₁.2.1 κ)) (fun n ih =>
        if n % 2 = 0 then Classical.choose (h₂.2.1 (Order.succ ih))
        else Classical.choose (h₁.2.1 (Order.succ ih)))
    have halt (n : ℕ) : alt n < alt (n + 1) := by
      have hle : Order.succ (alt n) ≤ alt (n + 1) := by
        by_cases hpar : n % 2 = 0
        · simp only [alt, hpar, ite_true]
          exact (Classical.choose_spec (h₂.2.1 (Order.succ (alt n)))).1
        · simp only [alt, hpar, ite_false]
          exact (Classical.choose_spec (h₁.2.1 (Order.succ (alt n)))).1
      exact (Order.lt_succ _).trans_le hle
    have hstrict : StrictMono alt := strictMono_nat_of_lt_succ halt
    have heven0 : (0 : ℕ) % 2 = 0 := rfl
    have hevenStep (n : ℕ) : (2 * n) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right 2 n)
    have hoddStep (n : ℕ) : (2 * n + 1) % 2 ≠ 0 := by
      rw [Nat.add_mod, hevenStep n, Nat.mod_eq_of_lt (Nat.one_lt_ofNat)]
      decide
    have heven : ∀ n, alt (2 * n) ∈ T₁ := by
      intro n
      induction n with
      | zero => exact (Classical.choose_spec (h₁.2.1 κ)).2
      | succ n _ =>
        have hpar := hoddStep n
        have hidx : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
        have hstep : alt ((2 * n + 1) + 1) =
            Classical.choose (h₁.2.1 (Order.succ (alt (2 * n + 1)))) := by
          simp [alt]
        rw [hidx, hstep]
        exact (Classical.choose_spec (h₁.2.1 (Order.succ (alt (2 * n + 1))))).2
    have hodd : ∀ n, alt (2 * n + 1) ∈ T₂ := by
      intro n
      have hpar := hevenStep n
      simp only [alt, hpar, ite_true]
      exact (Classical.choose_spec (h₂.2.1 (Order.succ (alt (2 * n))))).2
    let μ : Cardinal.{u} := sSup (range alt)
    have hsupEven : sSup (range fun n => alt (2 * n)) = μ := by
      apply le_antisymm
      · exact csSup_le (range_nonempty _) fun x hx => by
          obtain ⟨n, rfl⟩ := hx
          exact le_csSup bddAbove_of_small (mem_range_self (2 * n))
      · refine csSup_le (range_nonempty alt) ?_
        intro x hx
        obtain ⟨n, rfl⟩ := hx
        cases Nat.even_or_odd n with
        | inl h =>
          obtain ⟨k, hk⟩ := h
          have hk' : n = 2 * k := by rw [hk, two_mul]
          rw [hk']
          exact le_csSup bddAbove_of_small (mem_range_self k)
        | inr h =>
          obtain ⟨k, hk⟩ := h
          have hk' : n = 2 * k + 1 := by rw [hk, two_mul]
          rw [hk']
          exact (hstrict (Nat.lt_succ_self (2 * k + 1))).le.trans
            (le_csSup bddAbove_of_small (mem_range_self (k + 1)))
    have hsupOdd : sSup (range fun n => alt (2 * n + 1)) = μ := by
      apply le_antisymm
      · exact csSup_le (range_nonempty _) fun x hx => by
          obtain ⟨n, rfl⟩ := hx
          exact le_csSup bddAbove_of_small (mem_range_self (2 * n + 1))
      · refine csSup_le (range_nonempty alt) ?_
        intro x hx
        obtain ⟨n, rfl⟩ := hx
        cases Nat.even_or_odd n with
        | inl h =>
          obtain ⟨k, hk⟩ := h
          have hk' : n = 2 * k := by rw [hk, two_mul]
          rw [hk']
          exact (hstrict (Nat.lt_succ_self (2 * k))).le.trans
            (le_csSup bddAbove_of_small (mem_range_self k))
        | inr h =>
          obtain ⟨k, hk⟩ := h
          have hk' : n = 2 * k + 1 := by rw [hk, two_mul]
          rw [hk']
          exact le_csSup bddAbove_of_small (mem_range_self k)
    have hμ₁ : μ ∈ T₁ := by
      rw [← hsupEven]
      exact h₁.2.2.sup (fun n => alt (2 * n)) heven
        (fun a b hab => hstrict (Nat.mul_lt_mul_of_pos_left hab (by decide : 0 < 2)))
    have hμ₂ : μ ∈ T₂ := by
      rw [← hsupOdd]
      exact h₂.2.2.sup (fun n => alt (2 * n + 1)) hodd
        (fun a b hab => hstrict
          (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hab (by decide : 0 < 2)) 1))
    exact ⟨μ, (Classical.choose_spec (h₁.2.1 κ)).1.trans
      (le_csSup bddAbove_of_small (mem_range_self 0)), hμ₁, hμ₂⟩
  · intro f hf hstrict
    exact ⟨h₁.2.2.sup f (fun n => (hf n).1) hstrict,
      h₂.2.2.sup f (fun n => (hf n).2) hstrict⟩

/-- The levels of countable cofinality in an eligible subclass form an eligible subclass.
Each is the supremum of a strictly increasing `ω`-sequence. -/
theorem countableCofinality {S T : Set Cardinal.{u}} (h : EligibleSubclass S T) :
    EligibleSubclass S {μ ∈ T | Ordinal.cof μ.ord = ℵ₀} := by
  refine ⟨fun μ hμ => h.1 hμ.1, fun κ => ?_, ⟨?_⟩⟩
  · let f := climb T h.2.1 κ
    have hf : ∀ n, f n ∈ T := climb_mem h.2.1 κ
    have hstrict : StrictMono f := climb_strictMono h.2.1 κ
    let μ : Cardinal.{u} := ⨆ n, f n
    have hμeq : μ = sSup (range f) := by
      apply le_antisymm
      · exact ciSup_le fun n => le_csSup bddAbove_of_small (mem_range_self n)
      · exact csSup_le (range_nonempty f) fun x hx => by
          obtain ⟨n, rfl⟩ := hx
          exact le_ciSup (f := f) bddAbove_of_small n
    have hμT : μ ∈ T := by
      rw [hμeq]
      exact h.2.2.sup f hf hstrict
    have hcof : Ordinal.cof μ.ord = ℵ₀ := by
      have hord : μ.ord = ⨆ n, (f n).ord := by rw [Ordinal.iSup_ord]
      rw [hord]
      exact cof_iSup_nat_of_strictMono (fun n => (f n).ord)
        (fun i j hij => ord_lt_ord.mpr (hstrict hij))
    exact ⟨μ, (climb_ge h.2.1 κ).trans (le_ciSup (f := f) bddAbove_of_small 0), hμT, hcof⟩
  · intro g hg hstrict
    let μ : Cardinal.{u} := ⨆ n, g n
    have hμeq : μ = sSup (range g) := by
      apply le_antisymm
      · exact ciSup_le fun n => le_csSup bddAbove_of_small (mem_range_self n)
      · exact csSup_le (range_nonempty g) fun x hx => by
          obtain ⟨n, rfl⟩ := hx
          exact le_ciSup (f := g) bddAbove_of_small n
    have hμT : μ ∈ T := by
      rw [hμeq]
      exact h.2.2.sup g (fun n => (hg n).1) hstrict
    have hcof : Ordinal.cof μ.ord = ℵ₀ := by
      have hord : μ.ord = ⨆ n, (g n).ord := by rw [Ordinal.iSup_ord]
      rw [hord]
      exact cof_iSup_nat_of_strictMono (fun n => (g n).ord)
        (fun i j hij => ord_lt_ord.mpr (hstrict hij))
    exact ⟨hμT, hcof⟩

/-- Convention 5.3: `{μ ∈ T : sup(T ∩ μ) = μ > 0}` stays unbounded and countably-sup-closed. -/
theorem lim {S T : Set Cardinal.{u}} (h : EligibleSubclass S T) :
    EligibleSubclass S (T ∩ Lim T) := by
  refine ⟨fun μ hμ => h.1 hμ.1, fun κ => ?_, countablySupClosed_lim h.2.2⟩
  let f := climb T h.2.1 κ
  have hf : ∀ n, f n ∈ T := climb_mem h.2.1 κ
  have hstrict : StrictMono f := climb_strictMono h.2.1 κ
  let μ : Cardinal.{u} := sSup (range f)
  have hμT : μ ∈ T := h.2.2.sup f hf hstrict
  have hμLim : μ ∈ Lim T := sSup_range_mem_Lim f hf hstrict
  refine ⟨μ, ?_, hμT, hμLim⟩
  exact (climb_ge h.2.1 κ).trans (le_csSup bddAbove_of_small (mem_range_self 0))

end EligibleSubclass

end
end AEC
