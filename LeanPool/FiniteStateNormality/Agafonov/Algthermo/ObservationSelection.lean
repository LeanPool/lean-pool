/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.AdaptiveRecurrence

/-!
# Selection by observation histories

Selection-based Kamae–Weiss theory distinguishes residuals of a language on
virtual observations from physical selection on a tape. Movement is part of
the behavior of a countable controller.
-/

@[expose] public section



namespace Agafonov.Algthermo

open Filter Topology Multihead

noncomputable section

/-- Observation tuple, with a separate leader. -/
abbrev View (b k : ℕ) := (Fin k → Fin b) × Fin b

/-- Right residual as its continuation language. -/
def residual {α : Type*} (L : Set (List α)) (u : List α) : Set (List α) :=
  {w | u ++ w ∈ L}

/-- Finiteness only among histories already accepted. -/
def FiniteAccepting {α : Type*} (L : Set (List α)) : Prop := (residual L '' L).Finite

/-- Physical observations of a finite-state adaptive driver up to a pre-read decision. -/
def history {b q k} (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k) (x : ℕ → Fin b)
    (n : ℕ) : List (View b k) :=
  prefixList (fun t => (fun i => x (G.position x t i), x t)) n

/-- Number of retained positions strictly below n. -/
def retained (P : ℕ → Prop) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter P).card

/-- Rank enumeration, used on runs with infinitely many selected positions. -/
def output {b} (x : ℕ → Fin b) (P : ℕ → Prop) (j : ℕ) : Fin b :=
  x (sInf {t | P t ∧ retained P t = j})

/-- Positive-slope bounded discrepancy at all physical times. -/
def BoundedDiscrepancy (P : ℕ → Prop) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ ∀ n, |(retained P n : ℝ) - δ * n| ≤ C

/-- A finite language has finitely many accepted right residuals. -/
def FiniteContinuationStatement : Prop :=
  ∀ {α : Type} (L : Set (List α)), L.Finite → FiniteAccepting L

/-- A finite accepting language has only finitely many accepted continuation languages. -/
theorem finiteContinuation : FiniteContinuationStatement := by
  intro α L hL
  exact hL.image (residual L)

/-- Proper selection by a finite driver with finitely many accepted residuals. -/
def LanguageSelectionStatement : Prop :=
  ∀ {b h}, 2 ≤ b → 0 < h → ∀ q (G : AdaptiveMultiheadGambler (Fin b) (Fin q) (h - 1))
    (L : Set (List (View b (h - 1)))), FiniteAccepting L → ∀ x,
    let P := fun n => history G x n ∈ L
    PositiveDensity P →
      (DimensionNormal h x → IsNormal (output x P)) ∧
      1 - (1 - adim h {x}) / liminf (frequency P) atTop ≤ dimH 1 {output x P}

/-- Finite accepting residuals with autonomous tail movement preserve ordinary normality. -/
def ClockedLanguageSelectionStatement : Prop :=
  ∀ {b h}, 2 ≤ b → 0 < h → ∀ t q (G : MultiheadGambler (Fin b) (Fin t) (Fin q) (h - 1))
    (L : Set (List (View b (h - 1)))), FiniteAccepting L → ∀ x, JointNormal h x →
    let P := fun n => prefixList (fun j => ((fun i => x (G.position j i)), x j)) n ∈ L
    PositiveDensity P → IsNormal (output x P)

/-- A countable-state rule allows its memory to control the trailing positions. -/
structure SelectionRule (b k : ℕ) (Q : Type) where
  /-- Control state before the first input symbol. -/
  start : Q
  /-- Whether the current control state selects the next leader symbol. -/
  accepts : Q → Bool
  /-- Update the control state and choose which trailing heads advance. -/
  step : Q → View b k → Q × (Fin k → Bool)

/-- State after a virtual observation word. -/
def SelectionRule.virtualState {b k Q} (R : SelectionRule b k Q) (w : List (View b k)) : Q :=
  w.foldl (fun q v => (R.step q v).1) R.start

/-- Physical execution observes the current cells before advancing the tails. -/
def SelectionRule.run {b k Q} (R : SelectionRule b k Q) (x : ℕ → Fin b) :
    ℕ → Q × (Fin k → ℕ)
  | 0 => (R.start, fun _ => 0)
  | n + 1 =>
    let s := R.run x n
    let a := R.step s.1 (fun i => x (s.2 i), x n)
    (a.1, fun i => s.2 i + (a.2 i).toNat)

/-- The representation after quotienting accepting operational classes. -/
def SelectionRule.finiteFlags {b k Q} (R : SelectionRule b k Q) : Prop :=
  {s | R.accepts s = true ∧ s ∈ Set.range R.virtualState}.Finite

/-- Continuation observations expose acceptance and movements, including
the final acceptance flag when the continuation is empty. -/
def SelectionRule.behavior {b k Q} (R : SelectionRule b k Q) (s : Q) :
    List (View b k) → List (Bool × (Fin k → Bool)) × Bool
  | [] => ([], R.accepts s)
  | a :: w =>
    let t := R.step s a
    let z := R.behavior t.1 w
    ((R.accepts s, t.2) :: z.1, z.2)

/-- Equality of operational residuals is the labeled transition congruence. -/
def OperationalBehaviorStatement : Prop :=
  ∀ {b k Q} (R : SelectionRule b k Q) s t,
    (R.behavior s = R.behavior t) ↔ R.accepts s = R.accepts t ∧
      ∀ a, (R.step s a).2 = (R.step t a).2 ∧
        R.behavior (R.step s a).1 = R.behavior (R.step t a).1

/-- The two finite-acceptance representations define the same physical selections,
with the countable presentation's movement factored through a finite driver. -/
def ObservationRepresentationStatement : Prop :=
  ∀ b k, 2 ≤ b → ∀ P : (ℕ → Fin b) → ℕ → Prop,
    (∃ (q : ℕ) (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
        (L : Set (List (View b k))), FiniteAccepting L ∧
      ∀ x n, P x n ↔ history G x n ∈ L) ↔
    (∃ (Q : Type) (_ : Countable Q) (R : SelectionRule b k Q), R.finiteFlags ∧
      (∀ x n, P x n ↔ R.accepts (R.run x n).1 = true) ∧
      ∃ (q : ℕ) (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k),
        ∀ (w : List (View b k)) a, (R.step (R.virtualState w) a).2 =
          (G.step (w.foldl (fun s v => (G.step s v.1 v.2).1) G.start) a.1 a.2).2)

/-- A finite autonomous clock emits an ultimately periodic movement word on all histories. -/
def SelectionRule.clocked {b k Q} (R : SelectionRule b k Q) : Prop :=
  ∃ m : ℕ → Fin k → Bool, (∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N, m (n + T) = m n) ∧
    ∀ w v, (R.step (R.virtualState w) v).2 = m w.length

/-- A quota beginning at a finite alignment on the given physical run. -/
def HasQuota (P : ℕ → Prop) : Prop :=
  ∃ N L k : ℕ, 0 < k ∧ 0 < L ∧ ∀ j,
    retained P (N + (j + 1) * L) = retained P (N + j * L) + k

/-- Replay under a run-wise quota after the finite initial transient. -/
def QuotaSelectionStatement : Prop :=
  ∀ {b g r}, 2 ≤ b → 0 < g → 0 < r → ∀ (Q : Type) [Countable Q]
    (R : SelectionRule b (g - 1) Q), R.finiteFlags → ∀ x,
    let P := fun n => R.accepts (R.run x n).1 = true
    HasQuota P →
      (DimensionNormal (g*r) x → DimensionNormal r (output x P)) ∧
      (AdaptiveRandom (g*r) x → AdaptiveRandom r (output x P)) ∧
      (R.clocked → JointNormal (g*r) x → JointNormal r (output x P))

/-- Bounded discrepancy on a run with positive slope implies properness. -/
def DiscrepancyDensityStatement : Prop :=
  ∀ P, BoundedDiscrepancy P → PositiveDensity P

end

/-- A selection with uniformly bounded discrepancy around a strictly
positive linear slope has positive lower density. This is the elementary
density consequence of condition (BD) in the Kamae–Weiss selection argument. -/
theorem discrepancyDensity : DiscrepancyDensityStatement := by
  classical
  intro P hP
  obtain ⟨δ, C, hδ, hbd⟩ := hP
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (δ / 2))
  have hCN : C ≤ (δ / 2) * (N : ℝ) := by
    apply le_of_lt
    calc
      C < (N : ℝ) * (δ / 2) :=
        (div_lt_iff₀ (half_pos hδ)).mp hN
      _ = (δ / 2) * (N : ℝ) := mul_comm _ _
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hNn : N ≤ n := (le_max_left N 1).trans hn
  have hOne : 1 ≤ n := (le_max_right N 1).trans hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have hnat : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hOne
    exact_mod_cast hnat
  have hNreal : (N : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hNn
  have hC : C ≤ (δ / 2) * (n : ℝ) :=
    hCN.trans (mul_le_mul_of_nonneg_left hNreal (half_pos hδ).le)
  have hretained : δ * (n : ℝ) - C ≤ (retained P n : ℝ) := by
    calc
      δ * (n : ℝ) - C = -C + δ * (n : ℝ) := by ring
      _ ≤ ((retained P n : ℝ) - δ * (n : ℝ)) + δ * (n : ℝ) :=
        add_le_add (abs_le.mp (hbd n)).1 le_rfl
      _ = (retained P n : ℝ) := by ring
  have hscaled : (δ / 2) * (n : ℝ) ≤ (retained P n : ℝ) := by
    calc
      (δ / 2) * (n : ℝ) =
          δ * (n : ℝ) - (δ / 2) * (n : ℝ) := by ring
      _ ≤ δ * (n : ℝ) - C := sub_le_sub_left hC _
      _ ≤ (retained P n : ℝ) := hretained
  change δ / 2 ≤ (retained P n : ℝ) / (n : ℝ)
  exact (le_div_iff₀ hnpos).mpr hscaled

/-- Equality of continuation behavior is exactly equality of the current
acceptance flag and, after every observation, equality of the movement
instruction and successor behavior. This is Proposition 1.11(1) of
the selection-based Kamae–Weiss paper. -/
theorem operationalBehavior : OperationalBehaviorStatement := by
  intro b k Q R s t
  constructor
  · intro h
    have h0 : R.behavior s [] = R.behavior t [] :=
      congrArg (fun f => f []) h
    have haccept : R.accepts s = R.accepts t := by
      simpa [SelectionRule.behavior] using congrArg Prod.snd h0
    refine ⟨haccept, ?_⟩
    intro a
    have hrun (w : List (View b k)) :
        ((R.accepts s, (R.step s a).2) ::
            (R.behavior (R.step s a).1 w).1,
          (R.behavior (R.step s a).1 w).2) =
        ((R.accepts t, (R.step t a).2) ::
            (R.behavior (R.step t a).1 w).1,
          (R.behavior (R.step t a).1 w).2) := by
      simpa [SelectionRule.behavior] using
        congrArg (fun f => f (a :: w)) h
    have hmove : (R.step s a).2 = (R.step t a).2 := by
      have hlist :
          (R.accepts s, (R.step s a).2) ::
              (R.behavior (R.step s a).1 []).1 =
          (R.accepts t, (R.step t a).2) ::
              (R.behavior (R.step t a).1 []).1 :=
        congrArg (fun z : List (Bool × (Fin k → Bool)) × Bool => z.1) (hrun [])
      have hhead :
          (R.accepts s, (R.step s a).2) =
          (R.accepts t, (R.step t a).2) :=
        (List.cons.inj hlist).1
      exact congrArg (fun z : Bool × (Fin k → Bool) => z.2) hhead
    have hnext :
        R.behavior (R.step s a).1 = R.behavior (R.step t a).1 := by
      funext w
      have hw := hrun w
      have hlist :
          (R.accepts s, (R.step s a).2) ::
              (R.behavior (R.step s a).1 w).1 =
          (R.accepts t, (R.step t a).2) ::
              (R.behavior (R.step t a).1 w).1 :=
        congrArg (fun z : List (Bool × (Fin k → Bool)) × Bool => z.1) hw
      have htail :
          (R.behavior (R.step s a).1 w).1 =
          (R.behavior (R.step t a).1 w).1 :=
        (List.cons.inj hlist).2
      have hfinal :
          (R.behavior (R.step s a).1 w).2 =
          (R.behavior (R.step t a).1 w).2 := by
        have hpair :=
          congrArg (fun z : List (Bool × (Fin k → Bool)) × Bool => z.2) hw
        exact hpair
      exact Prod.ext htail hfinal
    exact ⟨hmove, hnext⟩
  · rintro ⟨haccept, hstep⟩
    funext w
    cases w with
    | nil =>
        simp [SelectionRule.behavior, haccept]
    | cons a w =>
        obtain ⟨hm, hnext⟩ := hstep a
        simp only [SelectionRule.behavior]
        rw [haccept, hm, hnext]

end Agafonov.Algthermo
