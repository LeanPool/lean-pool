/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Basic
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Systems on the whole time axis

Signals have no implicit start time. Recoverability asks for an inverse on the
range. For stability the output bound may depend on the bounded input.
-/

@[expose] public section

namespace SignalProcessingLib

/-- A single-input single-output system. -/
abbrev System (T V : Type*) := Signal T V → Signal T V

variable {T V : Type*}

/-- Output now depends only on the current input. -/
def Memoryless (S : System T V) : Prop :=
  ∀ (x y : Signal T V) (t : T), x t = y t → S x t = S y t

/-- Equal histories up to and including `t` give equal current outputs. -/
def Causal [LE T] (S : System T V) : Prop :=
  ∀ (x y : Signal T V) (t : T), (∀ s ≤ t, x s = y s) → S x t = S y t

/-- The system commutes with every shift. -/
def TimeInvariant [Sub T] (S : System T V) : Prop :=
  ∀ (d : T) (x : Signal T V), S (shift d x) = shift d (S x)

/-- Superposition with two arbitrary scalar coefficients. -/
def Linear [Semiring V] (S : System T V) : Prop :=
  ∀ (a b : V) (x y : Signal T V), S (a • x + b • y) = a • S x + b • S y

/-- A uniform bound on the amplitude at every time. -/
def AmplitudeBounded [Norm V] (x : Signal T V) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖x t‖ ≤ B

/-- Bounded inputs have bounded outputs. -/
def BIBOStable [Norm V] (S : System T V) : Prop :=
  ∀ x, AmplitudeBounded x → AmplitudeBounded (S x)

/-- The input can be recovered exactly by a deterministic inverse on the range. -/
def Recoverable (S : System T V) : Prop := ∃ D : System T V, Function.LeftInverse D S

/-- The input passes through `S` first, then through `R`. -/
def cascade (S R : System T V) : System T V := R ∘ S

/-- Two systems with the same input and outputs added. -/
def parallel [Add V] (S R : System T V) : System T V := fun x => S x + R x

/-- Negative feedback as a relation. Existence and uniqueness are separate questions. -/
def Feedback [Sub V] (G H : System T V) (x y : Signal T V) : Prop :=
  y = G (x - H y)

variable {S R : System T V}

theorem Memoryless.causal [Preorder T] (h : Memoryless S) : Causal S :=
  fun x y t hxy => h x y t (hxy t le_rfl)

theorem recoverable_iff_injective [Nonempty V] :
    Recoverable S ↔ Function.Injective S :=
  Function.injective_iff_hasLeftInverse.symm

theorem Recoverable.eq_of_output_eq (h : Recoverable S) {x y : Signal T V}
    (he : S x = S y) : x = y := by
  obtain ⟨D, hD⟩ := h
  exact hD.injective he

theorem Recoverable.cascade (hS : Recoverable S) (hR : Recoverable R) :
    Recoverable (cascade S R) := by
  obtain ⟨A, ha⟩ := hS
  obtain ⟨B, hb⟩ := hR
  exact ⟨A ∘ B, fun x => (congrArg A (hb (S x))).trans (ha x)⟩

theorem Memoryless.cascade (hS : Memoryless S) (hR : Memoryless R) :
    Memoryless (cascade S R) :=
  fun x y t hxy => hR (S x) (S y) t (hS x y t hxy)

theorem Memoryless.parallel [Add V] (hS : Memoryless S) (hR : Memoryless R) :
    Memoryless (parallel S R) :=
  fun x y t hxy => congrArg₂ (· + ·) (hS x y t hxy) (hR x y t hxy)

theorem Causal.cascade [Preorder T] (hS : Causal S) (hR : Causal R) :
    Causal (cascade S R) := by
  intro x y t hxy
  exact hR (S x) (S y) t (fun s hs => hS x y s (fun u hu => hxy u (hu.trans hs)))

theorem Causal.parallel [LE T] [Add V] (hS : Causal S) (hR : Causal R) :
    Causal (parallel S R) :=
  fun x y t hxy => congrArg₂ (· + ·) (hS x y t hxy) (hR x y t hxy)

theorem TimeInvariant.cascade [Sub T] (hS : TimeInvariant S) (hR : TimeInvariant R) :
    TimeInvariant (cascade S R) := by
  intro d x
  change R (S (shift d x)) = shift d (R (S x))
  rw [hS, hR]

theorem TimeInvariant.parallel [Sub T] [Add V]
    (hS : TimeInvariant S) (hR : TimeInvariant R) : TimeInvariant (parallel S R) := by
  intro d x
  unfold SignalProcessingLib.parallel
  rw [hS, hR]
  rfl

theorem Linear.cascade [Semiring V] (hS : Linear S) (hR : Linear R) :
    Linear (cascade S R) := by
  intro a b x y
  simp only [SignalProcessingLib.cascade, Function.comp_apply, hS a b x y, hR a b (S x) (S y)]

theorem Linear.parallel [Semiring V] (hS : Linear S) (hR : Linear R) :
    Linear (parallel S R) := by
  intro a b x y
  simp only [SignalProcessingLib.parallel, hS a b x y, hR a b x y, smul_add]
  exact add_add_add_comm _ _ _ _

theorem BIBOStable.cascade [Norm V] (hS : BIBOStable S) (hR : BIBOStable R) :
    BIBOStable (cascade S R) :=
  fun x hx => hR (S x) (hS x hx)

theorem BIBOStable.parallel [SeminormedAddCommGroup V]
    (hS : BIBOStable S) (hR : BIBOStable R) : BIBOStable (parallel S R) := by
  intro x hx
  obtain ⟨a, ha, hs⟩ := hS x hx
  obtain ⟨b, hb, hr⟩ := hR x hx
  exact ⟨a + b, add_nonneg ha hb, fun t =>
    (norm_add_le (S x t) (R x t)).trans (add_le_add (hs t) (hr t))⟩

end SignalProcessingLib
