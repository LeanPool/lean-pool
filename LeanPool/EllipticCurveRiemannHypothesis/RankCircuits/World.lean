/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WAction

/-! # Worlds: models with symbols and their norms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set

variable {S : Scene} {p : Nat.Primes} {α β γ : Type}

section
variable {E : Type}

/-- Horizontal band -/
def strip (a b : ℝ) : Set (FloorSpace E) := {q | q.fst ∈ Ioo a b}

/-- `U` is contained in some strip `strip a b`. -/
def HBd (U : Set (FloorSpace E)) : Prop := ∃ a b, U ⊆ strip a b

/-- `U` is contained in a strip `strip a b` with `a > 0`. -/
def PosBand (U : Set (FloorSpace E)) : Prop := ∃ a b, 0 < a ∧ U ⊆ strip a b

lemma PosBand.hBd {U : Set (FloorSpace E)} : PosBand U → HBd U := by
  rintro ⟨a,b,_,h⟩; exact ⟨a,b,h⟩
end

/-- A model of the scene over `Cp p` together with a symbol on the variables `α`. -/
structure World (S : Scene) (p : Nat.Primes) (α : Type) where
  /-- The model of the scene `S` over `Cp p`. -/
  M : Model.{1} S (Cp p)
  /-- The symbol realizing the variables `α` in the model `M`. -/
  x : M.Symbol α

/-- W-probe label -/
structure WLabel (S : Scene) where
  /-- The frame of `S` for the label. -/
  F : Frame S
  /-- The cell in `F.M`, in a position band. -/
  U : Set F.M
  cell : IsCell U
  pos : PosBand U
  /-- The natural-number index `k` of the label. -/
  k : ℕ

namespace Model

/-- Slope valuation criterion on U with affine target
`h + r * d`, r = horizontal momentum. -/
def Clears (M : Model S (Cp p)) (F : Frame S) (U : Set F.M)
    (k : ℕ) (h d : ℝ) (x : W p M.A) : Prop :=
  ∀ V : Set F.M, IsCell V → V ⊆ U → ∀ b, (∀ q ∈ V, b ≤ h + q.fst * d) →
    W.Deep k b (M.wact.e F V x)

end Model

namespace World

variable (w : World S p α)

/-- The world with its symbol pushed along `f`. -/
def map (f : α → β) : World S p β := ⟨w.M, w.x.map f⟩

/-- The norm of the evaluation of the word `v`. -/
def N (v : Word S (Cp p) α) : ℝ := ‖w.x.eval v‖

lemma N_map (f : α → β) (v) : (w.map f).N v = w.N (v.map f) := by
  exact congrArg _ (w.x.eval_map f v)

/-- The linear map applying the cut on `U` to the evaluation `wval`. -/
def proj (F : Frame S) (U : Set F.M) : (α → Ainf p) →ₗ[Ainf p] W p w.M.A :=
  (w.M.wact.e F U).comp w.x.wval.toLinearMap

lemma proj_map (f : α → β) (F : Frame S) (U : Set F.M) (g) :
    (w.map f).proj F U g = w.proj F U (g ∘ f) :=
  congrArg (w.M.wact.e F U) (w.x.wval_map f g)

/-- Projections onto cells whose first coordinate is bounded above by a negative number vanish. -/
def Forward : Prop :=
  ∀ (F : Frame S) (U : Set F.M), IsCell U →
    (∃ a < 0, ∀ q ∈ U, q.fst < a) → ∀ f, w.proj F U f = 0

/-- Probe achieved through the label precision, with optional intercept h. -/
def Hit (l : WLabel S) (h d : ℝ) (f : α → Ainf p) : Prop :=
  w.M.Clears l.F l.U l.k h d (w.x.wval f)

/-- Every projection of `f` onto a positive-band cell is `k`-deep at some positive height. -/
def QuietThrough (f : α → Ainf p) (k : ℕ) : Prop :=
  ∀ (F : Frame S) (U : Set F.M), IsCell U → PosBand U →
    ∃ h > 0, W.Deep k h (w.proj F U f)

/-- Every composite `l ∘ f` with `l` valued in `Ainf p` is quiet through every level. -/
def Quiet {X : Type*} (f : α → X) : Prop :=
  ∀ (l : X → Ainf p) (k : ℕ), w.QuietThrough (l ∘ f) k

/-- The `n`-th power of `xi` divides the projection of `f` onto `U`. -/
def Xi (n : ℕ) (F : Frame S) (U : Set F.M) (f : α → Ainf p) : Prop :=
  W.scalar w.M.A (W.xi p) ^ n ∣ w.proj F U f

variable {X Y : Type*}

/-- Persistence on a signal. -/
structure Carries (f : α → X) (w' : World S p β) (g : β → X) : Prop where
  zero (F : Frame S) (U : Set F.M) : IsCell U → HBd U → ∀ (l : X → Ainf p),
    w.proj F U (l ∘ f) = 0 → w'.proj F U (l ∘ g) = 0
  xi (n : ℕ) (F : Frame S) (U : Set F.M) : IsCell U → HBd U → ∀ (l : X → Ainf p),
    w.Xi n F U (l ∘ f) → w'.Xi n F U (l ∘ g)

lemma Carries.refl (f : α → X) : w.Carries f w f :=
  ⟨fun _ _ _ _ _ => id, fun _ _ _ _ _ _ => id⟩

variable {w} {w' : World S p β} {w'' : World S p γ}
    {f : α → X} {g : β → X} {h : γ → X}

lemma Carries.trans (h₁ : w.Carries f w' g) (h₂ : w'.Carries g w'' h) :
    w.Carries f w'' h where
  zero F U a b l := (h₂.zero F U a b l) ∘ h₁.zero F U a b l
  xi n F U a b l := (h₂.xi n F U a b l) ∘ h₁.xi n F U a b l

lemma Carries.comp (h : w.Carries f w' g) (t : X → Y) :
    w.Carries (t ∘ f) w' (t ∘ g) where
  zero F U a b l := h.zero F U a b (l ∘ t)
  xi n F U a b l := h.xi n F U a b (l ∘ t)

end World

end OAI.NumberTheory.RankCircuits.Spectrum
