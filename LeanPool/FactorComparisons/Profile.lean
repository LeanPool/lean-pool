/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Input
public import Mathlib.Data.Fintype.BigOperators

/-!
# A finite profile for each query

The profile stores four boundary states and one partition for each pair of carries. A
colouring respects a partition exactly when its values agree on every required edge.
-/

@[expose] public section

namespace FactorBound
noncomputable section

variable {m : ℕ} {A : Type}

/-- A generator state tagged by which of the two factors it comes from. -/
abbrev V (m : ℕ) := Bool × Fin m

/-- One binary carry for each starting position. -/
abbrev Carry := Bool → Fin 2

/-- Boundary states and four maps to representatives of partition classes. -/
abbrev Profile (m : ℕ) := (Bool → Fin 2 → Fin m) × (Carry → V m → V m)

/-- The tagged state at an offset with the prescribed incoming carry. -/
def node (g : ℕ → Fin m) (q : Query) (c : Carry) (i : ℕ) (b : Bool) : V m :=
  (b, g (q.pos b + i + (c b).val))

/-- The colouring agrees at the two ends of each edge of the query. -/
def good (g : ℕ → Fin m) (q : Query) (c : Carry) (f : V m → A) : Prop :=
  ∀ i < q.len, f (node g q c i false) = f (node g q c i true)

open scoped Classical in
/-- One representative per equivalence class of vertices that agree on every legal colouring. -/
def compress {S : Type} (P : (S → A) → Prop) (x : S) : S :=
  let view := fun (a : S) (f : Subtype P) => f.val a
  let select := fun v => if e : ∃ a, view a = v then Classical.choose e else x
  select (view x)

lemma fixed {S : Type} {P : (S → A) → Prop} {f : S → A} (p : P f) (x : S) :
    f (compress P x) = f x := by
  let view := fun (a : S) (u : Subtype P) => u.val a
  have e : ∃ a, view a = view x := ⟨x, rfl⟩
  unfold compress
  dsimp only
  rw [dite_eq_left e]
  exact congrFun (Classical.choose_spec e) ⟨f, p⟩

lemma collapse {S : Type} {P : (S → A) → Prop} {x y : S} (h : ∀ f, P f → f x = f y) :
    compress P x = compress P y := by
  let view := fun (a : S) (u : Subtype P) => u.val a
  have t : view x = view y := funext (fun f => h _ f.property)
  have ex : ∃ a, view a = view x := ⟨x, rfl⟩
  have ey : ∃ a, view a = view y := ⟨y, rfl⟩
  unfold compress
  dsimp only
  rw [dite_eq_left ex, dite_eq_left ey]
  exact congrArg (fun v : Set.range view => Classical.choose v.property)
    (show (⟨view x, ex⟩ : Set.range view) = ⟨view y, ey⟩ from Subtype.ext t)

lemma recover {g : ℕ → Fin m} {q : Query} {c : Carry} {f : V m → A} :
    good g q c f ↔ ∀ x, f (compress (good (A := A) g q c) x) = f x := by
  refine ⟨fun h => fixed h, ?_⟩
  intro w i hi
  exact (w _).symm.trans ((congrArg f (collapse (P := good g q c) (fun _ e => e i hi))).trans (w _))

/-- Record the terminal states and compress all compatible colourings. -/
def profile (A : Type) (g : ℕ → Fin m) (q : Query) : Profile m :=
  (fun b c => g (q.pos b + q.len + c.val), fun c => compress (good (A := A) g q c))

lemma transfer {g : ℕ → Fin m} {q r : Query} (e : profile A g q = profile A g r)
    (c : Carry) (f : V m → A) :
    good g q c f ↔ good g r c f := by
  have t := congrFun (congrArg Prod.snd e) c
  change compress (good (A := A) g q c) = compress (good (A := A) g r c) at t
  rw [recover, recover, t]

lemma size_profile (m : ℕ) :
    Fintype.card (Profile m) = m ^ 4 * (2 * m) ^ (8 * m) := by
  simp only [Profile, Carry, V, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, ← pow_mul]
  rw [show 2 * 2 = 4 by decide, show 2 * m * 2 ^ 2 = 8 * m by omega]

end
end FactorBound
