/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.Colors
public import LeanPool.LayerRelations.Signals

/-!
# Transferring binary periods to earlier lengths

Exclusive-or combines binary tests. The two stabilization bounds transport agreement of edge
patterns from the periodic tail to length m − 2.
-/

@[expose] public section

namespace LengthRows

variable {Q A E : Type}
variable {step : Q → A → Q} {o : Q → Bool} {l r : E → Q} {pick : E → A} {next : E → E}

theorem xor_edges (f g : Q → Bool) (l r : E → Q) (e : E) :
    Calm (fun x => f x ^^ g x) l r e ↔ (Calm f l r e ↔ Calm g l r e) := by
  simp only [Calm]
  cases f (l e) <;> cases f (r e) <;> cases g (l e) <;> cases g (r e) <;> decide

/-- Combine test columns by parity. On any one edge at most one letter
    contributes, even when the alphabet is infinite. -/
theorem parity_set (tr : Follows step l r pick next) (f : Q → Bool)
    (S : Finset A) : ∃ g : Q → Bool, ∀ e,
      Calm g l r e ↔ (pick e ∈ S → Calm f l r (next e)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => false, fun e => by simp [Calm]⟩
  | @insert a S ha ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨fun x => g x ^^ f (step x a), fun e => ?_⟩
    rw [xor_edges, hg, Finset.mem_insert]
    by_cases eq : pick e = a
    · subst a
      rcases (tr e).2.1 with ⟨i, j⟩ | ⟨i, j⟩
      · simp [Calm, ha, i, j]
      · simp [Calm, ha, i, j, eq_comm]
    · simp [Calm, eq, (tr e).2.2 a (Ne.symm eq)]

theorem parity_advance (finiteE : Fintype E)
    (tr : Follows step l r pick next) (o : Q → Bool)
    (d : ℕ) : ∃ g : Q → Bool, ∀ e, Calm g l r e ↔ Calm o l r (hop next d e) := by
  classical
  let : Fintype E := finiteE
  induction d with
  | zero => exact ⟨o, fun _ => Iff.rfl⟩
  | succ d ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨g, hg⟩ := parity_set tr f (Finset.univ.image pick)
    refine ⟨g, fun e => ?_⟩
    rw [hg, imp_iff_right (Finset.mem_image_of_mem pick (Finset.mem_univ e)), hf, hop]

/-- In this class of edge actions, *every* eventual period of the exact-width
    equivalences is already valid at width |Q| - 2. No invertibility of the
    edge map, minimality of the machine or binary input assumption is needed. -/
theorem onset (finiteE : Fintype E) [Nonempty E] [Fintype Q]
    (tr : Follows step l r pick next) (sp : Spans l r)
    {d : ℕ} (per : Period step o d) (n : ℕ) (hn : Fintype.card Q - 2 ≤ n)
    (x y : Q) : Same step o n x y ↔ Same step o (n + d) x y := by
  obtain ⟨s, hs⟩ := per
  obtain ⟨g, hg⟩ := parity_advance finiteE tr o d
  let diff := fun z => o z ^^ g z
  have iffAt (j : ℕ) (e : E) : Calm diff l r (hop next j e) ↔
      (Calm o l r (hop next j e) ↔ Calm o l r (hop next (j + d) e)) := by
    unfold diff
    rw [xor_edges, hg, hop_add]
  have far : Uniform l r next (s + n) diff := by
    intro e
    apply (iffAt _ e).mpr
    rw [← on_edge tr, ← on_edge tr]
    exact hs _ (Nat.le_add_right s n) _ _
  have near := back tr hn (Nat.le_add_left n s) far
  exact same_later tr sp (stable_later (signal_stable finiteE tr) hn)
    (fun e => (iffAt n e).mp (near e)) x y

end LengthRows
