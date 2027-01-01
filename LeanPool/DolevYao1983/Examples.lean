/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import LeanPool.DolevYao1983.Theorem2
public import LeanPool.DolevYao1983.Theorem6

/-!
# Examples

* Example 1 of the paper, broken by an explicit attack, by `theorem1` and, as the paper notes, by
  `theorem2`.
* A secure protocol.
* A protocol that is secure against an impatient saboteur and insecure against a patient one.
* Why Definition 1 has to ask for reduced words: Theorem 1 fails without it.
-/

@[expose] public section

namespace DolevYao1983.Examples

open DolevYao1983 Protocol

variable {U : Type*}

/-- Example 1 of the paper: `X` sends `E_Y M`, `Y` replies `E_X D_Y E_Y M`. -/
def example1 : Protocol where
  α := [[.encY]]
  β := [[.encX, .decY]]
  α_pos := by simp
  β_length := by simp
  α_mem := by simp
  β_mem := by simp
  α_reduced := by simp
  β_reduced := by simp [Sym.cancels]

theorem example1_messages (x y : U) :
    example1.N x y 0 (by decide) = [E y] ∧ example1.N x y 1 (by decide) = [E x, D y, E y] :=
  ⟨rfl, rfl⟩

/-- The attack of the paper's Section I: `Z` intercepts `E_Y M`, sends it to `Y` under its own
name, gets back `E_Z D_Y E_Y M = E_Z M`, and applies `D_Z`. -/
theorem example1_attack (x y z : U) (hzy : z ≠ y) : ¬ example1.Secure x y z := by
  refine not_not.2 ⟨[D z] ++ [E z, D y], ?_, 0, by decide, ?_⟩
  · refine append_mem_admissible (mem_admissible_of_gen (Or.inl (Or.inl (Or.inr rfl))))
      (mem_admissible_of_gen (Or.inr ⟨0, by decide, z, y, hzy, rfl⟩))
  · exact .head FreeGroup.Red.Step.cons_not (.head FreeGroup.Red.Step.cons_not .refl)

/-- `theorem1` agrees: the reply decrypts with `D_Y` but does not encrypt with `E_Y`. -/
theorem example1_not_secure (x y z : U) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    ¬ example1.Secure x y z := by
  rw [theorem1 _ x y z hxy hzx hzy]
  rintro ⟨-, -, h⟩
  have := h 0 (by simp [example1])
  simp [Balancing, example1, word, Sym.inst, E, D, hxy.symm] at this

/-- Example 1 is doubly verified: its reduced messages are `E_Y M` and `E_X M`. -/
theorem example1_doublyVerified [DecidableEq U] (x y : U) : example1.DoublyVerified x y := by
  refine ⟨⟨0, by decide, ?_⟩, 1, by decide, le_rfl, ?_⟩
  · rw [(example1_messages x y).1, FreeGroup.IsReduced.singleton.reduce_eq]
    simp
  · have h : FreeGroup.reduce (example1.N x y 1 (by decide)) = [E x] := by
      rw [(example1_messages x y).2, ← FreeGroup.IsReduced.singleton.reduce_eq (L := [E x])]
      exact FreeGroup.reduce.eq_of_red (.single (FreeGroup.Red.Step.not (L₁ := [E x])))
    rw [h]
    simp

/-- `theorem2` agrees too. -/
theorem example1_not_secure' (x y z : U) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    ¬ example1.Secure x y z := by
  classical
  exact theorem2 _ x y z hxy hzx hzy (example1_doublyVerified x y)

/-- `α₁ = E_Y`, `β₁ = E_Y E_X D_Y`: the reply decrypts with `D_Y`, but also encrypts with `E_Y`. -/
def secureExample : Protocol where
  α := [[.encY]]
  β := [[.encY, .encX, .decY]]
  α_pos := by simp
  β_length := by simp
  α_mem := by simp
  β_mem := by simp
  α_reduced := by simp
  β_reduced := by simp [Sym.cancels]

theorem secureExample_secure (x y z : U) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    secureExample.Secure x y z := by
  rw [theorem1 _ x y z hxy hzx hzy]
  refine ⟨Or.inr (by simp [secureExample, word, Sym.inst]), fun i hi h1 => ?_, fun i hi => ?_⟩
  · simp [secureExample] at hi; omega
  · have : i = 0 := by simpa [secureExample] using hi
    subst this
    intro _
    simp [secureExample, word, Sym.inst]

/-- `α₁ = E_Y`, `β₁ = E_X`, `α₂ = D_X`: `X` strips `E_X` from whatever it receives as a reply. -/
def impatientExample : Protocol where
  α := [[.encY], [.decX]]
  β := [[.encX]]
  α_pos := by simp
  β_length := by simp
  α_mem := by simp
  β_mem := by simp
  α_reduced := by simp
  β_reduced := by simp

/-- A saboteur that waits for `X` to start a conversation can use `α₂ = D_X`. -/
theorem impatientExample_not_secure (x y z : U) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    ¬ impatientExample.Secure x y z := by
  rw [theorem1 _ x y z hxy hzx hzy]
  rintro ⟨-, h, -⟩
  have := h 1 (by simp [impatientExample]) le_rfl
  simp [Balancing, impatientExample, word, Sym.inst, E, D] at this

/-- An impatient saboteur cannot. -/
theorem impatientExample_impatientSecure (x y z : U) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    impatientExample.ImpatientSecure x y z := by
  classical
  have h0 : impatientExample.N x y 0 (by decide) = [E y] := rfl
  have h1 : impatientExample.N x y 1 (by decide) = [E x, E y] := rfl
  have h2 : impatientExample.N x y 2 (by decide) = [D x, E x, E y] := rfl
  rw [theorem6 _ x y z hxy hzx hzy]
  refine ⟨fun m hm => Or.inr ?_, fun i hi => ?_⟩
  · match m, hm with
    | 0, _ => rw [h0]; simp [FreeGroup.reduce]
    | 1, _ => rw [h1]; simp [FreeGroup.reduce, E, hxy]
    | 2, _ => rw [h2]; simp [FreeGroup.reduce, E, D, hxy]
    | m + 3, hm => exact absurd (show m + 3 < 3 from hm) (by omega)
  · have : i = 0 := by simpa [impatientExample] using hi
    subst this
    simp [Balancing, impatientExample, word, Sym.inst]

/-- `E_Y D_Y D_Y`, a reply that is not in reduced form. Its reduced form is `D_Y`. -/
def unreducedReply : List Sym := [.encY, .decY, .decY]

/-- The words `E_B D_B D_B` that `unreducedReply` lets the saboteur apply: the `Σ₃` of a protocol
with that reply. -/
def unreducedSigma3 (U : Type*) : Language (Op U) :=
  {w | ∃ a b : U, a ≠ b ∧ w = word unreducedReply a b}

/-- Definition 1 asks for words in reduced form "for convenience", but Theorem 1 depends on it.
Take `α₁ = E_Y` and `β₁ = E_Y D_Y D_Y`, which is not reduced. The first message is encrypted with
`E_Y`, and `β₁` is balanced, because it contains `E_Y`. Still, the saboteur `Z` recovers the
plaintext: `β₁(Z, Y) E_Y = E_Y D_Y D_Y E_Y` reduces to the empty word. -/
theorem unreduced_balanced_and_insecure (x y z : U) (hzy : z ≠ y) :
    E y ∈ word [.encY] x y ∧ Balancing (word unreducedReply x y) y ∧
      ∃ γ ∈ KStar.kstar (Sigma1 z + unreducedSigma3 U),
        FreeGroup.Red (γ ++ word [.encY] x y) [] := by
  refine ⟨by simp [word, Sym.inst], fun _ => by simp [unreducedReply, word, Sym.inst],
    word unreducedReply z y, ?_, ?_⟩
  · refine Language.mem_kstar.2 ⟨[word unreducedReply z y], by simp, fun w hw => ?_⟩
    exact Or.inr ⟨z, y, hzy, List.mem_singleton.1 hw⟩
  · exact .head FreeGroup.Red.Step.cons_not (.head FreeGroup.Red.Step.cons_not .refl)

end DolevYao1983.Examples
