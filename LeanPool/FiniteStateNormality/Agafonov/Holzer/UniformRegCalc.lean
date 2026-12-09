/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformRegPrims

/-!
# Calculus of register-computable functions

Closure of register computability under the arithmetic combinators used to
assemble a machine step (Holzer, Lemma 7).
-/

@[expose] public section



namespace Agafonov.Holzer

variable {r : ℕ}

theorem RegComp.of_eq {f g : (Fin r → ℕ) → ℕ} (h : ∀ a, f a = g a)
    (hf : RegComp r f) : RegComp r g := by
  have : f = g := funext h
  subst this
  exact hf

theorem RegComp.comp2 {F : (Fin 2 → ℕ) → ℕ} {f g : (Fin r → ℕ) → ℕ}
    (hF : RegComp 2 F) (hf : RegComp r f) (hg : RegComp r g) :
    RegComp r (fun a => F ![f a, g a]) := by
  have hp : ∀ i : Fin 2, RegComp r (![f, g] i) := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  refine RegComp.of_eq (fun a => ?_) (RegComp.comp hF hp)
  congr 1
  funext i
  fin_cases i <;> rfl

theorem RegComp.add {f g : (Fin r → ℕ) → ℕ} (hf : RegComp r f) (hg : RegComp r g) :
    RegComp r (fun a => f a + g a) :=
  RegComp.of_eq (fun _ => rfl) (RegComp.comp2 RegComp.add2 hf hg)

theorem RegComp.sub {f g : (Fin r → ℕ) → ℕ} (hf : RegComp r f) (hg : RegComp r g) :
    RegComp r (fun a => f a - g a) :=
  RegComp.of_eq (fun _ => rfl) (RegComp.comp2 RegComp.sub2 hf hg)

theorem RegComp.mul {f g : (Fin r → ℕ) → ℕ} (hf : RegComp r f) (hg : RegComp r g) :
    RegComp r (fun a => f a * g a) :=
  RegComp.of_eq (fun _ => rfl) (RegComp.comp2 RegComp.mul2 hf hg)

theorem RegComp.div {f g : (Fin r → ℕ) → ℕ} (hf : RegComp r f) (hg : RegComp r g) :
    RegComp r (fun a => f a / g a) :=
  RegComp.of_eq (fun _ => rfl) (RegComp.comp2 RegComp.div2 hf hg)

theorem RegComp.mod {f g : (Fin r → ℕ) → ℕ} (hf : RegComp r f) (hg : RegComp r g) :
    RegComp r (fun a => f a % g a) :=
  RegComp.of_eq (fun _ => rfl) (RegComp.comp2 RegComp.mod2 hf hg)

theorem RegComp.indLt {f g : (Fin r → ℕ) → ℕ} (hf : RegComp r f) (hg : RegComp r g) :
    RegComp r (fun a => if f a < g a then 1 else 0) :=
  RegComp.of_eq (fun _ => rfl) (RegComp.comp2 RegComp.lt2 hf hg)

theorem RegComp.indEq {f g : (Fin r → ℕ) → ℕ} (hf : RegComp r f) (hg : RegComp r g) :
    RegComp r (fun a => if f a = g a then 1 else 0) :=
  RegComp.of_eq (fun _ => rfl) (RegComp.comp2 RegComp.eq2 hf hg)

theorem RegComp.powc {f : (Fin r → ℕ) → ℕ} (hf : RegComp r f) (n : ℕ) :
    RegComp r (fun a => f a ^ n) := by
  induction n with
  | zero => exact RegComp.of_eq (fun a => by simp) (RegComp.const r 1)
  | succ n ih =>
      exact RegComp.of_eq (fun a => by rw [pow_succ]) (RegComp.mul ih hf)

theorem RegComp.finsum {n : ℕ} {f : Fin n → (Fin r → ℕ) → ℕ}
    (h : ∀ i, RegComp r (f i)) : RegComp r (fun a => ∑ i, f i a) := by
  induction n with
  | zero => exact RegComp.of_eq (fun a => by simp) (RegComp.const r 0)
  | succ n ih =>
      have h1 : RegComp r (fun a => ∑ i : Fin n, f i.castSucc a) :=
        ih (fun i => h i.castSucc)
      refine RegComp.of_eq (fun a => ?_) (RegComp.add h1 (h (Fin.last n)))
      rw [Fin.sum_univ_castSucc]

/-- A finite table lookup on a computable index. -/
theorem RegComp.table {f : (Fin r → ℕ) → ℕ} (hf : RegComp r f) (t : ℕ → ℕ) (n : ℕ) :
    RegComp r (fun a => if f a < n then t (f a) else 0) := by
  have h : RegComp r (fun a => ∑ i : Fin n, t i.val * (if f a = i.val then 1 else 0)) :=
    RegComp.finsum (fun i => RegComp.mul (RegComp.const r _)
      (RegComp.indEq hf (RegComp.const r i.val)))
  refine RegComp.of_eq (fun a => ?_) h
  by_cases ha : f a < n
  · rw [ite_eq_left ha, Finset.sum_eq_single (⟨f a, ha⟩ : Fin n)]
    · simp
    · intro i _ hi
      have : f a ≠ i.val := fun e => hi (Fin.ext e.symm)
      simp [this]
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · rw [ite_eq_right ha]
    apply Finset.sum_eq_zero
    intro i _
    have : f a ≠ i.val := by
      intro e
      exact ha (e ▸ i.isLt)
    simp [this]

end Agafonov.Holzer
