/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section1.ArbitrarilyLarge
public import LeanPool.AbstractElementaryCategoricity.Section2.FamilyCode
public import LeanPool.AbstractElementaryCategoricity.Section2.Partition
public import Mathlib.Data.Set.Finite.Basic

/-! # Color select -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

noncomputable instance (n : ℕ) : Inhabited (FamilyCode K n) where
  default :=
    { code := fun _ =>
        { same := fun _ _ => True
          hold := fun _ _ => True
          apply := fun _ _ => enumNth K 0 }
      link := fun _ _ _ _ => True }

/-- Reading a family depends only on the enumerated elements, not on which injectivity proof
is supplied. -/
theorem readFamily_eq {n : ℕ} {M : Model K.τ} (hM : K.Mem M)
    {base₁ base₂ : Fin n → M.carrier} (hbase : base₁ = base₂)
    (h₁ : Function.Injective base₁) (h₂ : Function.Injective base₂) :
    readFamily hM base₁ h₁ = readFamily hM base₂ h₂ := by
  subst hbase
  have : h₁ = h₂ := Subsingleton.elim h₁ h₂
  subst this
  rfl

/-- The diagram of `n` increasing indices from an injective tuple. -/
noncomputable def tupleCode {α : Type u} [LinearOrder α] {M : Model K.τ} (hM : K.Mem M)
    (base : α → M.carrier) (hbase : Function.Injective base) {n : ℕ}
    (s : Finset α) (hs : s.card = n) : FamilyCode K n :=
  readFamily hM (fun i => base (s.orderEmbOfFin hs i))
    (fun _i _j hij => (s.orderEmbOfFin hs).injective (hbase hij))

/-- A sample of size at least `κ` in which every `n`-tuple has diagram `c`. -/
def MonoSample {n : ℕ} (c : FamilyCode K n) (κ : Cardinal.{u}) : Prop :=
  ∃ (α : Type u) (_ : LinearOrder α) (M : Model K.τ) (hM : K.Mem M)
    (base : α → M.carrier) (hbase : Function.Injective base),
    κ ≤ #α ∧ ∀ (s : Finset α) (hs : s.card = n), tupleCode hM base hbase s hs = c

/-- Each summand is at most the indexed sum. -/
theorem le_sum_apply {ι : Type u} (f : ι → Cardinal.{u}) (i : ι) : f i ≤ sum f := by
  rw [sum, ← mk_out (f i)]
  refine mk_le_of_injective (f := fun x : (f i).out => (⟨i, x⟩ : Σ j, (f j).out)) ?_
  intro a b h
  exact eq_of_heq (Sigma.ext_iff.mp h).2


end
end AEC
