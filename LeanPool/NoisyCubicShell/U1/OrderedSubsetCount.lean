/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ShellCoefficients
public import Mathlib.Data.Fintype.Perm

/-! # Ordered Subset Count -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

variable {I T A : Type*} [Fintype I] [DecidableEq I] [Fintype T] [AddCommMonoid A]

/-- The exact successful subsets, before labeling their order. -/
def successfulSubsets (v : I → A) (h : A) (k : ℕ) : Finset (Finset I) := by
  classical exact univ.filter (fun s => s.card = k ∧ (∑ i ∈ s, v i) = h)

omit [DecidableEq I] in
/-- Inject all k! legal orderings of every qualifying distinct subset into the
original ordered sample space. A physical site has a fixed canonical ticket; edge
or corner ambiguity in the rest of the sample space does not change this injection. -/
theorem factorial_relationCount_le_ordered (v : I → A) (w : T → A) (h : A) (k : ℕ)
    (seat : I ↪ T) (hSeat : ∀ i, w (seat i) = v i) :
    k.factorial * relationCount v h k ≤
      ((univ : Finset (Fin k → T)).filter (fun x => (∑ i, w (x i)) = h)).card := by
  classical
  let S := successfulSubsets v h k
  let Q := (univ : Finset (Fin k → T)).filter (fun x => (∑ i, w (x i)) = h)
  let enum (s : ↥S) : Fin k ≃ ↥(s.val) :=
    Fintype.equivOfCardEq (by simpa using (mem_filter.mp s.property).2.1.symm)
  let f : ↥S × Equiv.Perm (Fin k) → ↥Q := fun z =>
    let e := z.2.trans (enum z.1)
    ⟨fun i => seat (e i).val,mem_filter.mpr ⟨mem_univ _,by
      calc
        _ = ∑ i : Fin k, v (e i).val := sum_congr rfl fun i _ => hSeat _
        _ = ∑ i : ↥(z.1.val), v i.val := e.sum_comp (fun i => v i.val)
        _ = ∑ i ∈ z.1.val, v i := sum_coe_sort _ _
        _ = h := (mem_filter.mp z.1.property).2.2⟩⟩
  have hInj : Function.Injective f := by
    rintro ⟨s,σ⟩ ⟨t,τ⟩ he
    have H (i : Fin k) : (enum s (σ i)).val=(enum t (τ i)).val :=
      seat.injective (congrFun (congrArg Subtype.val he) i)
    have heq : s=t := by
      apply Subtype.ext
      ext x
      constructor
      · intro hxs
        obtain ⟨i,hi⟩ := (σ.trans (enum s)).surjective ⟨x,hxs⟩
        have hx : (enum s (σ i)).val=x := congrArg Subtype.val hi
        exact hx ▸ H i ▸ (enum t (τ i)).property
      · intro hxt
        obtain ⟨i,hi⟩ := (τ.trans (enum t)).surjective ⟨x,hxt⟩
        have hx : (enum t (τ i)).val=x := congrArg Subtype.val hi
        exact hx ▸ (H i).symm ▸ (enum s (σ i)).property
    subst t
    have he' : σ=τ := by
      apply Equiv.ext
      intro i
      exact (enum s).injective (Subtype.ext (H i))
    subst τ
    rfl
  have hC := Fintype.card_le_of_injective f hInj
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_perm,Fintype.card_fin,S,Q,
    successfulSubsets,relationCount,mul_comm] using hC

end
end U1.Chi
