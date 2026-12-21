/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TestingTail
public import LeanPool.AbstractElementaryCategoricity.Section7.RelativeIsolation

/-!
On the testing tail an approximate retraction supplies an approximation sequence whose query
bound is the testing value of the tuple's length.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

theorem infra_72_sequence_of_retraction {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hT : μ ∈ tail.T)
    {base : W.Object μ hμ} (q : TupleOver K S W hμ base)
    (hq : q.ν = μ) (hidx : #q.idx < μ) :
    ∃ seq : ApproximationSequence q,
      tail.g (max (#q.idx) ℵ₀) ≤ seq.τ ∧ seq.τ + ℵ₀ < #seq.κIndex := by
  rcases q with ⟨ν, hν, host, incl, hincl, idx, val⟩
  dsimp at hq ⊢
  subst ν
  let ρ : Cardinal.{u} := max (#idx) ℵ₀
  have hρ : ℵ₀ ≤ ρ := le_max_right _ _
  have hρμ : ρ < μ := max_lt hidx (tail.mem hT).2.1
  have hgle : ρ ≤ tail.g ρ := (tail.bound hν).2.1 ρ
  have hσμ : tail.g ρ < μ := (tail.mem hT).2.2 ρ hρ hρμ
  have hsucc : Order.succ (tail.g ρ) < μ := by
    obtain ⟨ℓ, -, hℓ, hℓμ⟩ := (tail.mem hT).1.2.2 (tail.g ρ) hσμ
    exact (Order.succ_le_of_lt hℓ).trans_lt hℓμ
  obtain ⟨R⟩ := tail.retract hT base host incl hincl
  obtain ⟨seq, hτ, hlong⟩ :=
    General.retractionSequence hincl val R (hρ.trans hgle) hsucc hidx
  exact ⟨seq, le_of_eq hτ.symm, hlong⟩

/-- The marginal, at a testing-tail level, has an approximation sequence long enough for
Theorem 6.6. -/
theorem infra_72_marginal_sequence_long {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hT : μ ∈ tail.T)
    {base : W.Object μ hμ} (q : TupleOver K S W hμ base)
    {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    (hq : q.ν = μ) (hidx : #q.idx < μ) :
    ∃ seq : ApproximationSequence (q.marginal e),
      tail.g (max (#uIdx) ℵ₀) ≤ seq.τ ∧ seq.τ + ℵ₀ < #seq.κIndex := by
  have hu : #uIdx ≤ #q.idx :=
    Cardinal.mk_le_of_injective (f := fun k : uIdx => e.symm (Sum.inl k))
      (fun a b h => Sum.inl.inj (e.symm.injective h))
  exact infra_72_sequence_of_retraction tail hT (q.marginal e) hq (hu.trans_lt hidx)

end
end AEC
