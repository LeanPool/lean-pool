/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
module
public import LeanPool.DuguePowerDomains.Dugue.Inverse
public import LeanPool.DuguePowerDomains.Dugue.Tensor

/-! Lean Pool module documentation for Dugué power domains. -/

@[expose] public section

/-! Transport a finite acceptance event to the joint multi-index semigroup. -/

open MvPowerSeries Finset

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

namespace Dugue

/-- Internal component of the Dugué power-domain formalization. -/
local instance instFintypeOfFiniteTensorEvent {α : Type} [Finite α] :
    Fintype α := Fintype.ofFinite α

variable {d n : ℕ} {σ τ : Type}

/-- Reindexing an event respects all translated masses. The semigroup structure
suffices because a nonnegative shift is exactly an additive decomposition. -/
theorem shiftMass_copies (A : MvPowerSeries σ ℝ) (B : MvPowerSeries τ ℝ)
    (e : (Fin n → (σ →₀ ℕ)) ≃+ (τ →₀ ℕ))
    (he : ∀ w, coeff (e w) B = ∏ i, coeff (w i) A)
    (L : Finset (Fin n → σ →₀ ℕ)) (z : Fin n → σ →₀ ℕ) :
    shiftMass B (L.map e.toEquiv.toEmbedding) (e z) =
      ∑ x ∈ L, ∏ i, Amplify.shifted A (z i) (x i) := by
  rw [shiftMass, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (if e z ≤ e x then coeff (e x - e z) B else 0) = _
  by_cases hx : z ≤ x
  · obtain ⟨y, rfl⟩ := le_iff_exists_add.mp hx
    rw [map_add, ite_eq_left le_self_add, add_tsub_cancel_left, he]
    exact Finset.prod_congr rfl fun i _ => by
      rw [Pi.add_apply, Amplify.shifted, ite_eq_left le_self_add, add_tsub_cancel_left]
  · have hn : ¬ e z ≤ e x := by
      intro h
      obtain ⟨y, hy⟩ := le_iff_exists_add.mp h
      exact hx (le_iff_exists_add.mpr
        ⟨e.symm y, e.injective (by rw [map_add, e.apply_symm_apply, hy])⟩)
    rw [ite_eq_right hn]
    have hi : ∃ i, ¬ z i ≤ x i := not_forall.mp hx
    obtain ⟨i, hi⟩ := hi
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Amplify.shifted, ite_eq_right hi])).symm

/-- One enlarged block and one finite event distinguish the target from
every translated allowed law on the given compact set. -/
theorem Block.separating_event [Finite σ] (A : Block d σ)
    {K : Set (Fin d → ℝ)} {p : Fin d → ℝ} (hk : IsCompact K) (hkf : K ⊆ A.pass)
    (hp : p ∈ A.pass) (hs : ∀ s ∈ K, p - s ∉ A.pass) {c : ℝ} (hc : c < 1) :
    ∃ (τ : Type) (_ : Fintype τ) (B : Block d τ) (L : Finset (τ →₀ ℕ)),
      A.pass ⊆ B.pass ∧ c < (∑ x ∈ L, coeff x (B.a p)) ∧
      ∀ q ∈ K, ∀ z, shiftMass (B.a q) L z ≤ 1/4 := by
  obtain ⟨n, L, hL, hu⟩ := Amplify.separating_event A hk hkf hp hs hc
  obtain ⟨τ, hτ, B, e, he, hpass⟩ := A.copies n
  refine ⟨τ, hτ, B, L.map e.toEquiv.toEmbedding, hpass, ?_, ?_⟩
  · rw [Finset.sum_map]
    exact hL.trans_eq (Finset.sum_congr rfl (fun x _ => (he p x).symm))
  · intro q hq z
    obtain ⟨w, rfl⟩ := e.surjective z
    rw [shiftMass_copies (A.a q) _ _ (he q)]
    exact hu q hq w

end Dugue
