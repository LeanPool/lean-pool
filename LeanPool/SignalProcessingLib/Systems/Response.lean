/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Systems.Causality
public import LeanPool.SignalProcessingLib.Signals.DiscreteImpulse

/-!
# Inferring responses from simpler inputs

We first separate a fixed zero-input response from linear increments. The last
two theorems infer the response to a finite linear combination of delayed inputs.
No infinite series is passed through an arbitrary linear map.
-/

@[expose] public section

namespace SignalProcessingLib

variable {T K : Type*} [Ring K] {S : System T K}

/-- Remove the output seen at zero input. -/
def incrementalPart (S : System T K) : System T K := fun x => S x - S 0

/-- A single linear map predicts every output difference from the input difference. -/
def IncrementallyLinear (S : System T K) : Prop :=
  ∃ L : System T K, Linear L ∧ ∀ x y, S x - S y = L (x - y)

theorem incrementallyLinear_iff :
    IncrementallyLinear S ↔ Linear (incrementalPart S) := by
  constructor
  · rintro ⟨L, hL, he⟩
    have hh : incrementalPart S = L := by
      funext x
      rw [incrementalPart, he, sub_zero]
    rw [hh]
    exact hL
  · intro h
    refine ⟨_, h, fun x y => ?_⟩
    rw [h.map_sub, incrementalPart, incrementalPart, sub_sub_sub_cancel_right]

/-- The linear part and bias in an affine representation are determined by the system. -/
theorem incremental_decomposition {L : System T K} {b : Signal T K}
    (h : Linear L) (he : ∀ x, S x = L x + b) :
    incrementalPart S = L ∧ S 0 = b := by
  have hzero : S 0 = b := by rw [he, h.map_zero, zero_add]
  refine ⟨funext fun x => ?_, hzero⟩
  rw [incrementalPart, hzero, he, add_sub_cancel_right]

theorem incrementallyLinear_iff_affine :
    IncrementallyLinear S ↔ ∃ (L : System T K) (b : Signal T K), Linear L ∧ ∀ x, S x = L x + b := by
  rw [incrementallyLinear_iff]
  constructor
  · exact fun h => ⟨_, S 0, h, fun x => (sub_add_cancel (S x) (S 0)).symm⟩
  · rintro ⟨L, b, h, he⟩
    rw [(incremental_decomposition h he).1]
    exact h

theorem IncrementallyLinear.linear_iff (h : IncrementallyLinear S) :
    Linear S ↔ S 0 = 0 := by
  refine ⟨fun hl => hl.map_zero, fun h₀ => ?_⟩
  have he : incrementalPart S = S := by
    funext x
    rw [incrementalPart, h₀, sub_zero]
  exact he ▸ (incrementallyLinear_iff.mp h)

/-- The zero-output test follows already from additivity alone. -/
theorem zero_of_additive (h : ∀ x y, S (x + y) = S x + S y) : S 0 = 0 := by
  have he := h 0 0
  rw [add_zero] at he
  exact add_left_cancel (show S 0 + S 0 = S 0 + 0 by rw [← he, add_zero])

theorem zero_of_homogeneous (h : ∀ (a : K) x, S (a • x) = a • S x) : S 0 = 0 := by
  simpa using h 0 0

theorem Linear.shifted_sum [Sub T] {ι : Type*} (h : Linear S) (ht : TimeInvariant S)
    (s : Finset ι) (a : ι → K) (d : ι → T) (x : Signal T K) :
    S (∑ i ∈ s, a i • shift (d i) x) = ∑ i ∈ s, a i • shift (d i) (S x) := by
  rw [h.map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h.map_smul, ht]

theorem finite_impulse_representation (x : DTSignal K) (s : Finset ℤ)
    (hs : ∀ n ∉ s, x n = 0) :
    x = ∑ k ∈ s, x k • shift k dtImpulse := by
  funext n
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, shift]
  rw [impulse_expansion_finset]
  by_cases hn : n ∈ s <;> simp [hn, hs]

/-- Exact impulse-response formula on finitely supported input sequences. -/
theorem Linear.finite_response {A : System ℤ K} (h : Linear A) (ht : TimeInvariant A)
    (x : DTSignal K) (s : Finset ℤ) (hs : ∀ n ∉ s, x n = 0) (n : ℤ) :
    A x n = ∑ k ∈ s, x k * A dtImpulse (n - k) := by
  calc
    A x n = A (∑ k ∈ s, x k • shift k dtImpulse) n :=
      congrArg (fun z => A z n) (finite_impulse_representation x s hs)
    _ = _ := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, id_eq, shift] using
        congrFun (h.shifted_sum ht s x id dtImpulse) n

end SignalProcessingLib
