/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.CountablePower
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalan
import LeanPool.TopologyByExample.Theorems.Compactness
import LeanPool.TopologyByExample.Theorems.SeqCompactProduct

/-!
# The countable power of the Franklin–Rajagopalan space

The countable power `ℕ → FranklinRajagopalan` of the Franklin–Rajagopalan space, with the product
topology. Hausdorffness, separability and sequential compactness pass from the factor to the
power, so the power is a separable, sequentially compact Hausdorff space. Since the factor is not
compact, the power is not weakly locally compact (and in particular not compact). Its first
countability is that of the factor, so it is independent of ZFC: the power is first countable
exactly when `𝔱 = ℵ₁`.

## Main statements

* `TopologyByExample.FranklinRajagopalanPower.not_compactSpace`;
* `TopologyByExample.FranklinRajagopalanPower.not_weaklyLocallyCompactSpace`;
* `TopologyByExample.FranklinRajagopalanPower.firstCountableTopology_of_towerNumber_eq` and
  `TopologyByExample.FranklinRajagopalanPower.not_firstCountableTopology_of_towerNumber_ne`: the
  power is first countable if `𝔱 = ℵ₁`, and not first countable otherwise.

`T2Space`, `TopologicalSpace.SeparableSpace`, `SeqCompactSpace` and `CountablyCompactSpace` are
found by instance search.

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.

## Separation axioms

The power is Urysohn, regular and completely regular (by instance search, from the space), but
neither completely normal nor perfectly normal. Complete normality fails by Katětov's argument in
the product of the first two coordinates: the indices in the first, and a sequence of natural
numbers converging to an index in the second.

* `TopologyByExample.FranklinRajagopalanPower.not_completelyNormalSpace`
* `TopologyByExample.FranklinRajagopalanPower.not_perfectlyNormalSpace`

## Tags

Franklin–Rajagopalan space, countable power, tower number
-/

@[expose] public section

open TopologicalSpace
open scoped TopologyByExample

namespace TopologyByExample.FranklinRajagopalanPower

example : T2Space (ℕ → FranklinRajagopalan) := inferInstance

example : SeparableSpace (ℕ → FranklinRajagopalan) := inferInstance

example : SeqCompactSpace (ℕ → FranklinRajagopalan) := inferInstance

example : CountablyCompactSpace (ℕ → FranklinRajagopalan) := inferInstance

/-- The countable power of the Franklin–Rajagopalan space is not compact, since the space is
not. -/
theorem not_compactSpace : ¬CompactSpace (ℕ → FranklinRajagopalan) :=
  compactSpace_pi_nat_iff.not.2 FranklinRajagopalan.not_compactSpace

/-- The countable power of the Franklin–Rajagopalan space is not weakly locally compact, since
the space is not compact. -/
theorem not_weaklyLocallyCompactSpace : ¬WeaklyLocallyCompactSpace (ℕ → FranklinRajagopalan) :=
  weaklyLocallyCompactSpace_pi_nat_iff.not.2 FranklinRajagopalan.not_compactSpace

/-- If `𝔱 = ℵ₁`, the countable power of the Franklin–Rajagopalan space is first countable. -/
theorem firstCountableTopology_of_towerNumber_eq (h : 𝔱 = Cardinal.aleph 1) :
    FirstCountableTopology (ℕ → FranklinRajagopalan) :=
  firstCountableTopology_pi_nat_iff.2
    (FranklinRajagopalan.firstCountableTopology_of_towerNumber_eq h)

/-- If `𝔱 ≠ ℵ₁`, the countable power of the Franklin–Rajagopalan space is not first countable. -/
theorem not_firstCountableTopology_of_towerNumber_ne (h : 𝔱 ≠ Cardinal.aleph 1) :
    ¬FirstCountableTopology (ℕ → FranklinRajagopalan) :=
  firstCountableTopology_pi_nat_iff.not.2
    (FranklinRajagopalan.not_firstCountableTopology_of_towerNumber_ne h)

/-! ### Separation axioms -/

open Set Filter Topology Order FranklinRajagopalan

open FranklinRajagopalan

/-- The countable power of the Franklin–Rajagopalan space is Urysohn. -/
example : T25Space (ℕ → FranklinRajagopalan) := inferInstance

/-- The countable power of the Franklin–Rajagopalan space is regular. -/
example : RegularSpace (ℕ → FranklinRajagopalan) := inferInstance

/-- The countable power of the Franklin–Rajagopalan space is completely regular. -/
example : CompletelyRegularSpace (ℕ → FranklinRajagopalan) := inferInstance

/-- **The countable power of the Franklin–Rajagopalan space is not completely normal**, by
Katětov's argument in the first two coordinates. Let `u n` be natural numbers converging to an
index `w`, and let `s` be the set of points whose first coordinate is a successor index and whose
second is `w`, and `t` the set of points whose first coordinate is an index that is not a
successor and whose second is not `w`. These are separated. If open sets `U ⊇ s` and `V ⊇ t`
were disjoint, then for each `n` the set `W n` of indices `β` with `(β, u m) ∈ U` for all `m ≥ n`
would be bounded (an increasing sequence in it converges to a non-successor `l`, and `(l, u n)`
lies in `V`); but every successor lies in some `W n`, and a successor above all the bounds does
not. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace (ℕ → FranklinRajagopalan) := by
  intro hcn
  obtain ⟨i, φ, -, hu⟩ := exists_tendsto_nat (v := id) fun m ↦
    (finite_singleton m).preimage Function.injective_id.injOn
  set u : ℕ → FranklinRajagopalan := fun k ↦ nat (φ k)
  set w := index i
  have huw (n : ℕ) : u n ≠ w := nat_ne_index _ _
  let P : FranklinRajagopalan → FranklinRajagopalan → ℕ → FranklinRajagopalan :=
    fun β γ j ↦ if j = 1 then γ else β
  have hP₀ : ∀ β γ, P β γ 0 = β := fun _ _ ↦ ite_eq_right zero_ne_one
  have hP₁ : ∀ β γ, P β γ 1 = γ := fun _ _ ↦ ite_eq_left rfl
  have hPc₁ : ∀ γ, Continuous fun β ↦ P β γ := fun γ ↦ continuous_pi fun j ↦ by
    by_cases h : j = 1
    · simp only [P, h, ite_true]
      exact continuous_const
    · simp only [P, h, ite_false]
      exact continuous_id
  have hPc₂ : ∀ β, Continuous (P β) := fun β ↦ continuous_pi fun j ↦ by
    by_cases h : j = 1
    · simp only [P, h, ite_true]
      exact continuous_id
    · simp only [P, h, ite_false]
      exact continuous_const
  let s := {x : ℕ → FranklinRajagopalan | (∃ k, x 0 = index (succ k)) ∧ x 1 = w}
  let t := {x : ℕ → FranklinRajagopalan | (∃ j, x 0 = index j ∧ ∀ k, j ≠ succ k) ∧ x 1 ≠ w}
  have hst : Disjoint (closure s) t := by
    have : closure s ⊆ {x | x 1 = w} :=
      closure_minimal (fun x hx ↦ hx.2) (isClosed_eq (continuous_apply 1) continuous_const)
    exact disjoint_left.2 fun x hx hxt ↦ hxt.2 (this hx)
  have hts : Disjoint s (closure t) := by
    refine disjoint_left.2 fun x hx hxt ↦ ?_
    obtain ⟨⟨k, hk⟩, -⟩ := hx
    have ho : IsOpen ((fun y : ℕ → FranklinRajagopalan ↦ y 0) ⁻¹' basic k (succ k) ∅) :=
      (isOpen_basic _ _ _).preimage (continuous_apply 0)
    have hxo : x ∈ (fun y : ℕ → FranklinRajagopalan ↦ y 0) ⁻¹' basic k (succ k) ∅ := by
      rw [mem_preimage, hk]
      exact index_mem_basic_self (WithBot.coe_lt_coe.2 (lt_succ k)) _
    obtain ⟨y, hy, ⟨j, hj, hjs⟩, -⟩ := mem_closure_iff_nhds.1 hxt _ (ho.mem_nhds hxo)
    rw [mem_preimage, hj] at hy
    exact hjs k (eq_succ_of_index_mem_basic hy)
  obtain ⟨U, V, hU, hV, hsU, htV, hUV⟩ :=
    separatedNhds_iff_disjoint.2 (hcn.completely_normal hst hts)
  let W : ℕ → Set Index := fun n ↦ {β | ∀ m ≥ n, P (index β) (u m) ∈ U}
  have hW (k : Index) : ∃ n, succ k ∈ W n :=
    eventually_atTop.1 <| ((hPc₂ (index (succ k))).tendsto w).comp hu |>.eventually <|
      hU.mem_nhds (hsU ⟨⟨k, by rw [hP₀]⟩, hP₁ _ w⟩)
  have hWb (n : ℕ) : ∃ b, ∀ β ∈ W n, β ≤ b := by
    by_contra hcon
    simp only [not_exists, not_forall, not_le, exists_prop] at hcon
    obtain ⟨c, hcW, l, hl, ht⟩ := exists_tendsto_of_forall_exists_gt (S := fun _ ↦ W n)
      fun _ ↦ hcon
    have hlV : P (index l) (u n) ∈ V := htV ⟨⟨l, by rw [hP₀], hl⟩, by rw [hP₁]; exact huw n⟩
    obtain ⟨m, hm⟩ := (ht.eventually ((hV.preimage (hPc₁ (u n))).mem_nhds hlV)).exists
    exact disjoint_left.1 hUV (hcW m n le_rfl) hm
  choose b hb using hWb
  obtain ⟨b', hb'⟩ := exists_forall_lt_of_countable_towerLength (countable_range b)
  obtain ⟨n, hn⟩ := hW b'
  exact (lt_succ b').not_ge ((hb n _ hn).trans (hb' _ (mem_range_self n)).le)

/-- The countable power of the Franklin–Rajagopalan space is not perfectly normal, since the space
is not. -/
theorem not_perfectlyNormalSpace : ¬PerfectlyNormalSpace (ℕ → FranklinRajagopalan) := fun _ ↦
  FranklinRajagopalan.not_perfectlyNormalSpace perfectlyNormalSpace_of_perfectlyNormalSpace_pi_nat

end TopologyByExample.FranklinRajagopalanPower
