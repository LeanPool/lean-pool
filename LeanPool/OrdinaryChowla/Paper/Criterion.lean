/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.Main
public import LeanPool.OrdinaryChowla.LocalLift.Theorem
public import LeanPool.OrdinaryChowla.Minimax.Comparison
public import LeanPool.OrdinaryChowla.Paper.Pigeonhole.Exit
public import LeanPool.OrdinaryChowla.Paper.Plain
public import LeanPool.OrdinaryChowla.Paper.RealCutoffs

/-! # The local criterion for ordinary Chowla

In the forward direction a pigeonhole argument chooses the prime strips
at an arbitrarily large integer ratio. It uses an elementary dyadic prime
count. No prime number theorem or Riemann hypothesis is assumed.

The reverse implication follows by expanding finite cubes and
bounding those with repeated vertices.
-/

@[expose] public section

/-! ## Equivalence of the ordinary and mixed affine conclusions

The reverse direction of the equivalence restricts the real cutoff to the
integers, sets all slopes to one and removes all the extra factors.
-/

section

open Filter Finset ArithmeticFunction
open scoped Topology Asymptotics

namespace Chowla
namespace Paper

/-- The complete mixed affine assertion, with the real cutoff of the paper. -/
def Main : Prop :=
  ∀ {k m : ℕ}, 0 < k → ∀ (a : Fin k → ℕ) (b : Fin k → ℤ), (∀ i, 0 < a i) →
    (∀ i j, i ≠ j → (a i : ℤ) * b j ≠ (a j : ℤ) * b i) →
    ∀ (s : Finset (Fin k)) (r : Fin k → ℕ), (∀ i ∈ s, Odd (r i)) →
    ∀ (a' : Fin m → ℕ) (b' : Fin m → ℤ), (∀ j, 0 < a' j) →
    ∀ (e : Fin m → ℕ), (∀ j, Even (e j)) → (∀ j, 0 < e j) →
    ∀ (c : ℤ → ℂ) (d : ℤ), 0 < d → Function.Periodic c d →
    (fun x : ℝ =>
      ∑ n ∈ Icc 1 ⌊x⌋₊, c n *
        (∏ i, if i ∈ s then
          (moebius (((a i : ℤ) * n + b i).toNat) : ℂ) ^ r i
        else (liouville (((a i : ℤ) * n + b i).toNat) : ℂ)) *
        ∏ j, (moebius (((a' j : ℤ) * n + b' j).toNat) : ℂ) ^ e j) =o[atTop]
      (fun x : ℝ => (x : ℂ))

theorem Main.shiftChowla (h : Main) : ShiftChowla := by
  intro s hs
  let b (i : Fin s.card) : ℕ := (s.equivFin.symm i).val
  have hb : Function.Injective b := fun _ _ he =>
    s.equivFin.symm.injective (Subtype.ext he)
  have hdet (i j : Fin s.card) (hne : i ≠ j) :
      ((1 : ℕ) : ℤ) * (b j : ℤ) ≠ ((1 : ℕ) : ℤ) * (b i : ℤ) := by
    simpa using show b j ≠ b i from fun he => hne (hb he.symm)
  have hprod (n : ℕ) : (∏ i, L (n + b i)) = ∏ j ∈ s, L (n + j) := by
    refine prod_bij (fun i _ => b i) (fun i _ => (s.equivFin.symm i).property)
      (fun _ _ _ _ he => hb he) ?_ (fun _ _ => rfl)
    intro j hj
    exact ⟨s.equivFin ⟨j, hj⟩, mem_univ _, by simp [b]⟩
  have ho := h (m:=0) (card_pos.mpr hs) (fun _ => 1) (fun i => (b i : ℤ))
    (fun _ => Nat.one_pos) hdet ∅ (fun _ => 1) (fun _ _ => odd_one)
    (fun _ => 1) (fun _ => 0) (fun _ => Nat.one_pos)
    (fun _ => 2) (fun _ => even_two) (fun _ => by decide)
    (fun _ => 1) 1 one_pos (fun _ => rfl)
  have ht := ho.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hc : Tendsto (fun N : ℕ => (mean N (fun n => ∏ j ∈ s, L (n + j)) : ℂ))
      atTop (𝓝 0) := by
    refine ht.congr' (Eventually.of_forall ?_)
    intro N
    have hnat (m n : ℕ) : ((m : ℤ) + 1 + n).toNat = m + 1 + n := by omega
    simp only [Function.comp_apply, Nat.floor_natCast, sum_starts, mean, ← hprod]
    simp [L, hnat]
  simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using
    (Complex.continuous_re.tendsto _).comp hc

end Paper

theorem shiftChowla_iff_paperMain : ShiftChowla ↔ Paper.Main :=
  ⟨fun h _ _ => h.real_affine, Paper.Main.shiftChowla⟩

end Chowla

end

/-! ## The local criterion before instantiating the inverse and lifting theorems

Only the auxiliary transfer for the prime mark is needed. The estimate on
unweighted Liouville windows enters through the iterated Gowers limit.
-/

section

namespace Chowla
open Minimax Direct Wave Real Filter

theorem LocalUniformity.shift_of_native (h : LocalUniformity)
    (hc : ComparisonBound)
    (hsrc : ∀ s : ℕ, 1 ≤ s → ∀ δ : ℝ, 0 < δ →
      ∃ (A : Source) (κ : ℝ), 0 < κ ∧
        (∀ M : ℕ, 0 < M → Sieve.InverseOn (s + 1) M δ κ (fun u => u ∈ A.tests)) ∧
        SourceBounds s A ∧ ∃ q : ℝ, 0 ≤ q ∧ NativeSource s q A)
    (hi : ∀ s : ℕ, 1 ≤ s → ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 2 ≤ p → ∀ M : ℕ, 0 < M →
      Sieve.InverseOn (s + 1) M (exp (-p)) (exp (-((p + C) ^ C))) (NativeWord s ((p + C) ^ C))) :
    ShiftChowla := by
  have hI : InverseFamily NativeWord := ⟨fun _ _ _ h => h.bound, hi⟩
  refine Wave.shifted Prefix.ordinary_recovery ?_
  intro j hj δ hδ
  obtain _|s := j
  · omega
  have hs : 1 ≤ s := by omega
  obtain ⟨A, κ, hκ, hinv, hA, q, hq, hN⟩ := hsrc s hs δ hδ
  obtain ⟨hsmall, _⟩ := lifts_of_native_source hN (comparisons hc s q hq)
  have haux := small_approx hs hA hI hsmall
  have hdec := Paper.Pigeonhole.marked (h.plain_decay hs hA) hA.gram haux
  exact ⟨κ, A, hκ, (eventually_gt_atTop 0).mono hinv, hdec⟩

end Chowla

end

namespace Chowla

theorem LocalUniformity.shiftChowla (h : LocalUniformity) :
    ShiftChowla :=
  h.shift_of_native LocalLift.comparison Direct.exists_source Direct.exists_native_inverse

theorem shiftChowla_iff_localUniformity :
    ShiftChowla ↔ LocalUniformity :=
  ⟨ShiftChowla.localUniformity, LocalUniformity.shiftChowla⟩

theorem localUniformity_iff_integerAffineChowla :
    LocalUniformity ↔ IntegerAffineChowla :=
  shiftChowla_iff_localUniformity.symm.trans shiftChowla_iff_integerAffineChowla

theorem localUniformity_iff_paperMain :
    LocalUniformity ↔ Paper.Main :=
  shiftChowla_iff_localUniformity.symm.trans shiftChowla_iff_paperMain

end Chowla
