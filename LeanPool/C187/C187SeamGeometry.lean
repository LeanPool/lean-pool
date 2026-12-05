/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187StarPathTiling
public import LeanPool.C187.C187AdditiveNodalCount
import Mathlib.Order.Filter.Finite

/-! Exact longitudinal normal segments at a finite double seam. -/

@[expose] public section

open Filter Set Function
open scoped Topology

namespace C187.PassB

theorem adjacent_positions_ne {n : ℕ} (i : Fin n) : i.castSucc ≠ i.succ := by
  intro he
  have h := congrArg Fin.val he
  change i.val = i.val + 1 at h
  omega

/-- Unit longitudinal splitting with fixed pair midpoint. -/
noncomputable def adjacentNormal {n : ℕ} (i : Fin n) (a : Fin (n + 1)) : ℝ :=
  if a = i.castSucc then -1 else if a = i.succ then 1 else 0

@[simp] theorem adjacentNormal_left {n : ℕ} (i : Fin n) :
    adjacentNormal i i.castSucc = -1 := by simp [adjacentNormal]

@[simp] theorem adjacentNormal_right {n : ℕ} (i : Fin n) :
    adjacentNormal i i.succ = 1 := by simp [adjacentNormal, Ne.symm (adjacent_positions_ne i)]

/-- Weak order with exactly one double value at the selected adjacent labels. -/
def IsSingleTie {n : ℕ} (i : Fin n) (a : Fin (n + 1) → ℝ) : Prop :=
  a i.castSucc = a i.succ ∧ ∀ p q, p < q →
    (p, q) ≠ (i.castSucc, i.succ) → a p < a q

/-- A positive longitudinal splitting is strictly ordered for all sufficiently small sizes. -/
theorem IsSingleTie.eventually_strictMono {n : ℕ} {i : Fin n} {a : Fin (n + 1) → ℝ}
    (ha : IsSingleTie i a) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t →
      StrictMono (fun p => a p + t * adjacentNormal i p) := by
  have hother : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p q, p < q →
      (p, q) ≠ (i.castSucc, i.succ) → a p + t * adjacentNormal i p < a q + t * adjacentNormal i
          q := by
    apply eventually_all.mpr
    intro p
    apply eventually_all.mpr
    intro q
    by_cases hpq : p < q ∧ (p, q) ≠ (i.castSucc, i.succ)
    · have h₁ : Continuous (fun t : ℝ => a p + t * adjacentNormal i p) := by fun_prop
      have h₂ : Continuous (fun t : ℝ => a q + t * adjacentNormal i q) := by fun_prop
      have h : a p + (0 : ℝ) * adjacentNormal i p < a q + (0 : ℝ) * adjacentNormal i q := by
        simpa using ha.2 p q hpq.1 hpq.2
      filter_upwards [(isOpen_lt h₁ h₂).mem_nhds h] with t ht _ _
      exact ht
    · exact Eventually.of_forall fun _ hlt hne => (hpq ⟨hlt, hne⟩).elim
  filter_upwards [hother] with t ht hpos p q hpq
  by_cases hs : (p, q) = (i.castSucc, i.succ)
  · injection hs with hp hq
    subst p
    subst q
    simp only [adjacentNormal_left, adjacentNormal_right, ha.1]
    linarith
  · exact ht p q hpq hs

theorem IsSingleTie.monotone {n : ℕ} {i : Fin n} {a : Fin (n + 1) → ℝ} (ha : IsSingleTie i a) :
    Monotone a := by
  intro p q hpq
  rcases eq_or_lt_of_le hpq with rfl | hpq
  · rfl
  by_cases hs : (p, q) = (i.castSucc, i.succ)
  · injection hs with hp hq
    subst p
    subst q
    exact ha.1.le
  · exact (ha.2 p q hpq hs).le

private theorem IsSingleTie.swap_shift {n : ℕ} {i : Fin n} {a : Fin (n + 1) → ℝ}
    (ha : IsSingleTie i a) (t : ℝ) (p : Fin (n + 1)) :
    a ((adjacentSwap i).symm p) + t * adjacentNormal i ((adjacentSwap i).symm p) =
      a p + (-t) * adjacentNormal i p := by
  change a ((Equiv.swap i.castSucc i.succ).symm p) +
    t * adjacentNormal i ((Equiv.swap i.castSucc i.succ).symm p) = _
  rw [Equiv.symm_swap]
  by_cases hp : p = i.castSucc
  · subst p
    simp [ha.1]
  by_cases hq : p = i.succ
  · subst p
    simp [ha.1]
  · rw [Equiv.swap_apply_of_ne_of_ne hp hq]
    simp [adjacentNormal, hp, hq]

/-- Vary the two chosen longitudinal gaps along one diagonal while retaining
all transverse coordinates, all other longitudinal positions, and both midpoints. -/
noncomputable def seamDiagonal {n m : ℕ} (x : Configuration (n + 1) (m + 1))
    (i : Fin n) (j : Fin m) (t : ℝ) : Configuration (n + 1) (m + 1) :=
  x + t • WithLp.toLp 2 (fun p : Fin ((n + 1) + (m + 1)) × Fin 2 =>
    if p.2 = 0 then Sum.elim (adjacentNormal i) (adjacentNormal j) (finSumFinEquiv.symm p.1) else 0)

theorem continuous_seamDiagonal {n m : ℕ} (x : Configuration (n + 1) (m + 1))
    (i : Fin n) (j : Fin m) : Continuous (seamDiagonal x i j) := by
  unfold seamDiagonal
  fun_prop

@[simp] theorem seamDiagonal_zero {n m : ℕ} (x : Configuration (n + 1) (m + 1))
    (i : Fin n) (j : Fin m) : seamDiagonal x i j 0 = x := by simp [seamDiagonal]

@[simp] theorem longitudinalFirst_seamDiagonal {n m : ℕ} (x : Configuration (n + 1) (m + 1))
    (i : Fin n) (j : Fin m) (t : ℝ) (a : Fin (n + 1)) :
    longitudinalFirst (seamDiagonal x i j t) a = longitudinalFirst x a + t * adjacentNormal i
        a := by
  simp [longitudinalFirst, trapAxis, seamDiagonal, PiLp.add_apply, PiLp.smul_apply]

@[simp] theorem longitudinalSecond_seamDiagonal {n m : ℕ} (x : Configuration (n + 1) (m + 1))
    (i : Fin n) (j : Fin m) (t : ℝ) (a : Fin (m + 1)) :
    longitudinalSecond (seamDiagonal x i j t) a = longitudinalSecond x a + t * adjacentNormal j
        a := by
  simp [longitudinalSecond, trapAxis, seamDiagonal, PiLp.add_apply, PiLp.smul_apply]

private theorem longitudinalFirst_relabel_physical {N M : ℕ} (p : SpeciesPermutations N M)
    (x : Configuration N M) (i : Fin N) :
    longitudinalFirst (relabel p x) i = longitudinalFirst x (p.1.symm i) := by
  have hh : (particleRelabel p).symm (Fin.castAdd M i) = Fin.castAdd M (p.1.symm i) := by
    apply (particleRelabel p).injective
    simp [particleRelabel, Equiv.Perm.sumCongrHom_apply]
  simp [longitudinalFirst, trapAxis, relabel, hh]

private theorem longitudinalSecond_relabel_physical {N M : ℕ} (p : SpeciesPermutations N M)
    (x : Configuration N M) (i : Fin M) :
    longitudinalSecond (relabel p x) i = longitudinalSecond x (p.2.symm i) := by
  have hh : (particleRelabel p).symm (Fin.natAdd N i) = Fin.natAdd N (p.2.symm i) := by
    apply (particleRelabel p).injective
    simp [particleRelabel, Equiv.Perm.sumCongrHom_apply]
  simp [longitudinalSecond, trapAxis, relabel, hh]

/-- The two ends of a sufficiently short diagonal belong to the two prescribed
even-related strict ordering chambers of the full labeled configuration. -/
theorem eventually_seamDiagonal_mem_wedges {n m : ℕ} {x : Configuration (n + 1) (m + 1)}
    {i : Fin n} {j : Fin m}
    (hx : IsSingleTie i (longitudinalFirst x)) (hy : IsSingleTie j (longitudinalSecond x)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t →
      seamDiagonal x i j t ∈ longitudinalWedge (1 : SpeciesPermutations (n + 1) (m + 1)) ∧
      seamDiagonal x i j (-t) ∈ longitudinalWedge (adjacentSwap i, adjacentSwap j) := by
  filter_upwards [hx.eventually_strictMono, hy.eventually_strictMono] with t hx' hy' ht
  have h₁ := hx' ht
  have h₂ := hy' ht
  constructor
  · constructor
    · intro p q hpq
      simpa using h₁ hpq
    · intro p q hpq
      simpa using h₂ hpq
  · constructor
    · intro p q hpq
      simp only [Function.comp_apply, longitudinalFirst_seamDiagonal]
      have hp := hx.swap_shift t ((adjacentSwap i) p)
      have hq := hx.swap_shift t ((adjacentSwap i) q)
      simp only [Equiv.symm_apply_apply] at hp hq
      rw [← hp, ← hq]
      exact h₁ hpq
    · intro p q hpq
      simp only [Function.comp_apply, longitudinalSecond_seamDiagonal]
      have hp := hy.swap_shift t ((adjacentSwap j) p)
      have hq := hy.swap_shift t ((adjacentSwap j) q)
      simp only [Equiv.symm_apply_apply] at hp hq
      rw [← hp, ← hq]
      exact h₂ hpq


/-- The odd relabeling of one tied pair keeps both longitudinal orders.
At the tie, it flips the antisymmetric first-order response. -/
theorem seam_orientation_reversal {n m : ℕ} {x : Configuration (n + 1) (m + 1)}
    {i : Fin n} {j : Fin m} {b : Configuration (n + 1) (m + 1) → ℝ}
    (hx : IsSingleTie i (longitudinalFirst x)) (hy : IsSingleTie j (longitudinalSecond x))
    (hb : SeparatelyAntisymmetric b) :
    let y := relabel (adjacentSwap i, 1) x
    IsSingleTie i (longitudinalFirst y) ∧ IsSingleTie j (longitudinalSecond y) ∧ b y = -b x := by
  let p : SpeciesPermutations (n + 1) (m + 1) := (adjacentSwap i, 1)
  have h₁ : longitudinalFirst (relabel p x) = longitudinalFirst x := by
    funext a
    rw [longitudinalFirst_relabel_physical]
    simpa [p] using hx.swap_shift 0 a
  have h₂ : longitudinalSecond (relabel p x) = longitudinalSecond x := by
    funext a
    simp [longitudinalSecond_relabel_physical, p, Equiv.Perm.one_def]
  change IsSingleTie i (longitudinalFirst (relabel p x)) ∧
    IsSingleTie j (longitudinalSecond (relabel p x)) ∧ b (relabel p x) = -b x
  rw [h₁, h₂]
  refine ⟨hx, hy, ?_⟩
  rw [hb p x]
  simp [p, permutationSign, adjacentSwap, Equiv.Perm.sign_swap (adjacent_positions_ne i)]

end C187.PassB

end
