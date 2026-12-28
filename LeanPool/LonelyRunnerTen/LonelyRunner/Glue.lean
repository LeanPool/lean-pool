/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Linarith
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Data.Nat.Cast.Field

/-!
# T1  Glue theorem

`glue` : if every primitive counterexample `v` satisfies `log ∏v < B`, `D ∣ ∏v` and `q ∣ ∏v` for all
`q ∈ P` (a finite set of primes not dividing `D`), and `B ≤ log D + Σ_{q ∈ P} log q`, then there is
no primitive counterexample.

`exists_primitive_counterexample` : a counterexample divided by its gcd is a primitive
counterexample.

`lrc_of_no_primitive_counterexample`, `lrc_of_glue` : hence `LRC K`.

As the brief says, (H_K) is not needed for this step; it enters only through the three hypotheses
`hprod`, `hD`, `hq`, which are the outputs of arrows (1)–(3).
-/

@[expose] public section

namespace LonelyRunner

/-- **Glue theorem (T1).** -/
theorem glue (K : ℕ) (B : ℝ) (D : ℕ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ ¬ q ∣ D)
    (hprod : ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v →
      Real.log (∏ i, (v i : ℝ)) < B)
    (hD : ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v → D ∣ ∏ i, v i)
    (hq : ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P, q ∣ ∏ i, v i)
    (hnum : B ≤ Real.log (D : ℝ) + ∑ q ∈ P, Real.log (q : ℝ)) :
    ∀ v : Fin K → ℕ, IsCounterexample v → ¬ IsPrimitive v := by
  intro v hv hprim
  have hNpos : 0 < ∏ i, v i := Finset.prod_pos (fun i _ => hv.1 i)
  have hDdvd : D ∣ ∏ i, v i := hD v hv hprim
  have hD0 : D ≠ 0 := by
    intro h
    rw [h] at hDdvd
    exact hNpos.ne' (Nat.eq_zero_of_zero_dvd hDdvd)
  -- the squarefree part: the product of the primes of `P` divides `∏ v`
  have hPdvd : (∏ q ∈ P, q) ∣ ∏ i, v i :=
    Finset.prod_primes_dvd _ (fun q hq' => (hP q hq').1.prime)
      (fun q hq' => hq v hv hprim q hq')
  -- `D` is coprime to that product
  have hcop : Nat.Coprime D (∏ q ∈ P, q) := by
    refine Finset.prod_induction (fun q => q) (Nat.Coprime D) ?_ ?_ ?_
    · intro a b ha hb
      exact Nat.Coprime.mul_right ha hb
    · exact Nat.coprime_one_right D
    · intro q hq'
      exact ((Nat.Prime.coprime_iff_not_dvd (hP q hq').1).mpr (hP q hq').2).symm
  have hle : D * ∏ q ∈ P, q ≤ ∏ i, v i :=
    Nat.le_of_dvd hNpos (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hDdvd hPdvd)
  -- pass to logarithms
  have hPne : ∀ q ∈ P, (q : ℝ) ≠ 0 := fun q hq' => by
    exact_mod_cast (hP q hq').1.pos.ne'
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hD0
  have hlog : Real.log (D : ℝ) + ∑ q ∈ P, Real.log (q : ℝ)
      = Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ) := by
    push_cast
    rw [Real.log_mul hDne (Finset.prod_ne_zero_iff.mpr hPne), Real.log_prod]
    exact hPne
  have hposL : (0 : ℝ) < ((D * ∏ q ∈ P, q : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero hD0)
      (Finset.prod_pos (fun q hq' => (hP q hq').1.pos))
  have hleR : ((D * ∏ q ∈ P, q : ℕ) : ℝ) ≤ ((∏ i, v i : ℕ) : ℝ) := by
    exact_mod_cast hle
  have hmono : Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ) ≤ Real.log ((∏ i, v i : ℕ) : ℝ) :=
    Real.log_le_log hposL hleR
  have hcast : ((∏ i, v i : ℕ) : ℝ) = ∏ i, (v i : ℝ) := Nat.cast_prod _ _
  rw [hcast] at hmono
  have hlt := hprod v hv hprim
  linarith

/-- A counterexample divided by the gcd of its coordinates is a primitive counterexample. -/
theorem exists_primitive_counterexample {K : ℕ} (v : Fin K → ℕ) (hv : IsCounterexample v) :
    ∃ v' : Fin K → ℕ, IsCounterexample v' ∧ IsPrimitive v' := by
  obtain ⟨g, hg⟩ : ∃ g, g = Finset.univ.gcd v := ⟨_, rfl⟩
  have hgdvd : ∀ i, g ∣ v i := fun i => by
    rw [hg]; exact Finset.gcd_dvd (Finset.mem_univ i)
  have hg0 : g ≠ 0 := by
    intro h0
    apply hv.2
    refine ⟨0, fun i => ?_⟩
    have h := hgdvd i
    rw [h0] at h
    exact absurd (Nat.eq_zero_of_zero_dvd h) (hv.1 i).ne'
  have hgpos : 0 < g := Nat.pos_of_ne_zero hg0
  refine ⟨fun i => v i / g,
    ⟨fun i => Nat.div_pos (Nat.le_of_dvd (hv.1 i) (hgdvd i)) hgpos, ?_⟩, ?_⟩
  · -- the LR property is invariant under scaling
    rintro ⟨t, ht⟩
    apply hv.2
    refine ⟨t / g, fun i => ?_⟩
    have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hg0
    have e : t / (g : ℝ) * (v i : ℝ) = t * ((v i / g : ℕ) : ℝ) := by
      rw [Nat.cast_div (hgdvd i) hgr]
      ring
    rw [e]
    exact ht i
  · -- primitivity
    intro n hn
    have hdiv : n * g ∣ Finset.univ.gcd v := by
      apply Finset.dvd_gcd
      intro i _
      have h1 : n * g ∣ (v i / g) * g := Nat.mul_dvd_mul (hn i) (dvd_refl g)
      rwa [Nat.div_mul_cancel (hgdvd i)] at h1
    rw [← hg] at hdiv
    have h1 : n * g ≤ 1 * g := by
      rw [one_mul]; exact Nat.le_of_dvd hgpos hdiv
    have h2 : n ≤ 1 := Nat.le_of_mul_le_mul_right h1 hgpos
    have h3 : n ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hdiv
      exact hg0 (Nat.eq_zero_of_zero_dvd hdiv)
    omega

/-- If there is no primitive counterexample of length `K`, then `LRC K` holds. -/
theorem lrc_of_no_primitive_counterexample (K : ℕ)
    (h : ∀ v : Fin K → ℕ, IsCounterexample v → ¬ IsPrimitive v) : LRC K := by
  intro s hs hpos
  by_contra hcon
  have hmem : ∀ i, s.orderEmbOfFin hs i ∈ s := fun i => Finset.orderEmbOfFin_mem s hs i
  have hcex : IsCounterexample (fun i => s.orderEmbOfFin hs i) := by
    refine ⟨fun i => hpos _ (hmem i), fun hLR => hcon ?_⟩
    obtain ⟨t, ht⟩ := hLR
    refine ⟨t, fun a ha => ?_⟩
    have hrange : a ∈ Set.range (s.orderEmbOfFin hs) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr ha
    obtain ⟨i, rfl⟩ := hrange
    exact ht i
  obtain ⟨v', hv', hprim⟩ := exists_primitive_counterexample _ hcex
  exact h v' hv' hprim

/-- Glue theorem, final form: the four arrows of §1 give `LRC K`. -/
theorem lrc_of_glue (K : ℕ) (B : ℝ) (D : ℕ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ ¬ q ∣ D)
    (hprod : ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v →
      Real.log (∏ i, (v i : ℝ)) < B)
    (hD : ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v → D ∣ ∏ i, v i)
    (hq : ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P, q ∣ ∏ i, v i)
    (hnum : B ≤ Real.log (D : ℝ) + ∑ q ∈ P, Real.log (q : ℝ)) :
    LRC K :=
  lrc_of_no_primitive_counterexample K (glue K B D P hP hprod hD hq hnum)

end LonelyRunner
