/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.Budget

/-! # The complete quotient descent with explicit budgets

The only operations used after projecting and lifting are multiplication
of two trajectories, inversion and integral affine reparametrization. -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Sieve Chowla.Law

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {H D E P T W p : ℕ} {N : ℝ} {mul : ℕ → ℕ}

/-- Quantitative closure at one fixed degree. -/
structure Operations (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)
    (mul : ℕ → ℕ) : Prop where
  extensive : ∀ X, X ≤ mul X
  prod : ∀ {N : ℝ} {D : ℕ} {a r x y : Orbit F.realification}, 0 < N →
    Quality F e N D a r → Quality F e N D x y → Quality F e N (mul D) (a * x) (y * r)
  affine : ∀ {N : ℝ} {D P p : ℕ} {x y : Orbit F.realification},
    1 ≤ N → 0 < P → p ∈ primes P → ∀ b : Fin p, Quality F e (P * N) D x y →
    Quality F e N (affineCost s D) (progression F.realification p b x)
      (progression F.realification p b y)

variable {a r x y : Orbit F.realification}

lemma Quality.inv (h : Quality F e N D a r) : Quality F e N D a⁻¹ r⁻¹ := by
  obtain ⟨ha, q, hq, hd, hr⟩ := h
  exact ⟨ha.inv, q, hq, hd, hr.inv⟩

lemma Operations.undo (h : Operations F e mul) (hN : 1 ≤ N) (hP : 0 < P)
    (hp : p ∈ primes P) (b : Fin p)
    (ha : Quality F e N D a r) (hx : Quality F e (P * N) E x y) :
    Quality F e N (mul (max D (affineCost s E))) ((progression F.realification p b x)⁻¹ * a)
      (r * (progression F.realification p b y)⁻¹) :=
  h.prod (zero_lt_one.trans_le hN)
    ((h.affine hN hP hp b hx).inv.mono (le_max_right _ _)) (ha.mono (le_max_left _ _))

variable [Fintype ι]

theorem Target.descent (A : Target F) (hs : 1 ≤ s) (hH : 1 ≤ H)
    (hF : ∀ j, Spanned e H (F.layer j)) (hA : ∀ j, Spanned e H (A.space j))
    (h : Operations F e mul) (hr : ∀ j : ℕ, 0 < j → j ≤ s → Recurs j P T W)
    (hN : 1 ≤ N) (hw : W < P)
    (hsmall : ((2 : ℝ) ^ s + 1) * W * (commonCost s (Fintype.card ι) H mul D : ℝ) ^ 2 < N) :
    Controlled (progression F.realification) A.real.group
      (Quality F e N D)
      (Quality F e (P * N) (globalCost s (Fintype.card ι) H mul D))
      (Quality F e N (residualCost s (Fintype.card ι) H mul D)) P T
      (testCost s (Fintype.card ι) H mul D) (listCost s (Fintype.card ι) H mul D) := by
  let d := Fintype.card ι
  let M := commonCost s d H mul D
  let C := localCost s d H mul D
  let locs n := Quality F e N (C n)
  let piece n := Quality F e (P * N) (pieceCap d H (C (n + 1)))
  let outer n := Quality F e (P * N) ((combine d H M mul)^[n] 1)
  have hP := Nat.zero_lt_of_lt hw
  have hPN : 0 < (P : ℝ) * N := mul_pos (Nat.cast_pos.mpr hP) (zero_lt_one.trans_le hN)
  have hM (n) : projectionCap d H (C n) ≤ M := projectionCap_mono d H
    (localCost_mono h.extensive n)
  have hstep (t k : ℕ) (ht : 1 ≤ t) (_ : t ≤ s) (hk : k ≤ s) :
      Step (progression F.realification) A.real.group (A.real.flag t (k + 1)) (A.real.flag t k)
        (locs (remaining s t k + 1)) (locs (remaining s t k))
        (piece (remaining s t k)) P T (d * M) (stepCost d M) := by
    let n := remaining s t k
    have hn : n < length s := (remaining_lt ht hk).resolve_right (by omega)
    have hf : ((2 : ℝ) ^ s + 1) * W * (projectionCap d H (C (n + 1)) : ℝ) ^ 2 < N :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (hM (n + 1))) _) (by positivity)) hsmall
    refine Step.mono (A.step hs t k hk hH hF hA hr hN hw hf le_rfl ?_)
      (Nat.mul_le_mul_left _ (hM (n + 1))) (stepCost_mono d (hM (n + 1)))
    intro p hp b a r x y ha hx
    have he : C n = advance s d H mul (C (n + 1)) := localCost_succ mul hn
    change Quality F e N (C n) _ _
    rw [he]
    exact h.undo hN hP hp b ha hx
  have hbase : outer 0 1 1 := quality_one F e _ le_rfl
  have hprod (n : ℕ) (_ : n < length s) (a r a' r' : Orbit F.realification)
      (ha : piece n a r) (ha' : outer n a' r') : outer (n + 1) (a * a') (r' * r) := by
    unfold outer
    rw [Function.iterate_succ_apply']
    exact h.prod hPN (ha.mono ((coordCap_mono _ _ (hM (n + 1))).trans (le_max_left _ _)))
      (ha'.mono (le_max_right _ _))
  have hf := A.real.chain hs hstep hbase hprod
  have he : locs (length s) = Quality F e N D := by
    simp [locs, C, localCost]
  rw [he] at hf
  apply hf.controlled
  intro p hp b a r x y ha hx
  obtain ⟨hl, ht⟩ := h.undo hN hP hp b ha hx
  exact ⟨by simpa only [residualCost, globalCost, M, d, mul_inv_rev, inv_inv] using hl.inv, ht⟩

end Chowla.Transport
