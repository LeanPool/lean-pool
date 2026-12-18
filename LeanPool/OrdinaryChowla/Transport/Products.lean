/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.SmoothAffine
public import LeanPool.OrdinaryChowla.Transport.Descent
public import LeanPool.OrdinaryChowla.Transport.Growth
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.RankPolynomialFactorization
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.ScaledPolynomialDualBounds

/-! # Effective BCH bounds for the two kinds of factors -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct

namespace Chowla.Transport

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s D q : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {a r : Orbit F.realification} {N : ℝ}

/-- Take polynomial coordinates of the orbit in the realified filtration. -/
abbrev wrap (F : NilpotentLieFiltration L s) :=
  F.realification.polynomialOrbitCoordinates (fun _ : Unit => 1)

lemma wrapped_slow (hN : 0 < N) :
    Slow F e N D a ↔
      F.PolynomialSlowBound e (fun _ : Unit => 1) (fun _ => N) D (wrap F a) :=
  slow_iff hN

lemma wrapped_grid :
    Gridded F e q r ↔
      F.PolynomialRationalGrid e (fun _ : Unit => 1) q (wrap F r) := by
  rw [NilpotentLieFiltration.PolynomialRationalGrid, grid_iff]
  exact ⟨fun h z => h z.1 z.2, fun h α i => h (α, i)⟩

lemma Gridded.multiple {m : ℕ} (h : Gridded F e q r) (hq : 0 < q) (hm : q ∣ m) :
    Gridded F e m r :=
  wrapped_grid.mpr (F.polynomialRationalGrid_of_dvd e _ hq hm _ (wrapped_grid.mp h))

theorem operations_exist (s : ℕ) :
    ∃ C K : ℕ, ∀ {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι]
      (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ),
      (∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) →
      ∀ H : ℕ, 1 ≤ H → (∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H) →
        Operations F e (productCap C K (Fintype.card ι) H) := by
  obtain ⟨C, _, hC⟩ := NilpotentLieFiltration.exists_polynomial_slow_product_bound s 1 2
  obtain ⟨K, _, hK⟩ := NilpotentLieFiltration.exists_polynomial_rational_product_bound s 2
  refine ⟨C, K, ?_⟩
  intro L ι _ _ _ F e ω he H hH hb
  refine ⟨fun X => le_max_left _ _, ?_, ?_⟩
  swap
  · intro N D P p x y hN hP hp b h
    exact h.progression hN hP hp b
  intro N D a r x y hN h₁ h₂
  let w := fun _ : Unit => (1 : ℕ)
  let p := parameter (Fintype.card ι) H D
  obtain ⟨hp, hd, hh, hd₂, hd₁⟩ := parameter_bounds (Fintype.card ι) H D
  have hp' : 0 ≤ p := zero_le_one.trans hp
  have hu : (Fintype.card Unit : ℝ) ≤ p := by simpa using hp
  have hw : ∀ i, 0 < w i := fun _ => Nat.zero_lt_one
  obtain ⟨ha, q, hq, hqd, hr⟩ := h₁
  obtain ⟨hx, l, hl, hld, hy⟩ := h₂
  constructor
  · have hbound {g : Orbit F.realification} (hs : Slow F e N D g) :
        F.PolynomialSlowBound e w (fun _ => N) (Real.exp ((p + 2) ^ 1)) (wrap F g) :=
      F.polynomialSlowBound_mono e w (fun _ => N) (fun _ => hN)
        (hd₁.trans (Real.exp_le_exp.mpr (show p ≤ (p + 2) ^ 1 by rw [pow_one]; linarith)))
        _ ((wrapped_slow hN).mp hs)
    have h := hC F e ω he w hw H p hH hp' hd hu hh hb (fun _ => N) (fun _ => hN)
      [wrap F a, wrap F x] le_rfl (by
        intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact hbound ha
        · exact hbound hx)
    simp only [List.prod_cons, List.prod_nil, mul_one, ← map_mul] at h
    apply (wrapped_slow hN).mpr
    apply F.polynomialSlowBound_mono e w (fun _ => N) (fun _ => hN) _ _ h
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr
      ((le_max_left _ _).trans (le_max_right _ _)))
  · have hql : ((q * l : ℕ) : ℝ) ≤ Real.exp p := by
      apply le_trans _ hd₂
      exact_mod_cast (show q * l ≤ D ^ 2 by rw [sq]; exact Nat.mul_le_mul hqd hld)
    obtain ⟨m, hm, hmp, _, hmul⟩ := hK F e ω he w hw H p hH hp' hd hu hh hb (q * l)
      (Nat.mul_pos hq hl) hql
    have h := hmul [wrap F y, wrap F r] le_rfl (by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact wrapped_grid.mp (hy.multiple hl (dvd_mul_left _ _))
      · exact wrapped_grid.mp (hr.multiple hq (dvd_mul_right _ _)))
    simp only [List.prod_cons, List.prod_nil, mul_one, ← map_mul] at h
    refine ⟨m, hm, ?_, wrapped_grid.mpr h⟩
    exact (Nat.cast_le.mp (hmp.trans (Nat.le_ceil _))).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end Chowla.Transport
