/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Theta.JointHarmonicUnique

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Theta correspondence of discrete series for real unitary dual pairs; joint harmonics
(known result; see Lib.DiscreteSeries.Theta.LocalThetaCorrespondence).

This file: Howe's argument: joint harmonic generates Fock space modulo other K-types. -/

@[expose] public section

namespace GRH

open MvPolynomial Submodule Int Fischer Fintype

private lemma centred_lt_or_lt {R C ι} [Fintype R] [Fintype C] {ε ε' l l'}
    {T : @FockDualPair R C ε ε' ι} (matched : IsMatch T l l') {a b : R} (order : l b ≤ l a) :
    (card C - card R : ℤ) < -T.centredParam l b ∨
      (card C - card R : ℤ) < T.centredParam l a := by
  have orderedCentres : T.centredParam l b ≤ T.centredParam l a := by simpa using order
  have negativeAbs := neg_le_abs (card R - card C : ℤ)
  obtain ⟨c, _, large⟩ | small := matched.left a
  · rcases int_unit_val_eq_one_or_neg_one (T.varSign (a, c)) with positive | negative
    · rw [positive, one_mul] at large
      exact .inr (by linarith)
    · rw [negative, neg_one_mul] at large
      exact .inl (by linarith)
  · exact .inr (by linarith [(abs_lt.1 small).1])

private lemma fockLaplacian_eq_zero_of_pderiv_eq_zero {R C ι} [Fintype C]
    {ε ε'} {T : @FockDualPair R C ε ε' ι} {Q : MvPolynomial ι ℂ} {a b : R}
    (differentSign : ε a ≠ ε b)
    (vanishes : (∀ c : C, T.varSign (b, c) = 1 → pderiv (T.varEquiv (b, c)) Q = 0) ∨
      ∀ c : C, T.varSign (a, c) = -1 → pderiv (T.varEquiv (a, c)) Q = 0) :
    T.fockLaplacian a b Q = 0 := by
  classical
  rw [FockDualPair.fockLaplacian, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  have signA : T.varSign (a, c) = -1 := (Finset.mem_filter.1 hc).2
  have signB : T.varSign (b, c) = 1 := by
    rw [← neg_neg (1 : ℤˣ), ← signA]
    simp [units_ne_iff_eq_neg.1 differentSign, pairSign]
  suffices pderiv (T.varEquiv (a, c)) (pderiv (T.varEquiv (b, c)) Q) = 0 by
    have signA' : T.σ * ε a * ε' c = -1 := signA
    have signB' : T.σ * ε b * ε' c = 1 := signB
    simpa [glOp, signA', signB', raiseOp, lowerOp]
  rcases vanishes with rowB | rowA
  · rw [rowB c signB, map_zero]
  · rw [_root_.GRH.pderiv_comm, rowA c signA, map_zero]

/-- Howe's count: let G be a space of polynomials stable under the column action, containing a
joint harmonic, the images of the row operators E_aa − Λ_a and compact lowerings, and 𝔤P for
each row K-highest P of weight outside Λ + `HCParam.rootCone`. Then G is everything. -/
lemma IsJointHarmonic.howe_argument {R C ι} [Fintype R] [Fintype C] {ε ε' l l' y}
    {T : @FockDualPair R C ε ε' ι} (hΦ : IsJointHarmonic T l l' y) G (hG : ∀ X,
  G ∈ (T.swap.oscRows X).invtSubmodule) (h0 : y ∈ G) (hc : ∀ {ν} P X, l.IsKHighest T.oscRows ν P →
  ν - l.lowestKType ∉ l.rootCone → T.oscRows X P ∈ G) (K : ∀ a b {P}, ε a = ε b → l b < l a →
  T.oscRows.E b a P ∈ G) (L : ∀ a {P}, T.oscRows.E a a P - (l.lowestKType a : ℂ)
  • P ∈ G) : G = ⊤ := by
  classical
  let : Fintype ι := Fintype.ofEquiv (R × C) T.varEquiv
  suffices degreeBound : ∀ j : ℤ, polyDegreeLE (ι := ι) j ≤ G by
    exact eq_top_iff'.2 fun P ↦ degreeBound P.totalDegree fun d hd ↦ ofNat_le.2 (le_totalDegree hd)
  refine Int.strongRec (m := 0) (fun j hj ↦ ?_) fun j _ inductionHypothesis ↦ ?_
  · have empty : {d : ι →₀ ℕ | (d.degree : ℤ) ≤ j} = ∅ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      omega
    simp [polyDegreeLE, restrictSupport_eq_span, empty]
  by_contra missed
  have complementNonzero : perpInDegree j G ≠ ⊥ := by
    grind [left_eq_inf, inf_le_left, sup_orthogonal_inf_of_hasOrthogonalProjection, sup_bot_eq]
  obtain ⟨_, Q, orthogonal, nonzero, _, columnHighest⟩ :=
    l'.exists_highest_vector (ρ := T.swap.oscRows) (perpInDegree j G) complementNonzero
      fun _ _ equalSign ↦ mapsTo_perpInDegree equalSign (hG _)
  have rowWeight (a : R) : T.oscRows.E a a Q = (l.lowestKType a : ℂ) • Q := by
    have invariant : G ≤ G.comap (T.oscRows.E a a) :=
      fun _ h ↦ (G.sub_mem_iff_left (G.smul_mem _ h)).1 (L a)
    exact sub_eq_zero.1 (eq_zero_of_mem_perpInDegree
      (sub_mem (mapsTo_perpInDegree rfl invariant orthogonal) (smul_mem _ _ orthogonal)) (L a))
  have rowPrimitive : T.oscRows.IsCompactPrimitive l Q := fun a b equalSign increasing ↦
    eq_zero_of_mem_perpInDegree
      (mapsTo_perpInDegree equalSign (fun _ _ ↦ K a b equalSign increasing) orthogonal) mem_top
  have rowHighest : l.IsKHighest T.oscRows l.lowestKType Q := ⟨rowWeight, rowPrimitive⟩
  have columnHarmonic : T.swap.IsRowHarmonic Q := fun _ _ differentSign ↦
    fockLaplacian_eq_zero inductionHypothesis orthogonal differentSign rfl (hG _ ·)
  have oneSign (a : R) (s : ℤˣ) (large : card C - card R < ↑s * T.centredParam l a)
      (c : C) (opposite : T.varSign (a, c) = -s) :
      pderiv (T.varEquiv (a, c)) Q = 0 :=
    ((polarisation_eq_of_isCompactPrimitive hΦ.gap.injective rowPrimitive columnHarmonic a s).2
      (rowWeight a) (hΦ.sign_mul_lowestKType_sub_nonneg a s large)).2 c opposite
  have rowHarmonic : T.IsRowHarmonic Q := by
    refine fockLaplacian_eq_zero_of_isKHighest rowHighest fun a b differentSign highest ↦ ?_
    by_cases cone : l.lowestKType + Pi.single a 1 - Pi.single b 1 - l.lowestKType ∈ l.rootCone
    · have order : l b ≤ l a := by simpa [add_assoc] using cone (-l) (by simp)
      refine fockLaplacian_eq_zero_of_pderiv_eq_zero differentSign ?_
      rcases centred_lt_or_lt hΦ.toIsMatch order with small | large
      · exact .inl fun c hc ↦ oneSign b (-1) (by simpa using small) c (by simpa using hc)
      · exact .inr (oneSign a 1 (by simpa using large))
    · exact fockLaplacian_eq_zero inductionHypothesis orthogonal differentSign rfl
        fun _ ↦ hc _ _ highest cone
  obtain ⟨c, rfl⟩ : ∃ c : ℂ, Q = c • y := hΦ.unique
    ⟨nonzero, columnHighest, rowHarmonic, rowHighest,
        columnHarmonic⟩ hΦ.isJointHighest.isPreJointHarmonic
  exact nonzero (eq_zero_of_mem_perpInDegree orthogonal (G.smul_mem c h0))

end GRH
