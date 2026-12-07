/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CappedGapDecoder
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteLimitUtilities

/-!
# Joint law of capped gaps and selected-start codes

The finite empirical joint law packages the return-time alphabet and its
binary selected-start code.  This is the finite coding step in Kamae (1973),
statement (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

noncomputable section

/-- The empirical joint law of capped return-time blocks and binary code
words, from Kamae (1973), statement (4.9), pp. 142–147. -/
noncomputable def gapCodeJointLaw
    (τ : ℕ → ℕ) (L N m R : ℕ) :
    ((Fin m → Fin (L + 1)) × (Fin R → Bool)) → ℝ :=
  empiricalAtom
    (fun j => (cappedGapBlock τ L j m, selectedStartWord τ j R)) N

/-- Nonnegativity of the joint empirical law, as used in Kamae (1973),
statement (4.9). -/
theorem gapCodeJointLaw_nonneg
    (τ : ℕ → ℕ) (L N m R : ℕ)
    (z : (Fin m → Fin (L + 1)) × (Fin R → Bool)) :
    0 ≤ gapCodeJointLaw τ L N m R z := by
  exact empiricalAtom_nonneg _ _ _

/-- Normalization of the finite joint empirical law, as used in Kamae
(1973), statement (4.9). -/
theorem gapCodeJointLaw_sum_eq_one
    (τ : ℕ → ℕ) (L m R : ℕ) {N : ℕ} (hN : 0 < N) :
    ∑ z, gapCodeJointLaw τ L N m R z = 1 := by
  classical
  exact empiricalAtom_sum_eq_one _ hN

/-- The first joint marginal is the empirical law of capped gap blocks,
as required in Kamae (1973), statement (4.9). -/
theorem gapCodeJointLaw_fst
    (τ : ℕ → ℕ) (L N m R : ℕ) :
    finiteFstMarginal (gapCodeJointLaw τ L N m R) =
      empiricalLaw (cappedGap τ L) N m := by
  classical
  rw [gapCodeJointLaw,
    finiteFstMarginal_empiricalAtom_pair
      (fun j => cappedGapBlock τ L j m)
      (fun j => selectedStartWord τ j R) N]
  funext v
  rw [empiricalAtom_eq_empiricalLaw]
  unfold empiricalLaw
  change
    (wordCount (fun j => cappedGapBlock τ L j m) [v] N : ℝ) / (N : ℝ) =
      (wordCount (cappedGap τ L) (List.ofFn v) N : ℝ) / (N : ℝ)
  congr 1
  unfold wordCount
  rw [Nat.cast_inj]
  apply congrArg (fun p : ℕ → Bool => (List.range N).countP p)
  funext j
  simp only [List.length_cons, List.length_nil, zero_add, prefixList_succ, add_zero, prefix_zero,
    List.cons.injEq, and_true, List.length_ofFn, decide_eq_decide]
  change cappedGapBlock τ L j m = v ↔ List.ofFn (cappedGapBlock τ L j m) = List.ofFn v
  exact List.ofFn_inj.symm

/-- The second marginal is the selected-start binary code law,
as used in Kamae (1973), statement (4.9). -/
theorem gapCodeJointLaw_snd
    (τ : ℕ → ℕ) (L N m R : ℕ) :
    finiteSndMarginal (gapCodeJointLaw τ L N m R) =
      selectedStartLaw τ N R := by
  classical
  exact
    finiteSndMarginal_empiricalAtom_pair
      (fun j => cappedGapBlock τ L j m)
      (fun j => selectedStartWord τ j R) N

/-- A positive joint atom supported on a good code is necessarily its
deterministic decoding, as in Kamae (1973), statement (4.9). -/
theorem gapCodeJointLaw_good_decode
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (L N m R : ℕ) (v : Fin m → Fin (L + 1))
    (u : Fin R → Bool)
    (hgood : spanBadCode m R u = false)
    (hpos : 0 < gapCodeJointLaw τ L N m R (v, u)) :
    v = decodeCappedGapBlock L m R u := by
  classical
  have hN : N ≠ 0 := by
    intro hzero
    subst N
    simp [gapCodeJointLaw, empiricalAtom, wordCount] at hpos
  have hcount :
      0 < wordCount
        (fun j => (cappedGapBlock τ L j m, selectedStartWord τ j R))
        [(v, u)] N := by
    by_contra hnot
    have hz : wordCount
        (fun j => (cappedGapBlock τ L j m, selectedStartWord τ j R))
        [(v, u)] N = 0 := Nat.eq_zero_of_not_pos hnot
    simp [gapCodeJointLaw, empiricalAtom, hz] at hpos
  have hex :
      ∃ j ∈ List.range N,
        (cappedGapBlock τ L j m, selectedStartWord τ j R) = (v, u) := by
    unfold wordCount at hcount
    rcases List.countP_pos_iff.mp hcount with ⟨j, hj, hmatch⟩
    refine ⟨j, hj, ?_⟩
    simpa [prefixList] using hmatch
  rcases hex with ⟨j, _, hj⟩
  have hv : cappedGapBlock τ L j m = v := congrArg Prod.fst hj
  have hu : selectedStartWord τ j R = u := congrArg Prod.snd hj
  calc
    v = cappedGapBlock τ L j m := hv.symm
    _ = decodeCappedGapBlock L m R (selectedStartWord τ j R) :=
      (decodeCappedGapBlock_selectedStartWord τ hτ L j m R
        (by simpa [hu] using hgood)).symm
    _ = decodeCappedGapBlock L m R u := by rw [hu]

end

end Agafonov.Kamae1973
