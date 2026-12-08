/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.OrdinaryDimensionBound

/-!
# Dimension Baseline
-/

@[expose] public section

namespace Agafonov
open Filter Topology
open scoped BigOperators ENNReal
noncomputable section

theorem LetterDistribution.prob_lt_one_of_fullSupport {b : ℕ} (hb : 2 ≤ b)
    (α : LetterDistribution b) (hα : α.FullSupport) (a : Fin b) : α.prob a < 1 := by
  let : Nontrivial (Fin b) := Fin.nontrivial_iff_two_le.mpr hb
  obtain ⟨c, hc⟩ := exists_ne a
  have h := Finset.sum_lt_sum_of_subset (f := α.prob)
    (s := {a}) (t := Finset.univ) (Finset.subset_univ _) (Finset.mem_univ c)
    (by simpa using hc) (hα c) (fun j _ _ => α.nonneg j)
  simpa [α.sum_eq_one] using h

/-- A single rational betting law has every alpha-s payoff strictly above one. -/
theorem exists_rational_oneState_gale_growth {b : ℕ} (hb : 2 ≤ b)
    (α : LetterDistribution b) (hα : α.FullSupport) {s : ℝ} (hs : 1 < s) :
    ∃ (G : WeightedGambler α Unit) (ρ : ℝ), G.RationalWagers ∧ 1 < ρ ∧
      ∀ w, ρ ^ w.length ≤ G.galeValue s G.start w := by
  have hg (a : Fin b) : α.prob a ^ s < α.prob a :=
    Real.rpow_lt_self_of_lt_one (hα a) (α.prob_lt_one_of_fullSupport hb hα a) hs
  choose r hlo hhi using fun a => exists_rat_btwn (hg a)
  let S : ℝ := ∑ a, (r a : ℝ)
  have hr (a : Fin b) : 0 < (r a : ℝ) := (Real.rpow_pos_of_pos (hα a) s).trans (hlo a)
  have hS : 0 < S := Finset.sum_pos' (fun a _ => (hr a).le)
    ⟨⟨0, by omega⟩, Finset.mem_univ _, hr _⟩
  have hS1 : S ≤ 1 := by
    rw [← α.sum_eq_one]
    exact Finset.sum_le_sum (fun a _ => (hhi a).le)
  let G : WeightedGambler α Unit := {
    step := fun _ _ => ()
    start := ()
    factor := fun _ a => ((r a : ℝ) / S) / α.prob a
    factor_nonneg := fun _ a => (div_pos (div_pos (hr a) hS) (hα a)).le
    fair := fun _ => by
      have he (a : Fin b) : α.prob a * (((r a : ℝ) / S) / α.prob a) = (r a : ℝ) / S := by
        field_simp [ne_of_gt (hα a)]
      simp_rw [he]
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt hS) }
  have hrat : G.RationalWagers := by
    intro q a
    refine ⟨r a / ∑ c, r c, ?_⟩
    change ((r a / ∑ c, r c : ℚ) : ℝ) = α.prob a * (((r a : ℝ) / S) / α.prob a)
    push_cast
    dsimp [S]
    field_simp [ne_of_gt (hα a)]
  let f (a : Fin b) : ℝ := α.prob a ^ (1-s) * G.factor () a
  have hf (a : Fin b) : 1 < f a := by
    have hp : α.prob a ^ s < (r a : ℝ) / S :=
      (hlo a).trans_le ((le_div_iff₀ hS).mpr (mul_le_of_le_one_right (hr a).le hS1))
    have he : α.prob a ^ (1-s) / α.prob a = 1 / α.prob a ^ s := by
      conv_lhs => arg 2; rw [← Real.rpow_one (α.prob a)]
      rw [← Real.rpow_sub (hα a)]
      rw [show 1-s-1 = -s by ring, Real.rpow_neg (α.nonneg a), one_div]
    change 1 < α.prob a ^ (1-s) * (((r a : ℝ) / S) / α.prob a)
    calc
      1 < ((r a : ℝ) / S) / α.prob a ^ s := (one_lt_div (Real.rpow_pos_of_pos (hα a) s)).mpr hp
      _ = _ := by rw [div_eq_mul_inv]; rw [← one_div, ← he]; ring
  obtain ⟨a, _, hmin⟩ := Finset.exists_min_image Finset.univ f
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨G, f a, hrat, hf a, ?_⟩
  intro w
  have hv : ∀ q : Unit, f a ^ w.length ≤ G.galeValue s q w := by
    induction w with
    | nil => intro q; simp
    | cons c w ih =>
      intro q
      have he : G.galeValue s q (c :: w) = f c * G.galeValue s () w := by
        cases q
        simp only [WeightedGambler.galeValue, LetterDistribution.wordMass_cons,
          WeightedGambler.capital, Real.mul_rpow (α.nonneg c) (α.wordMass_nonneg w)]
        dsimp [f, G]
        ring
      rw [he, List.length_cons, pow_succ]
      simpa only [mul_comm] using mul_le_mul (ih ()) (hmin c (Finset.mem_univ _))
        (lt_trans zero_lt_one (hf a)).le (G.galeValue_nonneg s () w)
  exact hv _

/-- The same one-state gambler strongly succeeds on every input sequence. -/
theorem exists_rational_gale_strongSuccess_above_one {b : ℕ} (hb : 2 ≤ b)
    (α : LetterDistribution b) (hα : α.FullSupport) {s : ℝ} (hs : 1 < s) :
    ∃ G : WeightedGambler α Unit, G.RationalWagers ∧ ∀ x, G.GaleSucceedsStrongly s x := by
  obtain ⟨G, ρ, hrat, hρ, hw⟩ := exists_rational_oneState_gale_growth hb α hα hs
  refine ⟨G, hrat, fun x => ?_⟩
  apply tendsto_atTop_mono (f := fun n : ℕ => ρ ^ n)
  · intro n
    simpa [prefixList] using hw (prefixList x n)
  · exact tendsto_pow_atTop_atTop_of_one_lt hρ

theorem finiteStateStrongSuccessExponents_nonempty {b : ℕ} (hb : 2 ≤ b)
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b) :
    (finiteStateStrongSuccessExponents α x).Nonempty := by
  obtain ⟨G, hr, hg⟩ := exists_rational_gale_strongSuccess_above_one hb α hα (s := 2) (by norm_num)
  exact ⟨2, by norm_num, Unit, inferInstance, G, hr, hg x⟩

theorem finiteStateSuccessExponents_nonempty {b : ℕ} (hb : 2 ≤ b)
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b) :
    (finiteStateSuccessExponents α x).Nonempty := by
  obtain ⟨s, hs, Q, hQ, G, hr, hg⟩ := finiteStateStrongSuccessExponents_nonempty hb α hα x
  exact ⟨s, hs, Q, hQ, G, hr, hg.succeeds⟩

theorem finiteStateStrongDimension_le_one {b : ℕ} (hb : 2 ≤ b)
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b) :
    finiteStateStrongDimension α x ≤ 1 := by
  by_contra h
  obtain ⟨s, hs, hsd⟩ := exists_between (lt_of_not_ge h)
  obtain ⟨G, hr, hg⟩ := exists_rational_gale_strongSuccess_above_one hb α hα hs
  have hm : s ∈ finiteStateStrongSuccessExponents α x :=
    ⟨(lt_trans zero_lt_one hs).le, Unit, inferInstance, G, hr, hg x⟩
  exact (not_lt_of_ge (finiteStateStrongDimension_le_of_mem hm)) hsd

theorem finiteStateDimension_le_one {b : ℕ} (hb : 2 ≤ b)
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b) :
    finiteStateDimension α x ≤ 1 := by
  by_contra h
  obtain ⟨s, hs, hsd⟩ := exists_between (lt_of_not_ge h)
  obtain ⟨G, hr, hg⟩ := exists_rational_gale_strongSuccess_above_one hb α hα hs
  have hm : s ∈ finiteStateSuccessExponents α x :=
    ⟨(lt_trans zero_lt_one hs).le, Unit, inferInstance, G, hr, (hg x).succeeds⟩
  exact (not_lt_of_ge (finiteStateDimension_le_of_mem hm)) hsd

/-- The ordinary divergence bound, now including zero divergence. -/
theorem finiteStateDimension_le_one_sub_divergence_all {b : ℕ} (hb : 2 ≤ b)
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b) :
    finiteStateDimension α x ≤
      1 - (upperDivergence x α).toReal / α.maxLetterInformation (by omega) := by
  by_cases hD : upperDivergence x α = 0
  · simpa [hD] using finiteStateDimension_le_one hb α hα x
  · exact finiteStateDimension_le_one_sub_divergence hb α hα x (pos_iff_ne_zero.mpr hD)

end
end Agafonov
