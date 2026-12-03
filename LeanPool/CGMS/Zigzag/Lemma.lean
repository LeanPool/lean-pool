/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.BoundingX.Lemma
public import LeanPool.CGMS.Zigzag.Claims
import LeanPool.CGMS.BigBlueSteps.StepLimit
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity.Finset

/-!
# The Zigzag Lemma: Lemmas 8.1, 8.5 and 8.6

This file proves the Zigzag Lemma 8.1 and its two consequences, Lemmas 8.5 and 8.6. Lemma 8.1
bounds `sum_SS := ∑_{dboost_star} (1-beta i)/beta i` by `card (Step_class {red_step}) + k^(19/20)`.
It is obtained by combining the claims of `CGMS.Zigzag.Claims` (claims `34`, `82` and `83`)
with claim 8.4 proved here, a lower bound on the partial sum over the big-blue and
degree-regularisation steps. Lemma 8.5 turns this into an upper bound on the number of
density-boost steps in terms of `bigbeta` and the number of red steps, using Lemma 7.5. Lemma 8.6
rearranges Lemma 8.5 into a lower bound for `bigbeta` when there are many density-boost steps.

This file translates part of the Isabelle theory `Zigzag.thy` (lines 8–608) from L. C. Paulson's
AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.Book.zz_39_pointwise`, `CGMS.Book.zz_84`: claim 8.4, the lower bound on the sum over the
  big-blue and degree-regularisation steps.
* `CGMS.Book.sum_dboostStar_ratio_le`: Lemma 8.1, the Zigzag Lemma.
* `CGMS.Book.card_dboostSteps_le`: Lemma 8.5, the bound on the number of density-boost steps.
* `CGMS.Book.bigbeta_ge_of_many_dboostSteps`: Lemma 8.6, the lower bound on `bigbeta`.
* `CGMS.Big39`, `CGMS.Big42a`, `CGMS.Big42b`: the size thresholds used in the proof of
  Lemma 8.1.
* `CGMS.Inequality85`, `CGMS.Inequality86`: the numeric inequalities needed for Lemmas 8.5
  and 8.6.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### `ZZ_8_1`'s claim 8.4 (`39`, `84`)

Lean counterpart of the `39`/`84` block inside Isabelle's `ZZ_8_1` (`Zigzag.thy` lines 322–424):
`-2·k^(7/8) ≤ ∑h∈[1,maxh], ∑i∈Step_class{bblue_step}∪Step_class{dreg_step}, ΔΔ i h/alpha h`.
-/

section ZZ81Claim84

namespace CGMS

/-- **`Big39 k`**: the `real_asymp`-derived inequality `ZZ_8_1` needs
for the harder branch of claim 8.4. Lean counterpart of Isabelle's
`Big39` (`Zigzag.thy` line 12). -/
@[expose] def Big39 (k : ℕ) : Prop :=
  (1 : ℝ) / 2 ≤ (1 + eps k) ^ (-2 * eps k ^ ((-1 : ℝ) / 2))

namespace Book

variable (B : Book)

/-- **`Δ i ≥ 0` for `i ∈ Step_class{dreg_step}`.** Lean counterpart of
Isabelle's local fact `Δ0` (`Zigzag.thy` lines 325–326). -/
theorem zzDelta_nonneg_of_dregStep {i : ℕ} (hi : i ∈ B.StepClass {StepKind.dregStep}) :
    0 ≤ B.zzDelta i := by
  have h := B.y_6_4_degreeReg hi
  unfold Book.zzDelta; linarith [h]

/-- **`39`**: `-2·ε^(-1/2) ≤ ∑h∈[1,maxh], (ΔΔ(i-1) h + ΔΔ i h)/alpha
h`, for `i ∈ Step_class{bblue_step}`. Lean counterpart of Isabelle's
local fact `39` (`Zigzag.thy` lines 327–390). -/
theorem zz_39_pointwise (big39 : Big39 B.k) (hub : BigHeightUpperBound B.k)
    (bigY65B : BigY65Bblue B.l) {i : ℕ} (hi : i ∈ B.StepClass {StepKind.bblueStep}) :
    -2 * eps B.k ^ ((-1 : ℝ) / 2) ≤
      ∑ h ∈ Finset.Icc 1 B.zzMaxh, (B.zzDeltaDelta (i - 1) h + B.zzDeltaDelta i h) / B.alpha h := by
  have hepspos : 0 < eps B.k := eps_pos B.toNoCliques.k_pos
  have hep1pos : 0 < 1 + eps B.k := by linarith
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  set κ := eps B.k ^ ((-1 : ℝ) / 2) with hκdef
  have hκnonneg : 0 ≤ κ := Real.rpow_nonneg hepspos.le _
  have hiRBS : i ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} :=
    B.mem_stepClass_iff.mpr (Or.inr (Or.inl (B.mem_stepClass_iff.mp hi)))
  have hipos : 0 < i := by
    rcases i with _ | n
    · exact absurd (by decide : Even 0) (B.step_odd hiRBS)
    · exact Nat.succ_pos n
  have hieq : i - 1 + 1 = i := by omega
  have hsplit_eq : ∀ h, B.zzDeltaDelta (i - 1) h + B.zzDeltaDelta i h =
      B.pp (i + 1) h - B.pp (i - 1) h := fun h => by
    unfold Book.zzDeltaDelta
    rw [hieq]; ring
  have hΔeqA : B.zzDelta (i - 1) = B.pseq i - B.pseq (i - 1) := by
    unfold Book.zzDelta; rw [hieq]
  have hΔeqB : B.zzDelta i = B.pseq (i + 1) - B.pseq i := rfl
  by_cases hnn : 0 ≤ B.zzDelta (i - 1) + B.zzDelta i
  · -- Easy branch: `pseq(i-1) ≤ pseq(i+1)`.
    have hpseqle : B.pseq (i - 1) ≤ B.pseq (i + 1) := by linarith
    have hsumnn : 0 ≤ ∑ h ∈ Finset.Icc 1 B.zzMaxh,
        (B.zzDeltaDelta (i - 1) h + B.zzDeltaDelta i h) / B.alpha h :=
      Finset.sum_nonneg fun h _ => div_nonneg (by
        rw [hsplit_eq h]; linarith [B.pp_mono (h := h) hpseqle]) (B.alpha_nonneg h)
    linarith
  · -- Hard branch: `pseq(i+1) < pseq(i-1)`.
    push Not at hnn
    have hpseqgt : B.pseq (i + 1) < B.pseq (i - 1) := by linarith
    have hle0 : ∀ h, B.zzDeltaDelta (i - 1) h + B.zzDeltaDelta i h ≤ 0 := fun h => by
      rw [hsplit_eq h]; linarith [B.pp_mono (h := h) hpseqgt.le]
    have hge : (B.hgt (B.pseq (i - 1)) : ℝ) - 2 * κ ≤ (B.hgt (B.pseq (i + 1)) : ℝ) := by
      have := B.hgt_succ_ge_of_bblueStep hi bigY65B
      rw [← hκdef] at this; linarith
    have heq0 : ∀ h : ℕ, 0 < h → (h : ℝ) < (B.hgt (B.pseq (i - 1)) : ℝ) - 2 * κ →
        B.zzDeltaDelta (i - 1) h + B.zzDeltaDelta i h = 0 := by
      intro h hh0 hh2
      have hlt1 : h < B.hgt (B.pseq (i - 1)) :=
        by exact_mod_cast (by linarith : (h : ℝ) < (B.hgt (B.pseq (i - 1)) : ℝ))
      have hlt2 : h < B.hgt (B.pseq (i + 1)) :=
        by exact_mod_cast (by linarith : (h : ℝ) < (B.hgt (B.pseq (i + 1)) : ℝ))
      rw [hsplit_eq h, B.pp_less_hgt hh0 hlt2, B.pp_less_hgt hh0 hlt1, sub_self]
    have hαim1pos : 0 < B.alpha (B.hgt (B.pseq (i - 1))) := B.alpha_pos (B.hgt_pos _)
    have hpow2κpos : 0 < (1 + eps B.k) ^ (2 * κ) := Real.rpow_pos_of_pos hep1pos _
    have hpow2κ_le2 : (1 + eps B.k) ^ (2 * κ) ≤ 2 := by
      have h : (1 : ℝ) / 2 ≤ (1 + eps B.k) ^ (-2 * κ) := big39
      rw [show -2 * κ = -(2 * κ) by ring, Real.rpow_neg hep1pos.le] at h
      have := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) hpow2κpos).mp h
      norm_num at this
      exact this
    -- `hkey`: `-κ·alpha(hgt(pseq(i-1))) ≤ Δ(i-1)+Δi` (`Y_6_4_Bblue`).
    have hkey : -κ * B.alpha (B.hgt (B.pseq (i - 1))) ≤ B.zzDelta (i - 1) + B.zzDelta i := by
      have hY64 := B.pseq_succ_ge_of_bblueStep hi
      rw [← hκdef] at hY64
      linarith
    -- `hstep`: `-2κ ≤ (1+ε)^(2κ)·(Δ(i-1)+Δi)/alpha(hgt(pseq(i-1)))`.
    have hstep : -2 * κ ≤
        (1 + eps B.k) ^ (2 * κ) * (B.zzDelta (i - 1) + B.zzDelta i) /
          B.alpha (B.hgt (B.pseq (i - 1))) := by
      rw [le_div_iff₀ hαim1pos]
      have hstepA := mul_le_mul_of_nonneg_left hkey hpow2κpos.le
      have hprod : 0 ≤ κ * B.alpha (B.hgt (B.pseq (i - 1))) * (2 - (1 + eps B.k) ^ (2 * κ)) :=
        mul_nonneg (mul_nonneg hκnonneg hαim1pos.le) (by linarith)
      nlinarith [hstepA, hprod]
    -- `hchain`: `(1+ε)^(2κ)·(Δ(i-1)+Δi)/alpha(hgt(pseq(i-1))) ≤ ∑h (ΔΔ(i-1)h+ΔΔih)/alpha h`.
    have hΔsumsplit : B.zzDelta (i - 1) + B.zzDelta i =
        ∑ h ∈ Finset.Icc 1 B.zzMaxh, (B.zzDeltaDelta (i - 1) h + B.zzDeltaDelta i h) := by
      rw [B.zz_33 hub (i - 1), B.zz_33 hub i, ← Finset.sum_add_distrib]
    have hchain : (1 + eps B.k) ^ (2 * κ) * (B.zzDelta (i - 1) + B.zzDelta i) /
        B.alpha (B.hgt (B.pseq (i - 1))) ≤
        ∑ h ∈ Finset.Icc 1 B.zzMaxh,
          (B.zzDeltaDelta (i - 1) h + B.zzDeltaDelta i h) / B.alpha h := by
      rw [hΔsumsplit, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun h hh => ?_
      have hhpos : 0 < h := (Finset.mem_Icc.mp hh).1
      by_cases hcase : (h : ℝ) < (B.hgt (B.pseq (i - 1)) : ℝ) - 2 * κ
      · rw [heq0 h hhpos hcase]; simp
      · push Not at hcase
        have hpowcast : (1 + eps B.k) ^ (B.hgt (B.pseq (i - 1)) - 1) ≤
            (1 + eps B.k) ^ (2 * κ) * (1 + eps B.k) ^ (h - 1) := by
          rw [← Real.rpow_natCast (1 + eps B.k) (B.hgt (B.pseq (i - 1)) - 1),
            ← Real.rpow_natCast (1 + eps B.k) (h - 1), ← Real.rpow_add hep1pos]
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          rw [Nat.cast_sub (B.hgt_pos _), Nat.cast_sub hhpos, Nat.cast_one]
          linarith
        have hstarstar :
            B.alpha (B.hgt (B.pseq (i - 1))) ≤ (1 + eps B.k) ^ (2 * κ) * B.alpha h := by
          rw [B.alpha_eq (B.hgt_pos (B.pseq (i - 1))), B.alpha_eq hhpos, ← mul_div_assoc,
            div_le_div_iff_of_pos_right hkpos]
          calc _ ≤ eps B.k * ((1 + eps B.k) ^ (2 * κ) * (1 + eps B.k) ^ (h - 1)) :=
                mul_le_mul_of_nonneg_left hpowcast hepspos.le
            _ = _ := by ring
        have hcross : (B.zzDeltaDelta (i - 1) h + B.zzDeltaDelta i h) *
            ((1 + eps B.k) ^ (2 * κ) * B.alpha h) ≤
            (B.zzDeltaDelta (i - 1) h + B.zzDeltaDelta i h) * B.alpha (B.hgt (B.pseq (i - 1))) :=
          mul_le_mul_of_nonpos_left hstarstar (hle0 h)
        rw [div_le_div_iff₀ hαim1pos (B.alpha_pos hhpos)]
        nlinarith [hcross]
    linarith

/-- **`card(Step_class{bblue_step}) ≤ k^(3/4)`.** Lean counterpart of
Isabelle's local fact `card𝔅` (`Zigzag.thy` line 141), specialized
from `l^(3/4)` to `k^(3/4)` via `l ≤ k`. -/
theorem zz_cardB_le (hbig41 : BigBlue41 B.μ B.l) :
    (B.stepClass_bblueStep_finite.toFinset.card : ℝ) ≤ (B.k : ℝ) ^ ((3 : ℝ) / 4) := by
  have h := B.bblue_step_limit hbig41
  rw [Set.ncard_eq_toFinset_card _ B.stepClass_bblueStep_finite] at h
  exact h.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast B.l_le_k) (by norm_num))

/-- **`84`**: `-2·k^(7/8) ≤ ∑h∈[1,maxh], ∑i∈Step_class{bblue_step}∪
Step_class{dreg_step}, ΔΔ i h/alpha h`. Lean counterpart of Isabelle's
local fact `84` (`Zigzag.thy` lines 391–424). -/
theorem zz_84 (hbig41 : BigBlue41 B.μ B.l) (big39 : Big39 B.k) (hub : BigHeightUpperBound
    B.k)
    (bigY65B : BigY65Bblue B.l) :
    -2 * (B.k : ℝ) ^ ((7 : ℝ) / 8) ≤
      ∑ h ∈ Finset.Icc 1 B.zzMaxh, ∑ i ∈ B.stepClass_bblueStep_finite.toFinset ∪ B.dregSteps,
        B.zzDeltaDelta i h / B.alpha h := by
  classical
  have hepspos : 0 < eps B.k := eps_pos B.toNoCliques.k_pos
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  set Bfs := B.stepClass_bblueStep_finite.toFinset with hBfsdef
  have hBRBS : ∀ i ∈ Bfs, i ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} := fun i hi =>
    B.mem_stepClass_iff.mpr (Or.inr (Or.inl (by
      rwa [hBfsdef, Set.Finite.mem_toFinset, B.mem_stepClass_iff] at hi)))
  -- `eps k^(-1/2) · k^(3/4) = k^(7/8)`.
  have heq78 :
      eps B.k ^ ((-1 : ℝ) / 2) * (B.k : ℝ) ^ ((3 : ℝ) / 4) = (B.k : ℝ) ^ ((7 : ℝ) / 8) := by
    have hepsrw : eps B.k ^ ((-1 : ℝ) / 2) = (B.k : ℝ) ^ ((1 : ℝ) / 8) := by
      unfold eps
      rw [← Real.rpow_mul hkpos.le]
      congr 1; ring
    rw [hepsrw, ← Real.rpow_add hkpos]
    congr 1; ring
  have hcoeffnp : -2 * eps B.k ^ ((-1 : ℝ) / 2) ≤ 0 := by
    linarith [Real.rpow_nonneg hepspos.le ((-1 : ℝ) / 2)]
  have hstepAfull :
      -2 * (B.k : ℝ) ^ ((7 : ℝ) / 8) ≤ ∑ _i ∈ Bfs, (-2 * eps B.k ^ ((-1 : ℝ) / 2)) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← heq78]
    nlinarith [mul_le_mul_of_nonpos_left (B.zz_cardB_le hbig41) hcoeffnp]
  -- `ΔΔ i h ≥ 0` on `Dfs`.
  have hDge0 : ∀ i ∈ B.dregSteps, ∀ h, 0 ≤ B.zzDeltaDelta i h := by
    intro i hi h
    have hΔnn := B.zzDelta_nonneg_of_dregStep ((B.mem_dregSteps_iff i).mp hi)
    have hpseqle : B.pseq i ≤ B.pseq (i + 1) := by unfold Book.zzDelta at hΔnn; linarith
    unfold Book.zzDeltaDelta
    linarith [B.pp_mono (h := h) hpseqle]
  -- `Bfs`, `Dfs` disjoint (odd vs even indices).
  have hBDdisj : Disjoint Bfs B.dregSteps := Finset.disjoint_left.mpr fun i hiB hiD =>
    B.step_odd (hBRBS i hiB) (Finset.mem_filter.mp hiD).2
  -- Reindex `i ↦ i-1` on `Bfs`, landing (injectively) inside `Dfs`.
  have hBpos : ∀ i ∈ Bfs, 0 < i := fun i hi => by
    rcases i with _ | n
    · exact absurd (by decide : Even 0) (B.step_odd (hBRBS 0 hi))
    · exact Nat.succ_pos n
  have hperh : ∀ h ∈ Finset.Icc 1 B.zzMaxh,
      ∑ i ∈ Bfs, (B.zzDeltaDelta (i - 1) h + B.zzDeltaDelta i h) / B.alpha h ≤
        ∑ i ∈ Bfs ∪ B.dregSteps, B.zzDeltaDelta i h / B.alpha h := by
    intro h _
    have himgsub : Bfs.image (fun i => i - 1) ⊆ B.dregSteps := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hipos := hBpos i hi
      refine (B.mem_dregSteps_iff (i - 1)).mpr (B.dreg_before_step ?_)
      rw [show i - 1 + 1 = i by omega]
      exact hBRBS i hi
    have himg : ∑ i ∈ Bfs, B.zzDeltaDelta (i - 1) h / B.alpha h =
        ∑ i ∈ Bfs.image (fun i => i - 1), B.zzDeltaDelta i h / B.alpha h := by
      rw [Finset.sum_image]
      intro x hx y hy hxy
      have hx0 := hBpos x hx
      have hy0 := hBpos y hy
      simp only at hxy
      omega
    have hDbound : ∑ i ∈ Bfs.image (fun i => i - 1), B.zzDeltaDelta i h / B.alpha h ≤
        ∑ i ∈ B.dregSteps, B.zzDeltaDelta i h / B.alpha h :=
      Finset.sum_le_sum_of_subset_of_nonneg himgsub fun i hiD _ =>
        div_nonneg (hDge0 i hiD h) (B.alpha_nonneg h)
    rw [Finset.sum_union hBDdisj]
    simp only [add_div, Finset.sum_add_distrib]
    rw [himg]
    linarith
  calc -2 * (B.k : ℝ) ^ ((7 : ℝ) / 8) ≤ ∑ _i ∈ Bfs, (-2 * eps B.k ^ ((-1 : ℝ) / 2)) := hstepAfull
    _ ≤ ∑ i ∈ Bfs, ∑ h ∈ Finset.Icc 1 B.zzMaxh,
        (B.zzDeltaDelta (i - 1) h + B.zzDeltaDelta i h) / B.alpha h :=
        Finset.sum_le_sum fun i hi => B.zz_39_pointwise big39 hub bigY65B (by
          rwa [hBfsdef, Set.Finite.mem_toFinset] at hi)
    _ = ∑ h ∈ Finset.Icc 1 B.zzMaxh, ∑ i ∈ Bfs,
        (B.zzDeltaDelta (i - 1) h + B.zzDeltaDelta i h) / B.alpha h := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum hperh

end Book

end CGMS

end ZZ81Claim84

/-!
### `ZZ_8_1` (Lemma 8.1, the Zigzag Lemma): final assembly

Lean counterpart of the closing block of Isabelle's `ZZ_8_1` (`Zigzag.thy` lines 426–465),
which concludes Lemma 8.1 (the Zigzag Lemma): `sum_SS ≤ card (Step_class{red_step}) + k^(19/20)`,
where `sum_SS := ∑_{dboost_star} (1-beta i)/beta i`. This assembles claims `82`, `83` and `84`
(each a lower bound on a partial sum over `S`, `R` and `B∪D` respectively) and `34` (an upper
bound on the full sum over `{i<halted_point}`) via the 4-way disjoint partition
`{i<halted_point} = R∪S∪(B∪D)`, then clears the denominator of `oneminus` via the two
size-threshold facts `Big42a` and `Big42b`.
-/

section ZZ81Final

namespace CGMS

/-- **`Big42a k`**: the first `real_asymp`-derived inequality `ZZ_8_1`
needs for its closing algebra. Lean counterpart of Isabelle's `Big42a`
(`Zigzag.thy` line 15). -/
@[expose] def Big42a (k : ℕ) : Prop :=
  (1 + eps k) ^ 2 / (1 - eps k ^ ((1 : ℝ) / 2)) ≤ 1 + 2 * (k : ℝ) ^ ((-1 : ℝ) / 16)

/-- **`Big42b k`**: the second `real_asymp`-derived inequality
`ZZ_8_1` needs for its closing algebra. Lean counterpart of Isabelle's
`Big42b` (`Zigzag.thy` lines 17–19). -/
@[expose] def Big42b (k : ℕ) : Prop :=
  2 * (k : ℝ) ^ ((-1 : ℝ) / 16) * k +
      (1 + 2 * Real.log k / eps k + 2 * (k : ℝ) ^ ((7 : ℝ) / 8)) / (1 - eps k ^ ((1 : ℝ) / 2)) ≤
    (k : ℝ) ^ ((19 : ℝ) / 20)

namespace Book

variable (B : Book)

open Classical in
/-- **`ZZ_8_1`**: `sum_SS ≤ card(Step_class{red_step}) + k^(19/20)`, where
`sum_SS := ∑_{dboost_star} (1-beta i)/beta i`. Lean counterpart of Isabelle's `ZZ_8_1`
(`Zigzag.thy` lines 96–465), Lemma 8.1 (the Zigzag Lemma). -/
theorem sum_dboostStar_ratio_le (hbig41 : BigBlue41 B.μ B.l) (big : BigZZ81 B.μ B.l) (hub :
    BigHeightUpperBound B.k)
    (hk16 : 16 ≤ B.k) (big39 : Big39 B.k) (bigY65B : BigY65Bblue B.l)
    (big42a : Big42a B.k) (big42b : Big42b B.k) :
    ∑ i ∈ B.finite_dboostStar.toFinset, (1 - B.beta i) / B.beta i ≤
      (B.redSteps B.haltedPoint).card + (B.k : ℝ) ^ ((19 : ℝ) / 20) := by
  classical
  set Rfs := B.redSteps B.haltedPoint with hRfsdef
  set Sfs := B.stepClass_dboostStep_finite.toFinset with hSfsdef
  set Bfs := B.stepClass_bblueStep_finite.toFinset with hBfsdef
  set dregSteps := B.dregSteps with hDfsdef
  have h82 := B.zz_82 big hub
  have h83 := B.zz_83 hub hk16
  have h84 := B.zz_84 hbig41 big39 hub bigY65B
  have h34 := B.zz_34 hub
  rw [← hRfsdef] at h83
  rw [← hBfsdef, ← hDfsdef] at h84
  -- Disjointness / partition plumbing.
  have hpartodd : Bfs ∪ (Rfs ∪ Sfs) = (Finset.range B.haltedPoint).filter (fun i => ¬ Even i) := by
    rw [hBfsdef, hRfsdef, hSfsdef]; exact B.x75_partition_union
  have hDeq : dregSteps = (Finset.range B.haltedPoint).filter (fun i => Even i) := rfl
  have hbelow : Bfs ∪ (Rfs ∪ Sfs) ∪ dregSteps = Finset.range B.haltedPoint := by
    rw [hpartodd, hDeq, Finset.union_comm]
    exact Finset.filter_union_filter_not_eq _ _
  have hm_eq : Rfs ∪ Sfs ∪ (Bfs ∪ dregSteps) = Finset.range B.haltedPoint := by
    rw [← hbelow]
    ext i
    simp only [Finset.mem_union]
    tauto
  have hRSdisj : Disjoint Rfs Sfs := B.x75_disjoint_R_S
  have hBRSdisj : Disjoint Bfs (Rfs ∪ Sfs) := B.x75_disjoint_B_RS
  have hRSDdisj : Disjoint (Rfs ∪ Sfs) dregSteps := by
    rw [hDeq]
    exact Finset.disjoint_of_subset_left (by rw [← hpartodd]; exact Finset.subset_union_right)
      (Finset.disjoint_filter_filter_not (Finset.range B.haltedPoint)
        (Finset.range B.haltedPoint) (fun i => Even i)).symm
  have hRSBDdisj : Disjoint (Rfs ∪ Sfs) (Bfs ∪ dregSteps) :=
    Finset.disjoint_union_right.mpr ⟨hBRSdisj.symm, hRSDdisj⟩
  -- `∑i<halted_point, f i = ∑i∈Rfs,f i + ∑i∈Sfs,f i + ∑i∈Bfs∪dregSteps,f i`, pointwise in `h`.
  have hsumeq : ∑ h ∈ Finset.Icc 1 B.zzMaxh, ∑ i ∈ Finset.range B.haltedPoint,
      B.zzDeltaDelta i h / B.alpha h =
      (∑ h ∈ Finset.Icc 1 B.zzMaxh, ∑ i ∈ Rfs, B.zzDeltaDelta i h / B.alpha h) +
        (∑ h ∈ Finset.Icc 1 B.zzMaxh, ∑ i ∈ Sfs, B.zzDeltaDelta i h / B.alpha h) +
        ∑ h ∈ Finset.Icc 1 B.zzMaxh, ∑ i ∈ Bfs ∪ dregSteps, B.zzDeltaDelta i h / B.alpha h := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← hm_eq, Finset.sum_union hRSBDdisj, Finset.sum_union hRSdisj]
  -- `41`: `oneminus·sum_SS - (1+ε)²·card R - 2·k^(7/8) ≤ 1 + 2·ln k/ε`.
  have h41 : B.zzOneMinus * ∑ i ∈ B.finite_dboostStar.toFinset, (1 - B.beta i) / B.beta i -
      (1 + eps B.k) ^ 2 * (Rfs.card : ℝ) - 2 * (B.k : ℝ) ^ ((7 : ℝ) / 8) ≤
      1 + 2 * Real.log B.k / eps B.k := by
    linarith only [h82, h83, h84, h34, hsumeq]
  -- `oneminus > 0` (unfolded form, to match `Big42a`/`Big42b`'s literal denominator).
  have hOMeq : B.zzOneMinus = 1 - eps B.k ^ ((1 : ℝ) / 2) := rfl
  rw [hOMeq] at h41
  have honeminuspos : 0 < (1 - eps B.k ^ ((1 : ℝ) / 2)) := by
    have hk1 : 1 < B.k := by omega
    have heps01 : eps B.k < 1 := eps_lt_one hk1
    have heps12lt1 : eps B.k ^ ((1 : ℝ) / 2) < 1 :=
      Real.rpow_lt_one (eps_nonneg B.k) heps01 (by norm_num)
    exact sub_pos.mpr heps12lt1
  -- `card R < k`.
  have hcardRlt : (Rfs.card : ℝ) < (B.k : ℝ) := by
    have h := B.red_step_limit
    rw [B.stepClass_redStep_eq, Set.ncard_coe_finset] at h
    rw [hRfsdef]; exact_mod_cast h
  have hcardRnn : (0 : ℝ) ≤ (Rfs.card : ℝ) := by exact_mod_cast Nat.zero_le _
  -- Clear `Big42a`'s denominator.
  have hbig42a' : (1 + eps B.k) ^ 2 ≤
      (1 + 2 * (B.k : ℝ) ^ ((-1 : ℝ) / 16)) * (1 - eps B.k ^ ((1 : ℝ) / 2)) :=
    (div_le_iff₀ honeminuspos).mp big42a
  -- Clear `Big42b`'s denominator.
  have hbig42b' : 2 * (B.k : ℝ) ^ ((-1 : ℝ) / 16) * B.k * (1 - eps B.k ^ ((1 : ℝ) / 2)) +
      (1 + 2 * Real.log B.k / eps B.k + 2 * (B.k : ℝ) ^ ((7 : ℝ) / 8)) ≤
      (B.k : ℝ) ^ ((19 : ℝ) / 20) * (1 - eps B.k ^ ((1 : ℝ) / 2)) := by
    have big42b' : 2 * (B.k : ℝ) ^ ((-1 : ℝ) / 16) * B.k +
        (1 + 2 * Real.log B.k / eps B.k + 2 * (B.k : ℝ) ^ ((7 : ℝ) / 8)) /
          (1 - eps B.k ^ ((1 : ℝ) / 2)) ≤ (B.k : ℝ) ^ ((19 : ℝ) / 20) := big42b
    have hrearr : (1 + 2 * Real.log B.k / eps B.k + 2 * (B.k : ℝ) ^ ((7 : ℝ) / 8)) /
        (1 - eps B.k ^ ((1 : ℝ) / 2)) ≤
        (B.k : ℝ) ^ ((19 : ℝ) / 20) - 2 * (B.k : ℝ) ^ ((-1 : ℝ) / 16) * B.k := by
      exact le_sub_iff_add_le'.mpr big42b'
    have h := (div_le_iff₀ honeminuspos).mp hrearr
    rw [sub_mul] at h
    exact le_sub_iff_add_le'.mp h
  -- Combine `h41`, `hbig42a'`, `hbig42b'`, `hcardRlt`, `hcardRnn` into the final bound.
  have hkey1 : (1 + eps B.k) ^ 2 * (Rfs.card : ℝ) ≤
      (1 - eps B.k ^ ((1 : ℝ) / 2)) * (Rfs.card : ℝ) +
        2 * (B.k : ℝ) ^ ((-1 : ℝ) / 16) * (1 - eps B.k ^ ((1 : ℝ) / 2)) * (Rfs.card : ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right hbig42a' hcardRnn]
  have hkey2 : 2 * (B.k : ℝ) ^ ((-1 : ℝ) / 16) * (1 - eps B.k ^ ((1 : ℝ) / 2)) * (Rfs.card : ℝ) ≤
      2 * (B.k : ℝ) ^ ((-1 : ℝ) / 16) * B.k * (1 - eps B.k ^ ((1 : ℝ) / 2)) := by
    have hcoefnn : 0 ≤ 2 * (B.k : ℝ) ^ ((-1 : ℝ) / 16) * (1 - eps B.k ^ ((1 : ℝ) / 2)) :=
      mul_nonneg (by positivity) honeminuspos.le
    exact (mul_right_comm (2 * (B.k : ℝ) ^ ((-1 : ℝ) / 16))
      (1 - eps B.k ^ ((1 : ℝ) / 2)) (B.k : ℝ)) ▸ mul_le_mul_of_nonneg_left hcardRlt.le hcoefnn
  have hfinal : (1 - eps B.k ^ ((1 : ℝ) / 2)) *
      ∑ i ∈ B.finite_dboostStar.toFinset, (1 - B.beta i) / B.beta i ≤
      (1 - eps B.k ^ ((1 : ℝ) / 2)) * ((Rfs.card : ℝ) + (B.k : ℝ) ^ ((19 : ℝ) / 20)) := by
    linarith only [h41, hkey1, hkey2, hbig42b']
  exact le_of_mul_le_mul_left hfinal honeminuspos

end Book

end CGMS

end ZZ81Final

/-!
### `ZZ_8_5`

Lean counterpart of Isabelle's `ZZ_8_5` (`Zigzag.thy` lines 467–553): `card(Step_class{dboost_step})
≤ (bigbeta/(1-bigbeta))·card(Step_class{red_step}) + (2/(1-μ))·k^(19/20)`. This assembles `X_7_5`
(bounding `dboost_step\dboost_star`) with `ZZ_8_1` (bounding `∑_{dboost_star}(1-beta i)/beta i`)
via the defining harmonic-mean identity of `bigbeta`.
-/

section ZZ85

namespace CGMS

/-- **`Inequality85 k`**: `3·ε^(1/4)·k ≤ k^(19/20)`. Lean counterpart
of Isabelle's `inequality85` (`Zigzag.thy` line 8). -/
@[expose] def Inequality85 (k : ℕ) : Prop :=
  3 * eps k ^ ((1 : ℝ) / 4) * k ≤ (k : ℝ) ^ ((19 : ℝ) / 20)

namespace Book

variable (B : Book)

open Classical in
/-- **`ZZ_8_5`**: `card(Step_class{dboost_step}) ≤ (bigbeta/
(1-bigbeta))·card(Step_class{red_step}) + (2/(1-μ))·k^(19/20)`. Lean
counterpart of Isabelle's `ZZ_8_5` (`Zigzag.thy` lines 467–553). -/
theorem card_dboostSteps_le (big75 : BigX75 B.μ B.l) (big53 : BigRed53 B.μ B.l) (ineq85 :
    Inequality85 B.k)
    (hbig41 : BigBlue41 B.μ B.l) (bigzz81 : BigZZ81 B.μ B.l) (hub : BigHeightUpperBound B.k)
    (hk16 : 16 ≤ B.k) (big39 : Big39 B.k) (bigY65B : BigY65Bblue B.l)
    (big42a : Big42a B.k) (big42b : Big42b B.k) :
    (B.stepClass_dboostStep_finite.toFinset.card : ℝ) ≤
      (B.bigbeta / (1 - B.bigbeta)) * (B.redSteps B.haltedPoint).card +
        (2 / (1 - B.μ)) * (B.k : ℝ) ^ ((19 : ℝ) / 20) := by
  classical
  set Sfs := B.stepClass_dboostStep_finite.toFinset with hSfsdef
  set SSfs := B.finite_dboostStar.toFinset with hSSfsdef
  set Rfs := B.redSteps B.haltedPoint with hRfsdef
  have hSSsub : SSfs ⊆ Sfs := fun i hi => by
    rw [hSSfsdef, Set.Finite.mem_toFinset] at hi
    rw [hSfsdef, Set.Finite.mem_toFinset]
    exact B.dboostStar_subset hi
  -- `*`: `Sfs.card - SSfs.card ≤ k^(19/20)`.
  have hx75 : ((Sfs \ SSfs).card : ℝ) ≤ 3 * eps B.k ^ ((1 : ℝ) / 4) * B.k :=
      B.card_dboostSteps_sdiff_star_le big75
  rw [Finset.card_sdiff_of_subset hSSsub, Nat.cast_sub (Finset.card_le_card hSSsub)] at hx75
  have hstar : (Sfs.card : ℝ) - (SSfs.card : ℝ) ≤ (B.k : ℝ) ^ ((19 : ℝ) / 20) :=
    hx75.trans ineq85
  have hbbgt0 : 0 < B.bigbeta := B.bigbeta_gt0 big53
  have hbb1mpos : 0 < 1 - B.bigbeta := by linarith [B.bigbeta_less1 big53]
  have hmupos : (0 : ℝ) < 1 - B.μ := by linarith [B.mu_lt_one]
  have hRnn : (0 : ℝ) ≤ (Rfs.card : ℝ) := Nat.cast_nonneg _
  have hkpownn : (0 : ℝ) ≤ (B.k : ℝ) ^ ((19 : ℝ) / 20) := Real.rpow_nonneg (by positivity) _
  by_cases hempty : SSfs = ∅
  · -- Easy case: `dboost_star = ∅`.
    have h1 : (Sfs.card : ℝ) ≤ (B.k : ℝ) ^ ((19 : ℝ) / 20) := by
      have h := hstar
      rw [show SSfs.card = 0 by rw [hempty]; simp] at h
      simpa using h
    have h1le : (1 : ℝ) ≤ 2 / (1 - B.μ) := by
      rw [le_div_iff₀ hmupos]
      linarith [B.mu_pos, B.mu_lt_one]
    nlinarith [mul_nonneg (div_nonneg hbbgt0.le hbb1mpos.le) hRnn,
      mul_le_mul_of_nonneg_right h1le hkpownn]
  · -- Hard case: `dboost_star ≠ ∅`.
    have hSSne : SSfs.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    -- `(Sfs.card - k^(19/20))/bigbeta ≤ SSfs.card/bigbeta`.
    have hdiv1 : ((Sfs.card : ℝ) - (B.k : ℝ) ^ ((19 : ℝ) / 20)) / B.bigbeta ≤
        (SSfs.card : ℝ) / B.bigbeta := by
      rw [div_le_div_iff_of_pos_right hbbgt0]
      linarith [hstar]
    -- `SSfs.card/bigbeta = ∑i∈SSfs, 1/beta i` (from `bigbeta`'s defining harmonic mean).
    have hbetapos : ∀ i ∈ SSfs, 0 < B.beta i := fun i hi => by
      rw [hSSfsdef, Set.Finite.mem_toFinset] at hi
      exact B.beta_gt0 (B.dboostStar_subset hi) big53
    have hcardposR : (0 : ℝ) < (SSfs.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hSSne
    have hdbempty : ¬ B.dboostStar = ∅ :=
      Set.nonempty_iff_ne_empty.mp (by rwa [← B.finite_dboostStar.toFinset_nonempty, ← hSSfsdef])
    have hbbeq : B.bigbeta = (SSfs.card : ℝ) * (∑ i ∈ SSfs, (B.beta i)⁻¹)⁻¹ := by
      unfold Book.bigbeta
      rw [ite_eq_right hdbempty, ← hSSfsdef]
    have hSScardBB : (SSfs.card : ℝ) / B.bigbeta = ∑ i ∈ SSfs, (B.beta i)⁻¹ := by
      rw [hbbeq, div_mul_eq_div_div, div_self hcardposR.ne', one_div, inv_inv]
    -- `∑i∈SSfs, 1/beta i = ∑i∈SSfs, (1-beta i)/beta i + SSfs.card`, bounded via `ZZ_8_1`.
    have hzz81 := B.sum_dboostStar_ratio_le hbig41 bigzz81 hub hk16 big39 bigY65B big42a big42b
    rw [← hSSfsdef, ← hRfsdef] at hzz81
    have hsplit : ∑ i ∈ SSfs, (B.beta i)⁻¹ =
        (∑ i ∈ SSfs, (1 - B.beta i) / B.beta i) + (SSfs.card : ℝ) := by
      calc ∑ i ∈ SSfs, (B.beta i)⁻¹ = ∑ i ∈ SSfs, ((1 - B.beta i) / B.beta i + 1) :=
            Finset.sum_congr rfl fun i hi => by
              have := (hbetapos i hi).ne'
              field_simp
              ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hSSquot : (SSfs.card : ℝ) / B.bigbeta ≤
        (Sfs.card : ℝ) + (Rfs.card : ℝ) + (B.k : ℝ) ^ ((19 : ℝ) / 20) := by
      rw [hSScardBB, hsplit]
      have : (SSfs.card : ℝ) ≤ (Sfs.card : ℝ) := by exact_mod_cast Finset.card_le_card hSSsub
      linarith
    have hfinal2 := (div_le_iff₀ hbbgt0).mp (hdiv1.trans hSSquot)
    have hfinal3 : (Sfs.card : ℝ) * (1 - B.bigbeta) ≤
        B.bigbeta * (Rfs.card : ℝ) + (1 + B.bigbeta) * (B.k : ℝ) ^ ((19 : ℝ) / 20) := by
      nlinarith [hfinal2]
    -- `(1+bigbeta)/(1-bigbeta) ≤ 2/(1-μ)`, from `bigbeta ≤ μ < 1`.
    have hratio_le : (1 + B.bigbeta) / (1 - B.bigbeta) ≤ 2 / (1 - B.μ) := by
      rw [div_le_div_iff₀ hbb1mpos hmupos]
      nlinarith [B.bigbeta_le big53, B.mu_lt_one]
    calc (Sfs.card : ℝ) ≤
        (B.bigbeta * (Rfs.card : ℝ) + (1 + B.bigbeta) * (B.k : ℝ) ^ ((19 : ℝ) / 20)) /
          (1 - B.bigbeta) := (le_div_iff₀ hbb1mpos).mpr hfinal3
      _ = (B.bigbeta / (1 - B.bigbeta)) * (Rfs.card : ℝ) +
          ((1 + B.bigbeta) / (1 - B.bigbeta)) * (B.k : ℝ) ^ ((19 : ℝ) / 20) := by
        field_simp
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hratio_le hkpownn)

end Book

end CGMS

end ZZ85

/-!
### `ZZ_8_6`

Lean counterpart of Isabelle's `ZZ_8_6` (`Zigzag.thy` lines 555–608): when
`card(Step_class{dboost_step}) ≥ k^(39/40)`,
`bigbeta ≥ (1 - a·k^(-1/40))·(card S/(card S + card R))`, where `a := 2/(1-μ)`,
`R := Step_class{red_step}` and `S := Step_class{dboost_step}`. This is built on `ZZ_8_5`.
-/

section ZZ86

namespace CGMS

/-- **`Inequality86 μ k`**: `(2/(1-μ))·k^(19/20) < k^(39/40)`. Lean counterpart of the
`real_asymp`-derived size threshold `ZZ_8_6` needs (bundled into Isabelle's `Big_ZZ_8_6`). -/
@[expose] def Inequality86 (μ : ℝ) (k : ℕ) : Prop :=
  (2 / (1 - μ)) * (k : ℝ) ^ ((19 : ℝ) / 20) < (k : ℝ) ^ ((39 : ℝ) / 40)

namespace Book

variable (B : Book)

open Classical in
/-- **`ZZ_8_6`**: when `card(Step_class{dboost_step}) ≥ k^(39/40)`,
`bigbeta ≥ (1 - a·k^(-1/40))·(card S/(card S + card R))`, where `a := 2/(1-μ)`. Lean counterpart
of Isabelle's `ZZ_8_6` (`Zigzag.thy` lines 555–608). -/
theorem bigbeta_ge_of_many_dboostSteps (big75 : BigX75 B.μ B.l) (big53 : BigRed53 B.μ B.l) (ineq85
    : Inequality85 B.k)
    (hbig41 : BigBlue41 B.μ B.l) (bigzz81 : BigZZ81 B.μ B.l) (hub : BigHeightUpperBound B.k)
    (hk16 : 16 ≤ B.k) (big39 : Big39 B.k) (bigY65B : BigY65Bblue B.l)
    (big42a : Big42a B.k) (big42b : Big42b B.k)
    (ineq86 : Inequality86 B.μ B.k)
    (s_ge : (B.k : ℝ) ^ ((39 : ℝ) / 40) ≤ (B.stepClass_dboostStep_finite.toFinset.card : ℝ)) :
    B.bigbeta ≥ (1 - (2 / (1 - B.μ)) * (B.k : ℝ) ^ ((-1 : ℝ) / 40)) *
      ((B.stepClass_dboostStep_finite.toFinset.card : ℝ) /
        ((B.stepClass_dboostStep_finite.toFinset.card : ℝ) + (B.redSteps B.haltedPoint).card)) := by
  classical
  set Sfs := B.stepClass_dboostStep_finite.toFinset with hSfsdef
  set Rfs := B.redSteps B.haltedPoint with hRfsdef
  set a := 2 / (1 - B.μ) with hadef
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hbbgt0 : 0 < B.bigbeta := B.bigbeta_gt0 big53
  have hbb1mpos : 0 < 1 - B.bigbeta := by linarith [B.bigbeta_less1 big53]
  have hmupos : (0 : ℝ) < 1 - B.μ := by linarith [B.mu_lt_one]
  have hapos : 0 < a := by rw [hadef]; positivity
  have hRnn : (0 : ℝ) ≤ (Rfs.card : ℝ) := Nat.cast_nonneg _
  have hQnn : 0 ≤ a * (B.k : ℝ) ^ ((19 : ℝ) / 20) :=
    mul_nonneg hapos.le (Real.rpow_nonneg hkpos.le _)
  -- `a·k^(19/20) < card S`.
  have hs_gt_a : a * (B.k : ℝ) ^ ((19 : ℝ) / 20) < (Sfs.card : ℝ) := lt_of_lt_of_le ineq86 s_ge
  -- `85`: `card S ≤ (bigbeta/(1-bigbeta))·card R + a·k^(19/20)`.
  have h85 := B.card_dboostSteps_le big75 big53 ineq85 hbig41 bigzz81 hub hk16 big39 bigY65B big42a
      big42b
  rw [← hSfsdef, ← hRfsdef, ← hadef] at h85
  have hRpos : 0 < (Rfs.card : ℝ) := by
    refine lt_of_le_of_ne hRnn fun h0 => ?_
    rw [← h0, mul_zero] at h85
    linarith
  -- `*`: `bigbeta·(card R + card S - a·k^(19/20)) ≥ card S - a·k^(19/20)`.
  have hstar : (Sfs.card : ℝ) - a * (B.k : ℝ) ^ ((19 : ℝ) / 20) ≤
      B.bigbeta * ((Rfs.card : ℝ) + (Sfs.card : ℝ) - a * (B.k : ℝ) ^ ((19 : ℝ) / 20)) := by
    have h6 : ((Sfs.card : ℝ) - a * (B.k : ℝ) ^ ((19 : ℝ) / 20)) / (Rfs.card : ℝ) ≤
        B.bigbeta / (1 - B.bigbeta) := by
      rw [div_le_iff₀ hRpos]; linarith
    have h7 := mul_le_mul_of_nonneg_left h6 hbb1mpos.le
    rw [mul_div_cancel₀ _ hbb1mpos.ne', mul_div_assoc', div_le_iff₀ hRpos] at h7
    nlinarith [h7]
  -- `(1-a·k^(-1/40))·card S ≤ card S - a·k^(19/20)`.
  have hexp_eq : (B.k : ℝ) ^ ((-1 : ℝ) / 40) * (B.k : ℝ) ^ ((39 : ℝ) / 40) =
      (B.k : ℝ) ^ ((19 : ℝ) / 20) := by
    rw [← Real.rpow_add hkpos]
    congr 1; ring
  have hstep9 : (1 - a * (B.k : ℝ) ^ ((-1 : ℝ) / 40)) * (Sfs.card : ℝ) ≤
      (Sfs.card : ℝ) - a * (B.k : ℝ) ^ ((19 : ℝ) / 20) := by
    have h2 := mul_le_mul_of_nonneg_left s_ge
      (mul_nonneg hapos.le (Real.rpow_nonneg hkpos.le ((-1 : ℝ) / 40)))
    rw [mul_assoc a, hexp_eq] at h2
    nlinarith [h2]
  have hSpos : 0 < (Sfs.card : ℝ) := by linarith
  have hSRpos : 0 < (Sfs.card : ℝ) + (Rfs.card : ℝ) := by linarith
  have hnumpos : 0 < (Sfs.card : ℝ) - a * (B.k : ℝ) ^ ((19 : ℝ) / 20) := by linarith
  have hdenpos : 0 < (Rfs.card : ℝ) + (Sfs.card : ℝ) - a * (B.k : ℝ) ^ ((19 : ℝ) / 20) := by
    linarith
  calc (1 - a * (B.k : ℝ) ^ ((-1 : ℝ) / 40)) *
        ((Sfs.card : ℝ) / ((Sfs.card : ℝ) + (Rfs.card : ℝ)))
      ≤ ((Sfs.card : ℝ) - a * (B.k : ℝ) ^ ((19 : ℝ) / 20)) /
          ((Sfs.card : ℝ) + (Rfs.card : ℝ)) := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hstep9 hSRpos.le
    _ ≤ ((Sfs.card : ℝ) - a * (B.k : ℝ) ^ ((19 : ℝ) / 20)) /
          ((Rfs.card : ℝ) + (Sfs.card : ℝ) - a * (B.k : ℝ) ^ ((19 : ℝ) / 20)) :=
        div_le_div_of_nonneg_left hnumpos.le hdenpos (by linarith)
    _ ≤ B.bigbeta := by rw [div_le_iff₀ hdenpos]; linarith

end Book

end CGMS

end ZZ86
