/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuZ
public import LeanPool.MandelbrotLocalConnectivity.PtZU

/-! # True arcs, XVII: heights, radii and the coordinates of `Side₀`

`yh w` = the height with `|ex| = w`: `Px φ (yh w * I + k) = φ w`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.ArmLoop hiding cat
open MLC.Funnel MLC.Cusp MLC.CoverFacts MLC.Pt MLC.Rd MLC.PBw MLC.Re MLC.Fl
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.Nc (Chain)

noncomputable section
namespace MLC.Bus

/-- The strip height corresponding to the positive real exterior parameter. -/
def yh (w : ℝ) : ℝ := Real.log w / (2 * π)

lemma yh_exp {w : ℝ} (hw : 0 < w) : Real.exp (2 * π * yh w) = w := by
  rw [yh, mul_div_cancel₀ _ (by positivity), Real.exp_log hw]
lemma yh_lt {w w' : ℝ} (hw : 0 < w) (h : w < w') : yh w < yh w' :=
  div_lt_div_of_pos_right (Real.log_lt_log hw h) (by positivity)
lemma yh_pos {w : ℝ} (hw : 1 < w) : 0 < yh w := div_pos (Real.log_pos hw) (by positivity)
lemma yh_le {w : ℝ} (hw : 1 ≤ w) : yh w ≤ w - 1 := by
  have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < w)
  exact (div_le_self (Real.log_nonneg hw) (by linarith [Real.pi_gt_three])).trans h1

lemma ex_yh {w : ℝ} (hw : 0 < w) (k : ℤ) : CoverFacts.ex (yh w * I + k) = w :=
  by
  have e1 : CoverFacts.ex (yh w * I + k) = CoverFacts.ex (yh w * I) :=
    (CoverFacts.ex_eq.2 ⟨k, rfl⟩).symm
  have hProduct : -(2 * π * I) * ((yh w : ℂ) * I) = ((2 * π * yh w : ℝ) : ℂ) := by
    push_cast
    linear_combination (-2 * π * (yh w : ℂ)) * I_mul_I
  rw [e1, CoverFacts.ex, hProduct, ← ofReal_exp, yh_exp hw]

lemma px_yh (φ : ℂ → ℂ) {w : ℝ} (hw : 0 < w) (k : ℤ) : Px φ (yh w * I + k) = φ w := by
  rw [Px, ex_yh hw]
lemma px_yh' (φ : ℂ → ℂ) {w : ℝ} (hw : 0 < w) : Px φ (yh w * I) = φ w := by simpa using px_yh φ hw 0

lemma yh_mem {θ w : ℝ} (h : yh w ∈ Ioo 0 θ) (k : ℤ) : (yh w * I + k : ℂ) ∈ S θ := by
  constructor <;> simp [h.1, h.2]

section
variable {c : ℂ} {n : ℕ → ℕ} {l : ℕ} {s Λ R δ₀ : ℝ} {φ Θ : ℕ → ℕ → ℂ → ℂ}
  (S' : Side₀ c n l s (1 + s / 2) Λ R δ₀ φ) (X : Exs c n φ Θ) (hn : ∀ N, 0 < n N)
  (s0 : 0 < s)
include S' X hn s0

/-- the coordinate of the bush on circles -/
lemma chi_symm (j κ : ℕ) {κ' : ℕ} (hκ : κ' % n (l * j) = κ % n (l * j)) {w : ℝ}
    (hw : (1 + s) / (1 + s / 2) ≤ w) :
    (S'.χ j (κ % n (l * j))).symm ((w / (1 + 2 * s) : ℝ) : ℂ) = φ (l * j) κ' w :=
  by
  have h0 : 0 < (1 + s) / (1 + s / 2) := by positivity
  have h1 :=
    S'.ext j _ (Nat.mod_lt κ (hn (l * j))) (w : ℂ)
      (by rw [norm_real, Real.norm_of_nonneg (by linarith)]; exact hw)
  rw [Homeomorph.symm_apply_eq, X.per (l * j) κ' (κ % n (l * j)) (by rw [hκ, Nat.mod_mod]),
    h1]
  push_cast; rfl

/-- **the set of `τ_pth`** -/
lemma ot_sub (_hs : s ≤ 1) (hΛ : Λ = (1 + 2 * s) / (1 + s)) (j κ : ℕ) {yO yI : ℝ}
    (hO : Real.exp (2 * π * yO) ≤ (1 + s) * (1 + s / 2))
    (hI : (1 + 2 * s) / (1 + s / 2) < Real.exp (2 * π * yI)) :
    Ot c n φ (l * j) κ l yO yI ⊆
      {z |
        Λ * ‖S'.χ j (κ % n (l * j)) z‖ < 1 + s / 2 ∧
          ∀ i < n (l * (j + 1)),
            i % n (l * j) = κ % n (l * j) → 1 / (1 + s / 2) < ‖S'.χ (j + 1) i z‖} :=
  by
  subst hΛ
  have r1 : 1 < 1 + s / 2 := by linarith
  rintro z ⟨h1, h2⟩
  have hk : κ % n (l * j) % n (l * j) = κ % n (l * j) := Nat.mod_mod _ _
  refine ⟨?_, fun i hi hiκ => ?_⟩
  · refine
      (S'.low_iff (Nat.mod_lt κ (hn (l * j))) (X.ext (l * j) (κ % n (l * j))) s0 r1
            (by linarith)).2
        fun h3 => ?_
    rw [← dn_congr X hk] at h1
    exact ((mem_ext (X.ext _ _)).1 h1 h3).trans_le hO
  · have h3 := h2 i hiκ
    have h4 : z ∉ Bs c n (l * j + l) i := fun h => h3 (Or.inl h)
    refine S'.high hi (X.ext (l * j + l) i) s0 r1 h4 (hI.trans_le ?_)
    by_contra! h5
    exact h3 ((mem_ext (X.ext _ _)).2 fun _ => h5)
end

end MLC.Bus
