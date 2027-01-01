/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SatWords

/-! # `JuliaInputs` from [Jas26b, Propositions 3.1 and 12.1], as in Section 13.2

`ℓ w c` is the loop length (Definition 3.2) of the renormalization of `f_c` that belongs to the
word `w`. `SmallJulias` is Proposition 3.1(a), (c), `LoopLengths` is Proposition 12.1, both
for the components of satellite words. `juliaInputs` derives `JuliaInputs`: on the component `Q`
one has `c = ψ_H(μ(c))` (Lemma 2.7(a)), and `c = ψ_P(ξ e^{Z/k²})` for the parent `P` by (2.4).
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC
open MLC.SatFam

/--
**[Jas26b, Proposition 3.1(a), (c)]** at the parameters of the copy `w ++ [i]` other than the
root, for the renormalization of the word `w`, and for that of its parent. NEW (routine).
-/
structure SmallJulias (T : TuningData) (rot : T.P → ℝ) (μ : List T.P → T.P → ℂ → ℂ)
    (ℓ : List T.P → ℂ → ℝ) : Prop where
  self :
    ∀ w i,
      (∀ j ∈ w, T.satellite j) →
        T.satellite i →
          ∀ a : ℤ,
            rot i = a / T.period i →
              ∀ c ∈ Subtype.val '' T.copy (w ++ [i]),
                c ≠ T.root (w ++ [i]) →
                  Bound.SmallJulia (Bound.quad c (T.wordPeriod w)) 1 (T.period i) a
                    (μ w i c) (ℓ w c)
  parent :
    ∀ v j i,
      (∀ h ∈ v, T.satellite h) →
        T.satellite j →
          T.satellite i →
            ∀ a : ℤ,
              rot i = a / T.period i →
                ∀ c ∈ Subtype.val '' T.copy (v ++ [j] ++ [i]),
                  c ≠ T.root (v ++ [j] ++ [i]) →
                    Bound.SmallJulia (Bound.quad c (T.wordPeriod v)) (T.period j)
                      (T.period i) a (μ (v ++ [j]) i c) (ℓ v c)
  /-- Section 3.2: for `f_c` itself the loop length is `0` -/
  nil : ∀ c ∈ M, ℓ [] c = 0

/--
**[Jas26b, Proposition 12.1]** for the charts `ψ w` of the components of satellite words. NEW,
PROVED where used (`loopLengths`). `p` bounds the denominators of the chain.
-/
def LoopLengths (T : TuningData) (ψ : List T.P → ℂ → ℂ) (ℓ : List T.P → ℂ → ℝ) (Cs : ℝ) :
    Prop :=
  ∃ p₀ : ℕ,
    ∀ p : ℕ,
      p₀ ≤ p →
        ∀ w,
          w ≠ [] →
            (∀ i ∈ w, T.satellite i) →
              (∀ i ∈ w, T.period i ≤ p) →
                ∀ (δ : ℝ) (ζ μ : ℂ),
                  1 / p ≤ δ →
                    δ ≤ 1 →
                      ‖ζ‖ = 1 →
                        δ ≤ ‖1 - ζ‖ →
                          ‖μ - ζ‖ < Bound.Bd p δ ^ (-Cs) →
                            ψ w μ ∈ Subtype.val '' T.copy w →
                              ψ w μ ≠ T.root w → ℓ w (ψ w μ) ≤ Bound.Bd p δ ^ Cs

/-- a deeper copy does not contain the root of a shallower one -/
lemma ne_root {T : TuningData} [T.Quarter] {w : List T.P} {i : T.P} {c : ℂ}
    (hc : c ∈ Subtype.val '' T.copy (w ++ [i])) : c ≠ T.root w :=
  by
  rintro rfl
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hc
  have h1 : T.comp (w ++ [i]) x = T.comp w ⟨1 / 4, quarter_mem_M⟩ := Subtype.ext hx
  rw [Prim.comp_snoc] at h1
  have h2 := congrArg Subtype.val (T.comp_injective w h1)
  exact T.quarter_notMem i x h2

lemma copy_sub {T : TuningData} (v u : List T.P) :
    Subtype.val '' T.copy (v ++ u) ⊆ (Subtype.val '' T.copy v : Set ℂ) :=
  image_mono (T.copy_append_subset v u)

/-- `rot i = a/q` with `a ≠ 0` -/
lemma rot_eq {T : TuningData} {rot : T.P → ℝ} (L : SatLink T rot) {i : T.P}
    (hi : T.satellite i) : ∃ a : ℤ, rot i = a / T.period i ∧ a ≠ 0 :=
  by
  have hq := T.two_le_period i
  have hq0 : (T.period i : ℝ) ≠ 0 := by exact_mod_cast (show T.period i ≠ 0 by omega)
  have h := (L.prim i hi).pow_eq_one
  rw [Chart.e, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff] at h
  obtain ⟨a, ha⟩ := h
  have h1 : (T.period i : ℂ) * rot i = a :=
    by
    have : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    refine mul_right_cancel₀ this ?_
    linear_combination ha
  have h2 : (T.period i : ℝ) * rot i = a := by exact_mod_cast h1
  refine ⟨a, by rw [← h2]; field_simp, ?_⟩
  rintro rfl
  have h3 : rot i = 0 := by simpa [hq0] using h2
  have h4 := L.prim i hi
  rw [h3, show Chart.e 0 = 1 by simp [Chart.e]] at h4
  have := h4.unique IsPrimitiveRoot.one
  omega

lemma Prim.wordPeriod_pre' {T : TuningData} (l : ℕ → T.P) (k : ℕ) :
    T.wordPeriod (T.pre l k) = T.lvlPeriod l k := by
  induction k with
  | zero => simp [TuningData.pre, TuningData.wordPeriod, TuningData.lvlPeriod]
  | succ k ih => rw [T.lvlPeriod_succ, ← ih, ← Prim.wordPeriod_snoc]; simp [TuningData.pre,
      List.range_succ]

/-- a primitive root of unity of order `k ≥ 2` is `e(t)` with `1/k ≤ |t| ≤ 1/2` -/
lemma exists_angle {ξ : ℂ} {k : ℕ} (hk : 2 ≤ k) (h : IsPrimitiveRoot ξ k) :
    ∃ t : ℝ, ξ = Bound.e t ∧ 1 / k ≤ |t| ∧ |t| ≤ 1 / 2 :=
  by
  have hk0 : (0 : ℝ) < k := by positivity
  have h1 : ‖ξ‖ = 1 := h.norm'_eq_one (by omega)
  have hpi := Real.pi_pos
  have h2 : ξ = Bound.e (arg ξ / (2 * π)) :=
    by
    have := Complex.norm_mul_exp_arg_mul_I ξ
    rw [h1, ofReal_one, one_mul] at this
    rw [Bound.e, ← this, Complex.arg_exp_mul_I,
      (toIocMod_eq_self _).2
        (by simpa [two_mul, ← sub_eq_add_neg] using Complex.arg_mem_Ioc ξ)]
    congr 1; push_cast; field_simp
  refine ⟨arg ξ / (2 * π), h2, ?_, ?_⟩
  · have h3 := h.pow_eq_one
    rw [h2, Bound.e, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff] at h3
    obtain ⟨a, ha⟩ := h3
    set t := arg ξ / (2 * π)
    have h4 : (k : ℂ) * (t : ℂ) = a :=
      mul_right_cancel₀ Complex.two_pi_I_ne_zero (by linear_combination ha)
    have h5 : (k : ℝ) * t = a := by exact_mod_cast h4
    have ha0 : a ≠ 0 := by
      rintro rfl
      have : t = 0 := by simpa [hk0.ne'] using h5
      rw [h2, this, show Bound.e 0 = 1 by simp [Bound.e]] at h
      have := h.unique IsPrimitiveRoot.one
      omega
    have h6 : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha0
    rw [div_le_iff₀ hk0, ← abs_of_pos hk0, ← abs_mul, mul_comm, h5]; exact h6
  · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), div_le_iff₀ (by positivity)]
    linarith [Complex.abs_arg_le_pi ξ]

end MLC
