/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200SymbolMaps
public import LeanPool.ConservedThermalRegister.C200FullCode

/-! # Executable binary outer receiver on the original true thermal experiment -/

@[expose] public section

namespace C200.Coding
open C200.Entropy.Pulse C200.Physical U3 Finset Real Polynomial
open Resource.Binary
open scoped ENNReal
noncomputable section

/-- Retain the zero supplied by the field when the alphabet is a vector type. -/
abbrev binaryFieldZero {F : Type*} [Field F] : Zero F :=
  inferInstance

/-- Original site law, deterministic outer nodes and retained-symbol injections,
and the implemented polynomial-basis binary decoder. The hard decisions come only
from actual exported addresses. The operation bound in binaryDecode_spec is separate
from the inner table and from this maximal true-law error bound. -/
theorem certified_binary_outer_code {R k : ℕ} {u T : Fin R → ℝ} (hT : ∀ j, 0 < T j)
    {blank : Fin R} {read : Fin (k + 1) → Fin R} {B r τ γ : ℝ}
    (P : TypicalParams u T blank read B) (hB : 0 ≤ B) (hpτ : 0 < τ)
    (hτ : r + B + 2 * τ ≤ Real.log 2) (hg : 0 < γ) :
    ∃ a : ℝ,
      0 < a ∧
        ∃ L₀ : ℝ,
          ∃ d₀ : ℕ,
            ∀ (t n b k₀ z : ℕ),
              let L := t * P.n
              let d := n * L + b
              L₀ ≤ L →
                d₀ ≤ d →
                  8 * (k + 1 : ℕ) * Real.log ((d : ℝ) + 1) ≤ τ * L →
                    γ * n ≤ (z + 1 : ℕ) →
                      (d : ℝ) ≤ 2 * (L : ℝ) * n →
                        k₀ + 2 * z ≤ n →
                          ∀ (w₀ : ℕ) (hw : 0 < w₀) (space : n ≤ 2 ^ w₀)
                            (_size : ((2 ^ w₀ : ℕ) : ℝ) ≤ Real.exp (r * L)),
                            let F := Word w₀
                            letI := wordField hw
                            ∀ {X : Type} [Fintype X] (q : Fin R → X → ℚ)
                              (_qp : ∀ j x, 0 ≤ q j x) (_qn : ∀ j, ∑ x, q j x = 1) (e : X → ℤ)
                              (w : Fin R → ℤ → ℝ≥0∞)
                              (_wp : ∀ j x, w j x ≤ thermalSite (u j) (T j) x)
                              (_wq : ∀ j x, w j x ≤ epush (fun a => posRat (q j a)) e x)
                              (_eps :
                                2 * (1 - ((∏ j, ∑' x, w j x) ^ L).toReal) ≤
                                  Real.exp (-τ * L)),
                              ∃ enc : F[X] → Fin d → Bool,
                                ∃ hard : (Fin (k + 1) → G d) → Fin n → F,
                                  ∀ msg : F[X],
                                    msg.natDegree < k₀ →
                                      (∑' x : Fin d → Fin R → ℤ,
                                          if
                                              Resource.vpoly
                                                  (binaryDecode hw k₀ z (nodes space)
                                                      (hard
                                                        (exportCharge blank read (enc msg)
                                                          x))).1 ≠
                                                msg then
                                            thermalGrid R d u T x
                                          else 0) ≤
                                        ee (-(d : ℝ)) + ee (-(a * γ / 4) * d) :=
  by
  classical
  obtain ⟨a, ha, L₁, inner⟩ := certified_inner hT P hB hpτ hτ
  obtain ⟨d₀, carry⟩ := true_carry_cube u T hT
  refine ⟨a, ha, max L₁ (2 * Real.log 2 / (a * γ)), d₀, ?_⟩
  intro t n b k₀ z L d large hd width count span radius w₀ hw space size F X finx q qp qn e w
    wp wq eps
  let : Field F := wordField hw
  let : Zero F := binaryFieldZero
  let m := 2 ^ w₀
  let Q := finiteReport R k L q e blank read
  let A := fun s => topList ⌈Real.exp ((L : ℝ) * B)⌉₊ (fun z => Q (packReports s z))
  let H := vectorWindow k (d ^ 2) (weightAt L L) (weightAt L (L - 1))
  let W := rivalTable Q A H
  let c := scannedBook L W (2 * m)
  let keep := retained W c ((2 * (m : ℚ) - 1) * (∑ v, W v) / (Fintype.card (G L) : ℚ))
  obtain ⟨enough, good⟩ :=
    inner t d m (by positivity) size ((le_max_left ..).trans large) width q qp qn e w wp wq
      eps (weightAt L L) (weightAt L (L - 1))
  let sym := keptMap keep enough
  let back := backMap keep
  have hbk := back_left keep enough
  let points := nodes space
  let observer := fun (y : Fin (k + 1) → G d) i => readSymbol c A back i y
  refine ⟨(fun msg => placed b (fun i => c (sym (msg.eval (points i))))), observer, ?_⟩
  have out (y : Fin (k + 1) → G d) :
    Resource.vpoly (binaryDecode hw k₀ z points (observer y)).1 =
      readPolynomial k₀ z points c A back y :=
    by
    let rows : Fin n → F := observer y
    have binaryEq := (binaryDecode_spec hw k₀ z points rows).1
    have abstractEq := (Resource.outerDecode_spec k₀ z points rows).1
    have coefficients := binaryEq.trans abstractEq.symm
    have valueEq := congrArg (fun v : Vector F k₀ => Resource.vpoly v) coefficients
    have readback :=
      Resource.same_native_decoding (n := n) (L := L) (b := b) (k := k) (m := 2 * m) k₀ z
        points c A back y
    exact valueEq.trans readback.1
  change
    ∀ msg : F[X],
      _ →
        (∑' x,
            if
                Resource.vpoly
                    (binaryDecode hw k₀ z points (observer (exportCharge blank read _ x))).1 ≠
                  msg then
              _
            else _) ≤
          _
  simp_rw [out]
  intro msg degree
  let p := ee (-a * L)
  have hp : p ≤ 1 := by
    change ENNReal.ofReal (Real.exp _) ≤ 1; rw [← ENNReal.ofReal_one]
    exact
      ENNReal.ofReal_le_ofReal
        (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (Nat.cast_nonneg L)))
  have norm : (∑' y, directLaw R (k + 1) L u T (shared blank read) y) = 1 :=
    image_normalized _ (thermal_grid_law R L u T hT).1 _
  have per (v : F) :
    (∑ y,
        if rawBad c A H (sym v) y then directLaw R (k + 1) L u T (shared blank read) y
        else 0) ≤
      p :=
    by
    have g := (good (sym v) (kept_in keep enough v)).1
    have e1 (y) :
      ENNReal.ofReal
          (if rawBad c A H (sym v) y then
            (directLaw R (k + 1) L u T (shared blank read) y).toReal
          else 0) =
        (if rawBad c A H (sym v) y then directLaw R (k + 1) L u T (shared blank read) y
        else 0) :=
      by
      split <;>
        simp [ENNReal.ofReal_toReal
              (ne_top_of_tsum_ne_top (norm.trans_ne ENNReal.one_ne_top) y)]
    have nn (y) :
      0 ≤
        (if rawBad c A H (sym v) y then
          (directLaw R (k + 1) L u T (shared blank read) y).toReal
        else 0) :=
      by split <;> positivity
    have w' := ENNReal.ofReal_le_ofReal g
    change ENNReal.ofReal (∑ y, if rawBad c A H (sym v) y then _ else 0) ≤ p at w'
    rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => nn y)] at w'
    simpa only [e1] using w'
  have raw :=
    native_wb_error u T hT blank read (fun i => points i) points.injective k₀ z radius c A sym
      back hbk msg degree p hp per
  apply raw.trans (add_le_add (carry d hd) ?_)
  have logb : Real.log 2 ≤ a * γ * L / 2 :=
    by
    have v := (div_le_iff₀ (mul_pos ha hg)).mp ((le_max_right ..).trans large)
    linarith only [v]
  have E := ENNReal.ofReal_le_ofReal (outer_exponent ha hg L n (z + 1) d logb count span)
  change _ ≤ ENNReal.ofReal _
  simpa only [p, ee, ENNReal.ofReal_mul (pow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) n),
    ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_pow (Real.exp_pos _).le,
    ENNReal.ofReal_ofNat] using E

end
end C200.Coding
