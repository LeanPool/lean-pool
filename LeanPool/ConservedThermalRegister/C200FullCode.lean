/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200NativeOuter

/-! # Quantitative near-capacity coding on the original true thermal experiment -/

@[expose] public section

namespace C200.Coding
open C200.Entropy.Pulse C200.Physical U3 Finset Real Polynomial
open scoped ENNReal
noncomputable section

/-- Join the observable original-specimen decoder to the actual constructed inner
book and digit-table certificate, uniformly over messages. The field can be any
finite field large enough to seat distinct RS nodes. The last finite conditions
are arithmetic block/field budgets, not supplied encoders, decoders or joint laws. -/
theorem certified_physical_code {R k : ℕ} {u T : Fin R → ℝ} (hT : ∀ j, 0 < T j)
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
                          ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
                            n ≤ Fintype.card F →
                              (Fintype.card F : ℝ) ≤ Real.exp (r * L) →
                                ∀ {X : Type} [Fintype X] (q : Fin R → X → ℚ)
                                  (_qp : ∀ j x, 0 ≤ q j x) (_qn : ∀ j, ∑ x, q j x = 1)
                                  (e : X → ℤ) (w : Fin R → ℤ → ℝ≥0∞)
                                  (_wp : ∀ j x, w j x ≤ thermalSite (u j) (T j) x)
                                  (_wq : ∀ j x, w j x ≤ epush (fun a => posRat (q j a)) e x)
                                  (_eps :
                                    2 * (1 - ((∏ j, ∑' x, w j x) ^ L).toReal) ≤
                                      Real.exp (-τ * L)),
                                  ∃ enc : F[X] → Fin d → Bool,
                                    ∃ dec : (Fin (k + 1) → G d) → F[X],
                                      ∀ msg : F[X],
                                        msg.natDegree < k₀ →
                                          (∑' x : Fin d → Fin R → ℤ,
                                              if
                                                  dec (exportCharge blank read (enc msg) x) ≠
                                                    msg then
                                                thermalGrid R d u T x
                                              else 0) ≤
                                            ee (-(d : ℝ)) + ee (-(a * γ / 4) * d) :=
  by
  classical
  obtain ⟨a, ha, L₁, inner⟩ := certified_inner hT P hB hpτ hτ
  obtain ⟨d₀, carry⟩ := true_carry_cube u T hT
  refine ⟨a, ha, max L₁ (2 * Real.log 2 / (a * γ)), d₀, ?_⟩
  intro t n b k₀ z L d large hd width count span radius F field deq fin nodes size X finx q qp
    qn e w wp wq eps
  let m := Fintype.card F
  let Q := finiteReport R k L q e blank read
  let A := fun s => topList ⌈Real.exp ((L : ℝ) * B)⌉₊ (fun z => Q (packReports s z))
  let H := vectorWindow k (d ^ 2) (weightAt L L) (weightAt L (L - 1))
  let W := rivalTable Q A H
  let c := scannedBook L W (2 * m)
  let keep := retained W c ((2 * (m : ℚ) - 1) * (∑ v, W v) / (Fintype.card (G L) : ℚ))
  obtain ⟨enough, good⟩ :=
    inner t d m Fintype.card_pos size ((le_max_left ..).trans large) width q qp qn e w wp wq
      eps (weightAt L L) (weightAt L (L - 1))
  obtain ⟨sym, hsy⟩ := Function.Embedding.exists_of_card_le_finset (α := F) (s := keep) enough
  let back := Function.invFun sym
  have hbk : Function.LeftInverse back sym := Function.leftInverse_invFun sym.injective
  obtain ⟨points⟩ :=
    Function.Embedding.nonempty_of_card_le (α := Fin n) (β := F) (by simpa using nodes)
  refine
    ⟨(fun msg => placed b (fun i => c (sym (msg.eval (points i))))),
      (fun y => readPolynomial k₀ z (fun i => points i) c A back y), ?_⟩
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
    have g := (good (sym v) (hsy ⟨v, rfl⟩)).1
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
