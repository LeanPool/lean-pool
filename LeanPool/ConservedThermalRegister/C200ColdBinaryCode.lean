/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ActualIO
public import LeanPool.ConservedThermalRegister.C200BinaryNative

/-! # One concrete cold, binary, observed code on the original common-blank experiment -/

@[expose] public section

namespace C200.Coding
open C200.Entropy.Pulse C200.Physical U3 Finset Real Polynomial
open Resource.Binary Resource InnerScan InnerBits
open scoped ENNReal
noncomputable section

private theorem wordZero_eq_fieldZero {w : ℕ} (hw : 0 < w) :
    (inferInstance : Zero (Word w)) = @binaryFieldZero (Word w) (wordField hw) :=
  by
  change Zero.mk (0 : Word w) = Zero.mk (zeroWord w)
  congr 1
  ext i
  simp [zeroWord]

/-- The original thermal maximal-error guarantee for the *named* concrete
inner constructor, finite-field injection, globally observable hard decisions and
binary polynomial decoder. The size witness is a proof for the actual kept set;
there are no existentially supplied encoder, observer, field inverse, or digit PMF. -/
theorem cold_binary_code {R k : ℕ} {u T : Fin R → ℝ} (hT : ∀ j, 0 < T j)
    (name : Fin R → ℕ → Box) {blank : Fin R} {read : Fin (k + 1) → Fin R} (num den : ℕ)
    (denp : 0 < den) {r τ γ : ℝ}
    (P : TypicalParams u T blank read ((num : ℝ) / den * Real.log 2)) (hpτ : 0 < τ)
    (hτ : r + (num : ℝ) / den * Real.log 2 + 2 * τ ≤ Real.log 2) (hg : 0 < γ) :
    ∃ a : ℝ,
      0 < a ∧
        ∃ L₀ : ℝ,
          ∃ d₀ : ℕ,
            ∀ t n b k₀ z : ℕ,
              let L := t * P.n
              let d := n * L + b
              L₀ ≤ L →
                d₀ ≤ d →
                  8 * (k + 1 : ℕ) * Real.log ((d : ℝ) + 1) ≤ τ * L →
                    γ * n ≤ (z + 1 : ℕ) →
                      (d : ℝ) ≤ 2 * (L : ℝ) * n →
                        k₀ + 2 * z ≤ n →
                          ∀ (w₀ : ℕ) (hw : 0 < w₀) (space : n ≤ 2 ^ w₀),
                            ((2 ^ w₀ : ℕ) : ℝ) ≤ Real.exp (r * L) →
                              ∀ prec : ℕ,
                                ColdOK u T τ L name prec →
                                  let tab :=
                                    (coldMachine L k (2 ^ w₀) name prec blank read num den d
                                        (weightAt L L) (weightAt L (L - 1))).1
                                  let F := Word w₀
                                  letI := wordField hw
                                  ∃ room : 2 ^ w₀ ≤ tab.kept.card,
                                    ∀ msg : F[X],
                                      msg.natDegree < k₀ →
                                        let enc :=
                                          placeBuf b
                                            (fun i : Fin n =>
                                              tab.centers[keptMap tab.kept room
                                                  (msg.eval (nodes space i))])
                                        let hard := fun (y : Fin (k + 1) → G d) i =>
                                          observedSymbol (b := b) tab (backMap tab.kept)
                                            (observedBuf y).1 i
                                        (∑' x : Fin d → Fin R → ℤ,
                                            if
                                                Resource.vpoly
                                                    (binaryDecode hw k₀ z (nodes space)
                                                        (hard
                                                          (exportCharge blank read enc
                                                            x))).1 ≠
                                                  msg then
                                              thermalGrid R d u T x
                                            else 0) ≤
                                          ee (-(d : ℝ)) + ee (-(a * γ / 4) * d) :=
  by
  classical
  let B : ℝ := (num : ℝ) / den * Real.log 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨a, ha, L₁, inner⟩ := certified_inner hT P hB hpτ hτ
  obtain ⟨d₀, carry⟩ := true_carry_cube u T hT
  refine ⟨a, ha, max L₁ (2 * Real.log 2 / (a * γ)), d₀, ?_⟩
  intro t n b k₀ z L d large hd width count span radius w₀ hw space size prec ok tab F
  let : Field F := wordField hw
  let originalZero : Zero F := inferInstanceAs (Zero (Word w₀))
  let m := 2 ^ w₀
  let q := coldRows name prec
  let Q := finiteReport R k L q site blank read
  let A := fun s => topList ⌈Real.exp ((L : ℝ) * B)⌉₊ (fun z => Q (packReports s z))
  let H := vectorWindow k (d ^ 2) (weightAt L L) (weightAt L (L - 1))
  let W := rivalTable Q A H
  let c := scannedBook L W (2 * m)
  let keep := retained W c ((2 * (m : ℚ) - 1) * (∑ v, W v) / (Fintype.card (G L) : ℚ))
  have qp (j : Fin R) (x : Sites prec) : 0 ≤ q j x := by dsimp [q, coldRows]; positivity
  obtain ⟨enough, good⟩ :=
    inner t d m (by positivity) size ((le_max_left ..).trans large) width q qp ok.norm site
      (coldCommon name prec) ok.le_true ok.le_finite ok.error (weightAt L L)
      (weightAt L (L - 1))
  have tabEq :
    tab =
      build L k m (coldTicks name prec) site blank read num den (d ^ 2) (weightAt L L)
        (weightAt L (L - 1)) :=
    measuredBuild_same ..
  have impl :=
    build_exact (coldTicks name prec) (fun _ => prec) (coldTicks_mass ok) site blank read num
      den (d ^ 2) denp (show 0 < m by positivity) (weightAt L L) (weightAt L (L - 1))
  change
    (∀ i : Fin (2 * m), _[i] = c i) ∧
      _ = keep ∧ (∀ v, decideBlock _ v = hardIndex c A H v) at impl
  have cen : ∀ i : Fin (2 * m), tab.centers[i] = c i := tabEq ▸ impl.1
  have kp : tab.kept = keep := tabEq ▸ impl.2.1
  have block : ∀ v, decideBlock tab v = hardIndex c A H v := tabEq ▸ impl.2.2
  have room : 2 ^ w₀ ≤ tab.kept.card := kp ▸ enough
  let sym := keptMap tab.kept room
  let back := backMap tab.kept
  have hbk := back_left tab.kept room
  let points := nodes space
  let observer := fun (y : Fin (k + 1) → G d) i =>
    let : Zero F := originalZero
    observedSymbol (b := b) tab back (observedBuf y).1 i
  refine ⟨room, ?_⟩
  have out (y : Fin (k + 1) → G d) :
    Resource.vpoly (binaryDecode hw k₀ z points (observer y)).1 =
      readPolynomial k₀ z points c A back y :=
    by
    have oldRead :
      observer y =
        (let : Zero F := originalZero;
        fun i => readSymbol c A back i y) :=
      by
      let : Zero F := originalZero
      exact funext (fun i => observedSymbol_eq tab back c A block i y)
    let : Zero F := binaryFieldZero
    have ob : observer y = fun i => readSymbol c A back i y :=
      by
      funext i
      have transport :=
        congrArg
          (fun zero : Zero F =>
            letI := zero;
            readSymbol c A back i y)
          (wordZero_eq_fieldZero hw)
      exact (congrFun oldRead i).trans transport
    rw [ob, (binaryDecode_spec ..).1, ← (Resource.outerDecode_spec ..).1]
    exact (Resource.same_native_decoding k₀ z points c A back y).1
  intro msg degree
  have placedEq :
    placeBuf b (fun i : Fin n => tab.centers[sym (msg.eval (points i))]) =
      placed b (fun i : Fin n => c (sym (msg.eval (points i)))) :=
    by rw [placeBuf_eq]; simp_rw [cen]
  change
    (∑' x,
        if
            Resource.vpoly
                (binaryDecode hw k₀ z points
                    (observer
                      (exportCharge blank read
                        (placeBuf b (fun i : Fin n => tab.centers[sym (msg.eval (points i))]))
                        x))).1 ≠
              msg then
          _
        else _) ≤
      _
  simp_rw [placedEq, out]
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
    have inside : sym v ∈ keep := kp ▸ kept_in tab.kept room v
    have g := (good (sym v) inside).1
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
