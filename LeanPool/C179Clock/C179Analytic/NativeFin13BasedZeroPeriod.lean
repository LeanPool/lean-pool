/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.NativeFin13StemLifts
public import LeanPool.C179Clock.C179Analytic.NativeHeightZeroLogPeriod
import LeanPool.C179Clock.C179Analytic.NativePrivateStemPathLift
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Native Fin13 Based Zero Period

Support for the physical clock synchronization theorem. -/

open Complex Filter Matrix Metric Set
open scoped MatrixGroups Topology UpperHalfPlane unitInterval

namespace C179Analytic

private theorem lift_stem_exponent (E : C(I, ℂ)) (hE : ∀ t, E t ≠ 0)
    (a : ℂ) (ha : exp a = E 0) :
    ∃ L : C(I, ℂ), L 0 = a ∧ ∀ t, exp (L t) = E t := by
  let d : C(I, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨E t, hE t⟩, E.continuous.subtype_mk _⟩
  have hfit : d 0 = ⟨exp a, exp_ne_zero a⟩ := Subtype.ext ha.symm
  obtain ⟨L, hL, hStart⟩ := StemReplay.exists_path_lifts Complex.isCoveringMap_exp d a hfit
  exact ⟨L, hStart, fun t => congrArg Subtype.val (congrFun hL t)⟩

private theorem exists_common_zero_circle (F : Set ℂ) (hF : F.Finite)
    (δ : Fin 13 → ℝ) (hδ : ∀ j, 0 < δ j) :
    ∃ r : ℝ, 0 < r ∧ (∀ θ : ℝ, circleMap 0 r θ ∉ F) ∧ ∀ j, r < δ j := by
  have hFin : IsClosed (F \ {0}) := (hF.subset sdiff_subset).isClosed
  have hNear : {z : ℂ | z ∈ (F \ {0})ᶜ ∧ ∀ j, ‖z‖ < δ j} ∈ 𝓝 (0 : ℂ) := by
    have hAvoid : (F \ {0})ᶜ ∈ 𝓝 (0 : ℂ) := hFin.isOpen_compl.mem_nhds (by simp)
    have hRadii (j : Fin 13) : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < δ j := by
      filter_upwards [ball_mem_nhds (0 : ℂ) (hδ j)] with z hz
      exact (dist_zero_right z) ▸ (mem_ball.mp hz)
    filter_upwards [hAvoid, Filter.eventually_all.mpr hRadii]
    intro z hf hr
    exact ⟨hf, hr⟩
  have hBallExist := Metric.mem_nhds_iff.mp hNear
  let ρ := hBallExist.choose
  have hρ := hBallExist.choose_spec.1
  have hBall := hBallExist.choose_spec.2
  let r : ℝ := ρ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrρ : r < ρ := by dsimp [r]; linarith
  let z := circleMap 0 r
  have hzBall (θ : ℝ) : z θ ∈ ball 0 ρ := by
    rw [mem_ball, dist_zero_right, show z θ = circleMap 0 r θ from rfl,
      norm_circleMap_zero, abs_of_pos hr]
    exact hrρ
  have hzNonzero (θ : ℝ) : z θ ≠ 0 := circleMap_ne_center hr.ne'
  have hzAvoid (θ : ℝ) : z θ ∉ F := by
    intro hz
    exact (hBall (hzBall θ)).1 ⟨hz, hzNonzero θ⟩
  have hδSmall (j : Fin 13) : r < δ j := by
    have hj := (hBall (hzBall 0)).2 j
    rw [show z 0 = circleMap 0 r 0 from rfl, norm_circleMap_zero, abs_of_pos hr] at hj
    exact hj
  exact ⟨r, hr, hzAvoid, hδSmall⟩

private theorem sum_ne_zero_of_sq (x y : ℂ) (h : y ^ 2 = x ^ 2 - 1) : x + y ≠ 0 := by
  intro he
  have hprod : (x + y) * (x - y) = 1 := by
    calc
      _ = x ^ 2 - y ^ 2 := by ring
      _ = 1 := by rw [h]; ring
  rw [he, zero_mul] at hprod
  exact zero_ne_one hprod

private theorem continuous_wcircle_of_height
    (v : ℍ) (p : Fin 13 → ℍ) (z : ℝ → ℂ)
    (Lc Wc : Fin 13 → ℝ → ℂ) (hZCont : Continuous z)
    (hzNonzero : ∀ θ, z θ ≠ 0) (hLcCont : ∀ j, Continuous (Lc j))
    (hLcExp : ∀ j θ, exp (Lc j θ) =
      b1NativeHeightCosh v.re (p j) (z θ) + Wc j θ) :
    ∀ j, Continuous (Wc j) := by
  intro j
  have hLc := hLcCont j
  have hH : Continuous (fun θ => b1NativeHeightCosh v.re (p j) (z θ)) := by
    have hpim : ((p j).im : ℂ) ≠ 0 := ofReal_ne_zero.mpr (p j).im_ne_zero
    have hd : Continuous (fun θ => 2 * z θ * ((p j).im : ℂ)) :=
      (continuous_const.mul hZCont).mul continuous_const
    have hn : Continuous (fun θ =>
        (((v.re - (p j).re : ℝ) : ℂ)^2 + (z θ)^2 + ((p j).im : ℂ)^2)) :=
      (continuous_const.add (hZCont.pow 2)).add continuous_const
    exact hn.div hd (fun θ => mul_ne_zero (mul_ne_zero (by norm_num) (hzNonzero θ)) hpim)
  have hW : Wc j = fun θ => exp (Lc j θ) - b1NativeHeightCosh v.re (p j) (z θ) := by
    funext θ
    rw [hLcExp]
    ring
  rw [hW]
  exact (continuous_exp.comp hLc).sub hH

private theorem endpoint_log_difference
    {t₀ : ℂ} {s ℓ D : Fin 13 → ℂ}
    (J : Path (t₀, s, ℓ) (t₀, s, fun j => ℓ j + D j)) :
    ∀ j, (J 0).2.1 j = s j ∧ (J 1).2.1 j = s j ∧
      (J 0).2.2 j = ℓ j ∧ (J 1).2.2 j - (J 0).2.2 j = D j := by
  intro j
  have hW0 : (J 0).2.1 j = s j := congrArg (fun a => a.2.1 j) J.source
  have hW1 : (J 1).2.1 j = s j := congrArg (fun a => a.2.1 j) J.target
  have hL0 : (J 0).2.2 j = ℓ j := congrArg (fun a => a.2.2 j) J.source
  have hL1 : (J 1).2.2 j = ℓ j + D j := congrArg (fun a => a.2.2 j) J.target
  refine ⟨hW0, hW1, hL0, ?_⟩
  rw [hL0, hL1]
  ring

/-- One actual based zero circle, with the signs of the two local
logarithmic periods certified by the square roots at the stem endpoints. -/
public theorem native_B1_fin13_based_zero_period
    (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) (k : Fin 13 → Γ)
    (ha : ∀ j, v.re ≠ ((k j)⁻¹ • u).re)
    (s ℓ : Fin 13 → ℂ)
    (hs : ∀ j, s j ^ 2 = (b1NativeHeightCosh v.re ((k j)⁻¹ • u) (v.im : ℂ)) ^ 2 - 1)
    (hℓ : ∀ j, exp (ℓ j) = b1NativeHeightCosh v.re ((k j)⁻¹ • u) (v.im : ℂ) + s j) :
    let p : Fin 13 → ℍ := fun j => (k j)⁻¹ • u
    let site : Fin 13 ⊕ Fin 13 → ℍ := Sum.elim p p
    let center : Fin 13 ⊕ Fin 13 → ℝ := Sum.elim (fun j => -(p j).im) (fun j => (p j).im)
    let hi : Fin 13 ⊕ Fin 13 → ℂ := fun j => ⟨center j, |v.re - (site j).re|⟩
    let lo : Fin 13 ⊕ Fin 13 → ℂ := fun j => ⟨center j, -|v.re - (site j).re|⟩
    let F : Set ℂ := insert 0 (range hi ∪ range lo)
    let H (j : Fin 13) (z : ℂ) := b1NativeHeightCosh v.re (p j) z
    let R (j : Fin 13) (z : ℂ) := H j z ^ 2 - 1
    let Q (j : Fin 13) := b1NativeHeightRegularization v.re (p j)
    let t₀ : ℂ := (v.im : ℂ)
      ∃ (signs : Fin 13 → Bool) (r : ℝ) (S : Fin 13 → ℂ → ℂ)
        (stem : C(I, ℂ)) (roots : Fin 13 → C(I, ℂ)),
        0 < r ∧ stem 0 = t₀ ∧ stem 1 = circleMap 0 r 0 ∧
        (∀ t : I, stem t ∉ F) ∧
        (∀ j, AnalyticAt ℂ (S j) 0 ∧ S j 0 = Q j 0 ∧
          (∀ z, S j z ^ 2 = Q j z ^ 2 - z ^ 2) ∧
          roots j 0 = s j ∧ roots j 1 =
            (if signs j then S j (stem 1) / (stem 1) else -(S j (stem 1) / (stem 1)))) ∧
        (∀ j (t : I), roots j t ≠ 0 ∧ roots j t ^ 2 = R j (stem t)) ∧
          ∃ P : Path t₀ t₀, (∀ t : I, P t ∉ F) ∧
            ∃ W L : Fin 13 → C(I, ℂ),
              (∀ j, W j 0 = s j ∧ W j 1 = s j ∧ L j 0 = ℓ j ∧
                L j 1 - L j 0 = if signs j then -(2 * (Real.pi : ℂ) * Complex.I)
                  else 2 * (Real.pi : ℂ) * Complex.I) ∧
              ∀ j (t : I), W j t ≠ 0 ∧ W j t ^ 2 = R j (P t) ∧
                exp (L j t) = H j (P t) + W j t := by
  intro p site center hi lo F H R Q t₀
  change (∀ j, s j ^ 2 = R j t₀) at hs
  change (∀ j, exp (ℓ j) = H j t₀ + s j) at hℓ
  obtain ⟨hF, hExact, _, hStarts, hStems⟩ :=
    native_B1_fin13_forbidden_and_stem_lifts Γ u v k ha
  change (∀ z : ℂ, z ∉ F ↔ z ≠ 0 ∧ ∀ j, R j z ≠ 0) at hExact
  choose S hSA hS0 hSsq δ hδ hLocal using fun j : Fin 13 =>
    native_heightCosh_local_log_period_at_zero v.re (p j)
  have hQbind (j : Fin 13) (z : ℂ) (hn : z ≠ 0) : z * H j z = Q j z :=
    (native_heightCosh_local_regularization_at_zero v.re (p j)).2.2.2.1 z hn
  obtain ⟨r, hr, hzAvoid, hδSmall⟩ := exists_common_zero_circle F hF δ hδ
  let z := circleMap 0 r
  have hzNonzero (θ : ℝ) : z θ ≠ 0 := circleMap_ne_center hr.ne'
  let b := z 0
  have hPExist := hStems b (hzAvoid 0)
  let Pstem := hPExist.choose
  have hStemAvoid := hPExist.choose_spec.1
  have hWExist := hPExist.choose_spec.2 s hs
  let Wstem := hWExist.choose
  have hStemZero := hWExist.choose_spec.1
  have hStemValues := hWExist.choose_spec.2
  let Es (j : Fin 13) (t : I) := H j (Pstem t) + Wstem j t
  have hEs (j : Fin 13) (t : I) : Es j t ≠ 0 :=
    sum_ne_zero_of_sq _ _ (hStemValues j t).2
  have contH (j : Fin 13) : Continuous (fun t : I => H j (Pstem t)) := by
    have hb : ((p j).im : ℂ) ≠ 0 := ofReal_ne_zero.mpr (p j).im_ne_zero
    have hP : Continuous (fun t : I => Pstem t) := Pstem.continuous
    have hDen : Continuous (fun t : I => 2 * Pstem t * ((p j).im : ℂ)) :=
      (continuous_const.mul hP).mul continuous_const
    have hNum : Continuous (fun t : I =>
        (((v.re - (p j).re : ℝ) : ℂ)^2 + (Pstem t)^2 + ((p j).im : ℂ)^2)) :=
      (continuous_const.add (hP.pow 2)).add continuous_const
    exact hNum.div hDen (fun t => mul_ne_zero (mul_ne_zero (by norm_num)
      ((hExact (Pstem t)).mp (hStemAvoid t)).1) hb)
  let E (j : Fin 13) : C(I, ℂ) := ⟨Es j, (contH j).add (Wstem j).continuous⟩
  have hE0 (j : Fin 13) : exp (ℓ j) = E j 0 := by
    change exp (ℓ j) = H j (Pstem 0) + Wstem j 0
    rw [Pstem.source, hStemZero]
    exact hℓ j
  choose Lstem hLS0 hLSExp using fun j => lift_stem_exponent (E j) (hEs j) (ℓ j) (hE0 j)
  choose Lplus Lminus hPlusC hMinusC hLocalExp hPlusD hMinusD using
    fun j => hLocal j r hr (hδSmall j)
  let U (j : Fin 13) (θ : ℝ) := S j (z θ) / z θ
  have hUSq (j : Fin 13) (θ : ℝ) : U j θ ^ 2 = R j (z θ) := by
    have hS : S j (z θ) ^ 2 = Q j (z θ) ^ 2 - (z θ) ^ 2 := hSsq j _
    unfold U
    rw [div_pow, hS, ← hQbind j _ (hzNonzero θ), mul_pow, sub_div,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 (hzNonzero θ)), div_self (pow_ne_zero 2 (hzNonzero θ))]
  have hStemMatch (j : Fin 13) : Wstem j 1 = U j 0 ∨ Wstem j 1 = -U j 0 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [(hStemValues j 1).2, Pstem.target, hUSq]
  classical
  let sign (j : Fin 13) : Bool := decide (Wstem j 1 = U j 0)
  let Wc (j : Fin 13) (θ : ℝ) := if sign j then U j θ else -U j θ
  let Lc (j : Fin 13) (θ : ℝ) := if sign j then Lplus j θ else Lminus j θ
  let D (j : Fin 13) := if sign j then -(2 * (Real.pi : ℂ) * Complex.I)
    else 2 * (Real.pi : ℂ) * Complex.I
  let K (j : Fin 13) := Lstem j 1 - Lc j 0
  let Lfix (j : Fin 13) (θ : ℝ) := Lc j θ + K j
  have hC0 (j : Fin 13) : Wc j 0 = Wstem j 1 := by
    by_cases hmatch : Wstem j 1 = U j 0
    · simp [Wc, sign, hmatch]
    · have he := (hStemMatch j).resolve_left hmatch
      rw [show Wc j 0 = -U j 0 by simp [Wc, sign, hmatch]]
      exact he.symm
  have hZE : z (2 * Real.pi) = z 0 := by
    simpa only [z, zero_add] using periodic_circleMap 0 r 0
  have hC1 (j : Fin 13) : Wc j (2 * Real.pi) = Wstem j 1 := by
    unfold Wc U; rw [hZE]; exact hC0 j
  have hLcExp (j : Fin 13) (θ : ℝ) : exp (Lc j θ) = H j (z θ) + Wc j θ := by
    have he := hLocalExp j θ
    by_cases hb : sign j
    · simp only [Lc, Wc, ite_eq_left hb]; exact he.1
    · simp only [Lc, Wc, ite_eq_right hb]; exact he.2.trans (sub_eq_add_neg _ _)
  have hDexp (j : Fin 13) : exp (D j) = 1 := by
    by_cases hb : sign j <;> simp [D, hb, exp_neg, exp_two_pi_mul_I]
  have hDdiff (j : Fin 13) : Lc j (2 * Real.pi) - Lc j 0 = D j := by
    by_cases hb : sign j
    · simp only [Lc, D, ite_eq_left hb]; exact hPlusD j
    · simp only [Lc, D, ite_eq_right hb]; exact hMinusD j
  have hKexp (j : Fin 13) : exp (K j) = 1 := by
    have hStem := hLSExp j 1
    change exp (Lstem j 1) = H j (Pstem 1) + Wstem j 1 at hStem
    rw [Pstem.target] at hStem
    change exp (Lstem j 1 - Lc j 0) = 1
    rw [exp_sub, hStem, ← hC0, ← hLcExp]
    exact div_self (exp_ne_zero _)
  have hFixExp (j : Fin 13) (θ : ℝ) : exp (Lfix j θ) = H j (z θ) + Wc j θ := by
    unfold Lfix; rw [exp_add, hKexp, mul_one, hLcExp]
  have hFix0 (j : Fin 13) : Lfix j 0 = Lstem j 1 := by unfold Lfix K; ring
  have hFix1 (j : Fin 13) : Lfix j (2 * Real.pi) = Lstem j 1 + D j := by
    rw [← hDdiff]; unfold Lfix K; ring
  have hWCVal (j : Fin 13) (θ : ℝ) : Wc j θ ≠ 0 ∧ Wc j θ ^ 2 = R j (z θ) := by
    have hs' : Wc j θ ^ 2 = R j (z θ) := by
      unfold Wc; split <;> simp only [neg_sq, hUSq]
    refine ⟨fun he => ((hExact (z θ)).mp (hzAvoid θ)).2 j ?_, hs'⟩
    rw [← hs', he, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hZCont : Continuous z := by
    rw [show z = (fun θ : ℝ => (r : ℂ) * exp ((θ : ℂ) * Complex.I)) from funext (circleMap_zero r)]
    have hrot : Continuous (fun θ : ℝ => (θ : ℂ) * Complex.I) :=
      continuous_ofReal.mul continuous_const
    exact continuous_const.mul (continuous_exp.comp hrot)
  -- The periods theorem supplies analytic S at zero. On the circle the
  -- actual chosen exponents already have continuous log lifts, so recover
  -- continuity of Wc from exp(Lc)-H, with no new neighborhood assumption.
  have hLcCont (j : Fin 13) : Continuous (Lc j) := by
    by_cases hb : sign j
    · simp only [Lc, ite_eq_left hb]; exact hPlusC j
    · simp only [Lc, ite_eq_right hb]; exact hMinusC j
  have hWcCont : ∀ j, Continuous (Wc j) := continuous_wcircle_of_height v p z Lc Wc hZCont
    hzNonzero hLcCont (fun j θ => by simpa [H] using hLcExp j θ)
  let cset : Set (ℂ × ((Fin 13 → ℂ) × (Fin 13 → ℂ))) :=
    {a | a.1 ∉ F ∧ ∀ j, a.2.1 j ≠ 0 ∧ a.2.1 j ^ 2 = R j a.1 ∧
      exp (a.2.2 j) = H j a.1 + a.2.1 j}
  let term (j : Fin 13) := ℓ j + D j
  let bend (j : Fin 13) := Lstem j 1 + D j
  let q (j : Fin 13) := Wstem j 1
  have stems (shift : Fin 13 → ℂ) (hshift : ∀ j, exp (shift j) = 1) :
      JoinedIn cset (t₀, s, fun j => ℓ j + shift j)
        (b, q, fun j => Lstem j 1 + shift j) := by
    let f (t : I) := (Pstem t, (fun j => Wstem j t), fun j => Lstem j t + shift j)
    have hf : Continuous f := Pstem.continuous.prodMk ((continuous_pi (fun j => (Wstem
      j).continuous)).prodMk
      (continuous_pi (fun j => (Lstem j).continuous.add continuous_const)))
    refine ⟨⟨⟨f, hf⟩, ?_, ?_⟩, ?_⟩
    · exact Prod.ext Pstem.source (Prod.ext (funext hStemZero)
        (funext (fun j => congrArg (fun a => a + shift j) (hLS0 j))))
    · exact Prod.ext Pstem.target rfl
    · intro t
      refine ⟨hStemAvoid t, fun j => ⟨(hStemValues j t).1, (hStemValues j t).2, ?_⟩⟩
      change exp (Lstem j t + shift j) = Es j t
      rw [exp_add, hshift, mul_one]
      exact hLSExp j t
  have forward : JoinedIn cset (t₀, s, ℓ) (b, q, fun j => Lstem j 1) := by
    simpa only [add_zero] using stems (fun _ => 0) (fun _ => exp_zero)
  have backward : JoinedIn cset (b, q, bend) (t₀, s, term) := (stems D hDexp).symm
  have arc : JoinedIn cset (b, q, fun j => Lstem j 1) (b, q, bend) := by
    let θ (t : I) := 2 * Real.pi * (t : ℝ)
    have hθ : Continuous θ := continuous_const.mul continuous_subtypeVal
    have hθ₀ : θ 0 = 0 := by simp [θ]
    have hθ₁ : θ 1 = 2 * Real.pi := by simp [θ]
    let f (t : I) := (z (θ t), (fun j => Wc j (θ t)), fun j => Lfix j (θ t))
    have hf : Continuous f := (hZCont.comp hθ).prodMk
      ((continuous_pi (fun j => (hWcCont j).comp hθ)).prodMk
        (continuous_pi (fun j => ((hLcCont j).add continuous_const).comp hθ)))
    refine ⟨⟨⟨f, hf⟩, ?_, ?_⟩, ?_⟩
    · exact Prod.ext (by change z (θ 0) = b; rw [hθ₀])
        (Prod.ext (funext (fun j => by change Wc j (θ 0) = q j; rw [hθ₀, hC0]))
          (funext (fun j => by change Lfix j (θ 0) = Lstem j 1; rw [hθ₀, hFix0])))
    · exact Prod.ext (by change z (θ 1) = b; rw [hθ₁, hZE])
        (Prod.ext (funext (fun j => by change Wc j (θ 1) = q j; rw [hθ₁, hC1]))
          (funext (fun j => by change Lfix j (θ 1) = bend j; rw [hθ₁, hFix1])))
    · exact fun t => ⟨hzAvoid _, fun j => ⟨(hWCVal j _).1, (hWCVal j _).2, hFixExp j _⟩⟩
  have hJoin := forward.trans (arc.trans backward)
  let J := hJoin.somePath
  have hJ := hJoin.somePath_mem
  let P : Path t₀ t₀ := J.map continuous_fst
  let W (j : Fin 13) : C(I, ℂ) := ⟨fun t => (J t).2.1 j,
    (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp J.continuous))⟩
  let L (j : Fin 13) : C(I, ℂ) := ⟨fun t => (J t).2.2 j,
    (continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp J.continuous))⟩
  have hEnd : ∀ j, W j 0 = s j ∧ W j 1 = s j ∧ L j 0 = ℓ j ∧
      L j 1 - L j 0 = D j := by
    simpa [W, L] using (endpoint_log_difference (J := J))
  refine ⟨sign, r, S, Pstem.toContinuousMap, Wstem, hr, Pstem.source, Pstem.target,
    hStemAvoid, ?_, hStemValues, P, fun t => (hJ t).1, W, L, hEnd, fun j t => (hJ t).2 j⟩
  intro j
  refine ⟨hSA j, hS0 j, hSsq j, hStemZero j, ?_⟩
  change Wstem j 1 = (if sign j then S j (Pstem 1) / Pstem 1 else -(S j (Pstem 1) / Pstem 1))
  rw [Pstem.target]
  exact (hC0 j).symm

end C179Analytic
