/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.NativeFin13BasedZeroPeriod
public import LeanPool.C179Clock.C179Analytic.NativeFin13BasedSignLoop
import LeanPool.C179Clock.C179Analytic.NativePrivateStemPathLift
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.Ring

/-! # Native Fin13 Period Conjugation

Support for the physical clock synchronization theorem. -/

open Complex Matrix Set
open scoped MatrixGroups Topology UpperHalfPlane unitInterval

namespace C179Analytic

private theorem inverse_quadratic (c w : ℂ) (hw : w ^ 2 = c ^ 2 - 1) :
    (c+w)*(c-w) = 1 := by
  calc
    _ = c^2 - w^2 := by ring
    _ = _ := by rw [hw]; ring

private theorem lift_exponent_along_path (E : C(I, ℂ)) (hE : ∀ t, E t ≠ 0)
    (a : ℂ) (ha : exp a = E 0) :
    ∃ L : C(I, ℂ), L 0 = a ∧ ∀ t, exp (L t) = E t := by
  let d : C(I, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨E t, hE t⟩, E.continuous.subtype_mk _⟩
  have hfit : d 0 = ⟨exp a, exp_ne_zero a⟩ := Subtype.ext ha.symm
  obtain ⟨L, hL, hStart⟩ := StemReplay.exists_path_lifts Complex.isCoveringMap_exp d a hfit
  exact ⟨L, hStart, fun t => congrArg Subtype.val (congrFun hL t)⟩

/-- A fixed reference period vector and the vector with exactly the chosen
index reversed are both realized by based zero loops at the same supplied
initial square roots and initial logarithms. No assertion about all profiles. -/
public theorem native_B1_fin13_conjugate_one_period_coordinate
    (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) (k : Fin 13 → Γ) (i : Fin 13)
    (ha : ∀ j, v.re ≠ ((k j)⁻¹ • u).re)
    (hm : ∀ j l, v.re ≠ (((k j)⁻¹ • u).re + ((k l)⁻¹ • u).re) / 2)
    (hp : Function.Injective (fun j => (k j)⁻¹ • u))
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
    let t₀ : ℂ := (v.im : ℂ)
    let monodromy (d : Fin 13 → ℂ) : Prop :=
      ∃ P : Path t₀ t₀, (∀ t : I, P t ∉ F) ∧ ∃ W L : Fin 13 → C(I, ℂ),
        (∀ j, W j 0 = s j ∧ W j 1 = s j ∧ L j 0 = ℓ j ∧ L j 1 - L j 0 = d j) ∧
        ∀ j (t : I), W j t ≠ 0 ∧ W j t ^ 2 = R j (P t) ∧ exp (L j t) = H j (P t) + W j t
    ∃ d : Fin 13 → ℂ,
      (∀ j, d j = 2 * (Real.pi : ℂ) * Complex.I ∨ d j = -(2 * (Real.pi : ℂ) * Complex.I)) ∧
      monodromy d ∧ monodromy (fun j => if j = i then -d j else d j) := by
  intro p site center hi lo F H R t₀ monodromy
  change (∀ j, s j ^ 2 = R j t₀) at hs
  change (∀ j, exp (ℓ j) = H j t₀ + s j) at hℓ
  obtain ⟨signs, _, _, _, _, _, _, _, _, _, _, P0, hP0, W0, L0, hInit0, hVals0⟩ :=
    native_B1_fin13_based_zero_period Γ u v k ha s ℓ hs hℓ
  let Δ : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let d (j : Fin 13) := if signs j then -Δ else Δ
  have hD (j : Fin 13) : d j = Δ ∨ d j = -Δ := by unfold d; split <;> simp
  have hd₀ (j : Fin 13) : L0 j 1 - L0 j 0 = d j := (hInit0 j).2.2.2
  have root₀ (j : Fin 13) : W0 j 0 = s j := (hInit0 j).1
  have root₁ (j : Fin 13) : W0 j 1 = s j := (hInit0 j).2.1
  have log₀ (j : Fin 13) : L0 j 0 = ℓ j := (hInit0 j).2.2.1
  have log₁ (j : Fin 13) : L0 j 1 = ℓ j + d j := by
    exact (sub_eq_iff_eq_add.mp (hd₀ j)).trans (by rw [log₀, add_comm])
  have hOrig : monodromy d := ⟨P0, hP0, W0, L0, hInit0, hVals0⟩
  let flip (j : Fin 13) (a : ℂ) : ℂ := if j = i then -a else a
  let sF (j : Fin 13) := flip j (s j)
  let dF (j : Fin 13) := flip j (d j)
  have hDExp (j : Fin 13) : exp (dF j) = 1 := by
    have h : exp (d j) = 1 := by
      rcases hD j with hd | hd
      · rw [hd]; exact exp_two_pi_mul_I
      · rw [hd, exp_neg, show exp Δ = 1 from exp_two_pi_mul_I, inv_one]
    by_cases hj : j = i
    · rw [show dF j = -(d j) from ite_eq_left hj, exp_neg, h, inv_one]
    · rw [show dF j = d j from ite_eq_right hj, h]
  have flipSq (j : Fin 13) (w : ℂ) : (flip j w)^2 = w^2 := by unfold flip; split <;> simp
  have flipNe (j : Fin 13) (w : ℂ) (h : w ≠ 0) : flip j w ≠ 0 := by unfold flip; split <;> simp [h]
  have flipCont (j : Fin 13) : Continuous (flip j) := by
    by_cases hj : j = i
    · simp only [flip, ite_eq_left hj]; exact continuous_neg
    · simp only [flip, ite_eq_right hj]; exact continuous_id
  have flipAdd (j : Fin 13) (a b : ℂ) : flip j (a+b) = flip j a + flip j b := by
    unfold flip
    by_cases hj : j = i
    · simp only [ite_eq_left hj]; ring
    · simp only [ite_eq_right hj]
  have expFlip (j : Fin 13) (c w x : ℂ) (hw : w^2 = c^2-1)
      (hx : exp x = c+w) : exp (flip j x) = c+flip j w := by
    by_cases hj : j=i
    · simp only [flip, ite_eq_left hj, exp_neg, hx, ← sub_eq_add_neg]
      have hn : c+w ≠ 0 := hx ▸ exp_ne_zero x
      field_simp
      have h := inverse_quadratic c w hw
      linear_combination -h
    · simp only [flip, ite_eq_right hj]; exact hx
  obtain ⟨P1, hP1, W1, hW1Ends, hW1Vals⟩ :=
    native_B1_fin13_single_based_sign_loop Γ u v k i ha hm hp s hs
  have hNZ1 (t : I) : P1 t ≠ 0 := by
    intro he; exact hP1 t (mem_insert_iff.mpr (Or.inl he))
  let E1 (j : Fin 13) (t : I) := H j (P1 t) + W1 j t
  have hE1 (j : Fin 13) (t : I) : E1 j t ≠ 0 := by
    intro h
    have hh := inverse_quadratic (H j (P1 t)) (W1 j t) (hW1Vals j t).2
    change E1 j t * (H j (P1 t) - W1 j t) = 1 at hh
    rw [h, zero_mul] at hh
    exact zero_ne_one hh
  have hHE1 (j : Fin 13) : Continuous (fun t : I => H j (P1 t)) := by
    have hC : Continuous (fun t : I => P1 t) := P1.continuous
    have hDen : Continuous (fun t : I => 2 * P1 t * ((p j).im : ℂ)) :=
      (continuous_const.mul hC).mul continuous_const
    have hNum : Continuous (fun t : I =>
        (((v.re - (p j).re : ℝ) : ℂ)^2 + (P1 t)^2 + ((p j).im : ℂ)^2)) :=
      (continuous_const.add (hC.pow 2)).add continuous_const
    exact hNum.div hDen (fun t => mul_ne_zero (mul_ne_zero (by norm_num) (hNZ1 t))
      (ofReal_ne_zero.mpr (p j).im_ne_zero))
  let E1p (j : Fin 13) : C(I, ℂ) := ⟨E1 j, (hHE1 j).add (W1 j).continuous⟩
  have hStartE1 (j : Fin 13) : exp (ℓ j) = E1p j 0 := by
    change exp (ℓ j) = H j (P1 0) + W1 j 0
    rw [P1.source, (hW1Ends j).1]
    exact hℓ j
  choose L1 hStartL1 hLiftL1 using fun j => lift_exponent_along_path (E1p j) (hE1 j) (ℓ j)
    (hStartE1 j)
  let q (j : Fin 13) := L1 j 1
  let K (j : Fin 13) := q j - flip j (ℓ j)
  have hK (j : Fin 13) : exp (K j) = 1 := by
    have hA := hLiftL1 j 1
    change exp (q j) = H j (P1 1) + W1 j 1 at hA
    rw [P1.target, (hW1Ends j).2] at hA
    have hB := expFlip j (H j t₀) (s j) (ℓ j) (hs j) (hℓ j)
    unfold K
    rw [exp_sub, hA, ← hB, div_self (exp_ne_zero _)]
  let Wf (j : Fin 13) : C(I, ℂ) :=
    ⟨fun t => flip j (W0 j t), (flipCont j).comp (W0 j).continuous⟩
  let Lf (j : Fin 13) : C(I, ℂ) :=
    ⟨fun t => flip j (L0 j t) + K j,
      ((flipCont j).comp (L0 j).continuous).add continuous_const⟩
  have hFVals (j : Fin 13) (t : I) :
      Wf j t ≠ 0 ∧ Wf j t ^ 2 = R j (P0 t) ∧ exp (Lf j t) = H j (P0 t) + Wf j t := by
    refine ⟨flipNe _ _ (hVals0 j t).1, (flipSq _ _).trans (hVals0 j t).2.1, ?_⟩
    change exp (flip j (L0 j t) + K j) = H j (P0 t) + flip j (W0 j t)
    rw [exp_add, hK, mul_one]
    exact expFlip j _ _ _ (hVals0 j t).2.1 (hVals0 j t).2.2
  let Cset : Set (ℂ × ((Fin 13 → ℂ) × (Fin 13 → ℂ))) :=
    {a | a.1 ∉ F ∧ ∀ j, a.2.1 j ≠ 0 ∧ a.2.1 j ^ 2 = R j a.1 ∧ exp (a.2.2 j) = H j a.1 + a.2.1 j}
  have join (P : Path t₀ t₀) (hP : ∀ t : I, P t ∉ F) (W L : Fin 13 → C(I, ℂ))
      (h : ∀ j (t : I), W j t ≠ 0 ∧ W j t ^ 2 = R j (P t) ∧ exp (L j t) = H j (P t) + W j t) :
      JoinedIn Cset (t₀, (fun j => W j 0), fun j => L j 0)
        (t₀, (fun j => W j 1), fun j => L j 1) := by
    let f (t : I) := (P t, (fun j => W j t), fun j => L j t)
    have hf : Continuous f := P.continuous.prodMk
      ((continuous_pi (fun j => (W j).continuous)).prodMk (continuous_pi (fun j => (L
        j).continuous)))
    exact ⟨⟨⟨f, hf⟩, Prod.ext P.source rfl, Prod.ext P.target rfl⟩,
      fun t => ⟨hP t, fun j => h j t⟩⟩
  have hForward : JoinedIn Cset (t₀, s, ℓ) (t₀, sF, q) := by
    have hj := join P1 hP1 W1 L1 (fun j t => ⟨(hW1Vals j t).1, (hW1Vals j t).2, hLiftL1 j t⟩)
    rw [show (fun j => W1 j 0) = s from funext (fun j => (hW1Ends j).1),
      show (fun j => L1 j 0) = ℓ from funext hStartL1,
      show (fun j => W1 j 1) = sF from funext (fun j => (hW1Ends j).2)] at hj
    exact hj
  have hMiddle : JoinedIn Cset (t₀, sF, q) (t₀, sF, fun j => q j + dF j) := by
    have hj := join P0 hP0 Wf Lf hFVals
    have hW0 : (fun j => Wf j 0) = sF := by funext j; change flip j (W0 j 0) = _; rw [root₀]
    have hW1 : (fun j => Wf j 1) = sF := by funext j; change flip j (W0 j 1) = _; rw [root₁]
    have hL0 : (fun j => Lf j 0) = q := by
      funext j; change flip j (L0 j 0) + K j = q j; rw [log₀]; unfold K; ring
    have hL1 : (fun j => Lf j 1) = fun j => q j + dF j := by
      funext j; change flip j (L0 j 1) + K j = q j + flip j (d j)
      rw [log₁, flipAdd]; unfold K; ring
    rw [hW0, hW1, hL0, hL1] at hj
    exact hj
  let Lr (j : Fin 13) : C(I, ℂ) :=
    ⟨fun t => L1 j t + dF j, (L1 j).continuous.add continuous_const⟩
  have hReturn : JoinedIn Cset (t₀, sF, fun j => q j + dF j) (t₀, s, fun j => ℓ j + dF j) := by
    have hj := join P1 hP1 W1 Lr (fun j t => ⟨(hW1Vals j t).1, (hW1Vals j t).2, by
      change exp (L1 j t + dF j) = E1 j t
      rw [exp_add, hDExp, mul_one]
      exact hLiftL1 j t⟩)
    rw [show (fun j => W1 j 0) = s from funext (fun j => (hW1Ends j).1),
      show (fun j => W1 j 1) = sF from funext (fun j => (hW1Ends j).2),
      show (fun j => Lr j 0) = (fun j => ℓ j + dF j) from funext (fun j => congrArg (fun y => y +
        dF j) (hStartL1 j))] at hj
    exact hj.symm
  have hJoin := hForward.trans (hMiddle.trans hReturn)
  let J := hJoin.somePath
  have hJ := hJoin.somePath_mem
  let P : Path t₀ t₀ := J.map continuous_fst
  let W (j : Fin 13) : C(I, ℂ) :=
    ⟨fun t => (J t).2.1 j, (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp
      J.continuous))⟩
  let L (j : Fin 13) : C(I, ℂ) :=
    ⟨fun t => (J t).2.2 j, (continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp
      J.continuous))⟩
  have hAlt : monodromy dF := by
    refine ⟨P, fun t => (hJ t).1, W, L, ?_, fun j t => (hJ t).2 j⟩
    intro j
    have hW0 : W j 0 = s j := congrArg (fun a => a.2.1 j) J.source
    have hW1 : W j 1 = s j := congrArg (fun a => a.2.1 j) J.target
    have hL0 : L j 0 = ℓ j := congrArg (fun a => a.2.2 j) J.source
    have hL1 : L j 1 = ℓ j + dF j := congrArg (fun a => a.2.2 j) J.target
    refine ⟨hW0, hW1, hL0, ?_⟩
    rw [hL0, hL1]
    ring
  exact ⟨d, hD, hOrig, hAlt⟩

end C179Analytic
