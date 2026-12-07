/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.NativeFin13StemLifts
public import LeanPool.C179Clock.C179Analytic.NativeFin13PrivateRootSigns
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.Positivity

/-! # Native Fin13 Based Sign Loop

Support for the physical clock synchronization theorem. -/

open Complex Matrix Set
open scoped MatrixGroups UpperHalfPlane unitInterval

namespace C179Analytic

/-- For any supplied valid roots at the physical height, the exact native
stem, private-root circle, and opposite-direction stem yield a based loop.
Only the selected root changes sign. There is no assertion about log lifts. -/
public theorem native_B1_fin13_single_based_sign_loop
    (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) (k : Fin 13 → Γ) (i : Fin 13) :
    let p : Fin 13 → ℍ := fun j => (k j)⁻¹ • u
    (∀ j, v.re ≠ (p j).re) →
    (∀ j l, v.re ≠ ((p j).re + (p l).re) / 2) →
    Function.Injective p →
    let site : Fin 13 ⊕ Fin 13 → ℍ := Sum.elim p p
    let center : Fin 13 ⊕ Fin 13 → ℝ := Sum.elim (fun j => -(p j).im) (fun j => (p j).im)
    let hi : Fin 13 ⊕ Fin 13 → ℂ := fun j => ⟨center j, |v.re - (site j).re|⟩
    let lo : Fin 13 ⊕ Fin 13 → ℂ := fun j => ⟨center j, -|v.re - (site j).re|⟩
    let F : Set ℂ := insert 0 (range hi ∪ range lo)
    let R (j : Fin 13) (z : ℂ) := (b1NativeHeightCosh v.re (p j) z) ^ 2 - 1
    let t₀ : ℂ := (v.im : ℂ)
    ∀ s : Fin 13 → ℂ, (∀ j, s j ^ 2 = R j t₀) →
      ∃ P : Path t₀ t₀, (∀ t : I, P t ∉ F) ∧
        ∃ W : Fin 13 → C(I, ℂ),
          (∀ j, W j 0 = s j ∧ W j 1 = if j = i then -s j else s j) ∧
          ∀ j (t : I), W j t ≠ 0 ∧ W j t ^ 2 = R j (P t) := by
  intro p ha hm hp site center hi lo F R t₀ s hs
  let w : ℂ := hi (.inl i)
  have hw : w ≠ 0 := by
    intro h
    exact (p i).im_ne_zero (neg_eq_zero.mp (congrArg Complex.re h))
  obtain ⟨_, hExact, _, hStarts, hStems⟩ :=
    native_B1_fin13_forbidden_and_stem_lifts Γ u v k ha
  obtain ⟨ρs, hρs, hStarts⟩ := hStarts w
  obtain ⟨ρc, hρc, hCircles⟩ :=
    native_B1_fin13_private_root_circle_signs Γ u v k i ha hm hp
  let r : ℝ := min ρs (min ρc ‖w‖) / 2
  have hmin : 0 < min ρs (min ρc ‖w‖) := lt_min hρs (lt_min hρc (norm_pos_iff.mpr hw))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrBefore : r < min ρs (min ρc ‖w‖) := by dsimp [r]; linarith
  have hrS : r < ρs := hrBefore.trans_le (min_le_left _ _)
  have hrC : r < ρc := (hrBefore.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hrN : r < ‖w‖ := (hrBefore.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  let b := circleMap w r 0
  obtain ⟨Pstem, hStemAvoid, hStemLift⟩ := hStems b (hStarts r hr hrS)
  obtain ⟨Wstem, hStemZero, hStemValues⟩ := hStemLift s hs
  obtain ⟨Wraw, hRawCont, hRawValues, hRawEnd⟩ := hCircles r hr hrC
  let q (j : Fin 13) := Wstem j 1
  let flip (j : Fin 13) (z : ℂ) : ℂ := if j = i then -z else z
  let flipTuple (z : Fin 13 → ℂ) (j : Fin 13) := flip j (z j)
  have hFlipSq (j : Fin 13) (z : ℂ) : (flip j z) ^ 2 = z ^ 2 := by
    unfold flip
    split <;> simp
  have hFlipNe (j : Fin 13) (z : ℂ) (hn : z ≠ 0) : flip j z ≠ 0 := by
    unfold flip
    split <;> simp [hn]
  have hFlipCont (j : Fin 13) : Continuous (flip j) := by
    by_cases h : j = i
    · simp only [flip, ite_eq_left h]; exact continuous_neg
    · simp only [flip, ite_eq_right h]; exact continuous_id
  have hCompare (j : Fin 13) : Wraw j 0 = q j ∨ Wraw j 0 = -q j := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    have hh := (hStemValues j 1).2
    rw [Pstem.target] at hh
    exact (hRawValues j 0).2.trans hh.symm
  classical
  let Wcircle (j : Fin 13) (θ : ℝ) := if Wraw j 0 = q j then Wraw j θ else -Wraw j θ
  have hCircleZero (j : Fin 13) : Wcircle j 0 = q j := by
    by_cases h : Wraw j 0 = q j
    · simp [Wcircle, h]
    · have he := (hCompare j).resolve_left h
      rw [show Wcircle j 0 = -Wraw j 0 from ite_eq_right h, he, neg_neg]
  have hCircleEnd (j : Fin 13) : Wcircle j (2 * Real.pi) = flip j (q j) := by
    have hh := hCircleZero j
    change (if Wraw j 0 = q j then Wraw j (2 * Real.pi) else -Wraw j (2 * Real.pi)) = _
    rw [hRawEnd j]
    change (if Wraw j 0 = q j then Wraw j 0 else -Wraw j 0) = q j at hh
    by_cases h : Wraw j 0 = q j
    · simp only [ite_eq_left h] at hh ⊢
      rw [hh]
    · simp only [ite_eq_right h] at hh ⊢
      rw [← hh]
      by_cases hj : j = i <;> simp [flip, hj]
  have hCircleCont (j : Fin 13) : Continuous (Wcircle j) := by
    by_cases h : Wraw j 0 = q j
    · simpa only [Wcircle, ite_eq_left h] using hRawCont j
    · simp only [Wcircle, ite_eq_right h]
      exact (hRawCont j).neg
  have hCircleValues (j : Fin 13) (θ : ℝ) :
      Wcircle j θ ≠ 0 ∧ Wcircle j θ ^ 2 = R j (circleMap w r θ) := by
    have hn : Wraw j θ ≠ 0 ∧ Wraw j θ ^ 2 = R j (circleMap w r θ) := hRawValues j θ
    by_cases h : Wraw j 0 = q j
    · simp only [Wcircle, ite_eq_left h]; exact hn
    · simp only [Wcircle, ite_eq_right h, neg_ne_zero, neg_sq]; exact hn
  let Cset : Set (ℂ × (Fin 13 → ℂ)) :=
    {a | a.1 ∉ F ∧ ∀ j, a.2 j ≠ 0 ∧ a.2 j ^ 2 = R j a.1}
  have hForward : JoinedIn Cset (t₀, s) (b, q) := by
    let f (t : I) := (Pstem t, fun j => Wstem j t)
    have hf : Continuous f :=
      Pstem.continuous.prodMk (continuous_pi (fun j => (Wstem j).continuous))
    refine ⟨⟨⟨f, hf⟩, ?_, ?_⟩, ?_⟩
    · exact Prod.ext Pstem.source (funext hStemZero)
    · exact Prod.ext Pstem.target rfl
    · exact fun t => ⟨hStemAvoid t, fun j => hStemValues j t⟩
  have hOther : JoinedIn Cset (t₀, flipTuple s) (b, flipTuple q) := by
    let f (t : I) := (Pstem t, fun j => flip j (Wstem j t))
    have hf : Continuous f := Pstem.continuous.prodMk
      (continuous_pi (fun j => (hFlipCont j).comp (Wstem j).continuous))
    refine ⟨⟨⟨f, hf⟩, ?_, ?_⟩, ?_⟩
    · exact Prod.ext Pstem.source (funext (fun j => congrArg (flip j) (hStemZero j)))
    · exact Prod.ext Pstem.target rfl
    · intro t
      refine ⟨hStemAvoid t, fun j => ⟨hFlipNe _ _ (hStemValues j t).1, ?_⟩⟩
      exact (hFlipSq _ _).trans (hStemValues j t).2
  have hArc : JoinedIn Cset (b, q) (b, flipTuple q) := by
    let θ (t : I) := 2 * Real.pi * (t : ℝ)
    have hθ : Continuous θ := continuous_const.mul continuous_subtype_val
    have hθ₀ : θ 0 = 0 := by simp [θ]
    have hθ₁ : θ 1 = 2 * Real.pi := by simp [θ]
    let f (t : I) := (circleMap w r (θ t), fun j => Wcircle j (θ t))
    have hMap : Continuous (circleMap w r) := by
      change Continuous (fun t : ℝ => w + (r : ℂ) * exp ((t : ℂ) * Complex.I))
      have hRot : Continuous (fun t : ℝ => (t : ℂ) * Complex.I) :=
        continuous_ofReal.mul continuous_const
      exact continuous_const.add (continuous_const.mul (continuous_exp.comp hRot))
    have hf : Continuous f := (hMap.comp hθ).prodMk
      (continuous_pi (fun j => (hCircleCont j).comp hθ))
    refine ⟨⟨⟨f, hf⟩, ?_, ?_⟩, ?_⟩
    · exact Prod.ext (by change circleMap w r (θ 0) = b; rw [hθ₀])
        (funext (fun j => by change Wcircle j (θ 0) = q j; rw [hθ₀, hCircleZero]))
    · exact Prod.ext (by change circleMap w r (θ 1) = b; rw [hθ₁]
                         simpa only [zero_add] using periodic_circleMap w r 0)
        (funext (fun j => by change Wcircle j (θ 1) = flip j (q j); rw [hθ₁, hCircleEnd]))
    · intro t
      have hNotZero : circleMap w r (θ t) ≠ 0 := by
        intro he
        have hv := Metric.mem_sphere.mp (circleMap_mem_sphere w hr.le (θ t))
        rw [he, dist_zero_left] at hv
        exact hrN.ne hv.symm
      refine ⟨?_, fun j => hCircleValues j (θ t)⟩
      exact (hExact _).mpr ⟨hNotZero, fun j he =>
        pow_ne_zero 2 (hCircleValues j (θ t)).1 ((hCircleValues j (θ t)).2.trans he)⟩
  obtain ⟨J, hJ⟩ := hForward.trans (hArc.trans hOther.symm)
  let P : Path t₀ t₀ := J.map continuous_fst
  let W (j : Fin 13) : C(I, ℂ) :=
    ⟨fun t => (J t).2 j, (continuous_apply j).comp (continuous_snd.comp J.continuous)⟩
  refine ⟨P, fun t => (hJ t).1, W, ?_, ?_⟩
  · intro j
    exact ⟨congrArg (fun a : ℂ × (Fin 13 → ℂ) => a.2 j) J.source,
      congrArg (fun a : ℂ × (Fin 13 → ℂ) => a.2 j) J.target⟩
  · exact fun j t => (hJ t).2 j

end C179Analytic
