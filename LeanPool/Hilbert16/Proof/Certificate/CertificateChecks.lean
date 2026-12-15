/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Paper.Template
public import LeanPool.Hilbert16.Proof.Certificate.WitnessData
public import LeanPool.Hilbert16.Proof.Certificate.IntervalExponentials
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import LeanPool.Hilbert16.Proof.Certificate.TemplateEnclosure
public import LeanPool.Hilbert16.Proof.Certificate.FiniteAcceptance
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.NormNum

/-!
# Real inequalities certified by the fixed dyadic witness

The interval soundness lemmas turn the individually checked signs and bounds into
real inequalities on every original bracket. The same dyadic values are tested
together by the Boolean acceptance theorem in the imported certificate module.
-/

@[expose] public section

namespace Hilbert16.Certificate

open WitnessData

private theorem orderedHull (lower upper : ScaledInterval)
    (hlower : lower.Ordered) (hupper : upper.Ordered) (hgap : lower.2 ≤ upper.1) :
    ScaledInterval.Ordered (lower.1, upper.2) := by
  change lower.1 ≤ upper.2
  exact (show lower.1 ≤ lower.2 from hlower).trans
    (hgap.trans (show upper.1 ≤ upper.2 from hupper))

private theorem enclosesHull (lower upper : ScaledInterval) {a b x : ℝ}
    (hlower : lower.Encloses a) (hupper : upper.Encloses b) (hx : x ∈ Set.Icc a b) :
    ScaledInterval.Encloses (lower.1, upper.2) x := by
  change (lower.1 : ℝ) / (scale : ℝ) ≤ a ∧ _ at hlower
  change _ ∧ b ≤ (upper.2 : ℝ) / (scale : ℝ) at hupper
  exact ⟨hlower.1.trans hx.1, hx.2.trans hupper.2⟩

/-- The dyadic witness has positive parameters, ordered disjoint positive brackets,
opposite endpoint signs, a strict derivative sign throughout each closed bracket,
and a strictly negative derivative at the origin. -/
theorem certificate_checks :
    let H := Hilbert16.template 49 a gamma alpha b
    0 < a ∧ 0 < gamma ∧ gamma = (2 : ℝ) ^ (-360 : ℤ) ∧
      (∀ i : Fin 49, 0 < alpha i ∧ 0 < b i) ∧
      (∀ k : Fin 183,
        0 < u k ∧ u k < v k ∧ v k < 22 ∧ H (u k) * H (v k) < 0) ∧
      (∀ k l : Fin 183, k < l → v k < u l) ∧
      (∀ k : Fin 183,
        (∀ x ∈ Set.Icc (u k) (v k), 0 < deriv H x) ∨
          (∀ x ∈ Set.Icc (u k) (v k), deriv H x < 0)) ∧
      deriv H 0 < 0 ∧
      (∀ k : Fin 183, ∀ x ∈ Set.Icc (u k) (v k), deriv H x ≠ 0) ∧
      deriv H 0 ≠ 0 := by
  open TemplateProgram IntervalProgram in
  · let H := Hilbert16.template 49 a gamma alpha b
    change 0 < a ∧ 0 < gamma ∧ gamma = (2 : ℝ) ^ (-360 : ℤ) ∧ _
    have hs : 0 < (scale : ℝ) := by
      exact_mod_cast (show 0 < scale from pow_pos (by decide : (0 : ℤ) < 2) bits)
    have hp := parameter_acceptance
    have hp' : (0 < aInterval.1 ∧ 0 < gammaInterval.1) ∧
        ∀ i : Fin 49, 0 < (coefficientInterval i).1 ∧ 0 < (exponentInterval i).1 := by
      simp only [parameterOK, Bool.and_eq_true] at hp
      refine ⟨of_decide_eq_true hp.1, fun i ↦ ?_⟩
      have hall := hp.2
      simp only [List.all_eq_true] at hall
      exact of_decide_eq_true (hall _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    have ha := correct.dyadic_sound aRaw
    have hg := correct.dyadic_sound gammaRaw
    have hc (i : Fin 49) := correct.dyadic_sound (pairRaw i).1
    have hb (i : Fin 49) := correct.dyadic_sound (pairRaw i).2
    have hl (k : Fin 183) := correct.dyadic_sound (bracketRaw k).1
    have hu (k : Fin 183) := correct.dyadic_sound (bracketRaw k).2
    have enc (Z : ScaledInterval) (hZ : Z.Ordered) :
        (witnessH Z false).Ordered ∧ (witnessH Z true).Ordered ∧
          ∀ z : ℝ, Z.Encloses z →
            (witnessH Z false).Encloses (H z) ∧
            (witnessH Z true).Encloses (deriv H z) := by
      have h := template_enclosure 49 a gamma alpha b
        aInterval gammaInterval coefficientInterval exponentInterval
        ha.1 hg.1 (fun i ↦ (hc i).1) (fun i ↦ (hb i).1)
        ha.2 hg.2 (fun i ↦ (hc i).2) (fun i ↦ (hb i).2) Z hZ
      exact ⟨h.2.2.1, h.2.2.2.1, fun z hz ↦ (h.2.2.2.2 z hz).2.2⟩
    have checked := bracket_order_acceptance.1
    have left_monotone : Monotone (fun k : Fin 183 ↦ (leftInterval k).1) := by
      apply Fin.monotone_iff_le_succ.mpr
      intro j
      exact ((checked j.castSucc).2.1.trans_lt
        ((checked j.castSucc).2.2.1.trans_le (checked j.castSucc).2.2.2.1)).le.trans
          (bracket_order_acceptance.2 j).le
    have horder (k l : Fin 183) (hkl : k < l) :
        (rightInterval k).2 < (leftInterval l).1 := by
      let j : Fin 182 := ⟨k.val, by have := l.isLt; omega⟩
      have hj : j.succ ≤ l := by change k.val + 1 ≤ l.val; omega
      exact (bracket_order_acceptance.2 j).trans_le (left_monotone hj)
    have positive (X : ScaledInterval) (x : ℝ) (hx : X.Encloses x)
        (hlo : 0 < X.1) : 0 < x :=
      (div_pos (by exact_mod_cast hlo) hs).trans_le hx.1
    have separated (X Y : ScaledInterval) (x y : ℝ)
        (hx : X.Encloses x) (hy : Y.Encloses y) (hxy : X.2 < Y.1) : x < y := by
      exact hx.2.trans_lt ((div_lt_div_of_pos_right (by exact_mod_cast hxy) hs).trans_le hy.1)
    have bounds (k : Fin 183) : 0 < u k ∧ u k < v k ∧ v k < 22 := by
      refine ⟨positive (leftInterval k) (u k) (hl k).2 (checked k).1,
        separated (leftInterval k) (rightInterval k) (u k) (v k)
          (hl k).2 (hu k).2 (checked k).2.2.1, ?_⟩
      apply (hu k).2.2.trans_lt
      apply (div_lt_iff₀ hs).mpr
      exact_mod_cast (checked k).2.2.2.2
    have bracket_signs (k : Fin 183) :
        H (u k) * H (v k) < 0 ∧
          ((∀ x ∈ Set.Icc (u k) (v k), 0 < deriv H x) ∨
            (∀ x ∈ Set.Icc (u k) (v k), deriv H x < 0)) := by
      obtain ⟨s, _, hL, hR, hD⟩ := bracket_signs_acceptance k
      have eL := enc (leftInterval k) (hl k).1
      have eR := enc (rightInterval k) (hu k).1
      have sL := correct.strictSign_sound _ _ _ eL.1 (eL.2.2 _ (hl k).2).1 hL
      have sR := correct.strictSign_sound _ _ _ eR.1 (eR.2.2 _ (hu k).2).1 hR
      have hw := orderedHull (leftInterval k) (rightInterval k)
        (hl k).1 (hu k).1 (checked k).2.2.1.le
      have eW := enc _ hw
      have sx (x : ℝ) (hx : x ∈ Set.Icc (u k) (v k)) :=
        correct.strictSign_sound _ _ s eW.2.1
          (eW.2.2 x (enclosesHull (leftInterval k) (rightInterval k) (hl k).2 (hu k).2 hx)).2 hD
      rcases sR with ⟨hsign, hpos⟩ | ⟨hsign, hneg⟩
      · have hneg : H (u k) < 0 := by
          rcases sL with h | h
          · omega
          · exact h.2
        refine ⟨mul_neg_of_neg_of_pos hneg hpos, Or.inl ?_⟩
        intro x hx
        rcases sx x hx with h | h
        · exact h.2
        · omega
      · have hpos : 0 < H (u k) := by
          rcases sL with h | h
          · exact h.2
          · omega
        refine ⟨mul_neg_of_pos_of_neg hpos hneg, Or.inr ?_⟩
        intro x hx
        rcases sx x hx with h | h
        · omega
        · exact h.2
    have origin : deriv H 0 < 0 := by
      have ez := enc (0, 0) (le_refl 0)
      have hz : ScaledInterval.Encloses (0, 0) 0 := by
        simp [ScaledInterval.Encloses, ScaledInterval.toSet]
      rcases correct.strictSign_sound _ _ _ ez.2.1 (ez.2.2 0 hz).2 origin_acceptance with h | h
      · norm_num at h
      · exact h.2
    refine ⟨positive aInterval a ha.2 hp'.1.1, positive gammaInterval gamma hg.2 hp'.1.2,
      ?_, ?_, ?_, ?_, ?_, origin, ?_, ne_of_lt origin⟩
    · simp [gamma, gammaRaw, dyadicValue]
    · intro i
      exact ⟨positive (coefficientInterval i) (alpha i) (hc i).2 (hp'.2 i).1,
        positive (exponentInterval i) (b i) (hb i).2 (hp'.2 i).2⟩
    · intro k
      exact ⟨(bounds k).1, (bounds k).2.1, (bounds k).2.2, (bracket_signs k).1⟩
    · intro k l hkl
      exact separated (rightInterval k) (leftInterval l) (v k) (u l)
        (hu k).2 (hl l).2 (horder k l hkl)
    · exact fun k ↦ (bracket_signs k).2
    · intro k x hx
      rcases (bracket_signs k).2 with h | h
      · exact ne_of_gt (h x hx)
      · exact ne_of_lt (h x hx)

end Hilbert16.Certificate
