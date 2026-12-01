/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.Powers

/-!
# Word: Smoothing

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace ART

/-- Every cyclic cut of four pieces with power bounds 15, 45, 15, 45 has
power bound 165. The cut can split just one piece, whose bound is counted twice.
This is the exact word estimate used in the merging-of-powers argument. -/
theorem not_replicate_infix_four_piece_cyclic_cut {α : Type*}
    (a E W₁ D W₂ P Q : List α)
    (hE : ¬(List.replicate 15 a).flatten <:+: E)
    (hW₁ : ¬(List.replicate 45 a).flatten <:+: W₁)
    (hD : ¬(List.replicate 15 a).flatten <:+: D)
    (hW₂ : ¬(List.replicate 45 a).flatten <:+: W₂)
    (hsplit : P ++ Q = E ++ W₁ ++ D ++ W₂) :
    ¬(List.replicate 165 a).flatten <:+: Q ++ P := by
  have hsub {t : ℕ} {U V : List α} (hV : ¬(List.replicate t a).flatten <:+: V)
      (hUV : U <:+: V) : ¬(List.replicate t a).flatten <:+: U :=
    fun h => hV (h.trans hUV)
  have hfive (U V X Y Z : List α) (p q s t u : ℕ)
      (hU : ¬(List.replicate p a).flatten <:+: U)
      (hV : ¬(List.replicate q a).flatten <:+: V)
      (hX : ¬(List.replicate s a).flatten <:+: X)
      (hY : ¬(List.replicate t a).flatten <:+: Y)
      (hZ : ¬(List.replicate u a).flatten <:+: Z)
      (hlen : p + q + s + t + u ≤ 165) :
      ¬(List.replicate 165 a).flatten <:+: U ++ V ++ X ++ Y ++ Z := by
    have hno := not_replicate_infix_append a (U ++ V ++ X ++ Y) Z (p + q + s + t) u
      (not_replicate_infix_append a (U ++ V ++ X) Y (p + q + s) t
        (not_replicate_infix_append a (U ++ V) X (p + q) s
          (not_replicate_infix_append a U V p q hU hV) hX) hY) hZ
    exact fun h => hno ((flatten_replicate_prefix a hlen).isInfix.trans h)
  have hsplit₁ : E ++ (W₁ ++ (D ++ W₂)) = P ++ Q := by
    simpa only [List.append_assoc] using hsplit.symm
  rcases List.append_eq_append_iff.mp hsplit₁ with
    ⟨J₁, hP, htail₁⟩ | ⟨J, hEword, hQ⟩
  · rcases List.append_eq_append_iff.mp htail₁ with
      ⟨J₂, hJ₁, htail₂⟩ | ⟨J, hW₁word, hQ⟩
    · rcases List.append_eq_append_iff.mp htail₂ with
        ⟨J₃, hJ₂, hW₂word⟩ | ⟨J, hDword, hQ⟩
      · have hJ₃ : J₃ <+: W₂ := ⟨Q, hW₂word.symm⟩
        have hQsub : Q <:+ W₂ := ⟨J₃, hW₂word.symm⟩
        rw [hP, hJ₁, hJ₂]
        have hbound := hfive Q E W₁ D J₃ 45 15 45 15 45
          (hsub hW₂ hQsub.isInfix) hE hW₁ hD (hsub hW₂ hJ₃.isInfix) (by omega)
        simpa only [List.append_assoc] using hbound
      · have hJ₂sub : J₂ <+: D := ⟨J, hDword.symm⟩
        have hJsub : J <:+ D := ⟨J₂, hDword.symm⟩
        rw [hP, hJ₁, hQ]
        have hbound := hfive J W₂ E W₁ J₂ 15 45 15 45 15
          (hsub hD hJsub.isInfix) hW₂ hE hW₁ (hsub hD hJ₂sub.isInfix) (by omega)
        simpa only [List.append_assoc] using hbound
    · have hJ₁sub : J₁ <+: W₁ := ⟨J, hW₁word.symm⟩
      have hJsub : J <:+ W₁ := ⟨J₁, hW₁word.symm⟩
      rw [hP, hQ]
      have hbound := hfive J D W₂ E J₁ 45 15 45 15 45
        (hsub hW₁ hJsub.isInfix) hD hW₂ hE (hsub hW₁ hJ₁sub.isInfix) (by omega)
      simpa only [List.append_assoc] using hbound
  · have hPsub : P <+: E := ⟨J, hEword.symm⟩
    have hJsub : J <:+ E := ⟨P, hEword.symm⟩
    rw [hQ]
    have hbound := hfive J W₁ D W₂ P 15 45 15 45 15
      (hsub hE hJsub.isInfix) hW₁ hD hW₂ (hsub hE hPsub.isInfix) (by omega)
    simpa only [List.append_assoc] using hbound

/-- If neither smoothing end can contain a marker present in the middle, both
outer contexts survive. The remaining ends are a prefix and suffix of that middle. -/
theorem smoothing_ends_of_marker {α : Type*} (u P W R p q D₁ D₂ : List α)
    (hleft : p ++ D₁ = P ++ W) (hright : D₂ ++ q = W ++ R)
    (hD₁ : ¬u <:+: D₁) (hD₂ : ¬u <:+: D₂) (hmarker : u <:+: W) :
    ∃ U V : List α, p = P ++ U ∧ q = V ++ R ∧ U <+: W ∧ V <:+ W := by
  have hleftlong : ∃ U, p = P ++ U ∧ W = U ++ D₁ := by
    rcases List.append_eq_append_iff.mp hleft with ⟨U, hP, hD⟩ | ⟨U, hp, hW⟩
    · exact False.elim (hD₁ (hmarker.trans (show W <:+: D₁ from ⟨U, [], by simpa using hD.symm⟩)))
    · exact ⟨U, hp, hW⟩
  have hrightlong : ∃ V, W = D₂ ++ V ∧ q = V ++ R := by
    rcases List.append_eq_append_iff.mp hright with ⟨V, hW, hq⟩ | ⟨V, hD, hR⟩
    · exact ⟨V, hW, hq⟩
    · exact False.elim (hD₂ (hmarker.trans (show W <:+: D₂ from ⟨[], V, by simpa using hD.symm⟩)))
  obtain ⟨U, hp, hWU⟩ := hleftlong
  obtain ⟨V, hWV, hq⟩ := hrightlong
  exact ⟨U, V, hp, hq, ⟨D₁, hWU.symm⟩, ⟨D₂, hWV.symm⟩⟩

/-- A 45-fold marker cannot be consumed by two ends excluding its 15-fold
power. The displayed smoothing therefore has a middle retaining fifteen copies,
and neither outer context is touched. -/
theorem protected_smoothing_middle {α : Type*}
    (a P W R p q D₁ D₂ : List α)
    (hleft : p ++ D₁ = P ++ W) (hright : D₂ ++ q = W ++ R)
    (hD₁ : ¬(List.replicate 15 a).flatten <:+: D₁)
    (hD₂ : ¬(List.replicate 15 a).flatten <:+: D₂)
    (hmarker : (List.replicate 45 a).flatten <:+: W) :
    ∃ M : List α, W = D₂ ++ M ++ D₁ ∧ p = P ++ D₂ ++ M ∧
      q = M ++ D₁ ++ R ∧ (List.replicate 15 a).flatten <:+: M := by
  have hWmarker : (List.replicate 15 a).flatten <:+: W :=
    (flatten_replicate_prefix a (show 15 ≤ 45 by omega)).isInfix.trans hmarker
  have hleftlong : ∃ S, p = P ++ S ∧ W = S ++ D₁ := by
    rcases List.append_eq_append_iff.mp hleft with ⟨S, hP, hD⟩ | ⟨S, hp, hW⟩
    · exact False.elim (hD₁ (hWmarker.trans (show W <:+: D₁ from ⟨S, [], by simpa using hD.symm⟩)))
    · exact ⟨S, hp, hW⟩
  have hrightlong : ∃ T, W = D₂ ++ T ∧ q = T ++ R := by
    rcases List.append_eq_append_iff.mp hright with ⟨T, hW, hq⟩ | ⟨T, hD, hR⟩
    · exact ⟨T, hW, hq⟩
    · exact False.elim (hD₂ (hWmarker.trans (show W <:+: D₂ from ⟨[], T, by simpa using hD.symm⟩)))
  obtain ⟨S, hp, hWleft⟩ := hleftlong
  obtain ⟨T, hWright, hq⟩ := hrightlong
  have hcompare : D₂ ++ T = S ++ D₁ := hWright.symm.trans hWleft
  rcases List.append_eq_append_iff.mp hcompare with
    ⟨M, hS, hT⟩ | ⟨J, hD₂word, hD₁word⟩
  · have hW : W = D₂ ++ M ++ D₁ := by rw [hWleft, hS]
    refine ⟨M, hW, ?_, ?_, ?_⟩
    · rw [hp, hS]; simp only [List.append_assoc]
    · rw [hq, hT]
    · by_contra hM
      have hno := not_replicate_infix_append a (D₂ ++ M) D₁ (15 + 15) 15
        (not_replicate_infix_append a D₂ M 15 15 hD₂ hM) hD₁
      exact hno (by rw [← hW]; exact hmarker)
  · have hT : ¬(List.replicate 15 a).flatten <:+: T := by
      intro h
      apply hD₁
      exact h.trans (show T <:+: D₁ from ⟨J, [], by simpa using hD₁word.symm⟩)
    have hno := not_replicate_infix_append a D₂ T 15 15 hD₂ hT
    apply False.elim
    apply hno
    rw [← hWright]
    exact (flatten_replicate_prefix a (show 15 + 15 ≤ 45 by omega)).isInfix.trans hmarker

/-- The word geometry behind the cyclic-core squaring bound. Cutting one cyclic
word on each side of a smoothing triangle leaves, after cyclic reduction, at
most three pieces avoiding the chosen t-th power. -/
theorem cyclic_smoothing_power_free {α : Type*} [DecidableEq α]
    (a P W p q D₁ D₂ D₃ : List (α × Bool)) (t : ℕ)
    (hleft : p ++ D₁ = P ++ W) (hright : D₂ ++ q = W ++ FreeGroup.invRev P)
    (hW : ¬(List.replicate t a).flatten <:+: W)
    (hD₁ : ¬(List.replicate t a).flatten <:+: FreeGroup.invRev D₁)
    (hD₂ : ¬(List.replicate t a).flatten <:+: FreeGroup.invRev D₂)
    (hD₃ : ¬(List.replicate t a).flatten <:+: D₃) :
    ¬(List.replicate (3 * t) a).flatten <:+: FreeGroup.reduceCyclically (p ++ D₃ ++ q) := by
  rw [show 3 * t = t + t + t by omega]
  have hsub {U V : List (α × Bool)} (hV : ¬(List.replicate t a).flatten <:+: V)
      (hUV : U <:+: V) : ¬(List.replicate t a).flatten <:+: U :=
    fun h => hV (h.trans hUV)
  have hthree (U V Z : List (α × Bool))
      (hU : ¬(List.replicate t a).flatten <:+: U)
      (hV : ¬(List.replicate t a).flatten <:+: V)
      (hZ : ¬(List.replicate t a).flatten <:+: Z) :
      ¬(List.replicate (t + t + t) a).flatten <:+: FreeGroup.reduceCyclically (U ++ V ++ Z) := by
    intro h
    exact not_replicate_infix_append a (U ++ V) Z (t + t) t
      (not_replicate_infix_append a U V t t hU hV) hZ
      (h.trans (cyclicCore_isInfix _))
  have htwo (U V : List (α × Bool))
      (hU : ¬(List.replicate t a).flatten <:+: U)
      (hV : ¬(List.replicate t a).flatten <:+: V) :
      ¬(List.replicate (t + t + t) a).flatten <:+: FreeGroup.reduceCyclically (U ++ V) := by
    intro h
    have hprefix := flatten_replicate_prefix a (show t + t ≤ t + t + t by omega)
    exact not_replicate_infix_append a U V t t hU hV
      ((hprefix.isInfix.trans h).trans (cyclicCore_isInfix _))
  rcases List.append_eq_append_iff.mp hleft with ⟨S, hP, hD₁word⟩ | ⟨S, hp, hWleft⟩
  · rcases List.append_eq_append_iff.mp hright with ⟨T, hWright, hq⟩ | ⟨T, hD₂word, hPinv⟩
    · have hT : T <:+: W := (show T <:+ W from ⟨D₂, hWright.symm⟩).isInfix
      have hSinv : FreeGroup.invRev S <:+: FreeGroup.invRev D₁ := by
        rw [hD₁word, FreeGroup.invRev_append]
        exact List.infix_append_right
      have hnew : p ++ D₃ ++ q = p ++ (D₃ ++ T ++ FreeGroup.invRev S) ++ FreeGroup.invRev p := by
        rw [hq, hP, FreeGroup.invRev_append]
        simp only [List.append_assoc]
      rw [hnew, reduceCyclically_conjugate]
      exact hthree _ _ _ hD₃ (hsub hW hT) (hsub hD₁ hSinv)
    · have hPalt : P = FreeGroup.invRev q ++ FreeGroup.invRev T := by
        simpa only [FreeGroup.invRev_invRev, FreeGroup.invRev_append] using
          congrArg FreeGroup.invRev hPinv
      have hcompare : p ++ S = FreeGroup.invRev q ++ FreeGroup.invRev T :=
        hP.symm.trans hPalt
      rcases List.append_eq_append_iff.mp hcompare with
        ⟨J, hinvq, hS⟩ | ⟨J, hp, hinvT⟩
      · have hq : q = FreeGroup.invRev J ++ FreeGroup.invRev p := by
          simpa only [FreeGroup.invRev_invRev, FreeGroup.invRev_append] using
            congrArg FreeGroup.invRev hinvq
        have hJ : J <+: D₁ := by
          rw [hD₁word, hS]
          exact ⟨FreeGroup.invRev T ++ W, by simp only [List.append_assoc]⟩
        have hnew : p ++ D₃ ++ q = p ++ (D₃ ++ FreeGroup.invRev J) ++ FreeGroup.invRev p := by
          rw [hq]
          simp only [List.append_assoc]
        rw [hnew, reduceCyclically_conjugate]
        have hJinv : FreeGroup.invRev J <:+ FreeGroup.invRev D₁ := by
          obtain ⟨R, hR⟩ := hJ
          exact ⟨FreeGroup.invRev R, by rw [← hR, FreeGroup.invRev_append]⟩
        exact htwo _ _ hD₃ (hsub hD₁ hJinv.isInfix)
      · have hJ : J <+: FreeGroup.invRev D₂ := by
          rw [hD₂word, FreeGroup.invRev_append, hinvT]
          exact ⟨S ++ FreeGroup.invRev W, by simp only [List.append_assoc]⟩
        have hnew : p ++ D₃ ++ q = FreeGroup.invRev q ++ (J ++ D₃) ++
            FreeGroup.invRev (FreeGroup.invRev q) := by
          rw [hp, FreeGroup.invRev_invRev]
          simp only [List.append_assoc]
        rw [hnew, reduceCyclically_conjugate]
        exact htwo _ _ (hsub hD₂ hJ.isInfix) hD₃
  · rcases List.append_eq_append_iff.mp hright with ⟨T, hWright, hq⟩ | ⟨T, hD₂word, hPinv⟩
    · have hS : S <:+: W := (show S <+: W from ⟨D₁, hWleft.symm⟩).isInfix
      have hT : T <:+: W := (show T <:+ W from ⟨D₂, hWright.symm⟩).isInfix
      have hnew : p ++ D₃ ++ q = P ++ (S ++ D₃ ++ T) ++ FreeGroup.invRev P := by
        rw [hp, hq]
        simp only [List.append_assoc]
      rw [hnew, reduceCyclically_conjugate]
      exact hthree _ _ _ (hsub hW hS) hD₃ (hsub hW hT)
    · have hP : P = FreeGroup.invRev q ++ FreeGroup.invRev T := by
        simpa only [FreeGroup.invRev_invRev, FreeGroup.invRev_append] using
          congrArg FreeGroup.invRev hPinv
      have hTinv : FreeGroup.invRev T <:+: FreeGroup.invRev D₂ := by
        rw [hD₂word, FreeGroup.invRev_append]
        exact List.infix_append_left
      have hS : S <:+: W := (show S <+: W from ⟨D₁, hWleft.symm⟩).isInfix
      have hnew : p ++ D₃ ++ q = FreeGroup.invRev q ++ (FreeGroup.invRev T ++ S ++ D₃) ++
          FreeGroup.invRev (FreeGroup.invRev q) := by
        rw [hp, hP, FreeGroup.invRev_invRev]
        simp only [List.append_assoc]
      rw [hnew, reduceCyclically_conjugate]
      exact hthree _ _ _ (hsub hD₂ hTinv) (hsub hW hS) hD₃

/-- A factor of a concatenation splits into factors of its two parts; an empty
factor records the cases where the occurrence stays on one side. -/
theorem exists_infix_append_split {α : Type*} (u X Y : List α) (hu : u <:+: X ++ Y) :
    ∃ A B : List α, u = A ++ B ∧ A <:+: X ∧ B <:+: Y := by
  rcases List.infix_append_iff.mp hu with hX | hY | hcross
  · exact ⟨u, [], (List.append_nil u).symm, hX, List.nil_infix⟩
  · exact ⟨[], u, (List.nil_append u).symm, List.nil_infix, hY⟩
  · obtain ⟨A, B, hword, hA, hB⟩ := hcross
    exact ⟨A, B, hword, hA.isInfix, hB.isInfix⟩

/-- The corresponding factor decomposition for three consecutive pieces. -/
theorem exists_infix_three_parts {α : Type*} (u X Y Z : List α) (hu : u <:+: X ++ Y ++ Z) :
    ∃ A B C : List α, u = A ++ B ++ C ∧ A <:+: X ∧ B <:+: Y ∧ C <:+: Z := by
  obtain ⟨U, C, hword, hU, hC⟩ := exists_infix_append_split u (X ++ Y) Z hu
  obtain ⟨A, B, hAB, hA, hB⟩ := exists_infix_append_split U X Y hU
  exact ⟨A, B, C, by rw [hword, hAB], hA, hB, hC⟩

end ART
