/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PseudolineArrangements.Arrangement
public import LeanPool.PseudolineArrangements.Cartographic
public import LeanPool.PseudolineArrangements.Cells
public import LeanPool.PseudolineArrangements.Chirotope
public import LeanPool.PseudolineArrangements.Coset
public import LeanPool.PseudolineArrangements.DoubleCover
public import LeanPool.PseudolineArrangements.FlagSystem
public import LeanPool.PseudolineArrangements.Orientability
public import LeanPool.PseudolineArrangements.Realizable
public import LeanPool.PseudolineArrangements.Regular
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_isConnected_iff_preconnected_flagGraph.{u_1} :
    ∀ {n : ℕ} {D : Type u_1} (G : LeanPool.PseudolineArrangements.GMap n D),
      G.IsConnected ↔ G.flagGraph.Preconnected :=
  _root_.LeanPool.PseudolineArrangements.GMap.isConnected_iff_preconnected_flagGraph

public theorem problem_isConnected_orientationDoubleCover_iff.{u_1} :
    ∀ {n : ℕ} {D : Type u_1} (G : LeanPool.PseudolineArrangements.GMap n D) [Nonempty D],
      (∀ (i : Fin (n + 1)) (d : D), (G.adj i : D → D) d ≠ d) →
        (G.orientationDoubleCover.IsConnected ↔ G.IsConnected ∧ ¬G.IsOrientable) :=
  _root_.LeanPool.PseudolineArrangements.GMap.isConnected_orientationDoubleCover_iff

public theorem problem_natCard_cell_orientationDoubleCover.{u_1} :
    ∀ {D : Type u_1} (G : LeanPool.PseudolineArrangements.GMap2 D),
      LeanPool.PseudolineArrangements.GMap.IsClosedSurface G →
        ∀ (i : Fin 3),
          Nat.card.{u_1}
              ((LeanPool.PseudolineArrangements.GMap.orientationDoubleCover G).Cell i) =
            2 * Nat.card.{u_1} (LeanPool.PseudolineArrangements.GMap.Cell G i) :=
  _root_.LeanPool.PseudolineArrangements.GMap.natCard_cell_orientationDoubleCover

public theorem problem_isChirotope_ofVectorsFun.{u_1, u_2} :
    ∀ {r : ℕ} {E : Type u_1} {𝕜 : Type u_2} [Field 𝕜] [LinearOrder 𝕜]
      [IsStrictOrderedRing 𝕜] (v : E → Fin r → 𝕜),
      Eq (α := Submodule 𝕜 (Fin r → 𝕜)) (Submodule.span 𝕜 (Set.range v)) ⊤ →
        LeanPool.PseudolineArrangements.IsChirotope
          (LeanPool.PseudolineArrangements.Chirotope.ofVectorsFun v) :=
  _root_.LeanPool.PseudolineArrangements.Chirotope.isChirotope_ofVectorsFun

public theorem problem_isChirotope_reorientFun.{u_1} :
    ∀ {r : ℕ} {E : Type u_1} (χ : LeanPool.PseudolineArrangements.Chirotope r E)
      (A : Set E),
      LeanPool.PseudolineArrangements.IsChirotope
        (LeanPool.PseudolineArrangements.Chirotope.reorientFun χ.toFun A) :=
  _root_.LeanPool.PseudolineArrangements.Chirotope.isChirotope_reorientFun

public theorem problem_chiFun_ofLines :
    ∀ {n : ℕ} (a b : Fin n → ℝ) (ha : StrictAnti a),
      (LeanPool.PseudolineArrangements.MonotoneArrangement.ofLines a b ha).chiFun =
        LeanPool.PseudolineArrangements.Chirotope.ofVectorsFun
          (LeanPool.PseudolineArrangements.MonotoneArrangement.lineVectors a b) :=
  _root_.LeanPool.PseudolineArrangements.MonotoneArrangement.chiFun_ofLines

public theorem problem_isUniform_chiFun_iff :
    ∀ {n : ℕ} (A : LeanPool.PseudolineArrangements.MonotoneArrangement n),
      LeanPool.PseudolineArrangements.Chirotope.IsUniform A.chiFun ↔ A.IsSimple :=
  _root_.LeanPool.PseudolineArrangements.MonotoneArrangement.isUniform_chiFun_iff

public theorem problem_exists_monoidHom_stringCoxeterMatrix_iff.{u_1} :
    ∀ {n : ℕ} {D : Type u_1} (G : LeanPool.PseudolineArrangements.GMap n D) (p : Fin n → ℕ)
      (hp : ∀ (i : Fin n), p i ≠ 1),
      (∃ (ψ :
          (LeanPool.PseudolineArrangements.stringCoxeterMatrix n p hp).Group →*
            Equiv.Perm D),
          ∀ (i : Fin (n + 1)),
            (ψ :
                  (LeanPool.PseudolineArrangements.stringCoxeterMatrix n p hp).Group →
                    Equiv.Perm D)
                ((LeanPool.PseudolineArrangements.stringCoxeterMatrix n p hp).simple i) =
              G.adj i) ↔
        ∀ (i : Fin n), (G.adj i.castSucc * G.adj i.succ) ^ p i = 1 :=
  _root_.LeanPool.PseudolineArrangements.GMap.exists_monoidHom_stringCoxeterMatrix_iff

public theorem problem_nonempty_iso_cosetGMap_iff :
    ∀ {n : ℕ} (H K : Subgroup (LeanPool.PseudolineArrangements.cartographicGroup n)),
      Nonempty
          ((LeanPool.PseudolineArrangements.GMap.cosetGMap H).Iso
            (LeanPool.PseudolineArrangements.GMap.cosetGMap K)) ↔
        ∃ (g : LeanPool.PseudolineArrangements.cartographicGroup n),
          K =
            HSMul.hSMul (α := MulAut (LeanPool.PseudolineArrangements.cartographicGroup n))
              (self :=
              (@instHSMul _ _
                  (@SemigroupAction.toSMul _ _ Monoid.toSemigroup
                    (MulAction.toSemigroupAction (self := Subgroup.pointwiseMulAction))) :
                HSMul (MulAut (LeanPool.PseudolineArrangements.cartographicGroup n))
                  (Subgroup (LeanPool.PseudolineArrangements.cartographicGroup n))
                  (Subgroup (LeanPool.PseudolineArrangements.cartographicGroup n))))
              ((MulAut.conj :
                    LeanPool.PseudolineArrangements.cartographicGroup n →
                      MulAut (LeanPool.PseudolineArrangements.cartographicGroup n))
                  g :
                MulAut (LeanPool.PseudolineArrangements.cartographicGroup n))
              H :=
  _root_.LeanPool.PseudolineArrangements.GMap.nonempty_iso_cosetGMap_iff

public theorem problem_isOrientable_iff_not_isPretransitive_evenMonodromy.{u_1} :
    ∀ {D : Type u_1} [Nonempty D] (G : LeanPool.PseudolineArrangements.GMap2 D),
      LeanPool.PseudolineArrangements.GMap.IsConnected G →
        LeanPool.PseudolineArrangements.GMap.IsClosedSurface G →
          (LeanPool.PseudolineArrangements.GMap.IsOrientable G ↔
            ¬MulAction.IsPretransitive
                (↥(LeanPool.PseudolineArrangements.GMap.evenMonodromy G)) D) :=
  _root_.LeanPool.PseudolineArrangements.GMap.isOrientable_iff_not_isPretransitive_evenMonodromy

public theorem problem_isRegular_iff_isPretransitive_aut.{u_1} :
    ∀ {n : ℕ} {D : Type u_1} (G : LeanPool.PseudolineArrangements.GMap n D),
      G.IsConnected → (G.IsRegular ↔ MulAction.IsPretransitive (↥G.aut) D) :=
  _root_.LeanPool.PseudolineArrangements.GMap.isRegular_iff_isPretransitive_aut

public theorem problem_isRegular_ofGroup.{u_2} :
    ∀ {n : ℕ} {W : Type u_2} [Group W] (ρ : Fin (n + 1) → W)
      (hρ : ∀ (i : Fin (n + 1)), ρ i * ρ i = 1)
      (hfar : ∀ (i j : Fin (n + 1)), (↑i : ℕ) + 2 ≤ (↑j : ℕ) → Commute (ρ i) (ρ j)),
      Eq (α := Subgroup W) (Subgroup.closure (Set.range ρ)) ⊤ →
        (LeanPool.PseudolineArrangements.GMap.ofGroup ρ hρ hfar).IsRegular ∧
          Nonempty.{u_2 + 1}
            (↥(LeanPool.PseudolineArrangements.GMap.ofGroup ρ hρ hfar).aut ≃* Wᵐᵒᵖ) :=
  _root_.LeanPool.PseudolineArrangements.GMap.isRegular_ofGroup
