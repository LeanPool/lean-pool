/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3Base
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3Step
public import LeanPool.AbstractElementaryCategoricity.Section10.Results

/-!
# Hole tip `infra_14_3_remaining`

Cardinal induction for Theorem 14.3. The uniform level is the base. At a larger maximum the
inductive step applies, using the hypothesis at every strictly smaller maximum.
The uniform level is chosen above the fixed-diagram threshold as well (aec.tex 5188 "Choose it
strictly above the no-growth threshold λ of Corollary 10.10, and above all fixed point and
single-model thresholds"); REPAIR OF STUB DECOMPOSITION (Dec 15): the choice is made here and
passed to `infra_14_3_step` as `hγΔ`, which Lemma 14.2 needs.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ γ : Cardinal.{u}, aleph0 ≤ γ ∧
      ∀ {n : ℕ} {L : Set (Finset (Fin n))}, Admissible n L →
      ∀ (A : CardinalAssignment n L γ)
        (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        (∀ s (hs : s ∈ L), X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s) →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
          BoundaryExtendsToTop PX PY h := by
  classical
  obtain ⟨lam, hlam0, -, -, hrank⟩ := corollary_10_10 K D hD hD0 hls0
  obtain ⟨lamI, -, hbijI⟩ := infra_12_2_inactive_bij K D hD hD0 hls0
  obtain ⟨γ, hγlam, hγ, hbase⟩ := infra_14_3_base K D hD hD0 hls0
    (max (max (Order.succ lam) D.diagramBound) lamI)
  have hlamγ : lam < γ := (Order.lt_succ lam).trans_le
    ((le_max_left _ _).trans ((le_max_left _ _).trans hγlam))
  have hγΔ : D.diagramBound ≤ γ := (le_max_right _ _).trans ((le_max_left _ _).trans hγlam)
  have hγinact : ∀ {n : ℕ} {L : Set (Finset (Fin n))} (X : GeometricSystem K n L)
      (PX : X.IsPointed D) {t a : Finset (Fin n)} (ha : IsLargestActive L t a),
      γ ≤ Model.card (X.vertex a) → Function.Bijective (X.le ha.2.1) :=
    by intro n L X PX t a ha hc; exact hbijI X PX ha (((le_max_right _ _).trans hγlam).trans hc)
  have hγ0 : D.lam0 < γ := hlam0.trans hlamγ
  have hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M :=
    fun M hM hγM Q hQ hspan => hrank M hM (hlamγ.trans_le hγM) Q hQ hspan
  refine ⟨γ, hγ, ?_⟩
  let lift (ρ : Cardinal.{u}) : Prop :=
    γ ≤ ρ ∧
      ∀ {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
        (A : CardinalAssignment n L γ)
        (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
        (hassign : ∀ s (hs : s ∈ L),
          X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
        (hmax : ∀ s, s ∈ L → A.kappa s ≤ ρ)
        (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
          BoundaryExtendsToTop PX PY h
  have hlift : ∀ ρ, γ ≤ ρ → lift ρ := by
    intro ρ
    induction ρ using WellFoundedLT.induction with
    | ind ρ IH =>
      intro hργ
      refine ⟨hργ, ?_⟩
      intro n L hL A X Y PX PY hassign hmax h hpt
      let ι := {s : Finset (Fin n) // s ∈ L}
      have hι : Nonempty ι := ⟨⟨∅, hL.empty_mem⟩⟩
      have : Fintype ι := Fintype.ofFinite ι
      obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
        (fun s => A.kappa s.val) Finset.univ_nonempty
      have hle : ∀ s, s ∈ L → A.kappa s ≤ A.kappa i.val := fun s hs =>
        hi ⟨s, hs⟩ (Finset.mem_univ _)
      have hγm : γ ≤ A.kappa i.val := A.lower i.val i.property
      have hbelowLift : ∀ {n' : ℕ} {L' : Set (Finset (Fin n'))} (hL' : Admissible n' L')
          (A' : CardinalAssignment n' L' γ)
          (X' Y' : GeometricSystem K n' L') (PX' : X'.IsPointed D) (PY' : Y'.IsPointed D)
          (hassign' : ∀ s (hs : s ∈ L'),
            X'.pieceRank s hs = A'.kappa s ∧ Y'.pieceRank s hs = A'.kappa s)
          (hbelow : ∀ s, s ∈ L' → A'.kappa s < ρ)
          (h' : PrescribedBoundaryIso K X' Y'), h'.IsPointed PX' PY' →
            BoundaryExtendsToTop PX' PY' h' := by
        intro n' L' hL' A' X' Y' PX' PY' hassign' hbelow h' hpt'
        let ι' := {s : Finset (Fin n') // s ∈ L'}
        have hι' : Nonempty ι' := ⟨⟨∅, hL'.empty_mem⟩⟩
        have : Fintype ι' := Fintype.ofFinite ι'
        obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.univ : Finset ι')
          (fun s => A'.kappa s.val) Finset.univ_nonempty
        have hlej : ∀ s, s ∈ L' → A'.kappa s ≤ A'.kappa j.val := fun s hs =>
          hj ⟨s, hs⟩ (Finset.mem_univ _)
        have hmρ : A'.kappa j.val < ρ := hbelow j.val j.property
        have hγj : γ ≤ A'.kappa j.val := A'.lower j.val j.property
        by_cases hjeq : A'.kappa j.val = γ
        · exact hbase hL' A' (fun s hs =>
            le_antisymm (by simpa [hjeq] using hlej s hs) (A'.lower s hs))
            X' Y' PX' PY' hassign' h' hpt'
        · have hγlt : γ < A'.kappa j.val := lt_of_le_of_ne hγj (fun h => hjeq h.symm)
          exact (IH (A'.kappa j.val) hmρ hγj).2 hL' A' X' Y' PX' PY' hassign' hlej h' hpt'
      by_cases hsmall : A.kappa i.val < ρ
      · exact hbelowLift hL A X Y PX PY hassign
          (fun s hs => (hle s hs).trans_lt hsmall) h hpt
      · have hEq : A.kappa i.val = ρ := le_antisymm (hmax i.val i.property) (le_of_not_gt hsmall)
        by_cases hgt : γ < ρ
        · exact infra_14_3_step K D hD hγ hls0 hγ0 hγΔ hγbasis hγinact hgt hbelowLift hL A X Y
            PX PY hassign hmax ⟨i.val, i.property, hEq⟩ h hpt
        · have hργ' : ρ = γ := le_antisymm (le_of_not_gt hgt) hργ
          exact hbase hL A (fun s hs =>
            le_antisymm ((hmax s hs).trans hργ'.le) (A.lower s hs)) X Y PX PY hassign h hpt
  intro n L hL A X Y PX PY hassign h hpt
  let ι := {s : Finset (Fin n) // s ∈ L}
  have hι : Nonempty ι := ⟨⟨∅, hL.empty_mem⟩⟩
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun s => A.kappa s.val) Finset.univ_nonempty
  have hle : ∀ s, s ∈ L → A.kappa s ≤ A.kappa i.val := fun s hs =>
    hi ⟨s, hs⟩ (Finset.mem_univ _)
  have hγm : γ ≤ A.kappa i.val := A.lower i.val i.property
  exact (hlift (A.kappa i.val) hγm).2 hL A X Y PX PY hassign hle h hpt

end
end AEC
