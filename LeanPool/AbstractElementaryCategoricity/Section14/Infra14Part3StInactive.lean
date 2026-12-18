/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.LiftStage

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:203-208
- step: As before, an inactive top equals a proper active vertex and its prescribed map already
  gives the conclusion.
- excerpt: As before, an inactive top equals a proper active vertex and its prescribed map already
  gives the conclusion. Assume the top is active.

Inactive top (aec.tex 5254). Hypotheses: the pieces have the assignment, all at least γ, and γ is
the section's standing choice (Corollary 10.10 through `hγbasis`, aec.tex 5188/5196 "Corollary
10.10 shows that the same formula gives ‖X_t‖. It also shows that an inactive vertex equals
X_{a_L(t)}").
REPAIR OF STUB DECOMPOSITION (Dec 15): `hγinact` is the section's standing choice of γ above
Corollary 10.10's no-growth threshold in the form used for inactive vertices (aec.tex 5188 "Choose
it strictly above the no-growth threshold λ of Corollary 10.10"; 5196 "It also shows that an
inactive vertex equals X_{a_L(t)}"), the threshold of `infra_12_2_inactive_bij`; Theorem 14.3 makes
the choice in `infra_14_3_remaining`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

private noncomputable def equivOfBij143 {L : Language} {M N : Type u} [L.Structure M]
    [L.Structure N] (f : M ↪[L] N) (hb : Function.Bijective (f : M → N)) : M ≃[L] N where
  toFun := f
  invFun := (Equiv.ofBijective (f : M → N) hb).invFun
  left_inv := (Equiv.ofBijective (f : M → N) hb).left_inv
  right_inv := (Equiv.ofBijective (f : M → N) hb).right_inv
  map_fun' := f.map_fun'
  map_rel' := f.map_rel'

theorem infra_14_3_st_inactive (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (_hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (_hγ : ℵ₀ ≤ γ) (_hls0 : ls K ≤ D.lam0) (_hγ0 : D.lam0 < γ)
    (_hγΔ : D.diagramBound ≤ γ)
    (_hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    (hγinact : ∀ {n : ℕ} {L : Set (Finset (Fin n))} (X : GeometricSystem K n L)
      (_PX : X.IsPointed D) {t a : Finset (Fin n)} (ha : IsLargestActive L t a),
      γ ≤ Model.card (X.vertex a) → Function.Bijective (X.le ha.2.1))
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (htop : Finset.univ ∉ L)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY) :
    BoundaryExtendsToTop PX PY h := by
  obtain ⟨a, ha⟩ := hL.exists_largest (Finset.univ : Finset (Fin n))
  have hne : a ≠ Finset.univ := fun h' => htop (h' ▸ ha.1)
  have hcard' : ∀ (Z : GeometricSystem K n L), (∀ s (hs : s ∈ L), γ ≤ Z.pieceRank s hs) →
      ∀ b, b ∈ L → γ ≤ Model.card (Z.vertex b) := by
    intro Z hZ b hb
    refine (hZ b hb).trans ?_
    rw [← Z.piece_card b hb]
    exact Cardinal.mk_set_le _
  have hcard : ∀ (Z : GeometricSystem K n L), (∀ s (hs : s ∈ L), γ ≤ Z.pieceRank s hs) →
      γ ≤ Model.card (Z.vertex a) := fun Z hZ => hcard' Z hZ a ha.1
  have bX : Function.Bijective (X.le ha.2.1) := hγinact X PX ha
    (hcard X fun s hs => (hassign s hs).1 ▸ A.lower s hs)
  have bY : Function.Bijective (Y.le ha.2.1) := hγinact Y PY ha
    (hcard Y fun s hs => (hassign s hs).2 ▸ A.lower s hs)
  let φX := equivOfBij143 (X.le ha.2.1) bX
  let φY := equivOfBij143 (Y.le ha.2.1) bY
  have Xtr : ∀ {r s t : Finset (Fin n)} (h1 : r ⊆ s) (h2 : s ⊆ t) (h3 : r ⊆ t) z,
      X.le h2 (X.le h1 z) = X.le h3 z :=
    fun h1 h2 h3 z => (congrArg (fun e => e z) (X.le_trans h1 h2)).symm
  have Ytr : ∀ {r s t : Finset (Fin n)} (h1 : r ⊆ s) (h2 : s ⊆ t) (h3 : r ⊆ t) z,
      Y.le h2 (Y.le h1 z) = Y.le h3 z :=
    fun h1 h2 h3 z => (congrArg (fun e => e z) (Y.le_trans h1 h2)).symm
  have hcP : ∀ r s (hr : r ≠ Finset.univ) (hs : s ≠ Finset.univ) (hrs : r ⊆ s) z,
      h.onFace s hs (X.le hrs z) = Y.le hrs (h.onFace r hr z) :=
    fun r s hr hs hrs z => congrArg (fun e => e z) (h.comm r s hr hs hrs)
  let e := φY.comp ((h.onFace a hne).comp φX.symm)
  have hE : ∀ w, e (X.le ha.2.1 w) = Y.le ha.2.1 (h.onFace a hne w) := by
    intro w
    change φY (h.onFace a hne (φX.symm (φX w))) = _
    rw [Language.Equiv.symm_apply_apply]
    rfl
  refine ⟨e, strong_of_equiv K _ (X.inK _), ?_, ?_⟩
  · intro m
    have hc : PX.copy Finset.univ m = X.le ha.2.1 (PX.copy a m) :=
      (congrArg (fun e => e m) (PX.copy_comm ha.2.1)).symm
    rw [hc, hE, hpt a hne m]
    exact congrArg (fun e => e m) (PY.copy_comm ha.2.1)
  · intro s hs x
    obtain ⟨b, hb⟩ := hL.exists_largest s
    have hba : b ⊆ a := ha.2.2 b hb.1 (Finset.subset_univ b)
    have hbne : b ≠ Finset.univ := fun h' => hs (Finset.eq_univ_of_forall fun i =>
      hb.2.1 (h' ▸ Finset.mem_univ i))
    have bXs : Function.Bijective (X.le hb.2.1) := hγinact X PX hb
      (hcard' X (fun s hs => (hassign s hs).1 ▸ A.lower s hs) b hb.1)
    obtain ⟨w, rfl⟩ := bXs.2 x
    rw [Xtr hb.2.1 (Finset.subset_univ s) (Finset.subset_univ b) w,
      ← Xtr hba ha.2.1 (Finset.subset_univ b) w, hE, hcP b a hbne hne hba w,
      Ytr hba ha.2.1 (Finset.subset_univ b), hcP b s hbne hs hb.2.1 w,
      Ytr hb.2.1 (Finset.subset_univ s) (Finset.subset_univ b)]

end
end AEC
