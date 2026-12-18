/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Repiece
public import LeanPool.AbstractElementaryCategoricity.Section14.BasisPartition
public import LeanPool.AbstractElementaryCategoricity.Section10.PointMatroid

/-!
# Hole tip `infra_14_2_su_system` (Lemma 14.2, the closed submodels form a subsystem)

aec.tex 5312–5322 (Lemma 14.2, proof): "Coherence makes all successive and vertex inclusions
strong ... Put I_{s,-} = H_{s,-} ∩ P(U_{s,-}) ... Every point of P(U_{t,-}) ... occurs in a
finite-stage model, and its supporting coordinates were subsequently placed at their own labels.
Conversely, each point set P(U_{t,-}) ... is relatively closed in the ambient model and contains
all selected coordinates below t. Therefore P(U_{t,-}) = cl(⋃_{s ∈ L, s ⊆ t} I_{s,-}) ... The
selected pieces are subsets of the single global independent basis and hence are independent
together. ... Finally, the selected subsets increase when old subsystems are included. Being
subsets of the same global basis proves the relative independence requirement for their
inclusions, using the criterion of Lemma 11.4."

One side at a time: strong submodels `U t ≤_K X_t` closed under the inclusions, containing the
point `M₀`, and carrying a finite support (from the selected coordinates `H_s ∩ U_s`) for each of
their points form a pointed subsystem with pieces `H_s ∩ U_s`, mapping into `X` re-pieced by the
fixed partition, through which every old subsystem inside the `U t` factors.
INTERPRETATION (Dec 15): the subsystem root is above the fixed-diagram threshold (`hUbig`), so the
fixed diagram ∆ restricts to it (aec.tex 5188 γ "above all fixed point and single-model
thresholds").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Closure pulls back along an injective map that preserves and reflects independence. -/
theorem su_inClosure_preimage {α β : Type u} (f : α → β) (hf : Function.Injective f)
    {indepA : Set α → Prop} {indepB : Set β → Prop}
    (hpres : ∀ S : Set α, indepA S ↔ indepB (f '' S)) {A : Set α} {x : α}
    (hx : InClosure indepB (f '' A) (f x)) : InClosure indepA A x := by
  obtain ⟨F, hFA, hFin, S, ⟨hSF, hSI, hSmax⟩, hxS⟩ := hx
  have hFeq : f '' (f ⁻¹' F ∩ A) = F := by
    ext y; constructor
    · rintro ⟨a, ⟨ha, -⟩, rfl⟩; exact ha
    · intro hy
      obtain ⟨a, ha, rfl⟩ := hFA hy
      exact ⟨a, ⟨hy, ha⟩, rfl⟩
  have hSeq : f '' (f ⁻¹' S) = S :=
    Set.image_preimage_eq_of_subset (hSF.trans (hFeq ▸ Set.image_subset_range _ _))
  refine ⟨f ⁻¹' F ∩ A, Set.inter_subset_right,
    (hFin.preimage hf.injOn).subset Set.inter_subset_left, f ⁻¹' S, ?_, ?_⟩
  · refine (MaximallyIndependent.image f hf hpres).mpr ?_
    rw [hFeq, hSeq]
    exact ⟨hSF, hSI, hSmax⟩
  · rw [IndependentlyExtends.image f hf hpres, hSeq]
    exact hxS

theorem infra_14_2_su_system (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (PX : X.IsPointed D)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier) (hbasX : PX.IsBasisPartition HX)
    (U : Finset (Fin n) → Model K.τ)
    (i : ∀ t, Language.Embedding K.τ (U t).carrier (X.vertex t).carrier)
    (hU : ∀ t, K.Mem (U t)) (hi : ∀ t, K.Strong (i t))
    (hUbig : D.diagramBound ≤ Model.card (U ∅))
    (hle : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (y : (U s).carrier),
      X.le hst (i s y) ∈ Set.range (i t))
    (hcopy : ∀ t a, PX.copy t a ∈ Set.range (i t))
    (hsupp : ∀ t (y : (U t).carrier), i t y ∈ X.inP t →
      InClosure (X.indep t)
        {w | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ z ∈ Set.range (i s) ∧
          X.le hst z = w} (i t y)) :
    ∃ (UX : GeometricSystem K n L) (PUX : UX.IsPointed D)
      (intoX : GeometricArrow K UX (X.repiece HX)),
      (∀ t, (intoX.onVertex t).comp (PUX.copy t) = PX.copy t) ∧
      (∀ t, Set.range (intoX.onVertex t) = Set.range (i t)) ∧
      (∀ s (hs : s ∈ L), intoX.onVertex s '' UX.piece s hs = HX s hs ∩ Set.range (i s)) ∧
      ∀ (OldX : GeometricSystem K n L) (POX : OldX.IsPointed D)
        (oldX : GeometricArrow K OldX (X.repiece HX)),
        (∀ t, (oldX.onVertex t).comp (POX.copy t) = PX.copy t) →
        (∀ t, Set.range (oldX.onVertex t) ⊆ Set.range (i t)) →
        ∃ keepX : GeometricArrow K OldX UX, keepX.IsPointed POX PUX ∧
          ∀ t, (intoX.onVertex t).comp (keepX.onVertex t) = oldX.onVertex t := by
  classical
  have hcomp_strong : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t),
      K.Strong ((X.le hst).comp (i s)) := fun {s t} hst =>
    K.strong_trans (i s) (X.le hst) (hi s) (X.le_strong hst)
  let leU : ∀ {s t : Finset (Fin n)}, s ⊆ t →
      Language.Embedding K.τ (U s).carrier (U t).carrier :=
    fun {s t} hst => factorEmbedding ((X.le hst).comp (i s)) (i t) (fun y => hle hst y)
  have hleU : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (y : (U s).carrier),
      i t (leU hst y) = X.le hst (i s y) := fun {s t} hst y =>
    factorEmbedding_apply _ _ _ y
  let copyU : ∀ t, Language.Embedding K.τ D.M0.carrier (U t).carrier := fun t =>
    factorEmbedding (PX.copy t) (i t) (hcopy t)
  have hcopyU : ∀ t a, i t (copyU t a) = PX.copy t a := fun t a =>
    factorEmbedding_apply _ _ _ a
  have hcopyUc : ∀ t, (i t).comp (copyU t) = PX.copy t := fun t =>
    factorEmbedding_comp _ _ _
  have hcardU : ∀ t, D.lam0 ≤ Model.card (U t) := fun t => by
    rw [← D.card_eq]; exact mk_le_of_injective (copyU t).injective
  have hcopyS : ∀ t, K.Strong (copyU t) := fun t =>
    strong_factorEmbedding _ _ (PX.copy_strong t) (hi t) _
  have hXmem : ∀ t, K.Mem (X.vertex t) := X.inK
  -- independence pulls back
  have hindep : ∀ t (S : Set (U t).carrier),
      X.indep t (i t '' S) ↔ pointIndep D (U t) (copyU t) S := fun t S => by
    rw [PX.indep_eq]
    exact (infra_pm_indep_map K D hD (U t) (copyU t) (hU t) (hcopyS t) (hcardU t) hls0
      (X.vertex t) (PX.copy t) (i t) (hXmem t) (PX.copy_strong t) (hi t) (hcopyUc t) S).symm
  have hpoint : ∀ t (y : (U t).carrier),
      InPointSet D (U t) (copyU t) y ↔ InPointSet D (X.vertex t) (PX.copy t) (i t y) := by
    intro t y
    constructor
    · exact point_image K D hD _ _ _ _ (i t) (hU t) (hXmem t) (hcopyS t) (hi t) (hcopyUc t)
    · exact point_of_image K D hD _ _ _ _ (i t) (hU t) (hXmem t) (hcopyS t) (hi t)
        (hcopyUc t) (hcardU t) hls0
  let lowerU : ∀ t, Set (U t).carrier := fun t =>
    {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ i s ⁻¹' HX s hs ∧ leU hst z = y}
  let UX : GeometricSystem K n L :=
    { admissible := X.admissible
      level := X.level
      vertex := U
      inK := hU
      le := leU
      le_strong := fun hst => strong_factorEmbedding _ _ (hcomp_strong hst) (hi _) _
      le_refl := fun s => by
        ext y; apply (i s).injective
        rw [hleU, X.le_refl]; rfl
      le_trans := fun hst htu => by
        ext y; apply (i _).injective
        simp only [Language.Embedding.comp_apply]
        rw [hleU, hleU, hleU, X.le_trans]; rfl
      indep := fun t S => X.indep t (i t '' S)
      inP := fun t => PointClosureOf (fun S => X.indep t (i t '' S)) (lowerU t)
      piece := fun s hs => i s ⁻¹' HX s hs
      pieceRank := fun s hs => #(i s ⁻¹' HX s hs)
      piece_card := fun _ _ => rfl
      span := fun _ => rfl }
  have hsingle : ∀ t (y : (U t).carrier),
      X.indep t (i t '' {y}) ↔ InPointSet D (U t) (copyU t) y := fun t y => by
    rw [hindep]; exact pointIndep_singleton_iff D hD (U t) (copyU t) (hU t) y
  let PUX : UX.IsPointed D :=
    { copy := copyU
      copy_strong := hcopyS
      copy_delta := fun t => D.Delta_reflect _ _ _ (i t) (hi t)
        (by rw [hcopyUc]; exact PX.copy_delta t)
      root_diagram := D.HasDiagram_reflect _ _ _ (i ∅) (hU ∅) (hi ∅) hUbig
        (by rw [hcopyUc]; exact PX.root_diagram)
      copy_comm := fun {s t} hst => by
        ext a; apply (i t).injective
        change i t (leU hst (copyU s a)) = i t (copyU t a)
        rw [hleU, hcopyU, hcopyU]
        exact congrArg (fun e => e a) (PX.copy_comm hst)
      inP_eq := fun t => by
        ext y
        constructor
        · intro hy
          exact (hsingle t y).1 hy.1
        · intro hy
          refine ⟨(hsingle t y).2 hy, ?_⟩
          have hXP : i t y ∈ X.inP t := by rw [PX.inP_eq]; exact (hpoint t y).1 hy
          refine su_inClosure_preimage (i t) (i t).injective (fun S => Iff.rfl) ?_
          refine InClosure.mono ?_ (hsupp t y hXP)
          rintro w ⟨s, hs, hst, z, hz, ⟨y', rfl⟩, rfl⟩
          exact ⟨leU hst y', ⟨s, hs, hst, y', hz, rfl⟩, hleU hst y'⟩
      indep_eq := fun t S => hindep t S
      piece_disjoint := fun s hs t ht hne => by
        refine Set.disjoint_left.2 ?_
        rintro y ⟨z, hz, rfl⟩ ⟨z', hz', heq⟩
        refine Set.disjoint_left.1 (hbasX.1 s hs t ht hne) ⟨i s z, hz, rfl⟩ ⟨i t z', hz', ?_⟩
        have h1 := congrArg (i Finset.univ) heq
        change i Finset.univ (leU _ z') = i Finset.univ (leU _ z) at h1
        rw [hleU, hleU] at h1
        exact h1
      piece_indep := fun F hF hsub => by
        refine (hindep Finset.univ F).1 ?_
        rw [PX.indep_eq]
        refine hbasX.2 _ (hF.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨s, hs, z, hz, rfl⟩ := hsub hy
        exact ⟨s, hs, i s z, hz, (hleU _ z).symm⟩ }
  let intoX : GeometricArrow K UX (X.repiece HX) :=
    { onVertex := i
      onVertex_strong := hi
      comm := fun {s t} hst => by
        ext y
        exact hleU hst y
      extends_piece := fun s hs => Set.image_preimage_subset _ _
      indep_image := fun t S => Iff.rfl }
  refine ⟨UX, PUX, intoX, hcopyUc, fun t => rfl,
    fun s hs => Set.image_preimage_eq_inter_range, ?_⟩
  intro OldX POX oldX hpt hsub
  let keepOn : ∀ t, Language.Embedding K.τ (OldX.vertex t).carrier (U t).carrier := fun t =>
    factorEmbedding (oldX.onVertex t) (i t) (fun y => hsub t ⟨y, rfl⟩)
  have hkeep : ∀ t y, i t (keepOn t y) = oldX.onVertex t y := fun t y =>
    factorEmbedding_apply _ _ _ y
  let keepX : GeometricArrow K OldX UX :=
    { onVertex := keepOn
      onVertex_strong := fun t => strong_factorEmbedding _ _ (oldX.onVertex_strong t) (hi t) _
      comm := fun {s t} hst => by
        ext y; apply (i t).injective
        change i t (keepOn t (OldX.le hst y)) = i t (leU hst (keepOn s y))
        rw [hkeep, hleU, hkeep]
        exact congrArg (fun e => e y) (oldX.comm hst)
      extends_piece := fun s hs => by
        rintro _ ⟨z, hz, rfl⟩
        change i s (keepOn s z) ∈ HX s hs
        rw [hkeep]
        exact oldX.extends_piece s hs ⟨z, hz, rfl⟩
      indep_image := fun t S => by
        change OldX.indep t S ↔ X.indep t (i t '' (keepOn t '' S))
        rw [Set.image_image]
        simp only [hkeep]
        exact oldX.indep_image t S }
  refine ⟨keepX, fun t => ?_, fun t => factorEmbedding_comp _ _ _⟩
  ext a; apply (i t).injective
  change i t (keepOn t (POX.copy t a)) = i t (copyU t a)
  rw [hkeep, hcopyU]
  exact congrArg (fun e => e a) (hpt t)

end
end AEC
