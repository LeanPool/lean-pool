/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5GlueSystem
public import LeanPool.AbstractElementaryCategoricity.Section11.GLRichExtension

/-!
# The shape of `G_L`, and realization up to isomorphism

- source: source/openai-tex/build/sections/11-geometric-systems.tex:41-43
- Proposition 11.7, proof (aec.tex 4428; `text.md:114`): "every object at an input level is
  isomorphic to its presentation". Definition 5.2 (`AEC/Section5/text.md:16`): "A working scheme
  consists of classes `C_µ`", whose arrows "are invariant under isomorphisms" (`text.md:18`).
  A working scheme codes its objects by a `Type u`, so a pointed system is realized by an object
  up to isomorphism, not by equality (as `SMObject.ofModel` / `SMObject.ofModelEquiv` do for the
  single-model scheme, `AEC/Section5/SingleModelScheme.lean`).

The Lean `GeometricSystem` names a witnessing partition (`piece`), which the text does not name
(aec.tex 4332). An isomorphism of the Lean structure is therefore an arrow that is bijective at
every vertex and carries each chosen piece onto the chosen piece. Such an arrow has an inverse
arrow (`GeometricArrow.exists_inverse`), and composing an arrow of Definition 11.1
(`PointedSystemMap`) with it on either side is again such an arrow
(`PointedSystemMap.exists_comp_iso`, `PointedSystemMap.exists_iso_comp`).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- The system shape of `G_L` (Definition 11.1: `X_t ≤ X_u` when `t ⊆ u`). -/
def glShape (n : ℕ) : SystemShape.{u} where
  Vertex := ULift.{u} (Finset (Fin n))
  vertexFinite := inferInstance
  specified i j := i.down ⊆ j.down

/-- The vertices of `glShape n` are the subsets of the axes. -/
def glVertex (n : ℕ) : (glShape.{u} n).Vertex ≃ Finset (Fin n) := Equiv.ulift

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}

namespace GeometricArrow

/-- An arrow carries the span of a family of pieces below `t` onto the span of their images. -/
theorem image_lowerOf {X Y : GeometricSystem K n L} (φ : GeometricArrow K X Y)
    (R : ∀ s, s ∈ L → Set (X.vertex s).carrier) (t : Finset (Fin n)) :
    φ.onVertex t '' {x | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ R s hs ∧ X.le hst z = x} =
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z,
        z ∈ φ.onVertex s '' R s hs ∧ Y.le hst z = y} := by
  ext y
  constructor
  · rintro ⟨x, ⟨s, hs, hst, z, hz, rfl⟩, rfl⟩
    have hc := DFunLike.congr_fun (φ.comm hst) z
    simp only [Language.Embedding.comp_apply] at hc
    exact ⟨s, hs, hst, φ.onVertex s z, ⟨z, hz, rfl⟩, hc.symm⟩
  · rintro ⟨s, hs, hst, _, ⟨z, hz, rfl⟩, rfl⟩
    have hc := DFunLike.congr_fun (φ.comm hst) z
    simp only [Language.Embedding.comp_apply] at hc
    exact ⟨X.le hst z, ⟨s, hs, hst, z, hz, rfl⟩, hc⟩

/-- A vertex-bijective arrow carries point closures onto point closures. -/
theorem image_pointClosure {X Y : GeometricSystem K n L} (φ : GeometricArrow K X Y)
    (bij : ∀ t, Function.Bijective (φ.onVertex t)) (t : Finset (Fin n))
    (A : Set (X.vertex t).carrier) :
    φ.onVertex t '' PointClosureOf (X.indep t) A =
      PointClosureOf (Y.indep t) (φ.onVertex t '' A) := by
  let e := Equiv.ofBijective _ (bij t)
  have hpres : ∀ S, X.indep t S ↔ Y.indep t (e '' S) := fun S => φ.indep_image t S
  exact (Glue115.PointClosureOf.image_equiv e hpres A).symm

/-- A vertex-bijective, piece-onto arrow carries the point sets onto the point sets. -/
theorem image_inP {X Y : GeometricSystem K n L} (φ : GeometricArrow K X Y)
    (bij : ∀ t, Function.Bijective (φ.onVertex t))
    (onto : ∀ s (hs : s ∈ L), φ.onVertex s '' X.piece s hs = Y.piece s hs) (t : Finset (Fin n)) :
    φ.onVertex t '' X.inP t = Y.inP t := by
  rw [X.span t, Y.span t, image_pointClosure φ bij, image_lowerOf φ X.piece t]
  simp only [onto]

/-- Lemma 11.4's transport of witnessing partitions, along an isomorphism of systems. -/
theorem witnessing_image {X Y : GeometricSystem K n L} (φ : GeometricArrow K X Y)
    (bij : ∀ t, Function.Bijective (φ.onVertex t))
    (onto : ∀ s (hs : s ∈ L), φ.onVertex s '' X.piece s hs = Y.piece s hs)
    {R : ∀ s, s ∈ L → Set (X.vertex s).carrier} (hR : X.IsWitnessingPartition R) :
    Y.IsWitnessingPartition (fun s hs => φ.onVertex s '' R s hs) := by
  have hle : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (A : Set (X.vertex s).carrier),
      Y.le hst '' (φ.onVertex s '' A) = φ.onVertex t '' (X.le hst '' A) := by
    intro s t hst A
    rw [Set.image_image, Set.image_image]
    refine Set.image_congr fun z _ => ?_
    have hc := DFunLike.congr_fun (φ.comm hst) z
    simp only [Language.Embedding.comp_apply] at hc
    exact hc.symm
  refine ⟨fun s hs t ht hst => ?_, fun F hF hsub => ?_, fun t => ?_⟩
  · simp only [hle]
    exact (Set.disjoint_image_iff (φ.onVertex _).injective).mpr (hR.1 s hs t ht hst)
  · have hsurj := (bij Finset.univ).2
    have himg : φ.onVertex Finset.univ '' (φ.onVertex Finset.univ ⁻¹' F) = F :=
      Set.image_preimage_eq F hsurj
    rw [← himg, ← φ.indep_image]
    refine hR.2.1 _ (hF.preimage (φ.onVertex _).injective.injOn) fun x hx => ?_
    obtain ⟨s, hs, _, ⟨z, hz, rfl⟩, hzx⟩ := hsub hx
    have hc := DFunLike.congr_fun (φ.comm (Finset.subset_univ s)) z
    simp only [Language.Embedding.comp_apply] at hc
    refine ⟨s, hs, z, hz, (φ.onVertex _).injective ?_⟩
    rw [hc, hzx]
  · rw [← image_inP φ bij onto, hR.2.2 t, image_pointClosure φ bij, image_lowerOf φ R t]

/-- A vertex-bijective, piece-onto arrow has an inverse arrow, which is again vertex-bijective
and piece-onto. -/
theorem exists_inverse {X Y : GeometricSystem K n L} (φ : GeometricArrow K X Y)
    (bij : ∀ t, Function.Bijective (φ.onVertex t))
    (onto : ∀ s (hs : s ∈ L), φ.onVertex s '' X.piece s hs = Y.piece s hs) :
    ∃ ψ : GeometricArrow K Y X,
      (∀ t, Function.Bijective (ψ.onVertex t)) ∧
      (∀ s (hs : s ∈ L), ψ.onVertex s '' Y.piece s hs = X.piece s hs) ∧
      (∀ t x, ψ.onVertex t (φ.onVertex t x) = x) ∧
      (∀ t y, φ.onVertex t (ψ.onVertex t y) = y) := by
  let e : ∀ t, (X.vertex t).carrier ≃[K.τ] (Y.vertex t).carrier := fun t =>
    { toEquiv := Equiv.ofBijective _ (bij t)
      map_fun' := fun f x => (φ.onVertex t).map_fun f x
      map_rel' := fun r x => (φ.onVertex t).map_rel r x }
  have hr : ∀ t y, φ.onVertex t ((e t).symm y) = y := fun t y => (e t).apply_symm_apply y
  have hl : ∀ t x, (e t).symm (φ.onVertex t x) = x := fun t x => (e t).symm_apply_apply x
  let ψ : GeometricArrow K Y X :=
    { onVertex := fun t => (e t).symm.toEmbedding
      onVertex_strong := fun t => strong_of_equiv K (e t).symm (Y.inK t)
      comm := by
        intro s t h
        ext y
        apply (φ.onVertex t).injective
        have hc := DFunLike.congr_fun (φ.comm h) ((e s).symm y)
        simp only [Language.Embedding.comp_apply] at hc ⊢
        change φ.onVertex t ((e t).symm (Y.le h y)) = φ.onVertex t (X.le h ((e s).symm y))
        rw [hr, hc, hr]
      extends_piece := by
        rintro s hs _ ⟨y, hy, rfl⟩
        rw [← onto s hs] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        change (e s).symm (φ.onVertex s x) ∈ _
        rw [hl]
        exact hx
      indep_image := by
        intro t S
        have himg : φ.onVertex t '' ((fun y => (e t).symm y) '' S) = S := by
          rw [Set.image_image]
          simp [hr]
        have h := φ.indep_image t ((fun y => (e t).symm y) '' S)
        rw [himg] at h
        exact h.symm }
  have hψl : ∀ t x, ψ.onVertex t (φ.onVertex t x) = x := hl
  have hψr : ∀ t y, φ.onVertex t (ψ.onVertex t y) = y := hr
  refine ⟨ψ, fun t => (e t).symm.bijective, fun s hs => ?_, hψl, hψr⟩
  rw [← onto s hs, Set.image_image]
  simp [hψl]

/-- The inverse of a pointed arrow is pointed. -/
theorem isPointed_of_leftInverse {D : MinimalData K} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} {φ : GeometricArrow K X Y}
    {ψ : GeometricArrow K Y X} (hφ : φ.IsPointed PX PY)
    (hl : ∀ t x, ψ.onVertex t (φ.onVertex t x) = x) : ψ.IsPointed PY PX := by
  intro t
  ext m
  have hc := DFunLike.congr_fun (hφ t) m
  simp only [Language.Embedding.comp_apply] at hc ⊢
  rw [← hc, hl]

/-- Complementary pieces are carried by a piece-onto arrow. -/
theorem complementaryPiece_comp_iso {X Y Z : GeometricSystem K n L} (g : GeometricArrow K X Y)
    (φ : GeometricArrow K Y Z) (h : GeometricArrow K X Z)
    (hh : ∀ t, h.onVertex t = (φ.onVertex t).comp (g.onVertex t))
    (onto : ∀ s (hs : s ∈ L), φ.onVertex s '' Y.piece s hs = Z.piece s hs)
    (s : Finset (Fin n)) (hs : s ∈ L) :
    h.complementaryPiece s hs = φ.onVertex s '' g.complementaryPiece s hs := by
  unfold GeometricArrow.complementaryPiece
  rw [hh, Set.image_sdiff (φ.onVertex s).injective, onto s hs, Set.image_image]
  rfl

/-- A rich extension followed by a piece-onto arrow is a rich extension. -/
theorem isRichExtension_comp_iso {X Y Z : GeometricSystem K n L} (g : GeometricArrow K X Y)
    (φ : GeometricArrow K Y Z) (h : GeometricArrow K X Z)
    (hh : ∀ t, h.onVertex t = (φ.onVertex t).comp (g.onVertex t))
    (onto : ∀ s (hs : s ∈ L), φ.onVertex s '' Y.piece s hs = Z.piece s hs)
    {μ : Cardinal.{u}} (hg : g.IsRichExtension μ) : h.IsRichExtension μ := by
  intro s hs
  unfold GeometricArrow.complementaryRank
  rw [complementaryPiece_comp_iso g φ h hh onto s hs, mk_image_eq (φ.onVertex s).injective]
  exact hg s hs

end GeometricArrow

namespace PointedSystemMap

variable {D : MinimalData K}

/-- An arrow of Definition 11.1 followed by an isomorphism of systems is an arrow. -/
theorem exists_comp_iso {X Y Z : GeometricSystem K n L} {PX : X.IsPointed D}
    {PY : Y.IsPointed D} {PZ : Z.IsPointed D} (f : PointedSystemMap PX PY)
    (φ : GeometricArrow K Y Z) (hφ : φ.IsPointed PY PZ)
    (bij : ∀ t, Function.Bijective (φ.onVertex t))
    (onto : ∀ s (hs : s ∈ L), φ.onVertex s '' Y.piece s hs = Z.piece s hs) :
    ∃ f' : PointedSystemMap PX PZ, ∀ t, f'.onVertex t = (φ.onVertex t).comp (f.onVertex t) := by
  obtain ⟨R, Q, hR, hQ, hRQ⟩ := f.extends_witness
  refine ⟨{ onVertex := fun t => (φ.onVertex t).comp (f.onVertex t)
            onVertex_strong := fun t =>
              K.strong_trans _ _ (f.onVertex_strong t) (φ.onVertex_strong t)
            comm := fun {s t} h => Language.Embedding.ext fun x => by
              have h1 := DFunLike.congr_fun (f.comm h) x
              have h2 := DFunLike.congr_fun (φ.comm h) (f.onVertex s x)
              simp only [Language.Embedding.comp_apply] at h1 h2 ⊢
              rw [h1, h2]
            pointed := fun t => Language.Embedding.ext fun m => by
              have h1 := DFunLike.congr_fun (f.pointed t) m
              have h2 := DFunLike.congr_fun (hφ t) m
              simp only [Language.Embedding.comp_apply] at h1 h2 ⊢
              rw [h1, h2]
            extends_witness := ⟨R, fun s hs => φ.onVertex s '' Q s hs, hR,
              φ.witnessing_image bij onto hQ, fun s hs => by
                rintro _ ⟨r, hr, rfl⟩
                exact ⟨f.onVertex s r, hRQ s hs ⟨r, hr, rfl⟩, rfl⟩⟩ }, fun t => rfl⟩

/-- An isomorphism of systems followed by an arrow of Definition 11.1 is an arrow. -/
theorem exists_iso_comp {X Y Z : GeometricSystem K n L} {PX : X.IsPointed D}
    {PY : Y.IsPointed D} {PZ : Z.IsPointed D} (ψ : GeometricArrow K Z X)
    (hψ : ψ.IsPointed PZ PX) (bij : ∀ t, Function.Bijective (ψ.onVertex t))
    (onto : ∀ s (hs : s ∈ L), ψ.onVertex s '' Z.piece s hs = X.piece s hs)
    (f : PointedSystemMap PX PY) :
    ∃ f' : PointedSystemMap PZ PY, ∀ t, f'.onVertex t = (f.onVertex t).comp (ψ.onVertex t) := by
  obtain ⟨R, Q, hR, hQ, hRQ⟩ := f.extends_witness
  obtain ⟨φ, φbij, φonto, -, hψφ⟩ := ψ.exists_inverse bij onto
  refine ⟨{ onVertex := fun t => (f.onVertex t).comp (ψ.onVertex t)
            onVertex_strong := fun t =>
              K.strong_trans _ _ (ψ.onVertex_strong t) (f.onVertex_strong t)
            comm := fun {s t} h => Language.Embedding.ext fun x => by
              have h1 := DFunLike.congr_fun (ψ.comm h) x
              have h2 := DFunLike.congr_fun (f.comm h) (ψ.onVertex s x)
              simp only [Language.Embedding.comp_apply] at h1 h2 ⊢
              rw [h1, h2]
            pointed := fun t => Language.Embedding.ext fun m => by
              have h1 := DFunLike.congr_fun (hψ t) m
              have h2 := DFunLike.congr_fun (f.pointed t) m
              simp only [Language.Embedding.comp_apply] at h1 h2 ⊢
              rw [h1, h2]
            extends_witness := ⟨fun s hs => φ.onVertex s '' R s hs, Q,
              φ.witnessing_image φbij φonto hR, hQ, fun s hs => by
                rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
                refine hRQ s hs ⟨r, hr, ?_⟩
                simp only [Language.Embedding.comp_apply, hψφ]⟩ }, fun t => rfl⟩

end PointedSystemMap

namespace GeometricArrow

variable {D : MinimalData K}

/-- An arrow `X → Y` read through isomorphisms `X ≅ X'` and `Y → Y'` (aec.tex 4428 "every object
at an input level is isomorphic to its presentation"). -/
theorem exists_conj {X X' Y Y' : GeometricSystem K n L} (f : GeometricArrow K X Y)
    (φX : GeometricArrow K X X') (bijX : ∀ t, Function.Bijective (φX.onVertex t))
    (ontoX : ∀ s (hs : s ∈ L), φX.onVertex s '' X.piece s hs = X'.piece s hs)
    (φY : GeometricArrow K Y Y') :
    ∃ f' : GeometricArrow K X' Y',
      ∀ t x, f'.onVertex t (φX.onVertex t x) = φY.onVertex t (f.onVertex t x) := by
  obtain ⟨ψ, -, -, hψφ, -⟩ := φX.exists_inverse bijX ontoX
  obtain ⟨a, ha⟩ := exists_comp K X' X Y ψ f
  obtain ⟨f', hf'⟩ := exists_comp K X' Y Y' a φY
  refine ⟨f', fun t x => ?_⟩
  rw [hf', Language.Embedding.comp_apply, ha, Language.Embedding.comp_apply, hψφ]

/-- The conjugate of a pointed arrow by pointed arrows is pointed. -/
theorem isPointed_conj {X X' Y Y' : GeometricSystem K n L} {PX : X.IsPointed D}
    {PX' : X'.IsPointed D} {PY : Y.IsPointed D} {PY' : Y'.IsPointed D}
    {f : GeometricArrow K X Y} {f' : GeometricArrow K X' Y'} {φX : GeometricArrow K X X'}
    {φY : GeometricArrow K Y Y'} (hf : f.IsPointed PX PY) (hX : φX.IsPointed PX PX')
    (hY : φY.IsPointed PY PY')
    (hc : ∀ t x, f'.onVertex t (φX.onVertex t x) = φY.onVertex t (f.onVertex t x)) :
    f'.IsPointed PX' PY' := by
  intro t
  ext m
  have e1 := DFunLike.congr_fun (hX t) m
  have e2 := DFunLike.congr_fun (hf t) m
  have e3 := DFunLike.congr_fun (hY t) m
  simp only [Language.Embedding.comp_apply] at e1 e2 e3 ⊢
  rw [← e1, hc, e2, e3]

/-- Joint freshness (Definition 11.8) is carried along isomorphisms. -/
theorem jointlyFreshIndexed_conj {X X' Y Y' : GeometricSystem K n L}
    {f : GeometricArrow K X Y} {f' : GeometricArrow K X' Y'} {φX : GeometricArrow K X X'}
    {φY : GeometricArrow K Y Y'}
    (ontoX : ∀ s (hs : s ∈ L), φX.onVertex s '' X.piece s hs = X'.piece s hs)
    (ontoY : ∀ s (hs : s ∈ L), φY.onVertex s '' Y.piece s hs = Y'.piece s hs)
    (hc : ∀ t x, f'.onVertex t (φX.onVertex t x) = φY.onVertex t (f.onVertex t x))
    {ι : Type*} {label : ι → Finset (Fin n)} {active : ∀ i, label i ∈ L}
    {val : ∀ i, (Y.vertex (label i)).carrier} (h : JointlyFreshIndexed f label active val) :
    JointlyFreshIndexed f' label active (fun i => φY.onVertex (label i) (val i)) := by
  obtain ⟨⟨extra, hd, hu, hv⟩, hinj⟩ := h
  have himg : ∀ s (hs : s ∈ L), f'.onVertex s '' X'.piece s hs =
      φY.onVertex s '' (f.onVertex s '' X.piece s hs) := by
    intro s hs
    rw [← ontoX s hs, Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => hc s x
  refine ⟨⟨fun s hs => φY.onVertex s '' extra s hs, fun s hs => ?_, fun s hs => ?_,
    fun i => Set.mem_image_of_mem _ (hv i)⟩, fun i j hij => hinj ?_⟩
  · rw [himg]
    exact (Set.disjoint_image_iff (φY.onVertex s).injective).mpr (hd s hs)
  · rw [himg, ← Set.image_union, hu s hs, ontoY s hs]
  · have key : ∀ p q : Σ t, (Y.vertex t).carrier,
        (⟨p.1, φY.onVertex p.1 p.2⟩ : Σ t, (Y'.vertex t).carrier) = ⟨q.1, φY.onVertex q.1 q.2⟩ →
          p = q := by
      rintro ⟨s, x⟩ ⟨s', x'⟩ h
      dsimp only at h
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
      exact congrArg (Sigma.mk s) ((φY.onVertex s).injective (eq_of_heq h2))
    exact key ⟨label i, val i⟩ ⟨label j, val j⟩ hij

/-- Same pointed type (Claim 11.10) is reflected along isomorphisms of the extensions. -/
theorem samePointedGeometricType_of_conj {μ : Cardinal.{u}}
    {X X' Y0 Y0' Y1 Y1' : GeometricSystem K n L}
    {P0 : Y0.IsPointed D} {P0' : Y0'.IsPointed D} {P1 : Y1.IsPointed D} {P1' : Y1'.IsPointed D}
    {f0 : GeometricArrow K X Y0} {f1 : GeometricArrow K X Y1} {f0' : GeometricArrow K X' Y0'}
    {f1' : GeometricArrow K X' Y1'} {φX : GeometricArrow K X X'} {φ0 : GeometricArrow K Y0 Y0'}
    {φ1 : GeometricArrow K Y1 Y1'} (hφ0 : φ0.IsPointed P0 P0')
    (bij0 : ∀ t, Function.Bijective (φ0.onVertex t))
    (onto0 : ∀ s (hs : s ∈ L), φ0.onVertex s '' Y0.piece s hs = Y0'.piece s hs)
    (hφ1 : φ1.IsPointed P1 P1') (bij1 : ∀ t, Function.Bijective (φ1.onVertex t))
    (onto1 : ∀ s (hs : s ∈ L), φ1.onVertex s '' Y1.piece s hs = Y1'.piece s hs)
    (hc0 : ∀ t x, f0'.onVertex t (φX.onVertex t x) = φ0.onVertex t (f0.onVertex t x))
    (hc1 : ∀ t x, f1'.onVertex t (φX.onVertex t x) = φ1.onVertex t (f1.onVertex t x))
    {k : ℕ} {labs : Fin k → Finset (Fin n)} {b0 : ∀ i, (Y0.vertex (labs i)).carrier}
    {b1 : ∀ i, (Y1.vertex (labs i)).carrier}
    (h : SamePointedGeometricType D μ P0' P1' f0' f1' labs
      (fun i => φ0.onVertex (labs i) (b0 i)) (fun i => φ1.onVertex (labs i) (b1 i))) :
    SamePointedGeometricType D μ P0 P1 f0 f1 labs b0 b1 := by
  obtain ⟨Z, PZ, hZ, g0, g1, hcomm, hb⟩ := h
  obtain ⟨g0', hg0'⟩ := PointedSystemMap.exists_iso_comp φ0 hφ0 bij0 onto0 g0
  obtain ⟨g1', hg1'⟩ := PointedSystemMap.exists_iso_comp φ1 hφ1 bij1 onto1 g1
  refine ⟨Z, PZ, hZ, g0', g1', fun t => ?_, fun i => ?_⟩
  · ext x
    have e := DFunLike.congr_fun (hcomm t) (φX.onVertex t x)
    simp only [Language.Embedding.comp_apply, hc0, hc1] at e
    simp only [Language.Embedding.comp_apply, hg0', hg1', e]
  · simp only [hg0', hg1', Language.Embedding.comp_apply]
    exact hb i

end GeometricArrow

end
end AEC
