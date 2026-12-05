/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.AlgebraicTopology.HomotopySphere.Collapse
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! Collapsing the exterior of a chart ball gives a homotopy equivalence with the standard
sphere. -/

namespace ExoticFourSphere

@[expose] public section

namespace AlgebraicTopology.HomotopySphere
open Function Set Filter Topology TopologicalSpace SingularChains SingularChains.Chains
  SimplexHomotopy Metric
open LocalHomology
open scoped unitInterval
noncomputable section
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Z] [T2Space Z]
  [CompactSpace Z]
namespace BallChart
variable (s : BallChart X) (z : Z) (H : (↥s.interiorImage) ≃ₜ (↥(puncturedSet z)))
include s z H in
omit [T2Space Z] in
lemma collapse' : ∃ p : C(X, Z), (∀ x : s.interiorImage, p x.val = (H x).val) ∧
    (∀ x ∈ s.exterior, p x = z) := by
  classical
  let f (x : X) := if p : x ∈ s.interiorImage then (H (⟨x, p⟩ : s.interiorImage)).val else z
  have h (x : s.interiorImage) : f x.val = (H x).val := dite_eq_left x.prop
  have k (x : X) (v : x ∈ s.exterior) : f x = z := dite_eq_right v
  refine ⟨⟨f, ?_⟩, h, k⟩
  apply continuous_def.mpr
  intro S u
  let p (x : s.interiorImage) := f x.val
  have w : Continuous p :=
    Eq.mpr (congrArg Continuous (funext h)) (continuous_subtype_val.comp H.continuous)
  by_cases v : z ∈ S
  · let L : Set (puncturedSet z) := subtypePreimage Sᶜ (puncturedSet z)
    let g (x : L) : X := (H.symm x.val).val
    have t : IsCompact (Sᶜ : Set Z) := u.isClosed_compl.isCompact
    let e : L ≃ₜ (Sᶜ : Set Z) := nestedSubtypeHomeomorph
      (fun x t b => t ((show x = z from b) ▸ v))
    let : CompactSpace (↥(Sᶜ : Set Z)) := isCompact_iff_compactSpace.mp t
    let : CompactSpace L := e.symm.compactSpace
    have D : range g = f ⁻¹' Sᶜ := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        change f (H.symm y.val).val ∈ Sᶜ
        rw [h, Homeomorph.apply_symm_apply]
        exact y.prop
      · intro t
        by_cases hx : x ∈ s.interiorImage
        · let F : s.interiorImage := ⟨x, hx⟩
          have hf : (H F).val ∈ Sᶜ := (h F) ▸ (show f F.val ∈ Sᶜ from t)
          exact ⟨⟨H F, hf⟩, congrArg Subtype.val (H.symm_apply_apply F)⟩
        · exact (t (k x hx ▸ v)).elim
    rw [← isClosed_compl_iff, ← preimage_compl, ← D]
    exact (isCompact_range (f := g) (by unfold g; fun_prop)).isClosed
  · let L := p ⁻¹' S
    have hpre : f ⁻¹' S = (incl s.interiorImage) '' L := by
      ext x
      constructor
      · intro t
        by_cases b : x ∈ s.interiorImage
        · exact ⟨⟨x, b⟩, t, rfl⟩
        · exact (v (k x b ▸ (show f x ∈ S from t))).elim
      · rintro ⟨x, hx, rfl⟩
        exact hx
    rw [hpre]
    exact s.isOpen_interior.isOpenMap_subtype_val L (u.preimage w)

include H
omit [T2Space Z] in
lemma collapse : ∃ p : C(X, Z), Surjective p ∧ ∀ x y, p x = p y ↔ x = y ∨ x ∈ s.exterior ∧
  y ∈ s.exterior := by
  obtain ⟨p, v, t⟩ := collapse' s z H
  refine ⟨p, ?_, ?_⟩
  · intro x
    by_cases e : x = z
    · obtain ⟨x', h⟩ := s.exterior_nonempty
      exact ⟨x', (t x' h).trans e.symm⟩
    · exact ⟨(H.symm (⟨x, e⟩ : puncturedSet z)).val,
        (v _).trans (congrArg Subtype.val (H.apply_symm_apply _))⟩
  · intro x y
    constructor
    · intro b
      by_cases hx : x ∈ s.interiorImage
      · by_cases hy : y ∈ s.interiorImage
        · exact Or.inl (congrArg Subtype.val (H.injective (Subtype.ext
            ((v ⟨x, hx⟩).symm.trans (b.trans (v ⟨y, hy⟩))))))
        · exact False.elim ((H ⟨x, hx⟩).prop
            ((v ⟨x, hx⟩).symm.trans (b.trans (t y hy))))
      · by_cases hy : y ∈ s.interiorImage
        · exact False.elim ((H ⟨y, hy⟩).prop
            ((v ⟨y, hy⟩).symm.trans (b.symm.trans (t x hx))))
        · exact Or.inr ⟨hx, hy⟩
    · intro e
      exact e.elim (congrArg p) (fun h => (t x h.1).trans (t y h.2).symm)

variable [CompactSpace X]
lemma homotopyEquiv_of_collapse (x : s.exterior) (p : ContractionTo x) : Nonempty
    (ContinuousMap.HomotopyEquiv X Z) := by
 obtain ⟨F, g, t⟩ := collapse s z H; obtain ⟨m, p0, P⟩ := s.homotopy_extension (ContinuousMap.id
   X) ((incl s.exterior).comp p.toContinuousMap) (fun x => congrArg (fun x : s.exterior =>
   x.val) (p.map_zero_left x));
 let W := IsQuotientMap.of_surjective_continuous g F.continuous; let f : C(I × X, I × Z) :=
   ContinuousMap.prodMk .fst (F.comp .snd); have c : IsQuotientMap f :=
   IsQuotientMap.of_surjective_continuous  (fun p => by obtain ⟨x, u⟩ := g p.2; exact ⟨(p.1, x),
   Prod.ext rfl u⟩) f.continuous
 have k (a : s.exterior) : m (1, a.val) = x.val := (P 1 a).trans (congrArg Subtype.val
   (p.map_one_left a)); let L := m.comp (ContinuousMap.prodMk (.const _ 1) (.id _))
 have u : FactorsThrough L F := by
   intro x y a
   rcases (t _ _).1 a with h | h
   · exact congrArg _ h
   · exact (k (⟨x, h.1⟩ : s.exterior)).trans (k (⟨y, h.2⟩ : s.exterior)).symm
 -- cast
 have U (i : I) (x:X) (h : x∈s.exterior): m (i,x)∈ s.exterior:= P i ⟨x,h⟩ ▸ (p (i,⟨x,h⟩)).prop
 have D : FactorsThrough (F.comp m) f := by
   rintro ⟨i, x⟩ ⟨j, y⟩ b
   obtain rfl : i = j := congrArg Prod.fst b
   rcases (t x y).1 (congrArg Prod.snd b) with h | h
   · subst y
     rfl
   · exact (t _ _).2 (Or.inr ⟨U i _ h.1, U i _ h.2⟩)
 let Y := W.lift L u; let M := c.lift (F.comp m) D; have v (x : X) : Y (F x) = m (1, x) :=
   DFunLike.congr_fun (W.lift_comp L u) x; have a (i : I) (x : X) : M (i, F x) = F (m (i, x)) :=
   DFunLike.congr_fun (c.lift_comp (F.comp m) D) (i, x)
 have k : Nonempty ((ContinuousMap.id X).Homotopy (Y.comp F)) := ⟨m, p0, fun x => (v x).symm⟩
 refine ⟨⟨F, Y, ContinuousMap.Homotopic.symm k, ContinuousMap.Homotopic.symm ?_⟩⟩
 refine ⟨M, ?_, ?_⟩
 · intro z
   obtain ⟨x, rfl⟩ := g z
   exact (a 0 x).trans (congrArg F (p0 x))
 · intro z
   obtain ⟨x, rfl⟩ := g z
   exact (a 1 x).trans (congrArg F (v x).symm)

/-- Abbreviation for `↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)`. -/
abbrev Sphere : Type := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
local notation "Space4" => EuclideanSpace ℝ (Fin 4)
omit H [CompactSpace X] [T2Space X] in
theorem homeomorphic_punctured_sphere : ∃ x: Sphere, Nonempty
    ((↥s.interiorImage) ≃ₜ (↥(puncturedSet x))):= by
 let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨by simp⟩; obtain ⟨p, w⟩ :=
   (NormedSpace.sphere_nonempty.mpr zero_le_one : (sphere (0 : EuclideanSpace ℝ (Fin 5))
   1).Nonempty)
 let x: Sphere:=⟨p,w⟩; let f:= stereographic' 4 x; let e : (↥(puncturedSet x))≃ₜ Space4:=
   ((Homeomorph.setCongr (by rw [show f.source={x}ᶜ from stereographic'_source ..])).trans
   f.toHomeomorphSourceTarget).trans ((Homeomorph.setCongr (show f.target = univ from
   stereographic'_target ..)).trans (Homeomorph.Set.univ _))
 let g : fourSpace≃ₜ Space4:= (ContinuousLinearEquiv.ofFinrankEq (show Module.finrank ℝ
   fourSpace = Module.finrank ℝ Space4 from by simp [fourSpace, Module.finrank_prod]):
   fourSpace≃L[ℝ] Space4).toHomeomorph; exact ⟨x,⟨(s.openEmbedding.isEmbedding.homeomorphImage
   openUnitBall).symm.trans (Homeomorph.unitBall.symm.trans (g.trans e.symm))⟩⟩

omit H
variable [SecondCountableTopology X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
variable (h : LocalHomology.HasEuclideanAtlas X (3 + 1)) (k : ∀ i, i + 1 ≠ 4 →
  Subsingleton (Homology ℤ X (i + 1)))
include h k
-- actual result
lemma homotopy_sphere_of_homology : Nonempty (ContinuousMap.HomotopyEquiv X Sphere) := by
 let b : BallChart X := (BallChart.exists_chart h).some; obtain ⟨z, x⟩ :=
   b.homeomorphic_punctured_sphere; obtain ⟨y, v⟩ := b.exterior_nonempty; let p : b.exterior :=
   ⟨y, v⟩; exact homotopyEquiv_of_collapse b z x.some p (b.exterior_contracts h k p).some
end BallChart
end
end AlgebraicTopology.HomotopySphere

end

end ExoticFourSphere
