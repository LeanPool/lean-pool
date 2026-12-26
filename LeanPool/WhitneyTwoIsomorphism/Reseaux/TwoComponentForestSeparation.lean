/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.DoubleRootedForestPairSigns

/-! # Two-component forests and anchor-independent separation -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {E R : Type*}
/-- E4. Two-component spanning forests, counted once independently of the second root. -/
noncomputable def Network.twoComponentSpanningForests
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (g : V) : Finset (Finset E) := by
  classical
  exact Finset.univ.filter (fun S => ∃ i : V, i ≠ g ∧
    (G.restrictEdges S).IsRootedForest {g, i})

/-- Membership in the two-component spanning forest family. -/
theorem Network.mem_twoComponentSpanningForests
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (g : V) (S : Finset E) :
    S ∈ G.twoComponentSpanningForests g ↔
      ∃ i : V, i ≠ g ∧ (G.restrictEdges S).IsRootedForest {g, i} := by
  classical
  simp [Network.twoComponentSpanningForests]

/-- A doubly rooted forest with a common ground belongs to the two-component family. -/
theorem Network.mem_twoComponentSpanningForests_of_doubleRooted
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (g i j : V) (S : Finset E) (hi : i ≠ g)
    (h : (G.restrictEdges S).IsDoubleRootedForest {g, i} {g, j}) :
    S ∈ G.twoComponentSpanningForests g := by
  exact (G.mem_twoComponentSpanningForests g S).mpr ⟨i, hi, h.1⟩

/-- E4. Distinct roots of a two-root forest belong to distinct components. -/
theorem Network.not_reaches_of_rootedForest_pair
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (g i : V) (hi : i ≠ g)
    (h : G.IsRootedForest {g, i}) : ¬ G.Reaches g i := by
  intro hr
  exact hi (h.2.1 g (by simp) i (by simp) hr).symm

/-- E4. Every vertex of a two-root forest reaches one of its roots. -/
theorem Network.reaches_one_of_rootedForest_pair
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (g i : V)
    (h : G.IsRootedForest {g, i}) (v : V) :
    G.Reaches v g ∨ G.Reaches v i := by
  obtain ⟨p, hp, _⟩ := G.existsUnique_reachedRoot {g, i} h v
  have hm : p.val = g ∨ p.val = i := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using p.property
  rcases hm with he | he
  · exact Or.inl (he ▸ hp)
  · exact Or.inr (he ▸ hp)

/-- E4. A second root may be replaced by any vertex in its component. -/
theorem Network.isRootedForest_pair_replace
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (g i j : V) (hi : i ≠ g) (hj : j ≠ g)
    (h : G.IsRootedForest {g, i}) (hij : G.Reaches i j) :
    G.IsRootedForest {g, j} := by
  classical
  have hsep : ¬ G.Reaches g j := by
    intro hgj
    exact G.not_reaches_of_rootedForest_pair g i hi h
      (hgj.trans (G.reaches_reverse_path hij))
  refine ⟨?_, ?_, h.2.2⟩
  · intro v
    rcases G.reaches_one_of_rootedForest_pair g i h v with hv | hv
    · exact ⟨g, by simp, hv⟩
    · exact ⟨j, by simp, hv.trans hij⟩
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact (hsep hab).elim
    · exact (hsep (G.reaches_reverse_path hab)).elim
    · rfl

/-- E4. In a two-component spanning forest, the second root may be any vertex outside the ground
component. -/
theorem Network.isRootedForest_pair_iff_not_reaches_of_mem_twoComponent
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (g j : V) (S : Finset E)
    (hS : S ∈ G.twoComponentSpanningForests g) :
    (G.restrictEdges S).IsRootedForest {g, j} ↔
      ¬ (G.restrictEdges S).Reaches j g := by
  classical
  obtain ⟨i, hi, hF⟩ := (G.mem_twoComponentSpanningForests g S).mp hS
  constructor
  · intro hjF hjg
    have hj : j ≠ g := by
      intro he
      subst j
      have hig := (G.restrictEdges S).reaches_one_of_rootedForest_pair g g hjF i
      have hir : (G.restrictEdges S).Reaches i g := hig.elim id id
      exact (G.restrictEdges S).not_reaches_of_rootedForest_pair g i hi hF
        ((G.restrictEdges S).reaches_reverse_path hir)
    exact (G.restrictEdges S).not_reaches_of_rootedForest_pair g j hj hjF
      ((G.restrictEdges S).reaches_reverse_path hjg)
  · intro hjg
    have hj : j ≠ g := by
      intro he
      subst j
      exact hjg Relation.ReflTransGen.refl
    have hji : (G.restrictEdges S).Reaches j i := by
      rcases (G.restrictEdges S).reaches_one_of_rootedForest_pair g i hF j with hr | hr
      · exact (hjg hr).elim
      · exact hr
    exact (G.restrictEdges S).isRootedForest_pair_replace g i j hi hj hF
      ((G.restrictEdges S).reaches_reverse_path hji)

/-- E4. Double rooting in a two-component forest is equivalent to separation of both roots from the
ground. -/
theorem Network.isDoubleRootedForest_pair_iff_separation
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (g i j : V) (S : Finset E)
    (hS : S ∈ G.twoComponentSpanningForests g) :
    (G.restrictEdges S).IsDoubleRootedForest {g, i} {g, j} ↔
      ¬ (G.restrictEdges S).Reaches i g ∧
      ¬ (G.restrictEdges S).Reaches j g := by
  change ((G.restrictEdges S).IsRootedForest {g, i} ∧
    (G.restrictEdges S).IsRootedForest {g, j}) ↔ _
  rw [G.isRootedForest_pair_iff_not_reaches_of_mem_twoComponent g i S hS,
    G.isRootedForest_pair_iff_not_reaches_of_mem_twoComponent g j S hS]

/-- E4. Membership in the doubly rooted forest family for distinct ground and roots. -/
theorem Network.mem_doubleRootedSpanningForests_pair_iff
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (g i j : V) (S : Finset E) (hi : i ≠ g) :
    S ∈ G.doubleRootedSpanningForests {g, i} {g, j} ↔
      S ∈ G.twoComponentSpanningForests g ∧
      ¬ (G.restrictEdges S).Reaches i g ∧
      ¬ (G.restrictEdges S).Reaches j g := by
  rw [G.mem_doubleRootedSpanningForests]
  constructor
  · intro h
    have hS := G.mem_twoComponentSpanningForests_of_doubleRooted g i j S hi h
    exact ⟨hS, (G.isDoubleRootedForest_pair_iff_separation g i j S hS).mp h⟩
  · rintro ⟨hS, hs⟩
    exact (G.isDoubleRootedForest_pair_iff_separation g i j S hS).mpr hs

/-- E4. Indicator of the component opposite to the ground. -/
noncomputable def Network.forestSeparationIndicator
    {V : Type*} [CommRing R]
    (G : Network V E) (g v : V) : R := by
  classical
  exact if G.Reaches v g then 0 else 1

/-- E4. Signed separation of an ordered pair of vertices. -/
noncomputable def Network.forestSignedSeparation
    {V : Type*} [CommRing R]
    (G : Network V E) (g a b : V) : R :=
  G.forestSeparationIndicator g a - G.forestSeparationIndicator g b

theorem Network.forestSeparationIndicator_ground
    {V : Type*} [CommRing R]
    (G : Network V E) (g : V) :
    G.forestSeparationIndicator (R := R) g g = 0 := by
  classical
  have hr : G.Reaches g g := Relation.ReflTransGen.refl
  simp [Network.forestSeparationIndicator, hr]

theorem Network.forestSignedSeparation_swap
    {V : Type*} [CommRing R]
    (G : Network V E) (g a b : V) :
    G.forestSignedSeparation (R := R) g a b =
      - G.forestSignedSeparation (R := R) g b a := by
  unfold Network.forestSignedSeparation
  ring

theorem Network.forestSignedSeparation_self
    {V : Type*} [CommRing R]
    (G : Network V E) (g a : V) :
    G.forestSignedSeparation (R := R) g a a = 0 := by
  simp [Network.forestSignedSeparation]

/-- E4. The product of separation indicators is the double-rooted forest indicator. -/
theorem Network.forestSeparationIndicator_mul_eq_doubleRootedIndicator
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E] [CommRing R]
    (G : Network V E) (g i j : V) (S : Finset E)
    (hS : S ∈ G.twoComponentSpanningForests g) :
    (G.restrictEdges S).forestSeparationIndicator (R := R) g i *
      (G.restrictEdges S).forestSeparationIndicator (R := R) g j =
      (by classical exact if (G.restrictEdges S).IsDoubleRootedForest {g, i} {g, j}
        then (1 : R) else 0) := by
  classical
  have h := G.isDoubleRootedForest_pair_iff_separation g i j S hS
  unfold Network.forestSeparationIndicator
  by_cases hi : (G.restrictEdges S).Reaches i g <;>
    by_cases hj : (G.restrictEdges S).Reaches j g <;>
    simp [h, hi, hj]

/-- E4. Double-rooted forests are the two-component forests satisfying both separation conditions.
-/
theorem Network.doubleRootedSpanningForests_pair_eq_filter
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (g i j : V) (hi : i ≠ g) :
    G.doubleRootedSpanningForests {g, i} {g, j} =
      (by
        classical
        exact (G.twoComponentSpanningForests g).filter
          (fun S => ¬ (G.restrictEdges S).Reaches i g ∧
            ¬ (G.restrictEdges S).Reaches j g)) := by
  classical
  ext S
  rw [Finset.mem_filter]
  exact G.mem_doubleRootedSpanningForests_pair_iff g i j S hi

/-- E4. The forest contribution is independent of the chosen component indicator. -/
theorem Network.forestSignedSeparation_product_complement
    {V : Type*} [CommRing R]
    (G : Network V E) (g a b d f : V) :
    ((1 - G.forestSeparationIndicator (R := R) g a) -
      (1 - G.forestSeparationIndicator (R := R) g b)) *
    ((1 - G.forestSeparationIndicator (R := R) g d) -
      (1 - G.forestSeparationIndicator (R := R) g f)) =
      G.forestSignedSeparation (R := R) g a b *
        G.forestSignedSeparation (R := R) g d f := by
  unfold Network.forestSignedSeparation
  ring

/-- E4. Reachability to an anchor is invariant within its connected component. -/
theorem Network.reaches_anchor_iff_of_reaches
    {V : Type*} (G : Network V E) (g h v : V)
    (hgh : G.Reaches g h) :
    G.Reaches v g ↔ G.Reaches v h := by
  constructor
  · intro hvg
    exact hvg.trans hgh
  · intro hvh
    exact hvh.trans (G.reaches_reverse_path hgh)

/-- E4. Changing the anchor within its component preserves the separation indicator. -/
theorem Network.forestSeparationIndicator_eq_of_reaches
    {V : Type*} [CommRing R]
    (G : Network V E) (g h v : V) (hgh : G.Reaches g h) :
    G.forestSeparationIndicator (R := R) g v =
      G.forestSeparationIndicator (R := R) h v := by
  classical
  unfold Network.forestSeparationIndicator
  rw [G.reaches_anchor_iff_of_reaches g h v hgh]

/-- E4. Opposite anchors in a two-component forest have complementary reachability predicates. -/
theorem Network.reaches_oppositeAnchor_iff
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (g h v : V) (S : Finset E)
    (hS : S ∈ G.twoComponentSpanningForests g)
    (hhg : ¬ (G.restrictEdges S).Reaches h g) :
    (G.restrictEdges S).Reaches v h ↔
      ¬ (G.restrictEdges S).Reaches v g := by
  have hF := (G.isRootedForest_pair_iff_not_reaches_of_mem_twoComponent g h S hS).mpr hhg
  constructor
  · intro hvh hvg
    exact hhg (((G.restrictEdges S).reaches_reverse_path hvh).trans hvg)
  · intro hvg
    rcases (G.restrictEdges S).reaches_one_of_rootedForest_pair g h hF v with hr | hr
    · exact (hvg hr).elim
    · exact hr

/-- E4. Changing the anchor to the opposite component complements the separation indicator. -/
theorem Network.forestSeparationIndicator_eq_complement_of_not_reaches
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E] [CommRing R]
    (G : Network V E) (g h v : V) (S : Finset E)
    (hS : S ∈ G.twoComponentSpanningForests g)
    (hhg : ¬ (G.restrictEdges S).Reaches h g) :
    (G.restrictEdges S).forestSeparationIndicator (R := R) h v =
      1 - (G.restrictEdges S).forestSeparationIndicator (R := R) g v := by
  classical
  unfold Network.forestSeparationIndicator
  rw [G.reaches_oppositeAnchor_iff g h v S hS hhg]
  by_cases hv : (G.restrictEdges S).Reaches v g <;> simp [hv]

/-- E4. The product of signed separations in a two-component forest is independent of the anchor. -/
theorem Network.forestSignedSeparation_product_anchor_independent
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E] [CommRing R]
    (G : Network V E) (g h a b d f : V) (S : Finset E)
    (hS : S ∈ G.twoComponentSpanningForests g) :
    (G.restrictEdges S).forestSignedSeparation (R := R) g a b *
      (G.restrictEdges S).forestSignedSeparation (R := R) g d f =
    (G.restrictEdges S).forestSignedSeparation (R := R) h a b *
      (G.restrictEdges S).forestSignedSeparation (R := R) h d f := by
  classical
  by_cases hgh : (G.restrictEdges S).Reaches g h
  · unfold Network.forestSignedSeparation
    simp only [(G.restrictEdges S).forestSeparationIndicator_eq_of_reaches g h _ hgh]
  · have hhg : ¬ (G.restrictEdges S).Reaches h g := by
      intro hr
      exact hgh ((G.restrictEdges S).reaches_reverse_path hr)
    unfold Network.forestSignedSeparation
    simp only [G.forestSeparationIndicator_eq_complement_of_not_reaches g h _ S hS hhg]
    ring

/-- E4. Membership in the two-component forest family is independent of the anchor. -/
theorem Network.mem_twoComponentSpanningForests_anchor_transfer
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (g h : V) (S : Finset E)
    (hS : S ∈ G.twoComponentSpanningForests g) :
    S ∈ G.twoComponentSpanningForests h := by
  classical
  obtain ⟨i, hi, hF⟩ := (G.mem_twoComponentSpanningForests g S).mp hS
  have hsep := (G.restrictEdges S).not_reaches_of_rootedForest_pair g i hi hF
  apply (G.mem_twoComponentSpanningForests h S).mpr
  rcases (G.restrictEdges S).reaches_one_of_rootedForest_pair g i hF h with hhg | hhi
  · have hih : i ≠ h := by
      intro he
      exact hsep ((G.restrictEdges S).reaches_reverse_path (he ▸ hhg))
    have hFswap : (G.restrictEdges S).IsRootedForest {i, g} := by
      simpa only [Finset.pair_comm] using hF
    have hnew := (G.restrictEdges S).isRootedForest_pair_replace i g h hi.symm hih.symm hFswap
        ((G.restrictEdges S).reaches_reverse_path hhg)
    exact ⟨i, hih, by simpa only [Finset.pair_comm] using hnew⟩
  · have hgh : g ≠ h := by
      intro he
      exact hsep (he.symm ▸ hhi)
    have hnew := (G.restrictEdges S).isRootedForest_pair_replace g i h hi hgh.symm hF
        ((G.restrictEdges S).reaches_reverse_path hhi)
    exact ⟨g, hgh, by simpa only [Finset.pair_comm] using hnew⟩

/-- E4. The finite family of two-component spanning forests does not depend on the anchor. -/
theorem Network.twoComponentSpanningForests_anchor_independent
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (g h : V) :
    G.twoComponentSpanningForests g = G.twoComponentSpanningForests h := by
  ext S
  exact ⟨G.mem_twoComponentSpanningForests_anchor_transfer g h S,
    G.mem_twoComponentSpanningForests_anchor_transfer h g S⟩

/-- E5. Squared signed separation with one endpoint as anchor. -/
theorem Network.forestSignedSeparation_sq_endpoint
    {V : Type*} [Finite E] [CommRing R]
    (G : Network V E) (a b : V) :
    (G.forestSignedSeparation (R := R) b a b)^2 =
      (by classical exact if G.Reaches a b then (0 : R) else 1) := by
  classical
  let := Fintype.ofFinite E
  by_cases hab : G.Reaches a b <;>
    simp [Network.forestSignedSeparation, Network.forestSeparationIndicator,
      hab, show G.Reaches b b from Relation.ReflTransGen.refl]

/-- E5. Two-component spanning forests separating the two endpoints. -/
noncomputable def Network.separatingTwoComponentSpanningForests
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (a b : V) : Finset (Finset E) := by
  classical
  exact (G.twoComponentSpanningForests b).filter
    (fun S => ¬ (G.restrictEdges S).Reaches a b)

end Theorie.Reseaux
