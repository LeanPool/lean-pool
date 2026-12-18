/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.GroupImports

/-!
# Presentations and the reduction in Proposition 1.3

We work with genuine free groups, normal closures and group quotients. The relator
and generator types may be infinite. Only the identity-matrix hypothesis concerns
finite systems.
-/

@[expose] public section

namespace CyclicTowers.Presentation

open Multiplicative

noncomputable section

variable {X I O A G H : Type*} [Group G] [Group H]

/-- Every deduction from a family of relators already uses a finite subfamily.
Indices are retained even if the family contains repetitions. -/
theorem finite_normal_support (w : I → H) {x : H}
    (h : x ∈ Subgroup.normalClosure (Set.range w)) :
    ∃ s : Finset I, x ∈ Subgroup.normalClosure (w '' (s : Set I)) := by
  classical
  unfold Subgroup.normalClosure at h
  induction h using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨_, ⟨i, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hy
    refine ⟨{i}, Subgroup.conjugatesOfSet_subset_normalClosure ?_⟩
    exact Group.mem_conjugatesOfSet_iff.mpr ⟨w i, ⟨i, by simp, rfl⟩, hc⟩
  | one => exact ⟨∅, Subgroup.one_mem _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, Subgroup.mul_mem _ ?_ ?_⟩
    · exact Subgroup.normalClosure_mono (Set.image_mono (by intro i hi; simp [hi])) hs
    · exact Subgroup.normalClosure_mono (Set.image_mono (by intro i hi; simp [hi])) ht
  | inv y _ hy =>
    obtain ⟨s, hs⟩ := hy
    exact ⟨s, Subgroup.inv_mem _ hs⟩

/-- An injectively indexed finite subsystem, with the original equation indices. -/
theorem finite_normal_subsystem (w : I → H) {x : H}
    (h : x ∈ Subgroup.normalClosure (Set.range w)) :
    ∃ n : ℕ, ∃ e : Fin n ↪ I, x ∈ Subgroup.normalClosure (Set.range (w ∘ e)) := by
  obtain ⟨s, hs⟩ := finite_normal_support w h
  let e : Fin s.card ↪ I :=
    ⟨fun i => (s.equivFin.symm i).val, Subtype.val_injective.comp s.equivFin.symm.injective⟩
  refine ⟨s.card, e, Subgroup.normalClosure_mono ?_ hs⟩
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨s.equivFin ⟨i, hi⟩, by simp [e]⟩

/-- The integral weighted exponent of a word. -/
def weight (c : X → ℤ) : FreeGroup X →* Multiplicative ℤ :=
  FreeGroup.lift fun x => ofAdd (c x)

@[simp] theorem weight_of (c : X → ℤ) (x : X) :
    weight c (FreeGroup.of x) = ofAdd (c x) := FreeGroup.lift_apply_of

/-- Exponent sums as finite-support chains. The coefficient ring will be ℤ or ℚ. -/
def chain (R : Type*) [Ring R] : FreeGroup X →* Multiplicative (X →₀ R) :=
  FreeGroup.lift fun x => ofAdd (Finsupp.single x 1)

@[simp] theorem chain_of (R : Type*) [Ring R] (x : X) :
    chain R (FreeGroup.of x) = ofAdd (Finsupp.single x 1) := FreeGroup.lift_apply_of

/-- Full rational span implies that there is no nonzero integral functional
annihilating the relators. -/
theorem weight_vanishes_of_span (r : A → FreeGroup O)
    (hspan : Submodule.span ℚ (Set.range fun a => (chain ℚ (r a)).toAdd) = ⊤)
    (c : O → ℤ) (hc : ∀ a, weight c (r a) = 1) (o : O) : c o = 0 := by
  let f := Finsupp.linearCombination ℚ (fun x => (c x : ℚ))
  have hcomp : (AddMonoidHom.toMultiplicative f.toAddMonoidHom).comp (chain ℚ) =
      (AddMonoidHom.toMultiplicative (Int.castAddHom ℚ)).comp (weight c) := by
    refine FreeGroup.ext_hom _ _ fun x => ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, chain_of, weight_of]
    change ofAdd (f (Finsupp.single x 1)) = ofAdd (c x : ℚ)
    simp [f]
  have hf : f = 0 := by
    apply LinearMap.ext_on hspan
    rintro _ ⟨a, rfl⟩
    have hh := DFunLike.congr_fun hcomp (r a)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hc, map_one] at hh
    exact congrArg Multiplicative.toAdd hh
  have hz := DFunLike.congr_fun hf (Finsupp.single o 1)
  simpa [f] using hz

variable {n : ℕ}

/-- A word in the finitely many replacement letters with prescribed exponents.
Any enumeration is sufficient because only the abelianized image is prescribed. -/
def powerWord (v : Fin n → ℤ) : FreeGroup (Fin n) :=
  ((Finset.univ : Finset (Fin n)).toList.map (fun j => FreeGroup.of j ^ v j)).prod

theorem weight_powerWord (v : Fin n → ℤ) (j : Fin n) :
    weight (fun i => if i = j then 1 else 0) (powerWord v) = ofAdd (v j) := by
  rw [powerWord, map_list_prod, List.map_map,
    ← List.prod_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  rw [Finset.prod_eq_single j]
  · simp only [Function.comp_apply, map_zpow, weight_of, ite_true]
    apply Multiplicative.toAdd.injective
    simp
  · intro i _ hi
    simp [hi]
  · simp



/-- Extend the old presentation by new generators and new relators. -/
def combined (r : A → FreeGroup O) (w : I → FreeGroup (O ⊕ X)) :
    A ⊕ I → FreeGroup (O ⊕ X) :=
  Sum.elim (fun a => FreeGroup.map Sum.inl (r a)) w

/-- An integral basis of the generator chains indexed by the relators. -/
def IntegralBasis (r : A → FreeGroup O) (w : I → FreeGroup (O ⊕ X)) : Prop :=
  ∃ B : Module.Basis (A ⊕ I) ℤ ((O ⊕ X) →₀ ℤ),
    ∀ t, (chain ℤ (combined r w t)).toAdd = B t

open scoped Classical in
/-- The basis coordinates of *new* relators vanish on all old generators.
Restricted to the new variables they therefore give a right inverse of the
relative exponent matrix. This construction also works for an infinite basis. -/
theorem new_duals (r : A → FreeGroup O) (w : I → FreeGroup (O ⊕ X))
    (hspan : Submodule.span ℚ (Set.range fun a => (chain ℚ (r a)).toAdd) = ⊤)
    (hb : IntegralBasis r w) :
    ∃ c : I → X → ℤ, ∀ i j,
      weight (Sum.elim (fun _ => 0) (c j)) (w i) = ofAdd (if i = j then 1 else 0) := by
  obtain ⟨B, hB⟩ := hb
  let d (j : I) (x : O ⊕ X) : ℤ := B.coord (.inr j) (Finsupp.single x 1)
  have heval (j : I) (t : A ⊕ I) :
      weight (d j) (combined r w t) = ofAdd (if t = .inr j then 1 else 0) := by
    have hc : weight (d j) =
        (AddMonoidHom.toMultiplicative (B.coord (.inr j)).toAddMonoidHom).comp
          (chain ℤ) := by
      refine FreeGroup.ext_hom _ _ fun x => ?_
      rw [weight_of, MonoidHom.comp_apply, chain_of]
      rfl
    rw [hc, MonoidHom.comp_apply]
    change ofAdd (B.coord (.inr j) (chain ℤ (combined r w t)).toAdd) = _
    rw [hB, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  have hzero (j : I) (o : O) : d j (.inl o) = 0 := by
    apply weight_vanishes_of_span r hspan (fun x => d j (.inl x)) _ o
    intro a
    have hw : weight (fun x : O => d j (.inl x)) =
        (weight (d j)).comp (FreeGroup.map Sum.inl) := by
      refine FreeGroup.ext_hom _ _ fun x => ?_
      rw [weight_of, MonoidHom.comp_apply, FreeGroup.map.of, weight_of]
    rw [hw, MonoidHom.comp_apply]
    simpa [combined] using heval j (.inl a)
  refine ⟨fun j x => d j (.inr x), fun i j => ?_⟩
  have hh : Sum.elim (fun _ : O => (0 : ℤ)) (fun x : X => d j (.inr x)) = d j := by
    funext x
    cases x with
    | inl o => exact (hzero j o).symm
    | inr x => rfl
  rw [hh]
  simpa [combined] using heval j (.inr i)



/-- Words with coefficients in the group G and variables indexed by X. -/
abbrev Equation (G X : Type*) [Group G] := Monoid.Coprod G (FreeGroup X)

/-- The map of coefficients into the group obtained by imposing all the equations. -/
def solutionMap (w : I → Equation G X) :
    G →* Equation G X ⧸ Subgroup.normalClosure (Set.range w) :=
  (QuotientGroup.mk' _).comp Monoid.Coprod.inl

theorem solutionMap_eq_one (w : I → Equation G X) (g : G) :
    solutionMap w g = 1 ↔
      Monoid.Coprod.inl g ∈ Subgroup.normalClosure (Set.range w) :=
  QuotientGroup.eq_one_iff _

/-- The signed exponent sum of the j-th variable, ignoring coefficients. -/
def exponent (j : Fin n) : Equation G (Fin n) →* Multiplicative ℤ :=
  (weight fun i => if i = j then 1 else 0).comp Monoid.Coprod.snd

/-- The precise finite hypothesis from Appendix A.1, for a single coefficient
group. The zero-equation case is not included in the hypothesis. -/
def IdentityInjectivity (G : Type*) [Group G] : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ w : Fin m → Equation G (Fin m),
    (∀ i j, exponent j (w i) = ofAdd (if i = j then 1 else 0)) →
    Function.Injective (solutionMap w)

/-- The homomorphism fixing every coefficient and replacing a variable by
the product of powers with the specified coordinates. -/
def substitute (c : Fin n → X → ℤ) : Equation G X →* Equation G (Fin n) :=
  Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.lift fun x => powerWord fun j => c j x)

@[simp] theorem substitute_inl (c : Fin n → X → ℤ) (g : G) :
    substitute c (Monoid.Coprod.inl g) = Monoid.Coprod.inl g := rfl

theorem exponent_substitute (c : Fin n → X → ℤ) (j : Fin n) (w : Equation G X) :
    exponent j (substitute c w) = weight (c j) (Monoid.Coprod.snd w) := by
  have he : (exponent j).comp (substitute c : Equation G X →* _) =
      (weight (c j)).comp Monoid.Coprod.snd := by
    apply Monoid.Coprod.hom_ext
    · apply MonoidHom.ext
      intro g
      simp only [MonoidHom.comp_apply, substitute_inl, exponent,
        Monoid.Coprod.snd_apply_inl, map_one]
    · refine FreeGroup.ext_hom _ _ fun x => ?_
      simp only [MonoidHom.comp_apply, exponent, substitute, Monoid.Coprod.map_apply_inr,
        Monoid.Coprod.snd_apply_inr, FreeGroup.lift_apply_of, weight_of]
      exact weight_powerWord (fun i => c i x) j
  exact DFunLike.congr_fun he w

/-- Membership in a normal closure is preserved by any substitution, whether
or not it is surjective. -/
theorem normal_apply (f : H →* G) (w : I → H) {x : H}
    (h : x ∈ Subgroup.normalClosure (Set.range w)) :
    f x ∈ Subgroup.normalClosure (Set.range (f ∘ w)) := by
  have hle : Subgroup.normalClosure (Set.range w) ≤
      (Subgroup.normalClosure (Set.range (f ∘ w))).comap f := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    exact Subgroup.subset_normalClosure ⟨i, rfl⟩
  exact hle h

open scoped Classical in
/-- Finite identity-matrix injectivity implies injectivity for arbitrary systems
with a family of integral right-inverse columns. Neither I nor X must be finite.
All substitutions are made directly on the entire free product. -/
theorem injective_of_duals (ha : IdentityInjectivity G) (w : I → Equation G X)
    (c : I → X → ℤ) (hc : ∀ i j, weight (c j) (Monoid.Coprod.snd (w i)) =
      ofAdd (if i = j then 1 else 0)) :
    Function.Injective (solutionMap w) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_bot_iff.mp
  intro g hg
  rw [Subgroup.mem_bot]
  obtain ⟨k, e, hk⟩ := finite_normal_subsystem w
    ((solutionMap_eq_one w g).mp (MonoidHom.mem_ker.mp hg))
  by_cases hk0 : k = 0
  · subst k
    have hz : Set.range (w ∘ e) = ∅ := by ext; simp
    rw [hz, Subgroup.normalClosure_empty, Subgroup.mem_bot] at hk
    exact Monoid.Coprod.inl_injective (hk.trans (map_one _).symm)
  let f : Equation G X →* Equation G (Fin k) := substitute (c ∘ e)
  have he : ∀ i j, exponent j ((f ∘ (w ∘ e)) i) =
      ofAdd (if i = j then 1 else 0) := by
    intro i j
    rw [Function.comp_apply, Function.comp_apply, show f = substitute (c ∘ e) from rfl,
      exponent_substitute]
    change weight (c (e j)) (Monoid.Coprod.snd (w (e i))) = _
    rw [hc]
    simp only [e.injective.eq_iff]
  apply ha k (Nat.pos_of_ne_zero hk0) _ he
  rw [map_one, solutionMap_eq_one]
  exact normal_apply f (w ∘ e) hk


/-- The presented group on the old generators and old relators. -/
abbrev Old (r : A → FreeGroup O) := PresentedGroup (Set.range r)

/-- Passing from the full free group to equations over the old group. -/
def project (r : A → FreeGroup O) : FreeGroup (O ⊕ X) →* Equation (Old r) X :=
  FreeGroup.lift (Sum.elim (fun o => Monoid.Coprod.inl (PresentedGroup.of o))
    (fun x => Monoid.Coprod.inr (FreeGroup.of x)))

theorem project_old (r : A → FreeGroup O) (u : FreeGroup O) :
    project (X := X) r (FreeGroup.map Sum.inl u) =
      Monoid.Coprod.inl (PresentedGroup.mk (Set.range r) u) := by
  have hh : (project (X := X) r).comp (FreeGroup.map Sum.inl) =
      Monoid.Coprod.inl.comp (PresentedGroup.mk (Set.range r)) := by
    refine FreeGroup.ext_hom _ _ fun o => ?_
    rw [MonoidHom.comp_apply, FreeGroup.map.of, project, FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun hh u

theorem project_weight (r : A → FreeGroup O) (c : X → ℤ)
    (u : FreeGroup (O ⊕ X)) :
    weight c (Monoid.Coprod.snd (project r u)) =
      weight (Sum.elim (fun _ => 0) c) u := by
  have hh : ((weight c).comp Monoid.Coprod.snd).comp (project r) =
      weight (Sum.elim (fun _ => 0) c) := by
    refine FreeGroup.ext_hom _ _ fun x => ?_
    cases x <;> simp [project]
  exact DFunLike.congr_fun hh u

/-- The natural map from the old presentation to the full presentation. -/
def inclusion (r : A → FreeGroup O) (w : I → FreeGroup (O ⊕ X)) :
    Old r →* PresentedGroup (Set.range (combined r w)) :=
  PresentedGroup.map (FreeGroup.map Sum.inl) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨.inl a, rfl⟩)

/-- An old word killed by the full presentation gives a coefficient killed by
the equations over the old presentation. No homological hypothesis is used. -/
theorem kernel_in_solution (r : A → FreeGroup O) (w : I → FreeGroup (O ⊕ X))
    (g : Old r) (hg : inclusion r w g = 1) :
    solutionMap (project r ∘ w) g = 1 := by
  obtain ⟨u, rfl⟩ := PresentedGroup.mk_surjective _ g
  change PresentedGroup.mk (Set.range (combined r w)) (FreeGroup.map Sum.inl u) = 1 at hg
  have hle : Subgroup.normalClosure (Set.range (combined r w)) ≤
      (Subgroup.normalClosure (Set.range (project r ∘ w))).comap (project r) := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨a | i, rfl⟩
    · change project r (FreeGroup.map Sum.inl (r a)) ∈
        Subgroup.normalClosure (Set.range (project r ∘ w))
      rw [project_old, PresentedGroup.one_of_mem (Set.mem_range_self a), map_one]
      exact Subgroup.one_mem _
    · exact Subgroup.subset_normalClosure ⟨i, rfl⟩
  rw [solutionMap_eq_one, ← project_old]
  exact hle (PresentedGroup.mk_eq_one_iff.mp hg)

/-- The algebraic conclusion is stronger than triviality in the contractible
ambient case. The map of presentations is injective for any ambient group. -/
theorem inclusion_injective (r : A → FreeGroup O) (w : I → FreeGroup (O ⊕ X))
    (ha : IdentityInjectivity (Old r))
    (hspan : Submodule.span ℚ (Set.range fun a => (chain ℚ (r a)).toAdd) = ⊤)
    (hb : IntegralBasis r w) :
    Function.Injective (inclusion r w) := by
  obtain ⟨c, hc⟩ := new_duals r w hspan hb
  have hinj : Function.Injective (solutionMap (project r ∘ w)) := by
    refine injective_of_duals ha _ c fun i j => ?_
    rw [Function.comp_apply, project_weight]
    exact hc i j
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_bot_iff.mp
  intro g hg
  rw [Subgroup.mem_bot]
  apply hinj
  rw [map_one]
  exact kernel_in_solution r w g (MonoidHom.mem_ker.mp hg)

/-- Proposition 1.3, algebraic part. The input data correspond respectively to
Appendix A.1 for the old group, vanishing of rational first homology of the
subcomplex, the integral cellular boundary isomorphism for the whole complex,
and triviality of its fundamental group. -/
theorem old_trivial (r : A → FreeGroup O) (w : I → FreeGroup (O ⊕ X))
    (ha : IdentityInjectivity (Old r))
    (hspan : Submodule.span ℚ (Set.range fun a => (chain ℚ (r a)).toAdd) = ⊤)
    (hb : IntegralBasis r w)
    (hambient : Subsingleton (PresentedGroup (Set.range (combined r w)))) :
    Subsingleton (Old r) := by
  exact ⟨fun _ _ => inclusion_injective r w ha hspan hb (hambient.elim _ _)⟩


/-- The cellular boundary of the one-vertex presentation, expressed on
finite-support chains by abelianizing the relators. -/
def boundary (R : Type*) [CommRing R] (r : A → FreeGroup O) :
    (A →₀ R) →ₗ[R] (O →₀ R) :=
  Finsupp.linearCombination R fun a => (chain R (r a)).toAdd

theorem integralBasis_of_bijective (r : A → FreeGroup O)
    (w : I → FreeGroup (O ⊕ X))
    (h : Function.Bijective (boundary ℤ (combined r w))) :
    IntegralBasis r w := by
  refine ⟨Module.Basis.ofRepr (LinearEquiv.ofBijective _ h).symm, fun t => ?_⟩
  simp only [Module.Basis.coe_ofRepr, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply,
    boundary, Finsupp.linearCombination_single, one_smul]

/-- Abelianizing after renaming letters is the same as pushing the chain
forward. The renaming need not be injective. -/
theorem chain_map (R : Type*) [CommRing R] (f : O → X) (u : FreeGroup O) :
    (chain R (FreeGroup.map f u)).toAdd =
      Finsupp.lmapDomain R R f (chain R u).toAdd := by
  have hc : (chain R).comp (FreeGroup.map f) =
      (AddMonoidHom.toMultiplicative (Finsupp.lmapDomain R R f).toAddMonoidHom).comp
        (chain R) := by
    refine FreeGroup.ext_hom _ _ fun o => ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.of, chain_of, chain_of]
    change ofAdd _ = ofAdd (Finsupp.lmapDomain R R f (Finsupp.single o 1))
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hc u)

/-- Injectivity of the second cellular boundary descends to subpresentations,
over any commutative coefficient ring. -/
theorem old_boundary_injective (R : Type*) [CommRing R] (r : A → FreeGroup O)
    (w : I → FreeGroup (O ⊕ X))
    (h : Function.Injective (boundary R (combined r w))) :
    Function.Injective (boundary R r) := by
  change LinearIndependent R (fun t => (chain R (combined r w t)).toAdd) at h
  change LinearIndependent R (fun a => (chain R (r a)).toAdd)
  apply LinearIndependent.of_comp (Finsupp.lmapDomain R R (Sum.inl : O → O ⊕ X))
  have hs := h.comp (Sum.inl : A → A ⊕ I) Sum.inl_injective
  simpa only [Function.comp_def, combined, Sum.elim_inl, chain_map] using hs

/-- Triviality of the presented group implies that every generator chain
is a linear combination of boundaries, over any commutative ring. -/
theorem boundary_surjective_of_trivial (R : Type*) [CommRing R] (r : A → FreeGroup O)
    (h : Subsingleton (Old r)) : Function.Surjective (boundary R r) := by
  let S := (boundary R r).range
  let T := AddSubgroup.toSubgroup S.toAddSubgroup
  have hle : Subgroup.normalClosure (Set.range r) ≤ T.comap (chain R) := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨a, rfl⟩
    change (chain R (r a)).toAdd ∈ (boundary R r).range
    exact ⟨Finsupp.single a 1, by simp [boundary]⟩
  have hs (o : O) : Finsupp.single o 1 ∈ S := by
    have hu : FreeGroup.of o ∈ Subgroup.normalClosure (Set.range r) :=
      PresentedGroup.mk_eq_one_iff.mp (h.elim _ _)
    have hv := hle hu
    change (chain R (FreeGroup.of o)).toAdd ∈ S at hv
    simpa using hv
  intro x
  change x ∈ S
  induction x using Finsupp.induction_linear with
  | zero => exact S.zero_mem
  | add y z hy hz => exact S.add_mem hy hz
  | single o c => simpa [Finsupp.smul_single] using S.smul_mem c (hs o)

/-- Algebraic Proposition 1.3 stated entirely with presentations and their
boundary operators. Both old integral homology groups in positive degrees
vanish in the presentation chain complex. -/
theorem proposition_1_3 (r : A → FreeGroup O) (w : I → FreeGroup (O ⊕ X))
    (ha : IdentityInjectivity (Old r))
    (hD : Function.Surjective (boundary ℚ r))
    (hL : Function.Injective (boundary ℤ (combined r w)))
    (hambient : Subsingleton (PresentedGroup (Set.range (combined r w)))) :
    Subsingleton (Old r) ∧ Function.Bijective (boundary ℤ r) := by
  have hfull : Function.Bijective (boundary ℤ (combined r w)) :=
    ⟨hL, boundary_surjective_of_trivial ℤ _ hambient⟩
  have hspan := LinearMap.range_eq_top.mpr hD
  rw [boundary, Finsupp.range_linearCombination] at hspan
  have hold := old_trivial r w ha hspan (integralBasis_of_bijective r w hfull) hambient
  exact ⟨hold, old_boundary_injective ℤ r w hL, boundary_surjective_of_trivial ℤ r hold⟩


end

end CyclicTowers.Presentation
