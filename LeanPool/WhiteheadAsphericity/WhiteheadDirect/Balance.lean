/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.Counting
public import LeanPool.WhiteheadAsphericity.CyclicTowers.Presentation
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.AlgebraImports

/-!
# Acyclic presentations and balanced supports

The topological input from the ambient complex is expressed by a single
presentation with trivial group and injective integral boundary. We prove that
the same ambient presentation works for every supported subfamily, by
reindexing generators and relators. The equation theorem is a separate
parameter, used only after equality of the two cardinalities is established.
-/

@[expose] public section

open CyclicTowers.Counting CyclicTowers.Presentation

namespace WhiteheadDirect

universe u
noncomputable section

theorem relator_ne_one_of_injective {J B : Type} {r : J → FreeGroup B}
    (inj : Function.Injective (boundary ℚ r)) (j : J) : r j ≠ 1 := by
  classical
  intro he
  have hz : (Finsupp.single j (1 : ℚ)) = 0 := by
    apply inj
    simp [boundary,he]
  have := DFunLike.congr_fun hz j
  simp at this

/-- The finite identity-matrix specialization of the coefficient theorem
is enough. Only coefficient groups with balanced rationally acyclic
presentations will be needed. -/
def Coefficients : Prop :=
  ∀ (F L : Type) [Fintype F] [Fintype L] (r : F → FreeGroup L),
    Fintype.card F = Fintype.card L → Function.Bijective (boundary ℚ r) →
    IdentityInjectivity (Old r)

theorem coefficients_of_all
    (h : ∀ (G : Type) [Group G], IdentityInjectivity G) : Coefficients :=
  fun _ _ _ _ _ _ _ => h _

/-- The ambient presentation may have infinitely many generators and
relators. The extra data are indexed independently of the given presentation. -/
def Ambient {F L : Type} (r : F → FreeGroup L) : Prop :=
  ∃ (I U : Type u) (w : I → FreeGroup (L ⊕ U)),
    Function.Injective (boundary ℤ (combined r w)) ∧ Subsingleton (Old (combined r w))

section Algebra

variable {T B F L : Type*}

/-- Extend the inverse of an integral presentation boundary to rational
chains on the same generators. Verification on free generators suffices,
even when the two index sets are infinite. -/
theorem rational_injective (r : T → FreeGroup B)
    (h : Function.Bijective (boundary ℤ r)) :
    Function.Injective (boundary ℚ r) := by
  let e := LinearEquiv.ofBijective (boundary ℤ r) h
  let c : (T →₀ ℤ) →+ (T →₀ ℚ) := Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)
  let g : (B →₀ ℤ) →+ (T →₀ ℚ) := c.comp e.symm.toLinearMap.toAddMonoidHom
  let f := Finsupp.linearCombination ℚ (fun b => g (Finsupp.single b 1))
  have hg : (AddMonoidHom.toMultiplicative f.toAddMonoidHom).comp (chain ℚ) =
      (AddMonoidHom.toMultiplicative g).comp (chain ℤ) := by
    refine FreeGroup.ext_hom _ _ fun b => ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, chain_of, chain_of]
    change Multiplicative.ofAdd (f (Finsupp.single b 1)) = Multiplicative.ofAdd _
    simp [f]
  have left : f.comp (boundary ℚ r) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro t x
    have ht : f (chain ℚ (r t)).toAdd = g (chain ℤ (r t)).toAdd :=
      congrArg Multiplicative.toAdd (DFunLike.congr_fun hg (r t))
    have hrel : (chain ℤ (r t)).toAdd = e (Finsupp.single t 1) := by
      simp [e, boundary]
    rw [LinearMap.comp_apply, boundary, Finsupp.linearCombination_single, map_smul,
      ht, hrel, LinearMap.id_apply]
    change x • c (e.symm (e (Finsupp.single t 1))) = _
    rw [e.symm_apply_apply]
    simp [c, Finsupp.smul_single]
  exact Function.LeftInverse.injective
    (show Function.LeftInverse f (boundary ℚ r) from fun v => DFunLike.congr_fun left v)

theorem restricted_injective (R : Type*) [CommRing R] (r : T → FreeGroup B)
    (small : F → FreeGroup L) (e : F → T) (a : L → B) (he : Function.Injective e)
    (compat : ∀ i, FreeGroup.map a (small i) = r (e i))
    (inj : Function.Injective (boundary R r)) :
    Function.Injective (boundary R small) := by
  change LinearIndependent R (fun j => (chain R (r j)).toAdd) at inj
  change LinearIndependent R (fun i => (chain R (small i)).toAdd)
  apply LinearIndependent.of_comp (Finsupp.lmapDomain R R a)
  have hc : (Finsupp.lmapDomain R R a) ∘ (fun i => (chain R (small i)).toAdd) =
      (fun j => (chain R (r j)).toAdd) ∘ e := by
    funext i
    rw [Function.comp_apply, Function.comp_apply, ← chain_map, compat]
  rw [hc]
  exact inj.comp e he

private theorem rename_inverse (a : L ≃ B) (u : FreeGroup L) :
    FreeGroup.map a.symm (FreeGroup.map a u) = u := by
  have h : (FreeGroup.map a.symm).comp (FreeGroup.map a) = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun l => ?_
    simp
  exact DFunLike.congr_fun h u

private theorem trivial_rename (r : T → FreeGroup B) (s : F → FreeGroup L)
    (e : F ≃ T) (a : L ≃ B)
    (compat : ∀ i, FreeGroup.map a (s i) = r (e i))
    (h : Subsingleton (Old r)) : Subsingleton (Old s) := by
  apply subsingleton_of_forall_eq (1 : Old s)
  intro y
  obtain ⟨v,rfl⟩ := PresentedGroup.mk_surjective _ y
  have hv : FreeGroup.map a v ∈ Subgroup.normalClosure (Set.range r) :=
    PresentedGroup.mk_eq_one_iff.mp (h.elim _ _)
  have ht := normal_apply (FreeGroup.map a.symm) r hv
  rw [rename_inverse] at ht
  apply PresentedGroup.mk_eq_one_iff.mpr
  refine Subgroup.normalClosure_mono ?_ ht
  rintro _ ⟨t,rfl⟩
  obtain ⟨i,rfl⟩ := e.surjective t
  exact ⟨i, by rw [Function.comp_apply, ← compat, rename_inverse]⟩

end Algebra

namespace Ambient

variable {J A : Type} {r : J → FreeGroup A}

theorem inj (h : Ambient.{u} r) : Function.Injective (boundary ℚ r) := by
  obtain ⟨I,U,w,hi,hs⟩ := h
  exact old_boundary_injective ℚ r w
    (rational_injective _ ⟨hi,boundary_surjective_of_trivial ℤ _ hs⟩)

/-- Split the combined presentation's relation indices at the retained finite subset. -/
def reindex (F : Finset J) (I : Type u) :
    F ⊕ ({j : J // j ∉ F} ⊕ I) ≃ J ⊕ I := by
  classical
  exact (Equiv.sumAssoc _ _ _).symm.trans
    (Equiv.sumCongr (Equiv.sumCompl (fun j => j ∈ F)) (Equiv.refl I))

/-- The relators remaining after the distinguished subcollection has been separated out. -/
def rest {I U : Type u} (r : J → FreeGroup A) (w : I → FreeGroup (A ⊕ U))
    (F : Finset J) (L : Finset A) :
    ({j : J // j ∉ F} ⊕ I) → FreeGroup (L ⊕ ({a : A // a ∉ L} ⊕ U)) :=
  fun i => FreeGroup.map (reindex L U).symm (combined r w (reindex F I (.inr i)))

/-- Reuse a single ambient presentation. The unselected old relators and
letters become additional relators and variables. The precise indices are
retained for the deletion operation. -/
theorem restrict_data (h : Ambient.{u} r) (F : Finset J) (L : Finset A)
    (s : F → FreeGroup L)
    (compat : ∀ j, FreeGroup.map (Subtype.val : L → A) (s j) = r j.val) :
    ∃ (I U : Type u) (w : I → FreeGroup (A ⊕ U)),
      Function.Injective (boundary ℤ (combined s (rest r w F L))) ∧
      Subsingleton (Old (combined s (rest r w F L))) := by
  obtain ⟨I,U,w,hi,hs⟩ := h
  let e := reindex F I
  let a := reindex L U
  let w' := rest r w F L
  have hc : ∀ t, FreeGroup.map a (combined s w' t) = combined r w (e t) := by
    rintro (j | i)
    · have hmap : (FreeGroup.map a).comp (FreeGroup.map Sum.inl) =
          (FreeGroup.map (Sum.inl : A → A ⊕ U)).comp
            (FreeGroup.map (Subtype.val : L → A)) := by
        refine FreeGroup.ext_hom _ _ fun l => ?_
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.of,
          FreeGroup.map.of, FreeGroup.map.of, FreeGroup.map.of]
        rfl
      change ((FreeGroup.map a).comp (FreeGroup.map Sum.inl)) (s j) =
        FreeGroup.map (Sum.inl : A → A ⊕ U) (r j.val)
      rw [hmap, MonoidHom.comp_apply, compat]
    · exact rename_inverse a.symm _
  exact ⟨_,_,w, restricted_injective ℤ _ _ _ _ e.injective hc hi,
    trivial_rename _ _ e a hc hs⟩

theorem restrict (h : Ambient.{u} r) (F : Finset J) (L : Finset A)
    (s : F → FreeGroup L)
    (compat : ∀ j, FreeGroup.map (Subtype.val : L → A) (s j) = r j.val) :
    Ambient.{u} s := by
  obtain ⟨I,U,w,hi,hs⟩ := h.restrict_data F L s compat
  exact ⟨_,_,rest r w F L,hi,hs⟩

/-- Presentation argument from the proof of Lemma 2.1(c) of the Whitehead preprint
<https://arxiv.org/html/2612.22493v1#S2>. Rational surjectivity suffices because
injectivity is inherited from the ambient complex. -/
theorem trivial [Finite J] [Finite A] (h : Ambient.{u} r)
    (ha : Coefficients) (surj : Function.Surjective (boundary ℚ r)) :
    Subsingleton (Old r) ∧ Function.Bijective (boundary ℤ r) := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite A
  have hi := h.inj
  have h₁ := LinearMap.finrank_le_finrank_of_injective hi
  have h₂ := LinearMap.finrank_le_finrank_of_surjective surj
  have eq := le_antisymm h₁ h₂
  rw [Module.finrank_finsupp_self, Module.finrank_finsupp_self] at eq
  obtain ⟨I,U,w,hb,hg⟩ := h
  exact proposition_1_3 r w (ha J A r eq ⟨hi,surj⟩) surj hb hg

end Ambient

section Words

variable {D A V E J P : Type} (X : Diagram D A V E J P)

/-- Read an oriented direction as a generator or its inverse. -/
def signed (i : D) : FreeGroup A :=
  if (X.direction i).2 then FreeGroup.of (X.letter i) else (FreeGroup.of (X.letter i))⁻¹

/-- Multiply the signed directions of a list in the free group. -/
def readWord (w : List D) : FreeGroup A :=
  (w.map (signed X)).prod

/-- Every direction in the marked attaching word is witnessed by an
occurrence in the counting diagram. -/
def Recorded (words : J → List D) : Prop :=
  ∀ j, ∀ i ∈ words j, ∃ p ∈ X.occ (X.letter i), X.owner p = j

/-- Each retained relator uses only the chosen alphabet. -/
def Supported (F : Finset J) (L : Finset A) : Prop :=
  ∀ j ∈ F, ∀ a, ∀ p ∈ X.occ a, X.owner p = j → a ∈ L

/-- The retained words and their alphabet satisfy the support conditions for the decomposition. -/
def Compatible (words : J → List D) (F : Finset J) (L : Finset A)
    (r : F → FreeGroup L) : Prop :=
  ∀ j, FreeGroup.map (Subtype.val : L → A) (r j) = readWord X (words j.val)

/-- A presentation given by lists of oriented generator occurrences. -/
structure Presented where
  /-- The list of oriented directions for each relator. -/
  words : J → List D
  recorded : Recorded X words
  ambient : Ambient.{u} (readWord X ∘ words)

/-- A word can be restricted letter by letter, even when the alphabet is
empty. No choice of a dummy generator is necessary. -/
theorem restrict_word (L : Finset A) (w : List D)
    (support : ∀ i ∈ w, X.letter i ∈ L) :
    ∃ r : FreeGroup L, FreeGroup.map (Subtype.val : L → A) r = readWord X w := by
  induction w with
  | nil => exact ⟨1,by simp [readWord]⟩
  | cons i w ih =>
    obtain ⟨r,hr⟩ := ih (fun j hj => support j (List.mem_cons_of_mem _ hj))
    let l : L := ⟨X.letter i,support _ (List.mem_cons_self ..)⟩
    let x := FreeGroup.of l
    refine ⟨(if (X.direction i).2 then x else x⁻¹) * r,?_⟩
    rw [map_mul,hr]
    change _ * readWord X w = signed X i * readWord X w
    cases h : (X.direction i).2 <;> simp [signed,x,l,h]

namespace Presented

variable {X} (Y : Presented.{u} X)

theorem inj : Function.Injective (boundary ℚ (readWord X ∘ Y.words)) :=
  Y.ambient.inj

theorem restrict (F : Finset J) (L : Finset A) (hs : Supported X F L) :
    ∃ r : F → FreeGroup L, Compatible X Y.words F L r ∧ Ambient.{u} r := by
  have supp : ∀ j : F, ∀ i ∈ Y.words j.val, X.letter i ∈ L := by
    intro j i hi
    obtain ⟨p,hp,hj⟩ := Y.recorded _ _ hi
    exact hs j.val j.property _ p hp hj
  choose r hr using fun j : F => restrict_word X L (Y.words j.val) (supp j)
  exact ⟨r,hr,Y.ambient.restrict F L r hr⟩

include Y in
/-- Injectivity of the rational boundary bounds the number of supported
faces by the number of letters. -/
theorem support_le (F : Finset J) (L : Finset A) (hs : Supported X F L) :
    F.card ≤ L.card := by
  obtain ⟨r,_,h⟩ := Y.restrict F L hs
  have hi := LinearMap.finrank_le_finrank_of_injective h.inj
  simpa only [Module.finrank_finsupp_self,Fintype.card_coe] using hi

/-- No attaching word is empty. A trivial word gives a zero column of
the rational boundary. -/
theorem nonempty_word (j : J) : Y.words j ≠ [] := by
  intro hj
  apply relator_ne_one_of_injective Y.inj j
  simp [hj,readWord]

/-- The data needed to collapse a balanced support. The next step,
turning this algebraic information into a geometric contraction, is separate. -/
theorem balanced (ha : Coefficients) (F : Finset J) (L : Finset A)
    (_ne : F.Nonempty) (hs : Supported X F L) (eq : F.card = L.card) :
    ∃ r : F → FreeGroup L, Compatible X Y.words F L r ∧
      Subsingleton (Old r) ∧ Function.Bijective (boundary ℤ r) := by
  obtain ⟨r,hr,h⟩ := Y.restrict F L hs
  have rank : Module.finrank ℚ (F →₀ ℚ) = Module.finrank ℚ (L →₀ ℚ) := by
    simpa only [Module.finrank_finsupp_self,Fintype.card_coe] using eq
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp h.inj
  exact ⟨r,hr,h.trivial ha surj⟩

include Y in
/-- Combine injectivity and exclusion of equality in exactly the order
used by the direct proof. -/
theorem support_gap (nb : X.NoBalanced) (F : Finset J) (L : Finset A)
    (ne : F.Nonempty) (hs : Supported X F L) : F.card + 1 ≤ L.card :=
  Nat.succ_le_of_lt (lt_of_le_of_ne (Y.support_le F L hs) (nb F L ne hs))

end Presented
end Words

end
end WhiteheadDirect
