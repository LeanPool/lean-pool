/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Balance

/-!
# Deletion on presentations

Sending the letters of a trivial subpresentation to the identity and
removing its relators preserves the presented group. In a presentation with
trivial group and injective integral boundary, the remaining relators still
have independent boundaries. The calculation applies to the collapse of
a balanced subpresentation in an infinite ambient presentation as well.
-/

@[expose] public section

open CyclicTowers.Counting CyclicTowers.Presentation

namespace WhiteheadDirect

universe u
noncomputable section

namespace Deletion
section Combined

variable {F L I U : Type*}

/-- Kill the selected generators and retain all the other generators. -/
def erase : FreeGroup (L ⊕ U) →* FreeGroup U :=
  FreeGroup.lift (Sum.elim (fun _ => 1) FreeGroup.of)

theorem erase_left (x : FreeGroup L) :
    erase (FreeGroup.map (Sum.inl : L → L ⊕ U) x) = 1 := by
  have h : erase.comp (FreeGroup.map (Sum.inl : L → L ⊕ U)) = 1 := by
    refine FreeGroup.ext_hom _ _ fun l => ?_
    simp [erase]
  exact DFunLike.congr_fun h x

theorem erase_right (x : FreeGroup U) :
    erase (FreeGroup.map (Sum.inr : U → L ⊕ U) x) = x := by
  have h : erase.comp (FreeGroup.map (Sum.inr : U → L ⊕ U)) = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun l => ?_
    simp [erase]
  exact DFunLike.congr_fun h x

variable (r : F → FreeGroup L) (w : I → FreeGroup (L ⊕ U))

/-- The quotient-group map obtained by erasing the eliminated alphabet. -/
def forward : Old (combined r w) →* Old (erase ∘ w) :=
  QuotientGroup.lift _ ((PresentedGroup.mk _).comp erase) (by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j | i,rfl⟩
    · change PresentedGroup.mk (Set.range (erase ∘ w))
        (erase (FreeGroup.map (Sum.inl : L → L ⊕ U) (r j))) = 1
      rw [erase_left,map_one]
    · exact PresentedGroup.one_of_mem (Set.mem_range_self i))

theorem erase_in_quotient (h : Subsingleton (Old r)) (x : FreeGroup (L ⊕ U)) :
    PresentedGroup.mk (Set.range (combined r w)) (FreeGroup.map Sum.inr (erase x)) =
      PresentedGroup.mk (Set.range (combined r w)) x := by
  let q := PresentedGroup.mk (Set.range (combined r w))
  have hh : (q.comp (FreeGroup.map Sum.inr)).comp erase = q := by
    refine FreeGroup.ext_hom _ _ fun y => ?_
    cases y with
    | inl l =>
      simp only [MonoidHom.comp_apply, erase, FreeGroup.lift_apply_of, Sum.elim_inl, map_one]
      have he := congrArg (inclusion r w)
        (h.elim (PresentedGroup.mk _ (FreeGroup.of l)) 1)
      rw [map_one] at he
      change q (FreeGroup.map Sum.inl (FreeGroup.of l)) = 1 at he
      rw [FreeGroup.map.of] at he
      exact he.symm
    | inr u => simp [erase]
  exact DFunLike.congr_fun hh x

/-- The reverse map when the subgroup presentation on the erased generators is trivial. -/
def backward (h : Subsingleton (Old r)) : Old (erase ∘ w) →* Old (combined r w) :=
  QuotientGroup.lift _ ((PresentedGroup.mk _).comp (FreeGroup.map Sum.inr)) (by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    change PresentedGroup.mk (Set.range (combined r w))
      (FreeGroup.map Sum.inr (erase (w i))) = 1
    rw [erase_in_quotient r w h]
    exact PresentedGroup.one_of_mem (Set.mem_range_self (f := combined r w) (Sum.inr i)))

/-- Deletion induces an actual isomorphism. Its inverse is induced by
inclusion of the surviving alphabet. -/
def combinedEquiv (h : Subsingleton (Old r)) :
    Old (combined r w) ≃* Old (erase ∘ w) := by
  refine MonoidHom.toMulEquiv (forward r w) (backward r w h) ?_ ?_
  · apply MonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := PresentedGroup.mk_surjective _ y
    exact erase_in_quotient r w h x
  · apply MonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := PresentedGroup.mk_surjective _ y
    exact congrArg (PresentedGroup.mk _) (erase_right (L := L) x)

theorem erased_weight (c : U → ℤ) (x : FreeGroup (L ⊕ U)) :
    weight c (erase x) = weight (Sum.elim (fun _ => 0) c) x := by
  have hh : (weight c).comp erase = weight (Sum.elim (fun _ : L => 0) c) := by
    refine FreeGroup.ext_hom _ _ fun y => ?_
    cases y <;> simp [erase]
  exact DFunLike.congr_fun hh x

open scoped Classical in
/-- Integer dual coordinates read off the coefficients of any relation
among boundaries. -/
theorem injective_of_coordinates (s : I → FreeGroup U)
    (c : I → U → ℤ)
    (hc : ∀ i j, weight (c j) (s i) = Multiplicative.ofAdd (if i = j then 1 else 0)) :
    Function.Injective (boundary ℤ s) := by
  intro v v' hv
  ext j
  let f := Finsupp.linearCombination ℤ (c j)
  have hf : (AddMonoidHom.toMultiplicative f.toAddMonoidHom).comp (chain ℤ) =
      weight (c j) := by
    refine FreeGroup.ext_hom _ _ fun x => ?_
    rw [MonoidHom.comp_apply,chain_of,weight_of]
    change Multiplicative.ofAdd (f (Finsupp.single x 1)) = _
    simp [f]
  have he : f.comp (boundary ℤ s) = FunLike.evalLinearMap ℤ (I →₀ ℤ) j := by
    apply Finsupp.lhom_ext
    intro i x
    have hi : f (chain ℤ (s i)).toAdd = if i = j then 1 else 0 :=
      congrArg Multiplicative.toAdd ((DFunLike.congr_fun hf (s i)).trans (hc i j))
    rw [LinearMap.comp_apply, boundary, Finsupp.linearCombination_single, map_smul, hi]
    change x • _ = (Finsupp.single i x) j
    by_cases h : i = j <;> simp [h]
  have hh : (f.comp (boundary ℤ s)) v = (f.comp (boundary ℤ s)) v' := congrArg f hv
  rw [he] at hh
  exact hh

/-- The ambient integral basis gives dual coordinates annihilating the
selected generators. They still detect the remaining relators after deletion. -/
theorem independent (h : Subsingleton (Old r))
    (inj : Function.Injective (boundary ℤ (combined r w)))
    (hg : Subsingleton (Old (combined r w))) :
    Function.Injective (boundary ℤ (erase ∘ w)) := by
  have span := LinearMap.range_eq_top.mpr (boundary_surjective_of_trivial ℚ r h)
  rw [boundary,Finsupp.range_linearCombination] at span
  obtain ⟨c,hc⟩ := new_duals r w span (integralBasis_of_bijective r w
    ⟨inj,boundary_surjective_of_trivial ℤ _ hg⟩)
  apply injective_of_coordinates _ c
  intro i j
  rw [Function.comp_apply,erased_weight]
  exact hc i j

end Combined

section Subfamily

variable {J A : Type} (q : J → FreeGroup A) (F : Finset J) (L : Finset A)

/-- Decompose the generators into the selected subset and its complement. -/
def splitAlphabet (L : Finset A) : L ⊕ {a : A // a ∉ L} ≃ A := by
  classical
  exact Equiv.sumCompl (fun a => a ∈ L)

/-- Read the remaining relators in the split alphabet. -/
def remaining : {j : J // j ∉ F} → FreeGroup (L ⊕ {a : A // a ∉ L}) :=
  fun j => FreeGroup.map (splitAlphabet L).symm (q j.val)

/-- The shortened presentation on the complementary alphabet, indexed by
all the unselected faces. -/
def deleted : {j : J // j ∉ F} → FreeGroup {a : A // a ∉ L} :=
  erase ∘ remaining q F L

/-- Transport free-group words across an equivalence of alphabets. -/
def rename {B : Type} (a : B ≃ A) : FreeGroup B ≃* FreeGroup A :=
  MonoidHom.toMulEquiv (FreeGroup.map a) (FreeGroup.map a.symm)
    (by refine FreeGroup.ext_hom _ _ fun b => ?_; simp)
    (by refine FreeGroup.ext_hom _ _ fun b => ?_; simp)

/-- Identify the two presentations obtained from splitting the alphabet and reindexing the
  relators. -/
def splitEquiv (s : F → FreeGroup L)
    (compat : ∀ j, FreeGroup.map (Subtype.val : L → A) (s j) = q j.val) :
    Old (combined s (remaining q F L)) ≃* Old q := by
  let e := splitAlphabet F
  let a := splitAlphabet L
  let g := rename a
  have hr : (⇑g.toMonoidHom) ∘ combined s (remaining q F L) = q ∘ e := by
    funext j
    cases j with
    | inl t =>
      change FreeGroup.map a (FreeGroup.map Sum.inl (s t)) = q t.val
      rw [FreeGroup.map.comp]
      exact compat t
    | inr i =>
      change FreeGroup.map a (FreeGroup.map a.symm (q i.val)) = q i.val
      rw [FreeGroup.map.comp, Equiv.self_comp_symm, FreeGroup.map.id]
  refine QuotientGroup.congr (Subgroup.normalClosure (Set.range (combined s (remaining q F L))))
    (Subgroup.normalClosure (Set.range q)) g ?_
  change Subgroup.map g.toMonoidHom _ = _
  rw [Subgroup.map_normalClosure _ g.toMonoidHom g.surjective,← Set.range_comp,hr,
    e.surjective.range_comp]

/-- Algebraic collapse preserves the full group of the target presentation. -/
def groupEquiv (s : F → FreeGroup L)
    (compat : ∀ j, FreeGroup.map (Subtype.val : L → A) (s j) = q j.val)
    (h : Subsingleton (Old s)) : Old q ≃* Old (deleted q F L) :=
  (splitEquiv q F L s compat).symm.trans (combinedEquiv s (remaining q F L) h)

theorem rest_erase {I U : Type u} (w : I → FreeGroup (A ⊕ U)) :
    erase ∘ Ambient.rest q w F L =
      combined (deleted q F L) (fun i => erase (Ambient.rest q w F L (.inr i))) := by
  funext t
  cases t with
  | inr i => rfl
  | inl j =>
    let a := splitAlphabet L
    let b := Ambient.reindex L U
    let d := Sum.map (id : L → L)
      (Sum.inl : {x : A // x ∉ L} → {x : A // x ∉ L} ⊕ U)
    have hd : b.symm ∘ (Sum.inl : A → A ⊕ U) = d ∘ a.symm := by
      funext x
      obtain ⟨y,rfl⟩ := a.surjective x
      rw [Function.comp_apply,Function.comp_apply,a.symm_apply_apply]
      apply b.symm_apply_eq.mpr
      cases y <;> rfl
    have he : erase.comp (FreeGroup.map d) =
        (FreeGroup.map Sum.inl).comp (erase (L := L)) := by
      refine FreeGroup.ext_hom _ _ fun x => ?_
      cases x <;> simp [d,erase]
    change erase (FreeGroup.map b.symm (FreeGroup.map Sum.inl (q j.val))) =
      FreeGroup.map Sum.inl (erase (FreeGroup.map a.symm (q j.val)))
    rw [FreeGroup.map.comp,hd,← FreeGroup.map.comp]
    exact DFunLike.congr_fun he _

/-- Deletion in the target can be performed in the same ambient extension.
In particular there is no need to assume a new ambient presentation. -/
theorem ambient (s : F → FreeGroup L)
    (compat : ∀ j, FreeGroup.map (Subtype.val : L → A) (s j) = q j.val)
    (h : Subsingleton (Old s)) (H : Ambient.{u} q) :
    Ambient.{u} (deleted q F L) := by
  obtain ⟨I,U,w,hi,hg⟩ := H.restrict_data F L s compat
  have hm := independent s _ h hi hg
  have hs : Subsingleton (Old (erase ∘ Ambient.rest q w F L)) := by
    let e := combinedEquiv s (Ambient.rest q w F L) h
    exact ⟨fun x y => e.symm.injective (hg.elim _ _)⟩
  rw [rest_erase] at hm hs
  exact ⟨I,U,_,hm,hs⟩

end Subfamily

section Lists

variable {D A V E J P : Type}

/-- Send selected generators to the identity and keep the complementary generators. -/
def keep (L : Finset A) : FreeGroup A →* FreeGroup {a : A // a ∉ L} :=
  erase.comp (FreeGroup.map (splitAlphabet L).symm)

theorem keep_of_mem (L : Finset A) (a : A) (ha : a ∈ L) :
    keep L (FreeGroup.of a) = 1 := by
  have h : (splitAlphabet L).symm a = Sum.inl ⟨a,ha⟩ :=
    (splitAlphabet L).symm_apply_eq.mpr rfl
  simp [keep,h,erase]

theorem keep_of_notMem (L : Finset A) (a : A) (ha : a ∉ L) :
    keep L (FreeGroup.of a) = FreeGroup.of ⟨a,ha⟩ := by
  have h : (splitAlphabet L).symm a = Sum.inr ⟨a,ha⟩ :=
    (splitAlphabet L).symm_apply_eq.mpr rfl
  simp [keep,h,erase]

theorem keep_survivors (L : Finset A) (x : FreeGroup {a : A // a ∉ L}) :
    keep L (FreeGroup.map Subtype.val x) = x := by
  have h : (keep L).comp (FreeGroup.map (Subtype.val : {a : A // a ∉ L} → A)) =
      MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun a => ?_
    rw [MonoidHom.comp_apply, FreeGroup.map.of, keep_of_notMem _ _ a.property]
    rfl
  exact DFunLike.congr_fun h x

variable [DecidableEq A] (X : Diagram D A V E J P) (L : Finset A)

/-- Discard occurrences of letters in the eliminated alphabet. -/
def shorten (w : List D) : List D :=
  w.filter (fun i => X.letter i ∉ L)

theorem keep_read (w : List D) :
    FreeGroup.map Subtype.val (keep L (readWord X w)) = readWord X (shorten X L w) := by
  induction w with
  | nil => simp [shorten,readWord]
  | cons i w ih =>
    rw [show readWord X (i :: w) = signed X i * readWord X w from rfl,
        map_mul,map_mul,ih]
    by_cases h : X.letter i ∈ L
    · have hskip : shorten X L (i :: w) = shorten X L w := by simp [shorten,h]
      rw [hskip]
      cases b : (X.direction i).2 <;> simp [signed,b,keep_of_mem L _ h]
    · have hpass : shorten X L (i :: w) = i :: shorten X L w := by simp [shorten,h]
      rw [hpass,show readWord X (i :: shorten X L w) =
        signed X i * readWord X (shorten X L w) from rfl]
      cases b : (X.direction i).2 <;> simp [signed,b,keep_of_notMem L _ h]

/-- The shortened presentation is obtained by filtering the list of
directions, independently of any free reductions afterwards. -/
theorem deleted_read (words : J → List D) (F : Finset J) (j : {j : J // j ∉ F}) :
    FreeGroup.map Subtype.val (deleted (readWord X ∘ words) F L j) =
      readWord X (shorten X L (words j.val)) :=
  keep_read X L _

end Lists
end Deletion

namespace Presented

variable {D A V E J P : Type} {X : Diagram D A V E J P} (Y : Presented.{u} X)

/-- Apply the equation theorem once to obtain both algebraic invariants
needed for the target after a balanced collapse. -/
theorem deletion (ha : Coefficients) (F : Finset J) (L : Finset A)
    (ne : F.Nonempty) (hs : Supported X F L) (eq : F.card = L.card) :
    let q := readWord X ∘ Y.words
    Nonempty (Old q ≃* Old (Deletion.deleted q F L)) ∧
      Ambient.{u} (Deletion.deleted q F L) := by
  obtain ⟨r,hr,hg,_⟩ := Y.balanced ha F L ne hs eq
  exact ⟨⟨Deletion.groupEquiv _ F L r hr hg⟩, Deletion.ambient _ F L r hr hg Y.ambient⟩

/-- No surviving relator can disappear in the quotient. In fact its
shortened word is nontrivial in the free group. -/
theorem shortened_nontrivial [DecidableEq A] (ha : Coefficients)
    (F : Finset J) (L : Finset A) (ne : F.Nonempty) (hs : Supported X F L)
    (eq : F.card = L.card) (j : J) (hj : j ∉ F) :
    readWord X (Deletion.shorten X L (Y.words j)) ≠ 1 := by
  let q := Deletion.deleted (readWord X ∘ Y.words) F L
  let t : {j : J // j ∉ F} := ⟨j,hj⟩
  have inj : Function.Injective (boundary ℚ q) := (Y.deletion ha F L ne hs eq).2.inj
  intro h
  have hq : FreeGroup.map Subtype.val (q t) = 1 :=
    (Deletion.deleted_read X L Y.words F t).trans h
  have ht : q t = 1 := by
    rw [← Deletion.keep_survivors L (q t), hq, map_one]
  have hz : (Finsupp.single t (1 : ℚ)) = 0 := by
    apply inj
    simp [boundary,ht]
  have := DFunLike.congr_fun hz t
  simp at this

theorem shortened_nonempty [DecidableEq A] (ha : Coefficients)
    (F : Finset J) (L : Finset A) (ne : F.Nonempty) (hs : Supported X F L)
    (eq : F.card = L.card) (j : J) (hj : j ∉ F) :
    Deletion.shorten X L (Y.words j) ≠ [] := by
  intro h
  exact Y.shortened_nontrivial ha F L ne hs eq j hj (by simp [h,readWord])

end Presented

end
end WhiteheadDirect
