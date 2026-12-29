/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.Etale.Functoriality

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).
-- `homReprEquiv` adapts `CategoryTheory.uliftCoyonedaEquiv` from
-- `Mathlib/CategoryTheory/Yoneda.lean`.

/-! Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
symbols) (known result; see Lib.Cohomology.Hodge.FixedPointFormula).

Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas). -/

@[expose] public section

namespace GRH

noncomputable section

section

open CategoryTheory NatTrans Function FreeAddCommGroup AddCommGrpCat ShortComplex QuotientAddGroup
variable {C} [Category C] {F M N : C ⥤ Ab} {Y : C ⥤ Type 1} (A : C) (α : M ⟶ N) (U : Subfunctor Y)

/-- For maps s_A: Y(A) → F(A) natural in A, the morphism Z[Y] → F sending [y] to s_A(y). -/
def freeAb.desc (s : ∀ A, _ → F A) (h : ∀ A B f y, s B (Y.map f y) = F.map f (s A y)) :
    freeAb Y ⟶ F := ⟨(ofHom <| lift <| s ·), by delta freeAb free; aesop⟩

@[simp] lemma freeAb.desc_of s h A y : @desc C _ F Y s h A (of y) = s A y := add_zero _

lemma freeAb.hom_ext {z z' : freeAb Y ⟶ F} (h : ∀ A y, z A (of y) = z' A (of y) := by tauto) :
    z = z' := by ext; apply_rules [lift_ext]

@[simp] lemma freeAb.map_of {E} (u : E ⟶ Y) A y : freeAb.map u A (of y) = of (u A y) := rfl

/-- The universal property of Z[Y]: the bijection between maps Z[Y] → F of functors to abelian
groups and maps Y → F of functors to sets. -/
abbrev freeAb.homEquiv := (adj.whiskerRight C).homEquiv

/-- The Yoneda isomorphism of abelian groups Hom(Z[h_A],F) ≅ F(A). -/
def homReprEquiv F : (freeAb (reprBy A) ⟶ F) ≃+ F A :=
  ⟨(freeAb.homEquiv ..).trans uliftCoyonedaEquiv, by tauto⟩

instance : Projective (freeAb (reprBy A)) := ⟨fun _ _ _ ↦ ((homReprEquiv ..).exists_congr fun _ ↦
  (homReprEquiv ..).apply_eq_iff_eq.symm).2 ((range_eq_top_of_epi _).ge ⟨⟩)⟩

lemma sum_app_apply {ι A x} [Fintype ι] {g : ι → (N ⟶ F)} : (∑ i, g i) A x = ∑ i, g i A x :=
  by simp [← homAddEquiv_apply]

/-- The cokernel of a map α: M → N of functors to abelian groups, formed objectwise: A ↦
N(A)/α(M(A)). -/
def abCoker : C ⥤ Ab := .mk (fun A ↦ .of (_ ⧸ (α A).hom.range))
  fun f ↦ ofHom (map _ _ (N.map f).hom (by simp [LE.le, ← naturality_apply]))

/-- The quotient map N → coker α, sending an element of N(A) to its class modulo α(M(A)). -/
def abCoker.π : N ⟶ abCoker α where app _ := ofHom (mk' _)

instance : Epi (abCoker.π α) := ⟨fun _ _ h ↦ by ext _ ⟨⟩; congrm $h _ _⟩

/-- For a subfunctor U of a set-valued functor V, the functor to abelian groups ℤ[V]/ℤ[U]; its
Ext groups are the relative cohomology of (V, U). -/
def relFreeAb := abCoker (freeAb.map U.ι)

/-- For a subfunctor U⊂V, the quotient morphism Z[V]→Z[V]/Z[U]. -/
def relFreeAb.π : freeAb Y ⟶ relFreeAb U := abCoker.π _

/-- For x∈V(A), the class of the generator [x] in Z[V(A)]/Z[U(A)]. -/
abbrev relFreeAb.mk {A} x := π U A (.of x)

variable {U α} {g : N ⟶ F}

lemma exact_of_app (h : ∀ A, Exact (α A) (g A)) : ∃ w, Exact ⟨α, g, w⟩ :=
  ⟨by ext; simp [h ..], by simpa [(⟨NatIso.isIso_of_isIso_app⟩ :
  JointlyReflectIsomorphisms (evaluation ..)).exact_iff, ab_exact_iff_function_exact]⟩

/-- A three-term complex of functors C → Ab is short exact if, at every object A, the first map
is injective, the sequence is exact in the middle, and the second map is surjective. -/
lemma shortExact_of_app (i : ∀ A, Injective (α A)) (e : ∀ A, Exact (α A) (g A)) (s : ∀ A, Surjective
    (g A)) : ∃ w, ShortExact ⟨α, g, w⟩ := ⟨_, .mk' (exact_of_app e).2 (by simpa [mono_iff_mono_app,
  AddCommGrpCat.mono_iff_injective]) (by simpa [epi_iff_epi_app, AddCommGrpCat.epi_iff_surjective])⟩

/-- For f:N→F with f∘α=0, the induced morphism coker α→F through which f factors. -/
def abCoker.desc (f : N ⟶ F) (h : α ≫ f = 0) : abCoker α ⟶ F := ⟨fun A ↦ ofHom (lift _ (f A).hom
  (by simp [LE.le, ← comp_app_apply, h])), by delta abCoker; aesop⟩

lemma relFreeAb.hom_ext {f g : _ ⟶ F} (h : ∀ A x, f A (mk U x) = g A (mk U x) := by tauto) :
    f = g := (cancel_epi (abCoker.π _)).1 freeAb.hom_ext

end

attribute [-simp] zsmul_eq_mul Even.neg_pow map_smul

open CategoryTheory MonoidalCategory Abelian.Ext FreeAddCommGroup QuotientAddGroup Fin ShortComplex
  abCoker H freeAb
variable {C} [Category C] {m n} {V L : C ⥤ _} (R : Subfunctor (V ⊗ L))


/-- For R ⊂ V × L, the functor of points with m witnesses: tuples (x, l_1, …, l_m) with every
(x, l_i) in R. -/
def witnessed (m : ℕ) : C ⥤ Type _ := .mk ({t : _ × (Fin m → _) // ∀ i, (t.1, t.2 i) ∈ R ·})
  fun f ↦ ↾fun t ↦ ⟨(V.map f t.val.1, _), (R.map f <| t.property ·)⟩

namespace witnessed

/-- For g: Fin m → Fin n, the natural map (x, l) ↦ (x, l∘g) from points with n witnesses to
points with m witnesses. -/
def reindexWitness (g : Fin m → Fin n) :
  witnessed R n ⟶ witnessed R m where app _ := ↾(⟨(_, _ ∘ g), ·.property ∘' g⟩)

/-- The boundary map from the free abelian group on points with m + 1 witnesses to that on
points with m: the alternating sum of omissions of one witness. -/
def boundary m := ∑ j, (-1) ^ j.val • freeAb.map (reindexWitness R (@succAbove m j))

/-- The map induced by the boundary, from chains with m + 1 witnesses modulo boundaries to
chains with m witnesses. -/
def cokerBoundary m := desc (α :=
  boundary ..) (boundary R m) (m.casesOn (by simpa [boundary, add_neg_eq_zero] using freeAb.hom_ext)
  (AlgebraicTopology.AlternatingFaceMapComplex.d_squared
      (.mk _ (reindexWitness R ·.unop) ⋙ freeAb)))

/-- The natural isomorphism from the functor of points with zero witnesses for R to V that
forgets the empty tuple of witnesses. -/
def noWitness : witnessed R 0 ≅ V := NatIso.ofComponents fun _ ↦ Equiv.toIso
  (.trans (.subtypeUnivEquiv nofun) (.prodUnique ..))

variable {R}

lemma proj_boundary_of_eq_zero {A t} : (∃ l, (t.val.1, l) ∈ R A) → π (boundary R 0) A (of t) = 0 :=
  fun ⟨l, h⟩ ↦ by
    let witness : (witnessed R 1).obj A := ⟨(t.val.1, fun _ ↦ l), fun _ ↦ h⟩
    apply (eq_zero_iff _).2
    refine ⟨of witness, ?_⟩
    change (boundary R 0) A (of witness) = of t
    rw [show boundary R 0 = freeAb.map (reindexWitness R (Fin.succAbove (0 : Fin 1))) by
      simp [boundary]]
    exact (freeAb.map_of _ _ witness).trans
      (congrArg FreeAddCommGroup.of (Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))))

/-- Write C_m for the functor of free abelian groups on points with m witnesses for R, and ∂ for
the alternating sum of omissions. Then 0 → C_{m+1}/∂C_{m+2} → C_m → C_m/∂C_{m+1} → 0, with
maps ∂ and the projection, is exact. -/
lemma shortExact_cokerBoundary : ∃ w, ShortExact ⟨cokerBoundary R m, π (boundary ..), w⟩ := by
  refine shortExact_of_app ?_ (fun _ _ ↦ (eq_zero_iff _).trans (.symm exists_mk))
    (fun _ ↦ mk_surjective)
  intro A
  let chains (n : ℕ) := FreeAddCommGroup ((witnessed R n).obj A)
  let differential (n : ℕ) : chains (n + 1) →+ chains n := ((boundary R n).app A).hom
  let prepend (n : ℕ) (t : (witnessed R n).obj A)
      (h : ∃ l, (t.val.1, l) ∈ R A) : (witnessed R (n + 1)).obj A :=
    ⟨(t.val.1, cons h.choose t.val.2), cases h.choose_spec t.property⟩
  let c (n : ℕ) : chains n →+ chains (n + 1) :=
    lift fun t : (witnessed R n).obj A ↦ ∑ᶠ h, of (prepend n t h)
  have prepend_basis (n : ℕ) (t : (witnessed R n).obj A) (h : ∃ l, (t.val.1, l) ∈ R A) :
      c n (of t) = of (prepend n t h) := by
    change (lift fun u : (witnessed R n).obj A ↦ ∑ᶠ h, of (prepend n u h)) (of t) = _
    rw [FreeAddCommGroup.lift_apply_of]
    exact finsum_eq_single (fun p ↦ of (prepend n t p)) h fun p ne ↦
      (ne (Subsingleton.elim _ _)).elim
  have differential_basis (n : ℕ) (t : (witnessed R (n + 1)).obj A) :
      differential n (of t) =
        ∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val • of (reindexWitness R j.succAbove A t) := by
    change (boundary R n) A (of t) = _
    calc
      _ = ∑ j : Fin (n + 1), (((-1 : ℤ) ^ j.val) • freeAb.map
          (reindexWitness R j.succAbove)) A (of t) := sum_app_apply
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [NatTrans.app_zsmul]
        change ((-1 : ℤ) ^ j.val) • freeAb.map (reindexWitness R j.succAbove) A (of t) = _
        exact congrArg (((-1 : ℤ) ^ j.val) • ·) (freeAb.map_of (reindexWitness R j.succAbove) A t)
  let q := QuotientAddGroup.mk' (differential (m + 1)).range
  have identity : q.comp ((c m).comp (differential m)) = q := by
    apply lift_ext
    intro t
    erw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, eq_iff_sub_mem]
    use -c (m + 1) (of t)
    have hasWitness : ∃ l, (t.val.1, l) ∈ R A := ⟨_, t.property 0⟩
    let u := prepend (m + 1) t hasWitness
    have zeroFace : reindexWitness R (Fin.succAbove (0 : Fin (m + 2))) A u = t := by
      apply Subtype.ext
      refine Prod.ext rfl (funext fun i ↦ ?_)
      change @Fin.cons _ (fun _ ↦ L.obj A) hasWitness.choose t.val.2
          ((0 : Fin (m + 2)).succAbove i) = t.val.2 i
      simp
    have witnessOfFace (j : Fin (m + 1)) :
        ∃ l, ((reindexWitness R j.succAbove A t).val.1, l) ∈ R A := hasWitness
    have succFace (j : Fin (m + 1)) : reindexWitness R j.succ.succAbove A u =
        prepend m (reindexWitness R j.succAbove A t) (witnessOfFace j) := by
      apply Subtype.ext
      refine Prod.ext rfl (funext fun i ↦ ?_)
      change @Fin.cons _ (fun _ ↦ L.obj A) hasWitness.choose t.val.2 (j.succ.succAbove i) =
        @Fin.cons _ (fun _ ↦ L.obj A) (witnessOfFace j).choose (t.val.2 ∘ j.succAbove) i
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · simp only [Fin.succ_succAbove_zero, Fin.cons_zero]
        rfl
      · simp
    rw [map_neg, prepend_basis _ _ hasWitness, differential_basis, differential_basis, map_sum]
    change -(∑ j : Fin (m + 2), (-1 : ℤ) ^ j.val • of (reindexWitness R j.succAbove A u)) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_zsmul, zeroFace, Fin.val_succ, pow_succ, mul_neg,
      mul_one, neg_zsmul, succFace, map_zsmul, prepend_basis _ _ (witnessOfFace _)]
    rw [Finset.sum_neg_distrib]
    abel
  apply Function.HasLeftInverse.injective
  refine ⟨fun z ↦ q (c m z), ?_⟩
  exact Quot.ind fun t ↦ DFunLike.congr_fun identity t

variable {U : Subfunctor V} (hU : ∀ A, ∀ x ∈ U A, ∃ l, (x, l) ∈ R _) {F : AbFunctor C} {C'}
  [Category C'] {F' : AbFunctor C'} {V' L' : C' ⥤ _} {R' : Subfunctor (V' ⊗ L')} {U'} (hU')

/-- If every point of U ⊂ V has a witness, the map x ↦ [x] from ℤ[V]/ℤ[U] to chains with no
witness modulo boundaries. -/
def fromRel : relFreeAb U ⟶ abCoker (boundary R 0) :=
  desc (freeAb.map (noWitness R).inv ≫ π _) (hom_ext (proj_boundary_of_eq_zero <| hU · _
      ·.property))

/-- The additive map sending a cocycle, a map to F from chains with n witnesses modulo
boundaries, to its class in Ext^n(ℤ[V]/ℤ[U], F). -/
def cocycleClass : (abCoker (boundary R n) ⟶ F) →+ H (relFreeAb U) F n := .mk' (push _ · n
  (n.rec (mk₀ (fromRel hU)) fun _ ↦ (·.comp shortExact_cokerBoundary.2.extClass rfl)))
  (by simp [H.push, mk₀_add])

attribute [local simp] cocycleClass H.map H.push

/-- Let γ: S₂ → T₂, y: S₃ → T₃ be compatible maps between short exact sequences S, T, and β: T₁
→ F. Some z: S₁ → F has z(s) = β(t) whenever t and s have matching images in T₂, and
y^*β_*[T] = z_*[S] in Ext¹(S₃, F). -/
lemma exists_map_extClass_comp {S T} (h : ShortExact S) (k : ShortExact T) (β :
  T.X₁ ⟶ F) {N} x γ y (e : S.g ≫ y =
  γ ≫ T.g) : ∃ z : _ ⟶ F, (∀ A s w, (∃ t, T.f A t = γ A (S.f A s) ∧ β A t = w) → w = z A s) ∧
  (push N y n x).comp (k.extClass.comp (mk₀ β) rfl) rfl = push _ z _ (x.comp h.extClass rfl) := by
  cases k; have ⟨z, e'⟩ := Exact.lift' ‹_› (S.f ≫ γ) (by simp [← e])
  use z ≫ β, fun _ _ _ ⟨_, a, b⟩ ↦ b ▸ congrArg _
    (injective_of_mono ((forget Ab).map _) (a ▸ congr($e' _ _).symm))
  simp [← comp_assoc_of_third_deg_zero, ← h.extClass_naturality _ ⟨z, γ, y, e', e.symm⟩]

lemma map_cocycleClass Φ [IsExactFunctor Φ] (β : Φ F ⟶ F') {α} (q : ∀ _, _ ⟶ Φ (freeAb _)) (h₀ :
  ∀ A x, (α ≫ Φ.map (fromRel hU)) A (relFreeAb.mk U' x) = (q 0 ≫ Φ.map (π _)) A
  (of ((noWitness _).inv A x))) (h : ∀ m n g, freeAb.map (reindexWitness R' g) ≫ q m =
  q n ≫ Φ.map (freeAb.map (reindexWitness R g))) y : ∃ y', π _ ≫ y' = q n ≫ Φ.map (π _ ≫ y) ≫ β ∧
  .map _ α n (push _ β n ((cocycleClass hU y).mapExactFunctor Φ)) = cocycleClass hU' y' :=
  have h m := (by simp [boundary, Preadditive.sum_comp, Preadditive.comp_sum, h] :
    boundary .. ≫ q m = q _ ≫ Φ.map (boundary ..)).trans (_ ≫= Φ.map_comp (π _) (cokerBoundary ..))
  let k m :=
    abCoker.desc (q m ≫ Φ.map (π _)) (by
        simp [reassoc_of% h, ← Φ.map_comp, shortExact_cokerBoundary.1])
  ⟨k n ≫ Φ.map y ≫ β, by aesop, by simpa using congrArg (push ..) (n.rec (by simpa using (congrArg
    mk₀ relFreeAb.hom_ext)) fun n _ ↦ by simp_all [← comp_assoc (h₁₂ :=
          n.zero_add), shortExact_cokerBoundary.2.extClass_naturality
    (shortExact_cokerBoundary.2.map_of_exact Φ) ⟨k _, _, k _, (cancel_epi (π _)).1 (h _).symm,
    rfl⟩] : .map _ α n ((cocycleClass hU (𝟙 _)).mapExactFunctor Φ) = cocycleClass hU' (k n))⟩

lemma pull_cocycleClass (c : Comparison F F') (u : _ ⟶ _ ⋙ V) (v : _ ⟶ _ ⋙ L) (h : ∀ A, ∀ x ∈ R' A,
  (u A x.1, v A x) ∈ R _) {y : _ ⟶ F} {y'} (e : ∀ A t, c.coeffHom A ((π _ ≫ y) _ (of ⟨(u A t.val.1,
  _), h A _ ∘' t.property⟩)) = (π _ ≫ y') A (of t)) {α} (hα : ∀ A x, α A (relFreeAb.mk U' x) =
  relFreeAb.mk
  U (u A x)) : c.pull α n (cocycleClass hU y) = cocycleClass hU' y' := have ⟨_, a, b⟩ :=
    (map_cocycleClass hU hU' (restrictAlong _) c.coeffHom (fun _ ↦ freeAbMap ⟨fun A ↦ ↾fun t ↦ ⟨(u A
    t.val.1, _), h A _ ∘' t.property⟩, by
    intros; ext; congrm ⟨($(u.naturality _) _, fun _ ↦ $(v.naturality _) (_, _)), _⟩⟩)
    (hα · · |> congrArg _ |>.trans congr(⟦of ⟨⟨_, $(funext nofun)⟩, _⟩⟧)) (fun _ _ _ ↦ hom_ext) y)
  (cancel_epi _).1 (a.trans hom_ext) ▸ b

end witnessed

end

end GRH
