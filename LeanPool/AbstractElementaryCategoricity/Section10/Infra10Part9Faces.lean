/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part9CubeLevel

/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:518-523
- step: For each n < ω choose an object $ J_{n} ∈ C_{n}. $ For every s ⊆ {1,..., n} choose an
  isomorphism $ e_{n,s}: J_{|s|} \longrightarrow P_{s} J_{n} $ such that these maps commute with all
  further face projections, using the increasing identifications of finite index sets. Do this by
  induction on n and, inside it, on |s|. For a proper s, the already chosen maps on the faces of s
  give a boundary isomorphism from $ J_{|s|} $ to $ P_{s} J_{n}. $ It preserves the corresponding
  labelled marks. Theorem 9.8 extends it to a face isomorphism preserving the marks. This constructs
  every $ e_{n,s} $ with the asserted commutation.
- note: the construction of the coherent systems from the marked constructions at `λ`
  (`CubeLevel`), read at the top vertices (`PointedFaceSystem`).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- Factor an embedding through another one whose range contains its range. -/
noncomputable def embFactor {L : Language} {A B C : Type*}
    [L.Structure A] [L.Structure B] [L.Structure C]
    (a : Language.Embedding L A C) (b : Language.Embedding L B C) (h : ∀ x, ∃ y, b y = a x) :
    Language.Embedding L A B where
  toFun x := Classical.choose (h x)
  inj' x y hxy := by
    have hx := Classical.choose_spec (h x)
    have hy := Classical.choose_spec (h y)
    apply a.injective
    rw [← hx, ← hy]
    exact congrArg b hxy
  map_fun' {n} f xs := by
    apply b.injective
    rw [Classical.choose_spec (h _), a.map_fun, b.map_fun]
    congr 1
    funext i
    exact (Classical.choose_spec (h (xs i))).symm
  map_rel' {n} r xs := by
    rw [← b.map_rel r, ← a.map_rel r xs]
    have : (b ∘ fun x => Classical.choose (h x)) ∘ xs = a ∘ xs := by
      funext i
      exact Classical.choose_spec (h (xs i))
    rw [← Function.comp_assoc, this]

theorem embFactor_spec {L : Language} {A B C : Type*}
    [L.Structure A] [L.Structure B] [L.Structure C]
    (a : Language.Embedding L A C) (b : Language.Embedding L B C) (h : ∀ x, ∃ y, b y = a x)
    (x : A) : b (embFactor a b h x) = a x :=
  Classical.choose_spec (h x)

theorem comp_embFactor {L : Language} {A B C : Type*}
    [L.Structure A] [L.Structure B] [L.Structure C]
    (a : Language.Embedding L A C) (b : Language.Embedding L B C) (h : ∀ x, ∃ y, b y = a x) :
    b.comp (embFactor a b h) = a := by
  ext x
  exact embFactor_spec a b h x

namespace CubeLevel

/-- A strictly increasing self-map of `Fin m` is the identity. -/
theorem fin_self_eq {m : ℕ} (u : Fin m ↪o Fin m) (i : Fin m) : u i = i := by
  have hs : Function.Surjective u := Finite.surjective_of_injective u.injective
  have : (u : Fin m → Fin m) = id := by
    apply (StrictMono.range_inj_of_wellFoundedLT u.strictMono strictMono_id).mp
    rw [hs.range_eq, Set.range_id]
  exact congrFun this i

theorem fin_le_of_emb {l m : ℕ} (u : Fin l ↪o Fin m) : l ≤ m := by
  simpa using Fintype.card_le_of_injective u u.injective

/-- A proper face of `m` axes is listed increasingly by fewer than `m` axes. -/
theorem exists_enum {m : ℕ} (t : Set (Fin m)) (ht : IsProper t) :
    ∃ k, k < m ∧ ∃ w : Fin k ↪o Fin m, w '' Set.univ = t := by
  classical
  refine ⟨t.toFinset.card, ?_, t.toFinset.orderEmbOfFin rfl, ?_⟩
  · have hne : t.toFinset ≠ Finset.univ := by
      intro h
      apply ht
      ext x
      simpa using Finset.ext_iff.mp h x
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
  · rw [Set.image_univ, Finset.range_orderEmbOfFin, Set.coe_toFinset]

/-- An increasing map whose range lies in the range of another factors through it. -/
theorem exists_factor_emb {k k' m : ℕ} (w : Fin k ↪o Fin m) (w' : Fin k' ↪o Fin m)
    (h : w' '' Set.univ ⊆ w '' Set.univ) : ∃ v : Fin k' ↪o Fin k, v.trans w = w' := by
  have hex : ∀ i, ∃ j, w j = w' i := by
    intro i
    obtain ⟨j, -, hj⟩ := h ⟨i, Set.mem_univ _, rfl⟩
    exact ⟨j, hj⟩
  choose f hf using hex
  refine ⟨OrderEmbedding.ofStrictMono f ?_, ?_⟩
  · intro a b hab
    have : w (f a) < w (f b) := by rw [hf, hf]; exact w'.strictMono hab
    exact w.lt_iff_lt.mp this
  · ext i
    exact congrArg Fin.val (hf i)

theorem image_trans {k m n : ℕ} (w : Fin k ↪o Fin m) (u : Fin m ↪o Fin n) (s : Set (Fin k)) :
    (w.trans u) '' s = u '' (w '' s) := by
  rw [Set.image_image]
  rfl

/-- Move an element of a face to an equal face, keeping its image in a common larger vertex. -/
theorem _root_.AEC.FaceFamily.exists_incl_of_eq {K : AbstractElementaryClass.{u}} {n : ℕ}
    (F : FaceFamily K n) {s s' r : Set (Fin n)} (h : s = s') (hs : s ⊆ r) (hs' : s' ⊆ r)
    (z : (F.obj s).carrier) : ∃ z' : (F.obj s').carrier, F.incl hs' z' = F.incl hs z := by
  subst h
  exact ⟨z, rfl⟩

/-- Two occurrences at the same vertex with the same top image are equal. -/
theorem _root_.AEC.FaceFamily.occ_ext {K : AbstractElementaryClass.{u}} {n : ℕ}
    (F : FaceFamily K n) (o o' : Σ s : Set (Fin n), (F.obj s).carrier) (h1 : o.1 = o'.1)
    (h2 : F.top o = F.top o') : o = o' := by
  obtain ⟨s, x⟩ := o
  obtain ⟨s', x'⟩ := o'
  simp only at h1
  subst h1
  have : x = x' := (F.incl (Set.subset_univ s)).injective h2
  rw [this]

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K} {lam : Cardinal.{u}}
  (M : CubeLevel K D lam) (J : ∀ n, M.Obj n)

/-- The top vertex of the chosen `J_n`. -/
abbrev Top (n : ℕ) : Type u := ((M.faces (J n)).obj Set.univ).carrier

/-- The top image of the `i`-th mark of `J_n`. -/
def topMark {n : ℕ} (i : M.idx (J n)) : M.Top J n := (M.faces (J n)).top (M.occ (J n) i)

/-- A top map `J_m → J_n` along `u`: the top component of a mark-preserving `J_m ≅ P_u J_n`
followed by the inclusion of that face. -/
structure GoodMap {m n : ℕ} (u : Fin m ↪o Fin n)
    (φ : Language.Embedding K.τ (M.Top J m) (M.Top J n)) : Prop where
  strong : K.Strong φ
  range : ∀ y, (∃ x, φ x = y) ↔
    ∃ z : ((M.faces (J n)).obj (u '' Set.univ)).carrier,
      (M.faces (J n)).incl (Set.subset_univ _) z = y
  fwd : ∀ i : M.idx (J m), ∃ j : M.idx (J n), M.kind (J n) j = M.kind (J m) i ∧
    (M.occ (J n) j).1 = u '' (M.occ (J m) i).1 ∧ M.topMark J j = φ (M.topMark J i)
  bwd : ∀ j : M.idx (J n), (M.occ (J n) j).1 ⊆ u '' Set.univ →
    ∃ i : M.idx (J m), M.kind (J m) i = M.kind (J n) j ∧ u '' (M.occ (J m) i).1 = (M.occ (J n) j).1

/-- The top maps out of `J_k`, along every increasing `u : Fin k ↪o Fin n`. -/
abbrev Lvl (k : ℕ) : Type u :=
  ∀ n : ℕ, (Fin k ↪o Fin n) → Language.Embedding K.τ (M.Top J k) (M.Top J n)

/-- The coherent top maps out of all `J_k` with `k < m`. -/
structure Stage (m : ℕ) where
  /-- The compatible lower-dimensional stages already available below the current index. -/
  Φ : ∀ k, k < m → M.Lvl J k
  good : ∀ k (hk : k < m) n (u : Fin k ↪o Fin n), M.GoodMap J u (Φ k hk n u)
  refl : ∀ k (hk : k < m) (u : Fin k ↪o Fin k) x, Φ k hk k u x = x
  coh : ∀ l (hl : l < m) k (hk : k < m) n (w : Fin l ↪o Fin k) (u : Fin k ↪o Fin n) x,
    Φ l hl n (w.trans u) x = Φ k hk n u (Φ l hl k w x)

variable {M J}

/-- Equal images under two coherent maps into `J_m` stay equal after any further face map. -/
theorem Stage.indep {m : ℕ} (s : M.Stage J m) {k k' : ℕ} (hk : k < m) (hk' : k' < m)
    (w : Fin k ↪o Fin m) (w' : Fin k' ↪o Fin m) (hr : w' '' Set.univ ⊆ w '' Set.univ)
    (y : M.Top J k) (y' : M.Top J k') (hy : s.Φ k hk m w y = s.Φ k' hk' m w' y')
    {n : ℕ} (u : Fin m ↪o Fin n) :
    s.Φ k hk n (w.trans u) y = s.Φ k' hk' n (w'.trans u) y' := by
  obtain ⟨v, rfl⟩ := exists_factor_emb w w' hr
  rw [s.coh k' hk' k hk m v w y'] at hy
  have hy0 := (s.Φ k hk m w).injective hy
  rw [hy0, ← s.coh k' hk' k hk n v (w.trans u) y']
  rfl


/-- The number of axes listing a proper face. -/
noncomputable def enumK {m : ℕ} (t : Set (Fin m)) (ht : IsProper t) : ℕ :=
  Classical.choose (exists_enum t ht)

theorem enumK_lt {m : ℕ} (t : Set (Fin m)) (ht : IsProper t) : enumK t ht < m :=
  (Classical.choose_spec (exists_enum t ht)).1

/-- The increasing list of a proper face. -/
noncomputable def enumW {m : ℕ} (t : Set (Fin m)) (ht : IsProper t) : Fin (enumK t ht) ↪o Fin m :=
  Classical.choose (Classical.choose_spec (exists_enum t ht)).2

theorem enumW_image {m : ℕ} (t : Set (Fin m)) (ht : IsProper t) : enumW t ht '' Set.univ = t :=
  Classical.choose_spec (Classical.choose_spec (exists_enum t ht)).2

theorem isProper_image {l m : ℕ} (hl : l < m) (w : Fin l ↪o Fin m) : IsProper (w '' Set.univ) := by
  intro h
  have hs : Function.Surjective w := by
    intro y
    have : y ∈ w '' Set.univ := by rw [h]; exact Set.mem_univ y
    obtain ⟨x, -, hx⟩ := this
    exact ⟨x, hx⟩
  have := Fintype.card_le_of_surjective w hs
  simp at this
  omega

/-- The top of a retained face, read in the top of the original family. -/
theorem yTop_top {K : AbstractElementaryClass.{u}} {m n : ℕ} {G : FaceFamily K n}
    {FY : FaceFamily K m} {u : Fin m ↪o Fin n} (ι : FY.FaceIso (G.restrict u))
    (o : Σ s : Set (Fin m), (FY.obj s).carrier) :
    G.top ⟨u '' o.1, ι.on o.1 o.2⟩ = G.incl (Set.subset_univ _) (ι.on Set.univ (FY.top o)) := by
  rw [← ι.top_on]
  exact (G.restrict_top u o.1 (ι.on o.1 o.2)).symm

theorem yTop_incl {K : AbstractElementaryClass.{u}} {m n : ℕ} {G : FaceFamily K n}
    {FY : FaceFamily K m} {u : Fin m ↪o Fin n} (ι : FY.FaceIso (G.restrict u))
    {s t : Set (Fin m)} (hst : s ⊆ t) (y : (FY.obj s).carrier) :
    G.incl (Set.subset_univ (u '' t)) (ι.on t (FY.incl hst y)) =
      G.incl (Set.subset_univ (u '' s)) (ι.on s y) := by
  have := DFunLike.congr_fun (ι.comm hst) y
  simp only [Language.Embedding.comp_apply] at this
  rw [this]
  exact G.incl_apply_trans (Set.image_mono hst) (Set.subset_univ _) _

namespace Stage

variable {m : ℕ} (s : M.Stage J m)

theorem down_ex (t : Set (Fin m)) (ht : IsProper t) (x : ((M.faces (J m)).obj t).carrier) :
    ∃ y, s.Φ (enumK t ht) (enumK_lt t ht) m (enumW t ht) y =
      (M.faces (J m)).incl (Set.subset_univ t) x := by
  obtain ⟨z, hz⟩ := (M.faces (J m)).exists_incl_of_eq (enumW_image t ht).symm
    (Set.subset_univ t) (Set.subset_univ _) x
  exact ((s.good _ _ m _).range _).mpr ⟨z, hz⟩

/-- A proper face of `J_m`, read in the top of its own `J_k` through the chosen coherent map. -/
noncomputable def down (t : Set (Fin m)) (ht : IsProper t) :
    Language.Embedding K.τ ((M.faces (J m)).obj t).carrier (M.Top J (enumK t ht)) :=
  embFactor _ _ (s.down_ex t ht)

theorem down_spec (t : Set (Fin m)) (ht : IsProper t) (x : ((M.faces (J m)).obj t).carrier) :
    s.Φ (enumK t ht) (enumK_lt t ht) m (enumW t ht) (s.down t ht x) =
      (M.faces (J m)).incl (Set.subset_univ t) x :=
  embFactor_spec _ _ _ x

theorem down_strong (t : Set (Fin m)) (ht : IsProper t) : K.Strong (s.down t ht) :=
  K.coherence _ _ _ ((M.faces (J m)).incl_strong _) (s.good _ _ m _).strong
    (comp_embFactor _ _ _)

variable {n : ℕ} (u : Fin m ↪o Fin n) {Y : M.Obj m}
  (ι : (M.faces Y).FaceIso ((M.faces (J n)).restrict u))

/-- A proper face of a retained object, read in the top of `J_n`. -/
def yTop (t : Set (Fin m)) :
    Language.Embedding K.τ ((M.faces Y).obj t).carrier (M.Top J n) :=
  ((M.faces (J n)).incl (Set.subset_univ (u '' t))).comp (ι.on t)

omit s in
theorem yTop_strong (t : Set (Fin m)) : K.Strong (yTop u ι t) :=
  K.strong_trans _ _ (ι.strong t) ((M.faces (J n)).incl_strong _)

theorem bmap_ex (t : Set (Fin m)) (ht : IsProper t) (x : ((M.faces (J m)).obj t).carrier) :
    ∃ y, yTop u ι t y =
      ((s.Φ (enumK t ht) (enumK_lt t ht) n ((enumW t ht).trans u)).comp (s.down t ht)) x := by
  set z := s.down t ht x
  obtain ⟨z', hz'⟩ := ((s.good _ (enumK_lt t ht) n ((enumW t ht).trans u)).range
    (s.Φ _ (enumK_lt t ht) n ((enumW t ht).trans u) z)).mp ⟨z, rfl⟩
  have heq : (enumW t ht).trans u '' Set.univ = u '' t := by
    rw [image_trans, enumW_image]
  obtain ⟨z'', hz''⟩ := (M.faces (J n)).exists_incl_of_eq heq (Set.subset_univ _)
    (Set.subset_univ _) z'
  obtain ⟨y, hy⟩ := (ι.bij t).2 z''
  refine ⟨y, ?_⟩
  exact (congrArg ((M.faces (J n)).incl (Set.subset_univ (u '' t))) hy).trans (hz''.trans hz')

/-- The boundary map `∂J_m → ∂Y` assembled from the coherent maps on the proper faces. -/
noncomputable def bmap : BoundaryMap K (M.faces (J m)) (M.faces Y) where
  onFace {t} ht := embFactor _ (yTop u ι t) (s.bmap_ex u ι t ht)
  onFace_strong {t} ht := K.coherence _ _ _
    (K.strong_trans _ _ (s.down_strong t ht) (s.good _ _ n _).strong) (yTop_strong u ι t)
    (comp_embFactor _ _ _)
  compat {r t} hr ht hrt := by
    ext x
    apply (yTop u ι t).injective
    simp only [Language.Embedding.comp_apply]
    rw [embFactor_spec]
    have h1 : yTop u ι t ((M.faces Y).incl hrt (embFactor _ (yTop u ι r) (s.bmap_ex u ι r hr) x)) =
        yTop u ι r (embFactor _ (yTop u ι r) (s.bmap_ex u ι r hr) x) :=
      yTop_incl ι hrt _
    rw [h1, embFactor_spec]
    simp only [Language.Embedding.comp_apply]
    apply s.indep
    · rw [enumW_image, enumW_image]; exact hrt
    · rw [down_spec, down_spec, (M.faces (J m)).incl_apply_trans]

theorem bmap_spec (t : Set (Fin m)) (ht : IsProper t) (x : ((M.faces (J m)).obj t).carrier) :
    yTop u ι t ((s.bmap u ι).onFace ht x) =
      s.Φ (enumK t ht) (enumK_lt t ht) n ((enumW t ht).trans u) (s.down t ht x) :=
  embFactor_spec _ _ _ x

theorem bmap_iso : IsBoundaryIso (s.bmap u ι) := by
  intro t ht
  constructor
  · intro x x' hxx
    have := congrArg (yTop u ι t) hxx
    rw [bmap_spec, bmap_spec] at this
    exact (s.down t ht).injective ((s.Φ _ _ n _).injective this)
  · intro y
    have heq : u '' t = (enumW t ht).trans u '' Set.univ := by
      rw [image_trans, enumW_image]
    obtain ⟨z', hz'⟩ := (M.faces (J n)).exists_incl_of_eq heq (Set.subset_univ _)
      (Set.subset_univ _) (ι.on t y)
    obtain ⟨z, hz⟩ := ((s.good _ (enumK_lt t ht) n ((enumW t ht).trans u)).range _).mpr ⟨z', hz'⟩
    obtain ⟨z2, hz2⟩ := ((s.good _ (enumK_lt t ht) m (enumW t ht)).range _).mp ⟨z, rfl⟩
    obtain ⟨x, hx⟩ := (M.faces (J m)).exists_incl_of_eq (enumW_image t ht) (Set.subset_univ _)
      (Set.subset_univ _) z2
    refine ⟨x, (yTop u ι t).injective ?_⟩
    rw [bmap_spec]
    have hdz : s.down t ht x = z := by
      apply (s.Φ _ (enumK_lt t ht) m (enumW t ht)).injective
      rw [down_spec, hx, hz2]
    rw [hdz, hz]
    rfl

variable (hYf : ∀ i : M.idx Y, ∃ j : M.idx (J n), M.kind (J n) j = M.kind Y i ∧
    M.occ (J n) j = ⟨u '' (M.occ Y i).1, ι.on _ (M.occ Y i).2⟩)
  (hYb : ∀ j : M.idx (J n), (M.occ (J n) j).1 ⊆ u '' Set.univ →
    ∃ i : M.idx Y, M.kind Y i = M.kind (J n) j ∧ u '' (M.occ Y i).1 = (M.occ (J n) j).1)
include s hYf hYb

theorem bmap_fwd (i : M.idx (J m)) (hp : IsProper (M.occ (J m) i).1) :
    ∃ j : M.idx Y, M.kind Y j = M.kind (J m) i ∧
      M.occ Y j = ⟨(M.occ (J m) i).1, (s.bmap u ι).onFace hp (M.occ (J m) i).2⟩ := by
  set t := (M.occ (J m) i).1 with ht_def
  have hk := enumK_lt t hp
  set w := enumW t hp
  obtain ⟨i'', hki'', hvi''⟩ := (s.good _ hk m w).bwd i (by rw [enumW_image])
  obtain ⟨i2, hki2, hvi2, hti2⟩ := (s.good _ hk m w).fwd i''
  have hi2 : i2 = i := M.mark_ext _ _ _ (hvi2.trans hvi'') (hki2.trans hki'')
  subst hi2
  obtain ⟨j', hkj', hvj', htj'⟩ := (s.good _ hk n (w.trans u)).fwd i''
  have hvj't : (M.occ (J n) j').1 = u '' t := by rw [hvj', image_trans, hvi'']
  obtain ⟨j, hkj, hvj⟩ := hYb j' (by rw [hvj't]; exact Set.image_mono (Set.subset_univ _))
  have hvjt : (M.occ Y j).1 = t :=
    (Set.image_injective.mpr u.injective) (hvj.trans hvj't)
  obtain ⟨j'', hkj'', hoj''⟩ := hYf j
  have hj'' : j'' = j' := M.mark_ext _ _ _ (by rw [hoj'']; exact hvj) (hkj''.trans hkj)
  subst hj''
  refine ⟨j, hkj.trans (hkj'.trans hki''), (M.faces Y).occ_ext _ _ hvjt ?_⟩
  apply (ι.bij Set.univ).1
  apply ((M.faces (J n)).incl (Set.subset_univ (u '' Set.univ))).injective
  rw [← yTop_top, ← yTop_top]
  rw [← hoj'']
  change M.topMark J j'' = yTop u ι _ ((s.bmap u ι).onFace hp (M.occ (J m) i2).2)
  rw [htj', bmap_spec]
  congr 1
  apply (s.Φ _ hk m w).injective
  rw [down_spec, ← hti2]
  rfl

omit hYb in
theorem bmap_bwd (j : M.idx Y) (hp : IsProper (M.occ Y j).1) :
    ∃ i : M.idx (J m), M.kind (J m) i = M.kind Y j ∧ (M.occ (J m) i).1 = (M.occ Y j).1 := by
  set t := (M.occ Y j).1
  have hk := enumK_lt t hp
  set w := enumW t hp
  obtain ⟨j', hkj', hoj'⟩ := hYf j
  have hvj' : (M.occ (J n) j').1 = u '' t := by rw [hoj']
  obtain ⟨i'', hki'', hvi''⟩ := (s.good _ hk n (w.trans u)).bwd j'
    (by rw [hvj', image_trans, enumW_image])
  obtain ⟨i, hki, hvi, -⟩ := (s.good _ hk m w).fwd i''
  refine ⟨i, hki.trans (hki''.trans hkj'), (Set.image_injective.mpr u.injective) ?_⟩
  rw [hvi, ← image_trans, hvi'', hvj']

end Stage

/-- **The inductive step of the coherent systems (Theorem 10.9, text.md 152).** Given coherent top
maps out of all `J_k` with `k < m`, every `u : Fin m ↪o Fin n` gets a top map out of `J_m`. For a
proper face it is forced by the earlier maps; Theorem 9.8 (`extend`) fills in the top vertex. -/
theorem Stage.exists_next {m : ℕ} (s : M.Stage J m) (n : ℕ) (u : Fin m ↪o Fin n) :
    ∃ φ : Language.Embedding K.τ (M.Top J m) (M.Top J n), M.GoodMap J u φ ∧
      (∀ l (hl : l < m) (w : Fin l ↪o Fin m) x,
        s.Φ l hl n (w.trans u) x = φ (s.Φ l hl m w x)) ∧
      (∀ (h : m = n) x, φ x = cast (congrArg (M.Top J) h) x) := by
  by_cases hmn : m = n
  · subst hmn
    have hu : ∀ i, u i = i := fin_self_eq u
    have himg : ∀ t : Set (Fin m), u '' t = t := fun t => by
      ext x
      simp [hu]
    have htr : ∀ {l} (w : Fin l ↪o Fin m), w.trans u = w := fun w => by
      ext i
      simp [hu]
    refine ⟨Language.Embedding.refl K.τ _,
      ⟨K.strong_refl _ ((M.faces (J m)).inK _), ?_, ?_, ?_⟩, ?_, fun _ x => rfl⟩
    · intro y
      constructor
      · intro _
        obtain ⟨z, hz⟩ := (M.faces (J m)).exists_incl_of_eq (himg Set.univ).symm
          (Set.Subset.refl _) (Set.subset_univ _) y
        refine ⟨z, hz.trans ?_⟩
        rw [(M.faces (J m)).incl_refl]
        rfl
      · intro _
        exact ⟨y, rfl⟩
    · intro i
      exact ⟨i, rfl, (himg _).symm, rfl⟩
    · intro j _
      exact ⟨j, rfl, himg _⟩
    · intro l hl w x
      rw [htr]
      rfl
  · obtain ⟨Y, ι, hYf, hYb⟩ := M.restrict (J n) u
    obtain ⟨e, hagree, hefwd, hebwd⟩ := M.extend (J m) Y (s.bmap u ι) (s.bmap_iso u ι)
      (s.bmap_fwd u ι hYf hYb) (s.bmap_bwd u ι hYf)
    let φ : Language.Embedding K.τ (M.Top J m) (M.Top J n) :=
      ((M.faces (J n)).incl (Set.subset_univ (u '' Set.univ))).comp ((ι.on Set.univ).comp (e.on
        Set.univ))
    refine ⟨φ, ⟨?_, ?_, ?_, ?_⟩, ?_, fun h => absurd h hmn⟩
    · exact K.strong_trans _ _ (K.strong_trans _ _ (e.strong _) (ι.strong _))
        ((M.faces (J n)).incl_strong _)
    · intro y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨ι.on Set.univ (e.on Set.univ x), rfl⟩
      · rintro ⟨z, rfl⟩
        obtain ⟨y', rfl⟩ := (ι.bij Set.univ).2 z
        obtain ⟨x, rfl⟩ := (e.bij Set.univ).2 y'
        exact ⟨x, rfl⟩
    · intro i
      obtain ⟨jY, hkjY, hojY⟩ := hefwd i
      obtain ⟨j, hkj, hoj⟩ := hYf jY
      refine ⟨j, hkj.trans hkjY, by rw [hoj, hojY], ?_⟩
      change (M.faces (J n)).top (M.occ (J n) j) = _
      rw [hoj, yTop_top, hojY, e.top_on]
      rfl
    · intro j hj
      obtain ⟨jY, hkjY, hvjY⟩ := hYb j hj
      obtain ⟨i, hki, hvi⟩ := hebwd jY
      exact ⟨i, hki.trans hkjY, by rw [hvi, hvjY]⟩
    · intro l hl w x
      have ht := isProper_image hl w
      set t := w '' Set.univ
      obtain ⟨z, hz⟩ := ((s.good l hl m w).range (s.Φ l hl m w x)).mp ⟨x, rfl⟩
      rw [← hz]
      have he : e.on Set.univ ((M.faces (J m)).incl (Set.subset_univ t) z) =
          (M.faces Y).incl (Set.subset_univ t) ((s.bmap u ι).onFace ht z) := by
        have := DFunLike.congr_fun (e.comm (Set.subset_univ t)) z
        simp only [Language.Embedding.comp_apply] at this
        rw [this, hagree t ht z]
      have hφ : φ ((M.faces (J m)).incl (Set.subset_univ t) z) =
          Stage.yTop u ι t ((s.bmap u ι).onFace ht z) := by
        change (M.faces (J n)).incl _ (ι.on Set.univ (e.on Set.univ _)) = _
        rw [he, yTop_incl]
        rfl
      rw [hφ, Stage.bmap_spec]
      symm
      apply s.indep
      · rw [enumW_image]
      · rw [Stage.down_spec, hz]


/-- The new level of top maps chosen by `Stage.exists_next`. -/
noncomputable def Stage.nextLvl {m : ℕ} (s : M.Stage J m) : M.Lvl J m :=
  fun n u => Classical.choose (s.exists_next n u)

theorem Stage.nextLvl_spec {m : ℕ} (s : M.Stage J m) (n : ℕ) (u : Fin m ↪o Fin n) :
    M.GoodMap J u (s.nextLvl n u) ∧
      (∀ l (hl : l < m) (w : Fin l ↪o Fin m) x,
        s.Φ l hl n (w.trans u) x = s.nextLvl n u (s.Φ l hl m w x)) ∧
      (∀ (h : m = n) x, s.nextLvl n u x = cast (congrArg (M.Top J) h) x) :=
  Classical.choose_spec (s.exists_next n u)

/-- Add the level `m` to the levels below `m`. -/
noncomputable def Stage.extLvl {m : ℕ} (s : M.Stage J m) (N : M.Lvl J m) (k : ℕ)
    (hk : k < m + 1) : M.Lvl J k :=
  if h : k < m then s.Φ k h else cast (congrArg (M.Lvl J) (by omega : m = k)) N

theorem Stage.extLvl_lt {m : ℕ} (s : M.Stage J m) (N : M.Lvl J m) {k : ℕ} (hk : k < m + 1)
    (h : k < m) : s.extLvl N k hk = s.Φ k h := by
  simp [Stage.extLvl, h]

theorem Stage.extLvl_self {m : ℕ} (s : M.Stage J m) (N : M.Lvl J m) (hm : m < m + 1) :
    s.extLvl N m hm = N := by
  simp [Stage.extLvl]

/-- One more level of coherent top maps. -/
noncomputable def Stage.next {m : ℕ} (s : M.Stage J m) : M.Stage J (m + 1) where
  Φ := s.extLvl s.nextLvl
  good k hk n u := by
    by_cases h : k < m
    · rw [s.extLvl_lt _ hk h]
      exact s.good k h n u
    · obtain rfl : k = m := by omega
      rw [s.extLvl_self]
      exact (s.nextLvl_spec n u).1
  refl k hk u x := by
    by_cases h : k < m
    · rw [s.extLvl_lt _ hk h]
      exact s.refl k h u x
    · obtain rfl : k = m := by omega
      rw [s.extLvl_self]
      exact (s.nextLvl_spec k u).2.2 rfl x
  coh l hl k hk n w u x := by
    by_cases h : l < m
    · by_cases h' : k < m
      · rw [s.extLvl_lt _ hl h, s.extLvl_lt _ hk h']
        exact s.coh l h k h' n w u x
      · obtain rfl : k = m := by omega
        rw [s.extLvl_lt _ hl h, s.extLvl_self]
        exact (s.nextLvl_spec n u).2.1 l h w x
    · obtain rfl : l = m := by omega
      have hkl := fin_le_of_emb w
      obtain rfl : k = l := by omega
      rw [s.extLvl_self]
      have hw : w.trans u = u := by
        ext i
        simp [fin_self_eq w]
      rw [hw, (s.nextLvl_spec k w).2.2 rfl x]
      rfl

variable (M J) in
/-- The stages of coherent top maps, by induction on the number of levels. -/
noncomputable def stages : ∀ m, M.Stage J m
  | 0 =>
    { Φ := fun k hk => absurd hk (Nat.not_lt_zero k)
      good := fun k hk => absurd hk (Nat.not_lt_zero k)
      refl := fun k hk => absurd hk (Nat.not_lt_zero k)
      coh := fun l hl => absurd hl (Nat.not_lt_zero l) }
  | m + 1 => (stages m).next

theorem stages_agree : ∀ (m k : ℕ) (hk : k < m),
    (M.stages J m).Φ k hk = (M.stages J (k + 1)).Φ k (Nat.lt_succ_self k)
  | 0, k, hk => absurd hk (Nat.not_lt_zero k)
  | m + 1, k, hk => by
    by_cases h : k < m
    · change (M.stages J m).extLvl (M.stages J m).nextLvl k hk = _
      rw [Stage.extLvl_lt _ _ hk h]
      exact stages_agree m k h
    · obtain rfl : k = m := by omega
      rfl

variable (M J) in
/-- The coherent top maps out of every `J_k`. -/
noncomputable def fam (k : ℕ) : M.Lvl J k :=
  (M.stages J (k + 1)).Φ k (Nat.lt_succ_self k)

theorem stages_eq_fam (m k : ℕ) (hk : k < m) : (M.stages J m).Φ k hk = M.fam J k :=
  stages_agree m k hk

theorem fam_good (k n : ℕ) (u : Fin k ↪o Fin n) : M.GoodMap J u (M.fam J k n u) :=
  (M.stages J (k + 1)).good k _ n u

theorem fam_refl (k : ℕ) (u : Fin k ↪o Fin k) (x : M.Top J k) : M.fam J k k u x = x :=
  (M.stages J (k + 1)).refl k _ u x

theorem fam_coh {l k n : ℕ} (w : Fin l ↪o Fin k) (u : Fin k ↪o Fin n) (x : M.Top J l) :
    M.fam J l n (w.trans u) x = M.fam J k n u (M.fam J l k w x) := by
  have := (M.stages J (l + k + 1)).coh l (by omega) k (by omega) n w u x
  simpa only [stages_eq_fam] using this

theorem topMark_eq {n : ℕ} {i : M.idx (J n)} {s : Set (Fin n)}
    {x : ((M.faces (J n)).obj s).carrier} (h : M.occ (J n) i = ⟨s, x⟩) :
    M.topMark J i = (M.faces (J n)).incl (Set.subset_univ s) x := by
  unfold topMark
  rw [h]
  rfl

variable (M J) in
/-- **Read-off (Theorem 10.9).** The top vertices of the chosen `J_n`, with the coherent top maps,
form the coherent finite systems. -/
noncomputable def toSystem : PointedFaceSystem K D where
  obj n :=
    { M := (M.faces (J n)).obj Set.univ
      copy := ((M.faces (J n)).incl (Set.empty_subset _)).comp (M.rootCopy (J n))
      copy_strong := K.strong_trans _ _ (M.rootCopy_strong _) ((M.faces (J n)).incl_strong _)
      hasDiagram := D.Delta_strong _ _ _ _ ((M.faces (J n)).inK _) ((M.faces (J n)).inK _)
        ((M.faces (J n)).incl_strong _) (M.rootCopy_delta _) }
  map {m n} u := M.fam J m n u
  strong {m n} u := (M.fam_good m n u).strong
  map_copy {m n} u := by
    ext a
    simp only [Language.Embedding.comp_apply]
    obtain ⟨i, hki, hoi⟩ := M.rootCopy_mark (J m) a
    obtain ⟨j, hkj, hvj, htj⟩ := (M.fam_good m n u).fwd i
    obtain ⟨j', hkj', hoj'⟩ := M.rootCopy_mark (J n) a
    have hjj : j = j' := M.mark_ext _ _ _ (by rw [hvj, hoi, hoj']; exact Set.image_empty _)
      (hkj.trans (hki.trans hkj'.symm))
    subst hjj
    rw [← topMark_eq hoi, ← htj, topMark_eq hoj']
  map_refl n u x := M.fam_refl n u x
  map_trans u v x := M.fam_coh u v x
  points n u y hy := by
    obtain ⟨z, hz⟩ := M.points (J n) y hy
    have hu : u '' Set.univ = ∅ := by
      ext x
      simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨y, -, -⟩
      exact y.elim0
    obtain ⟨z', hz'⟩ := (M.faces (J n)).exists_incl_of_eq hu.symm (Set.empty_subset _)
      (Set.subset_univ _) z
    exact ((M.fam_good 0 n u).range y).mpr ⟨z', hz'.trans hz⟩
  marks := by
    obtain ⟨i, hki, hvi⟩ := M.axis_mark (J 1)
    refine ⟨M.topMark J i, fun u v huv => ?_⟩
    obtain ⟨j, hkj, hvj, htj⟩ := (M.fam_good 1 2 u).fwd i
    obtain ⟨j', hkj', hvj', htj'⟩ := (M.fam_good 1 2 v).fwd i
    change M.fam J 1 2 u (M.topMark J i) ≠ M.fam J 1 2 v (M.topMark J i)
    rw [← htj, ← htj']
    have hu0 : (M.occ (J 2) j).1 = {u 0} := by
      rw [hvj, hvi, Set.image_univ, Set.range_unique]
      rfl
    have hv0 : (M.occ (J 2) j').1 = {v 0} := by
      rw [hvj', hvi, Set.image_univ, Set.range_unique]
      rfl
    have huv0 : u 0 ≠ v 0 := by
      intro h
      apply huv
      ext i
      rw [Subsingleton.elim i 0, h]
    have h01 : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
    rcases h01 _ _ huv0 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha] at hu0
      rw [hb] at hv0
      exact M.axis_distinct (J 2) j j' (hkj.trans hki) (hkj'.trans hki) hu0 hv0
    · rw [ha] at hu0
      rw [hb] at hv0
      exact fun h => M.axis_distinct (J 2) j' j (hkj'.trans hki) (hkj.trans hki) hv0 hu0 h.symm

end CubeLevel

/-- **The coherent finite systems from the marked constructions at `λ` (Theorem 10.9, text.md
152).** Choose `J_n ∈ C_n` at `λ` for every `n`. The maps `e_{n,s}` are built by induction on `n`
and
`|s|`: on a proper face the earlier maps give a mark-preserving boundary isomorphism, and
Theorem 9.8 extends it. Their top components are a `PointedFaceSystem` of models of size `≤ λ`. -/
theorem infra_10_9_faces {K : AbstractElementaryClass.{u}} {D : MinimalData K} {lam : Cardinal.{u}}
    (M : CubeLevel K D lam) : ∃ F : PointedFaceSystem K D, ∀ n, Model.card (F.obj n).M ≤ lam :=
  ⟨M.toSystem (fun n => Classical.choice (M.nonempty n)), fun _ => M.card_top _⟩

end
end AEC
