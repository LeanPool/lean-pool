/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Compare

/-!
# Generator basics

Isomorphisms; full rank; temperature support; tilings.
Shared interface utilities, independent of price implementations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

-- Uniform field/finite-index conventions in this API, including combinatorial lemmas.

namespace Gen

variable {K R D : Type} [Field K]
variable {g : Gen K R}

namespace Iso

variable {h : Gen K R} {e : g.X ≃ h.X}

omit [Field K] in
open scoped Classical in
lemma refl (g : Gen K R) : Iso g g (.refl _) := ⟨by intros; rfl, fun _ => rfl, fun _ _ => rfl⟩

omit [Field K] in
open scoped Classical in
lemma symm (he : Iso g h e) : Iso h g e.symm where
  rel a x y := by rw [he.rel]; simp
  s x := by rw [he.s]; simp
  tensor i x := by rw [he.tensor]; simp

omit [Field K] in
open scoped Classical in
lemma trans (he : Iso g h e) {j : Gen K R} {f} (hf : Iso h j f) :
    Iso g j (e.trans f) where
  rel a x y := (he.rel a x y).trans (hf.rel ..)
  s x := (he.s x).trans (hf.s _)
  tensor i x := (he.tensor i x).trans (hf.tensor ..)

omit [Field K] in
open scoped Classical in
lemma supp_subset (he : Iso g h e) : g.supp ⊆ h.supp := by
  rintro a ⟨x, y, h⟩
  rw [he.rel] at h
  exact ⟨_, _, h⟩

omit [Field K] in
open scoped Classical in
lemma supp (he : Iso g h e) : g.supp = h.supp :=
  Set.Subset.antisymm he.supp_subset he.symm.supp_subset

end Iso

open scoped Matrix

open scoped Classical in
lemma full_iff_injective [Fintype R] (g : Gen K R) :
    g.Full ↔ Function.Injective (fun v => v ᵥ* g.mat) := Matrix.vecMul_injective_iff.symm

open scoped Classical in
lemma full_iff_exists_mul [Finite R] [DecidableEq R] [Fintype g.X] :
    g.Full ↔ ∃ B : Matrix g.X R K, g.mat * B = 1 := by
  let := Fintype.ofFinite R
  rw [full_iff_injective]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := LinearMap.exists_leftInverse_of_injective
      (Matrix.toLinearMapRight' g.mat) (LinearMap.ker_eq_bot.mpr h)
    refine ⟨Matrix.toLinearMapRight'.symm b, Matrix.toLinearMapRight'.injective ?_⟩
    rw [Matrix.toLinearMapRight'_mul, LinearEquiv.apply_symm_apply, hb,
      Matrix.toLinearMapRight'_one]
  · rintro ⟨B, hb⟩ x y h
    simpa [Matrix.vecMul_vecMul, hb] using congrArg (fun v => v ᵥ* B) h

open scoped Classical in
lemma full_wire (K R : Type) [Field K] [Finite R] (a : Plane) : (wire K R a).Full := by
  let := Fintype.ofFinite R
  exact Matrix.linearIndependent_row_iff_isUnit.mpr isUnit_one

open scoped Classical in
lemma Full.shift (h : g.Full) (c : ℝ) : (g.shift c).Full := h

open scoped Classical in
lemma Full.move (h : g.Full) (f : Plane → Plane) : (g.move f).Full := h

open scoped Classical in
lemma Full.rows (h : g.Full) {f : D → R} (hf : Function.Injective f) :
    (g.rows f).Full := LinearIndependent.comp h f hf

open scoped Classical in
lemma full_left_iff [Fintype R] [Finite D] (h : g.Full) (A : Matrix D R K) :
    (g.left A).Full ↔ LinearIndependent K A := by
  let := Fintype.ofFinite D
  rw [full_iff_injective]
  change Function.Injective (fun v => v ᵥ* (A * g.mat)) ↔ LinearIndependent K A.row
  rw [← Matrix.vecMul_injective_iff]
  simp only [← Matrix.vecMul_vecMul]
  exact ((full_iff_injective _).mp h).of_comp_iff (fun v => v ᵥ* A)

open scoped Classical in
lemma Full.left [Fintype R] [Finite D] (h : g.Full)
    {A : Matrix D R K} (hA : LinearIndependent K A) :
    (g.left A).Full := (full_left_iff h A).mpr hA

open scoped Classical in
lemma Full.prod [Finite R] [Finite D] (h : g.Full) {j : Gen K D} (k : j.Full) :
    (g.prod j).Full := by
  let := Fintype.ofFinite g.X; let := Fintype.ofFinite j.X
  let : Fintype (g.prod j).X := inferInstanceAs (Fintype (g.X × j.X))
  obtain ⟨A, hA⟩ := full_iff_exists_mul.mp h
  obtain ⟨B, hB⟩ := full_iff_exists_mul.mp k
  apply full_iff_exists_mul.mpr
  refine ⟨A.kronecker B, ?_⟩
  change Matrix.kronecker g.mat j.mat * A.kronecker B = _
  unfold Matrix.kronecker
  rw [← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]

open scoped Classical in
lemma Full.map [Finite R] {L : Type} [Field L] (h : g.Full) (f : K →+* L) :
    (g.map f).Full := by
  let := Fintype.ofFinite g.X
  let : Fintype (g.map f).X := inferInstanceAs (Fintype g.X)
  obtain ⟨A, hA⟩ := full_iff_exists_mul.mp h
  apply full_iff_exists_mul.mpr
  refine ⟨A.map f, ?_⟩
  change g.mat.map f * A.map f = _
  ext i j
  rw [← RingHom.map_matrix_mul, hA]
  simp [Matrix.one_apply]

variable {I : Type} [Finite I] {B : I → Type}

open scoped Classical in
lemma full_sum [∀ i, Finite (B i)] {g : ∀ i, Gen K (B i)} (hg : ∀ i, (g i).Full)
    (s : Finset Plane) : (sum s g).Full := by
  let := Fintype.ofFinite I
  let : ∀ i, Fintype (g i).X := fun _ => Fintype.ofFinite _
  let : Fintype (sum s g).X := inferInstanceAs (Fintype (Σ i, (g i).X))
  choose A hA using (fun i => full_iff_exists_mul.mp (hg i))
  apply full_iff_exists_mul.mpr
  refine ⟨Matrix.blockDiagonal' A, ?_⟩
  change Matrix.blockDiagonal' (fun i => (g i).mat) * Matrix.blockDiagonal' A = _
  rw [← Matrix.blockDiagonal'_mul]
  simp only [hA]
  exact Matrix.blockDiagonal'_one

open scoped Classical in
lemma full_of_columns [Finite R] {h : Gen K R} (hg : g.Full) (f : g.X → h.X)
    (eqn : ∀ i x, h.mat i (f x) = g.mat i x) : h.Full := by
  let := Fintype.ofFinite R
  rw [full_iff_injective] at hg ⊢
  intro v w e
  apply hg
  ext x
  simpa [Matrix.vecMul, dotProduct, eqn] using congrFun e (f x)

open scoped Classical in
lemma full_concat [Finite R] (g : I → Gen K R) {i : I} (h : (g i).Full) (s : Finset Plane) :
    (concat s g).Full :=
  full_of_columns h (fun x => ⟨i, x⟩) (fun _ _ => rfl)

open scoped Classical in
lemma Full.iso [Finite R] (hg : g.Full) {h : Gen K R} {e} (he : Iso g h e) :
    h.Full :=
  full_of_columns hg e (fun i x => (he.tensor i x).symm)

open scoped Classical in
lemma Full.card_le [Finite R] (hg : g.Full) : Nat.card R ≤ Nat.card g.X := by
  let := Fintype.ofFinite R; let := Fintype.ofFinite g.X
  simpa [Nat.card_eq_fintype_card] using LinearIndependent.fintype_card_le_finrank hg

open scoped Classical in
lemma Full.tensor_ne_zero [Nonempty R] (hg : g.Full) : g.tensor ≠ 0 := by
  intro he
  obtain ⟨i⟩ : Nonempty R := inferInstance
  exact LinearIndependent.ne_zero i hg (funext fun x => congrFun he (i, x))

section Support
variable {s t : Finset Plane}

omit [Field K] in
open scoped Classical in
lemma finite_supp (g : Gen K R) : g.supp.Finite := g.view.fin

omit [Field K] in
open scoped Classical in
lemma In.mono (hg : g.In s) (h : s ⊆ t) : g.In t :=
  Set.Subset.trans hg (Set.insert_subset_insert (Finset.coe_subset.mpr h))

omit [Field K] in
open scoped Classical in
lemma In.rows (hg : g.In s) (f : D → R) : (g.rows f).In s := hg

open scoped Classical in
lemma In.left [Fintype R] (hg : g.In s) (A : Matrix D R K) : (g.left A).In s := hg

omit [Field K] in
open scoped Classical in
lemma In.shift (hg : g.In s) (c : ℝ) : (g.shift c).In s := hg

omit [Field K] in
open scoped Classical in
lemma In.iso (hg : g.In s) {h : Gen K R} {e} (he : Iso g h e) : h.In s :=
  Set.Subset.trans he.symm.supp_subset hg

open scoped Classical in
lemma In.prod (hg : g.In s) {h : Gen K D} (hh : h.In s) : (g.prod h).In s := by
  rintro a ⟨x, y, k⟩
  rcases not_and_or.mp k with l | r
  · exact hg ⟨_, _, l⟩
  · exact hh ⟨_, _, r⟩

open scoped Classical in
lemma in_wire [Finite R] {a : Plane} (ha : a ∈ insert 0 s) : (wire K R a).In s := by
  rintro b ⟨x, y, k⟩
  have he : b = a := Classical.byContradiction (fun hn => k (fun h => (hn h).elim))
  cases he
  simpa using ha

omit [Field K] [Finite I] in
open scoped Classical in
lemma tags_subset {g : ∀ i, Gen K (B i)} (hg : ∀ i, (g i).In s) (ht : t ⊆ s) :
    tags t g ⊆ insert 0 (s : Set Plane) := by
  rintro a (rfl | h | h)
  · exact .inl rfl
  · exact .inr (ht h)
  · exact Set.iUnion_subset hg h

omit [Field K] [Finite I] in
open scoped Classical in
lemma tags_eq {g : ∀ i, Gen K (B i)} (hg : ∀ i, (g i).In s) :
    tags s g = insert 0 (s : Set Plane) :=
  Set.Subset.antisymm (tags_subset hg le_rfl) (Set.insert_subset_insert Set.subset_union_left)

omit [Field K] in
open scoped Classical in
lemma supp_sumView (g : ∀ i, Gen K (B i)) : (sumView s g).supp ⊆ tags s g := by
  rintro a ⟨x, y, h⟩; exact (Classical.not_imp.mp h).1

omit [Field K] in
open scoped Classical in
lemma sumView_has (g : ∀ i, Gen K (B i)) {a} (ha : a ∈ tags s g) :
    (sumView s g).Has a Sigma.fst := fun _ _ h => (h ha).choose.symm

open scoped Classical in
lemma in_sum {g : ∀ i, Gen K (B i)} (hg : ∀ i, (g i).In s) (ht : t ⊆ s) :
    (sum t g).In s :=
  (supp_sumView g).trans (tags_subset hg ht)

omit [Field K] in
open scoped Classical in
lemma in_concat {g : I → Gen K R} (hg : ∀ i, (g i).In s) (ht : t ⊆ s) :
    (concat t g).In s :=
  (supp_sumView g).trans (tags_subset hg ht)

end Support

end Gen

variable {S S' X X' I I' : Type}

open scoped Classical in
/-- Site maps preserve tilings. -/
lemma Tiles.map {V : View S X} {b : X → I} (h : Tiles V b)
    (f : S → S') : Tiles (V.map f) b := by
  intro i x hi
  obtain ⟨y, hy, hxy⟩ := h i (x ∘ f) (fun _ => hi _)
  exact ⟨y, hy, by rintro _ a rfl; exact hxy a⟩

open scoped Classical in
lemma Tiles.label [Nonempty S] {V : View S X} {b : X → I} (h : Tiles V b)
    {f : I → I'} (hf : Function.Injective f) : Tiles V (f ∘ b) := by
  intro i x hi
  obtain ⟨a⟩ : Nonempty S := inferInstance
  obtain ⟨y, hy, hxy⟩ := h (b (x a)) x (fun s => hf ((hi s).trans (hi a).symm))
  exact ⟨y, by rw [Function.comp_apply, hy]; exact hi a, hxy⟩

open scoped Classical in
lemma Tiles.prod {V : View S X} {W : View S X'} {b : X → I} {c : X' → I'}
    (h : Tiles V b) (k : Tiles W c) : Tiles (V.prod W) (Prod.map b c) := by
  rintro ⟨i, j⟩ x hx
  obtain ⟨y, rfl, hy⟩ := h i (Prod.fst ∘ x) (fun s => congrArg Prod.fst (hx s))
  obtain ⟨z, rfl, hz⟩ := k j (Prod.snd ∘ x) (fun s => congrArg Prod.snd (hx s))
  exact ⟨(y, z), rfl, fun s => ⟨hy s, hz s⟩⟩

namespace Gen

variable {K R D : Type} [Field K] {g : Gen K R} {k : ℕ}

omit [Field K] in
open scoped Classical in
lemma TilesBy.label {b : g.X → I} (h : g.TilesBy b) {f : I → I'}
    (hf : Function.Injective f) : g.TilesBy (f ∘ b) where
  tiles := h.tiles.label hf
  tag _ _ e := congrArg f (h.tag e)
  const _ _ e := h.const (hf e)

open scoped Classical in
lemma TilesBy.prod {j : Gen K D} {b : g.X → I} {c : j.X → I'}
    (h : g.TilesBy b) (k : j.TilesBy c) :
    (g.prod j).TilesBy (Prod.map b c) where
  tiles := h.tiles.prod k.tiles
  tag _ _ e := Prod.ext (h.tag e.1) (k.tag e.2)
  const _ _ e := congrArg₂ (· + ·) (h.const (congrArg Prod.fst e)) (k.const (congrArg Prod.snd e))

omit [Field K] in
open scoped Classical in
lemma Tiled.mono (h : g.Tiled k) {l} (hle : k ≤ l) : g.Tiled l :=
  h.elim fun _ hb => ⟨_, hb.label (Fin.castLE_injective hle)⟩

omit [Field K] in
open scoped Classical in
lemma TilesBy.tiled [Finite I] {b : g.X → I} (h : g.TilesBy b) : g.Tiled (Nat.card I) :=
  ⟨_, h.label (Finite.equivFin I).injective⟩

open scoped Classical in
lemma Tiled.prod (h : g.Tiled k) {j : Gen K D} {l} (hj : j.Tiled l) :
    (g.prod j).Tiled (k * l) := by
  obtain ⟨b, h⟩ := h; obtain ⟨c, hj⟩ := hj
  simpa using (h.prod hj).tiled

omit [Field K] in
open scoped Classical in
lemma Tiled.shift (h : g.Tiled k) (c : ℝ) : (g.shift c).Tiled k := by
  obtain ⟨b, h⟩ := h
  exact ⟨b, h.tiles, h.tag, fun _ _ e => congrArg (· + c) (h.const e)⟩

omit [Field K] in
open scoped Classical in
lemma Tiled.rows (h : g.Tiled k) (f : D → R) : (g.rows f).Tiled k := by
  obtain ⟨b, h⟩ := h; exact ⟨b, h.tiles, h.tag, h.const⟩

open scoped Classical in
lemma Tiled.left [Fintype R] (h : g.Tiled k) (A : Matrix D R K) :
    (g.left A).Tiled k := by
  obtain ⟨b, h⟩ := h; exact ⟨b, h.tiles, h.tag, h.const⟩

open scoped Classical in
lemma tiled_wire (K R : Type) [Field K] [Finite R] (a : Plane) : (wire K R a).Tiled 1 :=
  ⟨fun _ => 0,
    fun _ x h => ⟨x a, h a, by rintro _ rfl; rfl⟩,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

open scoped Classical in
lemma tilesBy_sum [Finite I] {B J : I → Type} {g : ∀ i, Gen K (B i)}
    {b : ∀ i, (g i).X → J i} (h : ∀ i, (g i).TilesBy (b i)) (s : Finset Plane) :
    (sum s g).TilesBy (fun x => (⟨x.1, b _ x.2⟩ : Σ i, J i)) where
  tiles := by
    rintro ⟨i, j⟩ x hx
    have step (a) : ∃ y, x a = ⟨i, y⟩ ∧ b i y = j := by
      specialize hx a
      cases hx
      exact ⟨_, rfl, rfl⟩
    choose y ey byy using step
    obtain ⟨z, rfl, hz⟩ := (h i).tiles j y byy
    refine ⟨⟨i, z⟩, rfl, fun a => ?_⟩
    rw [ey]; exact (rel_sumView ..).mpr (hz a)
  tag := by
    rintro ⟨i, x⟩ ⟨j, y⟩ e
    have he : i = j := sumView_has g (.inl rfl) e
    subst j
    exact congrArg _ ((h i).tag ((rel_sumView ..).mp e))
  const := by
    rintro ⟨i, x⟩ ⟨j, y⟩ e
    have he : i = j := congrArg Sigma.fst e
    subst j
    exact (h i).const (eq_of_heq (Sigma.mk.inj e).2)

open scoped Classical in
lemma tiled_sum [Fintype I] {B : I → Type} {g : ∀ i, Gen K (B i)} {k : I → ℕ}
    (h : ∀ i, (g i).Tiled (k i)) (s : Finset Plane) :
    (sum s g).Tiled (∑ i, k i) := by
  choose b hb using h
  simpa [Nat.card_eq_fintype_card] using (tilesBy_sum hb s).tiled

end Gen

end OAI.NumberTheory.HeckeWeil.T
