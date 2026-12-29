/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SfB

/-!
# Surfaces cut along disjoint proper arcs: extension of cocycles

`Strips T N`: `N` disjoint open strips in `T`, each `≅ ℝ × ℝ`, such that the union `L` of the
center lines is closed. The faces are the path components of `T ∖ L`.

`Strips.ext`: homomorphisms of the fundamental groups of the faces, and values for the crossings
of the center lines, all in an abelian group `K`, can be prescribed: there is a cocycle on `T`
with these
values. No condition on `T` is needed except local path connectedness.
-/

@[expose] public section

open Set Topology Function
open scoped unitInterval

noncomputable section
namespace MLC.Sf

/-- disjoint open strips in `T`, with closed union of the center lines -/
structure Strips (T : Type) [TopologicalSpace T] (N : ℕ) where
  /-- The simultaneous open embedding of the indexed strips. -/
  B : Fin N × ℝ × ℝ → T
  emb : IsOpenEmbedding B
  closed : IsClosed (B '' {z | z.2.2 = 0})

/-- the sign of `y` is `s` -/
def Sg (s : Bool) (y : ℝ) : Prop := if s then 0 < y else y < 0

/-- the point `±1` -/
def pm (s : Bool) : ℝ := if s then 1 else -1

lemma sg_pm (s : Bool) : Sg s (pm s) := by cases s <;> simp [Sg, pm]

lemma sg_uniq {s s' : Bool} {y : ℝ} (h : Sg s y) (h' : Sg s' y) : s = s' := by
  cases s <;> cases s' <;>
      simp only [Sg, ite_true, ite_false, Bool.false_eq_true] at h h' <;>
    first
    | rfl
    | exact absurd h (not_lt.2 h'.le)

lemma sg_ne {s : Bool} {y : ℝ} (h : Sg s y) : y ≠ 0 := by
  cases s <;> simp only [Sg, ite_true, ite_false, Bool.false_eq_true] at h
  exacts [h.ne, h.ne']

lemma exists_sg {y : ℝ} (h : y ≠ 0) : ∃ s, Sg s y := by
  rcases h.lt_or_gt with h | h
  exacts [⟨false, by simpa [Sg] using h⟩, ⟨true, by simpa [Sg] using h⟩]

lemma sg_convex {s : Bool} {y y' a b : ℝ} (h : Sg s y) (h' : Sg s y') (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : Sg s (a * y + b * y') :=
  by
  cases s <;> simp only [Sg, ite_true, ite_false, Bool.false_eq_true] at h h' ⊢
  · rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; linarith
    · nlinarith [mul_pos_of_neg_of_neg h (neg_neg_of_pos ha),
        mul_nonneg hb (neg_pos.2 h').le]
  · rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; linarith
    · nlinarith [mul_pos ha h, mul_nonneg hb h'.le]

namespace Strips
variable {T : Type} [TopologicalSpace T] {N : ℕ} (X : Strips T N)

/-- the center lines -/
def L : Set T := X.B '' {z | z.2.2 = 0}

/-- the two sides of the strips -/
def S (i : Fin N) (s : Bool) : Set T := X.B '' {z | z.1 = i ∧ Sg s z.2.2}

/-- a point on each side -/
def m (i : Fin N) (s : Bool) : T := X.B (i, 0, pm s)

lemma m_mem (i : Fin N) (s : Bool) : X.m i s ∈ X.S i s := ⟨_, ⟨rfl, sg_pm s⟩, rfl⟩

lemma S_sub (i : Fin N) (s : Bool) : X.S i s ⊆ X.Lᶜ := by
  rintro _ ⟨z, ⟨-, hz⟩, rfl⟩ ⟨z', hz', e⟩
  exact sg_ne hz (X.emb.injective e ▸ hz')

lemma S_uniq {i i' : Fin N} {s s' : Bool} {x : T} (h : x ∈ X.S i s) (h' : x ∈ X.S i' s') :
    i = i' ∧ s = s' := by
  obtain ⟨z, ⟨rfl, hz⟩, rfl⟩ := h
  obtain ⟨z', ⟨rfl, hz'⟩, e⟩ := h'
  obtain rfl := X.emb.injective e
  exact ⟨rfl, sg_uniq hz hz'⟩

/-- the coordinates in the strips -/
def inv : range X.B → Fin N × ℝ × ℝ := X.emb.isEmbedding.toHomeomorph.symm

lemma inv_cont : Continuous X.inv := X.emb.isEmbedding.toHomeomorph.symm.continuous

lemma B_inv (x : range X.B) : X.B (X.inv x) = x :=
  congrArg Subtype.val (X.emb.isEmbedding.toHomeomorph.apply_symm_apply x)

lemma inv_B (z : Fin N × ℝ × ℝ) : X.inv ⟨X.B z, z, rfl⟩ = z :=
  X.emb.isEmbedding.toHomeomorph.symm_apply_apply z

/-- a path in the strips, off the center lines, stays on one side of one strip -/
lemma stay {f : I → T} (hf : Continuous f) (h1 : ∀ t, f t ∈ range X.B)
    (h2 : ∀ t, f t ∉ X.L) : ∃ i s, ∀ t, f t ∈ X.S i s :=
  by
  let b : I → Fin N × ℝ × ℝ := fun t => X.inv ⟨f t, h1 t⟩
  have hb : Continuous b := X.inv_cont.comp (hf.subtype_mk _)
  have hbf : ∀ t, X.B (b t) = f t := fun t => X.B_inv _
  have hne : ∀ t, (b t).2.2 ≠ 0 := fun t h => h2 t ⟨b t, h, hbf t⟩
  obtain ⟨s, hs⟩ := exists_sg (hne 0)
  refine
    ⟨(b 0).1, s, fun t =>
      ⟨b t, ⟨(continuous_fst.comp hb).isConst_of_preconnectedSpace _ _, ?_⟩, hbf t⟩⟩
  obtain ⟨s', hs'⟩ := exists_sg (hne t)
  by_contra hc
  have hc2 : Continuous fun t => (b t).2.2 := by fun_prop
  have h0 : (0 : ℝ) ∈ range fun t => (b t).2.2 :=
    by
    rcases s with _ | _ <;> rcases s' with _ | _ <;>
      simp only [Sg, ite_true, ite_false, Bool.false_eq_true] at hs hs' hc
    · exact absurd hs' hc
    · exact mem_range_of_exists_le_of_exists_ge hc2 ⟨0, hs.le⟩ ⟨t, hs'.le⟩
    · exact mem_range_of_exists_le_of_exists_ge hc2 ⟨t, hs'.le⟩ ⟨0, hs.le⟩
    · exact absurd hs' hc
  obtain ⟨u, hu⟩ := h0
  exact hne u hu

/-- two points of one side are joined in it -/
lemma S_join {i : Fin N} {s : Bool} {V : Set T} (hV : X.S i s ⊆ V) {x y : V}
    (hx : (x : T) ∈ X.S i s) (hy : (y : T) ∈ X.S i s) :
    ∃ q : Path x y, ∀ t, (q t : T) ∈ X.S i s :=
  by
  obtain ⟨x, hxV⟩ := x
  obtain ⟨y, hyV⟩ := y
  obtain ⟨⟨_, z⟩, ⟨rfl, hz⟩, rfl⟩ := hx
  obtain ⟨⟨i, z'⟩, ⟨rfl, hz'⟩, rfl⟩ := hy
  have h1 : ∀ t : I, X.B (i, (1 - t : ℝ) • z + (t : ℝ) • z') ∈ X.S i s := fun t =>
    ⟨_, ⟨rfl, sg_convex hz hz' (by linarith [t.property.2]) t.property.1 (by ring)⟩, rfl⟩
  exact
    ⟨⟨⟨fun t => ⟨_, hV (h1 t)⟩, (X.emb.continuous.comp (by fun_prop)).subtype_mk _⟩,
        Subtype.ext (by simp), Subtype.ext (by simp)⟩,
      h1⟩

/-- loops in one side are trivial -/
lemma S_null {i : Fin N} {s : Bool} {V : Set T} (hV : X.S i s ⊆ V) {x : V} (γ : Path x x)
    (hγ : ∀ t, (γ t : T) ∈ X.S i s) : γ.Homotopic (Path.refl x) :=
  by
  have hr : ∀ t, (γ t : T) ∈ range X.B := fun t => image_subset_range _ _ (hγ t)
  let b : I → Fin N × ℝ × ℝ := fun t => X.inv ⟨γ t, hr t⟩
  have hb : Continuous b :=
    X.inv_cont.comp ((continuous_subtypeVal.comp γ.continuous).subtype_mk _)
  have hbf : ∀ t, X.B (b t) = γ t := fun t => X.B_inv _
  have hbi : ∀ t, (b t).1 = i ∧ Sg s (b t).2.2 := fun t =>
    by
    obtain ⟨z, hz, e⟩ := hγ t
    have : b t = z := X.emb.injective ((hbf t).trans e.symm)
    rw [this]; exact hz
  have h1 :
    ∀ z : I × I, X.B (i, (1 - z.1 : ℝ) • (b z.2).2 + (z.1 : ℝ) • (b 0).2) ∈ X.S i s :=
    fun z =>
    ⟨_, ⟨rfl, sg_convex (hbi _).2 (hbi _).2 (by linarith [z.1.property.2])
      z.1.property.1 (by ring)⟩, rfl⟩
  have h2 : ∀ t, X.B (i, (b t).2) = γ t := fun t => by
    rw [← hbf t]
    exact congrArg X.B (Prod.ext (hbi t).1.symm rfl)
  have h01 : b 0 = b 1 := by simp only [b, γ.source, γ.target]
  refine
    ⟨⟨⟨⟨fun z => ⟨_, hV (h1 z)⟩, (X.emb.continuous.comp (by fun_prop)).subtype_mk _⟩,
          fun t => Subtype.ext ?_, fun t => Subtype.ext ?_⟩,
        ?_⟩⟩
  · simpa using h2 t
  · simpa using h2 0
  · rintro u t (rfl | rfl)
    · refine Subtype.ext ?_
      have : (1 - u : ℝ) • (b 0).2 + (u : ℝ) • (b 0).2 = (b 0).2 := by rw [← add_smul]; simp
      change X.B (i, (1 - u : ℝ) • (b 0).2 + (u : ℝ) • (b 0).2) = γ 0
      rw [this]; exact h2 0
    · refine Subtype.ext ?_
      have : (1 - u : ℝ) • (b 1).2 + (u : ℝ) • (b 0).2 = (b 1).2 := by
        rw [h01, ← add_smul]
        simp
      change X.B (i, (1 - u : ℝ) • (b 1).2 + (u : ℝ) • (b 0).2) = γ 1
      rw [this]; exact h2 1

/-- a face: a path component of the complement of the center lines -/
abbrev Face : Type := {U : Set T // ∃ x ∈ X.Lᶜ, U = pathComponentIn X.Lᶜ x}

variable {X} in
lemma Face.pc (v : X.Face) : IsPathConnected v.val := by
  obtain ⟨_, x, hx, rfl⟩ := v
  exact isPathConnected_pathComponentIn hx

variable {X} in
lemma Face.sub (v : X.Face) : v.val ⊆ X.Lᶜ := by
  obtain ⟨_, x, hx, rfl⟩ := v
  exact pathComponentIn_subset

variable {X} in
lemma Face.isOpen [LocallyPathConnectedSpace T] (v : X.Face) : IsOpen v.val := by
  obtain ⟨_, x, hx, rfl⟩ := v
  exact X.closed.isOpen_compl.pathComponentIn _

variable {X} in
/-- a path connected set off the lines that meets a face lies in it -/
lemma Face.absorb (v : X.Face) {A : Set T} (hA : IsPathConnected A) (hAL : A ⊆ X.Lᶜ) {x : T}
    (hx : x ∈ A) (hv : x ∈ v.val) : A ⊆ v.val :=
  by
  obtain ⟨_, y, hy, rfl⟩ := v
  change A ⊆ pathComponentIn X.Lᶜ y
  rw [← pathComponentIn_congr hv]
  exact hA.subset_pathComponentIn hx hAL

lemma Face.uniq {v v' : X.Face} {x : T} (h : x ∈ v.val) (h' : x ∈ v'.val) : v = v' :=
  Subtype.ext ((v'.absorb v.pc v.sub h h').antisymm (v.absorb v'.pc v'.sub h' h))

/-- the face of a point -/
def face {x : T} (hx : x ∉ X.L) : X.Face := ⟨_, x, hx, rfl⟩

lemma mem_face {x : T} (hx : x ∉ X.L) : x ∈ (X.face hx).val := mem_pathComponentIn_self hx

lemma S_pc (i : Fin N) (s : Bool) : IsPathConnected (X.S i s) :=
  by
  refine ⟨_, X.m_mem i s, fun {y} hy => ?_⟩
  obtain ⟨q, hq⟩ :=
    X.S_join (V := univ) (subset_univ _) (x := ⟨_, trivial⟩) (y := ⟨y, trivial⟩)
      (X.m_mem i s) hy
  exact ⟨q.map continuous_subtypeVal, hq⟩

lemma S_face {i : Fin N} {s : Bool} {v : X.Face} {x : T} (h : x ∈ X.S i s) (hv : x ∈ v.val) :
    X.S i s ⊆ v.val :=
  v.absorb (X.S_pc i s) (X.S_sub i s) h hv

/-- the crossing of a center line -/
def cross (i : Fin N) : Path (X.m i false) (X.m i true) where
  toFun t := X.B (i, 0, 2 * t - 1)
  continuous_toFun := X.emb.continuous.comp (by fun_prop)
  source' := by simp [m, pm]
  target' := by simp [m, pm]; norm_num

/-- the sides of the strips, as a function to the group -/
def wt {K : Type} [CommGroup K] (w : Fin N → K) (x : range X.B) : K :=
  if 0 < (X.inv x).2.2 then w (X.inv x).1 else 1

/-- the cocycle on the strips with values `w` on the crossings -/
def stripCoc {K : Type} [CommGroup K] (w : Fin N → K) : Coc (range X.B) K where
  c {x y} _ := X.wt w y / X.wt w x
  trans _ _ := by rw [mul_comm]; exact (div_mul_div_cancel _ _ _).symm
  htp _ := rfl

lemma wt_S {K : Type} [CommGroup K] (w : Fin N → K) {i : Fin N} {s : Bool} {x : range X.B}
    (h : (x : T) ∈ X.S i s) : X.wt w x = if s then w i else 1 :=
  by
  obtain ⟨x, hx⟩ := x
  obtain ⟨z, ⟨rfl, hz⟩, rfl⟩ := h
  rw [wt, X.inv_B]
  cases s <;> simp only [Sg, ite_true, ite_false, Bool.false_eq_true] at hz ⊢
  · exact ite_eq_right hz.not_gt
  · exact ite_eq_left hz

/--
**Extension of cocycles.** Given are a base point `a v` in each face, and paths `κ` in the faces
from the base points to the sides of the strips. The homomorphisms `φ v` and the values `w i` are
arbitrary. -/
theorem ext [LocallyPathConnectedSpace T] {K : Type} [CommGroup K] (a : ∀ v : X.Face, v.val)
    (κ : ∀ (v : X.Face) (i s) (h : X.m i s ∈ v.val), Path (a v) ⟨X.m i s, h⟩)
    (φ : ∀ v : X.Face, FundamentalGroup v.val (a v) →* K) (w : Fin N → K) :
    ∃ F : Coc T K,
      (∀ (v : X.Face) (γ : Path (a v) (a v)),
          F.c (γ.map continuous_subtypeVal) =
            φ v (.fromPath (Path.Homotopic.Quotient.mk γ))) ∧
        (∃ u : X.Face → K, ∀ v i s h, F.c ((κ v i s h).map continuous_subtypeVal) = u v) ∧
          ∀ i, F.c (X.cross i) = w i :=
  by
  classical
    -- paths to all points
  have h2 :
    ∀ (v : X.Face) (y : v.val),
      ∃ τ : Path (a v) y,
        ∀ i s (_ : (y : T) ∈ X.S i s) (hm : X.m i s ∈ v.val),
          ∃ q : Path (⟨X.m i s, hm⟩ : v.val) y,
            (∀ t, (q t : T) ∈ X.S i s) ∧ τ = (κ v i s hm).trans q :=
    fun v y => by
    by_cases h : ∃ i s, (y : T) ∈ X.S i s
    · obtain ⟨i, s, hy⟩ := h
      have hS := X.S_face hy y.property
      obtain ⟨q, hq⟩ :=
        X.S_join hS (x := ⟨X.m i s, hS (X.m_mem i s)⟩) (y := y) (X.m_mem i s) hy
      refine ⟨(κ v i s _).trans q, fun i' s' hy' hm => ?_⟩
      obtain ⟨rfl, rfl⟩ := X.S_uniq hy hy'
      exact ⟨q, hq, rfl⟩
    · have := isPathConnected_iff_pathConnectedSpace.1 v.pc
      exact ⟨PathConnectedSpace.somePath _ _, fun i s hy => absurd ⟨i, s, hy⟩ h⟩
  choose τ hτ using h2
  let c : ∀ v : X.Face, Coc v.val K := fun v =>
    .ofHom (φ v)
      (τ v)
        -- values on loops
  have h3 :
    ∀ (v : X.Face) (γ : Path (a v) (a v)),
      (c v).c γ = φ v (.fromPath (Path.Homotopic.Quotient.mk γ)) :=
    fun v γ =>
    by
    have e :
      ∀ α β : FundamentalGroup v.val (a v),
        φ v (.fromPath ((α.toPath.trans β.toPath))) = φ v α * φ v β :=
      fun α β => by rw [mul_comm, ← map_mul]; rfl
    change φ v (.fromPath (Path.Homotopic.Quotient.mk _)) = _
    have h4 :=
      e
        (.fromPath
          ((Path.Homotopic.Quotient.mk (τ v (a v))).trans (Path.Homotopic.Quotient.mk γ)))
        (.fromPath (Path.Homotopic.Quotient.mk (τ v (a v))).symm)
    have h5 :=
      e (.fromPath (Path.Homotopic.Quotient.mk (τ v (a v))))
        (.fromPath (Path.Homotopic.Quotient.mk γ))
    have h6 :=
      e (.fromPath (Path.Homotopic.Quotient.mk (τ v (a v))))
        (.fromPath (Path.Homotopic.Quotient.mk (τ v (a v))).symm)
    have h7 :
      φ v
          (.fromPath
            ((Path.Homotopic.Quotient.mk (τ v (a v))).trans
              (Path.Homotopic.Quotient.mk (τ v (a v))).symm)) =
        1 :=
      by rw [Path.Homotopic.Quotient.trans_symm]; exact map_one _
    change
      φ v
          (.fromPath
            (((Path.Homotopic.Quotient.mk (τ v (a v))).trans
                  (Path.Homotopic.Quotient.mk γ)).trans
              (Path.Homotopic.Quotient.mk (τ v (a v))).symm)) =
        _ at h4
    change
      φ v
          (.fromPath
            ((Path.Homotopic.Quotient.mk (τ v (a v))).trans
              (Path.Homotopic.Quotient.mk γ))) =
        _ at h5
    change
      φ v
          (.fromPath
            ((Path.Homotopic.Quotient.mk (τ v (a v))).trans
              (Path.Homotopic.Quotient.mk (τ v (a v))).symm)) =
        _ at h6
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, h4, h5, mul_right_comm, ← h6, h7, one_mul]
      -- values on the sides of the strips
  have h4 :
    ∀ v i s,
      X.S i s ⊆ v.val →
        ∀ (x y : v.val) (γ : Path x y), (∀ t, (γ t : T) ∈ X.S i s) → (c v).c γ = 1 :=
    fun v i s hS x y γ hγ =>
    by
    have hx : (x : T) ∈ X.S i s := by simpa using hγ 0
    have hy : (y : T) ∈ X.S i s := by simpa using hγ 1
    have hm := hS (X.m_mem i s)
    obtain ⟨q, hq, e⟩ := hτ v x i s hx hm
    obtain ⟨q', hq', e'⟩ := hτ v y i s hy hm
    have h5 : ((q.trans γ).trans q'.symm).Homotopic (.refl _) :=
      X.S_null hS _ fun t =>
        by
        have h6 : range ((q.trans γ).trans q'.symm) ⊆ Subtype.val ⁻¹' X.S i s :=
          by
          rw [Path.trans_range, Path.trans_range, Path.symm_range]
          exact
            union_subset (union_subset (range_subset_iff.2 hq) (range_subset_iff.2 hγ))
              (range_subset_iff.2 hq')
        exact h6 ⟨t, rfl⟩
    change φ v (.fromPath (Path.Homotopic.Quotient.mk _)) = 1
    rw [e, e', ← map_one (φ v)]
    congr 1
    refine congrArg FundamentalGroup.fromPath (a₂ := Path.Homotopic.Quotient.refl _) ?_
    have h7 := Path.Homotopic.Quotient.eq.2 h5
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_refl] at h7
    have h8 :
      (Path.Homotopic.Quotient.mk q).trans (Path.Homotopic.Quotient.mk γ) =
        Path.Homotopic.Quotient.mk q' :=
      by
      have := congrArg (fun p => p.trans (Path.Homotopic.Quotient.mk q')) h7
      simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] using this
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (κ v i s hm)), h8,
      Path.Homotopic.Quotient.trans_symm]
      -- gluing
  let U : Option X.Face → Set T := fun o => o.elim (range X.B) fun v => v.val
  let F : ∀ o, Coc (U o) K := fun o =>
    match o with
    | none => X.stripCoc w
    | some v => c v
  have hU : ∀ x, ∃ o, U o ∈ 𝓝 x := fun x =>
    by
    by_cases hx : x ∈ X.L
    · exact ⟨none, X.emb.isOpen_range.mem_nhds (image_subset_range _ _ hx)⟩
    · exact ⟨some (X.face hx), (X.face hx).isOpen.mem_nhds (X.mem_face hx)⟩
  have hvB :
    ∀ (v : X.Face) (x y : v.val) (x' y' : range X.B) (γ : Path x y) (γ' : Path x' y'),
      (∀ t, (γ t : T) = γ' t) → (c v).c γ = (X.stripCoc w).c γ' :=
    fun v x y x' y' γ γ' h =>
    by
    obtain ⟨i, s, h5⟩ :=
      X.stay (continuous_subtypeVal.comp γ.continuous)
        (fun t => by
          change (γ t : T) ∈ _
          rw [h t]
          exact (γ' t).property) fun t => v.sub (γ t).property
    have hx : (x' : T) ∈ X.S i s := by
      have := h5 0
      rwa [comp_apply, h 0, γ'.source] at this
    have hy : (y' : T) ∈ X.S i s := by
      have := h5 1
      rw [comp_apply, h 1, γ'.target] at this; exact this
    rw [h4 v i s (X.S_face (h5 0) (γ 0).property) x y γ h5]
    change 1 = X.wt w y' / X.wt w x'
    rw [X.wt_S w hx, X.wt_S w hy, div_self']
  obtain ⟨G, hG⟩ :=
    Coc.glue hU F fun o o' x y γ =>
      by
      rcases o with _ | v <;> rcases o' with _ | v'
      · rfl
      · exact (hvB v' _ _ _ _ _ _ fun t => rfl).symm
      · exact hvB v _ _ _ _ _ _ fun t => rfl
      · obtain rfl : v = v' := Face.uniq X x.property.1 x.property.2
        rfl
  refine
    ⟨G, fun v γ => (hG (some v) _ _ γ).trans (h3 v γ),
      ⟨fun v => φ v (.fromPath (Path.Homotopic.Quotient.mk (τ v (a v)))), fun v i s h =>
        (hG (some v) _ _ (κ v i s h)).trans ?_⟩,
      fun i => ?_⟩
  · obtain ⟨q, hq, e⟩ := hτ v ⟨X.m i s, h⟩ i s (X.m_mem i s) h
    have h5 := Path.Homotopic.Quotient.eq.2 (X.S_null (X.S_face (X.m_mem i s) h) q hq)
    change φ v (.fromPath (Path.Homotopic.Quotient.mk _)) = _
    rw [e, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, h5,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  · have hr : ∀ s, X.m i s ∈ range X.B := fun s => ⟨_, rfl⟩
    let γ : Path (⟨X.m i false, hr _⟩ : range X.B) ⟨X.m i true, hr _⟩ :=
      ⟨⟨fun t => ⟨X.cross i t, _, rfl⟩, (X.cross i).continuous.subtype_mk _⟩,
        Subtype.ext (X.cross i).source, Subtype.ext (X.cross i).target⟩
    refine (hG none _ _ γ).trans ?_
    change X.wt w _ / X.wt w _ = _
    rw [X.wt_S w (X.m_mem i true), X.wt_S w (X.m_mem i false)]
    simp

end Strips
end MLC.Sf
