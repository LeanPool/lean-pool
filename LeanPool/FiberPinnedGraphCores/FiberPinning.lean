/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Ported to Lean Pool's module layout, dependency pins, and source standards.
module

public import LeanPool.FiberPinnedGraphCores.Defs
public import LeanPool.FiberPinnedGraphCores.LowDegreeIndecomposable

/-!
# Fiber-pinned direct products

This module implements the fiber-pinning construction used in Theorem 1 of Le's research note.
Given any finite, connected, triangle-free simple graph `M` with `χ(M) ≥ 4` and any vertex
`w ∈ V(M)`, let `B₀(M, w)` be obtained from `K₃ × M` by adjoining a single vertex `z` adjacent
precisely to the fiber `K₃ × {w}`, and let `B` be a core of `B₀(M, w)`.

* `fiberPinnedGraph M w`: the graph `B₀(M, w)` on vertex set `Option (Fin 3 × V)`.
* `fiberPinned_connected`, `fiberPinned_triangleFree`, `fiberPinned_not_three_colorable`:
  `B₀(M, w)` is connected, triangle-free, and not 3-colourable (via Greenwell–Lovász
  product-colouring propagation along walks of `M`).
* `core_apex_mem`, `core_fiber_mem`, `core_indecomposable`: every core `B` of `B₀(M, w)` retains
  `z` and all three vertices of the pinned fiber `K₃ × {w}`, so `deg_B(z) = 3` and `B` is directly
  indecomposable by Lemma 3 (`indecomposable_of_core_deg_le_three`).
* `prod_K3_core_not_isCore`: the fiber-collapse endomorphism `F(i, b) = (i, e(c_i(b)))` on
  `K₃ × B` identifies `(0, (0, w))` with `(0, (1, w))`, so `K₃ × B` is not a core.
* `theorem_fiberPinned_counterexample`: the existential consequence of Theorem 1. The proof
  extracts a core to construct a counterexample pair with orders `3` and at most `3 |V(M)| + 1`.
-/

@[expose] public section

namespace OkrasaRzazewski1906

/-! ## The Fiber-Pinned Extension `B₀(M, w)` -/

/-- Adjacency relation of `B₀(M, w)`: `none` is the new apex vertex `z`, and `some (i, u)` is the
vertex `(i, u)` of `K₃ × M`. -/
def fiberPinnedAdj {V : Type*} (M : SimpleGraph V) (w : V) :
    Option (Fin 3 × V) → Option (Fin 3 × V) → Prop
  | some (i, u), some (j, v) => i ≠ j ∧ M.Adj u v
  | none, some (_, v) => v = w
  | some (_, u), none => u = w
  | none, none => False

/-- The simple graph `B₀(M, w)` obtained from `K₃ × M` by adjoining a vertex `z = none` adjacent
precisely to the fiber `K₃ × {w}`. -/
def fiberPinnedGraph {V : Type*} (M : SimpleGraph V) (w : V) :
    SimpleGraph (Option (Fin 3 × V)) where
  Adj := fiberPinnedAdj M w
  symm := ⟨fun p q h => by
    cases p with
    | none =>
        cases q with
        | none => exact h
        | some _ => exact h
    | some _ =>
        cases q with
        | none => exact h
        | some _ => exact ⟨h.1.symm, M.symm.symm _ _ h.2⟩⟩
  loopless := ⟨fun p h => by
    cases p with
    | none => exact h
    | some _ => exact h.1 rfl⟩

/-! ## Properties of `B₀(M, w)` -/

private lemma fiberPinned_walk_lift {V : Type*} {M : SimpleGraph V} {w : V} :
    ∀ {u v : V}, M.Walk u v →
      (∀ j : Fin 3, (fiberPinnedGraph M w).Reachable none (some (j, u))) →
      ∀ i : Fin 3, (fiberPinnedGraph M w).Reachable none (some (i, v))
  | _, _, .nil, hu, i => hu i
  | u, _, @SimpleGraph.Walk.cons _ _ _ x _ hadj p, hu, i => by
      have hx : ∀ j : Fin 3, (fiberPinnedGraph M w).Reachable none (some (j, x)) := by
        intro j
        have hstep : (fiberPinnedGraph M w).Adj (some (j + 1, u)) (some (j, x)) := by
          have hj : ∀ k : Fin 3, k + 1 ≠ k := by decide
          exact ⟨hj j, hadj⟩
        exact (hu (j + 1)).trans hstep.reachable
      exact fiberPinned_walk_lift p hx i

/-- `B₀(M, w)` is connected whenever `M` is connected. -/
theorem fiberPinned_connected {V : Type*} {M : SimpleGraph V} {w : V}
    (hConn : M.Connected) : (fiberPinnedGraph M w).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨none, fun p => ?_⟩
  cases p with
  | none => exact SimpleGraph.Reachable.refl none
  | some iu =>
      obtain ⟨walk⟩ := hConn w iu.2
      have hw : ∀ j : Fin 3, (fiberPinnedGraph M w).Reachable none (some (j, w)) :=
        fun j => SimpleGraph.Adj.reachable
          (show (fiberPinnedGraph M w).Adj none (some (j, w)) from rfl)
      exact fiberPinned_walk_lift walk hw iu.1

private theorem fin_three_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

/-- `B₀(M, w)` is triangle-free whenever `M` is triangle-free. -/
theorem fiberPinned_triangleFree {V : Type*} {M : SimpleGraph V} {w : V}
    (hTF : ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) →g M)) :
    ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) →g fiberPinnedGraph M w) := by
  rintro ⟨f⟩
  have h01 : (fiberPinnedGraph M w).Adj (f 0) (f 1) := f.map_rel (by decide)
  have h12 : (fiberPinnedGraph M w).Adj (f 1) (f 2) := f.map_rel (by decide)
  have h02 : (fiberPinnedGraph M w).Adj (f 0) (f 2) := f.map_rel (by decide)
  rcases h0 : f 0 with _ | ⟨i₀, u₀⟩ <;>
  rcases h1 : f 1 with _ | ⟨i₁, u₁⟩ <;>
  rcases h2 : f 2 with _ | ⟨i₂, u₂⟩
  · rw [h0, h1] at h01; exact h01
  · rw [h0, h1] at h01; exact h01
  · rw [h0, h2] at h02; exact h02
  · rw [h0, h1] at h01; rw [h0, h2] at h02; rw [h1, h2] at h12
    have hu1 : u₁ = w := h01
    have hu2 : u₂ = w := h02
    rw [hu1, hu2] at h12
    exact M.loopless.irrefl w h12.2
  · rw [h1, h2] at h12; exact h12
  · rw [h0, h1] at h01; rw [h1, h2] at h12; rw [h0, h2] at h02
    have hu0 : u₀ = w := h01
    have hu2 : u₂ = w := h12
    rw [hu0, hu2] at h02
    exact M.loopless.irrefl w h02.2
  · rw [h0, h2] at h02; rw [h1, h2] at h12; rw [h0, h1] at h01
    have hu0 : u₀ = w := h02
    have hu1 : u₁ = w := h12
    rw [hu0, hu1] at h01
    exact M.loopless.irrefl w h01.2
  · rw [h0, h1] at h01; rw [h1, h2] at h12; rw [h0, h2] at h02
    refine hTF ⟨{ toFun := fun k => match k with | 0 => u₀ | 1 => u₁ | 2 => u₂, map_rel' := ?_ }⟩
    intro a b hab
    rcases fin_three_cases a with rfl | rfl | rfl <;>
      rcases fin_three_cases b with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact h01.2
    · exact h02.2
    · exact M.symm.symm _ _ h01.2
    · exact (hab rfl).elim
    · exact h12.2
    · exact M.symm.symm _ _ h02.2
    · exact M.symm.symm _ _ h12.2
    · exact (hab rfl).elim

private lemma repeated_of_miss {V : Type*} {M : SimpleGraph V} {w : V}
    (f : fiberPinnedGraph M w →g (⊤ : SimpleGraph (Fin 3))) (u : V) (c : Fin 3)
    (hmiss : ∀ i : Fin 3, f (some (i, u)) ≠ c) :
    ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ f (some (i₁, u)) = f (some (i₂, u)) := by
  have hninj : ¬ Function.Injective (fun i : Fin 3 => f (some (i, u))) := by
    intro hinj
    obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.mp hinj) c
    exact hmiss i hi
  rw [Function.not_injective_iff] at hninj
  obtain ⟨i₁, i₂, heq, hne⟩ := hninj
  exact ⟨i₁, i₂, hne, heq⟩

private lemma miss_of_repeated_adj {V : Type*} {M : SimpleGraph V} {w : V}
    (f : fiberPinnedGraph M w →g (⊤ : SimpleGraph (Fin 3)))
    {u v : V} (huv : M.Adj u v) {i₁ i₂ : Fin 3} (hne : i₁ ≠ i₂)
    (heq : f (some (i₁, u)) = f (some (i₂, u))) :
    ∀ j : Fin 3, f (some (j, v)) ≠ f (some (i₁, u)) := by
  intro j
  by_cases hj1 : j = i₁
  · have hj2 : j ≠ i₂ := fun h => hne (hj1.symm.trans h)
    rw [heq]
    exact f.map_rel (show (fiberPinnedGraph M w).Adj (some (j, v)) (some (i₂, u))
      from ⟨hj2, M.symm.symm _ _ huv⟩)
  · exact f.map_rel (show (fiberPinnedGraph M w).Adj (some (j, v)) (some (i₁, u))
      from ⟨hj1, M.symm.symm _ _ huv⟩)

private lemma repeated_along_walk {V : Type*} {M : SimpleGraph V} {w : V}
    (f : fiberPinnedGraph M w →g (⊤ : SimpleGraph (Fin 3))) :
    ∀ {u v : V}, M.Walk u v →
      (∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ f (some (i₁, u)) = f (some (i₂, u))) →
      (∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ f (some (i₁, v)) = f (some (i₂, v)))
  | _, _, .nil, hu => hu
  | _, _, @SimpleGraph.Walk.cons _ _ _ x _ hadj p, ⟨_, _, hne, heq⟩ =>
      repeated_along_walk f p (repeated_of_miss f x _ (miss_of_repeated_adj f hadj hne heq))

/-- **Greenwell–Lovász fiber-colouring propagation:** if `M` is connected and not 3-colourable,
then `B₀(M, w)` is not 3-colourable. -/
theorem fiberPinned_not_three_colorable {V : Type*} {M : SimpleGraph V} {w : V}
    (hConn : M.Connected) (hNot3 : ¬ Nonempty (M →g (⊤ : SimpleGraph (Fin 3)))) :
    ¬ Nonempty (fiberPinnedGraph M w →g (⊤ : SimpleGraph (Fin 3))) := by
  rintro ⟨f⟩
  have hrep_w : ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ f (some (i₁, w)) = f (some (i₂, w)) :=
    repeated_of_miss f w (f none) fun i =>
      (f.map_rel (show (fiberPinnedGraph M w).Adj none (some (i, w)) from rfl)).symm
  have hall : ∀ u : V, ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ f (some (i₁, u)) = f (some (i₂, u)) := by
    intro u
    obtain ⟨walk⟩ := hConn w u
    exact repeated_along_walk f walk hrep_w
  choose I J hIJ hEq using hall
  refine hNot3 ⟨{ toFun := fun u => f (some (I u, u)), map_rel' := ?_ }⟩
  intro u v huv
  exact (miss_of_repeated_adj f huv (hIJ u) (hEq u) (I v)).symm

/-! ## Properties of the Core `B` of `B₀(M, w)` -/

/-- Corestriction `e : B₀(M, w) →g B` of an endomorphism `φ` onto its induced image `B`. -/
def coreMap {V : Type*} {M : SimpleGraph V} {w : V}
    (φ : fiberPinnedGraph M w →g fiberPinnedGraph M w) :
    fiberPinnedGraph M w →g (fiberPinnedGraph M w).induce (Set.range φ) where
  toFun v := ⟨φ v, v, rfl⟩
  map_rel' hab := φ.map_rel hab

/-- The induced image `B` of any endomorphism of `B₀(M, w)` is connected. -/
theorem core_connected {V : Type*} {M : SimpleGraph V} {w : V}
    (hConn : M.Connected) (φ : fiberPinnedGraph M w →g fiberPinnedGraph M w) :
    ((fiberPinnedGraph M w).induce (Set.range φ)).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v => ?_, ⟨coreMap φ none⟩⟩
  obtain ⟨_, x, rfl⟩ := u
  obtain ⟨_, y, rfl⟩ := v
  exact (fiberPinned_connected hConn x y).map (coreMap φ)

/-- `K₃` and `B` are homomorphically incomparable. -/
theorem core_incomparable {V : Type*} {M : SimpleGraph V} {w : V}
    (hConn : M.Connected)
    (hTF : ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) →g M))
    (hNot3 : ¬ Nonempty (M →g (⊤ : SimpleGraph (Fin 3))))
    (φ : fiberPinnedGraph M w →g fiberPinnedGraph M w) :
    Incomparable (⊤ : SimpleGraph (Fin 3)) ((fiberPinnedGraph M w).induce (Set.range φ)) := by
  constructor
  · rintro ⟨g⟩
    exact fiberPinned_triangleFree hTF
      ⟨{ toFun := fun k => (g k).val, map_rel' := fun hab => g.map_rel hab }⟩
  · rintro ⟨g⟩
    exact fiberPinned_not_three_colorable hConn hNot3 ⟨g.comp (coreMap φ)⟩

/-- `B` is not 2-colourable (as it is not even 3-colourable). -/
theorem core_not_two_colorable {V : Type*} {M : SimpleGraph V} {w : V}
    (hConn : M.Connected) (hNot3 : ¬ Nonempty (M →g (⊤ : SimpleGraph (Fin 3))))
    (φ : fiberPinnedGraph M w →g fiberPinnedGraph M w) :
    ¬ Nonempty (((fiberPinnedGraph M w).induce (Set.range φ)) →g (⊤ : SimpleGraph (Fin 2))) := by
  rintro ⟨g⟩
  let emb : (⊤ : SimpleGraph (Fin 2)) →g (⊤ : SimpleGraph (Fin 3)) :=
    { toFun := Fin.castLE (show 2 ≤ 3 by decide)
      map_rel' := fun hab h => hab (Fin.castLE_injective _ h) }
  exact fiberPinned_not_three_colorable hConn hNot3 ⟨(emb.comp g).comp (coreMap φ)⟩

/-- Persistence of the apex vertex: `z = none` must lie in the image of every endomorphism of
`B₀(M, w)`. -/
theorem core_apex_mem {V : Type*} {M : SimpleGraph V} {w : V}
    (hConn : M.Connected) (hNot3 : ¬ Nonempty (M →g (⊤ : SimpleGraph (Fin 3))))
    (φ : fiberPinnedGraph M w →g fiberPinnedGraph M w) :
    (none : Option (Fin 3 × V)) ∈ Set.range φ := by
  by_contra hnone
  refine fiberPinned_not_three_colorable (w := w) hConn hNot3 ⟨{
    toFun := fun p => match φ p with
      | some (j, _) => j
      | none => 0
    map_rel' := ?_ }⟩
  intro p q hpq
  have hadj := φ.map_rel hpq
  cases hp : φ p with
  | none => exact (hnone ⟨p, hp⟩).elim
  | some iu =>
      cases hq : φ q with
      | none => exact (hnone ⟨q, hq⟩).elim
      | some jv =>
          rw [hp, hq] at hadj
          exact hadj.1

/-- Persistence of the pinned fiber: all three vertices `(j₀, w)` lie in the image of every
endomorphism of `B₀(M, w)`. -/
theorem core_fiber_mem {V : Type*} {M : SimpleGraph V} {w : V}
    (hConn : M.Connected) (hNot3 : ¬ Nonempty (M →g (⊤ : SimpleGraph (Fin 3))))
    (φ : fiberPinnedGraph M w →g fiberPinnedGraph M w) (j₀ : Fin 3) :
    (some (j₀, w) : Option (Fin 3 × V)) ∈ Set.range φ := by
  by_contra hmiss
  let col : (fiberPinnedGraph M w).induce (Set.range φ) →g (⊤ : SimpleGraph (Fin 3)) :=
    { toFun := fun b => match b.val with
        | some (j, _) => j
        | none => j₀
      map_rel' := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
        cases a with
        | none =>
            cases b with
            | none => exact hab.elim
            | some jv =>
                rcases jv with ⟨j, v⟩
                have hv : v = w := hab
                change j₀ ≠ j
                intro hj
                rw [hv, ← hj] at hb
                exact hmiss hb
        | some iu =>
            cases b with
            | none =>
                rcases iu with ⟨i, u⟩
                have hu : u = w := hab
                change i ≠ j₀
                intro hj
                rw [hu, hj] at ha
                exact hmiss ha
            | some jv => exact hab.1 }
  exact fiberPinned_not_three_colorable hConn hNot3 ⟨col.comp (coreMap φ)⟩

/-- In the core `B`, the apex vertex `z = none` has degree at most `3` (its neighbors lie in the
3-vertex pinned fiber `K₃ × {w}`). -/
theorem core_apex_deg_le_three {V : Type} [Finite V] {M : SimpleGraph V} {w : V}
    (hConn : M.Connected) (hNot3 : ¬ Nonempty (M →g (⊤ : SimpleGraph (Fin 3))))
    (φ : fiberPinnedGraph M w →g fiberPinnedGraph M w) :
    (((fiberPinnedGraph M w).induce (Set.range φ)).neighborSet
      ⟨none, core_apex_mem hConn hNot3 φ⟩).ncard ≤ 3 := by
  let v₀ : ↥(Set.range φ) := ⟨some (0, w), core_fiber_mem hConn hNot3 φ 0⟩
  let v₁ : ↥(Set.range φ) := ⟨some (1, w), core_fiber_mem hConn hNot3 φ 1⟩
  let v₂ : ↥(Set.range φ) := ⟨some (2, w), core_fiber_mem hConn hNot3 φ 2⟩
  have hsub : ((fiberPinnedGraph M w).induce (Set.range φ)).neighborSet
      ⟨none, core_apex_mem hConn hNot3 φ⟩ ⊆ ({v₀, v₁, v₂} : Set ↥(Set.range φ)) := by
    rintro ⟨b, hb⟩ hadj
    cases b with
    | none => exact hadj.elim
    | some jv =>
        rcases jv with ⟨j, v⟩
        have hv : v = w := hadj
        subst hv
        rcases fin_three_cases j with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
  calc
    (((fiberPinnedGraph M w).induce (Set.range φ)).neighborSet
      ⟨none, core_apex_mem hConn hNot3 φ⟩).ncard
      ≤ ({v₀, v₁, v₂} : Set ↥(Set.range φ)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ ({v₁, v₂} : Set ↥(Set.range φ)).ncard + 1 := Set.ncard_insert_le v₀ _
    _ ≤ (({v₂} : Set ↥(Set.range φ)).ncard + 1) + 1 :=
      Nat.add_le_add_right (Set.ncard_insert_le v₁ _) 1
    _ = 3 := by rw [Set.ncard_singleton]

/-- Every core `B` of `B₀(M, w)` is directly indecomposable (by Lemma 3). -/
theorem core_indecomposable {V : Type} [Finite V] {M : SimpleGraph V} {w : V}
    (hConn : M.Connected) (hNot3 : ¬ Nonempty (M →g (⊤ : SimpleGraph (Fin 3))))
    (φ : fiberPinnedGraph M w →g fiberPinnedGraph M w)
    (hCore : IsCore ((fiberPinnedGraph M w).induce (Set.range φ))) :
    Indecomposable ((fiberPinnedGraph M w).induce (Set.range φ)) :=
  indecomposable_of_core_deg_le_three _
    (core_connected hConn φ)
    (core_not_two_colorable hConn hNot3 φ)
    hCore
    ⟨none, core_apex_mem hConn hNot3 φ⟩
    (core_apex_deg_le_three hConn hNot3 φ)

/-! ## Fiber-Collapse Endomorphism and Failure of Corehood for `K₃ × B` -/

/-- The fiber-collapse map `c_i : B₀(M, w) → B₀(M, w)` sending `(j, u) ↦ (i, u)` and fixing `z`. -/
def fiberCollapse {V : Type*} (i : Fin 3) : Option (Fin 3 × V) → Option (Fin 3 × V)
  | some (_, u) => some (i, u)
  | none => none

private lemma fiberCollapse_adj {V : Type*} {M : SimpleGraph V} {w : V}
    {i i' : Fin 3} (hii' : i ≠ i') :
    ∀ p q : Option (Fin 3 × V),
      (fiberPinnedGraph M w).Adj p q →
      (fiberPinnedGraph M w).Adj (fiberCollapse i p) (fiberCollapse i' q)
  | some (_, _), some (_, _), ⟨_, huv⟩ => ⟨hii', huv⟩
  | none, some (_, _), h => h
  | some (_, _), none, h => h
  | none, none, h => h

/-- The direct product `K₃ × B` is not a core: `F(i, b) = (i, e(c_i(b)))` is an endomorphism
identifying `(0, (0, w))` with `(0, (1, w))`. -/
theorem prod_K3_core_not_isCore {V : Type*} {M : SimpleGraph V} {w : V}
    (hConn : M.Connected) (hNot3 : ¬ Nonempty (M →g (⊤ : SimpleGraph (Fin 3))))
    (φ : fiberPinnedGraph M w →g fiberPinnedGraph M w) :
    ¬ IsCore (directProd (⊤ : SimpleGraph (Fin 3))
      ((fiberPinnedGraph M w).induce (Set.range φ))) := by
  intro hCore
  let B := (fiberPinnedGraph M w).induce (Set.range φ)
  let F : directProd (⊤ : SimpleGraph (Fin 3)) B →g directProd (⊤ : SimpleGraph (Fin 3)) B :=
    { toFun := fun x => (x.1, coreMap φ (fiberCollapse x.1 x.2.val))
      map_rel' := fun {x y} hxy =>
        ⟨hxy.1, (coreMap φ).map_rel (fiberCollapse_adj hxy.1 x.2.val y.2.val hxy.2)⟩ }
  let b₀ : ↥(Set.range φ) := ⟨some (0, w), core_fiber_mem hConn hNot3 φ 0⟩
  let b₁ : ↥(Set.range φ) := ⟨some (1, w), core_fiber_mem hConn hNot3 φ 1⟩
  have hFeq : F ((0 : Fin 3), b₀) = F ((0 : Fin 3), b₁) := rfl
  have hEq : ((0 : Fin 3), b₀) = ((0 : Fin 3), b₁) := (hCore F).1 hFeq
  have h01 : (0 : Fin 3) = 1 :=
    congrArg Prod.fst (Option.some.inj (congrArg Subtype.val (congrArg Prod.snd hEq)))
  exact (by decide : (0 : Fin 3) ≠ 1) h01

/-! ## Existence of counterexamples -/

/-- Existential consequence of Le's Theorem 1. From a finite connected triangle-free simple
graph `M` with `χ(M) ≥ 4` and a chosen vertex `w`, there exist finite connected directly
indecomposable, homomorphically incomparable cores of orders `3` and at most `3 |V(M)| + 1`
whose direct product fails to be a core. The proof obtains the second factor by extracting
a core of `fiberPinnedGraph M w`. -/
theorem theorem_fiberPinned_counterexample {V : Type} [Finite V]
    (M : SimpleGraph V) (w : V)
    (hConn : M.Connected)
    (hTF : ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) →g M))
    (hNot3 : ¬ Nonempty (M →g (⊤ : SimpleGraph (Fin 3)))) :
    ∃ (W : Type) (_ : Finite W) (B : SimpleGraph W),
      Nat.card W ≤ 3 * Nat.card V + 1 ∧
      (⊤ : SimpleGraph (Fin 3)).Connected ∧ B.Connected ∧
      IsCore (⊤ : SimpleGraph (Fin 3)) ∧ IsCore B ∧
      Indecomposable (⊤ : SimpleGraph (Fin 3)) ∧ Indecomposable B ∧
      Incomparable (⊤ : SimpleGraph (Fin 3)) B ∧
      ¬ IsCore (directProd (⊤ : SimpleGraph (Fin 3)) B) := by
  obtain ⟨φ, hCore⟩ := exists_core (fiberPinnedGraph M w)
  have : Fintype V := Fintype.ofFinite V
  have hCard : Nat.card ↥(Set.range φ) ≤ 3 * Nat.card V + 1 := by
    calc
      Nat.card ↥(Set.range φ)
        = (Set.range φ).ncard := (Set.ncard_def _).symm
      _ ≤ (Set.univ : Set (Option (Fin 3 × V))).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = Nat.card (Option (Fin 3 × V)) := Set.ncard_univ _
      _ = 3 * Nat.card V + 1 := by
          simp [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod]
  exact ⟨↥(Set.range φ), inferInstance, (fiberPinnedGraph M w).induce (Set.range φ),
    hCard,
    K3_connected, core_connected hConn φ,
    K3_isCore, hCore,
    K3_indecomposable, core_indecomposable hConn hNot3 φ hCore,
    core_incomparable hConn hTF hNot3 φ,
    prod_K3_core_not_isCore hConn hNot3 φ⟩

end OkrasaRzazewski1906

end
