/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Topology.UnitInterval
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Push

/-! ## 1. Rectangles in a surface with islands -/

@[expose] public section

open Set Filter Topology Function

noncomputable section
namespace MLC.SCov

variable {X : Type} [TopologicalSpace X] {Isl : Type}

/--
Islands in a surface: disjoint closed sets `isle I`, the closures of the open sets `intr I`, in an
open part `W`.
-/
structure Arch (X : Type) [TopologicalSpace X] (Isl : Type) where
  /-- The closed set underlying each island. -/
  isle : Isl → Set X
  /-- The open subset dense in each closed island. -/
  intr : Isl → Set X
  /-- The ambient open part of the surface containing the islands. -/
  W : Set X
  fin : Finite Isl
  closed : ∀ I, IsClosed (isle I)
  io : ∀ I, IsOpen (intr I)
  disj : ∀ I J x, x ∈ isle I → x ∈ isle J → I = J
  sub : ∀ I, intr I ⊆ isle I
  dense : ∀ I, isle I ⊆ closure (intr I)

/--
The surface with the islands of `T` filled, the interiors of the others removed. `S ∅` is `Σ°`.
-/
def Arch.S (A : Arch X Isl) (T : Set Isl) : Set X :=
  A.W \ ⋃ I ∈ Tᶜ, A.intr I

/--
`Φ` is an embedded rectangle in `S` with vertical sides `a`, `b`, open base `bas` and open roof
`rof`.
-/
structure Rct (S bas rof : Set X) (a b : unitInterval → X)
    (Φ : unitInterval × unitInterval → X) : Prop where
  cont : Continuous Φ
  inj : Injective Φ
  sub : ∀ z, Φ z ∈ S
  left : ∀ y, Φ (0, y) = a y
  right : ∀ y, Φ (1, y) = b y
  base : (fun s => Φ (s, 0)) '' Ioo 0 1 = bas
  roof : (fun s => Φ (s, 1)) '' Ioo 0 1 = rof
  opn : IsOpen (Φ '' (Ioo 0 1 ×ˢ Ioo 0 1))
  rel : ∃ O, IsOpen O ∧ Φ '' (Ioo 0 1 ×ˢ univ) = O ∩ S

/-- the sides -/
def sid (a b : unitInterval → X) : Set X := range a ∪ range b

/-- the open rectangle -/
def Op (Φ : unitInterval × unitInterval → X) : Set X := Φ '' (Ioo 0 1 ×ˢ Ioo 0 1)

/-- the rectangle without its vertical sides -/
def Hf (Φ : unitInterval × unitInterval → X) : Set X := Φ '' (Ioo 0 1 ×ˢ univ)

lemma unit_cases (s : unitInterval) : s = 0 ∨ s = 1 ∨ s ∈ Ioo (0 : unitInterval) 1 := by
  rcases eq_or_ne s 0 with h | h
  · exact .inl h
  rcases eq_or_ne s 1 with h' | h'
  · exact .inr (.inl h')
  · exact .inr (.inr ⟨unitInterval.pos_iff_ne_zero.2 h, unitInterval.lt_one_iff_ne_one.2 h'⟩)

namespace Rct
variable {S bas rof : Set X} {a b : unitInterval → X} {Φ : unitInterval × unitInterval → X}
  (P : Rct S bas rof a b Φ)
include P

lemma mem_cases {x : X} (hx : x ∈ range Φ) : x ∈ sid a b ∨ x ∈ Hf Φ := by
  obtain ⟨⟨s, y⟩, rfl⟩ := hx
  rcases unit_cases s with rfl | rfl | h
  · exact .inl (.inl ⟨y, (P.left y).symm⟩)
  · exact .inl (.inr ⟨y, (P.right y).symm⟩)
  · exact .inr ⟨(s, y), ⟨h, mem_univ _⟩, rfl⟩

lemma hf_cases {x : X} (hx : x ∈ Hf Φ) : x ∈ bas ∨ x ∈ rof ∨ x ∈ Op Φ := by
  obtain ⟨⟨s, y⟩, ⟨h, -⟩, rfl⟩ := hx
  rcases unit_cases y with rfl | rfl | h'
  · exact .inl (P.base ▸ ⟨s, h, rfl⟩)
  · exact .inr (.inl (P.roof ▸ ⟨s, h, rfl⟩))
  · exact .inr (.inr ⟨(s, y), ⟨h, h'⟩, rfl⟩)

lemma bas_hf : bas ⊆ Hf Φ := by
  rw [← P.base]; rintro _ ⟨s, h, rfl⟩
  exact ⟨(s, 0), ⟨h, mem_univ _⟩, rfl⟩
lemma rof_hf : rof ⊆ Hf Φ := by
  rw [← P.roof]; rintro _ ⟨s, h, rfl⟩
  exact ⟨(s, 1), ⟨h, mem_univ _⟩, rfl⟩
omit P [TopologicalSpace X] in
lemma op_hf : Op Φ ⊆ Hf Φ := image_mono (prod_mono subset_rfl (subset_univ _))
omit P [TopologicalSpace X] in
lemma hf_range : Hf Φ ⊆ range Φ := image_subset_range _ _

lemma closed [T2Space X] : IsClosed (range Φ) := (isCompact_range P.cont).isClosed

/--
A connected set that avoids the sides, the base and the roof, and meets the open rectangle, lies
in it.
-/
lemma stay [T2Space X] {C : Set X} (hC : IsPreconnected C)
    (h1 : ∀ x ∈ C, x ∉ sid a b ∧ x ∉ bas ∧ x ∉ rof) (h2 : (C ∩ Op Φ).Nonempty) : C ⊆ Op Φ :=
  by
  classical
  refine hC.subset_left_of_subset_union P.opn P.closed.isOpen_compl ?_ (fun x hx => ?_) h2
  · exact disjoint_left.2 fun x hx hx' => hx' (hf_range (op_hf hx))
  · by_contra hcon
    have h3 : x ∈ range Φ := by by_contra h; exact hcon (.inr h)
    rcases P.mem_cases h3 with h | h
    · exact (h1 x hx).1 h
    · rcases P.hf_cases h with h | h | h
      · exact (h1 x hx).2.1 h
      · exact (h1 x hx).2.2 h
      · exact hcon (.inl h)

/--
A connected subset of the surface that avoids the sides and meets the rectangle lies in it.
-/
lemma stay' [T2Space X] {C : Set X} (hC : IsPreconnected C) (hS : C ⊆ S)
    (h1 : ∀ x ∈ C, x ∉ sid a b) (h2 : (C ∩ Hf Φ).Nonempty) : C ⊆ Hf Φ :=
  by
  classical
  obtain ⟨O, hO, h3⟩ := P.rel
  have h3 : Hf Φ = O ∩ S := h3
  have h4 :=
    isPreconnected_iff_subset_of_disjoint.1 hC O (range Φ)ᶜ hO P.closed.isOpen_compl
      (fun x hx => by
        by_cases h : x ∈ range Φ
        · rcases P.mem_cases h with h | h
          · exact absurd h (h1 x hx)
          · rw [h3] at h; exact .inl h.1
        · exact .inr h)
      (eq_empty_of_forall_notMem fun x hx => hx.2.2 (hf_range (h3 ▸ ⟨hx.2.1, hS hx.1⟩)))
  rcases h4 with h | h
  · exact fun x hx => h3 ▸ ⟨h hx, hS hx⟩
  · obtain ⟨x, hx, hx'⟩ := h2; exact absurd (hf_range hx') (h hx)

/-- Near a point of the rectangle the surface is the rectangle. -/
lemma enter {γ : ℝ → X} {D : Set ℝ} {y₀ : ℝ} (hγ : ContinuousWithinAt γ D y₀)
    (h0 : γ y₀ ∈ Hf Φ) (hS : ∀ᶠ y in 𝓝[D] y₀, γ y ∈ S) : ∀ᶠ y in 𝓝[D] y₀, γ y ∈ Hf Φ :=
  by
  obtain ⟨O, hO, h3⟩ := P.rel
  have h3 : Hf Φ = O ∩ S := h3
  rw [h3] at h0 ⊢
  filter_upwards [hS, hγ (hO.mem_nhds h0.1)] with y h1 h2 using ⟨h2, h1⟩

end Rct

namespace Arch
variable (A : Arch X Isl)

lemma mem_S {T : Set Isl} {x : X} : x ∈ A.S T ↔ x ∈ A.W ∧ ∀ I ∉ T, x ∉ A.intr I := by simp [S]

lemma S_mono {T T' : Set Isl} (h : T ⊆ T') : A.S T ⊆ A.S T' := fun x hx => by
  rw [mem_S] at hx ⊢; exact ⟨hx.1, fun I hI => hx.2 I fun h' => hI (h h')⟩

lemma free_S {T : Set Isl} {x : X} (hx : x ∈ A.W) (h : ∀ I, x ∉ A.isle I) : x ∈ A.S T :=
  A.mem_S.2 ⟨hx, fun I _ h' => h I (A.sub I h')⟩

/-- An open rectangle in `S T` meets no island outside `T`. -/
lemma op_isle {T : Set Isl} {bas rof : Set X} {a b : unitInterval → X}
    {Φ : unitInterval × unitInterval → X} (P : Rct (A.S T) bas rof a b Φ) {x : X}
    (hx : x ∈ Op Φ) {I : Isl} (hI : x ∈ A.isle I) : I ∈ T :=
  by
  classical
  by_contra h
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (A.dense I hI) _ P.opn hx
  obtain ⟨z, -, rfl⟩ := hy
  exact (A.mem_S.1 (P.sub z)).2 I h hy'

/-- Near a point of `isle I` there are no other islands. -/
lemma near {I : Isl} {x : X} (hx : x ∈ A.isle I) : ∀ᶠ y in 𝓝 x, ∀ J, y ∈ A.isle J → J = I :=
  by
  classical
  have := A.fin
  refine (eventually_all.2 fun J => ?_)
  by_cases h : J = I
  · exact .of_forall fun _ _ => h
  · filter_upwards [(A.closed J).isOpen_compl.mem_nhds fun h' =>
        h (A.disj _ _ _ h' hx)] with
      y hy h' using absurd h' hy

end Arch

/-! ## 2. Paths through islands -/

/--
A path `γ` with vertices `v` (the islands it meets) and `M` non-trivial segments, over `(c n, d
n)`, all of which end at islands.
-/
structure Wk (A : Arch X Isl) (v : ℕ → Option Isl) (M : ℕ) (γ : ℝ → X) (c d : ℕ → ℝ) :
    Prop where
  pos : 0 < M
  lt : ∀ n < M, c n < d n
  le : ∀ n, n + 1 < M → d n ≤ c (n + 1)
  mem_c : ∀ n < M, ∃ J, v n = some J ∧ γ (c n) ∈ A.isle J
  mem_d : ∀ n < M, ∃ J, v (n + 1) = some J ∧ γ (d n) ∈ A.isle J
  free : ∀ n < M, ∀ y ∈ Ioo (c n) (d n), ∀ J, γ y ∉ A.isle J
  pass :
    ∀ n, n + 1 < M → ∀ y ∈ Icc (d n) (c (n + 1)), ∀ J, γ y ∈ A.isle J → v (n + 1) = some J
  cont : ContinuousOn γ (Icc (c 0) (d (M - 1)))
  mem_W : ∀ y ∈ Icc (c 0) (d (M - 1)), γ y ∈ A.W
  noret : ∀ y ∈ Ioo (c 0) (d (M - 1)), ∀ J, γ y ∈ A.isle J → v 0 ≠ some J

namespace Wk
variable {A : Arch X Isl} {v : ℕ → Option Isl} {M : ℕ} {γ : ℝ → X} {c d : ℕ → ℝ}
  (w : Wk A v M γ c d)
include w

lemma d_mono {n n' : ℕ} (h : n ≤ n') (h' : n' < M) : d n ≤ d n' := by
  induction n', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (ih (by omega)).trans ((w.le m h').trans (w.lt _ h').le)

lemma c_mono {n n' : ℕ} (h : n ≤ n') (h' : n' < M) : c n ≤ c n' := by
  induction n', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (ih (by omega)).trans ((w.lt m (by omega)).le.trans (w.le m h'))

lemma c_last {n : ℕ} (h : n < M) : c 0 ≤ c n ∧ d n ≤ d (M - 1) :=
  ⟨w.c_mono (Nat.zero_le _) h, w.d_mono (by omega) (by omega)⟩

lemma c0_lt : c 0 < d (M - 1) :=
  (w.lt 0 w.pos).trans_le (w.d_mono (Nat.zero_le _) (by have := w.pos; omega))

/-- When the path is in an island, this is one of its vertices, at the corresponding time.
-/
lemma visit {y : ℝ} (hy : y ∈ Icc (c 0) (d (M - 1))) {J : Isl} (hJ : γ y ∈ A.isle J) :
    ∃ n ≤ M,
      v n = some J ∧ (n = 0 → y = c 0) ∧ (0 < n → d (n - 1) ≤ y) ∧ (n < M → y ≤ c n) :=
  by
  -- the last segment that starts before `y`
  have hex : ∃ n, n < M ∧ y ≤ d n := ⟨M - 1, by have := w.pos; omega, hy.2⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  set n := Nat.find hex
  have hmin : ∀ m < n, ¬(m < M ∧ y ≤ d m) := fun m hm => Nat.find_min hex hm
  rcases le_or_gt y (c n) with h3 | h3
  · -- before the `n`-th segment
    obtain ⟨J', hJ', h4⟩ := w.mem_c n h1
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have h5 : y = c 0 := le_antisymm (h0 ▸ h3) hy.1
      refine ⟨n, h1.le, ?_, fun _ => h5, fun h => absurd h (by omega), fun _ => h3⟩
      rw [hJ']; congr 1; refine A.disj _ _ _ h4 ?_; rw [h0, ← h5]; exact hJ
    · have h5 : d (n - 1) < y := by
        have := hmin (n - 1) (by omega); push Not at this
        exact this (by omega)
      have e : n - 1 + 1 = n := by omega
      refine ⟨n, h1.le, ?_, fun h => absurd h (by omega), fun _ => h5.le, fun _ => h3⟩
      have := w.pass (n - 1) (by omega) y ⟨h5.le, by rw [e]; exact h3⟩ J hJ
      rwa [e] at this
  · rcases h2.lt_or_eq with h4 | h4
    · exact absurd hJ (w.free n h1 y ⟨h3, h4⟩ J)
    · obtain ⟨J', hJ', h5⟩ := w.mem_d n h1
      refine
        ⟨n + 1, h1, ?_, fun h => absurd h (by omega), fun _ => by simp [h4], fun h =>
          h4 ▸ w.le n h⟩
      rw [hJ']; congr 1; exact A.disj _ _ _ h5 (h4 ▸ hJ)

/-- Two visits in time order have ordered indices. -/
lemma visit_lt {y y' : ℝ} (hyy : y ≤ y') {n n' : ℕ} (hn : n ≤ M) (hne : v n ≠ v n')
    (h1 : 0 < n → d (n - 1) ≤ y) (h2 : n' < M → y' ≤ c n') : n < n' :=
  by
  by_contra hcon
  have h3 : n' < n := lt_of_le_of_ne (by omega) fun h => hne (h ▸ rfl)
  have h4 := w.d_mono (n := n') (n' := n - 1) (by omega) (by omega)
  have h5 := h1 (by omega)
  have h6 := h2 (by omega)
  have h7 := w.lt n' (by omega)
  linarith

/-- the points where the path meets its `n`-th vertex, `n ≥ 1` -/
lemma at_d {n : ℕ} (h0 : 0 < n) (h : n ≤ M) : ∃ J, v n = some J ∧ γ (d (n - 1)) ∈ A.isle J := by
  obtain ⟨J, h1, h2⟩ := w.mem_d (n - 1) (by omega)
  exact ⟨J, by rwa [Nat.sub_add_cancel h0] at h1, h2⟩

lemma sub_last {n : ℕ} (h : n < M) : Icc (c n) (d n) ⊆ Icc (c 0) (d (M - 1)) :=
  Icc_subset_Icc (w.c_last h).1 (w.c_last h).2

/-- just after a time in the start island, which it does not meet later, the path is in `Σ°`
-/
lemma after {T : ℝ} (hT : T ∈ Ico (c 0) (d (M - 1))) {R : Isl} (hR : γ T ∈ A.isle R)
    (h : ∀ y ∈ Ioo T (d (M - 1)), γ y ∉ A.isle R) :
    ∀ᶠ y in 𝓝[>] T, y ∈ Ioo T (d (M - 1)) ∧ ∀ J, γ y ∉ A.isle J :=
  by
  have h1 : Ioo T (d (M - 1)) ∈ 𝓝[>] T := Ioo_mem_nhdsGT hT.2
  have h2 : Tendsto γ (𝓝[>] T) (𝓝 (γ T)) :=
    by
    have :=
      (w.cont T ⟨hT.1, hT.2.le⟩).mono (s := Ioo T (d (M - 1))) fun y hy =>
        ⟨hT.1.trans hy.1.le, hy.2.le⟩
    rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hT.2] at this
  filter_upwards [h1, h2 (A.near hR)] with y h3 h4
  exact ⟨h3, fun J hJ => h y h3 (h4 J hJ ▸ hJ)⟩

end Wk

end MLC.SCov
