/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimC

/-! ## 17. A covering of the plane with islands over thin disks

`Geo` collects what is used of `G : Σ → ℂ`, the annular covers `P i` and the thin disks; it is
constructed from `Frame`, `Strips` and `Fine` below.
-/

@[expose] public section

open Set Filter Topology Function
open scoped Finset

noncomputable section
namespace MLC.SCov
open Funnel (S isOpen_S S_mono)

/--
A covering `G : X → ℂ \ CV`, thin disks around the `K i`, with annular covers `P i`, and the
components `ile I` of the preimages of the disks `W i`.
-/
structure Geo (ι X Isl : Type) [TopologicalSpace X] where
  finι : Finite ι
  fin : Finite Isl
  /-- The map from the covering surface into the plane. -/
  G : X → ℂ
  /-- The target domain before excluding critical values. -/
  U : Set ℂ
  /-- The compact sets surrounded by the thin disks. -/
  K : ι → Set ℂ
  /-- The heights of the annular covers of the compact sets. -/
  h : ι → ℝ
  /-- The projection maps of the annular covers. -/
  P : ι → ℂ → ℂ
  /-- The set of critical values omitted in the covering construction. -/
  CV : Set ℂ
  /-- The thin disks around the indexed compact sets. -/
  W : ι → Set ℂ
  /-- The height used to cut off the thin disks. -/
  t : ℝ
  /-- The reference upper height for the annular collar geometry. -/
  t₀ : ℝ
  /-- The index of the target disk lying under each island. -/
  own : Isl → ι
  /-- The component of the lifted disk corresponding to each island. -/
  ile : Isl → Set X
  /-- The covering degree assigned to each island. -/
  dg : Isl → ℕ
  cov : IsCoveringMapOn G CVᶜ
  off : ∀ x, G x ∉ CV
  CV_sub : CV ⊆ ⋃ i, K i
  hU : IsOpen U
  P_cov : ∀ i, ∃ hm : MapsTo (P i) (S (h i)) (U \ ⋃ j, K j), IsCoveringMap hm.restrict
  P_int : ∀ i, ∀ z ∈ S (h i), ∀ m : ℤ, P i (z + m) = P i z
  P_open : ∀ i, ∀ O ⊆ S (h i), IsOpen O → IsOpen (P i '' O)
  collar : ∀ i, Funnel.Collar (K i) (P i) (h i / 2)
  t_pos : 0 < t
  t_lt : 3 * t < t₀
  t₀_lt : ∀ i, t₀ < h i / 2
  W_open : ∀ i, IsOpen (W i)
  W_disj : ∀ i j u, u ∈ W i → u ∈ W j → i = j
  sub : ∀ i, Funnel.D (K i) (P i) t₀ ⊆ W i ∩ U
  W_U : ∀ i, W i ⊆ U
  dich :
    ∀ i j,
      ∀ z ∈ S (h i),
        P i z ∈ Funnel.D (K j) (P j) (2 * t) → (j = i ∧ z.im < 2 * t) ∨ t₀ ≤ z.im
  ile_at : ∀ i x, G x ∈ W i → ∃ I, own I = i ∧ x ∈ ile I
  ile_W : ∀ I x, x ∈ ile I → G x ∈ W (own I)
  ile_open : ∀ I, IsOpen (ile I)
  ile_disj : ∀ I J x, x ∈ ile I → x ∈ ile J → I = J
  ile_conn : ∀ I, IsPathConnected (ile I)
  fib : ∀ I w, (ile I ∩ G ⁻¹' { w }).encard ≤ dg I

namespace Geo
variable {ι X Isl : Type} [TopologicalSpace X] (Y : Geo ι X Isl)

/-- the open thin disk -/
def V (s : ℝ) (i : ι) : Set ℂ := Funnel.D (Y.K i) (Y.P i) s
/-- the closed thin disk -/
def Vb (s : ℝ) (i : ι) : Set ℂ := Funnel.Dc (Y.K i) (Y.P i) s

lemma t₀_pos : 0 < Y.t₀ := by linarith [Y.t_pos, Y.t_lt]
lemma h_pos (i : ι) : 0 < Y.h i := by linarith [Y.t₀_pos, Y.t₀_lt i]
lemma cont : Continuous Y.G := continuous_iff_continuousAt.2 fun x => Y.cov.continuousAt (Y.off x)
lemma loc : IsLocalHomeomorph Y.G :=
  isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2
    (Y.cov.isLocalHomeomorphOn.mono fun x _ => Y.off x)
lemma P_maps {i : ι} {z : ℂ} (hz : z ∈ S (Y.h i)) : Y.P i z ∈ Y.U \ ⋃ j, Y.K j :=
  (Y.P_cov i).choose hz
lemma P_cont (i : ι) : ContinuousOn (Y.P i) (S (Y.h i)) := by
  obtain ⟨hm, hc⟩ := Y.P_cov i
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtypeVal.comp hc.continuous)
lemma S₀ (i : ι) : S Y.t₀ ⊆ S (Y.h i / 2) := S_mono (Y.t₀_lt i).le
lemma S₁ (i : ι) : S (Y.h i / 2) ⊆ S (Y.h i) := S_mono (by linarith [Y.h_pos i])
lemma S₂ (i : ι) : S Y.t₀ ⊆ S (Y.h i) := (Y.S₀ i).trans (Y.S₁ i)
omit [TopologicalSpace X] in
lemma add_S {r : ℝ} {z : ℂ} (hz : z ∈ S r) (m : ℤ) : z + m ∈ S r := by simpa [S] using hz
lemma off_K {u : ℂ} (h : u ∈ Y.U \ ⋃ j, Y.K j) : u ∈ Y.CVᶜ := fun h' => h.2 (Y.CV_sub h')

omit [TopologicalSpace X] in
lemma convex_S (r : ℝ) : Convex ℝ (S r) :=
  (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt r)

lemma V_mono {s s' : ℝ} (hs : s ≤ s') (i : ι) : Y.V s i ⊆ Y.V s' i := Funnel.D_mono hs
lemma V_Vb {s : ℝ} (i : ι) : Y.V s i ⊆ Y.Vb s i := Funnel.D_subset_Dc
lemma Vb_V {s s' : ℝ} (hs : s < s') (i : ι) : Y.Vb s i ⊆ Y.V s' i := Funnel.Dc_subset_D hs
lemma V_W {s : ℝ} (hs : s ≤ Y.t₀) (i : ι) : Y.V s i ⊆ Y.W i :=
  (Y.V_mono hs i).trans ((Y.sub i).trans inter_subset_left)
lemma Vb_W {s : ℝ} (hs : s < Y.t₀) (i : ι) : Y.Vb s i ⊆ Y.W i :=
  (Y.Vb_V hs i).trans (Y.V_W le_rfl i)
lemma P_V {i : ι} {z : ℂ} (hz : z ∈ S Y.t₀) : Y.P i z ∈ Y.V Y.t₀ i := .inr ⟨z, hz, rfl⟩

lemma low {s : ℝ} (hs : s ≤ Y.t₀) {i j : ι} {z : ℂ} (hz : z ∈ S Y.t₀) :
    Y.P i z ∈ Y.V s j ↔ j = i ∧ z.im < s :=
  by
  constructor
  · intro h1
    obtain rfl := Y.W_disj _ _ _ (Y.V_W hs j h1) (Y.V_W le_rfl i (Y.P_V hz))
    exact ⟨rfl, ((Y.collar j).mem_D (Y.S₀ j hz) (hs.trans (Y.t₀_lt j).le)).1 h1⟩
  · rintro ⟨rfl, h2⟩; exact .inr ⟨z, ⟨hz.1, h2⟩, rfl⟩

lemma low_c {s : ℝ} (hs : s < Y.t₀) {i j : ι} {z : ℂ} (hz : z ∈ S Y.t₀) :
    Y.P i z ∈ Y.Vb s j ↔ j = i ∧ z.im ≤ s :=
  by
  constructor
  · intro h1
    obtain rfl := Y.W_disj _ _ _ (Y.Vb_W hs j h1) (Y.V_W le_rfl i (Y.P_V hz))
    exact ⟨rfl, ((Y.collar j).mem_Dc (Y.S₀ j hz) (hs.trans (Y.t₀_lt j))).1 h1⟩
  · rintro ⟨rfl, h2⟩; exact .inr ⟨z, ⟨hz.1, h2⟩, rfl⟩

lemma t_lt' : Y.t < Y.t₀ := by linarith [Y.t_pos, Y.t_lt]

lemma not_low {i j : ι} {z : ℂ} (hz : z ∈ S (Y.h i)) (h1 : Y.P i z ∈ Y.Vb Y.t j) :
    (j = i ∧ z.im ≤ Y.t) ∨ Y.t₀ ≤ z.im :=
  by
  rcases lt_or_ge z.im Y.t₀ with h | h
  · exact .inl ((Y.low_c Y.t_lt' ⟨hz.1, h⟩).1 h1)
  · exact .inr h

lemma V_open {s : ℝ} (hs : 0 < s) (hs' : s ≤ Y.t₀) (i : ι) : IsOpen (Y.V s i) :=
  (Y.collar i).nhd s hs (hs'.trans_lt (Y.t₀_lt i))
lemma Vb_closed {s : ℝ} (hs : 0 < s) (hs' : s ≤ Y.t₀) (i : ι) : IsClosed (Y.Vb s i) :=
  ((Y.collar i).isCompact_Dc hs (hs'.trans_lt (Y.t₀_lt i))).isClosed

/-! ### Lifts of the annular covers -/

/-- `φ` is a lift of `P i` -/
def Lf (i : ι) (φ : ℂ → X) : Prop :=
  ContinuousOn φ (S (Y.h i)) ∧ ∀ z ∈ S (Y.h i), Y.G (φ z) = Y.P i z

lemma exists_Lf {i : ι} {x : X} {z : ℂ} (hz : z ∈ S (Y.h i)) (h : Y.G x = Y.P i z) :
    ∃ φ, Y.Lf i φ ∧ φ z = x :=
  by
  obtain ⟨φ, h1, h2, h3⟩ :=
    Surf.exists_lift Y.cov (convex_S _) (isOpen_S _) (Y.P_cont i)
      (fun z hz => Y.off_K (Y.P_maps hz)) hz h
  exact ⟨φ, ⟨h1, h3⟩, h2⟩

variable {Y}
variable {i : ι} {φ ψ : ℂ → X}

lemma Lf.eqOn (h : Y.Lf i φ) (h' : Y.Lf i ψ) {z : ℂ} (hz : z ∈ S (Y.h i)) (e : φ z = ψ z) :
    EqOn φ ψ (S (Y.h i)) :=
  Surf.lift_unique Y.cov (convex_S _).isPreconnected h.1 h'.1
    (fun a ha => (h.2 a ha).trans (h'.2 a ha).symm) (fun _ _ => Y.off _) hz e

lemma Lf.shift (h : Y.Lf i φ) (m : ℤ) : Y.Lf i fun z => φ (z + m) :=
  ⟨h.1.comp (by fun_prop) fun z hz => add_S hz m, fun z hz =>
    (h.2 _ (add_S hz m)).trans (Y.P_int i z hz m)⟩

lemma Lf.eq (h : Y.Lf i φ) (h' : Y.Lf i ψ) {z w : ℂ} (hz : z ∈ S (Y.h i / 2))
    (hw : w ∈ S (Y.h i / 2)) (e : φ z = ψ w) :
    ∃ m : ℤ, w = z + m ∧ ∀ u ∈ S (Y.h i), φ u = ψ (u + m) :=
  by
  obtain ⟨m, hm⟩ :=
    (Y.collar i).inj z hz w hw (by rw [← h.2 z (Y.S₁ i hz), ← h'.2 w (Y.S₁ i hw), e])
  exact ⟨m, hm, h.eqOn (h'.shift m) (Y.S₁ i hz) (by rw [e, hm])⟩

lemma Lf.isOpen (h : Y.Lf i φ) {O : Set ℂ} (hO : IsOpen O) (hOS : O ⊆ S (Y.h i)) :
    IsOpen (φ '' O) :=
  by
  refine
    Surf.isOpen_lift (G := Y.G) (T := univ)
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 Y.loc) hO (h.1.mono hOS)
      (fun _ _ => mem_univ _) fun O' h1 h2 => ?_
  rw [image_congr fun z hz => h.2 z (hOS (h1 hz))]; exact Y.P_open i O' (h1.trans hOS) h2

omit [TopologicalSpace X] in
lemma S_ne {r : ℝ} (hr : 0 < r) : ((r / 2 : ℝ) : ℂ) * Complex.I ∈ S r := by
  constructor <;> simp <;> linarith

/-- the lower part of a lift lies in an island -/
lemma Lf.isl (h : Y.Lf i φ) : ∃ I, Y.own I = i ∧ ∀ z ∈ S Y.t₀, φ z ∈ Y.ile I :=
  by
  classical
  have h1 : ∀ z ∈ S Y.t₀, Y.G (φ z) ∈ Y.W i := fun z hz => by
    rw [h.2 z (Y.S₂ i hz)]
    exact Y.V_W le_rfl i (Y.P_V hz)
  have h0 := S_ne Y.t₀_pos
  obtain ⟨I, h2, h3⟩ := Y.ile_at i _ (h1 _ h0)
  refine ⟨I, h2, fun z hz => ?_⟩
  have hc : IsPreconnected (φ '' S Y.t₀) :=
    (convex_S _).isPreconnected.image _ (h.1.mono (Y.S₂ i))
  have h4 :=
    hc.subset_left_of_subset_union (Y.ile_open I)
      (isOpen_iUnion fun J : { J // J ≠ I } => Y.ile_open J)
      (disjoint_left.2 fun x hx hx' => by
        obtain ⟨J, hJ⟩ := mem_iUnion.1 hx'
        exact J.property (Y.ile_disj _ _ _ hJ hx))
      (by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨J, -, h5⟩ := Y.ile_at i _ (h1 z hz)
        by_cases hJ : J = I
        · exact .inl (hJ ▸ h5)
        · exact .inr (mem_iUnion.2 ⟨⟨J, hJ⟩, h5⟩))
      ⟨φ (((Y.t₀ / 2 : ℝ) : ℂ) * Complex.I), mem_image_of_mem _ h0, h3⟩
  exact h4 ⟨z, hz, rfl⟩

/-- the period of a lift -/
lemma Lf.per (h : Y.Lf i φ) : ∃ k : ℕ, 0 < k ∧ (∀ z ∈ S (Y.h i), ∀ m : ℤ, φ (z + k * m) = φ z)
    ∧ ∀ z ∈ S (Y.h i / 2), ∀ w ∈ S (Y.h i / 2), φ z = φ w → ∃ m : ℤ, w = z + k * m := by
  classical
  obtain ⟨I, h2, h3⟩ := h.isl
  set z₀ : ℂ := ((Y.t₀ / 2 : ℝ) : ℂ) * Complex.I
  have h0 : z₀ ∈ S Y.t₀ := S_ne Y.t₀_pos
  -- two translates agree
  have hfin : (Y.ile I ∩ Y.G ⁻¹' {Y.P i z₀}).Finite := Set.finite_of_encard_le_coe (Y.fib I _)
  have hex : ∃ k : ℕ, 0 < k ∧ φ (z₀ + k) = φ z₀ := by
    by_contra! hcon
    refine Set.infinite_range_of_injective (f := fun k : ℕ => φ (z₀ + k)) (fun a b hab => ?_)
        (hfin.subset ?_)
    · have key : ∀ a b : ℕ, a < b → φ (z₀ + a) ≠ φ (z₀ + b) := fun a b hlt he => by
        have h4 := (h.shift a).eqOn (h.shift b) (Y.S₂ i h0) (by simpa using he) (add_S (Y.S₂ i h0)
            (-(a : ℤ)))
        have e1 : z₀ + ((-(a : ℤ) : ℤ) : ℂ) + ((a : ℤ) : ℂ) = z₀ := by push_cast; ring
        have e2 : z₀ + ((-(a : ℤ) : ℤ) : ℂ) + ((b : ℤ) : ℂ) = z₀ + ((b - a : ℕ) : ℂ) :=
            by rw [Nat.cast_sub hlt.le]; push_cast; ring
        simp only [e1, e2] at h4
        exact hcon (b - a) (by omega) h4.symm
      rcases lt_trichotomy a b with h | h | h
      exacts [absurd hab (key _ _ h), h, absurd hab.symm (key _ _ h)]
    · rintro _ ⟨k, rfl⟩
      have h5 := add_S h0 (k : ℤ)
      refine ⟨by simpa using h3 _ h5, ?_⟩
      have := (h.2 _ (Y.S₂ i h5)).trans (Y.P_int i z₀ (Y.S₂ i h0) k)
      simpa using this
  -- the set of periods
  have hper : ∀ m : ℤ, φ (z₀ + m) = φ z₀ → ∀ z ∈ S (Y.h i), φ (z + m) = φ z := fun m hm =>
      (h.shift m).eqOn h (Y.S₂ i h0) hm
  let k := Nat.find hex
  obtain ⟨hk, hk'⟩ : 0 < k ∧ φ (z₀ + k) = φ z₀ := Nat.find_spec hex
  have h6 : ∀ z ∈ S (Y.h i), ∀ m : ℤ, φ (z + k * m) = φ z := by
    have h7 : ∀ m : ℕ, ∀ z ∈ S (Y.h i), φ (z + k * m) = φ z := fun m => by
      induction m with
      | zero => intro z _; simp
      | succ m ih =>
        intro z hz
        have h8 : z + k * m ∈ S (Y.h i) := by simpa using add_S hz ((k * m : ℕ) : ℤ)
        have h9 := hper k (by simpa using hk') _ h8
        rw [← ih z hz, ← h9]; congr 1; push_cast; ring
    intro z hz m
    obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg
    · simpa using h7 m z hz
    · have h8 : z + k * ((-(m : ℤ) : ℤ) : ℂ) ∈ S (Y.h i) := by simpa using add_S hz (-((k * m : ℕ)
        : ℤ))
      rw [← h7 m _ h8]; congr 1; push_cast; ring
  refine ⟨k, hk, h6, fun z hz w hw e => ?_⟩
  obtain ⟨m, hm, h7⟩ := h.eq h hz hw e
  have h8 := h7 z₀ (Y.S₂ i h0)
  have h9 : (0 : ℤ) < k := by exact_mod_cast hk
  have h10 : m % k = 0 := by
    by_contra hne
    have h11 := Int.emod_nonneg m h9.ne'; have h12 := Int.emod_lt_of_pos m h9
    have h13 : φ (z₀ + ((m % k).toNat : ℂ)) = φ z₀ := by
      have e1 : ((m % k).toNat : ℂ) = ((m % k : ℤ) : ℂ) :=
        by exact_mod_cast congrArg (fun x : ℤ => (x : ℂ)) (Int.toNat_of_nonneg h11)
      have e2 : z₀ + ((m % k : ℤ) : ℂ) = z₀ + m + k * ((-(m / k) : ℤ) : ℂ) := by
        rw [Int.emod_def]; push_cast; ring
      rw [e1, e2, h6 _ (add_S (Y.S₂ i h0) m), ← h8]
    exact Nat.find_min hex (m := (m % k).toNat) (by omega) ⟨by omega, h13⟩
  obtain ⟨q, rfl⟩ := Int.dvd_of_emod_eq_zero h10
  exact ⟨q, by rw [hm]; push_cast; ring⟩

/-- lifts of maps from simply connected spaces through a lift of `P i` -/
lemma Lf.lift (h : Y.Lf i φ) {A : Type} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {f : A → X} (hf : Continuous f)
    (hm : ∀ a, Y.G (f a) ∈ Y.U \ ⋃ j, Y.K j) {a₀ : A} {z₀ : ℂ} (hz : z₀ ∈ S (Y.h i))
    (e : φ z₀ = f a₀) :
    ∃ g : A → ℂ, Continuous g ∧ (∀ a, g a ∈ S (Y.h i)) ∧ (∀ a, φ (g a) = f a) ∧ g a₀ = z₀ :=
  by
  obtain ⟨hP, hc⟩ := Y.P_cov i
  obtain ⟨g, ⟨h1, h2⟩, -⟩ :=
    hc.existsUnique_continuousMap_lifts
      (⟨fun a => ⟨Y.G (f a), hm a⟩, (Y.cont.comp hf).subtype_mk _⟩ :
        C(A, ↥(Y.U \ ⋃ j, Y.K j)))
      a₀ ⟨z₀, hz⟩ (Subtype.ext (by change Y.P i z₀ = Y.G (f a₀); rw [← e, h.2 _ hz]))
  have h2' : ∀ a, Y.P i (g a) = Y.G (f a) := fun a => congrArg Subtype.val (congrFun h2 a)
  refine ⟨fun a => g a, by fun_prop, fun a => (g a).property, fun a => ?_, congrArg Subtype.val h1⟩
  have :=
    Surf.lift_unique Y.cov (isPreconnected_univ (α := A)) (g₁ := fun a => φ (g a)) (g₂ := f)
      (h.1.comp_continuous (by fun_prop) fun a => (g a).property).continuousOn hf.continuousOn
      (fun a _ => (h.2 _ (g a).property).trans (h2' a)) (fun _ _ => Y.off _) (mem_univ a₀)
      (by rw [h1]; exact e)
  exact this (mem_univ a)

end Geo
end MLC.SCov
