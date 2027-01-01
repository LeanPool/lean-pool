/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CanonI
public import LeanPool.MandelbrotLocalConnectivity.CoverH
public import LeanPool.MandelbrotLocalConnectivity.Lemniscate
public import LeanPool.MandelbrotLocalConnectivity.UzD
public import LeanPool.MandelbrotLocalConnectivity.UnifC
public import LeanPool.MandelbrotLocalConnectivity.Schoen

/-!
# A tower of plane disks with a cycle of continua

`notes-review/AL-blueprint-A.md`, sections 4 and 7, package B4. `Tower U C fs is`: plane disks `U
k`, in each of them disjoint full continua `C k i`, `i ∈ ℤ/p`, and maps `fs k, is k : U (k+1) → U
k` (the dynamics, of
degree 2, and an immersion, the lift of an inclusion) that commute.

* `ft fs k t`, `ft is k t : U (k + t) → U k`: the compositions. `Tower.comm`: they commute.
* `Imm`: what is used about `is`; it passes to compositions (`Tower.imm`).
* `Tower.f_deriv`, `f_fib`, `f_lift`, `f_uniq`: the composition of `t` maps `fs` has no critical
  points and lifts maps of convex sets off `C`, and is at most `2 ^ t` to one.
* `Tower.i_isl`: the preimage under `is` of the islands of time `t` are the islands of time `t`.
* `tower_poly`: **the instance `U k = {G_c < 2^{-k}}`, `is k = id`** (the case `j = 0`).
-/

@[expose] public section

open Set Filter Topology Complex Metric Function

namespace MLC.Tw
open MLC.CanonProof

/--
`g : U' → U` is an immersion under which the continua `K i` correspond to the `K' i`, injective
near each of them. NOT injective in general.
-/
structure Imm {ι : Type*} (U' : Set ℂ) (K' : ι → Set ℂ) (U : Set ℂ) (K : ι → Set ℂ)
    (g : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ g U'
  maps : MapsTo g U' U
  imm : ∀ z ∈ U', deriv g z ≠ 0
  pre : ∀ i, U' ∩ g ⁻¹' K i = K' i
  img : ∀ i, g '' K' i = K i
  near : ∀ i, ∃ O, IsOpen O ∧ K' i ⊆ O ∧ O ⊆ U' ∧ InjOn g O

/--
**The tower.** `U k` = the disk `𝕌^k`, `C k i` = the copy of the flower `C_i` in it, `fs` = the
dynamics, `is` = the lift of the inclusion.
-/
structure Tower (p : ℕ) [NeZero p] (U : ℕ → Set ℂ) (C : ℕ → ZMod p → Set ℂ)
    (fs is : ℕ → ℂ → ℂ) : Prop where
  holes : ∀ k, Holes (U k) (C k)
  f_holo : ∀ k, DifferentiableOn ℂ (fs k) (U (k + 1))
  f_maps : ∀ k, MapsTo (fs k) (U (k + 1)) (U k)
  f_cover :
    ∀ k,
      ∃ hm : MapsTo (fs k) (U (k + 1) \ fs k ⁻¹' ⋃ i, C k i) (U k \ ⋃ i, C k i),
        IsCoveringMap hm.restrict
  f_two : ∀ k, ∀ w, {z ∈ U (k + 1) | fs k z = w}.encard ≤ 2
  f_cyc : ∀ k i, fs k '' C (k + 1) i = C k (i + 1)
  f_crit : ∀ k, {z ∈ U (k + 1) | deriv (fs k) z = 0} ⊆ C (k + 1) 0
  i_imm : ∀ k, Imm (U (k + 1)) (C (k + 1)) (U k) (C k) (is k)
  comm : ∀ k, ∀ z ∈ U (k + 2), fs k (is (k + 1) z) = is k (fs (k + 1) z)

/-- the composition `U (k + t) → U k` of `t` maps `g j : U (j + 1) → U j` -/
def ft (g : ℕ → ℂ → ℂ) (k : ℕ) : ℕ → ℂ → ℂ
  | 0 => id
  | t + 1 => fun z => ft g k t (g (k + t) z)

@[simp] lemma ft_zero (g : ℕ → ℂ → ℂ) (k : ℕ) (z : ℂ) : ft g k 0 z = z := rfl
lemma ft_succ (g : ℕ → ℂ → ℂ) (k t : ℕ) (z : ℂ) : ft g k (t + 1) z = ft g k t (g (k + t) z) := rfl
lemma ft_add (g : ℕ → ℂ → ℂ) (k s t : ℕ) (z : ℂ) :
    ft g k (s + t) z = ft g k s (ft g (k + s) t z) := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih => rw [← add_assoc, ft_succ, ih, ft_succ, add_assoc]
lemma ft_succ' (g : ℕ → ℂ → ℂ) (k t : ℕ) (z : ℂ) : ft g k (t + 1) z = g k (ft g (k + 1) t z) := by
  rw [add_comm t 1, ft_add]; rfl
lemma ft_id (k t : ℕ) (z : ℂ) : ft (fun _ => id) k t z = z := by induction t with
  | zero => rfl
  | succ t ih => exact ih

namespace Imm
variable {ι : Type*} {U U' U'' : Set ℂ} {K K' K'' : ι → Set ℂ} {g g' : ℂ → ℂ}

lemma id (hU : IsOpen U) (h : ∀ i, K i ⊆ U) : Imm U K U K id where
  holo := differentiableOn_id
  maps := mapsTo_id _
  imm z _ := by simp
  pre i := inter_eq_right.2 (h i)
  img i := image_id _
  near i := ⟨U, hU, h i, Subset.rfl, injOn_id _⟩

lemma comp (A : Imm U' K' U K g) (B : Imm U'' K'' U' K' g') (hU' : IsOpen U')
    (hU'' : IsOpen U'') : Imm U'' K'' U K (fun z => g (g' z))
    where
  holo := A.holo.comp B.holo B.maps
  maps := A.maps.comp B.maps
  imm z
    hz :=
    by
    have h1 :=
      (A.holo.differentiableAt (hU'.mem_nhds (B.maps hz))).hasDerivAt.comp z
        (B.holo.differentiableAt (hU''.mem_nhds hz)).hasDerivAt
    have h2 : deriv (fun z => g (g' z)) z = _ := h1.deriv
    rw [h2]; exact mul_ne_zero (A.imm _ (B.maps hz)) (B.imm z hz)
  pre
    i := by
    rw [← B.pre i, ← A.pre i]; ext z
    exact ⟨fun h => ⟨h.1, B.maps h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  img i := by rw [← A.img i, ← B.img i, image_image]
  near
    i := by
    obtain ⟨O, o1, o2, o3, o4⟩ := A.near i
    obtain ⟨V, v1, v2, v3, v4⟩ := B.near i
    refine
      ⟨V ∩ g' ⁻¹' O, (B.holo.continuousOn.mono v3).isOpen_inter_preimage v1 o1, fun z hz =>
        ⟨v2 hz, o2 (B.img i ▸ mem_image_of_mem _ hz)⟩, inter_subset_left.trans v3, ?_⟩
    exact fun x hx y hy h => v4 hx.1 hy.1 (o4 hx.2 hy.2 h)

end Imm

/-! ## 1. Two general lemmas -/

/-- lifting maps of convex sets through a covering of plane sets -/
lemma cov_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : Set ℂ}
    {F : ℂ → ℂ} (hF : ∃ hm : MapsTo F A B, IsCoveringMap hm.restrict) {D : Set E}
    (hD : Convex ℝ D) {g : E → ℂ} (hg : ContinuousOn g D) (hm : MapsTo g D B) {y₀ : E}
    (hy : y₀ ∈ D) {a : ℂ} (ha : a ∈ A) (h : F a = g y₀) :
    ∃ G : E → ℂ, ContinuousOn G D ∧ MapsTo G D A ∧ (∀ y ∈ D, F (G y) = g y) ∧ G y₀ = a := by
  classical
  obtain ⟨hF, cov⟩ := hF
  have : ContractibleSpace D := hD.contractibleSpace ⟨_, hy⟩
  have : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  obtain ⟨L, ⟨h1, h2⟩, -⟩ :=
    cov.existsUnique_continuousMap_lifts
      (⟨fun y : D => (⟨g y, hm y.property⟩ : B),
          (continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk _⟩ :
        C(D, B))
      (⟨y₀, hy⟩ : D) ⟨a, ha⟩ (Subtype.ext h)
  have h2 : ∀ y : D, F (L y) = g y := fun y => congrArg Subtype.val (congrFun h2 y)
  have e : ∀ y (h : y ∈ D), (if h : y ∈ D then (L ⟨y, h⟩ : ℂ) else 0) = L ⟨y, h⟩ :=
    fun y h => dite_eq_left h
  refine
    ⟨fun y => if h : y ∈ D then L ⟨y, h⟩ else 0, ?_, fun y hy => ?_, fun y hy => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtypeVal.comp L.continuous).congr fun y => (e y y.property).symm
  · simp only [e y hy]; exact (L ⟨y, hy⟩).property
  · simp only [e y hy]; exact h2 ⟨y, hy⟩
  · simp only [e y₀ hy]; rw [h1]

lemma fib_comp {A : Set ℂ} {g : ℂ → ℂ} {a b : ℕ} (h : ∀ w, {z ∈ A | g z = w}.encard ≤ a)
    {B : Set ℂ} (hB : B.encard ≤ b) : {z ∈ A | g z ∈ B}.encard ≤ (b * a : ℕ) :=
  by
  have key : ∀ s : Finset ℂ, {z ∈ A | g z ∈ (s : Set ℂ)}.encard ≤ (s.card * a : ℕ) :=
    fun s => by
    classical
      induction s using Finset.induction_on with
    | empty => simp
    | insert w s hw
      ih =>
      have h1 :
        {z ∈ A | g z ∈ ((insert w s : Finset ℂ) : Set ℂ)} ⊆
          {z ∈ A | g z = w} ∪ {z ∈ A | g z ∈ (s : Set ℂ)} :=
        fun z hz =>
        by
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz.2) with h | h
        · exact .inl ⟨hz.1, h⟩
        · exact .inr ⟨hz.1, h⟩
      refine
        (encard_le_encard h1).trans
          ((encard_union_le _ _).trans ((add_le_add (h w) ih).trans (le_of_eq ?_)))
      rw [Finset.card_insert_of_notMem hw]; push_cast; ring
  have hf : B.Finite := finite_of_encard_le_coe hB
  have h1 := key hf.toFinset
  rw [hf.coe_toFinset] at h1
  refine
    h1.trans
      (by
        rw [hf.encard_eq_coe_toFinset_card] at hB
        exact_mod_cast Nat.mul_le_mul_right a (by exact_mod_cast hB))

/-! ## 2. Compositions -/

namespace Tower
variable {p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ}
  (T : Tower p U C fs is)
include T

lemma opn (k : ℕ) : IsOpen (U k) := (T.holes k).open'

lemma ft_maps (k t : ℕ) : MapsTo (ft fs k t) (U (k + t)) (U k) := by
  induction t with
  | zero => exact mapsTo_id _
  | succ t ih => exact ih.comp (T.f_maps (k + t))

lemma ft_holo (k t : ℕ) : DifferentiableOn ℂ (ft fs k t) (U (k + t)) := by
  induction t with
  | zero => exact differentiableOn_id
  | succ t ih => exact ih.comp (T.f_holo (k + t)) (T.f_maps (k + t))

lemma ft_cyc (k t : ℕ) (i : ZMod p) : ft fs k t '' C (k + t) i = C k (i + t) := by
  induction t generalizing i with
  | zero => simp [ft]
  | succ t
    ih =>
    have :
      ft fs k (t + 1) '' C (k + (t + 1)) i = ft fs k t '' (fs (k + t) '' C (k + t + 1) i) :=
      by rw [image_image]; rfl
    rw [this, T.f_cyc, ih]; push_cast; ring_nf

lemma ft_C {k t : ℕ} {z : ℂ} (h : ft fs k t z ∉ ⋃ i, C k i) : z ∉ ⋃ i, C (k + t) i := fun h1 => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 h1
  exact h (mem_iUnion.2 ⟨_, T.ft_cyc k t i ▸ mem_image_of_mem _ hi⟩)

/-- the immersion `ι^t` -/
theorem imm (k t : ℕ) : Imm (U (k + t)) (C (k + t)) (U k) (C k) (ft is k t) := by
  induction t with
  | zero => exact Imm.id (T.opn k) (T.holes k).sub
  | succ t ih => exact ih.comp (T.i_imm (k + t)) (T.opn _) (T.opn _)

lemma comm₁ (k t : ℕ) {z : ℂ} (hz : z ∈ U (k + t + 1)) :
    ft fs k t (is (k + t) z) = is k (ft fs (k + 1) t z) := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    rw [ft_succ, ft_succ, show k + (t + 1) = k + t + 1 from rfl, T.comm (k + t) z hz,
      ih (T.f_maps _ hz), Nat.add_right_comm k 1 t]

/-- **`𝐟^t ∘ ι^s = ι^s ∘ 𝐟^t`.** -/
theorem comm' (k t s : ℕ) {z : ℂ} (hz : z ∈ U (k + t + s)) :
    ft fs k t (ft is (k + t) s z) = ft is k s (ft fs (k + s) t z) := by
  induction s generalizing z with
  | zero => rfl
  | succ s
    ih =>
    have hz' : z ∈ U (k + s + t + 1) := by rw [Nat.add_right_comm k s t]; exact hz
    rw [ft_succ, ih ((T.i_imm _).maps hz), ft_succ, Nat.add_right_comm k t s,
      T.comm₁ (k + s) t hz'];
    rfl

/-- **The islands of time `t` upstairs are the preimage under `ι^s` of those downstairs.**
-/
theorem i_isl (k t s : ℕ) {z : ℂ} (hz : z ∈ U (k + t + s)) (i : ZMod p) :
    ft fs k t (ft is (k + t) s z) ∈ C k i ↔ ft fs (k + s) t z ∈ C (k + s) i :=
  by
  have hz' : ft fs (k + s) t z ∈ U (k + s) :=
    T.ft_maps _ _ (by rwa [Nat.add_right_comm] at hz)
  rw [T.comm' k t s hz, ← (T.imm k s).pre i]
  exact ⟨fun h => ⟨hz', h⟩, fun h => h.2⟩

/-- no critical points off the islands -/
theorem f_deriv (k t : ℕ) {z : ℂ} (hz : z ∈ U (k + t)) (h : ft fs k t z ∉ ⋃ i, C k i) :
    deriv (ft fs k t) z ≠ 0 := by
  induction t generalizing z with
  | zero => simp [ft]
  | succ t
    ih =>
    have h1 :=
      ((T.ft_holo k t).differentiableAt
            ((T.opn _).mem_nhds (T.f_maps _ hz))).hasDerivAt.comp
        z ((T.f_holo (k + t)).differentiableAt ((T.opn _).mem_nhds hz)).hasDerivAt
    have h2 : deriv (ft fs k (t + 1)) z = _ := h1.deriv
    rw [h2]
    refine mul_ne_zero (ih (T.f_maps _ hz) h) fun h3 => ?_
    exact T.ft_C h (mem_iUnion.2 ⟨0, T.f_crit _ ⟨hz, h3⟩⟩)

theorem f_fib (k t : ℕ) (w : ℂ) : {z ∈ U (k + t) | ft fs k t z = w}.encard ≤ (2 ^ t : ℕ) :=
  by
  induction t with
  | zero =>
    exact
      (encard_le_encard (t := ({ w } : Set ℂ)) (by rintro z ⟨-, hz⟩; exact hz)).trans
        (by simp)
  | succ t
    ih =>
    refine
      (encard_le_encard ?_).trans
        ((fib_comp (a := 2) (A := U (k + t + 1)) (g := fs (k + t)) (T.f_two (k + t))
              ih).trans
          (by rw [pow_succ]))
    exact fun z hz => ⟨hz.1, T.f_maps _ hz.1, hz.2⟩

/-- **Lifts of maps of convex sets** (curves, strips) under `𝐟^t` -/
theorem f_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k t : ℕ) {D : Set E}
    (hD : Convex ℝ D) {g : E → ℂ} (hg : ContinuousOn g D)
    (hm : MapsTo g D (U k \ ⋃ i, C k i)) {y₀ : E} (hy : y₀ ∈ D) {a : ℂ} (ha : a ∈ U (k + t))
    (h : ft fs k t a = g y₀) :
    ∃ G : E → ℂ,
      ContinuousOn G D ∧
        MapsTo G D (U (k + t)) ∧ (∀ y ∈ D, ft fs k t (G y) = g y) ∧ G y₀ = a :=
  by
  induction t generalizing a with
  | zero => exact ⟨g, hg, fun y hy => (hm hy).1, fun _ _ => rfl, h.symm⟩
  | succ t ih =>
    obtain ⟨G, g1, g2, g3, g4⟩ := ih (T.f_maps _ ha) h
    have h1 : MapsTo G D (U (k + t) \ ⋃ i, C (k + t) i) := fun y hy =>
      ⟨g2 hy, T.ft_C (by rw [g3 y hy]; exact (hm hy).2)⟩
    obtain ⟨H, h2, h3, h4, h5⟩ :=
      cov_lift (T.f_cover (k + t)) hD g1 h1 hy (a := a) ⟨ha, fun h => (h1 hy).2 (g4 ▸ h)⟩
        g4.symm
    exact ⟨H, h2, fun y hy => (h3 hy).1, fun y hy => by rw [ft_succ, h4 y hy, g3 y hy], h5⟩

theorem f_uniq {X : Type*} [TopologicalSpace X] (k t : ℕ) {D : Set X}
    (hD : IsPreconnected D) {g g' : X → ℂ} (hg : ContinuousOn g D) (hg' : ContinuousOn g' D)
    (hm : MapsTo g D (U (k + t))) (hC : ∀ y ∈ D, ft fs k t (g y) ∉ ⋃ i, C k i)
    (he : ∀ y ∈ D, ft fs k t (g y) = ft fs k t (g' y)) {y₀ : X} (hy : y₀ ∈ D)
    (h : g y₀ = g' y₀) : ∀ y ∈ D, g y = g' y :=
  by
  refine MLC.ArmLoop.lift_eq hD hg hg' (fun y hy => ?_) he hy h
  have h1 :=
    ((T.ft_holo k t).analyticAt
          ((T.opn _).mem_nhds (hm hy))).hasStrictDerivAt.hasStrictFDerivAt_equiv
      (T.f_deriv k t (hm hy) (hC y hy))
  exact
    ⟨_, (h1.toOpenPartialHomeomorph _).open_source, h1.mem_toOpenPartialHomeomorph_source,
      (h1.toOpenPartialHomeomorph _).injOn⟩

end Tower

/-! ## 3. The case `j = 0` -/
section Poly
open MLC.Delay MLC.FinOrb MLC.CoverFacts

lemma om_unif {c : ℂ} (h0 : Gr c 0 = 0) (s : ℝ) : ∃ ψ a, Unif ψ (Om c s) a :=
  by
  have h1 : (0 : ℂ) ∈ Om c s := by rw [mem_Om, h0]; positivity
  obtain ⟨ψ, χ, a1, a2, a3, a4, a5, a6, a7⟩ :=
    Unif.riemannMapping Uz.planeUnif schoenflies (Om c s) (isOpen_Om c s) (Om_conn h0 s)
      (fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ Om_bdd c s))
      (fun K hK hKc x hx hb =>
        Om_hull c s K hK hKc _ hKc.isClosed.isOpen_compl.connectedComponentIn
          ⟨x, mem_connectedComponentIn hx⟩ hb (frontier_comp_subset hKc.isClosed x)
          (subset_closure (mem_connectedComponentIn hx)))
      0 h1
  exact
    ⟨ψ, 0, a1, fun x hx y hy h => by rw [← a5 x hx, h, a5 y hy],
      Subset.antisymm (image_subset_iff.2 a2) fun z hz => ⟨χ z, a4 hz, a6 z hz⟩, a7⟩

/--
**The tower of a polynomial `z² + c` with connected Julia set**: `U k = f_c^{-k}(V)`, `V = {G_c <
1}`, and `ι` = the inclusions.
-/
theorem tower_poly {c : ℂ} (h0 : Gr c 0 = 0) {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    {C : ZMod p → Set ℂ} (h1 : ∀ i, IsCompact (C i)) (h2 : ∀ i, IsConnected (C i))
    (h3 : ∀ i, (C i).Nontrivial) (h4 : ∀ i, IsPreconnected (C i)ᶜ)
    (h5 : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (h6 : ∀ i, ∀ z ∈ C i, Gr c z = 0)
    (h7 : ∀ i, f c '' C i = C (i + 1)) (h8 : (0 : ℂ) ∈ C 0) :
    Tower p (fun k => Om c k) (fun _ => C) (fun _ => f c) (fun _ => id) :=
  by
  have hsub : ∀ k : ℕ, ∀ i, C i ⊆ Om c k := fun k i z hz => by
    rw [mem_Om, h6 i z hz]
    positivity
  have hmem : ∀ (k : ℕ) (z : ℂ), z ∈ Om c ((k + 1 : ℕ) : ℝ) ↔ f c z ∈ Om c (k : ℝ) :=
    fun k z =>
    by
    rw [mem_Om, mem_Om, FinOrb.Gr_f,
      show (-(((k + 1 : ℕ) : ℕ) : ℝ)) = -(k : ℝ) + -1 by push_cast; ring,
      Real.rpow_add two_pos, Real.rpow_neg_one]
    constructor <;> intro h <;> linarith
  have hle : ∀ k : ℕ, Om c ((k + 1 : ℕ) : ℝ) ⊆ Om c (k : ℝ) := fun k z hz => by
    refine
      lt_of_lt_of_le (show Gr c z < _ from hz)
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith))
  refine
    { holes := fun k => ⟨hp, om_unif h0 k, h1, h2, h3, h4, hsub k, h5⟩
      f_holo := fun k => (differentiable_f c).differentiableOn
      f_maps := fun k z hz => (hmem k z).1 hz
      f_cover := fun k => ?_
      f_two := fun k w => ?_
      f_cyc := fun k i => h7 i
      f_crit := fun k z hz => ?_
      i_imm := fun k => ?_
      comm := fun k z _ => rfl }
  · have hc : c ∈ C 1 := by rw [← zero_add (1 : ZMod p), ← h7 0]; exact ⟨0, h8, by simp [f]⟩
    have hs :
      Om c ((k + 1 : ℕ) : ℝ) \ f c ⁻¹' ⋃ i, C i = f c ⁻¹' (Om c (k : ℝ) \ ⋃ i, C i) := by
      ext z; exact and_congr (hmem k z) Iff.rfl
    have h9 :=
      ((isCoveringMapOn_f c).mono
          (show Om c (k : ℝ) \ ⋃ i, C i ⊆ { c }ᶜ from fun z hz h =>
            hz.2 (mem_iUnion.2 ⟨1, h ▸ hc⟩))).isCoveringMap_restrictPreimage
    rw [hs]
    exact ⟨mapsTo_preimage _ _, h9⟩
  · refine
      (encard_le_encard (t := {z | f c z = w}) (by rintro z ⟨-, hz⟩; exact hz)).trans ?_
    by_cases h : ∃ a, f c a = w
    · obtain ⟨a, rfl⟩ := h
      refine
        (encard_le_encard (fun z hz => ?_ : _ ⊆ ({a, -a} : Set ℂ))).trans
          ((encard_insert_le _ _).trans (by rw [encard_singleton]; norm_num))
      have h1 : (z - a) * (z + a) = 0 := by
        have : f c z = f c a := hz
        unfold f at this
        linear_combination this
      rcases mul_eq_zero.1 h1 with h | h
      · exact .inl (by linear_combination h)
      · exact .inr (by rw [mem_singleton_iff]; linear_combination h)
    · push Not at h
      rw [show {z | f c z = w} = ∅ from eq_empty_of_forall_notMem fun z hz => h z hz]; simp
  · have h9 : (2 : ℂ) * z = 0 := (hasDerivAt_f c z).deriv ▸ hz.2
    have : z = 0 := by simpa using h9
    rw [this]; exact h8
  · refine
      ⟨differentiableOn_id, hle k, fun z _ => by simp, fun i =>
        inter_eq_right.2 (hsub (k + 1) i), fun i => image_id _, fun i =>
        ⟨_, isOpen_Om c _, hsub (k + 1) i, Subset.rfl, injOn_id _⟩⟩

end Poly
end MLC.Tw
