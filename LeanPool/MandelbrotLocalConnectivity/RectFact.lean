/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RectFactC
public import LeanPool.MandelbrotLocalConnectivity.RectFactD

/-!
# Disjoint homotopic arcs bound a rectangle

`rectFact : Annul.Schoenflies → SCov.CovFact → PlaneUniformization → SCov.RectFact`. All three
hypotheses are proved elsewhere (`schoenflies`, `SCov.covFact`, `uniformization`).

Let `a`, `b` be disjoint embedded arcs in `S` from `C` to `C'`, homotopic with ends sliding on the
circles minus the forbidden points.

1. A homeomorphism `g` pushes everything into the interior of `S` (`exists_push`); let `Y` be the
component. It is covered by the plane, `p : ℂ → Y` (`Uz.exists_univ`).
2. The homotopy lifts to `ℂ`. Its ends stay in one lift of `C`, `C'` minus the forbidden points:
this is the only use of these points. So `a`, `b`, the base and the roof lift to a Jordan curve in
`ℂ`,
   which bounds a disk `D` (`fill`).
3. `p(D) ⊆ g(S)`: a point outside would lie in a connected set outside `g(S)` that leaves `Y`, but
the closure of `p(D)` is compact in `Y`. As `p(D)` is open, it misses the circles.
   So `D` contains no point over the circles, hence none over `a` or `b` (`no_lift`), and `p` is
   injective on the closed disk (`inj_disk`).
-/

public section

open Set Filter Topology Function
open scoped unitInterval

noncomputable section
namespace MLC.RectF
open MLC.SCov

variable {X : Type} [TopologicalSpace X]

/-- a path on the circle minus the forbidden point, lifted -/
lemma slide {Y : Set X} {p : ℂ → Y} (hp : IsCoveringMap p) {C : SCov.Ring X} (g : X ≃ₜ X)
    {h : I → X} (hc : Continuous h) (ho : ∀ s, h s ∈ C.o) {Λ : I → ℂ} (hΛ : Continuous Λ)
    {L : ℝ → ℂ} (hL : Continuous L) (h1 : ∀ s, (p (Λ s) : X) = g (h s))
    (h2 : ∀ t, (p (L t) : X) = g (C.c t)) {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) (h0 : h 0 = C.c u) (h1' : h 1 = C.c v) (hs : Λ 0 = L u) :
    Λ 1 = L v := by
  choose τ t1 t2 using ho
  have hτ := param_cont hc t1 fun s => (t2 s).symm
  have e0 : τ 0 = u := C.c_injOn (t1 0) hu ((t2 0).trans h0)
  have e1 : τ 1 = v := C.c_injOn (t1 1) hv ((t2 1).trans h1')
  have e2 : Λ = L ∘ τ :=
    hp.eq_of_comp_eq hΛ (hL.comp hτ)
      (funext fun s => Subtype.ext (by simp only [comp_apply]; rw [h1, h2, t2])) 0
      (by rw [hs, comp_apply, e0])
  rw [e2, comp_apply, e1]

private lemma boundary_embedding {S : Set X} {C C' : SCov.Ring X} {a b : I → X}
    (hCC : Disjoint (range C.c) (range C'.c)) (ha : Arc S C C' a) (hb : Arc S C C' b)
    (hab : Disjoint (range a) (range b)) {u v u' v' : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (hu' : u' ∈ Ioo (0 : ℝ) 1) (hv' : v' ∈ Ioo (0 : ℝ) 1)
    (a0 : a 0 = C.c u) (b0 : b 0 = C.c v) (a1 : a 1 = C'.c u') (b1 : b 1 = C'.c v')
    (huv : u < v) : Emb a b (C.c ∘ lin u v) (C'.c ∘ lin u' v') := by
  have huv' : u' ≠ v' := fun h => disjoint_left.1 hab ⟨1, a1⟩ ⟨1, by rw [b1, h]⟩
  have cc : ∀ s s', C.c s ≠ C'.c s' := fun s s' h => disjoint_left.1 hCC ⟨s, rfl⟩ ⟨s', h.symm⟩
  have end0 : ∀ {a : I → X}, Arc S C C' a → ∀ {w w' : ℝ}, a 1 = C'.c w' → ∀ y s, a y = C.c s → y =
      0 := fun {a} ha {w w'} h1 y s h => by
    by_contra hy
    rcases eq_or_ne y 1 with rfl | hy'
    · exact cc _ _ (h.symm.trans h1)
    · exact (ha.int y ⟨unitInterval.pos_iff_ne_zero.2 hy, unitInterval.lt_one_iff_ne_one.2 hy'⟩).1
        ⟨s, h.symm⟩
  have end1 : ∀ {a : I → X}, Arc S C C' a → ∀ {w : ℝ}, a 0 = C.c w → ∀ y s, a y = C'.c s → y =
      1 := fun {a} ha {w} h1 y s h => by
    by_contra hy
    rcases eq_or_ne y 0 with rfl | hy'
    · exact cc _ _ (h1.symm.trans h)
    · exact (ha.int y ⟨unitInterval.pos_iff_ne_zero.2 hy', unitInterval.lt_one_iff_ne_one.2 hy⟩).2
        ⟨s, h.symm⟩
  have a0' : ∀ y s, a y = C.c s → y = 0 := end0 ha (w := u) a1
  have b0' : ∀ y s, b y = C.c s → y = 0 := end0 hb (w := v) b1
  have a1' : ∀ y s, a y = C'.c s → y = 1 := end1 ha a0
  have b1' : ∀ y s, b y = C'.c s → y = 1 := end1 hb b0
  refine ⟨ha.inj, hb.inj, fun x x' h => lin_inj huv.ne (C.c_injOn (lin_mem hu hv x)
      (lin_mem hu hv x') h), fun x x' h => lin_inj huv' (C'.c_injOn (lin_mem hu' hv' x)
      (lin_mem hu' hv' x') h),
    fun y y' h => disjoint_left.1 hab ⟨y, rfl⟩ ⟨y', h.symm⟩, fun x x' => cc _ _,
        fun y x h => ?_, fun y x h => ?_, fun y x h => ?_, fun y x h => ?_⟩
  · obtain rfl := a0' y _ h
    exact ⟨rfl, lin_inj huv.ne (C.c_injOn (lin_mem hu hv x) (lin_mem hu hv 0)
        (by rw [lin_zero, ← a0]; exact h.symm))⟩
  · obtain rfl := b0' y _ h
    exact ⟨rfl, lin_inj huv.ne (C.c_injOn (lin_mem hu hv x) (lin_mem hu hv 1)
        (by rw [lin_one, ← b0]; exact h.symm))⟩
  · obtain rfl := a1' y _ h
    exact ⟨rfl, lin_inj huv' (C'.c_injOn (lin_mem hu' hv' x) (lin_mem hu' hv' 0)
        (by rw [lin_zero, ← a1]; exact h.symm))⟩
  · obtain rfl := b1' y _ h
    exact ⟨rfl, lin_inj huv' (C'.c_injOn (lin_mem hu' hv' x) (lin_mem hu' hv' 1)
        (by rw [lin_one, ← b1]; exact h.symm))⟩

private lemma projected_disk_mem_push {S Y : Set X} {p : ℂ → Y} {g : X ≃ₜ X}
    {k : ℂ ≃ₜ ℂ} {B : Sq → ℂ} {q : Sq → X} (hp : IsCoveringMap p)
    (hYS : Y ⊆ interior S)
    (hYsub : ∀ A : Set X, IsPreconnected A → A ⊆ interior S → (∃ x ∈ A, x ∈ Y) → A ⊆ Y)
    (g3 : ∀ m ∈ interior S, m ∉ g '' S →
      ∃ A : Set X, IsPreconnected A ∧ m ∈ A ∧ A ⊆ interior S ∧
        Disjoint A (g '' S) ∧ ∃ r ∈ closure A, r ∉ interior S)
    (kJ : k '' Metric.sphere 0 1 = B '' Osᶜ)
    (hBq : ∀ z, (p (B z) : X) = g (q z)) (hqS : ∀ z ∈ Osᶜ, q z ∈ S)
    [T2Space X] : ∀ x ∈ k '' Metric.ball 0 1, (p x : X) ∈ g '' S := by
  have hpl := hp.isLocalHomeomorph
  intro x hx
  by_contra hxS
  obtain ⟨A, A1, A2, A3, A4, r, r1, r2⟩ := g3 _ (hYS (p x).property) hxS
  have hAY : A ⊆ Y := hYsub A A1 A3 ⟨_, A2, (p x).property⟩
  have h1 : Subtype.val '' (Subtype.val ⁻¹' A : Set Y) = A :=
      by rw [Subtype.image_preimage_coe]; exact inter_eq_right.2 hAY
  have h2 : (Subtype.val ⁻¹' A : Set Y) ⊆ p '' (k '' Metric.ball 0 1) := clopen_sub hpl
      (IsInducing.subtypeVal.isPreconnected_image.1 (by rw [h1]; exact A1))
    (fun w hw h => by
      rw [kJ] at hw; obtain ⟨z, hz, rfl⟩ := hw
      exact disjoint_left.1 A4 h (by rw [hBq]; exact mem_image_of_mem _ (hqS z hz))) ⟨x, hx, A2⟩
  have h3 : IsClosed (Subtype.val '' (p '' (k '' Metric.closedBall 0 1)) : Set X) :=
      (((disk_compact k).image hp.continuous).image continuous_subtypeVal).isClosed
  have h4 : A ⊆ Subtype.val '' (p '' (k '' Metric.closedBall 0 1)) :=
      by rw [← h1]; exact image_mono (h2.trans (image_mono (disk_sub k)))
  obtain ⟨w, -, rfl⟩ := closure_minimal h4 h3 r1
  exact r2 (hYS w.property)

private lemma preconnected_subset_projected_disk [T2Space X] {S Y : Set X} {p : ℂ → Y} {g : X ≃ₜ X}
    {k : ℂ ≃ₜ ℂ} {B : Sq → ℂ} {q : Sq → X} {Op : Set X} (hpl : IsLocalHomeomorph p)
    (g1 : ∀ x ∈ S, g x ∈ S)
    (hYsub : ∀ A : Set X, IsPreconnected A → A ⊆ interior S → (∃ x ∈ A, x ∈ Y) → A ⊆ Y)
    (kJ : k '' Metric.sphere 0 1 = B '' Osᶜ)
    (hBq : ∀ z, (p (B z) : X) = g (q z))
    (hOd : Op = g.symm '' (Subtype.val '' (p '' (k '' Metric.ball 0 1))))
    (Om : ∀ x ∈ k '' Metric.ball 0 1, g.symm (p x) ∈ Op) :
    ∀ A : Set X, IsPreconnected A → A ⊆ interior S → (∀ z ∈ Osᶜ, q z ∉ A) →
      (A ∩ Op).Nonempty → A ⊆ Op := by
  rintro A A1 A2 A3 ⟨x, hxA, hxO⟩
  rw [hOd] at hxO
  obtain ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩ := hxO
  have hw' : (p w : X) ∈ g '' A := ⟨_, hxA, g.apply_symm_apply _⟩
  have h0 : g '' interior S ⊆ interior S := interior_maximal (by
    rintro _ ⟨y, hy, rfl⟩; exact g1 y (interior_subset hy)) (g.isOpenMap _ isOpen_interior)
  have h1 : IsPreconnected (g '' A) := A1.image _ g.continuous.continuousOn
  have hAY : g '' A ⊆ Y := hYsub _ h1 ((image_mono A2).trans h0) ⟨_, hw', (p w).property⟩
  have h2 : Subtype.val '' (Subtype.val ⁻¹' (g '' A) : Set Y) = g '' A :=
      by rw [Subtype.image_preimage_coe]; exact inter_eq_right.2 hAY
  have h3 : (Subtype.val ⁻¹' (g '' A) : Set Y) ⊆ p '' (k '' Metric.ball 0 1) :=
      clopen_sub hpl (IsInducing.subtypeVal.isPreconnected_image.1 (by rw [h2]; exact h1))
    (fun w hw h => by
      rw [kJ] at hw; obtain ⟨z, hz, rfl⟩ := hw
      obtain ⟨y, hy, he⟩ : (p (B z) : X) ∈ g '' A := h
      rw [hBq] at he
      exact A3 z hz (g.injective he ▸ hy)) ⟨w, hw, hw'⟩
  intro y hy
  obtain ⟨w', hw1, hw2⟩ := h3 (show (⟨g y, hAY (mem_image_of_mem _ hy)⟩ : Y) ∈ _ from
      mem_image_of_mem _ hy)
  have h4 := Om w' hw1
  rwa [hw2, g.symm_apply_apply] at h4

private lemma projected_disk_boundary_disjoint {S Y : Set X} {p : ℂ → Y}
    {g : X ≃ₜ X} {k : ℂ ≃ₜ ℂ} {B : Sq → ℂ} {q : Sq → X} {l r : I → ℂ}
    {b₀ b₁ : X} (hp : IsCoveringMap p) (hJ : InjOn p (k '' Metric.sphere 0 1))
    (kJ : k '' Metric.sphere 0 1 = B '' Osᶜ)
    (hBq : ∀ z, (p (B z) : X) = g (q z))
    (d2 : ∀ x ∈ k '' Metric.ball 0 1, ∀ y, y ∉ interior S → (p x : X) ≠ g y)
    (hBL : ∀ y, B (0, y) = l y) (hBR : ∀ y, B (1, y) = r y)
    (hLc : Continuous l) (hRc : Continuous r)
    (hL0 : (p (l 0) : X) = g b₀) (hR0 : (p (r 0) : X) = g b₁)
    (hb0 : b₀ ∉ interior S) (hb1 : b₁ ∉ interior S)
    (hqB : ∀ y, q (y, 0) ∉ interior S) (hqT : ∀ y, q (y, 1) ∉ interior S) :
    ∀ x ∈ k '' Metric.ball 0 1, ∀ y ∈ k '' Metric.sphere 0 1, p x ≠ p y := by
  have hside : ∀ z ∈ Osᶜ, B z ∈ k '' Metric.sphere 0 1 := fun z hz => kJ ▸ mem_image_of_mem _ hz
  have sL : ∀ y : I, ((0, y) : Sq) ∈ Osᶜ := fun y h => absurd h.1.1 (lt_irrefl _)
  have sR : ∀ y : I, ((1, y) : Sq) ∈ Osᶜ := fun y h => absurd h.1.2 (lt_irrefl _)
  intro x hx y hy h
  have hv := congrArg Subtype.val h
  rw [kJ] at hy; obtain ⟨z, hz, rfl⟩ := hy
  rcases bd_cases hz with h1 | h1 | h1 | h1
  · refine no_lift hp hJ (α := l) hLc (fun y => ?_) (fun x hx h => ?_)
      z.2 x hx (h.trans ?_)
    · have := hside _ (sL y); rwa [hBL] at this
    · exact d2 x hx _ hb0 (by rw [h, hL0])
    · rw [h1, hBL]
  · refine no_lift hp hJ (α := r) hRc (fun y => ?_) (fun x hx h => ?_)
      z.2 x hx (h.trans ?_)
    · have := hside _ (sR y); rwa [hBR] at this
    · exact d2 x hx _ hb1 (by rw [h, hR0])
    · rw [h1, hBR]
  · rw [hBq, h1] at hv; exact d2 x hx _ (hqB _) hv
  · rw [hBq, h1] at hv; exact d2 x hx _ (hqT _) hv

/-- **`RectFact` holds.** `hS`: ACCEPTED (Schoenflies). The last two hypotheses are proved and not
used. -/
theorem rectFact (hS : Annul.Schoenflies) (_ : CovFact) (_ : PlaneUniformization) : RectFact := by
  intro X _ _ _ hX S hSf C C' sC sC' hCC a b ha hb hab hH u hu v hv u' hu' v' hv' a0 b0 a1 b1 huv
  obtain ⟨π, hπ⟩ := hX.loc
  obtain ⟨H, H1, H2, H3, H4, H5, H6⟩ := hH.exists_map
  -- 1. the push
  obtain ⟨g, g1, g2, g3⟩ := exists_push hSf (K := range H ∪ (range C.c ∪ range C'.c))
      ((isCompact_range H1).union ((c_compact C).union (c_compact C')))
    (union_subset (by rintro _ ⟨z, rfl⟩; exact H2 z) (union_subset (by
      rintro _ ⟨s, rfl⟩; exact (side_bd sC s).1) (by rintro _ ⟨s, rfl⟩; exact (side_bd sC' s).1)))
  have lpc : LocallyPathConnectedSpace X := (hsurf_plane.of_loc hπ).lpc
  have gH : ∀ z, g (H z) ∈ interior S := fun z => g2 _ (.inl ⟨z, rfl⟩)
  have gC : ∀ s, g (C.c s) ∈ interior S := fun s => g2 _ (.inr (.inl ⟨s, rfl⟩))
  have gC' : ∀ s, g (C'.c s) ∈ interior S := fun s => g2 _ (.inr (.inr ⟨s, rfl⟩))
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = connectedComponentIn (interior S) (g (H (0, 0))) := ⟨_, rfl⟩
  have hYo : IsOpen Y := hYd ▸ isOpen_interior.connectedComponentIn
  have hYS : Y ⊆ interior S := hYd ▸ connectedComponentIn_subset _ _
  have hYsub : ∀ A : Set X, IsPreconnected A → A ⊆ interior S → (∃ x ∈ A, x ∈ Y) → A ⊆ Y :=
      fun A hA hAS ⟨x, hx, hxY⟩ => by
    rw [hYd] at hxY ⊢
    rw [connectedComponentIn_eq hxY]; exact hA.subset_connectedComponentIn hx hAS
  have y0 : g (H (0, 0)) ∈ Y := hYd ▸ mem_connectedComponentIn (gH _)
  have yH : ∀ z, g (H z) ∈ Y := fun z => hYsub (range fun z => g (H z)) (isPreconnected_range
      (g.continuous.comp H1)) (by rintro _ ⟨z, rfl⟩; exact gH z) ⟨_, ⟨_, rfl⟩, y0⟩ ⟨z, rfl⟩
  have h00 : H (0, 0) = C.c u := (H5 0).trans a0
  have h01 : H (0, 1) = C'.c u' := (H5 1).trans a1
  have h10 : H (1, 0) = C.c v := (H6 0).trans b0
  have h11 : H (1, 1) = C'.c v' := (H6 1).trans b1
  have yC : ∀ s, g (C.c s) ∈ Y := fun s => hYsub (range fun s => g (C.c s)) (isPreconnected_range
      (g.continuous.comp (c_cont C))) (by rintro _ ⟨z, rfl⟩; exact gC z) ⟨g (C.c u), ⟨u, rfl⟩,
      by rw [← h00]; exact y0⟩ ⟨s, rfl⟩
  have yC' : ∀ s, g (C'.c s) ∈ Y := fun s => hYsub (range fun s => g (C'.c s))
      (isPreconnected_range (g.continuous.comp (c_cont C'))) (by rintro _ ⟨z, rfl⟩; exact gC' z)
    ⟨g (C'.c u'), ⟨u', rfl⟩, by rw [← h01]; exact yH (0, 1)⟩ ⟨s, rfl⟩
  have : PathConnectedSpace Y := isPathConnected_iff_pathConnectedSpace.1
      (hYo.isConnected_iff_isPathConnected.1 ⟨⟨_, y0⟩, hYd ▸ isPreconnected_connectedComponentIn⟩)
  obtain ⟨p, hp, hps⟩ := Uz.exists_univ hX hYo
  have hpl := hp.isLocalHomeomorph
  -- 2. the lifts
  have : LocallyPathConnectedSpace Sq := inferInstance
  obtain ⟨e₀, he₀⟩ := hps ⟨_, y0⟩
  obtain ⟨Λ, ⟨Λ0, Λ1⟩, -⟩ := hp.existsUnique_continuousMap_lifts (⟨fun z => ⟨g (H z), yH z⟩,
      (g.continuous.comp H1).subtype_mk _⟩ : C(Sq, Y)) (0, 0) e₀ he₀
  have hΛ : ∀ z, (p (Λ z) : X) = g (H z) := fun z => congrArg Subtype.val (congrFun Λ1 z)
  obtain ⟨L, ⟨L0, L1⟩, -⟩ := hp.existsUnique_continuousMap_lifts (⟨fun s => ⟨g (C.c s), yC s⟩,
      (g.continuous.comp (c_cont C)).subtype_mk _⟩ : C(ℝ, Y)) u (Λ (0, 0))
    (Subtype.ext (by rw [hΛ, h00]; rfl))
  have hL : ∀ t, (p (L t) : X) = g (C.c t) := fun t => congrArg Subtype.val (congrFun L1 t)
  obtain ⟨L', ⟨L0', L1'⟩, -⟩ := hp.existsUnique_continuousMap_lifts (⟨fun s => ⟨g (C'.c s),
      yC' s⟩, (g.continuous.comp (c_cont C')).subtype_mk _⟩ : C(ℝ, Y)) u' (Λ (0, 1))
    (Subtype.ext (by rw [hΛ, h01]; rfl))
  have hL' : ∀ t, (p (L' t) : X) = g (C'.c t) := fun t => congrArg Subtype.val (congrFun L1' t)
  have s1 : Λ (1, 0) = L v := slide hp g (h := fun s => H (s, 0)) (by fun_prop) H3 (Λ :=
      fun s => Λ (s, 0)) (by fun_prop) L.continuous (fun s => hΛ _) hL hu hv h00 h10 L0.symm
  have s2 : Λ (1, 1) = L' v' := slide hp g (h := fun s => H (s, 1)) (by fun_prop) H4 (Λ :=
      fun s => Λ (s, 1)) (by fun_prop) L'.continuous (fun s => hΛ _) hL' hu' hv' h01 h11 L0'.symm
  -- the boundary curve, below and above
  have huv' : u' ≠ v' := fun h => disjoint_left.1 hab ⟨1, a1⟩ ⟨1, by rw [b1, h]⟩
  have cc : ∀ s s', C.c s ≠ C'.c s' := fun s s' h => disjoint_left.1 hCC ⟨s, rfl⟩ ⟨s', h.symm⟩
  have ft : Fit a b (C.c ∘ lin u v) (C'.c ∘ lin u' v') := ⟨by simp [lin_zero, a0],
      by simp [lin_one, b0], by simp [lin_zero, a1], by simp [lin_one, b1]⟩
  have em := boundary_embedding hCC ha hb hab hu hv hu' hv' a0 b0 a1 b1 huv
  obtain ⟨q, hqd⟩ : ∃ q, q = quad a b (C.c ∘ lin u v) (C'.c ∘ lin u' v') := ⟨_, rfl⟩
  have fT : Fit (fun y => Λ (0, y)) (fun y => Λ (1, y)) (L ∘ lin u v) (L' ∘ lin u' v') :=
      ⟨by simp [lin_zero, L0], by simp [lin_one, s1], by simp [lin_zero, L0'], by simp [lin_one,
      s2]⟩
  obtain ⟨B, hBd⟩ : ∃ B, B = quad (fun y => Λ (0, y)) (fun y => Λ (1, y)) (L ∘ lin u v)
      (L' ∘ lin u' v') := ⟨_, rfl⟩
  have hBq : ∀ z, (p (B z) : X) = g (q z) := fun z => by
    rw [hBd, hqd, quad_comp (fun w => (p w : X)), quad_comp g]
    congr 1
    · funext y; simp only [comp_apply]; rw [hΛ, H5]
    · funext y; simp only [comp_apply]; rw [hΛ, H6]
    · funext y; simp only [comp_apply]; rw [hL]
    · funext y; simp only [comp_apply]; rw [hL']
  have hqi : InjOn q Osᶜ := hqd ▸ quad_inj ft em
  have hqS : ∀ z ∈ Osᶜ, q z ∈ S := fun z hz => by
    rcases bd_cases hz with h | h | h | h <;> rw [h, hqd]
    · rw [quad_l]; exact ha.sub _
    · rw [quad_r]; exact hb.sub _
    · rw [quad_b ft]; exact (side_bd sC _).1
    · rw [quad_t ft]; exact (side_bd sC' _).1
  have hBi : InjOn B Osᶜ := fun z hz w hw h => hqi hz hw (g.injective (by rw [← hBq, ← hBq, h]))
  have hBc : ContinuousOn B Osᶜ := hBd ▸ quad_cont fT (by fun_prop) (by fun_prop)
      (L.continuous.comp (lin_cont _ _)) (L'.continuous.comp (lin_cont _ _))
  obtain ⟨k, Ψ, Ψc, Ψi, ΨB, kJ, kD, kO⟩ := fill hS hBc hBi
  -- 3. the disk
  have hJ : InjOn p (k '' Metric.sphere 0 1) := by
    rw [kJ]; rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hqi hz hw (g.injective (by rw [← hBq, ← hBq, h]))]
  have d1 := projected_disk_mem_push hp hYS hYsub g3 kJ hBq hqS
  obtain ⟨Op, hOd⟩ : ∃ Op : Set X, Op = g.symm '' (Subtype.val '' (p '' (k '' Metric.ball 0 1)))
      := ⟨_, rfl⟩
  have Oo : IsOpen Op := hOd ▸ g.symm.isOpenMap _ (hYo.isOpenMap_subtypeVal _ (hpl.isOpenMap _
      (disk_open k)))
  have Om : ∀ x ∈ k '' Metric.ball 0 1, g.symm (p x) ∈ Op := fun x hx => hOd ▸ mem_image_of_mem _
      (mem_image_of_mem _ (mem_image_of_mem _ hx))
  have OS : Op ⊆ interior S := interior_maximal (by
    rw [hOd]; rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨y, hy, h⟩ := d1 x hx
    rw [← h, g.symm_apply_apply]; exact hy) Oo
  have d2 : ∀ x ∈ k '' Metric.ball 0 1, ∀ y, y ∉ interior S → (p x : X) ≠ g y := fun x hx y hy h
      => hy (OS (by have := Om x hx; rwa [h, g.symm_apply_apply] at this))
  have sL : ∀ y : I, ((0, y) : Sq) ∈ Osᶜ := fun y h => absurd h.1.1 (lt_irrefl _)
  have sR : ∀ y : I, ((1, y) : Sq) ∈ Osᶜ := fun y h => absurd h.1.2 (lt_irrefl _)
  have sB : ∀ y : I, ((y, 0) : Sq) ∈ Osᶜ := fun y h => absurd h.2.1 (lt_irrefl _)
  have sT : ∀ y : I, ((y, 1) : Sq) ∈ Osᶜ := fun y h => absurd h.2.2 (lt_irrefl _)
  have d3 := projected_disk_boundary_disjoint hp hJ kJ hBq d2
    (fun y => by rw [hBd, quad_l]) (fun y => by rw [hBd, quad_r])
    (by fun_prop : Continuous fun y => Λ (0, y)) (by fun_prop : Continuous fun y => Λ (1, y))
    (by rw [hΛ, h00]) (by rw [hΛ, h10]) (side_bd sC u).2 (side_bd sC v).2
    (fun y => by rw [hqd, quad_b ft]; exact (side_bd sC _).2)
    (fun y => by rw [hqd, quad_t ft]; exact (side_bd sC' _).2)
  have hinj := inj_disk hpl hJ d3
  -- 4. the rectangle
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : Sq → X, Φ = fun z => g.symm (p (Ψ z)) := ⟨_, rfl⟩
  have Φc : Continuous Φ := hΦd ▸ g.symm.continuous.comp (continuous_subtypeVal.comp
      (hp.continuous.comp Ψc))
  have Φq : ∀ z ∈ Osᶜ, Φ z = q z := fun z hz => by rw [hΦd]; dsimp only; rw [ΨB z hz, hBq,
      g.symm_apply_apply]
  have ΦO : Φ '' Os = Op := by
    rw [hOd, ← kO, hΦd, image_image, image_image, image_image]
  have Φl : ∀ y, Φ (0, y) = a y := fun y => by rw [Φq _ (sL y), hqd, quad_l]
  have Φr : ∀ y, Φ (1, y) = b y := fun y => by rw [Φq _ (sR y), hqd, quad_r]
  have Φb : ∀ x, Φ (x, 0) = C.c (lin u v x) := fun x => by rw [Φq _ (sB x), hqd, quad_b ft]; rfl
  have Φt : ∀ x, Φ (x, 1) = C'.c (lin u' v' x) := fun x => by rw [Φq _ (sT x), hqd, quad_t ft]; rfl
  have bas : (fun s => Φ (s, 0)) '' Ioo 0 1 = C.c '' Ioo u v := by simp only [Φb]; rw [←
      uIoo_of_lt huv, ← lin_image huv.ne, image_image]
  have rof : (fun s => Φ (s, 1)) '' Ioo 0 1 = C'.c '' uIoo u' v' := by simp only [Φt]; rw [←
      lin_image huv', image_image]
  have Φcl : ∀ z, Φ z ∈ closure Op := fun z => by
    have h1 : closure Os = univ := by
      rw [Os, closure_prod_eq,
          closure_Ioo zero_ne_one]; exact eq_univ_of_forall fun w => ⟨w.1.property,
          w.2.property⟩
    rw [← ΦO]; exact image_closure_subset_closure_image Φc (mem_image_of_mem _ (h1 ▸ mem_univ z))
  -- connected sets that meet the open rectangle
  have hAO := preconnected_subset_projected_disk hpl g1 hYsub kJ hBq hOd Om
  have T1 : Op ⊆ Φ '' (Ioo 0 1 ×ˢ univ) := ΦO ▸ image_mono (prod_mono subset_rfl (subset_univ _))
  have T2 : C.c '' Ioo u v ⊆ Φ '' (Ioo 0 1 ×ˢ univ) :=
    by rw [← bas]; rintro _ ⟨s, hs, rfl⟩; exact ⟨(s, 0), ⟨hs, trivial⟩, rfl⟩
  have T3 : C'.c '' uIoo u' v' ⊆ Φ '' (Ioo 0 1 ×ˢ univ) :=
    by rw [← rof]; rintro _ ⟨s, hs, rfl⟩; exact ⟨(s, 1), ⟨hs, trivial⟩, rfl⟩
  have ΦS : ∀ z, Φ z ∈ S := fun z => by
    by_cases hz : z ∈ Os
    · exact interior_subset (OS (ΦO ▸ mem_image_of_mem _ hz))
    · rw [Φq z hz]; exact hqS z hz
  refine ⟨Φ, Φc, fun z w h => ?_, ΦS, Φl, Φr, bas, rof,
    by rw [show Ioo 0 1 ×ˢ Ioo 0 1 = Os from rfl, ΦO]; exact Oo, ?_⟩
  · rw [hΦd] at h
    exact Ψi (hinj (kD ▸ mem_range_self z) (kD ▸ mem_range_self w) (Subtype.ext (g.symm.injective
        h)))
  · have hN : ∀ x ∈ Φ '' (Ioo 0 1 ×ˢ univ), ∃ N, IsOpen N ∧ x ∈ N ∧ N ∩ S ⊆ Φ '' (Ioo 0 1 ×ˢ univ)
      := by
      rintro _ ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩
      rcases eq_or_ne y 0 with rfl | hy
      · have h1 : lin u v s ∈ Ioo u v := by
          rw [← uIoo_of_lt huv, ← lin_image huv.ne]
          exact mem_image_of_mem _ hs
        rw [Φb]
        have k1 : ∀ z ∈ Osᶜ, q z ∈ range C.c ∪ (range a ∪ range b ∪ range C'.c) := fun z hz => by
          rcases bd_cases hz with h | h | h | h <;> rw [h, hqd]
          · rw [quad_l]; exact .inr (.inl (.inl ⟨_, rfl⟩))
          · rw [quad_r]; exact .inr (.inl (.inr ⟨_, rfl⟩))
          · rw [quad_b ft]; exact .inl ⟨_, rfl⟩
          · rw [quad_t ft]; exact .inr (.inr ⟨_, rfl⟩)
        have k2 : C.c (lin u v s) ∉ range a ∪ range b ∪ range C'.c := by
          rintro ((⟨y, hy⟩ | ⟨y, hy⟩) | ⟨y, hy⟩)
          · exact absurd (em.ac y s hy).2 hs.1.ne'
          · exact absurd (em.bc y s hy).2 hs.2.ne
          · exact cc _ _ hy.symm
        obtain ⟨N, N1, N2, N3⟩ := base_nhds sC (((isCompact_range ha.cont).union (isCompact_range
            hb.cont)).union (c_compact C')).isClosed OS
          (fun A A1 A2 A3 A4 => hAO A A1 A2 (fun z hz h => disjoint_left.1 A3 h (k1 z hz)) A4)
              isOpen_Ioo h1 k2 (by rw [← Φb]; exact Φcl _)
        exact ⟨N, N1, N2, N3.trans (union_subset T1 T2)⟩
      · rcases eq_or_ne y 1 with rfl | hy'
        · have h1 : lin u' v' s ∈ uIoo u' v' :=
          by rw [← lin_image huv']; exact mem_image_of_mem _ hs
          rw [Φt]
          have k1 : ∀ z ∈ Osᶜ, q z ∈ range C'.c ∪ (range a ∪ range b ∪ range C.c) := fun z hz => by
            rcases bd_cases hz with h | h | h | h <;> rw [h, hqd]
            · rw [quad_l]; exact .inr (.inl (.inl ⟨_, rfl⟩))
            · rw [quad_r]; exact .inr (.inl (.inr ⟨_, rfl⟩))
            · rw [quad_b ft]; exact .inr (.inr ⟨_, rfl⟩)
            · rw [quad_t ft]; exact .inl ⟨_, rfl⟩
          have k2 : C'.c (lin u' v' s) ∉ range a ∪ range b ∪ range C.c := by
            rintro ((⟨y, hy⟩ | ⟨y, hy⟩) | ⟨y, hy⟩)
            · exact absurd (em.ad y s hy).2 hs.1.ne'
            · exact absurd (em.bd y s hy).2 hs.2.ne
            · exact cc _ _ hy
          obtain ⟨N, N1, N2, N3⟩ := base_nhds sC' (((isCompact_range ha.cont).union
              (isCompact_range hb.cont)).union (c_compact C)).isClosed OS
            (fun A A1 A2 A3 A4 => hAO A A1 A2 (fun z hz h => disjoint_left.1 A3 h (k1 z hz)) A4)
                isOpen_Ioo h1 k2 (by rw [← Φt]; exact Φcl _)
          exact ⟨N, N1, N2, N3.trans (union_subset T1 T3)⟩
        · exact ⟨Op, Oo, ΦO ▸ mem_image_of_mem _ ⟨hs, unitInterval.pos_iff_ne_zero.2 hy,
            unitInterval.lt_one_iff_ne_one.2 hy'⟩, inter_subset_left.trans T1⟩
    refine ⟨⋃₀ {N | IsOpen N ∧ N ∩ S ⊆ Φ '' (Ioo 0 1 ×ˢ univ)}, isOpen_sUnion fun N h => h.1,
        Subset.antisymm (fun x hx => ?_) ?_⟩
    · obtain ⟨N, N1, N2, N3⟩ := hN x hx
      exact ⟨⟨N, ⟨N1, N3⟩, N2⟩, by obtain ⟨z, -, rfl⟩ := hx; exact ΦS z⟩
    · rintro x ⟨⟨N, ⟨-, N3⟩, hx⟩, hxS⟩; exact N3 ⟨hx, hxS⟩

end MLC.RectF
