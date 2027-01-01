/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlO
public import LeanPool.MandelbrotLocalConnectivity.FlJ
public import LeanPool.MandelbrotLocalConnectivity.FlN

/-!
# The tower over a bush

`notes-review/Bounds-blueprint.md`, package A6e, part 1. From `Bush F V 𝔅 b₀ c₀` and `Flowers F
(Yk F 𝔅 b₀ 0) c₀ p C` we get the tower:

* `Bush.covers`: `U k` = the filled annular cover of `F^{-k}(V ∖ 𝔅)` at `Y_k`, the component of
  `b₀` in `F^{-k}(𝔅)`; `Y' k` = the copy of `Y_k` in it.
* `Bush.lift_f`: `fs k` = the lift of `F`; it is proper and at most two to one. `Bush.lift_i`: `is
  k` = the lift of the inclusion.
* `tower_exists`: **`Tower` and `Proj`, with `C k i = Y' k ∩ π_k⁻¹(C i)`**, and the facts on `Y'
  k` that are used later (`TowerX`).
* `tower_chain`: **the tower for `z² + c`**, for two levels `J < N` of a chain, with `Little`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function

namespace MLC.Fl
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Tw
open MLC.Unif (Hull)

/-! ## General lemmas -/

/-- a continuum with an annulus around it is connected -/
lemma ann_conn {K Y : Set ℂ} {P : ℂ → ℂ} {h ε : ℝ} (A : AC K Y P h) (hKc : IsConnected K)
    (hε : 0 < ε) (hεh : ε ≤ h) : IsConnected (K ∪ P '' S ε) :=
  by
  have hSε : S ε ⊆ S h := S_mono hεh
  refine ⟨hKc.nonempty.mono subset_union_left, ?_⟩
  have h1 : IsPreconnected (P '' S ε) :=
    (convex_S ε).isPreconnected.image _ (A.diff.continuousOn.mono hSε)
  have h2 : (closure (P '' S ε) ∩ K).Nonempty :=
    by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    obtain ⟨δ, d1, d2⟩ :=
      A.low (closure (P '' S ε))ᶜ isClosed_closure.isOpen_compl fun x hx hx' =>
        (hcon ▸ ⟨hx', hx⟩ : x ∈ (∅ : Set ℂ))
    have h3 : 0 < min ε δ := lt_min hε d1
    have hz : ((min ε δ / 2 : ℝ) : ℂ) * I ∈ S (min ε δ) := by
      constructor <;> simp only [im_ofReal_mul, I_im, mul_one] <;> linarith
    have hz1 := S_mono (min_le_left ε δ) hz
    exact d2 _ (hSε hz1) (hz.2.trans_le (min_le_right _ _)) (subset_closure ⟨_, hz1, rfl⟩)
  obtain ⟨x, hx, hxK⟩ := h2
  have h3 : IsPreconnected (insert x (P '' S ε)) :=
    h1.subset_closure (subset_insert _ _) (insert_subset hx subset_closure)
  have h4 := hKc.isPreconnected.union x hxK (mem_insert _ _) h3
  rwa [union_insert, insert_eq_of_mem (mem_union_left _ hxK)] at h4

namespace Filled
variable {U 𝒦 K : Set ℂ} {h : ℝ} {P : ℂ → ℂ} {D K' : Set ℂ} {ρ E : ℂ → ℂ}
  (F : Filled U 𝒦 K h P D K' ρ E)
include F

lemma mem_k {x : ℂ} (hx : x ∈ D) (h1 : ρ x ∈ 𝒦) : x ∈ K' := F.pre ▸ ⟨hx, h1⟩
lemma inj_k : InjOn ρ K' := by obtain ⟨O, -, o2, -, o4⟩ := F.near; exact o4.mono o2
lemma sur_k {l : ℂ} (hl : l ∈ K) : ∃ x ∈ K', ρ x = l := by rw [← F.img] at hl; exact hl

/-- a disk in `U` that meets `𝒦₀` in `K₀` only -/
lemma exists_disk {𝒦₀ K₀ : Set ℂ} (h1 : 𝒦₀ ⊆ 𝒦) (h2 : K ∩ 𝒦₀ = K₀)
    (hU : Bornology.IsBounded U) (hKU : 𝒦 ⊆ U) :
    ∃ O,
      IsOpen O ∧
        IsConnected O ∧ Bornology.IsBounded O ∧ Hull O ∧ K ⊆ O ∧ O ⊆ U ∧ O ∩ 𝒦₀ = K₀ :=
  by
  have hKY : Disjoint K (U \ 𝒦) := disjoint_left.2 fun x hx hx' => hx'.2 (F.k_sub hx)
  obtain ⟨ε₁, e1, e2⟩ := F.ac.inj
  have hh := F.ac.h_pos
  have hε : 0 < min ε₁ h := lt_min e1 hh
  have hSε : S (min ε₁ h) ⊆ S h := S_mono (min_le_right _ _)
  have hi : ∀ z ∈ S (min ε₁ h), ∀ w ∈ S (min ε₁ h), P z = P w → ∃ n : ℤ, w = z + n :=
    fun z hz w hw e =>
    e2 z (hSε hz) w (hSε hw) (hz.2.trans_le (min_le_left _ _))
      (hw.2.trans_le (min_le_left _ _)) e
  have hP : ∀ x ∈ P '' S (min ε₁ h), x ∈ U \ 𝒦 := by rintro _ ⟨z, hz, rfl⟩; exact F.ac.maps (hSε hz)
  have hsub : K ∪ P '' S (min ε₁ h) ⊆ U :=
    union_subset (F.k_sub.trans hKU) fun x hx => (hP x hx).1
  refine
    ⟨_, ann_open F.ac hε (min_le_right _ _), ann_conn F.ac F.k_conn hε (min_le_right _ _),
      hU.subset hsub, ann_hull F.ac hKY F.k_cpt hε (min_le_right _ _) hi (hU.subset hsub),
      subset_union_left, hsub, ?_⟩
  rw [← h2]; ext x; constructor
  · rintro ⟨hx | hx, hx'⟩
    · exact ⟨hx, hx'⟩
    · exact absurd (h1 hx') (hP x hx).2
  · rintro ⟨hx, hx'⟩; exact ⟨.inl hx, hx'⟩

/-- the copy in `D` of a continuum in `K` -/
theorem copy {L : Set ℂ} (hL : L ⊆ K) (h1 : IsCompact L) (h2 : IsConnected L)
    (h3 : IsPreconnected Lᶜ) (h4 : L.Nontrivial) :
    IsCompact (K' ∩ ρ ⁻¹' L) ∧
      IsConnected (K' ∩ ρ ⁻¹' L) ∧
        IsPreconnected (K' ∩ ρ ⁻¹' L)ᶜ ∧
          (K' ∩ ρ ⁻¹' L).Nontrivial ∧ ρ '' (K' ∩ ρ ⁻¹' L) = L :=
  by
  obtain ⟨O, o1, o2, o3, o4⟩ := F.near
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := exists_inv o1 (F.holo.mono o3) o4
  have hLW : L ⊆ ρ '' O := fun l hl => by
    obtain ⟨x, hx, rfl⟩ := F.sur_k (hL hl)
    exact mem_image_of_mem _ (o2 hx)
  have e : σ '' L = K' ∩ ρ ⁻¹' L := by
    ext x; constructor
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨x, hx, rfl⟩ := F.sur_k (hL hl)
      rw [s5 x (o2 hx)]; exact ⟨hx, hl⟩
    · rintro ⟨hx, hx'⟩; exact ⟨_, hx', s5 x (o2 hx)⟩
  have hi : InjOn σ (ρ '' O) := fun x hx y hy e => by rw [← s4 x hx, e, s4 y hy]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← e]; exact h1.image_of_continuousOn (s2.continuousOn.mono hLW)
  · rw [← e]; exact h2.image _ (s2.continuousOn.mono hLW)
  · rw [← e]
    exact
      Pt.full_image s1 s2 hi h1 hLW h3 (by rw [e]; exact inter_subset_left)
        (fun x hx => ⟨_, mem_image_of_mem _ (o2 hx), s5 x (o2 hx)⟩) F.full F.cpt.isBounded
  · obtain ⟨a, ha, b, hb, hab⟩ := h4
    obtain ⟨x, hx, rfl⟩ := F.sur_k (hL ha)
    obtain ⟨y, hy, rfl⟩ := F.sur_k (hL hb)
    exact ⟨x, ⟨hx, ha⟩, y, ⟨hy, hb⟩, fun h => hab (congrArg ρ h)⟩
  · refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) fun l hl => ?_
    obtain ⟨x, hx, rfl⟩ := F.sur_k (hL hl)
    exact ⟨x, ⟨hx, hl⟩, rfl⟩
end Filled

/-! ## The sets of a bush -/

namespace Bush
variable {F : ℂ → ℂ} {V 𝔅 : Set ℂ} {b₀ c₀ : ℂ} (B : Bush F V 𝔅 b₀ c₀)
include B

lemma u_open (k : ℕ) : IsOpen (Uk F V k) := B.isOpen.preimage (B.entire.continuous.iterate k)
lemma u_anti (k : ℕ) : Uk F V (k + 1) ⊆ Uk F V k := fun z hz =>
  B.pull (by change F^[k + 1] z ∈ V at hz; rwa [iterate_succ_apply'] at hz)
lemma u_sub (k : ℕ) : Uk F V k ⊆ V := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact (B.u_anti k).trans ih
lemma u_bdd (k : ℕ) : Bornology.IsBounded (Uk F V k) := B.bdd.subset (B.u_sub k)
lemma k_mono (k : ℕ) : Kk F 𝔅 k ⊆ Kk F 𝔅 (k + 1) := fun z hz => by
  change F^[k + 1] z ∈ 𝔅; rw [iterate_succ_apply']; exact B.inv hz
lemma k_le (k : ℕ) : 𝔅 ⊆ Kk F 𝔅 k := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact ih.trans (B.k_mono k)
lemma k_sub (k : ℕ) : Kk F 𝔅 k ⊆ Uk F V k := fun _ hz => B.pull (B.sub hz)
lemma k_cpt (k : ℕ) : IsCompact (Kk F 𝔅 k) :=
  isCompact_of_isClosed_isBounded (B.cpt.isClosed.preimage (B.entire.continuous.iterate k))
    ((B.u_bdd k).subset (B.k_sub k))
lemma b_mem (k : ℕ) : b₀ ∈ Kk F 𝔅 k := B.k_le k B.mem
omit B in
lemma y_sub (k : ℕ) : Yk F 𝔅 b₀ k ⊆ Kk F 𝔅 k := connectedComponentIn_subset _ _
lemma y_mem (k : ℕ) : b₀ ∈ Yk F 𝔅 b₀ k := mem_connectedComponentIn (B.b_mem k)
lemma y_conn (k : ℕ) : IsConnected (Yk F 𝔅 b₀ k) :=
  isConnected_connectedComponentIn_iff.2 (B.b_mem k)
lemma y_mono (k : ℕ) : Yk F 𝔅 b₀ k ⊆ Yk F 𝔅 b₀ (k + 1) :=
  (B.y_conn k).isPreconnected.subset_connectedComponentIn (B.y_mem k)
    ((y_sub k).trans (B.k_mono k))
lemma y_le (k : ℕ) : Yk F 𝔅 b₀ 0 ⊆ Yk F 𝔅 b₀ k := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact ih.trans (B.y_mono k)

lemma y_rest (k : ℕ) : IsClosed (Kk F 𝔅 k \ Yk F 𝔅 b₀ k) :=
  by
  have h1 :
    Kk F 𝔅 k \ Yk F 𝔅 b₀ k =
      ⋃ C ∈ (connectedComponentIn (Kk F 𝔅 k) '' Kk F 𝔅 k) \ {Yk F 𝔅 b₀ k}, C :=
    by
    ext x; simp only [mem_iUnion, exists_prop]; constructor
    · rintro ⟨hx, hx'⟩
      exact
        ⟨_,
          ⟨mem_image_of_mem _ hx, fun h =>
            hx' ((mem_singleton_iff.1 h) ▸ mem_connectedComponentIn hx)⟩,
          mem_connectedComponentIn hx⟩
    · rintro ⟨_, ⟨⟨y, hy, rfl⟩, hne⟩, hx⟩
      refine ⟨connectedComponentIn_subset _ _ hx, fun hx' => hne (mem_singleton_iff.2 ?_)⟩
      exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm
  rw [h1]
  refine ((B.fin k).subset sdiff_subset).isClosed_biUnion ?_
  rintro _ ⟨⟨y, -, rfl⟩, -⟩
  exact (B.k_cpt k).isClosed.connectedComponentIn

/-- the filled covers -/
theorem covers (k : ℕ) :
    ∃ h P D K' ρ E, Filled (Uk F V k) (Kk F 𝔅 k) (Yk F 𝔅 b₀ k) h P D K' ρ E :=
  by
  obtain ⟨h, -, P, A, A'⟩ :=
    Pw.exists_annular (B.u_open k) (B.conn k) (B.u_bdd k) (B.k_cpt k) (B.k_sub k) (B.fin k)
      (B.full k) (B.nontriv k) (B.b_mem k)
  obtain ⟨D, K', ρ, E, H⟩ :=
    fillExists _ _ _ h P (B.u_open k) (B.conn k) (B.u_bdd k) (B.k_cpt k) (B.k_sub k)
      (connectedComponentIn_subset _ _)
      ((B.k_cpt k).of_isClosed_subset (B.k_cpt k).isClosed.connectedComponentIn
        (connectedComponentIn_subset _ _))
      (isConnected_connectedComponentIn_iff.2 (B.b_mem k)) (B.full k _ (B.b_mem k))
      (B.nontriv k _ (B.b_mem k)) (B.y_rest k) A A'
  exact ⟨h, P, D, K', ρ, E, H⟩

lemma crit_k {k : ℕ} {z : ℂ} (hz : z ∈ Uk F V (k + 1)) (hd : deriv F z = 0) :
    z ∈ Kk F 𝔅 (k + 1) :=
  by
  have h1 : F z ∈ 𝔅 :=
    B.critv z (by have := B.u_sub k (show F z ∈ Uk F V k from hz); exact this) hd
  exact B.k_le k h1

/-- `F` is a covering off the base -/
lemma f_cov (k : ℕ) :
    ∃ hm : MapsTo F (Uk F V (k + 1) \ Kk F 𝔅 (k + 1)) (Uk F V k \ Kk F 𝔅 k),
      IsCoveringMap hm.restrict :=
  by
  refine
    cov_of_proper ((B.u_open _).sdiff (B.k_cpt _).isClosed)
      ((B.u_open _).sdiff (B.k_cpt _).isClosed) B.entire.differentiableOn
      (fun z hz => ⟨hz.1, hz.2⟩) (fun z hz hd => hz.2 (B.crit_k hz.1 hd)) fun M hM hMs => ?_
  have h1 : F ⁻¹' M ⊆ Uk F V (k + 1) \ Kk F 𝔅 (k + 1) := fun z hz =>
    ⟨(hMs hz).1, (hMs hz).2⟩
  rw [inter_eq_right.2 h1]
  exact
    isCompact_of_isClosed_isBounded (hM.isClosed.preimage B.entire.continuous)
      ((B.u_bdd _).subset (h1.trans sdiff_subset))

section
variable {k : ℕ} {h : ℝ} {P : ℂ → ℂ} {D K' : Set ℂ} {ρ E : ℂ → ℂ} {h₁ : ℝ} {P₁ : ℂ → ℂ}
  {D₁ K₁' : Set ℂ} {ρ₁ E₁ : ℂ → ℂ}
  (H : Filled (Uk F V k) (Kk F 𝔅 k) (Yk F 𝔅 b₀ k) h P D K' ρ E)
  (H₁ : Filled (Uk F V (k + 1)) (Kk F 𝔅 (k + 1)) (Yk F 𝔅 b₀ (k + 1)) h₁ P₁ D₁ K₁' ρ₁ E₁)
include H H₁

/-- **The dynamics in the covers.** -/
theorem lift_f : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D₁ ∧ MapsTo g D₁ D ∧ (∀ z ∈ D₁, ρ (g z) =
    F (ρ₁ z)) ∧ (∀ w, {z ∈ D₁ | g z = w}.encard ≤ 2) ∧ ∀ A, IsCompact A → A ⊆ D → IsCompact (D₁ ∩
    g ⁻¹' A) := by
  obtain ⟨O, o1, o2, o3, o4⟩ := H.near
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := exists_inv o1 (H.holo.mono o3) o4
  have hG : DifferentiableOn ℂ (fun z => F (ρ₁ z)) D₁ := B.entire.comp_differentiableOn H₁.holo
  have hY : ∀ z ∈ K₁', F (ρ₁ z) ∈ Yk F 𝔅 b₀ k := fun z hz => B.img k ▸ mem_image_of_mem F (H₁.img
      ▸ mem_image_of_mem ρ₁ hz)
  obtain ⟨g, g1, g2, g3, -, T, d, t1, t2, t3, t4⟩ := lift_filled (G := fun z => F (ρ₁ z)) (g₀ :=
      fun z => σ (F (ρ₁ z))) (N := D₁ ∩ (fun z => F (ρ₁ z)) ⁻¹' (ρ '' O)) H H₁ hG
    (fun z hz => ⟨H₁.maps hz.1, fun h' => hz.2 (H₁.mem_k hz.1 h')⟩)
        (hG.continuousOn.isOpen_inter_preimage H₁.d_open s1)
    (fun z hz => ⟨H₁.sub hz, by obtain ⟨x, hx, e⟩ := H.sur_k (hY z hz); exact ⟨x, o2 hx, e⟩⟩)
        (s2.comp (hG.mono inter_subset_left) fun z hz => hz.2) (fun z hz => o3 (s3 hz.2))
        fun z hz => s4 _ hz.2
  have L : LiftC (Uk F V k) (Kk F 𝔅 k) (Yk F 𝔅 b₀ k) h P D K' ρ E (Uk F V (k + 1))
      (Kk F 𝔅 (k + 1)) (Yk F 𝔅 b₀ (k + 1)) h₁ P₁ D₁ K₁' ρ₁ E₁ F g T d :=
    { F := H, F₁ := H₁, o₁ := (B.u_open _).sdiff (B.k_cpt _).isClosed, g_diff :=
        B.entire.differentiableOn, g_ne := fun z hz hd => hz.2 (B.crit_k hz.1 hd), g_cov :=
        B.f_cov k, cont := g1.continuousOn, maps := g2, lift := g3
      core := fun z hz => H.mem_k (g2 (H₁.sub hz)) (by rw [g3 z (H₁.sub hz)]; exact y_sub k (hY z
          hz)), t_diff := t1, t_maps := t2, t_lift := t3, t_add := t4 }
  refine ⟨g, g1, g2, g3, ?_, fun A hA hAD => L.lift_proper hA hAD⟩
  obtain ⟨N, n1, n2, n3, -⟩ := B.deg k
  obtain ⟨O₁, p1, p2, p3, p4⟩ := H₁.near
  refine L.lift_two (N := O₁ ∩ ρ₁ ⁻¹' N) ((H₁.holo.continuousOn.mono p3).isOpen_inter_preimage p1
      n1) (fun z hz => ⟨p2 hz, n2 (H₁.img ▸ mem_image_of_mem ρ₁ hz)⟩) fun w => ?_
  have hi : InjOn ρ₁ {z ∈ O₁ ∩ ρ₁ ⁻¹' N | g z = w} := p4.mono fun z hz => hz.1.1
  rw [← hi.encard_image]
  refine (encard_le_encard ?_).trans (n3 (ρ w))
  rintro _ ⟨z, ⟨hz, rfl⟩, rfl⟩
  exact ⟨hz.2, (g3 z (p3 hz.1)).symm⟩

/-- **The inclusion in the covers.** -/
theorem lift_i :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D₁ ∧ MapsTo g D₁ D ∧ ∀ z ∈ D₁, ρ (g z) = ρ₁ z :=
  by
  obtain ⟨O, o1, o2, o3, o4, o5, o6, o7⟩ :=
    H₁.exists_disk (B.k_mono k) (B.step k) (B.u_bdd _) (B.k_sub _)
  obtain ⟨g₀, g1, g2, g3, g4, g5⟩ :=
    lift_disk H o1 o2 o3 o4 (fun x hx => o5 (B.y_mono k hx)) (o6.trans (B.u_anti k)) o7
  obtain ⟨g, q1, q2, q3, -⟩ :=
    lift_filled (G := ρ₁) (g₀ := fun z => g₀ (ρ₁ z)) (N := D₁ ∩ ρ₁ ⁻¹' O) H H₁ H₁.holo
      (fun z hz =>
        ⟨B.u_anti k (H₁.maps hz.1), fun h' => hz.2 (H₁.mem_k hz.1 (B.k_mono k h'))⟩)
      (H₁.holo.continuousOn.isOpen_inter_preimage H₁.d_open o1)
      (fun z hz => ⟨H₁.sub hz, o5 (H₁.img ▸ mem_image_of_mem ρ₁ hz)⟩)
      (g1.comp (H₁.holo.mono inter_subset_left) fun z hz => hz.2) (fun z hz => g2 hz.2)
      fun z hz => g4 _ hz.2
  exact ⟨g, q1, q2, q3⟩
end
end Bush

/-! ## The tower -/

/-- the tower over a bush, with the facts on `Y' k` -/
structure TowerX (F : ℂ → ℂ) (V 𝔅 : Set ℂ) (b₀ c₀ : ℂ) (p : ℕ) [NeZero p]
    (C : ZMod p → Set ℂ) (U Y' : ℕ → Set ℂ) (pr fs is : ℕ → ℂ → ℂ) : Prop where
  tower : Tower p U (fun k i => Y' k ∩ pr k ⁻¹' C i) fs is
  proj : Proj F V 𝔅 b₀ U Y' pr fs is
  bdd : ∀ k, Bornology.IsBounded (U k)
  /-- the critical point of `fs k` lies over that of `F` -/
  crit : ∀ k, ∃ x ∈ Y' (k + 1) ∩ pr (k + 1) ⁻¹' C 0, pr (k + 1) x = c₀ ∧ deriv (fs k) x = 0
  y_sub : ∀ k, Y' k ⊆ U k
  y_cpt : ∀ k, IsCompact (Y' k)
  y_conn : ∀ k, IsConnected (Y' k)
  y_full : ∀ k, IsPreconnected (Y' k)ᶜ
  c_img : ∀ k i, pr k '' (Y' k ∩ pr k ⁻¹' C i) = C i
  f_img : ∀ k, fs k '' Y' (k + 1) = Y' k
  i_img : ∀ k, Y' k ⊆ is k '' Y' (k + 1)
  i_near : ∀ k, ∃ O, IsOpen O ∧ Y' (k + 1) ⊆ O ∧ O ⊆ U (k + 1) ∧ InjOn (is k) O

theorem tower_exists {F : ℂ → ℂ} {V 𝔅 : Set ℂ} {b₀ c₀ : ℂ} (B : Bush F V 𝔅 b₀ c₀) {p : ℕ}
    [NeZero p] {C : ZMod p → Set ℂ} (H : Flowers F (Yk F 𝔅 b₀ 0) c₀ p C) :
    ∃ U Y' pr fs is, TowerX F V 𝔅 b₀ c₀ p C U Y' pr fs is := by
  choose h P U Y' pr E hf using B.covers
  choose fs f1 f2 f3 f4 f5 using fun k => B.lift_f (hf k) (hf (k + 1))
  choose is i1 i2 i3 using fun k => B.lift_i (hf k) (hf (k + 1))
  have hCY : ∀ k i, C i ⊆ Yk F 𝔅 b₀ k := fun k i => (H.sub i).trans (B.y_le k)
  have hcp := fun k i => (hf k).copy (hCY k i) (H.cpt i) (H.conn i) (H.full i) (H.nontriv i)
  have hUo : ∀ k, IsOpen (U k) := fun k => (hf k).d_open
  have hYU : ∀ k, Y' k ⊆ U k := fun k => (hf k).sub
  -- `fs` and `is` on the copies
  have hfY : ∀ k, ∀ x ∈ U (k + 1), pr (k + 1) x ∈ Yk F 𝔅 b₀ (k + 1) → fs k x ∈ Y' k :=
      fun k x hx hx' => (hf k).mem_k (f2 k hx) (by rw [f3 k x hx]; exact Bush.y_sub k (B.img k ▸
      mem_image_of_mem F hx'))
  have hiY : ∀ k, ∀ x ∈ U (k + 1), pr (k + 1) x ∈ Kk F 𝔅 k → is k x ∈ Y' k := fun k x hx hx' =>
      (hf k).mem_k (i2 k hx) (by rwa [i3 k x hx])
  have hpY : ∀ k, ∀ x ∈ Y' k, pr k x ∈ Yk F 𝔅 b₀ k := fun k x hx => (hf k).img ▸ mem_image_of_mem
      _ hx
  have hfs : ∀ k i, fs k '' (Y' (k + 1) ∩ pr (k + 1) ⁻¹' C i) = Y' k ∩ pr k ⁻¹' C (i + 1) :=
      fun k i => by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hfY k x (hYU _ hx.1) (hpY _ x hx.1),
        by rw [mem_preimage, f3 k x (hYU _ hx.1), ← H.cyc]; exact mem_image_of_mem F hx.2⟩
    · obtain ⟨l, hl, e⟩ : pr k y ∈ F '' C i := H.cyc i ▸ hy.2
      obtain ⟨x, hx, rfl⟩ := (hf (k + 1)).sur_k (hCY (k + 1) i hl)
      exact ⟨x, ⟨hx, hl⟩, (hf k).inj_k (hfY k x (hYU _ hx) (hpY _ x hx)) hy.1 (by rw [f3 k x (hYU
          _ hx), e])⟩
  -- derivatives
  have hdf : ∀ k, ∀ x ∈ U (k + 1), deriv (pr k) (fs k x) * deriv (fs k) x = deriv F (pr (k + 1) x)
      * deriv (pr (k + 1)) x := fun k x hx => by
    have h1 : (fun z => pr k (fs k z)) =ᶠ[𝓝 x] fun z => F (pr (k + 1) z) :=
        by filter_upwards [(hUo _).mem_nhds hx] with z hz using f3 k z hz
    have d1 := ((f1 k).differentiableAt ((hUo _).mem_nhds hx)).hasDerivAt
    have d2 := ((hf k).holo.differentiableAt ((hUo _).mem_nhds (f2 k hx))).hasDerivAt
    have d3 := ((hf (k + 1)).holo.differentiableAt ((hUo _).mem_nhds hx)).hasDerivAt
    have d4 := (B.entire (pr (k + 1) x)).hasDerivAt
    have e1 : deriv (fun z => pr k (fs k z)) x = _ := (d2.comp x d1).deriv
    have e2 : deriv (fun z => F (pr (k + 1) z)) x = _ := (d4.comp x d3).deriv
    rw [← e1, ← e2]; exact h1.deriv_eq
  have hdi : ∀ k, ∀ x ∈ U (k + 1), deriv (is k) x ≠ 0 := fun k x hx h0 => (hf (k + 1)).imm x hx (by
    have h1 : (fun z => pr k (is k z)) =ᶠ[𝓝 x] pr (k + 1) :=
      by filter_upwards [(hUo _).mem_nhds hx] with z hz using i3 k z hz
    have d1 := ((i1 k).differentiableAt ((hUo _).mem_nhds hx)).hasDerivAt
    have d2 := ((hf k).holo.differentiableAt ((hUo _).mem_nhds (i2 k hx))).hasDerivAt
    have e1 : deriv (fun z => pr k (is k z)) x = _ := (d2.comp x d1).deriv
    rw [← h1.deriv_eq, e1, h0, mul_zero])
  have hcr : ∀ k, ∀ x ∈ U (k + 1), deriv (fs k) x = 0 → x ∈ Y' (k + 1) ∩ pr (k + 1) ⁻¹' C 0 :=
      fun k x hx h0 => by
    have h1 := hdf k x hx
    rw [h0, mul_zero] at h1
    have h2 : deriv F (pr (k + 1) x) = 0 := (mul_eq_zero.1 h1.symm).resolve_right ((hf (k +
        1)).imm x hx)
    have h3 : x ∈ Y' (k + 1) := (hf (k + 1)).mem_k hx (B.crit_k ((hf (k + 1)).maps hx) h2)
    obtain ⟨N, -, n2, -, n4⟩ := B.deg k
    have h4 : pr (k + 1) x = c₀ := (n4 ▸ ⟨n2 (hpY _ x h3), h2⟩ : pr (k + 1) x ∈ ({c₀} : Set ℂ))
    exact ⟨h3, by rw [mem_preimage, h4]; exact H.crit⟩
  have hnear : ∀ k, ∃ O, IsOpen O ∧ Y' (k + 1) ⊆ O ∧ O ⊆ U (k + 1) ∧ InjOn (is k) O := fun k => by
    obtain ⟨O, o1, o2, o3, o4⟩ := (hf (k + 1)).near
    exact ⟨O, o1, o2, o3, fun x hx y hy e => o4 hx hy (by rw [← i3 k x (o3 hx), ← i3 k y (o3 hy),
        e])⟩
  have hclo : ∀ k, IsClosed (⋃ i, Y' k ∩ pr k ⁻¹' C i) := fun k => isClosed_iUnion_of_finite fun i
      => (hcp k i).1.isClosed
  refine ⟨U, Y', pr, fs, is,
    { tower := ?_, proj := ⟨fun k => ⟨h k, P k, E k, hf k⟩, f3, i3⟩, bdd := fun k => (hf k).bdd,
        crit := fun k => ?_, y_sub := hYU, y_cpt := fun k => (hf k).cpt, y_conn :=
        fun k => (hf k).conn, y_full := fun k => (hf k).full
      c_img := fun k i => (hcp k i).2.2.2.2, f_img := fun k => ?_, i_img := fun k y hy => ?_,
          i_near := hnear }⟩
  · refine
      { holes := fun k => ⟨H.two_le, (hf k).disk, fun i => (hcp k i).1, fun i => (hcp k i).2.1,
          fun i => (hcp k i).2.2.2.1, fun i => (hcp k i).2.2.1, fun i => inter_subset_left.trans
          (hYU k), fun i j hij => disjoint_left.2 fun x hx hx' => disjoint_left.1 (H.disj i j hij)
          hx.2 hx'.2⟩
        f_holo := f1, f_maps := f2, f_cover := fun k => ?_, f_two := f4, f_cyc := hfs, f_crit :=
            fun k x hx => hcr k x hx.1 hx.2, i_imm := fun k => ?_, comm := fun k => ?_ }
    · refine cov_of_proper ?_ ((hUo k).sdiff (hclo k)) ((f1 k).mono sdiff_subset)
        (fun x hx => ⟨f2 k hx.1, hx.2⟩) (fun x hx h0 => hx.2 (mem_iUnion.2 ⟨0 + 1,
        hfs k 0 ▸ mem_image_of_mem _ (hcr k x hx.1 h0)⟩)) fun M hM hMs => ?_
      · have : U (k + 1) \ fs k ⁻¹' (⋃ i, Y' k ∩ pr k ⁻¹' C i) = U (k + 1) ∩ fs k ⁻¹' (⋃ i,
          Y' k ∩ pr k ⁻¹' C i)ᶜ := by rw [Set.sdiff_eq, preimage_compl]
        rw [this]; exact (f1 k).continuousOn.isOpen_inter_preimage (hUo _) (hclo k).isOpen_compl
      · rw [show U (k + 1) \ fs k ⁻¹' (⋃ i, Y' k ∩ pr k ⁻¹' C i) ∩ fs k ⁻¹' M = U (k + 1)
          ∩ fs k ⁻¹' M from Subset.antisymm (fun x hx => ⟨hx.1.1, hx.2⟩) fun x hx => ⟨⟨hx.1,
          (hMs hx.2).2⟩, hx.2⟩]
        exact f5 k M hM (hMs.trans sdiff_subset)
    · refine ⟨i1 k, i2 k, hdi k, fun i => Subset.antisymm (fun x hx => ?_) fun x hx => ⟨hYU _
        hx.1, ?_⟩, fun i => Subset.antisymm ?_ fun y hy => ?_, fun i => ?_⟩
      · have h1 : pr (k + 1) x ∈ C i := by rw [← i3 k x hx.1]; exact hx.2.2
        exact ⟨(hf (k + 1)).mem_k hx.1 (Bush.y_sub _ (hCY _ i h1)), h1⟩
      · exact ⟨hiY k x (hYU _ hx.1) (Bush.y_sub _ (hCY _ i hx.2)),
          by rw [mem_preimage, i3 k x (hYU _ hx.1)]; exact hx.2⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨hiY k x (hYU _ hx.1) (Bush.y_sub _ (hCY _ i hx.2)),
            by rw [mem_preimage, i3 k x (hYU _ hx.1)]; exact hx.2⟩
      · obtain ⟨x, hx, e⟩ := (hf (k + 1)).sur_k (hCY (k + 1) i hy.2)
        have hx' : pr (k + 1) x ∈ C i := by rw [e]; exact hy.2
        exact ⟨x, ⟨hx, hx'⟩, (hf k).inj_k (hiY k x (hYU _ hx) (Bush.y_sub _ (hCY _ i hx')))
            hy.1 (by rw [i3 k x (hYU _ hx), e])⟩
      · obtain ⟨O, o1, o2, o3, o4⟩ := hnear k
        exact ⟨O, o1, inter_subset_left.trans o2, o3, o4⟩
    · obtain ⟨x, hx, hxb⟩ := (hf (k + 2)).sur_k (B.y_mem (k + 2))
      have hxU := hYU _ hx
      have e1 : ∀ z ∈ U (k + 2), pr k (fs k (is (k + 1) z)) = F (pr (k + 2) z) :=
          fun z hz => by rw [f3 k _ (i2 _ hz), i3 _ z hz]
      have e2 : ∀ z ∈ U (k + 2), pr k (is k (fs (k + 1) z)) = F (pr (k + 2) z) :=
          fun z hz => by rw [i3 k _ (f2 _ hz), f3 _ z hz]
      have hb : F (pr (k + 2) x) ∈ Kk F 𝔅 k := by rw [hxb]; exact Bush.y_sub k (B.y_le k B.binv)
      exact lift_uniq (hUo k) (hf (k + 2)).d_conn.isPreconnected (hf k).holo (hf k).imm ((f1
          k).continuousOn.comp (i1 (k + 1)).continuousOn (i2 (k + 1))) ((i1 k).continuousOn.comp
          (f1 (k + 1)).continuousOn (f2 (k + 1)))
        (fun z hz => f2 k (i2 _ hz)) (fun z hz => (e1 z hz).trans (e2 z hz).symm) hxU
        ((hf k).inj_k ((hf k).mem_k (f2 k (i2 _ hxU)) (by rw [e1 x hxU]; exact hb))
            ((hf k).mem_k (i2 k (f2 _ hxU)) (by rw [e2 x hxU]; exact hb)) ((e1 x hxU).trans (e2 x
            hxU).symm))
  · obtain ⟨x, hx, e⟩ := (hf (k + 1)).sur_k (B.y_le (k + 1) B.c_mem)
    have hxU := hYU _ hx
    obtain ⟨N, -, -, -, n4⟩ := B.deg k
    have h1 : deriv F c₀ = 0 := (n4 ▸ mem_singleton c₀ : c₀ ∈ {z ∈ N | deriv F z = 0}).2
    refine ⟨x, ⟨hx, by rw [mem_preimage, e]; exact H.crit⟩, e, ?_⟩
    have h2 := hdf k x hxU
    rw [e, h1, zero_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left ((hf k).imm _ (f2 k hxU))
  · refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hfY k x (hYU _ hx) (hpY _ x hx))
      fun y hy => ?_
    obtain ⟨l, hl, e⟩ : pr k y ∈ F '' Yk F 𝔅 b₀ (k + 1) := B.img k ▸ hpY k y hy
    obtain ⟨x, hx, rfl⟩ := (hf (k + 1)).sur_k hl
    exact ⟨x, hx, (hf k).inj_k (hfY k x (hYU _ hx) hl) hy (by rw [f3 k x (hYU _ hx), e])⟩
  · obtain ⟨x, hx, e⟩ := (hf (k + 1)).sur_k (B.y_mono k (hpY k y hy))
    exact ⟨x, hx, (hf k).inj_k (hiY k x (hYU _ hx) (by rw [e]; exact Bush.y_sub k (hpY k y hy)))
        hy (by rw [i3 k x (hYU _ hx), e])⟩

/-! ## The tower of a chain -/

section
open MLC.Nc (Chain)
open MLC.FinOrb MLC.Rg MLC.Delay
variable {c : ℂ} {J N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} {p : ℕ} [NeZero p]

/--
**A6e, part 1.** Two levels `J < N` of a chain, `F = f^{n (J-1)}`, `n (N-1) = p n (J-1)`. -/
theorem tower_chain (C : Chain c N n t t' ρ y) (hJ : 1 ≤ J) (hN : J < N)
    (hp : p * n (J - 1) = n (N - 1)) :
    ∃ U Y' pr fs is,
      TowerX (f c)^[n (J - 1)] (Om c 0) (PBw.Lit c (n J)) 0 0 p
          (fun i => Bsh c (n (N - 1)) (n N) (n (J - 1) * i.val)) U Y' pr fs is ∧
        Little (p := p) U
          (fun k i => Y' k ∩ pr k ⁻¹' Bsh c (n (N - 1)) (n N) (n (J - 1) * i.val))
          (fun k i => Y' k ∩ pr k ⁻¹' ((f c)^[n (J - 1) * i.val] '' Tun.Kn c (n (N - 1))))
          fs is :=
  by
  have B := bush_chain (chain_le hJ hN.le C)
  obtain ⟨U, Y', pr, fs, is, X⟩ := tower_exists B (flowers_chain C hJ hN hp)
  exact
    ⟨U, Y', pr, fs, is, X,
      little_of_proj X.tower X.proj B.entire B.inv B.y_mono
        (fun k i => ⟨inter_subset_left, X.c_img k i⟩) (petals_bush C hJ hN hp)⟩
end

end MLC.Fl
