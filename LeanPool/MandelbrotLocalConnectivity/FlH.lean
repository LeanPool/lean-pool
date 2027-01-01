/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlG
public import LeanPool.MandelbrotLocalConnectivity.ParamFactsB
public import LeanPool.MandelbrotLocalConnectivity.PlaneArcsB
public import LeanPool.MandelbrotLocalConnectivity.FlE

/-!
# The primary islands

`isl_eq`: the island `C_i^{(t)}` (`Isl`, the component of `(𝐟^t)⁻¹(C)` that contains `C t i`) is
`L t i ∩ (𝐟^t)⁻¹(C 0 (i + t))`. It is a full continuum (`isl_conn`, `isl_cpt`, `isl_full`).

`tw_onto`, `tw_onto_t`: the steps are onto. `isl_maps`, `isl_disj`: each island is over one hole,
and they are disjoint (from `Tower` alone).

*Proof.* The preimage of a continuum that contains the critical value is connected (`conn_pre`): a
relatively clopen part of it is mapped onto the continuum, and the critical value has only one
preimage.
-/

public section

open Set Filter Topology Complex Metric Function

namespace MLC.Fl
open MLC.Tw MLC.CanonProof

/-- `A` is an isolated part of `F⁻¹(B)`, `D ⊆ B` is connected, and some point of `D` has only one
preimage in `A`. Then `A ∩ F⁻¹(D)` is connected. -/
theorem conn_pre {F : ℂ → ℂ} {V A B O D : Set ℂ} (hV : IsOpen V) (hop : ∀ G ⊆ V, IsOpen G → IsOpen
    (F '' G)) (hF : ContinuousOn F V) (hA : IsCompact A) (hAV : A ⊆ V) (hO : IsOpen O) (hAO : A ⊆ O)
    (hi : O ∩ F ⁻¹' B ⊆ A) (hDB : D ⊆ B) (hDc : IsClosed D) (hD : IsPreconnected D) (hw : ∃ w ∈ D,
        ∀ z ∈ A, ∀ z' ∈ A, F z = w → F z' = w → z = z') : IsPreconnected (A ∩ F ⁻¹' D) := by
  have hQ : IsCompact (A ∩ F ⁻¹' D) := hA.of_isClosed_subset ((hF.mono
      hAV).preimage_isClosed_of_isClosed hA.isClosed hDc) inter_subset_left
  -- a clopen part is mapped onto `D`
  have key : ∀ t t' : Set ℂ, IsClosed t → IsClosed t' → A ∩ F ⁻¹' D ⊆ t ∪ t' → (A ∩ F ⁻¹' D ∩
      t).Nonempty → A ∩ F ⁻¹' D ∩ (t ∩ t') = ∅ → D ⊆ F '' (A ∩ F ⁻¹' D ∩ t) := fun t t' ht ht' hu
      hne hd => by
    have h1 : IsCompact (F '' (A ∩ F ⁻¹' D ∩ t)) := (hQ.inter_right ht).image_of_continuousOn
        (hF.mono fun x hx => hAV hx.1.1)
    have h2 : IsOpen (F '' ((O ∩ V) \ (A ∩ F ⁻¹' D ∩ t'))) := hop _ (fun x hx => hx.1.2)
        ((hO.inter hV).sdiff (hQ.inter_right ht').isClosed)
    have h3 : D ∩ F '' ((O ∩ V) \ (A ∩ F ⁻¹' D ∩ t')) ⊆ F '' (A ∩ F ⁻¹' D ∩ t) := by
      rintro _ ⟨hz, z, ⟨⟨hzO, hzV⟩, hz'⟩, rfl⟩
      have h4 : z ∈ A ∩ F ⁻¹' D := ⟨hi ⟨hzO, hDB hz⟩, hz⟩
      exact ⟨z, ⟨h4, (hu h4).resolve_right fun h => hz' ⟨h4, h⟩⟩, rfl⟩
    have h5 : D ⊆ F '' ((O ∩ V) \ (A ∩ F ⁻¹' D ∩ t')) ∪ (F '' (A ∩ F ⁻¹' D ∩ t))ᶜ := fun d hd' => by
      by_cases h : d ∈ F '' (A ∩ F ⁻¹' D ∩ t)
      · obtain ⟨z, hz, rfl⟩ := h
        exact .inl ⟨z, ⟨⟨hAO hz.1.1, hAV hz.1.1⟩, fun h' => (hd ▸ (⟨hz.1, hz.2, h'.2⟩
            : z ∈ A ∩ F ⁻¹' D ∩ (t ∩ t')) : z ∈ (∅ : Set ℂ))⟩, rfl⟩
      · exact .inr h
    obtain ⟨z, hz⟩ := hne
    have h6 : D ∩ (F '' ((O ∩ V) \ (A ∩ F ⁻¹' D ∩ t')) ∩ (F '' (A ∩ F ⁻¹' D ∩ t))ᶜ) = ∅ :=
        eq_empty_of_forall_notMem fun d hd' => hd'.2.2 (h3 ⟨hd'.1, hd'.2.1⟩)
    by_contra hcon
    obtain ⟨d, hd', hd''⟩ := not_subset.1 hcon
    obtain ⟨x, hx⟩ := hD _ _ h2 h1.isClosed.isOpen_compl h5 ⟨F z, hz.1.2, (h5
        hz.1.2).resolve_right fun h => h ⟨z, hz, rfl⟩⟩ ⟨d, hd', hd''⟩
    exact (h6 ▸ hx : x ∈ (∅ : Set ℂ))
  refine isPreconnected_closed_iff.2 fun t t' ht ht' hu hn hn' => ?_
  by_contra hd
  rw [not_nonempty_iff_eq_empty] at hd
  obtain ⟨w, hwD, hw'⟩ := hw
  obtain ⟨z, hz, e⟩ := key t t' ht ht' hu hn hd hwD
  obtain ⟨z', hz', e'⟩ := key t' t ht' ht (by rwa [union_comm]) hn' (by rwa [inter_comm t']) hwD
  have := hw' z hz.1.1 z' hz'.1.1 e e'
  subst this
  exact (hd ▸ (⟨hz.1, hz.2, hz'.2⟩ : z ∈ A ∩ F ⁻¹' D ∩ (t ∩ t')) : z ∈ (∅ : Set ℂ))

/-- a compact subset of a disk is in a compact subset of the disk with connected complement
-/
lemma unif_full {U Q : Set ℂ} (hU : ∃ ψ a, Unif ψ U a) (hQ : IsCompact Q) (hQU : Q ⊆ U) :
    ∃ M, IsCompact M ∧ IsPreconnected Mᶜ ∧ Q ⊆ M ∧ M ⊆ U :=
  by
  obtain ⟨ψ, a, hψ⟩ := hU
  obtain ⟨σ, -, s2, s3, s4, s5⟩ := exists_inv isOpen_ball hψ.diff hψ.inj
  rw [hψ.image] at s2 s3 s4
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ σ '' Q ⊆ closedBall 0 r :=
    by
    obtain ⟨r, h1, h2⟩ :=
      exists_lt_subset_ball (hQ.image_of_continuousOn (s2.continuousOn.mono hQU)).isClosed
        (by rintro _ ⟨x, hx, rfl⟩; exact s3 (hQU hx))
    exact
      ⟨max r (1 / 2), by positivity, max_lt h1 (by norm_num),
        h2.trans
          (ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_left _ _)))⟩
  have hs : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hm : MapsTo (fun z : ℂ => (r : ℂ) * z) (closedBall 0 1) (closedBall 0 r) :=
    fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le]; nlinarith
  have hne : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  refine
    ⟨ψ '' closedBall 0 r,
      (isCompact_closedBall _ _).image_of_continuousOn (hψ.diff.continuousOn.mono hs), ?_,
      fun x hx => ⟨σ x, hr ⟨x, hx, rfl⟩, s4 x (hQU hx)⟩, by rw [← hψ.image]; exact image_mono hs⟩
  have :=
    ParamFacts.disk_compl (B := fun z => ψ (r * z))
      (hψ.diff.continuousOn.comp (by fun_prop) (hm.mono_right hs)) fun x hx y hy e =>
      mul_left_cancel₀ hne (hψ.inj (hs (hm hx)) (hs (hm hy)) e)
  convert this using 2
  ext x; constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z / r, ?_, by simp only []; congr 1; field_simp⟩
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_div, norm_real, Real.norm_of_nonneg hr0.le]; exact (div_le_one hr0).2 hz
  · rintro ⟨z, hz, rfl⟩; exact ⟨_, hm hz, rfl⟩

/-- a disk contains the bounded components of the complement of a compact subset
-/
lemma unif_hull {U Q : Set ℂ} (hU : ∃ ψ a, Unif ψ U a) (hQ : IsCompact Q)
    (hQU : Q ⊆ U) {x : ℂ}
    (hb : Bornology.IsBounded (connectedComponentIn Qᶜ x)) :
    connectedComponentIn Qᶜ x ⊆ U :=
  by
  obtain ⟨M, m1, m2, m3, m4⟩ := unif_full hU hQ hQU
  refine fun y hy => m4 (by_contra fun hyM => ?_)
  have h1 : Mᶜ ⊆ connectedComponentIn Qᶜ x := by
    rw [connectedComponentIn_eq hy];
    exact m2.subset_connectedComponentIn hyM (compl_subset_compl.2 m3)
  exact
    NormedSpace.unbounded_univ ℝ ℂ
      ((m1.isBounded.union (hb.subset h1)).subset (by rw [union_compl_self]))

section
variable {p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ}
  (T : Tower p U C fs is)
include T

lemma tw_open (k : ℕ) : ∀ G ⊆ U (k + 1), IsOpen G → IsOpen (fs k '' G) := by
  have h1 : AnalyticOnNhd ℂ (fs k) (U (k + 1)) := (T.f_holo k).analyticOnNhd (T.opn _)
  rcases h1.is_constant_or_isOpen (tw_conn T _).isPreconnected with ⟨w, hw⟩ | h
  · obtain ⟨x, hx, y, hy, hxy⟩ := (T.holes k).nontriv (0 + 1)
    rw [← T.f_cyc] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
    exact absurd ((hw _ ((T.holes _).sub _ hx')).trans (hw _ ((T.holes _).sub _ hy')).symm) hxy
  · exact h

lemma tw_open_t (k t : ℕ) : ∀ G ⊆ U (k + t), IsOpen G → IsOpen (ft fs k t '' G) := by
  induction t with
  | zero => intro G _ h; convert h using 1; exact image_id _
  | succ t ih =>
    intro G hG h
    have :=
      ih (fs (k + t) '' G) (by rintro _ ⟨x, hx, rfl⟩; exact T.f_maps _ (hG hx))
        (tw_open T _ G hG h)
    rwa [image_image] at this

lemma ft_cont (t : ℕ) : ContinuousOn (ft fs 0 t) (U t) := by
  have := (T.ft_holo 0 t).continuousOn; rwa [zero_add] at this

/-- `fs k` is onto: its image is open and closed in the disk `U k` -/
theorem tw_onto (k : ℕ) : fs k '' U (k + 1) = U k :=
  by
  refine Subset.antisymm (image_subset_iff.2 (T.f_maps k)) fun w hw => ?_
  have h1 : IsOpen (fs k '' U (k + 1)) := tw_open T k _ subset_rfl (T.opn _)
  obtain ⟨x, hx⟩ := (tw_conn T (k + 1)).nonempty
  refine
    (tw_conn T k).isPreconnected.subset_of_closure_inter_subset h1
      ⟨fs k x, T.f_maps k hx, x, hx, rfl⟩ ?_ hw
  rintro y ⟨hy, hyU⟩
  obtain ⟨r, r1, r2⟩ := Metric.isOpen_iff.1 (T.opn k) y hyU
  have h2 : closedBall y (r / 2) ⊆ U k := (closedBall_subset_ball (by linarith)).trans r2
  have h3 : IsClosed (fs k '' (U (k + 1) ∩ fs k ⁻¹' closedBall y (r / 2))) :=
    ((tw_proper T k (isCompact_closedBall _ _) h2).image_of_continuousOn
        ((T.f_holo k).continuousOn.mono inter_subset_left)).isClosed
  have h4 : y ∈ closure (fs k '' (U (k + 1) ∩ fs k ⁻¹' closedBall y (r / 2))) :=
    by
    rw [mem_closure_iff_nhds] at hy ⊢
    intro O hO
    obtain ⟨_, ⟨h5, h6⟩, z, hz, rfl⟩ :=
      hy _ (inter_mem hO (closedBall_mem_nhds y (by positivity : 0 < r / 2)))
    exact ⟨_, h5, z, ⟨hz, h6⟩, rfl⟩
  rw [h3.closure_eq] at h4
  exact image_mono inter_subset_left h4

theorem tw_onto_t (k t : ℕ) : ft fs k t '' U (k + t) = U k := by
  induction t with
  | zero => exact image_id _
  | succ t ih =>
    have h1 : ft fs k (t + 1) = ft fs k t ∘ fs (k + t) := funext fun z => ft_succ _ _ _ _
    rw [h1, image_comp]; exact (congrArg _ (tw_onto T (k + t))).trans ih

/-- the island is over one hole -/
theorem isl_maps (t : ℕ) (i : ZMod p) : MapsTo (ft fs 0 t) (Isl U C fs t i) (C 0 (i + t)) :=
  by
  refine fun z hz => ?_
  obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 hz
  have hxC : ft fs 0 t x ∈ C 0 (i + t) := by
    have := T.ft_cyc 0 t i
    rw [zero_add] at this
    exact this ▸ mem_image_of_mem _ hx
  have h0 :=
    isPreconnected_connectedComponentIn (F := U t ∩ ft fs 0 t ⁻¹' ⋃ j, C 0 j) (x := x)
  have hxm : x ∈ connectedComponentIn (U t ∩ ft fs 0 t ⁻¹' ⋃ j, C 0 j) x :=
    mem_connectedComponentIn ⟨(T.holes t).sub i hx, mem_iUnion.2 ⟨_, hxC⟩⟩
  have h1 :
    IsPreconnected (ft fs 0 t '' connectedComponentIn (U t ∩ ft fs 0 t ⁻¹' ⋃ j, C 0 j) x) :=
    h0.image _ ((ft_cont T t).mono fun z hz => (connectedComponentIn_subset _ _ hz).1)
  by_contra hcon
  obtain ⟨y, hy, hy1, hy2⟩ :=
    isPreconnected_closed_iff.1 h1 (C 0 (i + t)) (⋃ j ∈ {j | j ≠ i + t}, C 0 j)
      ((T.holes 0).compact _).isClosed
      ((toFinite _).isClosed_biUnion fun j _ => ((T.holes 0).compact j).isClosed)
      (by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hz).2
        by_cases h : j = i + t
        · exact .inl (h ▸ hj)
        · exact .inr (mem_biUnion (s := {j | j ≠ i + t}) h hj))
      ⟨_, ⟨x, hxm, rfl⟩, hxC⟩
      (by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hz).2
        exact
          ⟨_, ⟨z, hz, rfl⟩, mem_biUnion (s := {j | j ≠ i + t}) (fun h => hcon (h ▸ hj)) hj⟩)
  obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 hy2
  exact disjoint_left.1 ((T.holes 0).disj _ _ hj) hj' hy1

theorem isl_disj (t : ℕ) {i j : ZMod p} (h : i ≠ j) :
    Disjoint (Isl U C fs t i) (Isl U C fs t j) :=
  disjoint_left.2 fun _ h1 h2 =>
    disjoint_left.1 ((T.holes 0).disj _ _ fun e => h (add_right_cancel e))
      (isl_maps T t i h1) (isl_maps T t j h2)

variable (H : Little U C L fs is)
include H

lemma pi_cpt (t : ℕ) (i : ZMod p) : IsCompact (L t i ∩ ft fs 0 t ⁻¹' C 0 (i + t)) :=
  (H.cpt t i).of_isClosed_subset
    (((ft_cont T t).mono (H.sub' t i)).preimage_isClosed_of_isClosed (H.cpt t i).isClosed
      ((T.holes 0).compact _).isClosed)
    inter_subset_left

lemma sub_pi (t : ℕ) (i : ZMod p) : C t i ⊆ L t i ∩ ft fs 0 t ⁻¹' C 0 (i + t) := fun z hz =>
    ⟨H.sub t i hz, by
  have := T.ft_cyc 0 t i; rw [zero_add] at this;
    exact this ▸ mem_image_of_mem _ hz⟩

lemma pi_conn (t : ℕ) (i : ZMod p) : IsPreconnected (L t i ∩ ft fs 0 t ⁻¹' C 0 (i + t)) :=
  by
  induction t generalizing i with
  | zero =>
    convert ((T.holes 0).conn i).isPreconnected using 1
    ext z; simp only [mem_inter_iff, mem_preimage, ft_zero, Nat.cast_zero, add_zero]
    exact ⟨fun h => h.2, fun h => ⟨H.sub 0 i h, h⟩⟩
  | succ t ih =>
    obtain ⟨O, o1, o2, o3⟩ := H.iso t i
    have e :
      L (t + 1) i ∩ ft fs 0 (t + 1) ⁻¹' C 0 (i + (t + 1 : ℕ)) =
        L (t + 1) i ∩ fs t ⁻¹' (L t (i + 1) ∩ ft fs 0 t ⁻¹' C 0 (i + 1 + t)) :=
      by
      ext z
      have h1 : ft fs 0 (t + 1) z = ft fs 0 t (fs t z) := by rw [ft_succ, zero_add]
      have h2 : i + ((t + 1 : ℕ) : ZMod p) = i + 1 + t := by push_cast; ring
      simp only [mem_inter_iff, mem_preimage, h1, h2]
      exact ⟨fun h => ⟨h.1, H.cyc t i ▸ mem_image_of_mem _ h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [e]
    refine
      conn_pre (T.opn _) (tw_open T t) (T.f_holo t).continuousOn (H.cpt _ i) (H.sub' _ i) o1
        o2 o3 inter_subset_left (pi_cpt T H t (i + 1)).isClosed (ih (i + 1)) ?_
    by_cases hi : i = 0
    · subst hi
      obtain ⟨c₀, c1, c2⟩ := H.crit t
      refine
        ⟨fs t c₀, sub_pi T H t _ (T.f_cyc t 0 ▸ mem_image_of_mem _ c1),
          fun z hz z' hz' h h' =>
          (c2 z (H.sub' _ _ hz) h).trans (c2 z' (H.sub' _ _ hz') h').symm⟩
    · obtain ⟨w, hw⟩ := ((T.holes t).conn (i + 1)).nonempty
      exact
        ⟨w, sub_pi T H t _ hw, fun z hz z' hz' h h' =>
          H.inj t i hi hz hz' (h.trans h'.symm)⟩

/-- a connected set over `C 0 (i + t)` that meets `L t i` is in `L t i` -/
lemma pi_max {t : ℕ} {i : ZMod p} {Q : Set ℂ} (hQ : IsPreconnected Q)
    (hm : MapsTo (ft fs 0 t) Q (C 0 (i + t))) (hn : (Q ∩ L t i).Nonempty) :
    Q ⊆ L t i ∩ ft fs 0 t ⁻¹' C 0 (i + t) :=
  by
  obtain ⟨O, o1, o2, o3, o4⟩ := H.iso_t T t i
  have h1 : Q ⊆ O ∪ (L t i)ᶜ := fun x _ =>
    by
    by_cases h : x ∈ L t i
    exacts [.inl (o2 h), .inr h]
  by_contra hcon
  obtain ⟨x, hx, hx'⟩ := not_subset.1 hcon
  have hxL : x ∉ L t i := fun h => hx' ⟨h, hm hx⟩
  obtain ⟨y, hy, hy1, hy2⟩ :=
    hQ _ _ o1 (H.cpt t i).isClosed.isOpen_compl h1 (hn.mono (inter_subset_inter_right _ o2))
      ⟨x, hx, hxL⟩
  exact hy2 (o4 ⟨hy1, H.sub 0 _ (hm hy)⟩)

/-- **The primary island.** -/
theorem isl_eq (t : ℕ) (i : ZMod p) : Isl U C fs t i = L t i ∩ ft fs 0 t ⁻¹' C 0 (i + t) :=
  by
  have hsub : L t i ∩ ft fs 0 t ⁻¹' C 0 (i + t) ⊆ U t ∩ ft fs 0 t ⁻¹' ⋃ j, C 0 j :=
    fun z hz => ⟨H.sub' t i hz.1, mem_iUnion.2 ⟨_, hz.2⟩⟩
  refine Subset.antisymm (iUnion₂_subset fun x hx => ?_) fun z hz => ?_
  · have h0 :=
      isPreconnected_connectedComponentIn (F := U t ∩ ft fs 0 t ⁻¹' ⋃ j, C 0 j) (x := x)
    have hxm : x ∈ connectedComponentIn (U t ∩ ft fs 0 t ⁻¹' ⋃ j, C 0 j) x :=
      mem_connectedComponentIn (hsub (sub_pi T H t i hx))
    exact
      pi_max T H h0 (fun z hz => isl_maps T t i (mem_iUnion₂.2 ⟨x, hx, hz⟩))
        ⟨x, hxm, H.sub t i hx⟩
  · obtain ⟨x, hx⟩ := ((T.holes t).conn i).nonempty
    exact
      mem_iUnion₂.2
        ⟨x, hx, (pi_conn T H t i).subset_connectedComponentIn (sub_pi T H t i hx) hsub hz⟩

lemma isl_cpt (t : ℕ) (i : ZMod p) : IsCompact (Isl U C fs t i) := isl_eq T H t i ▸ pi_cpt T H t i
lemma sub_isl (t : ℕ) (i : ZMod p) : C t i ⊆ Isl U C fs t i := isl_eq T H t i ▸ sub_pi T H t i
lemma isl_conn (t : ℕ) (i : ZMod p) : IsConnected (Isl U C fs t i) :=
  ⟨((T.holes t).conn i).nonempty.mono (sub_isl T H t i), isl_eq T H t i ▸ pi_conn T H t i⟩
lemma isl_sub (t : ℕ) (i : ZMod p) : Isl U C fs t i ⊆ U t :=
  isl_eq T H t i ▸ fun _ hz => H.sub' t i hz.1
lemma isl_nt (t : ℕ) (i : ZMod p) : (Isl U C fs t i).Nontrivial :=
  ((T.holes t).nontriv i).mono (sub_isl T H t i)

/--
the island is full: a map of the hole would cover the complement of `C 0 (i + t)`
-/
theorem isl_full (t : ℕ) (i : ZMod p) : IsPreconnected (Isl U C fs t i)ᶜ :=
  by
  have hK := isl_cpt T H t i
  refine PlaneArcs.conn_of_unbounded hK fun x hx hb => hx ?_
  set Ω := connectedComponentIn (Isl U C fs t i)ᶜ x
  have hxΩ : x ∈ Ω := mem_connectedComponentIn hx
  have hΩU : Ω ⊆ U t := unif_hull (T.holes t).unif hK (isl_sub T H t i) hb
  have hΩo : IsOpen Ω := hK.isClosed.isOpen_compl.connectedComponentIn
  have hfr : frontier Ω ⊆ Isl U C fs t i := frontier_comp_subset hK.isClosed x
  have hcl : closure Ω ⊆ Ω ∪ Isl U C fs t i := by
    rw [closure_eq_self_union_frontier]; exact union_subset_union_right _ hfr
  have hclU : closure Ω ⊆ U t := hcl.trans (union_subset hΩU (isl_sub T H t i))
  have hcc : IsCompact (ft fs 0 t '' closure Ω) :=
    hb.isCompact_closure.image_of_continuousOn ((ft_cont T t).mono hclU)
  have hIC : ∀ z ∈ Isl U C fs t i, ft fs 0 t z ∈ C 0 (i + t) := fun z hz =>
    (isl_eq T H t i ▸ hz : z ∈ L t i ∩ _).2
  have hop : IsOpen (ft fs 0 t '' Ω) :=
    tw_open_t T 0 t Ω (by rwa [zero_add]) hΩo
  have h1 : MapsTo (ft fs 0 t) Ω (C 0 (i + t)) := fun z hz =>
    by
    by_contra hcon
    have h2 : (C 0 (i + t))ᶜ ⊆ ft fs 0 t '' Ω :=
      by
      refine
        ((T.holes 0).full (i + t)).subset_left_of_subset_union hop
          hcc.isClosed.isOpen_compl (disjoint_left.2 ?_) (fun y hy => ?_)
          ⟨_, hcon, z, hz, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩ h; exact h ⟨y, subset_closure hy, rfl⟩
      · by_cases h : y ∈ ft fs 0 t '' closure Ω
        · obtain ⟨u, hu, rfl⟩ := h
          exact .inl ⟨u, (hcl hu).resolve_right fun h => hy (hIC u h), rfl⟩
        · exact .inr h
    have h3 : (univ : Set ℂ) = C 0 (i + t) ∪ ft fs 0 t '' closure Ω :=
      by
      refine (eq_univ_of_forall fun y => ?_).symm
      by_cases h : y ∈ C 0 (i + t)
      exacts [.inl h, .inr (image_mono subset_closure (h2 h))]
    exact noncompact_univ ℂ (h3 ▸ ((T.holes 0).compact _).union hcc)
  obtain ⟨y, hy⟩ : (frontier Ω).Nonempty :=
    by
    rw [← ne_empty_iff_nonempty]
    intro h
    rcases (isClopen_iff_frontier_eq_empty.2 h).eq_univ ⟨x, hxΩ⟩ with h'
    exact NormedSpace.unbounded_univ ℝ ℂ (h' ▸ hb)
  have h2 :=
    pi_max T H (Q := closure Ω) isPreconnected_connectedComponentIn.closure
      (fun z hz => (hcl hz).elim (fun h => h1 h) fun h => hIC z h)
      ⟨y, frontier_subset_closure hy,
        (isl_eq T H t i ▸ hfr hy : y ∈ L t i ∩ _).1⟩
  rw [isl_eq T H]; exact h2 (subset_closure hxΩ)
end

end MLC.Fl
