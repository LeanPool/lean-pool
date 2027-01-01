/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Right
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # At most `n + 2 L - 4` triangles

Here `n` is the number of corners and `L` the number of polygons. The proof does not use Euler's
formula. Consider the weights on the sides such that at every corner as much goes in as comes out.
They are determined by the values of `wind` on the triangles and along the polygons, and the bound
follows by comparing dimensions.

In the terms of the other half of the proof the bound is links + 2 ≤ triangles + boundary curves,
the inequality that replaces condition (C1) of Definition 2.1. -/

@[expose] public section

open Filter Topology

namespace VertexGuards

theorem exists_mid (a b : Pt) : ∃ m, m ∈ openSegment ℝ a b :=
  ⟨_, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩

/-- a value along a filter that depends linearly on the weights -/
theorem exists_val {M : Type*} [AddCommGroup M] [Module ℚ M] (φ : M →ₗ[ℚ] (Pt → ℚ)) {F : Filter Pt}
    [F.NeBot] (h : ∀ g, ∃ t, ∀ᶠ y in F, φ g y = t) : ∃ ψ : M →ₗ[ℚ] ℚ, ∀ g, ∀ᶠ y in F, φ g y = ψ g
      := by
  choose t ht using h
  refine ⟨{ toFun := t, map_add' := fun a b => ?_, map_smul' := fun s a => ?_ }, ht⟩
  · refine gm_unique (ht (a + b)) ?_
    filter_upwards [ht a, ht b] with y h1 h2
    rw [map_add, Pi.add_apply, h1, h2]
  · refine gm_unique (ht (s • a)) ?_
    filter_upwards [ht a] with y h1
    rw [map_smul, Pi.smul_apply, h1]; rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- weights on the pairs in `S`, as weights on all pairs -/
def wt (S : Finset (V × V)) : (S → ℚ) →ₗ[ℚ] (V → V → ℚ) where
  toFun g a b := if h : (a, b) ∈ S then g ⟨(a, b), h⟩ else 0
  map_add' g g' := by ext a b; by_cases h : (a, b) ∈ S <;> simp [h]
  map_smul' t g := by ext a b; by_cases h : (a, b) ∈ S <;> simp [h]

omit [Fintype V] in
theorem wt_mem {S : Finset (V × V)} {g : S → ℚ} {a b : V} (h : wt S g a b ≠ 0) : (a, b) ∈ S := by
  by_contra h1; exact h (dite_eq_right h1)

omit [Fintype V] in
theorem net_wt {S : Finset (V × V)} {g : S → ℚ} {a b : V} (h : net (wt S g) a b ≠ 0) :
    (a, b) ∈ S ∨ (b, a) ∈ S := by
  by_contra h1
  push Not at h1
  have h2 : wt S g a b = 0 := dite_eq_right h1.1
  have h3 : wt S g b a = 0 := dite_eq_right h1.2
  exact h (by rw [net, h2, h3, sub_zero])

/-- `wind` as a linear map -/
noncomputable def windL (p : V → Pt) : (V → V → ℚ) →ₗ[ℚ] (Pt → ℚ) where
  toFun c := wind p c
  map_add' c c' := by ext x; exact wind_add c c' x
  map_smul' t c := by ext x; exact wind_smul t c x

/-- what comes out minus what goes in, at the corners in `J` -/
noncomputable def flow (S : Finset (V × V)) (J : Finset V) : (S → ℚ) →ₗ[ℚ] (J → ℚ) where
  toFun g v := ∑ b, net (wt S g) v b
  map_add' g g' := by
    ext v; simp only [map_add, net, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  map_smul' t g := by
    ext v; simp only [map_smul, net, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

namespace Tiling

variable {O : Loops V} {I : Finset V} {T : Tiling O.p (O.W I)} {c : V → V → ℚ}

omit [Fintype V] in
theorem suppOn_wt {S : Finset (V × V)} (hS : S ⊆ T.D) (g : S → ℚ) :
    SuppOn T (wt S g) := fun _ _ h =>
  (net_wt h).imp (fun h => hS h) fun h => hS h

/-- one value on every open triangle -/
theorem val_op (hr : Rim O.p (O.W I)) (hc : Cyc c) (hs : SuppOn T c) {d : V × V} (hd : d ∈ T.D) :
    ∃ t, ∀ᶠ y in Al, y ∈ T.op d → wind O.p c y = t := by
  refine LC.on ((wind_lc O.inj hc).mono fun z hz hz' => ?_) (convex_inTri _ _ _).isPreconnected
    (exists_inTri (T.pos d hd))
  obtain ⟨e, he, h⟩ := hs.mem_trace hz'
  exact edge_free hr hd he h hz

omit [Fintype V] in
/-- on the left of a side lies its triangle -/
theorem op_side {d : V × V} (hd : d ∈ T.D) {m : Pt}
    (hm : m ∈ openSegment ℝ (O.p d.1) (O.p d.2)) :
    ∀ᶠ y in GmL (O.p d.1) (O.p d.2) m, y ∈ T.op d :=
  mem_inf_of_left (inTri_side (T.pos d hd) hm)

/-- the jump at a side is the weight -/
theorem jump_side (hr : Rim O.p (O.W I)) (hc : Cyc c) (hs : SuppOn T c) {d : V × V} (hd : d ∈ T.D)
    {m : Pt} (hm : m ∈ openSegment ℝ (O.p d.1) (O.p d.2)) :
    ∃ r, (∀ᶠ y in GmL (O.p d.2) (O.p d.1) m, wind O.p c y = r) ∧
      ∀ᶠ y in GmL (O.p d.1) (O.p d.2) m, wind O.p c y = r + net c d.1 d.2 := by
  refine wind_jump O.inj hc (fun e => (ne_of_ccw (T.pos d hd).ne').1 (by rw [e])) hm ?_
  intro a b h1 h2 h3 h4
  rcases hs a b h1 with h | h
  · rcases side_unique hr hd h hm h4 with e | e
    · exact h2 e
    · exact h3 e
  · rcases side_unique hr hd h hm (by rwa [segment_symm]) with e | e
    · exact h3 (Prod.ext (Prod.ext_iff.1 e).2 (Prod.ext_iff.1 e).1)
    · exact h2 (Prod.ext (Prod.ext_iff.1 e).2 (Prod.ext_iff.1 e).1)

/-- if all values are 0, all weights are 0 -/
theorem vanish (hr : Rim O.p (O.W I)) (hc : Cyc c) (hs : SuppOn T c)
    (h1 : ∀ d ∈ T.D, ∀ᶠ y in Al, y ∈ T.op d → wind O.p c y = 0)
    (h2 : ∀ v ∈ I, ∀ m ∈ openSegment ℝ (O.p v) (O.p (O.σ v)),
      ∀ᶠ y in GmL (O.p (O.σ v)) (O.p v) m, wind O.p c y = 0) (a b : V) : net c a b = 0 := by
  have key : ∀ d ∈ T.D, net c d.1 d.2 = 0 := by
    intro d hd
    obtain ⟨m, hm⟩ := exists_mid (O.p d.1) (O.p d.2)
    obtain ⟨r, h3, h4⟩ := jump_side hr hc hs hd hm
    have hne : O.p d.1 ≠ O.p d.2 := (ne_of_ccw (T.pos d hd).ne').1
    have hcm := ccw_seg (openSegment_subset_segment _ _ _ hm)
    have n1 := gmL_neBot hne hcm.ge
    have n2 := gmL_neBot hne.symm (z := m) (by rw [ccw_swap, hcm, neg_zero])
    have h5 : r + net c d.1 d.2 = 0 := by
      refine gm_unique h4 ?_
      filter_upwards [op_side hd hm, ((h1 d hd).filter_mono inf_le_right)] with y h6 h7 using h7 h6
    have h6 : r = 0 := by
      refine gm_unique h3 ?_
      rcases link_or_wall hd with h | h
      · filter_upwards [op_side h (by rw [openSegment_symm]; exact hm),
          ((h1 _ h).filter_mono inf_le_right)] with y h6 h7 using h7 h6
      · obtain ⟨u, w⟩ := d
        obtain ⟨h7, h8⟩ := O.mem_W.1 h
        have h8 : w = O.σ u := h8
        subst h8
        exact h2 u h7 m hm
    rw [h6, zero_add] at h5; exact h5
  by_contra h
  rcases hs a b h with h3 | h3
  · exact h (key _ h3)
  · rw [net_swap] at h
    exact h (by rw [key _ h3, neg_zero])

/-- if in and out are equal at all corners but one, they are equal everywhere -/
theorem cyc_flow (hr : Rim O.p (O.W I)) {S : Finset (V × V)} (hS : S ⊆ T.D) {v0 : V} {g : S → ℚ}
    (hg : flow S (I.erase v0) g = 0) : Cyc (wt S g) := by
  rw [cyc_iff]
  have h1 : ∀ a, a ≠ v0 → ∑ b, net (wt S g) a b = 0 := by
    intro a ha
    by_cases h : a ∈ I
    · exact congr_fun hg ⟨a, Finset.mem_erase.2 ⟨ha, h⟩⟩
    · refine Finset.sum_eq_zero fun b _ => ?_
      by_contra h2
      refine h ?_
      rcases net_wt h2 with h3 | h3
      · obtain ⟨c, hc⟩ := on_mem hr (hS h3); exact (O.mem_W.1 hc).1
      · obtain ⟨c, hc⟩ := on_mem hr (rho_mem (hS h3)); exact (O.mem_W.1 hc).1
  intro a
  by_cases ha : a = v0
  · subst ha
    have h2 : ∑ a, ∑ b, net (wt S g) a b = 0 := by
      simp only [net, Finset.sum_sub_distrib]
      rw [sub_eq_zero]; exact Finset.sum_comm
    rwa [Finset.sum_eq_single a (fun b _ hb => h1 b hb) (fun h => (h (Finset.mem_univ _)).elim)]
      at h2
  · exact h1 a ha

omit [Fintype V] in
theorem card_W (O : Loops V) (I : Finset V) : (O.W I).card = I.card :=
  Finset.card_image_of_injective _ fun _ _ e => (Prod.mk.inj e).1

/-- **At most `n + 2 L - 4` triangles**; `T.D.card` is 3 times their number. -/
theorem planar (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (T : Tiling O.p (O.W I))
    (hne : I.Nonempty) {ι : Type*} [DecidableEq ι] (f : V → ι) (hf : O.Same fun u v => f u = f v) :
    T.D.card + 12 ≤ 6 * (I.image f).card + 3 * I.card := by
  obtain ⟨v0, hv0⟩ := exists_first O.p (W := O.W I) (hne.image _)
  have hv0I : v0 ∈ I := by obtain ⟨b, hb⟩ := hv0.on; exact (O.mem_W.1 hb).1
  obtain ⟨S, hS, hSc, hS1, hS2⟩ := exists_dirs (T := T) hr.asym
  obtain ⟨R, hR, hRc, hR1, _⟩ := exists_reps (T := T) T.D subset_rfl fun d hd => rho_mem hd
  let K := LinearMap.ker (flow S (I.erase v0))
  have hcyc : ∀ g : K, Cyc (wt S g.val) := fun g => cyc_flow hr hS (LinearMap.mem_ker.1 g.property)
  let φ : K →ₗ[ℚ] (Pt → ℚ) := ((windL O.p).comp (wt S)).comp K.subtype
  have hφ : ∀ g : K, φ g = wind O.p (wt S g.val) := fun g => rfl
  -- the values on the triangles
  have h1 : ∀ r : R, ∃ ψ : K →ₗ[ℚ] ℚ, ∀ g, ∀ᶠ y in Al ⊓ 𝓟 (T.op r.val), φ g y = ψ g := by
    rintro ⟨r, hr'⟩
    have hrD := hR hr'
    have : (Al ⊓ 𝓟 (T.op r)).NeBot := by
      rw [inf_principal_neBot_iff]
      intro s hs
      obtain ⟨y, h2, h3⟩ := exists_gm (isOpen_inTri _ _ _) (exists_inTri (T.pos r hrD)) hs
      exact ⟨y, h3, h2⟩
    refine exists_val φ fun g => ?_
    obtain ⟨t, ht⟩ := val_op hr (hcyc g) (suppOn_wt hS _) hrD
    exact ⟨t, eventually_inf_principal.2 ht⟩
  choose ψ hψ using h1
  -- the values beside the polygons
  have h2 : ∀ l : (I.image f).erase (f v0), ∃ v ∈ I, f v = l.val := by
    rintro ⟨l, hl⟩
    exact Finset.mem_image.1 (Finset.mem_erase.1 hl).2
  choose w hwI hw using h2
  choose mid hmid using exists_mid
  have h3 : ∀ l, ∃ χ : K →ₗ[ℚ] ℚ, ∀ g, ∀ᶠ y in GmL (O.p (O.σ (w l))) (O.p (w l))
      (mid (O.p (w l)) (O.p (O.σ (w l)))), φ g y = χ g := by
    intro l
    have := gmL_neBot (O.pne (w l)).symm (z := mid (O.p (w l)) (O.p (O.σ (w l)))) (by
      rw [ccw_swap, ccw_seg (openSegment_subset_segment _ _ _ (hmid _ _)), neg_zero])
    refine exists_val φ fun g => ?_
    obtain ⟨a, _, ha⟩ := right_const hI hr (hcyc g) (suppOn_wt hS _)
    exact ⟨_, ha (w l) (hwI l) _ (hmid _ _)⟩
  choose χ hχ using h3
  let Φ : K →ₗ[ℚ] (R → ℚ) × (((I.image f).erase (f v0)) → ℚ) :=
    (LinearMap.pi ψ).prod (LinearMap.pi χ)
  -- count
  have d1 := LinearMap.finrank_range_add_finrank_ker (flow S (I.erase v0))
  have d2 := Submodule.finrank_le (LinearMap.range (flow S (I.erase v0)))
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at d1 d2
  rw [Finset.card_erase_of_mem hv0I] at d2
  have hI1 : 1 ≤ I.card := Finset.card_pos.2 hne
  have hL1 : 1 ≤ (I.image f).card := Finset.card_pos.2 (hne.image f)
  rw [card_W] at hSc
  by_contra hlt
  have d3 : Module.finrank ℚ ((R → ℚ) × (((I.image f).erase (f v0)) → ℚ)) < Module.finrank ℚ K := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_image_of_mem f hv0I)]
    have d4 : Module.finrank ℚ K = Module.finrank ℚ (LinearMap.ker (flow S (I.erase v0))) := rfl
    omega
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt d3 (f := Φ))
  have hg : Φ g = 0 := hg
  have e1 : ∀ r, ψ r g = 0 := fun r => congr_fun (Prod.ext_iff.1 hg).1 r
  have e2 : ∀ l, χ l g = 0 := fun l => congr_fun (Prod.ext_iff.1 hg).2 l
  obtain ⟨a, ha, ha'⟩ := right_const hI hr (hcyc g) (suppOn_wt hS _)
  have ha0 : ∀ v ∈ I, a v = 0 := by
    intro v hv
    by_cases h : f v = f v0
    · rw [hf a ha v v0 h]; exact right_zero hI hr (hcyc g) (suppOn_wt hS _) hv0 ha'
    · let l : (I.image f).erase (f v0) := ⟨f v, Finset.mem_erase.2 ⟨h, Finset.mem_image_of_mem f
        hv⟩⟩
      rw [hf a ha v (w l) (hw l).symm]
      have := gmL_neBot (O.pne (w l)).symm (z := mid (O.p (w l)) (O.p (O.σ (w l)))) (by
        rw [ccw_swap, ccw_seg (openSegment_subset_segment _ _ _ (hmid _ _)), neg_zero])
      have h4 := hχ l g
      rw [e2 l] at h4
      exact gm_unique (ha' (w l) (hwI l) _ (hmid _ _)) h4
  have hv := vanish (T := T) hr (hcyc g) (suppOn_wt hS _) (by
      intro d hd
      obtain ⟨r, hr', hs⟩ := hR1 d hd
      have h4 := hψ ⟨r, hr'⟩ g
      rw [e1, eventually_inf_principal, ← hs.op_eq (hR hr')] at h4
      exact h4) (by
      intro v hv m hm
      have := ha' v hv m hm
      rwa [ha0 v hv] at this)
  refine hg0 (Subtype.ext (funext fun e => ?_))
  obtain ⟨⟨x, y⟩, he⟩ := e
  have h4 := hv x y
  have h5 : wt S g.val y x = 0 := dite_eq_right (hS2 _ he)
  have h6 : wt S g.val x y = g.val ⟨(x, y), he⟩ := dite_eq_left he
  rw [net, h5, h6, sub_zero] at h4
  exact h4

end Tiling

end VertexGuards
