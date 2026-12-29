/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AlignModel

/-! # `OuterArc` from the separation of the plane by arcs

`outerArc`: `AlignM.OuterArc` of `MLC/AlignModel.lean` ([Jas26a], proof of Lemma 4.4) follows from
`ArcsSep` (disjoint arcs do not separate the plane), which is proved in `MLC/PlaneArcsB.lean`.
-/

@[expose] public section

noncomputable section
open Set Filter Topology Metric unitInterval

namespace MLC.KahnTree
open MLC.Prim (Arc)
open MLC.AlignM (Sph Holes Disks OuterArc dn coe_dn dn_cont)
open AmpFinal (Proper Hom HomU Dj Trivial revp)

/--
**PROVED** (`PlaneArcs.arcsSep`; textbook plane topology, Janiszewski; [Newman, Elements of the
topology of plane sets of points, Chapter V]): the union of finitely many pairwise disjoint arcs
does not separate the plane.
-/
def ArcsSep : Prop :=
  ∀ 𝒜 : Set (Set ℂ),
    𝒜.Finite → (∀ A ∈ 𝒜, ∃ x z, Arc x z A) → 𝒜.PairwiseDisjoint id → IsPreconnected (⋃₀ 𝒜)ᶜ

/-! ## The outer arc -/

/-- open connected sets of the plane are arcwise connected -/
lemma arc_open {O : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O) {x y : ℂ} (hx : x ∈ O)
    (hy : y ∈ O) : ∃ A ⊆ O, Arc x y A :=
  by
  refine
    hc.induction₂' (fun x y => ∃ A ⊆ O, Arc x y A) (fun x hx => ?_)
      (fun a b c _ _ _ h h' => ?_) hx hy
  · obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hO x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hε)] with y hy
    have key : ∃ A ⊆ O, Arc x y A := by
      by_cases hxy : x = y
      · subst hxy; exact ⟨{ x }, singleton_subset_iff.2 hx, Arc.refl x⟩
      refine
        ⟨segment ℝ x y, ((convex_ball x ε).segment_subset (mem_ball_self hε) hy).trans h1,
          AffineMap.lineMap x y, 0, 1, zero_le_one,
          AffineMap.lineMap_continuous.continuousOn,
          (AffineMap.lineMap_injective ℝ hxy).injOn, by simp, by simp,
          (segment_eq_image_lineMap ℝ x y).symm⟩
    obtain ⟨A, h2, h3⟩ := key
    exact ⟨⟨A, h2, h3⟩, A, h2, h3.symm⟩
  · obtain ⟨A, a1, a2⟩ := h
    obtain ⟨B, b1, b2⟩ := h'
    obtain ⟨C, c1, c2⟩ := a2.triangle b2
    exact ⟨C, c1.trans (union_subset a1 b1), c2⟩

/-- an arc of the plane followed by a radial ray to `∞` -/
lemma to_infty {u v : ℂ} {A : Set ℂ} (hA : Arc u v A) (huv : u ≠ v) (hv : v ≠ 0) (hr : ∀ t : ℝ,
    1 < t → (t : ℂ) * v ∉ A) :
    ∃ γ : C(I, Sph), Function.Injective γ ∧ γ 0 = (u : Sph) ∧ γ 1 = OnePoint.infty ∧ ∀ t,
        t ≠ 0 → t ≠ 1 → ∃ w : ℂ, γ t = (w : Sph) ∧ w ≠ u ∧ (w ∈ A ∨ ∃ s : ℝ, 1 < s ∧ w = s * v) :=
        by
  obtain ⟨α, a, b, hab, hc, hi, e1, e2, e3⟩ := hA
  -- the arc on `[0, 1/2]`, the ray on `[1/2, 1]`
  let l : ℝ → ℝ := fun t => a + 2 * t * (b - a)
  have hl : ∀ t, 0 ≤ t → t ≤ 1 / 2 → l t ∈ Icc a b := fun t h0 h1 => ⟨by simp only [l]; nlinarith,
      by simp only [l]; nlinarith⟩
  let G : ℝ → Sph := fun t => if t ≤ 1 / 2 then ((α (l t) : ℂ) : Sph) else if t < 1 then ((((2 - 2
      * t)⁻¹ : ℝ) * v : ℂ) : Sph) else OnePoint.infty
  have g1 : ∀ t, t ≤ 1 / 2 → G t = ((α (l t) : ℂ) : Sph) := fun t h => ite_eq_left h
  have g2 : ∀ t, 1 / 2 < t → t < 1 → G t = ((((2 - 2 * t)⁻¹ : ℝ) * v : ℂ) : Sph) :=
      fun t h h' => by simp only [G]; rw [ite_eq_right (not_le.2 h), ite_eq_left h']
  have lh : l (1 / 2) = b := by simp only [l]; ring
  have gh : G (1 / 2) = (v : Sph) := by rw [g1 _ le_rfl, lh, e2]
  have g3 : G 1 = OnePoint.infty := by simp only [G]; rw [ite_eq_right (by norm_num),
      ite_eq_right (lt_irrefl _)]
  have inv1 : ∀ t : ℝ, 1 / 2 < t → t < 1 → 1 < (2 - 2 * t)⁻¹ := fun t h h' => (one_lt_inv₀ (by
      linarith)).2 (by linarith)
  have hcont : ContinuousOn G (Icc 0 1) := by
    have c1 : ContinuousOn G (Icc 0 (1 / 2)) := by
      refine ContinuousOn.congr (f := fun t => ((α (l t) : ℂ) : Sph)) ?_ fun t ht => g1 t ht.2
      exact OnePoint.continuous_coe.comp_continuousOn (hc.comp (by fun_prop) fun t ht => hl t ht.1
          ht.2)
    have c2 : ContinuousOn G (Icc (1 / 2) 1) := by
      intro t ht
      rcases ht.2.lt_or_eq with h1 | h1
      · have : ContinuousWithinAt (fun t : ℝ => ((((2 - 2 * t)⁻¹ : ℝ) * v : ℂ) : Sph))
          (Icc (1 / 2) 1) t := by
          refine (OnePoint.continuous_coe.continuousAt.comp ?_).continuousWithinAt
          have h0 : ContinuousAt (fun t : ℝ => 2 - 2 * t) t := by fun_prop
          have h2 : ContinuousAt (fun t : ℝ => (2 - 2 * t)⁻¹) t := h0.inv₀ (show 2 - 2 * t ≠ 0 by
              intro h; linarith)
          exact (Complex.continuous_ofReal.continuousAt.comp h2).mul continuousAt_const
        refine this.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h1)]
            with s hs hs'
          rcases hs.1.lt_or_eq with h3 | h3
          · exact g2 s h3 hs'
          · rw [← h3, gh]; norm_num
        · rcases ht.1.lt_or_eq with h3 | h3
          · exact g2 t h3 h1
          · rw [← h3, gh]; norm_num
      · subst h1
        rw [ContinuousWithinAt, g3]
        have h2 : Tendsto (fun t : ℝ => (((2 - 2 * t)⁻¹ : ℝ) * v : ℂ)) (𝓝[<] 1) (cocompact ℂ) := by
          rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
          have h3 : Tendsto (fun t : ℝ => 2 - 2 * t) (𝓝[<] 1) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_of_mem self_mem_nhdsWithin fun t (ht :
                t < 1) => show (0 : ℝ) < 2 - 2 * t by linarith⟩
            have : Tendsto (fun t : ℝ => 2 - 2 * t) (𝓝 1) (𝓝 (2 - 2 * 1)) := (by fun_prop :
                Continuous fun t : ℝ => 2 - 2 * t).tendsto 1
            simpa using this.mono_left nhdsWithin_le_nhds
          have h4 := (tendsto_inv_nhdsGT_zero.comp h3).atTop_mul_const (norm_pos_iff.2 hv)
          refine h4.congr' (eventually_of_mem self_mem_nhdsWithin fun t (ht : t < 1) => ?_)
          simp only [Function.comp_apply]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
        have h5 : Tendsto G (𝓝[<] 1) (𝓝 OnePoint.infty) := by
          have h6 := OnePoint.tendsto_coe_infty.comp (by rw [coclosedCompact_eq_cocompact]; exact
              h2 : Tendsto (fun t : ℝ => (((2 - 2 * t)⁻¹ : ℝ) * v : ℂ)) (𝓝[<] 1) (coclosedCompact
              ℂ))
          refine h6.congr' ?_
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (1 /
              2 : ℝ) < 1 by norm_num))] with t h7 h8
          exact (g2 t h8 h7).symm
        have h9 : Icc (1 / 2 : ℝ) 1 ⊆ Iio 1 ∪ {1} := fun t ht => ht.2.lt_or_eq
        refine Tendsto.mono_left ?_ (nhdsWithin_mono _ h9)
        rw [nhdsWithin_union, nhdsWithin_singleton]
        exact h5.sup (by rw [tendsto_pure_left]; intro s hs; rw [g3]; exact mem_of_mem_nhds hs)
    have : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num)
        (by norm_num)).symm
    rw [this]; exact c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc
  let γ : C(I, Sph) := ⟨fun t => G t,
      hcont.comp_continuous continuous_subtypeVal fun t => t.property⟩
  have cs : ∀ t : I, ((t : ℝ) ≤ 1 / 2 ∧ γ t = ((α (l t) : ℂ) : Sph) ∧ l t ∈ Icc a b)
      ∨ (1 / 2 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ γ t = ((((2 - 2 * t)⁻¹ : ℝ) * v : ℂ) : Sph)) ∨ (t =
      1 ∧ γ t = OnePoint.infty) := fun t => by
    rcases le_or_gt (t : ℝ) (1 / 2) with h | h
    · exact Or.inl ⟨h, g1 _ h, hl _ t.property.1 h⟩
    · rcases t.property.2.lt_or_eq with h' | h'
      · exact Or.inr (Or.inl ⟨h, h', g2 _ h h'⟩)
      · exact Or.inr (Or.inr ⟨Subtype.ext h', by change G t = _; rw [h', g3]⟩)
  have hAα : ∀ s ∈ Icc a b, α s ∈ A := fun s hs => e3 ▸ ⟨s, hs, rfl⟩
  have hab' : a < b := lt_of_le_of_ne hab fun h => huv (by rw [← e1, ← e2, h])
  have hli : ∀ t t' : ℝ, l t = l t' → t = t' := fun t t' h => by
    have h1 : (t - t') * (b - a) = 0 := by simp only [l] at h; linarith
    rcases mul_eq_zero.1 h1 with h2 | h2 <;> linarith
  have huA : u ∈ A := e1 ▸ hAα a (left_mem_Icc.2 hab)
  have inv2 : ∀ t t' : ℝ, t < 1 → t' < 1 → (2 - 2 * t)⁻¹ = (2 - 2 * t')⁻¹ → t = t' :=
      fun t t' _ _ h => by
    have := inv_injective h; linarith
  refine ⟨γ, fun t t' h => ?_, ?_, ?_, fun t t0 t1 => ?_⟩
  · rcases cs t with ⟨h1, h2, h3⟩ | ⟨h1, h1', h2⟩ | ⟨h1, h2⟩ <;> rcases cs t' with ⟨k1, k2, k3⟩
      | ⟨k1, k1', k2⟩ | ⟨k1, k2⟩ <;> rw [h2, k2] at h
    · exact Subtype.ext (hli _ _ (hi h3 k3 (OnePoint.coe_injective h)))
    · exact (hr _ (inv1 _ k1 k1') (OnePoint.coe_injective h ▸ hAα _ h3)).elim
    · exact (OnePoint.coe_ne_infty _ h).elim
    · exact (hr _ (inv1 _ h1 h1') ((OnePoint.coe_injective h).symm ▸ hAα _ k3)).elim
    · have h3 := mul_right_cancel₀ hv (OnePoint.coe_injective h)
      exact Subtype.ext (inv2 _ _ h1' k1' (by exact_mod_cast h3))
    · exact (OnePoint.coe_ne_infty _ h).elim
    · exact (OnePoint.infty_ne_coe _ h).elim
    · exact (OnePoint.infty_ne_coe _ h).elim
    · rw [h1, k1]
  · change G 0 = _
    rw [g1 0 (by norm_num)]
    have : l 0 = a := by simp [l]
    rw [this, e1]
  · exact g3
  · rcases cs t with ⟨h1, h2, h3⟩ | ⟨h1, h1', h2⟩ | ⟨h1, h2⟩
    · refine ⟨_, h2, fun h => t0 ?_, Or.inl (hAα _ h3)⟩
      have h4 := hi h3 (left_mem_Icc.2 hab) (h.trans e1.symm)
      have h5 : l 0 = a := by simp [l]
      exact Subtype.ext (hli _ _ (h4.trans h5.symm))
    · exact ⟨_, h2, fun h => hr _ (inv1 _ h1 h1') (h ▸ huA), Or.inr ⟨_, inv1 _ h1 h1', rfl⟩⟩
    · exact (t1 h1).elim

/-- a proper path does not meet the interior of the holes -/
lemma proper_int {F : Set Sph} {x : C(I, Sph)} (h : Proper F x) (t : I) :
    x t ∉ interior F := fun ht =>
  by
  have h1 : t ∈ closure (Ioo (0 : I) 1) := by rw [closure_Ioo zero_ne_one]; exact ⟨t.property.1,
                                                t.property.2⟩
  obtain ⟨s, hs, hs'⟩ := mem_closure_iff.1 h1 _ (isOpen_interior.preimage x.continuous) ht
  exact h.2.2 s hs'.1.ne' hs'.2.ne (interior_subset hs)

/-- a simple path in the plane is an arc -/
lemma arc_of {x : C(I, Sph)} (hi : Function.Injective x) (hx : ∀ t, x t ≠ OnePoint.infty) :
    ∃ u v, Arc u v {w : ℂ | (w : Sph) ∈ range x} :=
  by
  let α : ℝ → ℂ := fun t => dn (x (projIcc 0 1 zero_le_one t))
  have hα : ∀ t, ((α t : ℂ) : Sph) = x (projIcc 0 1 zero_le_one t) := fun t => coe_dn (hx _)
  have hc : Continuous α :=
    dn_cont.comp_continuous (x.continuous.comp continuous_projIcc) fun t => hx _
  refine
    ⟨α 0, α 1, α, 0, 1, zero_le_one, hc.continuousOn, fun s hs t ht h => ?_, rfl, rfl, ?_⟩
  · have h1 := hi ((hα s).symm.trans ((congrArg _ h).trans (hα t)))
    rw [projIcc_of_mem _ hs, projIcc_of_mem _ ht] at h1
    exact congrArg Subtype.val h1
  · ext w; constructor
    · rintro ⟨t, -, rfl⟩; exact ⟨_, (hα t).symm⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, t.property, OnePoint.coe_injective ((hα t).trans (by rw [projIcc_val]; exact ht))⟩

private lemma norm_radial_interpolation {ω : ℂ} {t : ℝ} (hω : 0 < ‖ω‖)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖((((1 - t) / ‖ω‖ + t : ℝ) : ℂ) * ω)‖ = 1 + t * (‖ω‖ - 1) := by
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg (div_nonneg (sub_nonneg.mpr ht.2) hω.le) ht.1)]
  field_simp
  ring

/-- **`OuterArc`**: the unbounded component of the complement of the disks and of disjoint arcs
touches a disk. -/
theorem outerArc (hA : ArcsSep) : OuterArc := by
  intro F hF L hL hd
  obtain ⟨ι, _, _, D, g, Δ, rfl⟩ := hF
  set F : Set Sph := (↑) '' (⋃ i, D i) ∪ {OnePoint.infty} with hFdef
  have mF : ∀ w : ℂ, (w : Sph) ∈ F ↔ w ∈ ⋃ i, D i := fun w => by
    rw [hFdef, mem_union, OnePoint.coe_injective.mem_set_image]
    exact or_iff_left (OnePoint.coe_ne_infty w)
  -- the representatives in the plane
  have hni : ∀ x ∈ L, ∀ t, x t ≠ OnePoint.infty := fun x hx t h => by
    by_cases t0 : t = 0
    · exact (hL x hx).2.1 (t0 ▸ h)
    by_cases t1 : t = 1
    · exact (hL x hx).2.2.1 (t1 ▸ h)
    exact (hL x hx).1.2.2 t t0 t1 (h ▸ Or.inr rfl)
  let pl : C(I, Sph) → Set ℂ := fun x => {w : ℂ | (w : Sph) ∈ range x}
  let 𝒜 : Set (Set ℂ) := pl '' {x | x ∈ L}
  have fA : 𝒜.Finite := (List.finite_toSet L).image _
  have aA : ∀ A ∈ 𝒜, ∃ x z, Arc x z A := by
    rintro _ ⟨x, hx, rfl⟩; exact arc_of (hL x hx).2.2.2 (hni x hx)
  have dA : 𝒜.PairwiseDisjoint id := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have h3 := (hd x hx y hy).resolve_left fun h => hne (by simp only [pl]; rw [h])
    exact disjoint_left.2 fun w hw hw' => disjoint_left.1 h3 hw hw'
  have hsep := hA 𝒜 fA aA dA
  have cA : IsCompact (⋃₀ 𝒜) := by
    rw [sUnion_eq_biUnion]
    exact fA.isCompact_biUnion fun A hA => by obtain ⟨x, z, h⟩ := aA A hA; exact h.isCompact
  have cD : IsCompact (⋃ i, D i) := isCompact_iUnion Δ.compact
  set X := (⋃ i, D i) ∪ ⋃₀ 𝒜 with hX
  have cX : IsCompact X := cD.union cA
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ∀ w ∈ X, ‖w‖ ≤ r := by
    obtain ⟨r, hr⟩ := cX.isBounded.exists_norm_le
    exact ⟨|r| + 1, by positivity, fun w hw => (hr w hw).trans ((le_abs_self r).trans (by
        linarith))⟩
  -- a far point and the outer component
  set P : ℂ := ((r + 1 : ℝ) : ℂ) with hP
  have nP : ‖P‖ = r + 1 := by rw [hP, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hPX : P ∈ Xᶜ := fun h => by have := hr P h; linarith
  set W := connectedComponentIn Xᶜ P with hW
  have oW : IsOpen W := cX.isClosed.isOpen_compl.connectedComponentIn
  have PW : P ∈ W := mem_connectedComponentIn hPX
  have WX : W ⊆ Xᶜ := connectedComponentIn_subset _ _
  have cW : IsPreconnected W := isPreconnected_connectedComponentIn
  have far : ∀ w : ℂ, r < ‖w‖ → w ∈ W := fun w hw => by
    have h1 : IsPreconnected {w : ℂ | r < ‖w‖} := by
      have := Annul.ext_conn (Real.log r); rwa [Real.exp_log hr0] at this
    have h2 : {w : ℂ | r < ‖w‖} ⊆ Xᶜ := fun v hv h => absurd (hr v h) (not_le.2 hv)
    exact h1.subset_connectedComponentIn (show r < ‖P‖ by rw [nP]; linarith) h2 hw
  -- the outer component touches a disk away from the arcs
  obtain ⟨q, qW, qD, qA⟩ : ∃ q ∈ closure W, q ∈ (⋃ i, D i) ∧ q ∉ ⋃₀ 𝒜 := by
    by_contra hcon
    push Not at hcon
    have h1 : (⋃₀ 𝒜)ᶜ ⊆ W := by
      refine hsep.subset_of_closure_inter_subset oW ⟨P, fun h => hPX (Or.inr h), PW⟩ ?_
      rintro w ⟨hw, hwA⟩
      have hwX : w ∈ Xᶜ := fun h => h.elim (fun h => hwA (hcon w hw h)) hwA
      obtain ⟨ε, hε, hε'⟩ := Metric.isOpen_iff.1 cX.isClosed.isOpen_compl w hwX
      obtain ⟨v, hv, hv'⟩ := Metric.mem_closure_iff.1 hw ε hε
      have h2 : ball w ε ⊆ connectedComponentIn Xᶜ v := (convex_ball w
          ε).isPreconnected.subset_connectedComponentIn (by rwa [mem_ball, dist_comm]) hε'
      rw [hW, connectedComponentIn_eq hv]; exact h2 (mem_ball_self hε)
    obtain ⟨i⟩ : Nonempty ι := inferInstance
    have h2 : g i 0 ∈ D i := by rw [← Δ.im i]; exact ⟨0, mem_closedBall_self zero_le_one, rfl⟩
    have h3 : g i 0 ∈ ⋃₀ 𝒜 := by
      by_contra h; exact WX (h1 h) (Or.inl (mem_iUnion.2 ⟨i, h2⟩))
    obtain ⟨_, ⟨x, hx, rfl⟩, t, ht⟩ := h3
    refine proper_int (hL x hx).1 t (ht ▸ mem_interior.2 ⟨(↑) '' (g i '' ball 0 1), ?_, ?_, ⟨_,
        ⟨0, mem_ball_self one_pos, rfl⟩, rfl⟩⟩)
    · rintro _ ⟨w, hw, rfl⟩
      exact (mF w).2 (mem_iUnion.2 ⟨i, by
        rw [← Δ.im i]
        exact image_mono ball_subset_closedBall hw⟩)
    · exact OnePoint.isOpenEmbedding_coe.isOpenMap _ ((g i).isOpenMap _ isOpen_ball)
  obtain ⟨i, qi⟩ := mem_iUnion.1 qD
  -- a radius of the chart that lands near `q`
  obtain ⟨u, ω, ui, uA, ωW, hrad⟩ : ∃ u ω, u ∈ D i ∧ u ∉ ⋃₀ 𝒜 ∧ ω ∈ W ∧ ∃ α : ℝ → ℂ,
      ContinuousOn α (Icc 0 1) ∧ α 0 = u ∧ α 1 = ω ∧ InjOn α (Icc 0 1) ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      α t ∈ W := by
    set q' := (g i).symm q with hq'
    have gq : g i q' = q := (g i).apply_symm_apply q
    let O : Set ℂ := (⋃₀ 𝒜 ∪ ⋃ j ∈ {j | j ≠ i}, D j)ᶜ
    have hO : IsOpen O := (cA.isClosed.union ((toFinite {j | j ≠ i}).isClosed_biUnion fun j _ =>
        (Δ.compact j).isClosed)).isOpen_compl
    have qO : q ∈ O := by
      rintro (h | h)
      · exact qA h
      · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h; exact disjoint_left.1 (Δ.disj j i hj) h qi
    obtain ⟨δ, hδ, hδ'⟩ := Metric.isOpen_iff.1 (hO.preimage (g i).continuous)
        q' (by rw [mem_preimage, gq]; exact qO)
    have hD : ∀ w : ℂ, g i w ∈ D i ↔ ‖w‖ ≤ 1 := fun w => by rw [← Δ.im i, (g
        i).injective.mem_set_image, mem_closedBall_zero_iff]
    have nq : ‖q'‖ ≤ 1 := (hD q').1 (gq ▸ qi)
    obtain ⟨_, h1, ω, rfl, hω⟩ : ∃ w ∈ W, ∃ ω, g i ω = w ∧ ω ∈ ball q' (δ / 2) := by
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 qW _ ((g i).isOpenMap _ (isOpen_ball : IsOpen (ball
          q' (δ / 2)))) ⟨q', mem_ball_self (half_pos hδ), gq⟩
      obtain ⟨ω, hω, rfl⟩ := hw; exact ⟨_, hw', ω, rfl, hω⟩
    have n1 : 1 < ‖ω‖ := not_le.1 fun h => WX h1 (Or.inl (mem_iUnion.2 ⟨i, (hD ω).2 h⟩))
    have nω : ‖ω‖ ≠ 0 := by linarith
    rw [mem_ball_iff_norm] at hω
    have n2 : ‖ω‖ - 1 < δ / 2 := by have := norm_sub_norm_le ω q'; linarith
    -- the radius
    let β : ℝ → ℂ := fun t => (((1 - t) / ‖ω‖ + t : ℝ) : ℂ) * ω
    have nβ : ∀ t ∈ Icc (0 : ℝ) 1, ‖β t‖ = 1 + t * (‖ω‖ - 1) :=
      fun t ht => norm_radial_interpolation (lt_trans zero_lt_one n1) ht
    have bβ : ∀ t ∈ Icc (0 : ℝ) 1, β t ∈ ball q' δ := fun t ht => by
      have h2 : β t - ω = -((((1 - t) * (1 - 1 / ‖ω‖) : ℝ) : ℂ) * ω) :=
          by simp only [β]; push_cast; ring
      have h3 : ‖β t - ω‖ = (1 - t) * (‖ω‖ - 1) := by
        have : 1 / ‖ω‖ ≤ 1 := by rw [div_le_one (by linarith)]; exact n1.le
        rw [h2, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by
            linarith [ht.2]) (by linarith))]
        field_simp
      have h4 : (1 - t) * (‖ω‖ - 1) ≤ ‖ω‖ - 1 := mul_le_of_le_one_left (by linarith)
          (by linarith [ht.1])
      rw [mem_ball_iff_norm]
      have := norm_add_le (β t - ω) (ω - q')
      rw [sub_add_sub_cancel] at this; linarith
    have cβ : Continuous β := by fun_prop
    have oβ : ∀ t ∈ Ioc (0 : ℝ) 1, g i (β t) ∈ Xᶜ := fun t ht => by
      have h2 := hδ' (bβ t ⟨ht.1.le, ht.2⟩)
      have h3 : ¬ g i (β t) ∈ D i := by
        rw [hD, nβ t ⟨ht.1.le, ht.2⟩]
        have := mul_pos ht.1 (sub_pos.2 n1)
        linarith
      rintro (h | h)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        by_cases hji : j = i
        · exact h3 (hji ▸ hj)
        · exact h2 (Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩))
      · exact h2 (Or.inl h)
    have β1 : β 1 = ω := by simp [β]
    refine ⟨g i (β 0), g i ω, ?_, ?_, h1, fun t => g i (β t), ((g i).continuous.comp
        cβ).continuousOn, rfl, congrArg (g i) β1, ?_, ?_⟩
    · rw [hD, nβ 0 (left_mem_Icc.2 zero_le_one)]; simp
    · exact fun h => hδ' (bβ 0 (left_mem_Icc.2 zero_le_one)) (Or.inl h)
    · intro s hs t ht h
      have h2 := congrArg norm ((g i).injective h)
      rw [nβ s hs, nβ t ht] at h2
      exact mul_right_cancel₀ (sub_pos.2 n1).ne' (add_left_cancel h2)
    · intro t ht
      have h2 : (fun t => g i (β t)) '' Ioc 0 1 ⊆ connectedComponentIn Xᶜ (g i ω) :=
        (isPreconnected_Ioc.image _ ((g i).continuous.comp
            cβ).continuousOn).subset_connectedComponentIn ⟨1, ⟨one_pos, le_rfl⟩, congrArg (g i)
            β1⟩ (by rintro _ ⟨t, ht, rfl⟩; exact oβ t ht)
      rw [hW, connectedComponentIn_eq h1]; exact h2 ⟨t, ht, rfl⟩
  obtain ⟨α, a1, a2, a3, a4, a5⟩ := hrad
  have uX : u ∈ X := Or.inl (mem_iUnion.2 ⟨i, ui⟩)
  -- an arc from `u` to the ray through `P`
  have hB : ∃ B ⊆ insert u W, Arc u P B := by
    obtain ⟨B₂, b1, b2⟩ := arc_open oW cW ωW PW
    have b3 : Arc u ω (α '' Icc 0 1) := ⟨α, 0, 1, zero_le_one, a1, a4, a2, a3, rfl⟩
    obtain ⟨B, b4, b5⟩ := b3.triangle b2
    refine ⟨B, b4.trans (union_subset ?_ (b1.trans (subset_insert _ _))), b5⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.lt_or_eq with h | h
    · exact Or.inr (a5 t ⟨h, ht.2⟩)
    · left; rw [← h, a2]
  obtain ⟨B, b1, b2⟩ := hB
  let ry : Set ℂ := (fun s : ℝ => (s : ℂ) * P) '' Ici 1
  have P0 : P ≠ 0 := norm_ne_zero_iff.1 (by rw [nP]; linarith)
  have cry : IsClosed ry := by
    have h1 : ry = (fun w : ℂ => w / P) ⁻¹' (Complex.ofReal '' Ici 1) := by
      ext w; constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, by simp only; rw [mul_div_cancel_right₀ _ P0]⟩
      · rintro ⟨s, hs, h⟩; exact ⟨s, hs, by simp only; rw [h, div_mul_cancel₀ _ P0]⟩
    rw [h1]
    exact (Complex.isUniformEmbedding_ofReal.isClosedEmbedding.isClosedMap _
        isClosed_Ici).preimage (by fun_prop)
  obtain ⟨v, ⟨s₀, hs₀, hv⟩, B', c1, c2, c3⟩ := b2.first cry (show P ∈ ry from ⟨1,
      mem_Ici.2 le_rfl, by simp⟩)
  have hs₀ : (1 : ℝ) ≤ s₀ := hs₀
  have hv : (s₀ : ℂ) * P = v := hv
  have nry : ∀ s : ℝ, 1 ≤ s → (s : ℂ) * P ∈ W := fun s hs => far _ (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), nP]; nlinarith)
  have vW : v ∈ W := hv ▸ nry s₀ hs₀
  have uv : u ≠ v := fun h => WX vW (h ▸ uX)
  have v0 : v ≠ 0 := by rw [← hv]; exact mul_ne_zero (by exact_mod_cast (by linarith : s₀ ≠ 0)) P0
  have ht : ∀ t : ℝ, 1 < t → (t : ℂ) * v ∈ ry ∧ (t : ℂ) * v ≠ v := fun t ht => by
    refine ⟨⟨t * s₀, mem_Ici.2 (by nlinarith), by rw [← hv]; push_cast; ring⟩, fun h => ?_⟩
    have h1 : (t : ℂ) = 1 := mul_right_cancel₀ v0 (h.trans (one_mul v).symm)
    exact ht.ne' (by exact_mod_cast h1)
  obtain ⟨γ, d1, d2, d3, d4⟩ := to_infty c2 uv v0 fun t h1 h2 => by
    have h3 : (t : ℂ) * v ∈ B' ∩ ry := ⟨h2, (ht t h1).1⟩
    rw [c3] at h3; exact (ht t h1).2 h3
  have d5 : ∀ t, t ≠ 0 → t ≠ 1 → ∃ w ∈ W, γ t = (w : Sph) := fun t t0 t1 => by
    obtain ⟨w, h1, h2, h3 | ⟨s, hs, rfl⟩⟩ := d4 t t0 t1
    · exact ⟨w, (b1 (c1 h3)).resolve_left h2, h1⟩
    · refine ⟨_, ?_, h1⟩
      rw [← hv, ← mul_assoc, ← Complex.ofReal_mul]; exact nry _ (by nlinarith)
  have pγ : Proper F γ := ⟨by rw [d2]; exact (mF u).2 (mem_iUnion.2 ⟨i, ui⟩),
      by rw [d3]; exact Or.inr rfl, fun t t0 t1 h => by
    obtain ⟨w, h1, h2⟩ := d5 t t0 t1
    rw [h2, mF] at h; exact WX h1 (Or.inl h)⟩
  refine ⟨γ, ⟨pγ, by rw [d2]; exact OnePoint.coe_ne_infty u, d3, d1⟩, fun x hx => disjoint_left.2
      ?_⟩
  rintro _ ⟨s, rfl⟩ ⟨t, hts⟩
  have key : ∀ w : ℂ, γ t = (w : Sph) → w ∈ ⋃₀ 𝒜 := fun w hw => ⟨pl x, ⟨x, hx, rfl⟩, s,
      hts.symm.trans hw⟩
  by_cases t0 : t = 0
  · exact uA (key u (t0 ▸ d2))
  by_cases t1 : t = 1
  · exact hni x hx s (hts.symm.trans (t1 ▸ d3))
  obtain ⟨w, h1, h2⟩ := d5 t t0 t1
  exact WX h1 (Or.inr (key w h2))

end MLC.KahnTree
