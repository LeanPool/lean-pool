/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FunnelHeight
public import LeanPool.MandelbrotLocalConnectivity.Pseudo
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Planar pairs and their marking [Jas26a, Sections 2.1, 2.2, 2.4 and Lemma 6.3]

The one meaning of "`F = f_c ∘ φ` satisfies (a), (b) of Section 6: `K` is a primitive cycle, `F`
is holomorphic near it, marked by some `P = f_a` up to time `8p`, and its
dilatation up to time `8p` is at most `κ`" is `Height.MarkedPair c φ p κ K` of
`MLC/FunnelHeight.lean`. This file proves it for the planar pairs of `MLC/Pseudo.lean`, which
are marked on the whole plane only, and so removes the hypotheses `hMk` and `Lemma63` from
Propositions 6.1 and 7.4.

* `lemma_2_1`, `disk_of_stretch`: Lemma 2.1 for planar pairs. `lemma_2_2`: Lemma 2.2. `lemma_2_6`:
  Lemma 2.6 for planar pairs.
* `remark_2_4`, `remark_2_4'`: the remark on planar pairs in Section 2.4.
* `markedPair_of_planarPair`: `hMk`. `lemma63K`, `lemma_6_3`: Lemma 6.3.
* `prop61`, `proposition_7_4`: Propositions 6.1 and 7.4 from Theorem 3.1.

The predicate must mention the cycle `K`. In `Funnel.Lemma63` and `Pseudo.prop61_of_funnel` it
does not, and `hMk` there lacks `2 ≤ p`. `lemma63K` is the corrected form.

Proof of the remark. The paper extends the identity of a closed Jordan disk `E₀` with `F^{-n-1}(U)
⋐ E₀ ⊂ F^{-n}(U)` to a homeomorphism `J₀ : ℂ → F^{-n}(U)`, and lifts it to `J₁`.
We take one isotopy from the identity to such a `J₀ : ℂ → U` (`Stretch`; explicit for a round
disk) and lift the isotopy `n` times through `F`. This gives all
the maps at once, with no use of the Schoenflies theorem.

Hypotheses. ACCEPTED: `Pseudo.CollapseFact`, `Pseudo.CoverFact`, `Pseudo.DiskChart`,
`Funnel.QCFacts`, and `DiskStretch` (for `remark_2_4'` only). NEW: `Height.Theorem31`. -/

@[expose] public section

open Set Filter Topology Complex Metric
open scoped Real ContDiff unitInterval

namespace MLC.PlanarPairs

open MLC.Height (HomeoOn Orient Outer Htpy Mark₁ Mark₂ Marked cyc basin Model DilLE
  MarkedPair PrimitiveCycle)

/-- `F` is a double cover of the plane, branched over `F x₀` only. -/
structure Double (F : ℂ → ℂ) (x₀ : ℂ) : Prop where
  proper : IsProperMap F
  single : ∀ z, F z = F x₀ → z = x₀
  two : ∀ w ≠ F x₀, (F ⁻¹' {w}).ncard = 2
  cov : IsCoveringMapOn F {F x₀}ᶜ

lemma det_ne_equiv {A : ℂ →L[ℝ] ℂ} (h : A.det ≠ 0) : ∃ e : ℂ ≃L[ℝ] ℂ, (e : ℂ →L[ℝ] ℂ) = A :=
  ⟨A.toContinuousLinearEquivOfDetNeZero h, by ext; simp⟩

/--
The map of a planar pair is a double cover of the plane, branched over the critical value only.
-/
lemma double_of_planarPair {F : ℂ → ℂ} {U : Set ℂ} {x₀ : ℂ} (H : Height.PlanarPair F U x₀) :
    Double F x₀ := by
  have hc := H.proper.continuous
  have hloc : ∀ y ≠ x₀, ∃ e : OpenPartialHomeomorph ℂ ℂ, y ∈ e.source ∧ F = e :=
    by
    intro y hy
    obtain ⟨e, he⟩ := det_ne_equiv (H.loc y hy)
    have h1 : HasStrictFDerivAt F (e : ℂ →L[ℝ] ℂ) y := by
      have h2 : ContDiffAt ℝ ∞ F y := H.smooth.contDiffAt
      rw [he]
      exact h2.hasStrictFDerivAt_fderiv (by simp)
    exact ⟨h1.toOpenPartialHomeomorph F, h1.mem_toOpenPartialHomeomorph_source, rfl⟩
  have hsing : ∀ z, F z = F x₀ → z = x₀ := by
    intro y hy
    by_contra hne
    -- a neighborhood of `x₀` on which `F` is holomorphic
    obtain ⟨O, hO1, hO, hxO⟩ := _root_.eventually_nhds_iff.1 H.hol
    obtain ⟨e, hey, hFe⟩ := hloc y hne
    obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation (Ne.symm hne)
    have himg : F '' (B ∩ e.source) ∈ 𝓝 (F x₀) := by
      rw [← hy]
      have h1 : IsOpen (F '' (B ∩ e.source)) := by
        rw [hFe]; exact e.isOpen_image_of_subset_source (hB.inter e.open_source) inter_subset_right
      exact h1.mem_nhds ⟨y, ⟨hyB, hey⟩, rfl⟩
    set N := O ∩ A ∩ F ⁻¹' interior (F '' (B ∩ e.source)) with hN
    have hNo : IsOpen N := (hO.inter hA).inter (isOpen_interior.preimage hc)
    have hxN : x₀ ∈ N := ⟨⟨hxO, hxA⟩, mem_interior_iff_mem_nhds.2 himg⟩
    have hFd : DifferentiableOn ℂ F N := fun z hz => (hO1 z hz.1.1).differentiableWithinAt
    have three : ∀ z ∈ N, ∀ z' ∈ N, z ≠ z' → F z = F z' → F z = F x₀ := by
      intro z hz z' hz' hzz h
      by_contra h1
      have h2 := H.two _ h1
      obtain ⟨v, hv, hv'⟩ := interior_subset hz.2
      have hfin := finite_of_ncard_ne_zero (s := F ⁻¹' {F z}) (by rw [h2]; norm_num)
      have h3 : ({v, z, z'} : Set ℂ) ⊆ F ⁻¹' {F z} := by
        rintro _ (rfl | rfl | rfl)
        · exact hv'
        · rfl
        · exact h.symm
      have hvA : ∀ u ∈ N, v ≠ u := fun u hu h4 => disjoint_left.1 hAB hu.1.2 (h4 ▸ hv.1)
      have h4 := ncard_le_ncard h3 hfin
      rw [h2, ncard_eq_three.2 ⟨v, z, z', hvA z hz, hvA z' hz', hzz, rfl⟩] at h4
      omega
    -- `F` takes the value `F x₀` near `x₀` only at `x₀`
    have han : AnalyticAt ℂ F x₀ := hFd.analyticAt (hNo.mem_nhds hxN)
    have hiso : ∀ᶠ z in 𝓝[≠] x₀, F z ≠ F x₀ := by
      rcases (han.eventually_eq_or_eventually_ne (analyticAt_const (v := F x₀))) with h | h
      · exfalso
        obtain ⟨O', h1, h2, h3⟩ := _root_.eventually_nhds_iff.1 h
        have h4 : ∀ᶠ z in 𝓝[≠] x₀, z ∈ O' ∧ z ≠ x₀ :=
          by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (h2.mem_nhds h3), self_mem_nhdsWithin]
            with z a b using ⟨a, b⟩
        obtain ⟨z, hz, hz'⟩ := h4.exists
        refine H.loc z hz' ?_
        have h5 : F =ᶠ[𝓝 z] fun _ => F x₀ := by
          filter_upwards [h2.mem_nhds hz] with u hu using h1 u hu
        rw [h5.fderiv_eq]; simp [ContinuousLinearMap.det]
      · exact h
    rw [eventually_nhdsWithin_iff] at hiso
    obtain ⟨O', h1, h2, h3⟩ := _root_.eventually_nhds_iff.1 hiso
    have hinj : InjOn F (N ∩ O') := by
      intro z hz z' hz' h
      by_contra hzz
      have h4 := three z hz.1 z' hz'.1 hzz h
      have h5 : z = x₀ := by by_contra h6; exact h1 z hz.2 h6 h4
      have h6 : z' = x₀ := by by_contra h6; exact h1 z' hz'.2 h6 (h ▸ h4)
      exact hzz (h5.trans h6.symm)
    have h7 := Koebe.deriv_ne_zero_of_injOn (hNo.inter h2)
      (hFd.mono inter_subset_left) hinj ⟨hxN, h3⟩
    refine h7 ?_
    have h8 := Height.fderiv_real (hO1 x₀ hxO).hasDerivAt
    rw [H.crit] at h8
    simpa using (DFunLike.congr_fun h8 1).symm
  refine ⟨H.proper, hsing, H.two, ?_⟩
  refine H.proper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun w hw => ?_) fun z hz => ?_
  · exact finite_of_ncard_ne_zero (by rw [H.two w hw]; norm_num)
  · exact hloc z fun h => hz (by rw [h]; rfl)

/-! ## Homeomorphisms of the plane onto the domains, and their lifts -/

/-- `G s`, `0 ≤ s ≤ 1`, deforms the identity to a homeomorphism `G 1 : ℂ → U` through injective
maps, and nothing moves on the
compact set `E`. This is the map `J₀` of [Jas26a, Appendix A.2] (for `Q = F`, `φ = id`) together
with its isotopy to the identity. -/
structure Stretch (U E : Set ℂ) (G : I → ℂ → ℂ) : Prop where
  compact : IsCompact E
  cont : Continuous fun q : I × ℂ => G q.1 q.2
  zero : ∀ z, G 0 z = z
  fix : ∀ s, ∀ z ∈ E, G s z = z
  back : ∀ s z, G s z ∈ E → z ∈ E
  inj : ∀ s, Function.Injective (G s)
  onto : range (G 1) = U
  proper : ∀ C ⊆ U, IsCompact C → IsCompact (G 1 ⁻¹' C)

namespace Stretch
variable {U E : Set ℂ} {G : I → ℂ → ℂ}

lemma sub (S : Stretch U E G) : E ⊆ U := fun z hz => S.onto ▸ ⟨z, S.fix 1 z hz⟩

lemma cont_at (S : Stretch U E G) (s : I) : Continuous (G s) :=
  S.cont.comp (Continuous.prodMk_right s)

lemma mem (S : Stretch U E G) (z : ℂ) : G 1 z ∈ U := S.onto ▸ mem_range_self z

/-- A map in the deformation takes no value in a subset of `E` outside this subset. -/
lemma not_mem (S : Stretch U E G) {𝒦 : Set ℂ} (h : 𝒦 ⊆ E) {s : I} {z : ℂ} (hz : z ∉ 𝒦) :
    G s z ∉ 𝒦 := fun h1 =>
  by
  have h2 := S.fix s z (S.back s z (h h1))
  rw [h2] at h1; exact hz h1

/--
`J₁`: the deformation lifts through a double cover whose critical value is in the interior of `E`.
-/
theorem lift {F : ℂ → ℂ} {x₀ : ℂ} (B : Double F x₀) (S : Stretch U E G)
    (h0 : F x₀ ∈ interior E) :
    ∃ G' : I → ℂ → ℂ, Stretch (F ⁻¹' U) (F ⁻¹' E) G' ∧ ∀ s z, F (G' s z) = G s (F z) :=
  by
  have hc := B.proper.continuous
  have hb : F x₀ ∈ E := interior_subset h0
  set Y : Set ℂ := {F x₀}ᶜ with hY
  have cov : IsCoveringMap (Y.restrictPreimage F) := B.cov.isCoveringMap_restrictPreimage
  have hne : ∀ s z, F z ∈ Y → G s (F z) ∈ Y := fun s z hz h =>
    by
    have h1 : G s (F z) = F x₀ := h
    have h2 := S.fix s _ (S.back s (F z) (h1 ▸ hb))
    exact hz (h2.symm.trans h1)
  let H : C(I × (F ⁻¹' Y), Y) :=
    ⟨fun q => ⟨G q.1 (F q.2), hne _ _ q.2.property⟩,
      Continuous.subtype_mk
        (S.cont.comp
          (continuous_fst.prodMk (hc.comp (continuous_subtypeVal.comp continuous_snd))))
        _⟩
  have H0 : ∀ a, H (0, a) = Y.restrictPreimage F (ContinuousMap.id _ a) := fun a =>
    Subtype.ext (S.zero _)
  set L := cov.liftHomotopy H (ContinuousMap.id _) H0 with hL
  have L1 : ∀ s a, F (L (s, a)) = G s (F a) := fun s a =>
    congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts H _ H0) (s, a))
  have L2 : ∀ a, L (0, a) = a := cov.liftHomotopy_zero H _ H0
  classical
  let G' : I → ℂ → ℂ := fun s z => if h : F z ∈ Y then (L (s, ⟨z, h⟩)).val else z
  have e1 : ∀ s z (h : F z ∈ Y), G' s z = (L (s, ⟨z, h⟩)).val := fun s z h => dite_eq_left h
  have e2 : ∀ s z, F z ∉ Y → G' s z = z := fun s z h => dite_eq_right h
  have hx : ∀ z, F z ∉ Y → z = x₀ := fun z h => B.single z (not_not.1 h)
  have lifts : ∀ s z, F (G' s z) = G s (F z) := fun s z =>
    by
    by_cases h : F z ∈ Y
    · rw [e1 s z h]; exact L1 _ _
    · rw [e2 s z h, hx z h, S.fix s _ hb]
  have fix : ∀ s, ∀ z ∈ F ⁻¹' E, G' s z = z := fun s z hz =>
    by
    by_cases h : F z ∈ Y
    · rw [e1 s z h]
      have h1 :=
        cov.const_of_comp (g := fun s => L (s, ⟨z, h⟩)) (by fun_prop)
          (fun a a' =>
            Subtype.ext
              (by
                change F (L (a, _)) = F (L (a', _))
                rw [L1, L1, S.fix _ _ hz, S.fix _ _ hz]))
          s 0
      rw [show L (s, ⟨z, h⟩) = _ from h1, L2]
    · exact e2 s z h
  have cont : Continuous fun q : I × ℂ => G' q.1 q.2 :=
    by
    rw [continuous_iff_continuousAt]
    rintro ⟨s, z⟩
    by_cases h : F z ∈ Y
    · have ho : IsOpen (univ ×ˢ (F ⁻¹' Y) : Set (I × ℂ)) :=
        isOpen_univ.prod (isOpen_compl_singleton.preimage hc)
      refine ContinuousOn.continuousAt ?_ (ho.mem_nhds ⟨mem_univ _, h⟩)
      rw [continuousOn_iff_continuous_domRestrict]
      have :
        Continuous fun q : (univ ×ˢ (F ⁻¹' Y) : Set (I × ℂ)) =>
          (L (q.val.1, ⟨q.val.2, q.property.2⟩)).val :=
        by fun_prop
      convert this with q
      exact e1 _ _ _
    · have h1 : ∀ᶠ q : I × ℂ in 𝓝 (s, z), G' q.1 q.2 = q.2 :=
        by
        have h2 : IsOpen (univ ×ˢ (F ⁻¹' interior E) : Set (I × ℂ)) :=
          isOpen_univ.prod (isOpen_interior.preimage hc)
        filter_upwards [h2.mem_nhds
            ⟨mem_univ _, by rw [mem_preimage, hx z h]; exact h0⟩] with
          q hq
        exact fix _ _ (show F q.2 ∈ E from interior_subset hq.2)
      exact continuousAt_snd.congr (h1.mono fun _ h => h.symm)
  have inj : ∀ s, Function.Injective (G' s) := fun s z z' h =>
    by
    have h1 : F z = F z' := S.inj s (by rw [← lifts, ← lifts, h])
    by_cases hz : F z ∈ Y
    · have hz' : F z' ∈ Y := h1 ▸ hz
      rw [e1 s z hz, e1 s z' hz'] at h
      have h2 :=
        cov.eq_of_comp_eq (g₁ := fun s => L (s, ⟨z, hz⟩)) (g₂ := fun s => L (s, ⟨z', hz'⟩))
          (by fun_prop) (by fun_prop)
          (funext fun s =>
            Subtype.ext
              (by
                change F (L (s, _)) = F (L (s, _))
                rw [L1, L1]; simp only [h1]))
          s (Subtype.ext h)
      have h3 := congrFun h2 0
      simp only [L2] at h3
      exact congrArg Subtype.val h3
    · rw [hx z hz, hx z' (h1 ▸ hz)]
  have onto : range (G' 1) = F ⁻¹' U :=
    by
    apply Subset.antisymm
    · rintro _ ⟨z, rfl⟩; rw [mem_preimage, lifts]; exact S.mem _
    · intro w hw
      by_cases hwx : w = x₀
      · exact ⟨x₀, by rw [hwx]; exact fix 1 _ hb⟩
      obtain ⟨v, hv⟩ := S.onto.symm.subset (show F w ∈ U from hw)
      have h1 : F w ≠ F x₀ := fun h => hwx (B.single w h)
      have h2 : v ≠ F x₀ := fun h => h1 (by rw [← hv, h, S.fix 1 _ hb])
      have h3 : G' 1 '' (F ⁻¹' { v }) ⊆ F ⁻¹' {F w} :=
        by
        rintro _ ⟨z, hz, rfl⟩
        rw [mem_preimage, lifts, show F z = v from hz, hv]; rfl
      have h4 :=
        eq_of_subset_of_ncard_le h3
          (by rw [ncard_image_of_injective _ (inj 1), B.two _ h1, B.two _ h2])
          (finite_of_ncard_ne_zero (by rw [B.two _ h1]; norm_num))
      obtain ⟨z, -, hz⟩ := h4.symm.subset (show w ∈ F ⁻¹' {F w} from rfl)
      exact ⟨z, hz⟩
  refine
    ⟨G',
      ⟨B.proper.isCompact_preimage S.compact, cont, fun z => ?_, fix, fun s z hz =>
        S.back s _ (by rw [← lifts]; exact hz), inj, onto, fun C hC hCc => ?_⟩,
      lifts⟩
  · by_cases h : F z ∈ Y
    · rw [e1 0 z h, L2]
    · exact e2 0 z h
  · have h1 :=
      B.proper.isCompact_preimage
        (S.proper (F '' C) (by rintro _ ⟨z, hz, rfl⟩; exact hC hz) (hCc.image hc))
    refine
      h1.of_isClosed_subset (hCc.isClosed.preimage (cont.comp (Continuous.prodMk_right 1)))
        fun z hz => ?_
    exact ⟨_, hz, lifts 1 z⟩

/-- All iterated lifts at once. -/
theorem tower {F : ℂ → ℂ} {x₀ : ℂ} (B : Double F x₀) (S : Stretch U E G)
    (h0 : ∀ n, F x₀ ∈ interior (F^[n] ⁻¹' E)) :
    ∃ G' : ℕ → I → ℂ → ℂ,
      (∀ n, Stretch (F^[n] ⁻¹' U) (F^[n] ⁻¹' E) (G' n)) ∧
        ∀ n s z, F (G' (n + 1) s z) = G' n s (F z) :=
  by
  have step :
    ∀ n (g : { g : I → ℂ → ℂ // Stretch (F^[n] ⁻¹' U) (F^[n] ⁻¹' E) g }),
      ∃ g' : { g : I → ℂ → ℂ // Stretch (F^[n + 1] ⁻¹' U) (F^[n + 1] ⁻¹' E) g },
        ∀ s z, F (g'.val s z) = g.val s (F z) :=
    by
    rintro n ⟨g, hg⟩
    obtain ⟨g', h1, h2⟩ := hg.lift B (h0 n)
    exact ⟨⟨g', h1⟩, h2⟩
  choose st hst using step
  let T : ∀ n, { g : I → ℂ → ℂ // Stretch (F^[n] ⁻¹' U) (F^[n] ⁻¹' E) g } := fun n =>
    Nat.rec ⟨G, S⟩ (fun n g => st n g) n
  exact ⟨fun n => (T n).val, fun n => (T n).property, fun n => hst n (T n)⟩

/-- `G 1` maps the complement of `𝒦 ⊆ E` homeomorphically onto `U \ 𝒦`. -/
lemma homeoOn (S : Stretch U E G) {𝒦 : Set ℂ} (h : 𝒦 ⊆ E) : HomeoOn (G 1) 𝒦ᶜ (U \ 𝒦) :=
  by
  have hc := S.cont_at 1
  have hsurj : ∀ w ∈ U, ∃ z, G 1 z = w := fun w hw => S.onto.symm.subset hw
  choose! g hg using hsurj
  have hg' : ∀ z, g (G 1 z) = z := fun z => S.inj 1 (hg _ (S.mem z))
  refine
    ⟨hc.continuousOn, fun z hz => ⟨S.mem z, S.not_mem h hz⟩, g, ?_, fun w hw h1 => ?_,
      fun z _ => hg' z, fun w hw => hg w hw.1⟩
  · suffices ContinuousOn g U from this.mono sdiff_subset
    let p : ℂ → U := fun z => ⟨G 1 z, S.mem z⟩
    have hp : IsProperMap p :=
      isProperMap_iff_isCompact_preimage.2
        ⟨hc.subtype_mk _, fun C hC =>
          by
          have h1 :=
            S.proper (Subtype.val '' C) (by rintro _ ⟨x, -, rfl⟩; exact x.property)
              (hC.image continuous_subtypeVal)
          convert h1 using 1
          ext z; simp [p, S.mem z]⟩
    let e : ℂ ≃ U := ⟨p, fun w => g w, hg', fun w => Subtype.ext (hg w w.property)⟩
    have he : Continuous e.symm :=
      (e.toHomeomorphOfContinuousClosed hp.continuous hp.isClosedMap).symm.continuous
    rw [continuousOn_iff_continuous_domRestrict]
    exact he
  · have h2 := S.fix 1 _ (h h1)
    rw [hg w hw.1] at h2
    exact hw.2 (h2 ▸ h1)

end Stretch

/-! ## The round disk -/

/--
the radial function of the deformation of the plane to the disk of radius `R` that fixes the disk
of radius `r`
-/
lemma radial_lt {r R s ρ ρ' : ℝ} (hr : 0 ≤ r) (hR : r < R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (h0 : 0 ≤ ρ) (h : ρ < ρ') :
    ρ / (1 + s * max (ρ - r) 0 / R) < ρ' / (1 + s * max (ρ' - r) 0 / R) :=
  by
  have hR0 : 0 < R := hr.trans_lt hR
  have e : ∀ m : ℝ, 1 + s * m / R = (R + s * m) / R := fun m => by field_simp
  have hm : 0 ≤ max (ρ - r) 0 := le_max_right _ _
  have hm' : 0 ≤ max (ρ' - r) 0 := le_max_right _ _
  rw [e, e, div_div_eq_mul_div, div_div_eq_mul_div,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  have key : ρ * (s * max (ρ' - r) 0) < (ρ' - ρ) * R + ρ' * (s * max (ρ - r) 0) :=
    by
    have h3 : 0 < ρ' - ρ := by linarith
    have h4 : (ρ' - ρ) * r < (ρ' - ρ) * R := by gcongr
    have h5 : s * ((ρ' - ρ) * r) ≤ (ρ' - ρ) * r := mul_le_of_le_one_left (by positivity) hs1
    rcases le_total ρ r with h1 | h1
    · rw [max_eq_right (by linarith : ρ - r ≤ 0)]
      rcases le_total ρ' r with h2 | h2
      · rw [max_eq_right (by linarith : ρ' - r ≤ 0)]; nlinarith
      · rw [max_eq_left (by linarith : 0 ≤ ρ' - r)]
        have h6 : ρ * (ρ' - r) ≤ (ρ' - ρ) * r := by nlinarith
        have h7 := mul_le_mul_of_nonneg_left h6 hs
        nlinarith
    · rw [max_eq_left (by linarith : 0 ≤ ρ - r), max_eq_left (by linarith : 0 ≤ ρ' - r)]
      nlinarith
  nlinarith

/-- the deformation of the plane to the disk of radius `R` -/
noncomputable def toBall (r R : ℝ) (s : I) (z : ℂ) : ℂ :=
  z / ((1 + (s : ℝ) * max (‖z‖ - r) 0 / R : ℝ) : ℂ)

section Ball
variable {r R : ℝ} (hr : 0 ≤ r) (hR : r < R)
include hr hR

lemma one_le_den (s : I) (z : ℂ) : 1 ≤ 1 + (s : ℝ) * max (‖z‖ - r) 0 / R := by
  have := hr.trans_lt hR
  have := s.property.1
  have : 0 ≤ (s : ℝ) * max (‖z‖ - r) 0 / R := by positivity
  linarith

lemma den_ne (s : I) (z : ℂ) : ((1 + (s : ℝ) * max (‖z‖ - r) 0 / R : ℝ) : ℂ) ≠ 0 := by
  have := one_le_den hr hR s z
  exact_mod_cast (by linarith : (1 + (s : ℝ) * max (‖z‖ - r) 0 / R : ℝ) ≠ 0)

lemma norm_toBall (s : I) (z : ℂ) :
    ‖toBall r R s z‖ = ‖z‖ / (1 + (s : ℝ) * max (‖z‖ - r) 0 / R) := by
  rw [toBall, norm_div, norm_real,
    Real.norm_of_nonneg (by have := one_le_den hr hR s z; linarith)]

lemma continuous_toBall : Continuous fun q : I × ℂ => toBall r R q.1 q.2 :=
  by
  have h1 : Continuous fun q : I × ℂ => 1 + (q.1 : ℝ) * max (‖q.2‖ - r) 0 / R :=
    continuous_const.add
      (((continuous_subtypeVal.comp continuous_fst).mul
            (((continuous_norm.comp continuous_snd).sub continuous_const).max
              continuous_const)).div_const
        R)
  have h2 : Continuous fun q : I × ℂ => ((1 + (q.1 : ℝ) * max (‖q.2‖ - r) 0 / R : ℝ) : ℂ) :=
    continuous_ofReal.comp h1
  have h3 : ∀ q : I × ℂ, ((1 + (q.1 : ℝ) * max (‖q.2‖ - r) 0 / R : ℝ) : ℂ) ≠ 0 := fun q =>
    den_ne hr hR q.1 q.2
  have h4 :
    Continuous fun q : I × ℂ => q.2 * ((1 + (q.1 : ℝ) * max (‖q.2‖ - r) 0 / R : ℝ) : ℂ)⁻¹ :=
    continuous_snd.mul (h2.inv₀ h3)
  refine h4.congr fun q => ?_
  rw [toBall]; exact (div_eq_mul_inv _ _).symm

omit hr hR in
lemma toBall_fix (s : I) {z : ℂ} (hz : ‖z‖ ≤ r) : toBall r R s z = z := by
  rw [toBall, max_eq_right (by linarith)]; simp

lemma toBall_one {z : ℂ} (h : r ≤ ‖z‖) : ‖toBall r R 1 z‖ = R * ‖z‖ / (R - r + ‖z‖) := by
  have h1 : 0 < R - r + ‖z‖ := by linarith
  have h2 : 0 < R := hr.trans_lt hR
  rw [norm_toBall hr hR, max_eq_left (by linarith), Icc.coe_one]; field_simp; ring

lemma toBall_inj (s : I) : Function.Injective (toBall r R s) := fun z w h => by
  have h1 := congrArg norm h
  rw [norm_toBall hr hR, norm_toBall hr hR] at h1
  have hm := fun a b : ℂ => radial_lt (ρ := ‖a‖) (ρ' := ‖b‖) hr hR s.property.1 s.property.2
      (norm_nonneg _)
  have h2 : ‖z‖ = ‖w‖ := by
    rcases lt_trichotomy ‖z‖ ‖w‖ with h3 | h3 | h3
    · exact absurd h1 (hm z w h3).ne
    · exact h3
    · exact absurd h1 (hm w z h3).ne'
  unfold toBall at h
  rw [h2] at h
  exact (div_left_inj₀ (den_ne hr hR s w)).1 h

lemma toBall_back (s : I) {z : ℂ} (hz : ‖toBall r R s z‖ ≤ r) : ‖z‖ ≤ r := by
  by_contra! h
  have h1 := radial_lt (s := s) hr hR s.property.1 s.property.2 hr h
  rw [norm_toBall hr hR] at hz
  simp only [sub_self, max_self, mul_zero, zero_div, add_zero, div_one] at h1
  linarith

lemma range_toBall : range (toBall r R 1) = ball 0 R :=
  by
  have hR0 : 0 < R := hr.trans_lt hR
  ext w
  rw [mem_ball_zero_iff]
  constructor
  · rintro ⟨z, rfl⟩
    rcases le_total ‖z‖ r with h | h
    · rw [toBall_fix 1 h]; linarith
    · rw [toBall_one hr hR h, div_lt_iff₀ (by linarith)]; nlinarith
  · intro hw
    rcases le_or_gt ‖w‖ r with h | h
    · exact ⟨w, toBall_fix 1 h⟩
    · have h1 : 0 < R - ‖w‖ := by linarith
      have h2 : 0 < ‖w‖ := by linarith
      have h3 : 0 < R - r := by linarith
      have h7 : 0 < (R - r) / (R - ‖w‖) := by positivity
      refine ⟨((R - r) / (R - ‖w‖) : ℝ) * w, ?_⟩
      have h4 : ‖(((R - r) / (R - ‖w‖) : ℝ) : ℂ) * w‖ = (R - r) / (R - ‖w‖) * ‖w‖ := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg h7.le]
      have h5 : r ≤ (R - r) / (R - ‖w‖) * ‖w‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h1]; nlinarith
      have h6 :
        (1 + ((1 : I) : ℝ) * max ((R - r) / (R - ‖w‖) * ‖w‖ - r) 0 / R : ℝ) =
          (R - r) / (R - ‖w‖) :=
        by rw [max_eq_left (by linarith), Icc.coe_one]; field_simp; ring
      rw [toBall, h4, h6]
      exact mul_div_cancel_left₀ _ (by exact_mod_cast h7.ne')

lemma proper_toBall {C : Set ℂ} (hC : C ⊆ ball 0 R) (hCc : IsCompact C) :
    IsCompact (toBall r R 1 ⁻¹' C) :=
  by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨w, hw, hmax⟩ := hCc.exists_isMaxOn hne continuous_norm.continuousOn
  have hwR := mem_ball_zero_iff.1 (hC hw)
  have h1 : 0 < R - ‖w‖ := by linarith
  refine
    (isCompact_closedBall (0 : ℂ) (max r (‖w‖ * (R - r) / (R - ‖w‖)))).of_isClosed_subset
      (hCc.isClosed.preimage ((continuous_toBall hr hR).comp (Continuous.prodMk_right 1)))
      fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  rcases le_total ‖z‖ r with h | h
  · exact h.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have h2 : ‖toBall r R 1 z‖ ≤ ‖w‖ := hmax hz
    rw [toBall_one hr hR h, div_le_iff₀ (by linarith)] at h2
    rw [le_div_iff₀ h1]; nlinarith

/-- **The round disk is a stretch of the plane**, with any smaller round disk fixed. -/
theorem stretch_ball : Stretch (ball 0 R) (closedBall 0 r) (toBall r R)
    where
  compact := isCompact_closedBall _ _
  cont := continuous_toBall hr hR
  zero := fun z => by simp [toBall]
  fix := fun s _ hz => toBall_fix s (mem_closedBall_zero_iff.1 hz)
  back := fun s _ hz =>
    mem_closedBall_zero_iff.2 (toBall_back hr hR s (mem_closedBall_zero_iff.1 hz))
  inj := toBall_inj hr hR
  onto := range_toBall hr hR
  proper := fun _ => proper_toBall hr hR

end Ball

/-! ## Orientation

An injective continuous family of maps has constant local degree. So the orientation can be read
off at one point.
-/

/-- The loop `t ↦ Γ(e^{it})` winds once around `0`, counterclockwise. -/
def Wind (Γ : C(Circle, ℂ)) : Prop :=
  ∃ θ : ℝ → ℂ,
    Continuous θ ∧
      (∀ t : ℝ, Γ (Circle.exp t) = exp (θ t)) ∧ θ (2 * π) = θ 0 + 2 * π * Complex.I

lemma Wind.perturb {Γ Γ' : C(Circle, ℂ)} (h : Wind Γ) (hd : ∀ u, ‖Γ' u - Γ u‖ < ‖Γ u‖) :
    Wind Γ' := by
  obtain ⟨θ, h1, h2, h3⟩ := h
  have hne : ∀ u, Γ u ≠ 0 := fun u h => by
    have := hd u; rw [h, norm_zero] at this
    linarith [norm_nonneg (Γ' u - 0)]
  have hs : ∀ u, Γ' u / Γ u ∈ slitPlane := fun u =>
    by
    refine ball_one_subset_slitPlane ?_
    rw [mem_ball, dist_eq_norm, div_sub_one (hne u), norm_div,
      div_lt_one (norm_pos_iff.2 (hne u))]
    exact hd u
  have hc : Continuous fun t : ℝ => log (Γ' (Circle.exp t) / Γ (Circle.exp t)) :=
    Continuous.clog (Continuous.div (by fun_prop) (by fun_prop) fun t => hne _) fun t =>
      hs _
  refine
    ⟨fun t => θ t + log (Γ' (Circle.exp t) / Γ (Circle.exp t)), h1.add hc, fun t => ?_, ?_⟩
  · rw [Complex.exp_add, ← h2, exp_log (slitPlane_ne_zero (hs _)),
      mul_div_cancel₀ _ (hne _)]
  · simp only [Circle.exp_two_pi, Circle.exp_zero]
    rw [h3]; ring

/-- The winding number is constant in a connected family of loops that avoid `0`. -/
lemma wind_family {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {Γ : X → C(Circle, ℂ)} (hΓ : Continuous Γ) (h0 : ∀ x u, Γ x u ≠ 0) {x : X}
    (hx : Wind (Γ x)) (y : X) : Wind (Γ y) :=
  by
  have key :
    ∀ x, ∀ᶠ y in 𝓝 x, (∀ u, ‖Γ y u - Γ x u‖ < ‖Γ x u‖) ∧ ∀ u, ‖Γ x u - Γ y u‖ < ‖Γ y u‖ :=
    by
    intro x
    obtain ⟨u₀, -, hmin⟩ :=
      isCompact_univ.exists_isMinOn (univ_nonempty (α := Circle))
        (Γ x).continuous.norm.continuousOn
    have hm : 0 < ‖Γ x u₀‖ := norm_pos_iff.2 (h0 _ _)
    filter_upwards [Metric.tendsto_nhds.1 (hΓ.tendsto x) (‖Γ x u₀‖ / 2) (half_pos hm)] with
      y hy
    have h1 : ∀ u, ‖Γ y u - Γ x u‖ < ‖Γ x u₀‖ / 2 := fun u =>
      by
      have := (ContinuousMap.dist_lt_iff (half_pos hm)).1 hy u
      rwa [dist_eq_norm] at this
    have h2 : ∀ u, ‖Γ x u₀‖ ≤ ‖Γ x u‖ := fun u => hmin (mem_univ u)
    refine ⟨fun u => by linarith [h1 u, h2 u], fun u => ?_⟩
    have a1 := h1 u
    have a2 := h2 u
    have a3 := norm_sub_norm_le (Γ x u) (Γ y u)
    rw [norm_sub_rev] at a3 ⊢; linarith
  have hclopen : IsClopen {x | Wind (Γ x)} :=
    by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩, isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
    · filter_upwards [key x] with y hy h
      exact hx (Wind.perturb h hy.2)
    · filter_upwards [key x] with y hy
      exact Wind.perturb hx hy.1
  exact (hclopen.eq_univ ⟨x, hx⟩).symm.subset (mem_univ y)

/-- the disks contained in `A` -/
def Disks (A : Set ℂ) : Set (ℂ × ℝ) := {q | 0 < q.2 ∧ closedBall q.1 q.2 ⊆ A}

lemma isPreconnected_disks {A : Set ℂ} (hA : IsOpen A) (hc : IsPreconnected A) :
    IsPreconnected (Disks A) :=
  by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have hxA : x.1 ∈ A := hx.2 (mem_closedBall_self hx.1.le)
  have hyA : y.1 ∈ A := hy.2 (mem_closedBall_self hy.1.le)
  have hp := (hA.isConnected_iff_isPathConnected.1 ⟨⟨_, hxA⟩, hc⟩).joinedIn _ hxA _ hyA
  obtain ⟨γ, hγ⟩ := hp
  obtain ⟨δ, hδ, hδ'⟩ :=
    (isCompact_range γ.continuous).exists_cthickening_subset_open hA (range_subset_iff.2 hγ)
  set ε := min δ (min x.2 y.2)
  have hε : 0 < ε := lt_min hδ (lt_min hx.1 hy.1)
  have hεx : ε ≤ x.2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεy : ε ≤ y.2 := (min_le_right _ _).trans (min_le_right _ _)
  have vert :
    ∀ q ∈ Disks A,
      ε ≤ q.2 →
        IsPreconnected ((fun r : ℝ => (q.1, r)) '' Icc ε q.2) ∧
          (fun r : ℝ => (q.1, r)) '' Icc ε q.2 ⊆ Disks A :=
    by
    intro q hq hle
    refine ⟨isPreconnected_Icc.image _ (by fun_prop), ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨hε.trans_le hr.1, (closedBall_subset_closedBall hr.2).trans hq.2⟩
  have hor : IsPreconnected (range fun t => (γ t, ε)) := isPreconnected_range (by fun_prop)
  have hor' : (range fun t => (γ t, ε)) ⊆ Disks A :=
    by
    rintro _ ⟨t, rfl⟩
    exact
      ⟨hε,
        (closedBall_subset_closedBall (min_le_left _ _)).trans
          ((closedBall_subset_cthickening (mem_range_self t) δ).trans hδ')⟩
  obtain ⟨v1, v2⟩ := vert x hx hεx
  obtain ⟨v3, v4⟩ := vert y hy hεy
  refine
    ⟨((fun r : ℝ => (x.1, r)) '' Icc ε x.2 ∪ range fun t => (γ t, ε)) ∪
        (fun r : ℝ => (y.1, r)) '' Icc ε y.2,
      ?_, ?_, ?_, ?_⟩
  · exact union_subset (union_subset v2 hor') v4
  · exact .inl (.inl ⟨x.2, ⟨hεx, le_rfl⟩, rfl⟩)
  · exact .inr ⟨y.2, ⟨hεy, le_rfl⟩, rfl⟩
  · refine IsPreconnected.union (y.1, ε) (.inr ⟨1, by simp⟩) ⟨ε, ⟨le_rfl, hεy⟩, rfl⟩ ?_ v3
    exact IsPreconnected.union (x.1, ε) ⟨ε, ⟨le_rfl, hεx⟩, rfl⟩ ⟨0, by simp⟩ v1 hor

/-- the statement of `Orient` on one circle -/
def WindAt (h : ℂ → ℂ) (z : ℂ) (r : ℝ) : Prop :=
  ∃ θ : ℝ → ℂ,
    Continuous θ ∧
      (∀ t : ℝ, h (z + r * exp (t * Complex.I)) - h z = exp (θ t)) ∧
        θ (2 * π) = θ 0 + 2 * π * Complex.I

/--
**Orientation is constant in families.** `H s`, `0 ≤ s ≤ 1`, are injective on the connected open
set `A` and depend continuously on `s`.
If one of them preserves the orientation at one circle, then all preserve the orientation of `A`.
-/
theorem orient_family {A : Set ℂ} (hA : IsOpen A) (hc : IsPreconnected A) {H : I → ℂ → ℂ}
    (hH : ContinuousOn (fun q : I × ℂ => H q.1 q.2) (univ ×ˢ A)) (hi : ∀ s, InjOn (H s) A)
    {s₀ : I} {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hz₀ : closedBall z₀ r₀ ⊆ A)
    (h0 : WindAt (H s₀) z₀ r₀) (s : I) : Orient (H s) A :=
  by
  have : PreconnectedSpace (Disks A) :=
    Subtype.preconnectedSpace (isPreconnected_disks hA hc)
  have hmem : ∀ (q : Disks A) (u : Circle), q.val.1 + q.val.2 * (u : ℂ) ∈ A := fun q u =>
    q.property.2
      (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe,
          mul_one, norm_real, Real.norm_of_nonneg q.property.1.le])
  have hmem' : ∀ q : Disks A, q.val.1 ∈ A := fun q =>
    q.property.2 (mem_closedBall_self q.property.1.le)
  let Γ : C((I × Disks A) × Circle, ℂ) :=
    ⟨fun x => H x.1.1 (x.1.2.val.1 + x.1.2.val.2 * (x.2 : ℂ)) - H x.1.1 x.1.2.val.1,
      by
      refine Continuous.sub ?_ ?_
      · exact
          hH.comp_continuous (f := fun x : (I × Disks A) × Circle =>
            (x.1.1, x.1.2.val.1 + x.1.2.val.2 * (x.2 : ℂ))) (by fun_prop) fun x =>
            ⟨mem_univ _, hmem _ _⟩
      · exact
          hH.comp_continuous (f := fun x : (I × Disks A) × Circle => (x.1.1, x.1.2.val.1))
            (by fun_prop) fun x => ⟨mem_univ _, hmem' _⟩⟩
  have hne : ∀ x, Γ x ≠ 0 := fun x h =>
    by
    have h1 := hi x.1.1 (hmem _ _) (hmem' _) (sub_eq_zero.1 h)
    have h2 : (x.1.2.val.2 : ℂ) * (x.2 : ℂ) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have := x.1.2.property.1; rw [ofReal_eq_zero.1 h3] at this; exact lt_irrefl _ this
    · exact Circle.coe_ne_zero _ h3
  have iff : ∀ (s : I) (q : Disks A), Wind (Γ.curry (s, q)) ↔ WindAt (H s) q.val.1 q.val.2 :=
    fun s q => by
    unfold Wind WindAt
    have :
      ∀ t : ℝ,
        Γ.curry (s, q) (Circle.exp t) =
          H s (q.val.1 + q.val.2 * exp (t * Complex.I)) - H s q.val.1 :=
      fun t => by simp [Γ, Circle.coe_exp]
    simp only [this]
  intro z hz
  obtain ⟨r, hr, h1⟩ := nhds_basis_closedBall.mem_iff.1 (hA.mem_nhds hz)
  exact
    ⟨r, hr, h1,
      (iff s ⟨(z, r), hr, h1⟩).1
        (wind_family Γ.curry.continuous (fun x u => hne (x, u))
          ((iff s₀ ⟨(z₀, r₀), hr₀, hz₀⟩).2 h0) _)⟩

lemma orient_of_windAt {A : Set ℂ} (hA : IsOpen A) (hc : IsPreconnected A) {h : ℂ → ℂ}
    (hh : ContinuousOn h A) (hi : InjOn h A) {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hz₀ : closedBall z₀ r₀ ⊆ A) (h0 : WindAt h z₀ r₀) : Orient h A :=
  orient_family hA hc (H := fun _ => h)
    (hh.comp continuousOn_snd fun _ (hq : _ ∈ univ ×ˢ A) => hq.2) (fun _ => hi) (s₀ := 0)
    hr₀ hz₀ h0 0

/-- The maps of a stretch preserve the orientation. -/
lemma Stretch.orient {U E : Set ℂ} {G : I → ℂ → ℂ} (S : Stretch U E G) {A : Set ℂ}
    (hA : IsOpen A) (hc : IsPreconnected A) {h : ℂ → ℂ} (hh : ContinuousOn h A)
    (hi : InjOn h A) (ho : Orient h A) (s : I) : Orient (fun z => G s (h z)) A :=
  by
  intro z hz
  obtain ⟨r, hr, h1, h2⟩ := ho z hz
  exact
    orient_family hA hc (H := fun s z => G s (h z))
      (S.cont.comp_continuousOn
        (continuousOn_fst.prodMk
          (hh.comp continuousOn_snd fun _ (hq : _ ∈ univ ×ˢ A) => hq.2)))
      (fun s x hx y hy h => hi hx hy (S.inj s h)) (s₀ := 0) hr h1
      (by simpa only [WindAt, S.zero] using h2) s z hz

/-! ## The marking of the restrictions -/

lemma htpy_of_htp {X T : Set ℂ} {u v : ℂ → ℂ} (h : Pseudo.Htp X T u v) : ∃ H, Htpy H u v X T := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  exact ⟨H, h1, h4, h2, h3⟩

lemma htp_of_htpy {X T : Set ℂ} {u v : ℂ → ℂ} {H : ℝ × ℂ → ℂ} (h : Htpy H u v X T) :
    Pseudo.Htp X T u v :=
  ⟨H, h.cont, h.zero, h.one, h.maps⟩

lemma homeoOn_trans {h k : ℂ → ℂ} {A B C : Set ℂ} (H : HomeoOn h A B) (H' : HomeoOn k B C) :
    HomeoOn (fun z => k (h z)) A C :=
  by
  obtain ⟨h1, h2, i, h3, h4, h5, h6⟩ := H
  obtain ⟨k1, k2, j, k3, k4, k5, k6⟩ := H'
  exact
    ⟨k1.comp h1 h2, k2.comp h2, fun w => i (j w), h3.comp k3 k4, h4.comp k4, fun z hz => by
      simp only [k5 (h2 hz), h5 hz], fun w hw => by simp only [h6 (k4 hw), k6 hw]⟩

lemma homeoOn_injOn {h : ℂ → ℂ} {A B : Set ℂ} (H : HomeoOn h A B) : InjOn h A := by
  obtain ⟨-, -, i, -, -, h5, -⟩ := H
  exact h5.injOn

/-- the time of a homotopy, run backwards -/
noncomputable def rev (t : ℝ) : I := projIcc 0 1 zero_le_one (1 - t)

lemma continuous_rev : Continuous rev := continuous_projIcc.comp (by fun_prop)
lemma rev_zero : rev 0 = 1 := by simp [rev]
lemma rev_one : rev 1 = 0 := by simp [rev]

lemma Stretch.outer {U E : Set ℂ} {G : I → ℂ → ℂ} (S : Stretch U E G) {h : ℂ → ℂ}
    (hh : Outer h univ) : Outer (fun z => G 1 (h z)) U := fun C hC hCc =>
  hh (G 1 ⁻¹' C) (subset_univ _) (S.proper C hC hCc)

/--
The first conclusion of Theorem 2.5 passes from the plane to `F : U₁ → U₀`. In the paper `G₀ 1 =
J₀` and `G₁ 1 = J₁`.
-/
lemma mark₁_step {P F : ℂ → ℂ} {D 𝒦 U₀ U₁ E₀ E₁ : Set ℂ} {G₀ G₁ : I → ℂ → ℂ}
    (hA : IsOpen Dᶜ) (hc : IsPreconnected Dᶜ) (hA' : IsOpen (P ⁻¹' D)ᶜ)
    (hc' : IsPreconnected (P ⁻¹' D)ᶜ) (S₀ : Stretch U₀ E₀ G₀) (S₁ : Stretch U₁ E₁ G₁)
    (hG : ∀ s z, F (G₁ s z) = G₀ s (F z)) (h₀ : 𝒦 ⊆ E₀) (h₁ : 𝒦 ⊆ E₁) (h₁' : F ⁻¹' 𝒦 ⊆ E₁)
    (hU : U₁ ⊆ E₀) (M : Mark₁ P F D 𝒦 univ univ) : Mark₁ P F D 𝒦 U₀ U₁ :=
  by
  obtain ⟨h, h', a1, a2, a3, b1, b2, b3, e, H, hH⟩ := M
  rw [← compl_eq_univ_sdiff] at a1 b1 hH
  have hn : ∀ z ∈ (P ⁻¹' D)ᶜ, h' z ∉ 𝒦 := fun z hz => by
    rw [← hH.zero z hz]
    exact hH.maps ⟨by simp, hz⟩
  refine
    ⟨fun z => G₀ 1 (h z), fun z => G₁ 1 (h' z), homeoOn_trans a1 (S₀.homeoOn h₀),
      S₀.orient hA hc a1.1 (homeoOn_injOn a1) a2 1, S₀.outer a3,
      homeoOn_trans b1 (S₁.homeoOn h₁'), S₁.orient hA' hc' b1.1 (homeoOn_injOn b1) b2 1,
      S₁.outer b3, fun z hz => ?_, ?_⟩
  · rw [hG, e z hz]
  · refine
      htpy_of_htp
        (Pseudo.Htp.trans ?_
          ((htp_of_htpy hH).comp_left (S₀.cont_at 1).continuousOn fun z hz =>
            ⟨S₀.mem z, S₀.not_mem h₀ hz⟩))
    refine ⟨fun q => G₀ 1 (G₁ (rev q.1) (h' q.2)), ?_, fun z hz => ?_, fun z hz => ?_, ?_⟩
    · refine
        (S₀.cont_at 1).comp_continuousOn
          (S₁.cont.comp_continuousOn
            ((continuous_rev.comp continuous_fst).continuousOn.prodMk ?_))
      exact b1.1.comp continuousOn_snd fun q hq => hq.2
    · simp only [rev_zero]; exact S₀.fix 1 _ (hU (S₁.mem _))
    · simp only [rev_one, S₁.zero]
    · rintro ⟨t, z⟩ ⟨-, hz⟩
      exact ⟨S₀.mem _, S₀.not_mem h₀ (S₁.not_mem h₁ (hn z hz))⟩

/-- The second conclusion of Theorem 2.5 for the inclusion of `U₁` in `U₀`: `Φ = J₀ ∘ J₁⁻¹`.
-/
lemma mark₂_step {𝒦 U₀ U₁ E₀ E₁ N : Set ℂ} {G₀ G₁ : I → ℂ → ℂ} (S₀ : Stretch U₀ E₀ G₀)
    (S₁ : Stretch U₁ E₁ G₁) (hU : U₁ ⊆ E₀) (hN : IsOpen N) (h𝒦 : 𝒦 ⊆ N) (hN₀ : N ⊆ E₀)
    (hN₁ : N ⊆ E₁) : Mark₂ 𝒦 U₀ U₁ :=
  by
  have k0 := S₀.homeoOn (empty_subset _)
  have k1 := S₁.homeoOn (empty_subset _)
  rw [compl_empty, sdiff_empty] at k0 k1
  obtain ⟨c1, c2, g, c3, c4, c5, c6⟩ := k1
  have hg : ∀ z ∈ N, g z = z := fun z hz =>
    by
    have h1 := c5 (mem_univ z)
    rwa [S₁.fix 1 z (hN₁ hz)] at h1
  have hg' : ∀ z ∈ U₁, z ∉ 𝒦 → g z ∉ 𝒦 := fun z hz h h1 =>
    by
    have h2 := c6 hz
    rw [S₁.fix 1 _ (hN₁ (h𝒦 h1))] at h2
    exact h (h2 ▸ h1)
  refine
    ⟨fun z => G₀ 1 (g z), homeoOn_trans ⟨c3, c4, G₁ 1, c1, c2, c6, c5⟩ k0, ?_, fun q =>
      G₀ 1 (G₁ (rev q.1) (g q.2)), ⟨?_, ?_, fun z hz => ?_, fun z _ => ?_⟩, N, hN, h𝒦,
      fun t _ z hz => ?_⟩
  · have : EqOn (fun z => G₀ 1 (g z)) id 𝒦 := fun z hz => by
      simp only [hg z (h𝒦 hz), S₀.fix 1 z (hN₀ (h𝒦 hz)), id]
    rw [this.image_eq, image_id]
  · refine
      (S₀.cont_at 1).comp_continuousOn
        (S₁.cont.comp_continuousOn
          ((continuous_rev.comp continuous_fst).continuousOn.prodMk ?_))
    exact c3.comp continuousOn_snd fun q hq => hq.2.1
  · rintro ⟨t, z⟩ ⟨-, hz⟩
    exact
      ⟨S₀.mem _, S₀.not_mem (h𝒦.trans hN₀) (S₁.not_mem (h𝒦.trans hN₁) (hg' z hz.1 hz.2))⟩
  · simp only [rev_zero]
    rw [c6 hz.1]; exact S₀.fix 1 _ (hU hz.1)
  · simp only [rev_one, S₁.zero]
  · simp only [hg z hz.1, S₁.fix _ z (hN₁ hz.1), S₀.fix _ z (hN₀ hz.1)]

/--
**The remark on planar pairs of [Jas26a, Section 2.4]**, topological core. `F` is a double cover
of the plane branched over a point of the
compact set `𝒦 ⊆ F⁻¹(𝒦)`, and `F⁻¹(U) ⊆ E` for a stretch of the plane to `U ⊇ 𝒦` that fixes `E`.
If the first conclusion of Theorem 2.5
holds for `F : ℂ → ℂ`, then both conclusions hold for every restriction `F : F^{-n-1}(U) →
F^{-n}(U)`.
-/
theorem marks_of_plane {P F : ℂ → ℂ} {x₀ : ℂ} {D 𝒦 U E : Set ℂ} {G : I → ℂ → ℂ}
    (hA : IsOpen Dᶜ) (hc : IsPreconnected Dᶜ) (hA' : IsOpen (P ⁻¹' D)ᶜ)
    (hc' : IsPreconnected (P ⁻¹' D)ᶜ) (B : Double F x₀) (S : Stretch U E G) (hUo : IsOpen U)
    (hUE : F ⁻¹' U ⊆ E) (h𝒦 : 𝒦 ⊆ U) (hinv : 𝒦 ⊆ F ⁻¹' 𝒦) (hcv : F x₀ ∈ 𝒦)
    (M : Mark₁ P F D 𝒦 univ univ) :
    (∀ n, Mark₁ P F D 𝒦 (F^[n] ⁻¹' U) (F^[n + 1] ⁻¹' U)) ∧
      ∀ n, 1 ≤ n → Mark₂ 𝒦 U (F^[n] ⁻¹' U) :=
  by
  have hcF := B.proper.continuous
  have hit : ∀ n, 𝒦 ⊆ F^[n] ⁻¹' 𝒦 := fun n => by
    induction n with
    | zero => exact fun z hz => hz
    | succ n ih =>
      exact fun z hz => by
        rw [mem_preimage, Function.iterate_succ_apply]
        exact ih (hinv hz)
  have hU' : ∀ n, F^[n + 1] ⁻¹' U ⊆ F^[n] ⁻¹' E := fun n z hz =>
    hUE (by rw [mem_preimage, Function.iterate_succ_apply'] at hz; exact hz)
  have hKU : ∀ n, 𝒦 ⊆ F^[n] ⁻¹' U := fun n z hz => h𝒦 (hit n hz)
  have ho : ∀ n, IsOpen (F^[n] ⁻¹' U) := fun n => hUo.preimage (hcF.iterate n)
  obtain ⟨T, T1, T2⟩ :=
    S.tower B fun n => interior_maximal (hU' n) (ho (n + 1)) (hKU (n + 1) hcv)
  have hKE : ∀ n, 𝒦 ⊆ F^[n] ⁻¹' E := fun n => (hKU (n + 1)).trans (hU' n)
  refine
    ⟨fun n =>
      mark₁_step hA hc hA' hc' (T1 n) (T1 (n + 1)) (T2 n) (hKE n) (hKE (n + 1))
        (fun z hz => ?_) (hU' n) M,
      fun n hn => ?_⟩
  · rw [mem_preimage, Function.iterate_succ_apply]; exact hKE n hz
  · have hsub : ∀ n, 1 ≤ n → F^[n] ⁻¹' U ⊆ E :=
      by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simpa using hUE
      | succ n _ ih =>
        intro z hz
        rw [mem_preimage, Function.iterate_succ_apply] at hz
        exact hUE (S.sub (ih hz))
    exact mark₂_step S (T1 n) (hsub n hn) (ho (n + 1)) (hKU _) (hsub _ (by omega)) (hU' n)

/-! ## The complements of the closed basins -/

lemma isPreconnected_far {R : ℝ} (hR : 0 ≤ R) : IsPreconnected {z : ℂ | R < ‖z‖} :=
  by
  have h :
    {z : ℂ | R < ‖z‖} =
      (fun q : ℝ × ℝ => (q.1 : ℂ) * exp (q.2 * Complex.I)) '' (Ioi R ×ˢ univ) :=
    by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, arg z), ⟨hz, mem_univ _⟩, norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩
      have h1 : R < r := hr
      simpa [norm_exp_ofReal_mul_I, abs_of_pos (hR.trans_lt h1)] using h1
  rw [h]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by fun_prop)

lemma norm_f_ge (a z : ℂ) : ‖z‖ ^ 2 - ‖a‖ ≤ ‖f a z‖ := by
  have := norm_sub_le (z ^ 2 + a) a
  rw [add_sub_cancel_right, norm_pow] at this
  unfold f; linarith

lemma continuous_f (a : ℂ) : Continuous (f a) := by unfold f; fun_prop

/--
The preimage under a quadratic polynomial of a connected neighborhood of `∞` is connected.
-/
lemma isPreconnected_preimage {a : ℂ} {A : Set ℂ} (hA : IsOpen A) (hc : IsPreconnected A)
    {ρ : ℝ} (hρ : ∀ z, ρ ≤ ‖z‖ → z ∈ A) : IsPreconnected (f a ⁻¹' A) :=
  by
  have hcf := continuous_f a
  have hof : IsOpenMap (f a) := Pseudo.isOpenMap_iter a 1
  have hBo : IsOpen (f a ⁻¹' A) := hA.preimage hcf
  set R : ℝ := 1 + |ρ| + ‖a‖ with hR
  have hR1 : 1 ≤ R := by have := abs_nonneg ρ; have := norm_nonneg a; linarith
  have hfar : {z : ℂ | R < ‖z‖} ⊆ f a ⁻¹' A := fun z hz =>
    hρ _
      (by
        have h1 : R < ‖z‖ := hz
        have h2 := norm_f_ge a z
        have h3 := le_abs_self ρ
        nlinarith)
  set x : ℂ := ((R + 1 : ℝ) : ℂ)
  have hxn : ‖x‖ = R + 1 := by rw [norm_real, Real.norm_of_nonneg (by linarith)]
  have hx : x ∈ {z : ℂ | R < ‖z‖} := by rw [mem_ofPred_eq, hxn]; linarith
  refine
    isPreconnected_of_forall x fun y hy =>
      ⟨connectedComponentIn (f a ⁻¹' A) y, connectedComponentIn_subset _ _, ?_,
        mem_connectedComponentIn hy, isPreconnected_connectedComponentIn⟩
  set C := connectedComponentIn (f a ⁻¹' A) y with hC
  have hCo : IsOpen C := hBo.connectedComponentIn
  have hrel : ∀ v ∈ closure C, v ∈ f a ⁻¹' A → v ∈ C := fun v hv hvB =>
    by
    obtain ⟨u, hu, hu'⟩ :=
      mem_closure_iff.1 hv _ (hBo.connectedComponentIn (x := v))
        (mem_connectedComponentIn hvB)
    have h1 := connectedComponentIn_eq hu
    have h2 := connectedComponentIn_eq hu'
    rw [hC, h2, ← h1]; exact mem_connectedComponentIn hvB
  have hsurj : A ⊆ f a '' C :=
    by
    refine
      hc.subset_left_of_subset_union (hof _ hCo)
        ((Height.isProperMap_f a).isClosedMap _ (isClosed_closure (s := C))).isOpen_compl
        (disjoint_left.2 fun w hw h => h ((image_mono subset_closure) hw)) (fun w hw => ?_)
        ⟨f a y, hy, y, mem_connectedComponentIn hy, rfl⟩
    by_cases h : w ∈ f a '' closure C
    · obtain ⟨v, hv, rfl⟩ := h
      exact .inl ⟨v, hrel v hv hw, rfl⟩
    · exact .inr h
  obtain ⟨v, hv, hvx⟩ := hsurj (hfar hx)
  have hvn : ‖v‖ = ‖x‖ :=
    by
    have h1 : v ^ 2 = x ^ 2 := add_right_cancel hvx
    have h2 := congrArg norm h1
    rw [norm_pow, norm_pow] at h2
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  have h3 :=
    (isPreconnected_far (by linarith : 0 ≤ R)).subset_connectedComponentIn (x := v)
      (by rw [mem_ofPred_eq, hvn]; exact hx) hfar
  rw [← connectedComponentIn_eq hv] at h3
  exact h3 hx

/--
The complement of finitely many disjoint full continua is connected, since they can be collapsed
to points.
-/
lemma isPreconnected_compl_un (hCF : Pseudo.CollapseFact) {p : ℕ} {K : ℕ → Set ℂ}
    (hK : ∀ i < p, IsCompact (K i)) (hKc : ∀ i < p, IsConnected (K i))
    (hKf : ∀ i < p, IsPreconnected (K i)ᶜ)
    (hd : ∀ i < p, ∀ j < p, i ≠ j → Disjoint (K i) (K j)) :
    IsPreconnected (Pseudo.un p K)ᶜ :=
  by
  have : ∀ i, ∃ x, i < p → x ∈ K i := fun i =>
    by
    by_cases h : i < p
    · obtain ⟨x, hx⟩ := (hKc i h).nonempty; exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose x hx using this
  obtain ⟨β, R, pr, τ, Fm, -⟩ :=
    Pseudo.exists_fam hCF hK hKc hKf hx hd (N := fun _ => univ) fun i _ =>
      ⟨isOpen_univ, subset_univ _⟩
  obtain ⟨-, ⟨s1, s2, k, -, k2, -, k4⟩, -, -⟩ := Fm.homeo
  have hcount : (Pseudo.pt p x).Countable :=
    by
    have : Pseudo.pt p x = x '' Iio p := by ext w; simp [Pseudo.pt, eq_comm]
    rw [this]; exact ((finite_Iio p).image _).countable
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact_mod_cast one_lt_two
  have h1 := (hcount.isConnected_compl_of_one_lt_rank hrank).isPreconnected.image _ s1
  have h2 : Pseudo.gl p (Pseudo.Fam.V β) τ '' (Pseudo.pt p x)ᶜ = (Pseudo.un p K)ᶜ :=
    Subset.antisymm (image_subset_iff.2 s2) fun w hw => ⟨k w, k2 hw, k4 w hw⟩
  rwa [h2] at h1

/-! ## The model -/

/-- The basin of a superattracting fixed point is open. -/
lemma isOpen_attr {g : ℂ → ℂ} (hg : Continuous g) {q : ℂ} (hq : g q = q)
    (hd : HasDerivAt g 0 q) : IsOpen {w | Tendsto (fun n => g^[n] w) atTop (𝓝 q)} :=
  by
  obtain ⟨r, hr, h1⟩ : ∃ r > 0, ∀ w ∈ ball q r, ‖g w - q‖ ≤ 1 / 2 * ‖w - q‖ :=
    by
    have h2 := hd.isLittleO.def (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
    exact ⟨r, hr, fun w hw => by simpa [hq] using h3 w hw⟩
  have hball : ∀ w ∈ ball q r, Tendsto (fun n => g^[n] w) atTop (𝓝 q) :=
    by
    intro w hw
    have h2 : ∀ n, ‖g^[n] w - q‖ ≤ (1 / 2) ^ n * ‖w - q‖ :=
      by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [mem_ball, dist_eq_norm] at hw
        have h3 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h4 : g^[n] w ∈ ball q r := by
          rw [mem_ball, dist_eq_norm]; nlinarith [norm_nonneg (w - q)]
        rw [Function.iterate_succ_apply', pow_succ]
        nlinarith [h1 _ h4]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) h2 ?_
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).mul_const
        ‖w - q‖
  rw [isOpen_iff_mem_nhds]
  intro w hw
  obtain ⟨N, hN⟩ := (hw.eventually (ball_mem_nhds q hr)).exists
  filter_upwards [(hg.iterate N).continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds hN)] with
    v hv
  refine (tendsto_add_atTop_iff_nat N).1 ((hball _ hv).congr fun n => ?_)
  rw [Function.iterate_add_apply]

/--
The two descriptions of the closed immediate basins, in `MLC/Pseudo.lean` and in
`MLC/FunnelHeight.lean`, agree.
-/
lemma basin_eq {a : ℂ} {p : ℕ} (h0 : Thurston.z a p = 0) {D : ℕ → Set ℂ}
    (hD : Pseudo.Basin a p D) {i : ℕ} (hi : i < p) : D i = basin a p i :=
  by
  have hfix : (f a)^[p] ((f a)^[i] 0) = (f a)^[i] 0 := by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply,
      show (f a)^[p] 0 = 0 from h0]
  have hder : HasDerivAt (f a)^[p] 0 ((f a)^[i] 0) :=
    by
    have h1 := hasDerivAt_iterate p a ((f a)^[i] 0)
    have h2 : mult p a ((f a)^[i] 0) = 0 :=
      by
      rcases Nat.eq_zero_or_pos i with rfl | h3
      · exact Finset.prod_eq_zero (Finset.mem_range.2 hi) (by simp)
      · refine Finset.prod_eq_zero (Finset.mem_range.2 (by omega : p - i < p)) ?_
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le,
          show (f a)^[p] 0 = 0 from h0, mul_zero]
    rwa [h2] at h1
  have ho := isOpen_attr ((continuous_f a).iterate p) hfix hder
  have e :
    {w | Tendsto (fun n => (f a)^[n * p] w) atTop (𝓝 (Thurston.z a i))} =
      {w | Tendsto (fun n => ((f a)^[p])^[n] w) atTop (𝓝 ((f a)^[i] 0))} :=
    by ext w; simp only [mem_ofPred_eq, ← Function.iterate_mul, mul_comm p]; rfl
  have e' :
    {w | Tendsto (fun n => (f a)^[p * n] w) atTop (𝓝 ((f a)^[i] 0))} =
      {w | Tendsto (fun n => ((f a)^[p])^[n] w) atTop (𝓝 ((f a)^[i] 0))} :=
    by ext w; simp only [mem_ofPred_eq, ← Function.iterate_mul]
  rw [hD.eq i hi, e, ho.interior_eq, basin, e']; rfl

lemma un_eq_cyc {p : ℕ} (K : ℕ → Set ℂ) : Pseudo.un p K = cyc p K := by
  ext w; simp [Pseudo.un, cyc]

lemma cyc_basin {a : ℂ} {p : ℕ} (h0 : Thurston.z a p = 0) {D : ℕ → Set ℂ}
    (hD : Pseudo.Basin a p D) : cyc p D = cyc p (basin a p) :=
  iUnion₂_congr fun _ hi => basin_eq h0 hD hi

lemma model_of_basin {a : ℂ} {p : ℕ} (h0 : Thurston.z a p = 0) {D : ℕ → Set ℂ}
    (hD : Pseudo.Basin a p D) : Model a p :=
  ⟨h0, fun i hi j hj hij => by
    rw [← basin_eq h0 hD hi, ← basin_eq h0 hD hj]
    exact hD.disj i hi j hj hij⟩

/-! ## The first conclusion of Theorem 2.5 on the plane, from the marking of `MLC/Pseudo.lean` -/

lemma exists_radius {P : ℂ → Prop} (h : ∀ᶠ z in cocompact ℂ, P z) :
    ∃ ρ : ℝ, ∀ z, ρ ≤ ‖z‖ → P z :=
  by
  obtain ⟨t, ht, h1⟩ := mem_cocompact.1 h
  obtain ⟨R, hR⟩ := ht.isBounded.exists_norm_le
  exact ⟨R + 1, fun z hz => h1 fun h2 => by linarith [hR z h2]⟩

lemma eventually_of_radius {P : ℂ → Prop} {ρ : ℝ} (h : ∀ z, ρ ≤ ‖z‖ → P z) :
    ∀ᶠ z in cocompact ℂ, P z :=
  (tendsto_norm_cocompact_atTop.eventually_ge_atTop ρ).mono h

/-- A map near `z ↦ z` or near `z ↦ -z` preserves the orientation. -/
lemma windAt_near {h : ℂ → ℂ} {z₀ τ : ℂ} (hc : ContinuousOn h (closedBall z₀ 1))
    (hτ : τ = 1 ∨ τ = -1) (hh : ∀ z ∈ closedBall z₀ 1, ‖h z - τ * z‖ ≤ 1 / 4) :
    WindAt h z₀ 1 :=
  by
  have hm : ∀ u : Circle, z₀ + (u : ℂ) ∈ closedBall z₀ 1 := fun u => by
    simp [mem_closedBall, dist_eq_norm]
  have hτn : ‖τ‖ = 1 := by rcases hτ with rfl | rfl <;> simp
  let Γ : C(Circle, ℂ) := ⟨fun u => τ * u, by fun_prop⟩
  let Γ' : C(Circle, ℂ) :=
    ⟨fun u => h (z₀ + u) - h z₀, (hc.comp_continuous (by fun_prop) hm).sub continuous_const⟩
  have hw : Wind Γ :=
    by
    have e : ∀ s : ℂ, exp s = τ → Wind Γ := fun s hs =>
      ⟨fun t => s + t * Complex.I, by fun_prop, fun t => by
        rw [Complex.exp_add, hs]
        simp [Γ, Circle.coe_exp], by push_cast; ring⟩
    rcases hτ with h1 | h1
    · exact e 0 (by rw [h1, Complex.exp_zero])
    · exact e (π * Complex.I) (by rw [h1, Complex.exp_pi_mul_I])
  have h1 : Wind Γ' :=
    hw.perturb fun u => by
      have a1 := hh _ (hm u)
      have a2 := hh z₀ (mem_closedBall_self zero_le_one)
      have e : Γ' u - Γ u = (h (z₀ + u) - τ * (z₀ + u)) - (h z₀ - τ * z₀) := by
        simp only [Γ, Γ', ContinuousMap.coe_mk]; ring
      have e' : ‖Γ u‖ = 1 := by simp [Γ, hτn]
      rw [e, e']
      linarith [norm_sub_le (h (z₀ + u) - τ * (z₀ + u)) (h z₀ - τ * z₀)]
  obtain ⟨θ, b1, b2, b3⟩ := h1
  refine ⟨θ, b1, fun t => ?_, b3⟩
  rw [← b2 t]; simp [Γ', Circle.coe_exp]

lemma ball_far {ρ : ℝ} (hρ : 0 ≤ ρ) : ∀ z ∈ closedBall (((ρ + 1 : ℝ) : ℂ)) 1, ρ ≤ ‖z‖ :=
  fun z hz =>
  by
  have h1 : ‖((ρ + 1 : ℝ) : ℂ)‖ = ρ + 1 := by
    rw [norm_real, Real.norm_of_nonneg (by linarith)]
  rw [mem_closedBall, dist_eq_norm] at hz
  have h2 := norm_sub_norm_le ((ρ + 1 : ℝ) : ℂ) z
  rw [norm_sub_rev] at h2; linarith

/--
The two forms of the marking of the plane agree. `Pseudo.Marks` says that `h` is the identity near
`∞`; `Mark₁` asks that `h` and `h'` preserve the
orientation and the outer end. The orientation is computed near `∞`, where `h'(z)² + c = z² + a`,
and it is constant, since `ℂ \ D` and
`ℂ \ P⁻¹(D)` are connected. This uses that `φ` has bounded support. -/
theorem mark₁_plane (hCF : Pseudo.CollapseFact) {a c : ℂ} {φ : ℂ ≃ₜ ℂ} {p : ℕ}
    {D K : ℕ → Set ℂ} {h h' : ℂ → ℂ} (hD : Pseudo.Basin a p D)
    (hφ : ∃ ρ : ℝ, ∀ w, ρ ≤ ‖w‖ → φ w = w)
    (M : Pseudo.Marks (f a) (fun w => f c (φ w)) p D K h h') :
    Mark₁ (f a) (fun w => f c (φ w)) (Pseudo.un p D) (Pseudo.un p K) univ univ :=
  by
  set F : ℂ → ℂ := fun w => f c (φ w) with hF
  have hcF : Continuous F := (continuous_f c).comp φ.continuous
  have hDc : IsCompact (Pseudo.un p D) :=
    by
    have : Pseudo.un p D = ⋃ i ∈ Finset.range p, D i := by ext w; simp [Pseudo.un]
    rw [this];
    exact
      (Finset.range p).isCompact_biUnion fun i hi => hD.compact i (Finset.mem_range.1 hi)
  have hA : IsOpen (Pseudo.un p D)ᶜ := hDc.isClosed.isOpen_compl
  have hc := isPreconnected_compl_un hCF hD.compact hD.conn hD.full hD.disj
  obtain ⟨ρ₁, hρ₁⟩ := exists_radius hDc.compl_mem_cocompact
  have hc' : IsPreconnected (f a ⁻¹' (Pseudo.un p D)ᶜ) := isPreconnected_preimage hA hc hρ₁
  have hA' : IsOpen (f a ⁻¹' (Pseudo.un p D)ᶜ) := hA.preimage (continuous_f a)
  obtain ⟨h1, h2, k, k1, k2, k3, k4⟩ := M.homeo
  obtain ⟨h1', h2', k', k1', k2', k3', k4'⟩ := M.homeo'
  obtain ⟨ρ₂, hρ₂⟩ := M.far
  obtain ⟨ρ₃, hρ₃⟩ := hφ
  have out : Outer h univ := fun C _ hC =>
    by
    filter_upwards [hC.compl_mem_cocompact, eventually_of_radius hρ₂] with z hz hz'
    rw [hz']; exact hz
  have tP : Tendsto (f a) (cocompact ℂ) (cocompact ℂ) :=
    (isProperMap_iff_tendsto_cocompact.1 (Height.isProperMap_f a)).2
      -- `F(h'(z)) = P(z)` near `∞`
  have ev : ∀ᶠ z in cocompact ℂ, z ∈ f a ⁻¹' (Pseudo.un p D)ᶜ ∧ F (h' z) = f a z :=
    by
    filter_upwards [tP.eventually (eventually_of_radius hρ₂),
      tP.eventually hDc.compl_mem_cocompact] with z b1 b2
    exact ⟨b2, by rw [M.eq z b2, b1]⟩
  have out' : Outer h' univ := fun C _ hC =>
    by
    filter_upwards [ev, tP.eventually (hC.image hcF).compl_mem_cocompact] with z b1 b2 b3
    exact b2 ⟨_, b3, b1.2⟩
  have o : Orient h (Pseudo.un p D)ᶜ :=
    by
    have hr : 0 ≤ max 0 (max ρ₁ ρ₂) := le_max_left _ _
    have hsub : closedBall (((max 0 (max ρ₁ ρ₂) + 1 : ℝ) : ℂ)) 1 ⊆ (Pseudo.un p D)ᶜ :=
      fun z hz =>
      hρ₁ z (((le_max_left _ _).trans (le_max_right _ _)).trans (ball_far hr z hz))
    refine
      orient_of_windAt hA hc h1 (fun x hx y hy e => by rw [← k3 x hx, ← k3 y hy, e]) one_pos
        hsub (windAt_near (h1.mono hsub) (.inl rfl) fun z hz => ?_)
    rw [hρ₂ z (((le_max_right _ _).trans (le_max_right _ _)).trans (ball_far hr z hz))]
    norm_num
  have o' : Orient h' (f a ⁻¹' (Pseudo.un p D)ᶜ) :=
    by
    obtain ⟨ρ₄, hρ₄⟩ :=
      exists_radius
        (ev.and (out' (closedBall 0 ρ₃) (subset_univ _) (isCompact_closedBall _ _)))
    set ρ : ℝ := max (4 * ‖a - c‖ + 1) ρ₄ with hρ
    have hρa : 4 * ‖a - c‖ + 1 ≤ ρ := le_max_left _ _
    have hr : 0 ≤ ρ := by linarith [norm_nonneg (a - c)]
    have hfar := ball_far hr
    have hsub : closedBall (((ρ + 1 : ℝ) : ℂ)) 1 ⊆ f a ⁻¹' (Pseudo.un p D)ᶜ := fun z hz =>
      (hρ₄ z ((le_max_right _ _).trans (hfar z hz))).1.1
    have hc1 := h1'.mono hsub
    have sq : ∀ z ∈ closedBall (((ρ + 1 : ℝ) : ℂ)) 1, (h' z - z) * (h' z + z) = a - c :=
      fun z hz =>
      by
      obtain ⟨⟨-, b1⟩, b2⟩ := hρ₄ z ((le_max_right _ _).trans (hfar z hz))
      rw [mem_closedBall_zero_iff, not_le] at b2
      simp only [hF, hρ₃ _ b2.le, f] at b1
      linear_combination b1
    have dich :
      ∀ z ∈ closedBall (((ρ + 1 : ℝ) : ℂ)) 1,
        ‖h' z - z‖ ≤ 1 / 4 ∨ ‖h' z + z‖ ≤ 1 / 4 ∧ 1 ≤ ‖h' z - z‖ :=
      fun z hz => by
      have b1 := congrArg norm (sq z hz)
      rw [norm_mul] at b1
      have b2 := hfar z hz
      have b3 : 2 * ‖z‖ ≤ ‖h' z + z‖ + ‖h' z - z‖ :=
        by
        have := norm_sub_le (h' z + z) (h' z - z)
        rwa [show h' z + z - (h' z - z) = 2 * z by ring, norm_mul, Complex.norm_ofNat] at
          this
      have b4 := norm_nonneg (h' z + z)
      have b5 := norm_nonneg (h' z - z)
      have b6 := norm_nonneg (a - c)
      rcases le_total ‖h' z - z‖ ‖h' z + z‖ with b7 | b7
      · left; by_contra! b8; nlinarith
      · right
        have b9 : ‖h' z + z‖ ≤ 1 / 4 := by by_contra! b8; nlinarith
        exact ⟨b9, by linarith⟩
    have hball : IsPreconnected (closedBall (((ρ + 1 : ℝ) : ℂ)) 1) :=
      (convex_closedBall _ _).isPreconnected
    have hcn : ContinuousOn (fun z => ‖h' z - z‖) (closedBall (((ρ + 1 : ℝ) : ℂ)) 1) :=
      (hc1.sub continuousOn_id).norm
    refine
      orient_of_windAt hA' hc' h1' (fun x hx y hy e => by rw [← k3' x hx, ← k3' y hy, e])
        one_pos hsub ?_
    by_cases hall : ∀ z ∈ closedBall (((ρ + 1 : ℝ) : ℂ)) 1, ‖h' z - z‖ ≤ 1 / 4
    · exact windAt_near hc1 (.inl rfl) fun z hz => by rw [one_mul]; exact hall z hz
    · push Not at hall
      obtain ⟨x, hx, hx'⟩ := hall
      have hx1 := ((dich x hx).resolve_left (not_le.2 hx')).2
      refine windAt_near hc1 (.inr rfl) fun z hz => ?_
      rw [show h' z - -1 * z = h' z + z by ring]
      rcases dich z hz with b1 | b1
      · exfalso
        obtain ⟨y, hy, hy'⟩ :=
          hball.intermediate_value hz hx hcn
            (show (1 / 2 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
        simp only at hy'
        rcases dich y hy with b2 | b2
        · linarith
        · linarith [b2.2]
      · exact b1.1
  refine ⟨h, h', ?_, o, out, ?_, o', out', M.eq, htpy_of_htp ?_⟩
  · rw [← compl_eq_univ_sdiff];
    exact ⟨h1, h2, k, k1, k2, fun z hz => k3 z hz, fun w hw => k4 w hw⟩
  · rw [← compl_eq_univ_sdiff];
    exact ⟨h1', h2', k', k1', k2', fun z hz => k3' z hz, fun w hw => k4' w hw⟩
  · rw [← compl_eq_univ_sdiff]; exact M.htp

/-! ## Planar pairs: Lemma 2.1 and the remark of Section 2.4 -/

lemma isOpen_of_unif {U : Set ℂ} (h : ∃ ψ a, Unif ψ U a) : IsOpen U := by
  obtain ⟨ψ, a, h⟩ := h
  rw [← h.image, isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have h1 := ((h.diff.analyticAt (isOpen_ball.mem_nhds hz)).hasStrictDerivAt).map_nhds_eq
    (Koebe.deriv_ne_zero_of_injOn isOpen_ball h.diff h.inj hz)
  rw [← h1]; exact image_mem_map (isOpen_ball.mem_nhds hz)

section Pair
variable {F : ℂ → ℂ} {U : Set ℂ} {x₀ : ℂ} {p : ℕ} {K : ℕ → Set ℂ}

lemma cycle_step (C : PrimitiveCycle F U x₀ p K) {j : ℕ} (hj : j < p) :
    MapsTo F (K j) (K (j + 1)) := fun z hz =>
  by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · exact C.pre.symm.subset hz
  · rw [← C.onto j h hj]; exact mem_image_of_mem F hz

lemma cycle_inv (C : PrimitiveCycle F U x₀ p K) : cyc p K ⊆ F ⁻¹' cyc p K := fun z hz => by
  obtain ⟨j, hj, hz⟩ := mem_iUnion₂.1 hz
  have h1 := cycle_step C hj hz
  rcases (Nat.succ_le_of_lt hj : j + 1 ≤ p).eq_or_lt with h2 | h2
  · rw [show j + 1 = p from h2, C.cyc] at h1
    exact mem_iUnion₂.2 ⟨0, by have := C.two_le; exact mem_Iio.2 (by omega), h1⟩
  · exact mem_iUnion₂.2 ⟨_, h2, h1⟩

lemma cycle_inv_iter (C : PrimitiveCycle F U x₀ p K) (n : ℕ) :
    cyc p K ⊆ F^[n] ⁻¹' cyc p K := by
  induction n with
  | zero => exact fun z hz => hz
  | succ n ih =>
    exact fun z hz => by
      rw [mem_preimage, Function.iterate_succ_apply]
      exact ih (cycle_inv C hz)

lemma cycle_sub (C : PrimitiveCycle F U x₀ p K) : cyc p K ⊆ U :=
  iUnion₂_subset fun i hi => (C.sub i hi).trans inter_subset_right

lemma cycle_value (C : PrimitiveCycle F U x₀ p K) : F x₀ ∈ cyc p K :=
  mem_iUnion₂.2 ⟨1, C.two_le, C.pre.symm.subset C.crit⟩

/--
**[Jas26a, Lemma 2.1]** for a planar pair, where `Uₙ = F^{-n}(U)`, `ιₙ` is the inclusion and the
cycle of `(iₙ, fₙ)` is `K` itself: `K` is a primitive
cycle of `F : U_{n+1} → Uₙ`, and the critical values of `F^n` lie in `𝒦`. That `Uₙ` is a disk is
`disk_of_stretch`.
-/
theorem lemma_2_1 (H : Height.PlanarPair F U x₀) (C : PrimitiveCycle F U x₀ p K) (n : ℕ) :
    PrimitiveCycle F (F^[n] ⁻¹' U) x₀ p K ∧
      ∀ z, (fderiv ℝ F^[n] z).det = 0 → F^[n] z ∈ cyc p K :=
  by
  constructor
  · have h1 : ∀ m, cyc p K ⊆ F^[m] ⁻¹' U := fun m z hz =>
      cycle_sub C (cycle_inv_iter C m hz)
    refine { C with sub := fun i hi z hz => ?_ }
    have hz' : z ∈ cyc p K := mem_iUnion₂.2 ⟨i, hi, hz⟩
    refine ⟨?_, h1 n hz'⟩
    rw [mem_preimage, mem_preimage, ← Function.iterate_succ_apply]
    exact h1 (n + 1) hz'
  · have hd : Differentiable ℝ F := H.smooth.differentiable (by simp)
    induction n with
    | zero =>
      intro z hz
      exfalso
      rw [Function.iterate_zero, fderiv_id] at hz
      simp [ContinuousLinearMap.det] at hz
    | succ n ih =>
      intro z hz
      rw [Function.iterate_succ', fderiv_comp z (hd _) (hd.iterate n z),
        Height.det_comp] at hz
      rw [Function.iterate_succ_apply']
      rcases mul_eq_zero.1 hz with h | h
      · have : F^[n] z = x₀ := by by_contra h1; exact H.loc _ h1 h
        rw [this]; exact cycle_value C
      · exact cycle_inv C (ih z h)

variable {a : ℂ} {D : ℕ → Set ℂ}

/--
**The remark on planar pairs in [Jas26a, Section 2.4]**, with a given stretch of the plane to `U`.
If the first conclusion of
Theorem 2.5 holds for `F : ℂ → ℂ`, with `ℂ` in place of `U` and `U'`, then the pair `F : F⁻¹(U) →
U` is marked by `P = f_a` up to every time.
-/
theorem remark_2_4 (hCF : Pseudo.CollapseFact) (h0 : Thurston.z a p = 0)
    (hD : Pseudo.Basin a p D) (H : Height.PlanarPair F U x₀) (C : PrimitiveCycle F U x₀ p K)
    {E : Set ℂ} {G : I → ℂ → ℂ} (S : Stretch U E G) (hUE : F ⁻¹' U ⊆ E)
    (M : Mark₁ (f a) F (cyc p (basin a p)) (cyc p K) univ univ) (N : ℕ) :
    Marked a F U p K N :=
  by
  have e : cyc p (basin a p) = Pseudo.un p D := by rw [un_eq_cyc, cyc_basin h0 hD]
  have hDc : IsCompact (Pseudo.un p D) :=
    by
    have : Pseudo.un p D = ⋃ i ∈ Finset.range p, D i := by ext w; simp [Pseudo.un]
    rw [this];
    exact
      (Finset.range p).isCompact_biUnion fun i hi => hD.compact i (Finset.mem_range.1 hi)
  have hA : IsOpen (cyc p (basin a p))ᶜ := e ▸ hDc.isClosed.isOpen_compl
  have hc : IsPreconnected (cyc p (basin a p))ᶜ :=
    e ▸ isPreconnected_compl_un hCF hD.compact hD.conn hD.full hD.disj
  obtain ⟨ρ, hρ⟩ := exists_radius hDc.compl_mem_cocompact
  have hc' : IsPreconnected (f a ⁻¹' (cyc p (basin a p))ᶜ) :=
    isPreconnected_preimage hA hc (e ▸ hρ)
  obtain ⟨m1, m2⟩ :=
    marks_of_plane hA hc (hA.preimage (continuous_f a)) hc' (double_of_planarPair H) S
      (isOpen_of_unif H.disk) hUE (cycle_sub C) (cycle_inv C) (cycle_value C) M
  exact ⟨model_of_basin h0 hD, fun n _ => m1 n, fun n h1 _ => m2 n h1⟩

/--
**[Jas26a, Lemma 2.2]**, `w/(2κ) ≤ w_j ≤ κ w`, for the local widths `w_i = 1/h_i`. The upper bound
is `Height.lemma_2_2`. For the lower bound take `j ≥ 1` and the
pullback `F^j` from `K 0` to `K j`, of degree `2`: the annular cover of `F^{-j}(U) \ F^{-j}(𝒦)` at
`K 0` is `A_{h_j/2}` for the structure pulled back by `F^j`,
it is `A_{m'}` for the usual structure, the identity is the `κ`-quasiconformal map `χ'`, and the
inclusion in `U \ 𝒦` lifts to `J'`. These data
(`hχ`, `hJ`) are ACCEPTED covering theory, as in `Funnel.Pull`, which has only the pullbacks that
end at `K 0`.
-/
theorem lemma_2_2 {Q : ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop} (hQ : Funnel.QCFacts Q) {U' : Set ℂ}
    {h : ℕ → ℝ} {P χ J : ℕ → ℂ → ℂ} {κ : ℝ} {m : ℕ → ℝ} (A : Funnel.Funnels F U' U p K h P)
    (B : Funnel.Pull Q F U' p h P κ χ J m) (hκ : 1 ≤ κ) {j : ℕ} (hj : j < p)
    (hχ : 1 ≤ j → ∃ m' χ' J', Q κ (h j / 2) m' χ' ∧ Funnel.Hol J' m' (h 0)) :
    1 / h 0 / (2 * κ) ≤ 1 / h j ∧ 1 / h j ≤ κ * (1 / h 0) :=
  by
  have h0 := A.h_pos 0 A.p_pos
  have h1 := A.h_pos j hj
  have hκ0 : 0 < κ := by linarith
  constructor
  · rw [div_div, div_le_div_iff₀ (by positivity) h1]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · nlinarith
    · obtain ⟨m', χ', J', h2, h3⟩ := hχ hj0
      have h4 := (hQ.modulus _ _ _ _ hκ (by positivity) h2).1
      have h5 :=
        h4.trans (Height.le_of_hol ((by positivity : 0 < h j / 2 / κ).trans_le h4) h3)
      rw [div_div, div_le_iff₀ (by positivity)] at h5
      linarith
  · have h2 := Height.lemma_2_2 hQ A B hκ hj
    rw [div_le_iff₀ hκ0] at h2
    rw [mul_one_div, div_le_div_iff₀ h1 h0]; linarith

end Pair

/-! ## The definitions of the three files fit together -/

section Bridge
variable {c : ℂ} {φ : ℂ ≃ₜ ℂ} {p : ℕ} {κ ε : ℝ} {K : ℕ → Set ℂ}

/-- the two definitions of a primitive cycle -/
lemma cycle_of_primCyc (H : Pseudo.PlanarPair c φ p κ ε K) (hp : 2 ≤ p) :
    PrimitiveCycle (fun w => f c (φ w)) (ball 0 8) 0 p K :=
  by
  have C := H.cycle
  have h5 : ∀ i ≤ p, K i ⊆ ball 0 8 := fun i hi =>
    by
    rcases hi.eq_or_lt with h | h
    · rw [h, C.cyc]; exact (H.sub5 0 (by omega)).trans (ball_subset_ball (by norm_num))
    · exact (H.sub5 i h).trans (ball_subset_ball (by norm_num))
  refine
    ⟨hp, C.cyc, C.compact, C.conn, C.nondeg, C.full, fun i hi z hz => ⟨?_, h5 i hi.le hz⟩,
      C.disj, C.zero_mem, C.pre, C.inj, fun j _ hj => C.step j hj⟩
  exact h5 (i + 1) hi (by rw [← C.step i hi]; exact ⟨z, hz, rfl⟩)

/-- the two definitions of the dilatation up to time `N` -/
lemma dilLE_of_dilUpTo {F : ℂ → ℂ} {U : Set ℂ} (hU : F ⁻¹' U ⊆ U) {N : ℕ}
    (H : Pseudo.DilUpTo F (F ⁻¹' U) N κ) : DilLE F U N κ :=
  by
  intro n hn z hz
  have key : ∀ k ≤ n, F^[n - k] z ∈ U := by
    intro k
    induction k with
    | zero => exact fun _ => hz
    | succ k ih =>
      intro hk
      refine hU ?_
      rw [mem_preimage, ← Function.iterate_succ_apply' F,
        show (n - (k + 1)).succ = n - k by omega]
      exact ih (by omega)
  refine (H n hn z fun l hl => ?_).2
  rw [mem_preimage, ← Function.iterate_succ_apply' F]
  have := key (n - (l + 1)) (by omega)
  rwa [show n - (n - (l + 1)) = l.succ by omega] at this

/-- **`hMk` of `MLC/Pseudo.lean`**, for the concrete meaning `Height.MarkedPair c φ p κ K` of
"(a), (b): `K` is a primitive cycle of `F = f_c ∘ φ`, `F` is holomorphic near
it, marked up to time `8p`, with dilatation at most `κ`". The predicate has to mention the cycle
`K`, and `2 ≤ p` is needed. Hypothesis: `CollapseFact` (ACCEPTED). -/
theorem markedPair_of_planarPair (hCF : Pseudo.CollapseFact) (H : Pseudo.PlanarPair c φ p κ ε K)
    (hp : 2 ≤ p) : MarkedPair c φ p κ K := by
  have C := cycle_of_primCyc H hp
  have hol0 : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ φ z := H.holo.eventually_analyticAt.mono fun _ h =>
      h.differentiableAt
  have P := Height.planarPair H.c_lt H.fix H.smooth H.smooth' hol0 H.dom
  refine ⟨H.smooth, H.smooth', hol0, C, fun z hz => ?_, ?_, dilLE_of_dilUpTo (subset_closure.trans
      H.dom) H.dil⟩
  · obtain ⟨j, hj, hz⟩ := mem_iUnion₂.1 hz
    exact (H.cycle.holo j hj z hz).eventually_analyticAt.mono fun _ h => h.differentiableAt
  · obtain ⟨a, D, h, h', -, h0, hD, M⟩ := H.marked
    have far : ∃ ρ : ℝ, ∀ w, ρ ≤ ‖w‖ → φ w = w := by
      refine ⟨ε * diam (K 0) + 6, fun w hw => ?_⟩
      by_contra h1
      have h2 : ‖w‖ - 5 ≤ infDist w (K 0) := (le_infDist ⟨0, H.cycle.zero_mem⟩).2 fun y hy => by
        have h3 := mem_ball_zero_iff.1 (H.sub5 0 (by omega) hy)
        rw [dist_eq_norm]; linarith [norm_sub_norm_le w y]
      linarith [H.supp w h1]
    have M' := mark₁_plane hCF hD far M
    rw [un_eq_cyc, un_eq_cyc, cyc_basin h0 hD] at M'
    -- a round disk between `F⁻¹(D_8)` and `D_8`
    obtain ⟨w, hw, hmax⟩ := P.bdd.exists_isMaxOn ⟨0, subset_closure P.val⟩
        continuous_norm.continuousOn
    have S := stretch_ball (norm_nonneg w) (mem_ball_zero_iff.1 (P.sub hw))
    exact ⟨a, remark_2_4 hCF h0 hD P C S (fun z hz => mem_closedBall_zero_iff.2 (hmax
        (subset_closure hz))) M' _⟩

variable {Q : ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop}

/--
**[Jas26a, Proposition 6.1]** in the form used in Section 7, from Theorem 3.1. Hypotheses:
`QCFacts`, `CoverFact`, `CollapseFact` (ACCEPTED), `Theorem31` (NEW).
There is no hypothesis `Lemma63` or `hMk`. -/
theorem prop61 (hQ : Funnel.QCFacts Q) (hcov : Pseudo.CoverFact Q)
    (hCF : Pseudo.CollapseFact) (h31 : Height.Theorem31) :
    ∃ κs > 1, ∃ m₀ > 0, ∃ b > 0, ∃ Ds > 0, Pseudo.Prop61 κs m₀ b Ds :=
  by
  obtain ⟨κs, h1, m₀, h2, b, h3, Ds, h4, h61⟩ := Height.proposition_6_1 hQ h31
  refine ⟨κs, h1, m₀, h2, b, h3, Ds, h4, fun c φ p κ ε K H hp hκ hκs hε => ?_⟩
  obtain ⟨h, P, χ, J, m, F1, F2⟩ := hcov c φ p κ ε K H hp hκ
  exact
    h61 c φ p κ ε K h P χ J m
      ⟨H.c_lt, H.fix, H.dom, H.sub5, H.cycle.zero_mem, F1, F2, H.supp⟩
      (markedPair_of_planarPair hCF H hp) hκ hκs hε

/--
`Funnel.Lemma63` with the cycle `K` as an argument of the marking. This is the form that fits `hMk`.
-/
def Lemma63K (Q : ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop)
    (Marked : ℂ → (ℂ ≃ₜ ℂ) → ℕ → ℝ → (ℕ → Set ℂ) → Prop) : Prop :=
  ∃ ν > 0,
    ∀ c φ p κ ε K h P χ J m,
      Funnel.PolyPair Q c φ p κ ε K h P χ J m →
        Marked c φ p κ K → 2 ≤ p → 1 ≤ κ → κ ≤ 1.05 → ∀ i < p, ν ≤ h i

/--
**[Jas26a, Lemma 6.3]** for the concrete marking. Hypotheses: `QCFacts` (ACCEPTED), `Theorem31`
(NEW).
-/
theorem lemma63K (hQ : Funnel.QCFacts Q) (h31 : Height.Theorem31) : Lemma63K Q MarkedPair :=
  by
  obtain ⟨ν, hν, H⟩ := Height.lemma_6_3 hQ h31
  exact ⟨ν, hν, fun c φ p κ ε K h P χ J m h1 h2 _ => H c φ p κ ε K h P χ J m h1 h2⟩

/--
**[Jas26a, Lemma 6.3]** for the pairs of Section 7: one absolute `ν > 0` bounds the heights below.
-/
theorem lemma_6_3 (hQ : Funnel.QCFacts Q) (hCF : Pseudo.CollapseFact)
    (h31 : Height.Theorem31) :
    ∃ ν > 0,
      ∀ c φ p κ ε K h P χ J m,
        Pseudo.PlanarPair c φ p κ ε K →
          Funnel.PolyPair Q c φ p κ ε K h P χ J m →
            2 ≤ p → 1 ≤ κ → κ ≤ 1.05 → ∀ i < p, ν ≤ h i :=
  by
  obtain ⟨ν, hν, H⟩ := Height.lemma_6_3 hQ h31
  exact
    ⟨ν, hν, fun c φ p κ ε K h P χ J m h1 h2 hp =>
      H c φ p κ ε K h P χ J m h2 (markedPair_of_planarPair hCF h1 hp)⟩

open Pseudo in
/--
**[Jas26a, Proposition 7.4]** from Theorem 3.1. The constants `m₀, b, D*` are absolute: they come
before the sequence. Hypotheses: `QCFacts`, `CoverFact`,
`DiskChart`, `CollapseFact` (ACCEPTED), `Theorem31` (NEW), and the data of the proposition, as in
`Pseudo.proposition_7_4`.
-/
theorem proposition_7_4 (hQ : Funnel.QCFacts Q) (hcov : CoverFact Q) (hDC : DiskChart)
    (hCF : CollapseFact) (h31 : Height.Theorem31) :
    ∃ m₀ > 0,
      ∃ b > 0,
        ∃ Ds > 0,
          ∀ {p : ℕ → ℕ},
            (∀ j, 2 ≤ p j) →
              ∀ {a c : ℕ → ℂ},
                (∀ j, ∃ D, Basin (a j) (p j) D) →
                  (∀ j, ‖c j‖ < 4) →
                    ∀ {E Vj : ℕ → Set ℂ},
                      (∀ j, Adm (c j) (p j) (E j) (Vj j)) →
                        (∀ j, ClassIn (c j) (p j) (Vj j) (a j)) →
                          (∀ j, Thurston.z (c j) (p j) ≠ 0) →
                            ∀ {g : ℂ → ℂ} {U' U K N : Set ℂ},
                              QuadLike g U' U K →
                                g 0 = 1 →
                                  IsOpen N →
                                    K ⊆ N →
                                      TendstoUniformlyOn
                                          (fun j ζ =>
                                            (f (c j))^[p j] (Thurston.z (c j) (p j) * ζ) /
                                              Thurston.z (c j) (p j))
                                          g atTop N →
                                        (∀ j, ∀ ζ ∈ N, Thurston.z (c j) (p j) * ζ ∈ E j) →
                                          ∀ᶠ j in atTop,
                                            ∃ V V',
                                              Funnel.Recovered (c j) (p j)
                                                  ((fun ζ => Thurston.z (c j) (p j) * ζ) ''
                                                    K)
                                                  m₀ b Ds V V' ∧
                                                Adm (c j) (p j) V' V ∧
                                                  SameClass (c j) (p j) V (Vj j) ∧
                                                    ClassIn (c j) (p j) V (a j) :=
  by
  obtain ⟨κs, h1, m₀, h2, b, h3, Ds, h4, h61⟩ := prop61 hQ hcov hCF h31
  exact
    ⟨m₀, h2, b, h3, Ds, h4,
      fun hp _ _ hbas hc4 _ _ hA hcl hz _ _ _ _ _ H hg1 hN hKN hconv hNE =>
      Pseudo.proposition_7_4 hDC hCF h1 h3 h61 hp hbas hc4 hA hcl hz H hg1 hN hKN hconv hNE⟩

end Bridge

/-! ## Lemma 2.6: the marking of the iterated coverings -/

section Lemma26

/-- Homotopies lift through a double cover, away from the critical value. -/
lemma lift_htp {F : ℂ → ℂ} {x₀ : ℂ} (B : Double F x₀) {X : Set ℂ} {Γ : ℝ × ℂ → ℂ}
    (hΓ : ContinuousOn Γ (Icc 0 1 ×ˢ X)) (h0 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ X, Γ q ≠ F x₀)
    {L₀ : ℂ → ℂ} (hL : ContinuousOn L₀ X) (hL0 : ∀ x ∈ X, F (L₀ x) = Γ (0, x)) :
    ∃ L : ℝ × ℂ → ℂ,
      ContinuousOn L (Icc 0 1 ×ˢ X) ∧
        (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ X, F (L q) = Γ q) ∧ ∀ x ∈ X, L (0, x) = L₀ x :=
  by
  set Y : Set ℂ := {F x₀}ᶜ
  have cov : IsCoveringMap (Y.restrictPreimage F) := B.cov.isCoveringMap_restrictPreimage
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  let H : C(I × X, Y) :=
    ⟨fun q => ⟨Γ (q.1.val, q.2.val), h0 _ ⟨q.1.property, q.2.property⟩⟩,
      Continuous.subtype_mk (hΓ.comp_continuous (by fun_prop) fun q => ⟨q.1.property,
          q.2.property⟩) _⟩
  have hlY : ∀ x : X, L₀ x.val ∈ F ⁻¹' Y := fun x => by
    rw [mem_preimage, hL0 _ x.property]
    exact h0 _ ⟨z0, x.property⟩
  let l : C(X, F ⁻¹' Y) :=
    ⟨fun x => ⟨L₀ x.val, hlY x⟩,
      Continuous.subtype_mk (hL.comp_continuous continuous_subtypeVal fun x => x.property) hlY⟩
  have H0 : ∀ a, H (0, a) = Y.restrictPreimage F (l a) := fun a =>
    Subtype.ext (hL0 _ a.property).symm
  set M := cov.liftHomotopy H l H0
  have M1 := cov.liftHomotopy_lifts H l H0
  have M2 := cov.liftHomotopy_zero H l H0
  classical
  let L : ℝ × ℂ → ℂ := fun q =>
    if h : q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ X then (M (⟨q.1, h.1⟩, ⟨q.2, h.2⟩)).val else 0
  have e : ∀ q (h : q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ X), L q = (M (⟨q.1, h.1⟩, ⟨q.2, h.2⟩)).val :=
    fun q h => dite_eq_left h
  refine ⟨L, ?_, fun q hq => ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have :
      Continuous fun q : (Icc (0 : ℝ) 1 ×ˢ X : Set (ℝ × ℂ)) =>
        (M (⟨q.val.1, q.property.1⟩, ⟨q.val.2, q.property.2⟩)).val :=
      by fun_prop
    convert this with q
    exact e _ q.property
  · rw [e q hq]; exact congrArg Subtype.val (congrFun M1 (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩))
  · rw [e (0, x) ⟨z0, hx⟩]; exact congrArg Subtype.val (M2 ⟨x, hx⟩)

/-- Two lifts of a path that agree at one time agree. -/
lemma lift_unique {F : ℂ → ℂ} {x₀ : ℂ} (B : Double F x₀) {γ γ' : ℝ → ℂ}
    (h : ContinuousOn γ (Icc 0 1)) (h' : ContinuousOn γ' (Icc 0 1))
    (he : ∀ t ∈ Icc (0 : ℝ) 1, F (γ t) = F (γ' t))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, F (γ t) ≠ F x₀) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (e : γ s = γ' s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t = γ' t :=
  by
  have cov := (B.cov.isCoveringMap_restrictPreimage)
  let g : I → F ⁻¹' {F x₀}ᶜ := fun t => ⟨γ t, h0 t t.property⟩
  let g' : I → F ⁻¹' {F x₀}ᶜ := fun t =>
    ⟨γ' t, by rw [mem_preimage, ← he t t.property]; exact h0 t t.property⟩
  have h1 :=
    cov.eq_of_comp_eq (g₁ := g) (g₂ := g')
      ((h.comp_continuous continuous_subtypeVal fun t => t.property).subtype_mk _)
      ((h'.comp_continuous continuous_subtypeVal fun t => t.property).subtype_mk _)
      (funext fun t => Subtype.ext (he t t.property)) ⟨s, hs⟩ (Subtype.ext e)
  exact congrArg Subtype.val (congrFun h1 ⟨t, ht⟩)

/--
"It is a homeomorphism, since path lifting carries the two points of each fiber of `P` to the two
points of the corresponding fiber of `f`." `g : A → B'` is a homeomorphism,
and `L` lifts a homotopy that ends with `g ∘ P`. -/
lemma lift_homeo {F P : ℂ → ℂ} {x₀ : ℂ} (B : Double F x₀) (hP : IsProperMap P)
    {A B' : Set ℂ} (hA : IsOpen A) (h2 : ∀ w ∈ A, (P ⁻¹' { w }).ncard = 2) {g : ℂ → ℂ}
    (hg : HomeoOn g A B') {Γ L : ℝ × ℂ → ℂ}
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ A, Γ (s, w) ≠ F x₀) (h1 : ∀ w ∈ A, Γ (1, w) = g w)
    (hB' : F x₀ ∉ B') (hL : ContinuousOn L (Icc 0 1 ×ˢ (P ⁻¹' A)))
    (hL' : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (P ⁻¹' A), F (L q) = Γ (q.1, P q.2))
    (hi : InjOn (fun x => L (0, x)) (P ⁻¹' A)) :
    HomeoOn (fun x => L (1, x)) (P ⁻¹' A) (F ⁻¹' B') :=
  by
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨g1, g2, k, k1, k2, k3, k4⟩ := hg
  have end1 : ∀ x ∈ P ⁻¹' A, F (L (1, x)) = g (P x) := fun x hx => by
    rw [hL' (1, x) ⟨I1, hx⟩, h1 _ hx]
  have maps : MapsTo (fun x => L (1, x)) (P ⁻¹' A) (F ⁻¹' B') := fun x hx => by
    rw [mem_preimage, end1 x hx]; exact g2 hx
  have inj : InjOn (fun x => L (1, x)) (P ⁻¹' A) := fun x hx y hy e =>
    by
    have e1 : P x = P y := by
      have := congrArg F e
      simp only [end1 x hx, end1 y hy] at this
      rw [← k3 hx, ← k3 hy, this]
    have hpath : ∀ x ∈ P ⁻¹' A, ContinuousOn (fun s : ℝ => L (s, x)) (Icc 0 1) :=
      fun x hx => hL.comp (by fun_prop) fun s hs => ⟨hs, hx⟩
    exact
      hi hx hy
        (lift_unique B (hpath x hx) (hpath y hy)
          (fun t ht => by rw [hL' (t, x) ⟨ht, hx⟩, hL' (t, y) ⟨ht, hy⟩, e1])
          (fun t ht => by rw [hL' (t, x) ⟨ht, hx⟩]; exact h0 t ht _ hx) I1 e I0)
  have surj : ∀ w ∈ F ⁻¹' B', ∃ x ∈ P ⁻¹' A, L (1, x) = w := fun w hw =>
    by
    have hv := k2 hw
    have hw0 : F w ≠ F x₀ := fun h => hB' (h ▸ hw)
    have hs : P ⁻¹' {k (F w)} ⊆ P ⁻¹' A := fun x hx => by
      rw [mem_preimage, show P x = _ from hx]; exact hv
    have h3 : (fun x => L (1, x)) '' (P ⁻¹' {k (F w)}) ⊆ F ⁻¹' {F w} :=
      by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_preimage, end1 x (hs hx), show P x = _ from hx, k4 hw]; rfl
    have h4 :=
      eq_of_subset_of_ncard_le h3 (by rw [(inj.mono hs).ncard_image, B.two _ hw0, h2 _ hv])
        (finite_of_ncard_ne_zero (by rw [B.two _ hw0]; norm_num))
    obtain ⟨x, hx, hxw⟩ := h4.symm.subset (show w ∈ F ⁻¹' {F w} from rfl)
    exact ⟨x, hs hx, hxw⟩
  choose! i i1 i2 using surj
  have cont1 : ContinuousOn (fun x => L (1, x)) (P ⁻¹' A) :=
    hL.comp (by fun_prop) fun x hx => ⟨I1, hx⟩
  have hPi : ∀ w ∈ F ⁻¹' B', P (i w) = k (F w) := fun w hw => by
    rw [← k3 (i1 w hw), ← end1 _ (i1 w hw), i2 w hw]
  refine
    ⟨cont1, maps, i, fun w hw => ?_, fun w hw => i1 w hw, fun x hx =>
      inj (i1 _ (maps hx)) hx (i2 _ (maps hx)), fun w hw => i2 w hw⟩
      -- continuity of the inverse, from compactness of the fibers of `P`
  have hPc := hP.continuous
  have tP : Tendsto (fun v => P (i v)) (𝓝[F ⁻¹' B'] w) (𝓝 (k (F w))) :=
    by
    have h3 : ContinuousOn (fun v => k (F v)) (F ⁻¹' B') :=
      k1.comp B.proper.continuous.continuousOn fun _ h => h
    exact
      (h3 w hw).congr'
        (by filter_upwards [self_mem_nhdsWithin] with v hv using (hPi v hv).symm)
  refine
    (hP.isCompact_preimage (isCompact_closedBall (k (F w)) 1)).le_nhds_of_unique_clusterPt
      (l := map i (𝓝[F ⁻¹' B'] w)) (tP.eventually (closedBall_mem_nhds _ one_pos))
      fun y _ hy => ?_
  have hy1 : P y = k (F w) :=
    by
    have h3 : ClusterPt (P y) (map P (map i (𝓝[F ⁻¹' B'] w))) :=
      hy.map hPc.continuousAt tendsto_map
    have : (𝓝 (P y) ⊓ 𝓝 (k (F w))).NeBot := h3.neBot.mono (inf_le_inf_left _ tP)
    exact eq_of_nhds_neBot this
  have hyA : y ∈ P ⁻¹' A := by rw [mem_preimage, hy1]; exact k2 hw
  have hy2 : L (1, y) = w :=
    by
    have h3 : ContinuousAt (fun x => L (1, x)) y :=
      cont1.continuousAt ((hA.preimage hPc).mem_nhds hyA)
    have h4 := hy.map h3 tendsto_map
    have h5 : Tendsto (fun x => L (1, x)) (map i (𝓝[F ⁻¹' B'] w)) (𝓝 w) :=
      by
      rw [tendsto_map'_iff]
      exact
        (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
          (by filter_upwards [self_mem_nhdsWithin] with v hv using (i2 v hv).symm)
    have : (𝓝 (L (1, y)) ⊓ 𝓝 w).NeBot := h4.neBot.mono (inf_le_inf_left _ h5)
    exact eq_of_nhds_neBot this
  exact inj hyA (i1 w hw) (hy2.trans (i2 w hw).symm)

lemma f_two (a : ℂ) {w : ℂ} (hw : w ≠ a) : (f a ⁻¹' { w }).ncard = 2 :=
  by
  obtain ⟨s, hs⟩ := IsSquare.exists_sq (w - a) (IsAlgClosed.isSquare (w - a))
  have hs0 : s ≠ 0 := fun h => hw (by
    rw [h, sq, zero_mul] at hs
    exact sub_eq_zero.mp hs)
  have : f a ⁻¹' { w } = {s, -s} := by
    ext z
    rw [mem_preimage, mem_singleton_iff, mem_insert_iff, mem_singleton_iff, ←
      sq_eq_sq_iff_eq_or_eq_neg, ← hs, f, eq_sub_iff_add_eq]
  rw [this, ncard_pair fun h => hs0 (self_eq_neg.1 h)]

/--
The induction step for Lemma 2.6: `r` is the row `h_{n,0}, …, h_{n,n}`, and `r'` the row
`h_{n+1,0}, …, h_{n+1,n+1}`. Here `X t = ℂ \ P^{-t}(D)`, `V t = Uₙ \ F^{-t}(𝒦)`,
`q₀ = h_{n+1,0}` and `q₁ = h_{n+1,1}`. -/
lemma row_step {F P : ℂ → ℂ} {x₀ : ℂ} (B : Double F x₀) (hP : IsProperMap P) {D V W : Set ℂ}
    (hD : IsClosed D) (hDP : D ⊆ P ⁻¹' D) {𝒦 : Set ℂ} (hinv : 𝒦 ⊆ F ⁻¹' 𝒦) (hcv : F x₀ ∈ 𝒦)
    (h2 : ∀ w ∉ D, (P ⁻¹' { w }).ncard = 2) (hW : W = F ⁻¹' V) {n : ℕ} {r : ℕ → ℂ → ℂ}
    (hr : ∀ t ≤ n, HomeoOn (r t) (P^[t] ⁻¹' D)ᶜ (V \ F^[t] ⁻¹' 𝒦))
    (hr' : ∀ t < n, Pseudo.Htp (P^[t + 1] ⁻¹' D)ᶜ (V \ F^[t] ⁻¹' 𝒦) (r t) (r (t + 1)))
    {q₀ q₁ : ℂ → ℂ} (hq₀ : HomeoOn q₀ Dᶜ (W \ 𝒦))
    (hq₁ : HomeoOn q₁ (P ⁻¹' D)ᶜ (W \ F ⁻¹' 𝒦))
    (hq : ∀ x ∈ (P ⁻¹' D)ᶜ, F (q₁ x) = r 0 (P x))
    (hqq : Pseudo.Htp (P ⁻¹' D)ᶜ (W \ 𝒦) q₀ q₁) :
    ∃ r' : ℕ → ℂ → ℂ,
      r' 0 = q₀ ∧
        (∀ t ≤ n + 1, HomeoOn (r' t) (P^[t] ⁻¹' D)ᶜ (W \ F^[t] ⁻¹' 𝒦)) ∧
          (∀ t < n + 1,
              Pseudo.Htp (P^[t + 1] ⁻¹' D)ᶜ (W \ F^[t] ⁻¹' 𝒦) (r' t) (r' (t + 1))) ∧
            ∀ t ≤ n, ∀ x ∈ (P^[t + 1] ⁻¹' D)ᶜ, F (r' (t + 1) x) = r t (P x) :=
  by
  have hit : ∀ t, 𝒦 ⊆ F^[t] ⁻¹' 𝒦 := fun t => by
    induction t with
    | zero => exact fun z hz => hz
    | succ t ih =>
      exact fun z hz => by
        rw [mem_preimage, Function.iterate_succ_apply]
        exact ih (hinv hz)
  have hitD : ∀ t, D ⊆ P^[t] ⁻¹' D := fun t => by
    induction t with
    | zero => exact fun z hz => hz
    | succ t ih =>
      exact fun z hz => by rw [mem_preimage, Function.iterate_succ_apply]; exact ih (hDP hz)
  have hX : ∀ t, IsOpen (P^[t] ⁻¹' D)ᶜ := fun t =>
    (hD.preimage (hP.continuous.iterate t)).isOpen_compl
  have hXs : ∀ t, (P^[t + 1] ⁻¹' D)ᶜ ⊆ (P^[t] ⁻¹' D)ᶜ := fun t x hx h =>
    hx (by rw [mem_preimage, Function.iterate_succ_apply']; exact hDP h)
  let Good : ℕ → (ℂ → ℂ) → Prop := fun t q =>
    HomeoOn q (P^[t + 1] ⁻¹' D)ᶜ (W \ F^[t + 1] ⁻¹' 𝒦) ∧
      ∀ x ∈ (P^[t + 1] ⁻¹' D)ᶜ, F (q x) = r t (P x)
  have step :
    ∀ t q,
      ∃ q',
        t < n →
          Good t q →
            Good (t + 1) q' ∧
              Pseudo.Htp (P^[t + 1 + 1] ⁻¹' D)ᶜ (W \ F^[t + 1] ⁻¹' 𝒦) q q' :=
    by
    intro t q
    by_cases h : t < n ∧ Good t q
    swap
    · exact ⟨q, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    obtain ⟨ht, hg1, hg2⟩ := h
    obtain ⟨Γ, c1, c2, c3, c4⟩ := hr' t ht
    have hv : ∀ v ∈ V \ F^[t] ⁻¹' 𝒦, v ≠ F x₀ := fun v hv h => hv.2 (hit t (h ▸ hcv))
    have hPm : ∀ x ∈ (P^[t + 1 + 1] ⁻¹' D)ᶜ, P x ∈ (P^[t + 1] ⁻¹' D)ᶜ := fun x hx => hx
    obtain ⟨L, l1, l2, l3⟩ :=
      lift_htp B (X := (P^[t + 1 + 1] ⁻¹' D)ᶜ) (Γ := fun q => Γ (q.1, P q.2)) (L₀ := q)
        (c1.comp (continuous_fst.prodMk (hP.continuous.comp continuous_snd)).continuousOn
          fun q hq => ⟨hq.1, hPm _ hq.2⟩)
        (fun q hq => hv _ (c4 ⟨hq.1, hPm _ hq.2⟩)) (hg1.1.mono (hXs _))
        (fun x hx => by rw [hg2 x (hXs _ hx)]; exact (c2 _ (hPm x hx)).symm)
    have hom :=
      lift_homeo B hP (hX (t + 1)) (fun w hw => h2 w fun h => hw (hitD _ h)) (hr (t + 1) ht)
        (Γ := Γ) (L := L) (fun s hs w hw => hv _ (c4 ⟨hs, hw⟩)) c3
        (fun h => h.2 (hit _ hcv)) l1 l2
        (fun x hx y hy e =>
          homeoOn_injOn hg1 (hXs _ hx) (hXs _ hy)
            (by simpa only [l3 x hx, l3 y hy] using e))
    refine
      ⟨fun x => L (1, x), fun _ _ =>
        ⟨⟨?_, fun x hx => ?_⟩, L, l1, l3, fun _ _ => rfl, fun q hq => ?_⟩⟩
    · rw [hW]; exact hom
    · rw [l2 (1, x) ⟨by simp, hx⟩]; exact c3 _ (hPm x hx)
    · have h3 := c4 (show (q.1, P q.2) ∈ _ from ⟨hq.1, hPm _ hq.2⟩)
      rw [← l2 q hq] at h3
      rw [hW]; exact ⟨h3.1, h3.2⟩
  choose st hst using step
  let s : ℕ → ℂ → ℂ := fun t => Nat.rec q₁ (fun t q => st t q) t
  have hs : ∀ t ≤ n, Good t (s t) := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨hq₁, hq⟩
    | succ t ih => exact fun ht => (hst t (s t) ht (ih (by omega))).1
  refine
    ⟨fun t => Nat.casesOn t q₀ s, rfl, fun t ht => ?_, fun t ht => ?_, fun t ht =>
      (hs t ht).2⟩
  · cases t with
    | zero => exact hq₀
    | succ t => exact (hs t (by omega)).1
  · cases t with
    | zero => exact hqq
    | succ t => exact (hst t (s t) (by omega) (hs t (by omega))).2

/-- The union of the closed immediate basins is forward invariant and contains `0`. -/
lemma basin_inv {a : ℂ} {p : ℕ} (hp : 0 < p) (H : Model a p) :
    cyc p (basin a p) ⊆ f a ⁻¹' cyc p (basin a p) ∧ (0 : ℂ) ∈ cyc p (basin a p) :=
  by
  have hfc := continuous_f a
  have h0 :
    ∀ i, (f a)^[i] 0 ∈ {z | Tendsto (fun n => (f a)^[p * n] z) atTop (𝓝 ((f a)^[i] 0))} :=
    fun i =>
    by
    have : ∀ n, (f a)^[p * n] ((f a)^[i] 0) = (f a)^[i] 0 := fun n => by
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply,
        Function.iterate_mul, Function.iterate_fixed H.per]
    simp only [mem_ofPred_eq, this]; exact tendsto_const_nhds
  have hstep : ∀ j, MapsTo (f a) (basin a p j) (basin a p (j + 1)) :=
    by
    intro j
    refine MapsTo.closure ?_ hfc
    have h1 :=
      (isPreconnected_connectedComponentIn (x := (f a)^[j] 0) (F :=
            {z | Tendsto (fun n => (f a)^[p * n] z) atTop (𝓝 ((f a)^[j] 0))})).image
        (f a) hfc.continuousOn
    refine
      mapsTo_iff_image_subset.2
        (h1.subset_connectedComponentIn
          ⟨_, mem_connectedComponentIn (h0 j), (Function.iterate_succ_apply' _ _ _).symm⟩
          ?_)
    rintro _ ⟨z, hz, rfl⟩
    have h2 : Tendsto (fun n => (f a)^[p * n] z) atTop (𝓝 ((f a)^[j] 0)) :=
      connectedComponentIn_subset _ _ hz
    have h3 := (hfc.tendsto _).comp h2
    simp only [mem_ofPred_eq, Function.iterate_succ_apply']
    refine h3.congr fun n => ?_
    exact
      (Function.iterate_succ_apply' (f a) (p * n) z).symm.trans
        (Function.iterate_succ_apply (f a) (p * n) z)
  refine
    ⟨fun z hz => ?_,
      mem_iUnion₂.2 ⟨0, hp, subset_closure (mem_connectedComponentIn (h0 0))⟩⟩
  obtain ⟨j, hj, hz⟩ := mem_iUnion₂.1 hz
  have h1 := hstep j hz
  rcases (Nat.succ_le_of_lt hj : j + 1 ≤ p).eq_or_lt with h2 | h2
  · refine mem_iUnion₂.2 ⟨0, hp, ?_⟩
    rw [show j + 1 = p from h2] at h1
    have : basin a p p = basin a p 0 := by
      simp only [basin, H.per, Function.iterate_zero, id]
    rwa [this] at h1
  · exact mem_iUnion₂.2 ⟨_, h2, h1⟩

variable {F : ℂ → ℂ} {U : Set ℂ} {x₀ : ℂ} {p : ℕ} {K : ℕ → Set ℂ} {a : ℂ}

/-- The inverse of `Φₙ`, off the cycle. -/
lemma homeo_inv {Φ : ℂ → ℂ} {V U 𝒦 : Set ℂ} (h : HomeoOn Φ V U) (hV : 𝒦 ⊆ V)
    (hΦ : Φ '' 𝒦 = 𝒦) :
    ∃ g, HomeoOn g (U \ 𝒦) (V \ 𝒦) ∧ (∀ w ∈ U, Φ (g w) = w) ∧ ∀ z ∈ V, g (Φ z) = z :=
  by
  obtain ⟨h1, h2, g, g1, g2, g3, g4⟩ := h
  refine
    ⟨g,
      ⟨g1.mono sdiff_subset, fun w hw => ⟨g2 hw.1, fun h => hw.2 ?_⟩, Φ,
        h1.mono sdiff_subset, fun z hz => ⟨h2 hz.1, fun h => hz.2 ?_⟩, fun w hw => g4 hw.1,
        fun z hz => g3 hz.1⟩,
      fun w hw => g4 hw, fun z hz => g3 hz⟩
  · rw [← g4 hw.1, ← hΦ]; exact mem_image_of_mem Φ h
  · rw [← hΦ] at h
    obtain ⟨z', hz', e⟩ := h
    rw [← g3 hz.1, ← e, g3 (hV hz')]; exact hz'

/--
**[Jas26a, Lemma 2.6]** for a planar pair marked up to time `N`. `h, h'` are the homeomorphisms of
the first conclusion of Theorem 2.5 for `F : F⁻¹(U) → U`, and `Φ n`
those of the second, with `Φ 0 = id`. For `0 ≤ t ≤ n ≤ N` there are homeomorphisms `h_{n,t} : ℂ \
P^{-t}(D) → Uₙ \ F^{-t}(𝒦)` with `h_{n,0} = Φₙ⁻¹ ∘ h`,
`F^t ∘ h_{n,t} = h_{n-t,0} ∘ P^t`, and `h_{n,t} ≃ h_{n,0}` in `Uₙ \ 𝒦`. -/
theorem lemma_2_6 (H : Height.PlanarPair F U x₀) (C : PrimitiveCycle F U x₀ p K)
    (Mo : Model a p) {N : ℕ} {h h' : ℂ → ℂ}
    (e1 : HomeoOn h (cyc p (basin a p))ᶜ (U \ cyc p K))
    (e2 : HomeoOn h' (f a ⁻¹' cyc p (basin a p))ᶜ (F ⁻¹' U \ F ⁻¹' cyc p K))
    (e3 : ∀ z ∈ (f a ⁻¹' cyc p (basin a p))ᶜ, F (h' z) = h (f a z))
    (e4 : ∃ T, Htpy T h' h (f a ⁻¹' cyc p (basin a p))ᶜ (U \ cyc p K)) {Φ : ℕ → ℂ → ℂ}
    (hΦ0 : Φ 0 = id)
    (hΦ :
      ∀ n,
        1 ≤ n →
          n ≤ N →
            HomeoOn (Φ n) (F^[n] ⁻¹' U) U ∧
              Φ n '' cyc p K = cyc p K ∧
                ∃ T, Htpy T id (Φ n) (F^[n] ⁻¹' U \ cyc p K) (U \ cyc p K)) :
    ∃ hh : ℕ → ℕ → ℂ → ℂ,
      ∀ n ≤ N,
        (∀ x ∈ (cyc p (basin a p))ᶜ, Φ n (hh n 0 x) = h x) ∧
          ∀ t ≤ n,
            HomeoOn (hh n t) ((f a)^[t] ⁻¹' cyc p (basin a p))ᶜ
                (F^[n] ⁻¹' U \ F^[t] ⁻¹' cyc p K) ∧
              (∀ x ∈ ((f a)^[t] ⁻¹' cyc p (basin a p))ᶜ,
                  F^[t] (hh n t x) = hh (n - t) 0 ((f a)^[t] x)) ∧
                ∃ T,
                  Htpy T (hh n t) (hh n 0) ((f a)^[t] ⁻¹' cyc p (basin a p))ᶜ
                    (F^[n] ⁻¹' U \ cyc p K) :=
  by
  have hp0 : 0 < p := by have := C.two_le; omega
  obtain ⟨hDP, h0D⟩ := basin_inv hp0 Mo
  have hDc : IsClosed (cyc p (basin a p)) :=
    (finite_Iio p).isClosed_biUnion fun _ _ => isClosed_closure
  set D := cyc p (basin a p) with hD
  set 𝒦 := cyc p K with h𝒦
  set P := f a with hP
  have B := double_of_planarPair H
  have hPp : IsProperMap P := Height.isProperMap_f a
  have hinv : 𝒦 ⊆ F ⁻¹' 𝒦 := cycle_inv C
  have hcv : F x₀ ∈ 𝒦 := cycle_value C
  have h2 : ∀ w ∉ D, (P ⁻¹' { w }).ncard = 2 := fun w hw =>
    f_two a fun h =>
      hw
        (by
          have h3 : P 0 ∈ D := hDP h0D
          rwa [show P 0 = a by simp [hP, f], ← h] at h3)
  have hU1 : F ⁻¹' U ⊆ U := subset_closure.trans H.sub
  have hKU : ∀ n, 𝒦 ⊆ F^[n] ⁻¹' U := fun n z hz => cycle_sub C (cycle_inv_iter C n hz)
  have hX1 : (P ⁻¹' D)ᶜ ⊆ Dᶜ := compl_subset_compl.2 hDP
  have e4' := htp_of_htpy e4.choose_spec
  let Row : ℕ → (ℕ → ℂ → ℂ) → Prop := fun n r =>
    (∀ t ≤ n, HomeoOn (r t) (P^[t] ⁻¹' D)ᶜ (F^[n] ⁻¹' U \ F^[t] ⁻¹' 𝒦)) ∧
      (∀ t < n,
          Pseudo.Htp (P^[t + 1] ⁻¹' D)ᶜ (F^[n] ⁻¹' U \ F^[t] ⁻¹' 𝒦) (r t) (r (t + 1))) ∧
        (∀ x ∈ Dᶜ, Φ n (r 0 x) = h x) ∧ Pseudo.Htp Dᶜ (U \ 𝒦) h (r 0)
  have step :
    ∀ n r,
      ∃ r',
        n < N →
          Row n r →
            Row (n + 1) r' ∧
              ∀ t ≤ n, ∀ x ∈ (P^[t + 1] ⁻¹' D)ᶜ, F (r' (t + 1) x) = r t (P x) :=
    by
    intro n r
    by_cases hn : n < N ∧ Row n r
    swap
    · exact ⟨r, fun a b => absurd ⟨a, b⟩ hn⟩
    obtain ⟨hn, r1, r2, r3, Γ, c1, c2, c3, c4⟩ := hn
    obtain ⟨f1, f2, T, hT⟩ := hΦ (n + 1) (by omega) hn
    obtain ⟨g, g1, g2, g3⟩ := homeo_inv f1 (hKU (n + 1)) f2
    have hT' := htp_of_htpy hT
    have hv : ∀ v ∈ U \ 𝒦, v ≠ F x₀ := fun v hv h =>
      hv.2
        (h ▸ hcv)
          -- the first lift
    obtain ⟨L, l1, l2, l3⟩ :=
      lift_htp B (X := (P ⁻¹' D)ᶜ) (Γ := fun q => Γ (q.1, P q.2)) (L₀ := h')
        (c1.comp (continuous_fst.prodMk (hPp.continuous.comp continuous_snd)).continuousOn
          fun q hq => ⟨hq.1, hq.2⟩)
        (fun q hq => hv _ (c4 ⟨hq.1, hq.2⟩)) e2.1
        (fun x hx => by rw [e3 x hx]; exact (c2 _ hx).symm)
    have hq₁ : HomeoOn (fun x => L (1, x)) (P ⁻¹' D)ᶜ (F ⁻¹' (F^[n] ⁻¹' U \ 𝒦)) :=
      lift_homeo B hPp hDc.isOpen_compl h2 (r1 0 (by omega)) (Γ := Γ) (L := L)
        (fun s hs w hw => hv _ (c4 ⟨hs, hw⟩)) c3 (fun h => h.2 hcv) l1 l2
        (fun x hx y hy e =>
          homeoOn_injOn e2 hx hy (by simpa only [l3 x hx, l3 y hy] using e))
    have hq₀ : HomeoOn (fun x => g (h x)) Dᶜ (F^[n + 1] ⁻¹' U \ 𝒦) := homeoOn_trans e1 g1
    have m₁ : MapsTo (fun x => L (1, x)) (P ⁻¹' D)ᶜ (F^[n + 1] ⁻¹' U \ 𝒦) := fun x hx =>
      by
      have h3 := hq₁.2.1 hx
      exact ⟨h3.1, fun h => h3.2 (hinv h)⟩
    have b1 : Pseudo.Htp (P ⁻¹' D)ᶜ (U \ 𝒦) h' (fun x => L (1, x)) :=
      by
      refine ⟨L, l1, l3, fun _ _ => rfl, fun q hq => ?_⟩
      have h3 : F (L q) ∈ U \ 𝒦 := by rw [l2 q hq]; exact c4 ⟨hq.1, hq.2⟩
      exact ⟨hU1 h3.1, fun h => h3.2 (hinv h)⟩
    have b3 :
      Pseudo.Htp (P ⁻¹' D)ᶜ (U \ 𝒦) (fun x => L (1, x)) (fun x => Φ (n + 1) (L (1, x))) :=
      hT'.comp_right hq₁.1 m₁
    have hqq :
      Pseudo.Htp (P ⁻¹' D)ᶜ (F^[n + 1] ⁻¹' U \ 𝒦) (fun x => g (h x)) (fun x => L (1, x)) :=
      (((e4'.symm.trans b1).trans b3).comp_left g1.1 g1.2.1).congr (fun _ _ => rfl)
        fun x hx => (g3 _ (m₁ hx).1).symm
    obtain ⟨r', k0, k1, k2, k3⟩ :=
      row_step B hPp hDc hDP hinv hcv h2 (V := F^[n] ⁻¹' U) (W := F^[n + 1] ⁻¹' U) rfl r1 r2
        hq₀ hq₁ (fun x hx => by rw [l2 (1, x) ⟨by simp, hx⟩]; exact c3 _ hx) hqq
    refine ⟨r', fun _ _ => ⟨⟨k1, k2, fun x hx => ?_, ?_⟩, k3⟩⟩
    · rw [k0]; exact g2 _ (e1.2.1 hx).1
    · rw [k0]
      exact
        ((hT'.comp_right hq₀.1 hq₀.2.1).symm).congr (fun x hx => (g2 _ (e1.2.1 hx).1).symm)
          fun _ _ => rfl
  choose st hst using step
  let R : ℕ → ℕ → ℂ → ℂ := fun n => Nat.rec (fun _ => h) (fun n r => st n r) n
  have hR : ∀ n ≤ N, Row n (R n) := by
    intro n
    induction n with
    |
      zero =>
      refine fun _ =>
        ⟨fun t ht => ?_, fun t ht => absurd ht (by omega), fun x _ => by rw [hΦ0]; rfl,
          Pseudo.Htp.refl e1.1 e1.2.1⟩
      obtain rfl : t = 0 := by omega
      exact e1
    | succ n ih => exact fun hn => (hst n (R n) hn (ih (by omega))).1
  have hR' :
    ∀ n < N, ∀ t ≤ n, ∀ x ∈ (P^[t + 1] ⁻¹' D)ᶜ, F (R (n + 1) (t + 1) x) = R n t (P x) :=
    fun n hn => (hst n (R n) hn (hR n hn.le)).2
  have hit : ∀ t, 𝒦 ⊆ F^[t] ⁻¹' 𝒦 := cycle_inv_iter C
  refine
    ⟨R, fun n hn => ⟨(hR n hn).2.2.1, fun t ht => ⟨(hR n hn).1 t ht, ?_, htpy_of_htp ?_⟩⟩⟩
  · clear hst
    induction t generalizing n with
    | zero => exact fun x _ => rfl
    | succ t ih =>
      intro x hx
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Function.iterate_succ_apply, hR' m (by omega) t (by omega) x hx,
        ih m (by omega) (by omega) (P x) hx, Function.iterate_succ_apply,
        show m + 1 - (t + 1) = m - t by omega]
  · induction t with
    | zero =>
      exact Pseudo.Htp.refl ((hR n hn).1 0 (by omega)).1 ((hR n hn).1 0 (by omega)).2.1
    | succ t
      ih =>
      have hs : (P^[t + 1] ⁻¹' D)ᶜ ⊆ (P^[t] ⁻¹' D)ᶜ := fun x hx h =>
        hx (by rw [mem_preimage, Function.iterate_succ_apply']; exact hDP h)
      exact
        (((hR n hn).2.1 t (by omega)).mono Subset.rfl
              (sdiff_subset_sdiff_right (hit t))).symm.trans
          ((ih (by omega)).mono hs Subset.rfl)

/--
**[Jas26a, Lemma 2.6]** for the predicate `Marked`: the homeomorphisms exist whenever `F` is
marked up to time `N ≥ 1`.
-/
theorem lemma_2_6_of_marked (H : Height.PlanarPair F U x₀) (C : PrimitiveCycle F U x₀ p K)
    {N : ℕ} (hN : 1 ≤ N) (M : Marked a F U p K N) :
    ∃ (h : ℂ → ℂ) (Φ : ℕ → ℂ → ℂ) (hh : ℕ → ℕ → ℂ → ℂ),
      HomeoOn h (cyc p (basin a p))ᶜ (U \ cyc p K) ∧
        Orient h (cyc p (basin a p))ᶜ ∧
          Outer h U ∧
            Φ 0 = id ∧
              (∀ n ≤ N, HomeoOn (Φ n) (F^[n] ⁻¹' U) U ∧ Φ n '' cyc p K = cyc p K) ∧
                ∀ n ≤ N,
                  (∀ x ∈ (cyc p (basin a p))ᶜ, Φ n (hh n 0 x) = h x) ∧
                    ∀ t ≤ n,
                      HomeoOn (hh n t) ((f a)^[t] ⁻¹' cyc p (basin a p))ᶜ
                          (F^[n] ⁻¹' U \ F^[t] ⁻¹' cyc p K) ∧
                        (∀ x ∈ ((f a)^[t] ⁻¹' cyc p (basin a p))ᶜ,
                            F^[t] (hh n t x) = hh (n - t) 0 ((f a)^[t] x)) ∧
                          ∃ T,
                            Htpy T (hh n t) (hh n 0) ((f a)^[t] ⁻¹' cyc p (basin a p))ᶜ
                              (F^[n] ⁻¹' U \ cyc p K) :=
  by
  obtain ⟨h, h', a1, a2, a3, b1, -, -, e, T⟩ := M.first 0 hN
  have :
    ∀ n,
      ∃ Φ : ℂ → ℂ,
        (n = 0 → Φ = id) ∧
          (1 ≤ n →
            n ≤ N →
              HomeoOn Φ (F^[n] ⁻¹' U) U ∧
                Φ '' cyc p K = cyc p K ∧
                  ∃ T, Htpy T id Φ (F^[n] ⁻¹' U \ cyc p K) (U \ cyc p K)) :=
    fun n => by
    by_cases hn : 1 ≤ n ∧ n ≤ N
    · obtain ⟨Φ, c1, c2, T, c3, -⟩ := M.second n hn.1 hn.2
      exact ⟨Φ, fun h => by omega, fun _ _ => ⟨c1, c2, T, c3⟩⟩
    · exact ⟨id, fun _ => rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hn⟩
  choose Φ d1 d2 using this
  obtain ⟨hh, q⟩ := lemma_2_6 H C M.model a1 b1 e T (d1 0 rfl) d2
  refine ⟨h, Φ, hh, a1, a2, a3, d1 0 rfl, fun n hn => ?_, q⟩
  rcases Nat.eq_zero_or_pos n with rfl | h1
  · rw [d1 0 rfl]
    exact
      ⟨⟨continuousOn_id, fun _ h => h, id, continuousOn_id, fun _ h => h, fun _ _ => rfl,
          fun _ _ => rfl⟩,
        image_id _⟩
  · exact ⟨(d2 n h1 hn).1, (d2 n h1 hn).2.1⟩

end Lemma26

end MLC.PlanarPairs
