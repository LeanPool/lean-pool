/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FunnelFactsB

/-!
# The annular covers of a planar pair and their pullbacks

See [Jas26a, proof of Lemma 2.2, Section 6.2, Lemma 6.4].

`funnelFacts` proves `AlignActual.FunnelFacts Qs` (`MLC/AlignActualZ.lean`), exactly as stated
there; it is the general form of `CoverFacts.coverFact`. Hypotheses, all ACCEPTED:
`CoverFacts.PlaneUnif`,
`Ident.RiemannMapping`, `CoverFacts.SmoothMRMT`.

* `MLC/FunnelFactsA.lean`: orientation (`homeo_turn`, `ext_turn`, `AC_turn`: winding numbers one)
  and the Stoilow factorization `stoilowY`. `F` is not assumed to be holomorphic near the cycle,
  so the
  orientation of the end `K i` comes from the positive Jacobian.
* `MLC/FunnelFactsB.lean`: lifts through the double cover `F`: `stepOne` (homeomorphic near `K i`)
  and `stepTwo` (at the critical point).
* here: `Height.AnnularCover` as `CoverFacts.AC` (`AC_of`), the pullbacks by iterates (`pull`,
  `pull_zero`), their smoothness and dilatation (`pull_smooth`).
-/

public section

section
open Set Filter Topology Complex Metric Function
open scoped Real ContDiff

namespace MLC.FunnelFacts
open MLC.Annul MLC.Harnack MLC.Pseudo MLC.CoverFacts
open MLC.Funnel hiding ex ex_inj ex_surj
open MLC.PlanarPairs (Double)

/-! ## 4. Annular covers in the two forms -/

/-- `Height.AnnularCover` in the form `CoverFacts.AC` -/
theorem AC_of {U 𝒦 K₀ : Set ℂ} {h : ℝ} {P : ℂ → ℂ} (C : Height.AnnularCover U 𝒦 K₀ h P)
    (hY : IsOpen (U \ 𝒦)) (hYc : IsConnected (U \ 𝒦)) : AC K₀ (U \ 𝒦) P h := by
  classical
  obtain ⟨hm, cov⟩ := C.cover
  have hh := C.pos
  have hinj : ∀ z ∈ S h, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ S h ∧ InjOn P V := fun z hz =>
    by
    obtain ⟨e, he, heq⟩ := cov.isLocalHomeomorph ⟨z, hz⟩
    refine
      ⟨(↑) '' e.source, (isOpen_S h).isOpenEmbedding_subtypeVal.isOpenMap _ e.open_source,
        ⟨_, he, rfl⟩, by rintro _ ⟨y, -, rfl⟩; exact y.property, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact congrArg _ (e.injOn hx hy (by rw [← heq]; exact Subtype.ext hxy))
  refine
    ⟨hh, C.holo, hm, fun z hz => ?_, C.period, fun y hy => ?_,
      fun D hD g hg hgm y₀ hy a ha hPa => ?_, fun O hO hKO => ?_,
      ⟨h / 2, by positivity, fun z hz w hw h1 h2 h3 =>
        C.collar.inj z ⟨hz.1, h1⟩ w ⟨hw.1, h2⟩ h3⟩,
      fun t ht => ?_⟩
  · obtain ⟨V, v1, v2, v3, v4⟩ := hinj z hz
    exact MLC.Koebe.deriv_ne_zero_of_injOn v1 (C.holo.mono v3) v4 v2
  · have : PathConnectedSpace ↥(U \ 𝒦) :=
      isPathConnected_iff_pathConnectedSpace.1 (hY.isConnected_iff_isPathConnected.1 hYc)
    have hz₀ := mid_mem hh
    have γ : Path (Set.MapsTo.restrict P _ _ hm ⟨_, hz₀⟩) (⟨y, hy⟩ : ↥(U \ 𝒦)) :=
      PathConnectedSpace.somePath _ _
    obtain ⟨Γ, h1, -⟩ := cov.exists_path_lifts γ.toContinuousMap ⟨_, hz₀⟩ γ.source
    have h2 := congrFun h1 1
    exact ⟨Γ 1, (Γ 1).property, (congrArg Subtype.val h2).trans (congrArg Subtype.val γ.target)⟩
  · have : ContractibleSpace D := hD.contractibleSpace ⟨_, hy⟩
    have : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
    obtain ⟨L, ⟨h1, h2⟩, -⟩ :=
      cov.existsUnique_continuousMap_lifts
        (⟨fun y : D => (⟨g y, hgm y.property⟩ : ↥(U \ 𝒦)),
            (continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk _⟩ :
          C(D, ↥(U \ 𝒦)))
        (⟨y₀, hy⟩ : D) ⟨a, ha⟩ (Subtype.ext hPa)
    have h2 : ∀ y : D, P (L y) = g y := fun y => congrArg Subtype.val (congrFun h2 y)
    refine
      ⟨fun y => if h : y ∈ D then L ⟨y, h⟩ else 0, ?_, fun y hy => ?_, fun y hy => ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have :
        (D.domRestrict fun y => if h : y ∈ D then (L ⟨y, h⟩ : ℂ) else 0) = fun y =>
          (L y : ℂ) :=
        by ext y; simp [Set.domRestrict]
      rw [this]; exact continuous_subtypeVal.comp L.continuous
    · simp only [hy, dite_true]; exact (L ⟨y, hy⟩).property
    · simp only [hy, dite_true]; rw [h2]
    · simp only [hy, dite_true]; rw [h1]
  · obtain ⟨ε, hε, k⟩ := C.collar.low O hO hKO
    exact
      ⟨min ε (h / 2), by positivity, fun z hz hz' =>
        k z ⟨hz.1, hz'.trans_le (min_le_right _ _)⟩ (hz'.trans_le (min_le_left _ _))⟩
  · have ht' : 0 < min t (h / 4) := by positivity
    refine
      ⟨_, C.collar.nhd _ ht' ((min_le_right _ _).trans_lt (by linarith)), subset_union_left,
        fun u hu huK => ?_⟩
    obtain ⟨z, hz, he⟩ := hu.resolve_left huK
    exact
      ⟨z, ⟨hz.1, hz.2.trans ((min_le_right _ _).trans_lt (by linarith))⟩,
        hz.2.trans_le (min_le_left _ _), he⟩

theorem annular_of {U 𝒦 K₀ : Set ℂ} {h : ℝ} {P : ℂ → ℂ} (A : AC K₀ (U \ 𝒦) P h)
    (hY : IsOpen (U \ 𝒦)) (hK : IsCompact K₀) (hKc : IsConnected K₀)
    (hd : Disjoint K₀ (U \ 𝒦)) : Height.AnnularCover U 𝒦 K₀ h P :=
  ⟨A.h_pos, A.diff, A.period, ⟨A.maps, A.covering hY⟩, A.collar hK hKc hd⟩

/-! ## 5. Planar pairs -/

section
variable {F : ℂ → ℂ} {U : Set ℂ} {x₀ : ℂ} {p : ℕ} {K : ℕ → Set ℂ}
  (H : Height.PlanarPair F U x₀) (C : Height.PrimitiveCycle F U x₀ p K)

include H in
lemma det_iter' : ∀ n : ℕ, ∀ x : ℂ, (∀ l < n, F^[l] x ≠ x₀) → (fderiv ℝ F^[n] x).det ≠ 0 := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  intro n
  induction n with
  | zero => intro x _; rw [iterate_zero, fderiv_id, det_eq]; simp
  | succ n ih =>
    intro x hx
    rw [iterate_succ', fderiv_comp x ((H.smooth.differentiable hn) _)
      (((H.smooth.differentiable hn).iterate n) x)]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_ne_zero (H.loc _ (hx n (by omega))) (ih x fun l hl => hx l (by omega))

include H in
lemma iter_smooth (n : ℕ) : ContDiff ℝ ∞ F^[n] := by
  induction n with
  | zero => exact contDiff_id
  | succ k ih => rw [iterate_succ']; exact H.smooth.comp ih

include H C

lemma F_step : ∀ i < p, F '' K i = K (i + 1) := fun i hi => by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · have hs : Surjective F := fun w => by
      by_cases h : w = F x₀
      · exact ⟨x₀, h.symm⟩
      · exact nonempty_of_ncard_ne_zero (by rw [H.two w h]; norm_num)
    rw [← C.pre, zero_add]; exact image_preimage_eq _ hs
  · exact C.onto i h hi

omit C in
lemma U_bdd : Bornology.IsBounded U := by
  refine (H.bdd.image H.smooth.continuous).isBounded.subset fun w hw => ?_
  by_cases h : w = F x₀
  · exact ⟨x₀, subset_closure (by rw [mem_preimage, ← h]; exact hw), h.symm⟩
  · obtain ⟨z, hz⟩ : (F ⁻¹' {w}).Nonempty := nonempty_of_ncard_ne_zero (by rw [H.two w h]; norm_num)
    have hz : F z = w := hz
    exact ⟨z, subset_closure (by rw [mem_preimage, hz]; exact hw), hz⟩

/-- the data that all steps use -/
lemma basics :
    (∀ i ≤ p, Disjoint (K i) (U \ Height.cyc p K)) ∧
      (∀ u, F u ∈ U \ Height.cyc p K → u ∈ U \ Height.cyc p K) ∧
        F x₀ ∉ U \ Height.cyc p K ∧ (∀ i ≤ p, IsCompact (K i)) :=
  by
  have hp := C.two_le
  have hst := F_step H C
  have h1 : ∀ i ≤ p, Disjoint (K i) (U \ Height.cyc p K) := fun i hi =>
    by
    rcases hi.lt_or_eq with h | rfl
    · exact disjoint_left.2 fun x hx h' => h'.2 (mem_biUnion (show i ∈ Iio p from h) hx)
    · rw [C.cyc];
      exact
        disjoint_left.2 fun x hx h' =>
          h'.2 (mem_biUnion (show 0 ∈ Iio i from by rw [mem_Iio]; omega) hx)
  refine
    ⟨h1, fun u hu => ⟨H.sub (subset_closure hu.1), fun h => ?_⟩, fun h => ?_, fun i hi =>
      ?_⟩
  · obtain ⟨j, hj, huj⟩ := mem_iUnion₂.1 h
    have hj : j < p := hj
    exact disjoint_left.1 (h1 (j + 1) hj) (hst j hj ▸ ⟨u, huj, rfl⟩) hu
  · exact disjoint_left.1 (h1 1 (by omega)) (hst 0 (by omega) ▸ ⟨x₀, C.crit, rfl⟩) h
  · rcases hi.lt_or_eq with h | rfl
    · exact C.compact i h
    · rw [C.cyc]; exact C.compact 0 (by omega)

/-- **The pullbacks of an annular cover** at `K b` by the iterates of `F` -/
theorem pull {b : ℕ} (hb : 1 ≤ b) (hbp : b ≤ p) {Q : ℂ → ℂ} {q : ℝ}
    (A : AC (K b) (U \ Height.cyc p K) Q q) :
    ∀ k i,
      1 ≤ i →
        i + k = b →
          ∃ E,
            TM (K i) (U \ Height.cyc p K) E q ∧
              (∀ z ∈ S q, ∀ l < k, F^[l] (E z) ∈ F ⁻¹' U) ∧ ∀ z ∈ S q, F^[k] (E z) = Q z :=
  by
  have B := PlanarPairs.double_of_planarPair H
  obtain ⟨b1, b2, b3, b4⟩ := basics H C
  have hst := F_step H C
  intro k
  induction k with
  | zero =>
    intro i _ hi
    rw [add_zero] at hi; subst hi
    exact ⟨Q, TM.of_AC A, fun _ _ l hl => absurd hl (by omega), fun _ _ => rfl⟩
  | succ k ih =>
    intro i hi1 hi
    have hip : i < p := by omega
    obtain ⟨E', T, e1, e2⟩ := ih (i + 1) (by omega) (by omega)
    obtain ⟨E, T', e3⟩ :=
      stepOne B T (K₁ := K i) (b4 i hip.le) (b4 (i + 1) hip).isClosed
        (fun u hu => hst i hip ▸ ⟨u, hu, rfl⟩)
        (fun y hy => by rw [← hst i hip] at hy; exact hy) (C.inj i hi1 hip)
        (fun h => disjoint_left.1 (C.disj 0 (by omega) i hip (by omega)) C.crit h) b2 b3
    refine ⟨E, T', fun z hz l hl => ?_, fun z hz => (orb_succ (e3 z hz) k).trans (e2 z hz)⟩
    rcases l with _ | l
    · exact orb_zero (e3 z hz) (T.maps hz).1
    · have := e1 z hz l (by omega)
      rw [← orb_succ (e3 z hz)] at this; exact this

/-- the pullback to `K 0`, of degree two -/
theorem pull_zero {b : ℕ} (hb : 1 ≤ b) (hbp : b ≤ p) {Q : ℂ → ℂ} {q : ℝ}
    (A : AC (K b) (U \ Height.cyc p K) Q q) {P : ℂ → ℂ} {h : ℝ}
    (A₀ : AC (K 0) (U \ Height.cyc p K) P h) :
    ∃ E,
      TM (K 0) (U \ Height.cyc p K) E (q / 2) ∧
        (∀ z ∈ S (q / 2), ∀ l < b, F^[l] (E z) ∈ F ⁻¹' U) ∧
          ∀ z ∈ S (q / 2), F^[b] (E z) = Q (2 * z) :=
  by
  have B := PlanarPairs.double_of_planarPair H
  obtain ⟨b1, b2, b3, b4⟩ := basics H C
  have hst := F_step H C
  have hp := C.two_le
  obtain ⟨E', T, e1, e2⟩ := pull H C hb hbp A (b - 1) 1 le_rfl (by omega)
  obtain ⟨E, T', e3⟩ :=
    stepTwo B T A₀ (b1 0 (by omega)) (b1 1 (by omega))
      (fun u hu => hst 0 (by omega) ▸ ⟨u, hu, rfl⟩) (fun u hu => by rw [← C.pre]; exact hu)
      b2 b3
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  rw [Nat.add_sub_cancel] at e1 e2
  refine
    ⟨E, T', fun z hz l hl => ?_, fun z hz =>
      (orb_succ (e3 z hz) k).trans (e2 _ (two_mem hz))⟩
  rcases l with _ | l
  · exact orb_zero (e3 z hz) (T.maps (two_mem hz)).1
  · have := e1 _ (two_mem hz) l (by omega)
    rw [← orb_succ (e3 z hz)] at this; exact this

/-- the lift of a covering through an iterate of `F` is smooth and quasiregular -/
theorem pull_smooth {κ : ℝ} (hκ : 1 ≤ κ) {n : ℕ}
    (hdil : ∀ z, F^[n] z ∈ U → ‖fderiv ℝ F^[n] z‖ ^ 2 ≤ κ * (fderiv ℝ F^[n] z).det)
    {b : ℕ} {Q : ℂ → ℂ} {q : ℝ} (A : AC (K b) (U \ Height.cyc p K) Q q)
    {E : ℂ → ℂ} {m : ℝ} (hE : ContinuousOn E (S m)) {d : ℂ} (hd : d ≠ 0)
    (hdm : ∀ z ∈ S m, d * z ∈ S q) (he : ∀ z ∈ S m, F^[n] (E z) = Q (d * z)) :
    ∀ z ∈ S m, ContDiffAt ℝ ∞ E z ∧ 0 < (fderiv ℝ E z).det ∧ QR κ (fderiv ℝ E z) := fun z hz => by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hO := (isOpen_S m).mem_nhds hz
  have hQa : AnalyticAt ℂ (fun z => Q (d * z)) z :=
    (A.diff.analyticAt ((isOpen_S _).mem_nhds (hdm z hz))).comp
      (f := fun z => d * z) (analyticAt_const.mul analyticAt_id)
  have hQ' : deriv (fun z => Q (d * z)) z ≠ 0 := by
    have h1 := (A.strict (hdm z hz)).hasDerivAt.comp z ((hasDerivAt_id z).const_mul d)
    have h2 := h1.deriv
    change deriv (fun z => Q (d * z)) z = _ at h2
    rw [h2, mul_one]; exact mul_ne_zero (A.deriv_ne _ (hdm z hz)) hd
  obtain ⟨q1, q2⟩ := hol_real (n := ∞) le_rfl hQa
  have hY := A.maps (hdm z hz)
  have hne : ∀ l < n, F^[l] (E z) ≠ x₀ := fun l hl h => by
    have h2 : F^[n] (E z) = F^[n - l] (F^[l] (E z)) := by rw [← iterate_add_apply]; congr 1; omega
    have hzero : 0 ∈ Iio p := by have := C.two_le; rw [mem_Iio]; omega
    have h3 : F^[n - l] x₀ ∈ Height.cyc p K :=
      PlanarPairs.cycle_inv_iter C (n - l) (mem_biUnion hzero C.crit)
    rw [← h, ← h2, he z hz] at h3
    exact hY.2 h3
  have hdet := det_iter' H n _ hne
  have hq := hdil (E z) (by rw [he z hz]; exact hY.1)
  have hFn := iter_smooth H n
  have hAd : 0 < (fderiv ℝ F^[n] (E z)).det ∧ QR κ (fderiv ℝ F^[n] (E z)) := by
    refine ⟨lt_of_le_of_ne ?_ (Ne.symm hdet), hq⟩
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hq) (by linarith)
  have hev : ∀ᶠ y in 𝓝 z, F^[n] (E y) = Q (d * y) := Filter.eventually_of_mem hO he
  have hs : ContDiffAt ℝ ∞ E z := smooth_lift hn (p := F^[n]) hFn.contDiffAt hdet
    (hE.continuousAt hO) (q1.congr_of_eventuallyEq hev)
  refine ⟨hs, ?_⟩
  have h1 := ((hFn.differentiable hn) (E z)).hasFDerivAt.comp z (hs.differentiableAt hn).hasFDerivAt
  have h2 := h1.unique ((q1.differentiableAt hn).hasFDerivAt.congr_of_eventuallyEq hev)
  exact QR_inv hQ' (fun v => by
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h2
    rw [q2] at this; exact this) hAd

/-- the structure `Funnels` -/
theorem funnels {P : ℕ → ℂ → ℂ} {h : ℕ → ℝ} (hY : IsOpen (U \ Height.cyc p K))
    (A : ∀ i < p, AC (K i) (U \ Height.cyc p K) (P i) (h i)) :
    Funnels F (F ⁻¹' U) U p K h P :=
  by
  have hp := C.two_le
  obtain ⟨b1, -, -, -⟩ := basics H C
  refine
    ⟨by omega, H.smooth.continuous.continuousOn, subset_closure.trans H.sub,
      fun i hi x hx => (C.sub i hi hx).1, F_step H C, C.cyc, fun i hi => (A i hi).h_pos,
      fun i hi => (A i hi).diff, fun i hi => (A i hi).period, fun i hi => (A i hi).maps,
      fun i hi => (A i hi).covering hY, fun i hi =>
      (A i hi).collar (C.compact i hi) (C.conn i hi) (b1 i hi.le), fun i hi j hj hij => ?_⟩
  have hav : ∀ i < p, ∀ j < p, ∀ z ∈ S (h i / 2), P i z ∉ K j := fun i hi j hj z hz hx =>
    ((A i hi).maps (S_mono (by linarith [(A i hi).h_pos]) hz)).2
      (mem_biUnion (show j ∈ Iio p from hj) hx)
  rw [disjoint_left]
  rintro x (hx | ⟨z, hz, rfl⟩) (hx' | ⟨w, hw, he⟩)
  · exact disjoint_left.1 (C.disj i hi j hj hij) hx hx'
  · exact hav j hj i hi w hw (he ▸ hx)
  · exact hav i hi j hj z hz hx'
  · exact
      (A i hi).disj_half (A j hj) (C.compact i hi) (C.compact j hj) (C.disj i hi j hj hij)
        hz hw he.symm

end

/-- **`AlignActual.FunnelFacts Qs`**, with the definition written out so that
`MLC/AlignActualZ.lean` can import this file. It holds for the class `Qs`** of smooth
quasiconformal maps of cylinders: a planar pair has the annular covers at all ends `K i`, the
first of which is the given one, and their pullbacks.
Hypotheses, all ACCEPTED: uniformization of plane domains, the Riemann mapping theorem, the
measurable Riemann mapping theorem in the smooth case. -/
theorem funnelFacts (hU : PlaneUnif) (hRM : Ident.RiemannMapping) (hM : SmoothMRMT) :
    ∀ (F : ℂ → ℂ) (U : Set ℂ) (x₀ : ℂ) (p : ℕ) (K : ℕ → Set ℂ) (h₀ : ℝ) (P₀ : ℂ → ℂ),
        Height.PlanarPair F U x₀ → Height.PrimitiveCycle F U x₀ p K →
    Height.DilLE F U (8 * p) 1.05 → Height.AnnularCover U (Height.cyc p K) (K 0) h₀ P₀ →
    ∃ (h : ℕ → ℝ) (P χ J : ℕ → ℂ → ℂ) (m : ℕ → ℝ), Funnel.Funnels F (F ⁻¹' U) U p K h P ∧
        Funnel.Pull Qs F (F ⁻¹' U) p h P 1.05 χ J m ∧
      (∀ j < p, 1 ≤ j → ∃ m' χ' J', Qs 1.05 (h j / 2) m' χ' ∧ Funnel.Hol J' m' (h 0)) ∧
      (∀ i < p, Height.AnnularCover U (Height.cyc p K) (K i) (h i) (P i)) ∧ h 0 = h₀ := by
  intro F U x₀ p K h₀ P₀ H C hdl A0
  have hR := extRiemann hRM
  have hp := C.two_le
  have hκ : (1 : ℝ) ≤ 1.05 := by norm_num
  have hUo := PlanarPairs.isOpen_of_unif H.disk
  have hUc : IsConnected U := by
    obtain ⟨ψ, a, h⟩ := H.disk
    rw [← h.image]; exact (isConnected_ball one_pos).image _ h.diff.continuousOn
  have hY : IsOpen (U \ Height.cyc p K) := hUo.sdiff ((finite_Iio p).isClosed_biUnion fun j hj =>
      (C.compact j hj).isClosed)
  obtain ⟨b1, b2, b3, b4⟩ := basics H C
  obtain ⟨P1, h1, A1⟩ : ∃ (P : ℕ → ℂ → ℂ) (h : ℕ → ℝ), ∀ i < p, AC (K i) (U \ Height.cyc p K)
      (P i) (h i) :=
    exists_family hU hR hUo hUc (U_bdd H) C.compact C.conn C.full C.nondeg C.disj fun i hi x hx =>
        (C.sub i hi hx).2
  have hYc : IsConnected (U \ Height.cyc p K) := by
    have A := A1 0 (by omega)
    have h2 : U \ Height.cyc p K = P1 0 '' S (h1 0) := by
      ext y; exact ⟨fun hy => A.surj y hy, by rintro ⟨z, hz, rfl⟩; exact A.maps hz⟩
    rw [h2]; exact ((convex_S _).isConnected ⟨_, mid_mem A.h_pos⟩).image _ A.diff.continuousOn
  -- the given cover at `K 0`
  obtain ⟨P, h, A, hP0, hh0⟩ : ∃ (P : ℕ → ℂ → ℂ) (h : ℕ → ℝ), (∀ i < p, AC (K i) (U \ Height.cyc p
      K) (P i) (h i)) ∧ P 0 = P₀ ∧ h 0 = h₀ := by
    refine ⟨fun i => if i = 0 then P₀ else P1 i, fun i => if i = 0 then h₀ else h1 i,
        fun i hi => ?_, by simp, by simp⟩
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simpa using AC_of A0 hY hYc
    · simpa [h.ne'] using A1 i hi
  have h0 := (A 0 (by omega)).h_pos
  have Ap : AC (K p) (U \ Height.cyc p K) (P 0) (h 0) := by rw [C.cyc]; exact A 0 (by omega)
  have dl : ∀ n ≤ p, ∀ z, F^[n] z ∈ U → ‖fderiv ℝ F^[n] z‖ ^ 2 ≤ 1.05 * (fderiv ℝ F^[n] z).det :=
      fun n hn => hdl n (by omega)
  -- the pullbacks
  have lifts : ∀ i < p, ∃ E, TM (K i) (U \ Height.cyc p K) E (h 0 / deg i) ∧ (∀ z ∈ S (h 0 / deg
      i), ∀ l < p - i, F^[l] (E z) ∈ F ⁻¹' U) ∧
      ∀ z ∈ S (h 0 / deg i), F^[p - i] (E z) = P 0 (deg i * z) := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have hd : ((deg 0 : ℕ) : ℝ) = 2 := by norm_num [deg]
      have hd' : ((deg 0 : ℕ) : ℂ) = 2 := by norm_num [deg]
      rw [hd, hd', Nat.sub_zero]
      exact pull_zero H C (by omega) le_rfl Ap (A 0 hi)
    · have hd : ((deg i : ℕ) : ℝ) = 1 := by simp [deg, hi0.ne']
      have hd' : ((deg i : ℕ) : ℂ) = 1 := by simp [deg, hi0.ne']
      rw [hd, hd', div_one]
      obtain ⟨E, e1, e2, e3⟩ := pull H C (by omega) le_rfl Ap (p - i) i hi0 (by omega)
      exact ⟨E, e1, e2, fun z hz => by rw [one_mul]; exact e3 z hz⟩
  have all : ∀ i, ∃ (m : ℝ) (χ J : ℂ → ℂ), i < p → Qs 1.05 (h 0 / deg i) m χ ∧ LM J m (h i)
      ∧ DifferentiableOn ℂ J (S m) ∧
      (∀ z ∈ S (h 0 / deg i), ∀ l < p - i, F^[l] (P i (J (χ z))) ∈ F ⁻¹' U) ∧ ∀ z ∈ S (h 0 / deg
          i), F^[p - i] (P i (J (χ z))) = P 0 (deg i * z) := fun i => by
    by_cases hi : i < p
    swap
    · exact ⟨0, fun z => z, fun z => z, fun h => absurd h hi⟩
    obtain ⟨E, T, e1, e2⟩ := lifts i hi
    have hd0 : (0 : ℝ) < deg i := by exact_mod_cast deg_pos i
    have hdc : ((deg i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (deg_pos i).ne'
    have hdm : ∀ z ∈ S (h 0 / deg i), (deg i : ℂ) * z ∈ S (h 0) := fun z hz => by
      have h2 := hz.2
      rw [lt_div_iff₀ hd0] at h2
      have h3 : ((deg i : ℂ) * z).im = deg i * z.im := by simp
      exact ⟨by rw [h3]; exact mul_pos hd0 hz.1, by rw [h3]; linarith⟩
    have hs := pull_smooth H C hκ (dl (p - i) (by omega)) Ap T.cont hdc hdm e2
    obtain ⟨m, χ, J, s1, s2, s3, s4⟩ := stoilowY hU hR hM hκ (A i hi) (b1 i hi.le)
        T (fun z hz => (hs z hz).1.contDiffWithinAt) fun z hz => (hs z hz).2
    exact ⟨m, χ, J, fun _ => ⟨s1, s2, s3, fun z hz l hl => by rw [s4 z hz]; exact e1 z hz l hl,
        fun z hz => by rw [s4 z hz]; exact e2 z hz⟩⟩
  choose m χ J hJ using all
  refine ⟨h, P, χ, J, m, funnels H C hY A, ⟨fun i hi => (hJ i hi).1, fun i hi => (hJ i
      hi).2.1.toHol (hJ i hi).2.2.1, fun i hi => (hJ i hi).2.1.inj, fun i hi => (hJ i hi).2.1.onto,
    fun i hi => (hJ i hi).2.2.2.1, fun i hi => (hJ i hi).2.2.2.2⟩, fun j hj hj1 => ?_,
        fun i hi => annular_of (A i hi) hY (C.compact i hi) (C.conn i hi) (b1 i hi.le), hh0⟩
  obtain ⟨E, T, e1, e2⟩ := pull_zero H C hj1 hj.le (A j hj) (A 0 (by omega))
  have hs := pull_smooth H C hκ (dl j hj.le) (A j hj) T.cont two_ne_zero (fun z hz => two_mem hz) e2
  obtain ⟨m', χ', J', s1, s2, s3, -⟩ := stoilowY hU hR hM hκ (A 0 (by omega)) (b1 0 (by omega))
      T (fun z hz => (hs z hz).1.contDiffWithinAt) fun z hz => (hs z hz).2
  exact ⟨m', χ', J', s1, s2.toHol s3⟩

end MLC.FunnelFacts
end
