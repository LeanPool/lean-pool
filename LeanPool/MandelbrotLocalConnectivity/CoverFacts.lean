/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CoverB
public import LeanPool.MandelbrotLocalConnectivity.Funnel
public import LeanPool.MandelbrotLocalConnectivity.Pseudo
public import LeanPool.MandelbrotLocalConnectivity.Lemniscate
public import LeanPool.MandelbrotLocalConnectivity.Primitive

/-!
# Facts on covers and quasiconformal maps, reduced to textbook statements

This file and the modules it imports, `CoverA`, `CoverB` (annular covers) and `CoverF`, `CoverG`,
`CoverH` (basins of attraction), prove statements that were hypotheses labelled ACCEPTED
elsewhere, although the papers
argue them. The conclusions are the existing definitions, unchanged.

- `coverConf` proves `Primitive.CoverConf` ([Jas26a, Section 6.2 and Lemma 6.4], conformal case)
  given `PlaneUnif`, `Ident.RiemannMapping`.
- `qcFacts` proves `Funnel.QCFacts Qs` ([Jas26a, Section 6.1, Lemma 6.2]) given `PlaneUnif`.
- `coverFact` proves `Pseudo.CoverFact Qs` ([Jas26a, Section 6.2 and Lemma 6.4]) given
  `PlaneUnif`, `Ident.RiemannMapping`, `SmoothMRMT`.
- `basinFact` (`CoverG`) proves `Vertex.BasinFact` ([Jas26b, Lemma 5.1]) given
  `Ident.RiemannMapping`.
- `blaschkeModel` (`CoverG`) proves `Delay.BlaschkeModel` given `Ident.RiemannMapping`.
- `centerBasins` (`CoverG`) proves `Delay.CenterBasins` given `Ident.RiemannMapping`.
- `omegaRiemann` (`CoverH`) proves `Delay.OmegaRiemann` given `Ident.RiemannMapping`.
- `jordanFact` (`CoverH`) proves `AMap.JordanFact` ([Jas26b, Lemma 5.1]) given
  `Ident.RiemannMapping`, `Caratheodory`, `HypJordan`.
- `centerCoord` (`CoverH`) proves `Centers.CenterCoord` given `Ident.RiemannMapping`,
  `Caratheodory`, `HypJordan`.

`Q` is a parameter in `QCFacts` and `CoverFact`. The two theorems are about the concrete class
`Qs` of smooth quasiconformal maps, so `Q := Qs` has to be chosen where both are used. The planar
pairs of the paper are smooth,
so this class is large enough.
-/

@[expose] public section

section
open Set Filter Topology Complex Metric Function
open scoped Real ComplexConjugate

namespace MLC.CoverFacts
open MLC.Annul MLC.Harnack MLC.ArmLoop MLC.Cusp MLC.Funnel

/-! ## 4. The annular covers of the surface of a planar pair -/

lemma sdiff_conn {K : Set ℂ} {φ Θ : ℂ → ℂ} (X : Ext K φ Θ) (hK : IsClosed K) {O : Set ℂ}
    (hO : IsOpen O) (hc : IsPreconnected O) (hKO : K ⊆ O) : IsConnected (O \ K) :=
  by
  refine ⟨?_, conn_sdiff X hK hO hc hKO⟩
  obtain ⟨ρ, hρ, hfar⟩ := X.far hO hKO
  have h1 := mem_mid hρ
  exact ⟨_, hfar _ (one_lt_exp_of h1) (exp_lt_of h1), X.φ_notMem _ (one_lt_exp_of h1)⟩

/-- the annular covers of a disk without finitely many disjoint full continua -/
theorem exists_family (hU : PlaneUnif) (hR : ExtRiemann) {O : Set ℂ} (hO : IsOpen O)
    (hOc : IsConnected O) (hOb : Bornology.IsBounded O) {p : ℕ} {K : ℕ → Set ℂ}
    (hK : ∀ i < p, IsCompact (K i)) (hKc : ∀ i < p, IsConnected (K i))
    (hKf : ∀ i < p, IsPreconnected (K i)ᶜ) (hKn : ∀ i < p, (K i).Nontrivial)
    (hKd : ∀ i < p, ∀ j < p, i ≠ j → Disjoint (K i) (K j)) (hKO : ∀ i < p, K i ⊆ O) :
    ∃ (P : ℕ → ℂ → ℂ) (h : ℕ → ℝ), ∀ i < p, AC (K i) (O \ ⋃ j ∈ Iio p, K j) (P i) (h i) :=
  by
  have hcl : ∀ q ≤ p, IsClosed (⋃ j ∈ Iio q, K j) := fun q hq =>
    (finite_Iio q).isClosed_biUnion fun j hj => (hK j (lt_of_lt_of_le hj hq)).isClosed
  have hconn : ∀ q ≤ p, IsConnected (O \ ⋃ j ∈ Iio q, K j) :=
    by
    intro q
    induction q with
    | zero => intro _; simpa using hOc
    | succ q ih =>
      intro hq
      have hq' : q < p := hq
      obtain ⟨φ, Θ, X⟩ := hR (K q) (hK q hq') (hKc q hq') (hKf q hq') (hKn q hq')
      have h1 :=
        sdiff_conn X (hK q hq').isClosed (hO.sdiff (hcl q hq'.le))
          (ih hq'.le).isPreconnected fun x hx =>
          ⟨hKO q hq' hx, fun h =>
            by
            obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
            exact disjoint_left.1 (hKd q hq' j (lt_trans hj hq') (ne_of_gt hj)) hx hxj⟩
      convert h1 using 1
      ext x
      simp only [Set.mem_sdiff, mem_iUnion, mem_Iio, not_exists]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun j hj => h2 j (by omega)⟩, h2 q (by omega)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
        · exact h2 j h
        · exact h3
  have key : ∀ i : ℕ, ∃ (P : ℂ → ℂ) (h : ℝ), i < p → AC (K i) (O \ ⋃ j ∈ Iio p, K j) P h :=
    fun i => by
    by_cases hi : i < p
    · obtain ⟨φ, Θ, X⟩ := hR (K i) (hK i hi) (hKc i hi) (hKf i hi) (hKn i hi)
      set E : Set ℂ := Oᶜ ∪ ⋃ j ∈ Iio p \ { i }, K j with hE
      have hEq : O \ ⋃ j ∈ Iio p, K j = (K i ∪ E)ᶜ :=
        by
        ext x
        simp only [hE, Set.mem_sdiff, mem_iUnion, mem_Iio, not_exists, mem_compl_iff,
          mem_union, not_or, not_not, mem_singleton_iff, and_imp]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h2 i hi, h1, fun j hj _ => h2 j hj⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h2, fun j hj => ?_⟩
          by_cases h : j = i
          · rw [h]; exact h1
          · exact h3 j hj h
      have h1 := hconn p le_rfl
      rw [hEq] at h1 ⊢
      obtain ⟨P, h, hA⟩ :=
        exists_AC hU X (hK i hi) (hKn i hi) (E := E)
          (hO.isClosed_compl.union
            (((finite_Iio p).subset sdiff_subset).isClosed_biUnion fun j hj =>
              (hK j hj.1).isClosed))
          (by
            rw [disjoint_left]; rintro x hx (h | h)
            · exact h (hKO i hi hx)
            · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
              exact disjoint_left.1 (hKd i hi j hj.1 fun h => hj.2 h.symm) hx hxj)
          h1 (hOb.subset (by rw [← hEq]; exact sdiff_subset))
      exact ⟨P, h, fun _ => hA⟩
    · exact ⟨id, 1, fun h => absurd h hi⟩
  choose P h H using key
  exact ⟨P, h, H⟩

variable {c : ℂ} {φ : ℂ ≃ₜ ℂ} {p : ℕ} {κ ε : ℝ} {K : ℕ → Set ℂ}

/-- **The structure `Funnels`** for a planar pair -/
theorem funnels_of (H : Pseudo.PlanarPair c φ p κ ε K) (hp : 1 ≤ p) {P : ℕ → ℂ → ℂ}
    {h : ℕ → ℝ} (A : ∀ i < p, AC (K i) (ball 0 8 \ ⋃ j ∈ Iio p, K j) (P i) (h i)) :
    Funnels (fun w => f c (φ w)) ((fun w => f c (φ w)) ⁻¹' ball 0 8) (ball 0 8) p K h P :=
  by
  have hcl : IsClosed (⋃ j ∈ Iio p, K j) :=
    (finite_Iio p).isClosed_biUnion fun j hj => (H.cycle.compact j hj).isClosed
  have hY : IsOpen (ball (0 : ℂ) 8 \ ⋃ j ∈ Iio p, K j) := isOpen_ball.sdiff hcl
  have h5 : ∀ i < p, K i ⊆ ball 0 8 := fun i hi =>
    (H.sub5 i hi).trans (ball_subset_ball (by norm_num))
  refine
    ⟨hp, ?_, subset_closure.trans H.dom, fun i hi x hx => ?_, H.cycle.step, H.cycle.cyc,
      fun i hi => (A i hi).h_pos, fun i hi => (A i hi).diff, fun i hi => (A i hi).period,
      fun i hi => (A i hi).maps, fun i hi => (A i hi).covering hY, fun i hi =>
      (A i hi).collar (H.cycle.compact i hi) (H.cycle.conn i hi) ?_, fun i hi j hj hij =>
      ?_⟩
  · have : Continuous (f c) := by unfold f; fun_prop
    exact (this.comp φ.continuous).continuousOn
  · have h1 : f c (φ x) ∈ K (i + 1) := H.cycle.step i hi ▸ ⟨x, hx, rfl⟩
    rcases Nat.lt_or_ge (i + 1) p with h | h
    · exact h5 _ h h1
    · rw [show i + 1 = p by omega, H.cycle.cyc] at h1; exact h5 0 hp h1
  · exact disjoint_left.2 fun x hx h => h.2 (mem_biUnion (show i ∈ Iio p from hi) hx)
  · have hav : ∀ i < p, ∀ j < p, ∀ z ∈ S (h i / 2), P i z ∉ K j := fun i hi j hj z hz hx =>
      ((A i hi).maps (S_mono (by linarith [(A i hi).h_pos]) hz)).2
        (mem_biUnion (show j ∈ Iio p from hj) hx)
    rw [disjoint_left]
    rintro x (hx | ⟨z, hz, rfl⟩) (hx' | ⟨w, hw, he⟩)
    · exact disjoint_left.1 (H.cycle.disj i hi j hj hij) hx hx'
    · exact hav j hj i hi w hw (he ▸ hx)
    · exact hav i hi j hj z hz hx'
    · exact
        (A i hi).disj_half (A j hj) (H.cycle.compact i hi) (H.cycle.compact j hj)
          (H.cycle.disj i hi j hj hij) hz hw he.symm

/-! ## 5. Maps of cylinders of degree one -/

/--
`J` is a continuous map of the cylinder `A_m` to `A_h` of degree one, an isomorphism at the lower
end, and holomorphic there.
-/
structure LM (J : ℂ → ℂ) (m h : ℝ) : Prop where
  cont : ContinuousOn J (S m)
  maps : MapsTo J (S m) (S h)
  period : ∀ z ∈ S m, J (z + 1) = J z + 1
  lower : ∀ η > 0, ∃ d > 0, ∀ z ∈ S m, z.im < d → (J z).im ≤ η
  inj : ∃ ε > 0, ∀ z ∈ S m, ∀ w ∈ S m, z.im < ε → w.im < ε → J z = J w → z = w
  onto : ∀ t > 0, ∃ d > 0, ∀ w ∈ S h, w.im < d → ∃ z ∈ S m, z.im < t ∧ J z = w
  hol : ∃ ε > 0, DifferentiableOn ℂ J (S m ∩ {z | z.im < ε})

lemma LM.comp {J J' : ℂ → ℂ} {m h h' : ℝ} (A : LM J m h) (B : LM J' h h') :
    LM (fun z => J' (J z)) m h' :=
  by
  obtain ⟨e1, he1, i1⟩ := A.inj
  obtain ⟨e2, he2, i2⟩ := B.inj
  obtain ⟨e3, he3, i3⟩ := A.hol
  obtain ⟨e4, he4, i4⟩ := B.hol
  obtain ⟨d, hd, l1⟩ := A.lower (min e2 e4 / 2) (by positivity)
  have hm : min e2 e4 / 2 < min e2 e4 :=
    by
    have : 0 < min e2 e4 := lt_min he2 he4
    linarith
  refine
    ⟨B.cont.comp A.cont A.maps, B.maps.comp A.maps, fun z hz => by
      rw [A.period z hz, B.period _ (A.maps hz)], fun η hη => ?_,
      ⟨min e1 d, lt_min he1 hd, fun z hz w hw h1 h2 h3 => ?_⟩, fun t ht => ?_,
      ⟨min e3 d, lt_min he3 hd, ?_⟩⟩
  · obtain ⟨d1, hd1, k1⟩ := B.lower η hη
    obtain ⟨d2, hd2, k2⟩ := A.lower (d1 / 2) (by positivity)
    exact ⟨d2, hd2, fun z hz h => k1 _ (A.maps hz) (by linarith [k2 z hz h])⟩
  · have a1 := l1 z hz (h1.trans_le (min_le_right _ _))
    have a2 := l1 w hw (h2.trans_le (min_le_right _ _))
    exact
      i1 z hz w hw (h1.trans_le (min_le_left _ _)) (h2.trans_le (min_le_left _ _))
        (i2 _ (A.maps hz) _ (A.maps hw) (a1.trans_lt (hm.trans_le (min_le_left _ _)))
          (a2.trans_lt (hm.trans_le (min_le_left _ _))) h3)
  · obtain ⟨d1, hd1, k1⟩ := A.onto t ht
    obtain ⟨d2, hd2, k2⟩ := B.onto d1 hd1
    refine ⟨d2, hd2, fun w hw h => ?_⟩
    obtain ⟨v, hv, hv1, rfl⟩ := k2 w hw h
    obtain ⟨z, hz, hz1, rfl⟩ := k1 v hv hv1
    exact ⟨z, hz, hz1, rfl⟩
  · refine
      i4.comp
        (i3.mono fun z hz =>
          ⟨hz.1, show z.im < e3 from lt_of_lt_of_le hz.2 (min_le_left _ _)⟩)
        fun z hz => ⟨A.maps hz.1, ?_⟩
    exact
      ((l1 z hz.1 (hz.2.trans_le (min_le_right _ _))).trans_lt hm).trans_le
        (min_le_right _ _)

lemma two_mem {m : ℝ} {z : ℂ} (hz : z ∈ S (m / 2)) : 2 * z ∈ S m := by
  have : (2 * z : ℂ).im = 2 * z.im := by simp
  exact ⟨by rw [this]; linarith [hz.1], by rw [this]; linarith [hz.2]⟩

lemma half_mem {m : ℝ} {z : ℂ} (hz : z ∈ S m) : z / 2 ∈ S (m / 2) :=
  by
  have : (z / 2 : ℂ).im = z.im / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, div_ofReal_im]
  exact ⟨by rw [this]; linarith [hz.1], by rw [this]; linarith [hz.2]⟩

/-- the map of the double covers -/
lemma LM.half {J : ℂ → ℂ} {m h : ℝ} (A : LM J m h) :
    LM (fun z => J (2 * z) / 2) (m / 2) (h / 2) :=
  by
  have hi : ∀ z : ℂ, (z / 2).im = z.im / 2 := fun z => by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, div_ofReal_im]
  have hi' : ∀ z : ℂ, (2 * z).im = 2 * z.im := fun z => by simp
  obtain ⟨e1, he1, i1⟩ := A.inj
  obtain ⟨e3, he3, i3⟩ := A.hol
  refine
    ⟨(A.cont.comp (by fun_prop) fun z hz => two_mem hz).div_const _, fun z hz =>
      half_mem (A.maps (two_mem hz)), fun z hz => ?_, fun η hη => ?_,
      ⟨e1 / 2, by positivity, fun z hz w hw h1 h2 h3 => ?_⟩, fun t ht => ?_,
      ⟨e3 / 2, by positivity, ?_⟩⟩
  · have h1 := A.period _ (two_mem hz)
    have h2 :=
      A.period (2 * z + 1) ⟨by simpa using (two_mem hz).1, by simpa using (two_mem hz).2⟩
    rw [show 2 * (z + 1) = 2 * z + 1 + 1 by ring, h2, h1]; ring
  · obtain ⟨d, hd, k⟩ := A.lower (2 * η) (by positivity)
    exact ⟨d / 2, by positivity, fun z hz h => by
      rw [hi]
      have h' := k _ (two_mem hz) (by rw [hi']; linarith)
      linarith⟩
  · have :=
      i1 _ (two_mem hz) _ (two_mem hw) (by rw [hi']; linarith) (by rw [hi']; linarith)
        (by linear_combination 2 * h3)
    linear_combination this / 2
  · obtain ⟨d, hd, k⟩ := A.onto (2 * t) (by positivity)
    refine ⟨d / 2, by positivity, fun w hw h => ?_⟩
    obtain ⟨z, hz, hz1, hz2⟩ := k _ (two_mem hw) (by rw [hi']; linarith)
    exact
      ⟨z / 2, half_mem hz, by rw [hi]; linarith, by
        rw [mul_div_cancel₀ _ (two_ne_zero' ℂ), hz2]; ring⟩
  · have hmt :
      MapsTo (fun z : ℂ => 2 * z) (S (m / 2) ∩ {z | z.im < e3 / 2})
        (S m ∩ {z | z.im < e3}) :=
      fun z hz => by
      have h1 : z.im < e3 / 2 := hz.2
      exact ⟨two_mem hz.1, by change (2 * z).im < e3; rw [hi']; linarith⟩
    exact (i3.comp (by fun_prop) hmt).div_const _

/-- a period `-1` is impossible for a map of strips that preserves the lower ends -/
lemma no_reverse {J : ℂ → ℂ} {m : ℝ} (hm : 0 < m) (hJ : DifferentiableOn ℂ J (S m))
  (hpos : ∀ z ∈ S m, 0 < (J z).im) (hper : ∀ z ∈ S m, J (z + 1) = J z - 1)
    (hlow : ∀ η > 0, ∃ d > 0, ∀ z ∈ S m, z.im < d → (J z).im ≤ η) : False := by
  have hp := Real.pi_pos
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  set g : ℂ → ℂ := fun s => 2 * π * I * J (I * s / (2 * π)) with hg
  have hi : ∀ s : ℂ, (I * s / (2 * π)).im = s.re / (2 * π) := fun s => by
    rw [show I * s / (2 * π) = I * s / ((2 * π : ℝ) : ℂ) by push_cast; rfl, div_ofReal_im]; simp
  have hs : ∀ s ∈ re ⁻¹' Ioo 0 (2 * π * m), I * s / (2 * π) ∈ S m := fun s hs => by
    refine ⟨?_, ?_⟩ <;> rw [hi]
    · exact div_pos hs.1 (by positivity)
    · rw [div_lt_iff₀ (by positivity)]; linarith [hs.2]
  have hgre : ∀ s, (g s).re = -(2 * π * (J (I * s / (2 * π))).im) := fun s => by simp [hg]
  have hgd : DifferentiableOn ℂ g (re ⁻¹' Ioo 0 (2 * π * m)) := (hJ.comp (by fun_prop)
    hs).const_mul _
  have hgw : ∀ s : ℂ, s.re ∈ Ioo 0 (2 * π * m) → g (s + 2 * π * I) = g s + 2 * π * I :=
    fun s h => by
    have h1 : I * (s + 2 * π * I) / (2 * π) = I * s / (2 * π) - 1 :=
      by field_simp; linear_combination (2 * π) * I_sq
    have h2 := hper (I * s / (2 * π) - 1) ⟨by simpa using (hs s h).1, by simpa using (hs s h).2⟩
    rw [sub_add_cancel] at h2
    simp only [hg]; rw [h1, h2]; ring
  have hint : ∀ x ∈ Ioo 0 (2 * π * m), IntervalIntegrable (fun y : ℝ => (g (x + y * I)).re)
    MeasureTheory.volume 0 (2 * π) := fun x hx =>
    ContinuousOn.intervalIntegrable (continuous_re.comp_continuousOn (hgd.continuousOn.comp (by
      fun_prop) fun u hu => by simpa using hx))
  have hx' : π * m ∈ Ioo 0 (2 * π * m) := ⟨by positivity, by nlinarith [mul_pos hp hm]⟩
  have h1 : ∫ y in (0 : ℝ)..2 * π, (g (((π * m : ℝ) : ℂ) + y * I)).re ≤ 0 := by
    have := intervalIntegral.integral_mono_on (a := 0) (b := 2 * π) (μ := MeasureTheory.volume)
      (by positivity) (hint _ hx') (intervalIntegrable_const (c := (0 : ℝ))) fun y _ => by
      rw [hgre]; have := hpos _ (hs (((π * m : ℝ) : ℂ) + y * I) (by simpa using hx')); have : 0 < 2
        * π * (J (I * (((π * m : ℝ) : ℂ) + y * I) / (2 * π))).im := by positivity
      linarith
    simpa using this
  obtain ⟨d, hd, h2⟩ := hlow (m / (8 * π)) (by positivity)
  set x := min (π * d) (π * m / 4) with hx
  have hx0 : 0 < x := lt_min (by positivity) (by positivity)
  have hxm : x ≤ π * m / 4 := min_le_right _ _
  have hxJ : x ∈ Ioo 0 (2 * π * m) := ⟨hx0, by nlinarith [mul_pos hp hm]⟩
  have h3 : -(2 * π * (m / 4)) ≤ ∫ y in (0 : ℝ)..2 * π, (g ((x : ℂ) + y * I)).re := by
    have := intervalIntegral.integral_mono_on (a := 0) (b := 2 * π) (μ := MeasureTheory.volume)
      (by positivity) (intervalIntegrable_const (c := -(m / 4))) (hint _ hxJ) fun y _ => by
      rw [hgre]
      have h4 := h2 _ (hs ((x : ℂ) + y * I) (by simpa using hxJ)) (by
        rw [hi, div_lt_iff₀ (by positivity)]; simp; nlinarith [min_le_left (π * d) (π * m / 4),
          mul_pos hp hd])
      have h5 : 2 * π * (J (I * ((x : ℂ) + y * I) / (2 * π))).im ≤ 2 * π * (m / (8 * π)) :=
        by gcongr
      have h6 : 2 * π * (m / (8 * π)) = m / 4 := by field_simp; norm_num
      linarith
    have e : -(2 * π * (m / 4)) = -(2 * π * m / 4) := by ring
    rw [e]; simpa using this
  have h7 := mean_shift ordConnected_Ioo hgd hgw hx' hxJ
  nlinarith [mul_pos hp hm, mul_pos (mul_pos hp hp) hm, Real.pi_gt_three]

/-- **Lifts to an annular cover.** A map `E` of the cylinder `A_m` to `Y` that is an isomorphism
of the lower end with a collar of `K` lifts to a map of degree one. -/
theorem AC.lift_LM {K Y : Set ℂ} {P : ℂ → ℂ} {h : ℝ} (A : AC K Y P h) (hKY : Disjoint K Y) {m : ℝ}
    (hm : 0 < m) {E : ℂ → ℂ} (hE : ContinuousOn E (S m)) (hEm : MapsTo E (S m) Y)
    (hEp : ∀ z ∈ S m, E (z + 1) = E z) (hEl : ∀ O, IsOpen O → K ⊆ O → ∃ ε > 0, ∀ z ∈ S m,
        z.im < ε → E z ∈ O)
    (hEi : ∃ ε > 0, ∀ z ∈ S m, ∀ w ∈ S m, z.im < ε → w.im < ε → E z = E w → ∃ n : ℤ, w = z + n)
    (hEo : ∀ t > 0, ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ u ∈ O, u ∉ K → ∃ z ∈ S m, z.im < t ∧ E z = u)
    (hEh : ∃ ε > 0, DifferentiableOn ℂ E (S m ∩ {z | z.im < ε})) : ∃ J, LM J m h ∧ ∀ z ∈ S m,
        P (J z) = E z := by
  obtain ⟨e1, he1, i1⟩ := A.inj
  obtain ⟨e2, he2, i2⟩ := hEi
  obtain ⟨e3, he3, i3⟩ := hEh
  have hh := A.h_pos
  have hYK : ∀ y ∈ Y, y ∉ K := fun y hy h => disjoint_left.1 hKY h hy
  set t₀ := min (e1 / 2) (h / 2) with ht₀
  have ht₀p : 0 < t₀ := lt_min (by positivity) (by positivity)
  have ht₀e : t₀ < e1 := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨O, o1, o2, o3⟩ := A.onto t₀ ht₀p
  obtain ⟨e4, he4, i4⟩ := hEl O o1 o2
  set μ := min (min (min e2 e3) e4) m with hμ
  have hμ0 : 0 < μ := lt_min (lt_min (lt_min he2 he3) he4) hm
  have hμm : μ ≤ m := min_le_right _ _
  have hμ4 : μ ≤ e4 := (min_le_left _ _).trans (min_le_right _ _)
  have hμ2 : μ ≤ e2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hμ3 : μ ≤ e3 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsub : S μ ⊆ S m := S_mono hμm
  set z₀ : ℂ := ((μ / 2 : ℝ) : ℂ) * I with hz₀
  have hz₀m : z₀ ∈ S μ := mid_mem hμ0
  obtain ⟨w₀, hw₀, hw₀t, hPw₀⟩ := o3 (E z₀) (i4 z₀ (hsub hz₀m) (hz₀m.2.trans_le hμ4))
      (hYK _ (hEm (hsub hz₀m)))
  obtain ⟨J, J1, J2, J3, J4⟩ := A.lift _ (convex_S m) E hE hEm z₀ (hsub hz₀m) w₀ hw₀ hPw₀
  -- the image of the low part is low
  have low0 : ∀ z ∈ S μ, (J z).im < t₀ := by
    by_contra! hc
    obtain ⟨z, hz, hzt⟩ := hc
    have hpre : IsPreconnected ((fun z => (J z).im) '' S μ) := (convex_S μ).isPreconnected.image _
        (continuous_im.comp_continuousOn (J1.mono hsub))
    obtain ⟨z', hz', he⟩ := hpre.ordConnected.out ⟨z₀, hz₀m, rfl⟩ ⟨z, hz, rfl⟩ (show t₀ ∈ Icc _ _
        from ⟨by simp only []; rw [J4]; exact hw₀t.le, hzt⟩)
    obtain ⟨w, hw, hwt, hPw⟩ := o3 (E z') (i4 z' (hsub hz') (hz'.2.trans_le hμ4))
        (hYK _ (hEm (hsub hz')))
    obtain ⟨n, hn⟩ := i1 w hw (J z') (J2 (hsub hz')) (hwt.trans ht₀e)
        (by simp only [] at he; rw [he]; exact ht₀e) (by rw [hPw, J3 _ (hsub hz')])
    have h1 := congrArg im hn
    simp only [] at he
    rw [he] at h1; simp at h1; linarith
  have lower : ∀ η > 0, ∃ d > 0, ∀ z ∈ S m, z.im < d → (J z).im ≤ η := fun η hη => by
    obtain ⟨O', q1, q2, q3⟩ := A.onto (min η e1) (lt_min hη he1)
    obtain ⟨e, he, k⟩ := hEl O' q1 q2
    refine ⟨min e μ, lt_min he hμ0, fun z hz hzd => ?_⟩
    have hz' : z ∈ S μ := ⟨hz.1, hzd.trans_le (min_le_right _ _)⟩
    obtain ⟨w, hw, hwt, hPw⟩ := q3 (E z) (k z hz (hzd.trans_le (min_le_left _ _))) (hYK _ (hEm hz))
    obtain ⟨n, hn⟩ := i1 w hw (J z) (J2 hz) (hwt.trans_le (min_le_right _ _)) ((low0 z hz').trans
        ht₀e) (by rw [hPw, J3 _ hz])
    rw [hn]
    simpa using (hwt.trans_le (min_le_left _ _)).le
  have hPn : ∀ w ∈ S h, ∀ n : ℤ, P (w + n) = P w := fun w hw n => by
    have := per_int (f := P) (c := 0) (fun z hz => by rw [A.period z hz, add_zero])
        hw n; rwa [mul_zero, add_zero] at this
  have hEn : ∀ w ∈ S m, ∀ n : ℤ, E (w + n) = E w := fun w hw n => by
    have := per_int (f := E) (c := 0) (fun z hz => by rw [hEp z hz, add_zero]) hw n; rwa
        [mul_zero, add_zero] at this
  -- the degree
  have hz₁ : z₀ + 1 ∈ S μ := by have := add_int_mem hz₀m 1; rwa [Int.cast_one] at this
  obtain ⟨n, hn⟩ := i1 (J z₀) (J2 (hsub hz₀m)) (J (z₀ + 1)) (J2 (hsub hz₁)) ((low0 _ hz₀m).trans
      ht₀e) ((low0 _ hz₁).trans ht₀e) (by
    rw [J3 _ (hsub hz₀m), J3 _ (hsub hz₁), hEp _ (hsub hz₀m)])
  have hadd1 : ∀ z ∈ S m, z + 1 ∈ S m := fun z hz => by have := add_int_mem hz 1; rwa
      [Int.cast_one] at this
  have hper : ∀ z ∈ S m, J (z + 1) = J z + n := A.uniq (convex_S m).isPreconnected (f :=
      fun z => J (z + 1)) (g := fun z => J z + n)
    (J1.comp (by fun_prop) hadd1) (J1.add continuousOn_const) (fun z hz => J2 (hadd1 z hz))
        (fun z hz => by
      rw [J3 _ (hadd1 z hz), hPn _ (J2 hz), J3 z hz, hEp z hz]) (hsub hz₀m) hn
  have hperk : ∀ z ∈ S m, ∀ k : ℤ, J (z + k) = J z + k * n := fun z hz k => per_int (f := J) (c :=
      n) hper hz k
  have hJd : DifferentiableOn ℂ J (S μ) := A.lift_diff (isOpen_S μ) (i3.mono fun z hz => ⟨hsub hz,
      hz.2.trans_le hμ3⟩) (J1.mono hsub) (J2.mono_left hsub) fun z hz => J3 z (hsub hz)
  have hJE : ∀ z ∈ S μ, ∀ w ∈ S μ, ∀ r : ℤ, J w = J z + r → ∃ k : ℤ, w = z + k ∧ r = k * n :=
      fun z hz w hw r hr => by
    obtain ⟨k, hk⟩ := i2 z (hsub hz) w (hsub hw) (hz.2.trans_le hμ2) (hw.2.trans_le hμ2)
        (by rw [← J3 z (hsub hz), ← J3 w (hsub hw), hr, hPn _ (J2 (hsub hz))])
    refine ⟨k, hk, ?_⟩
    rw [hk, hperk z (hsub hz) k] at hr
    have h1 : ((r : ℤ) : ℂ) = ((k * n : ℤ) : ℂ) := by push_cast; linear_combination -hr
    exact_mod_cast h1
  -- the image of the low part is everything low, up to integers
  have hcov : ∀ t > 0, ∃ d > 0, ∀ w ∈ S h, w.im < d → ∃ z ∈ S μ, z.im < t ∧ ∃ k : ℤ, w =
      J z + k := fun t ht => by
    obtain ⟨O', q1, q2, q3⟩ := hEo (min t μ) (lt_min ht hμ0)
    obtain ⟨e, he, k⟩ := A.low O' q1 q2
    refine ⟨min e e1, lt_min he he1, fun w hw hwd => ?_⟩
    obtain ⟨z, hz, hzt, hEz⟩ := q3 (P w) (k w hw (hwd.trans_le (min_le_left _ _)))
        (hYK _ (A.maps hw))
    have hz' : z ∈ S μ := ⟨hz.1, hzt.trans_le (min_le_right _ _)⟩
    exact ⟨z, hz', hzt.trans_le (min_le_left _ _), i1 (J z) (J2 hz) w hw ((low0 z hz').trans ht₀e)
        (hwd.trans_le (min_le_right _ _)) (by rw [J3 z hz, hEz])⟩
  have hopen : ∀ r : ℤ, IsOpen ((fun z => J z + r) '' S μ) := fun r => by
    have hz₂ : z₀ + 1 / 2 ∈ S μ := ⟨by simpa using hz₀m.1, by simpa using hz₀m.2⟩
    refine isOpen_image_of_ne (hJd.add_const _) hz₀m hz₂ (fun he => ?_) (isOpen_S μ) subset_rfl
    obtain ⟨k, hk, -⟩ := hJE z₀ hz₀m _ hz₂ 0 (by push_cast; linear_combination -he)
    have h1 : (1 : ℂ) = ((2 * k : ℤ) : ℂ) := by push_cast; linear_combination 2 * hk
    have h2 : (1 : ℤ) = 2 * k := by exact_mod_cast h1
    omega
  have hn1 : n = 1 := by
    obtain ⟨d, hd, k⟩ := hcov 1 one_pos
    set δ := min d h
    have hδ : 0 < δ := lt_min hd hh
    have hSδ : ∀ w ∈ S δ, w ∈ S h ∧ w.im < d := fun w hw => ⟨S_mono (min_le_right _ _) hw,
        hw.2.trans_le (min_le_left _ _)⟩
    have hdvd : n ∣ 1 := by
      by_contra hnd
      set U : Set ℂ := ⋃ r ∈ {r : ℤ | n ∣ r}, (fun z => J z + r) '' S μ
      set V : Set ℂ := ⋃ r ∈ {r : ℤ | ¬ n ∣ r}, (fun z => J z + r) '' S μ
      have hUV : S δ ⊆ U ∪ V := fun w hw => by
        obtain ⟨z, hz, -, r, hr⟩ := k w (hSδ w hw).1 (hSδ w hw).2
        by_cases h : n ∣ r
        · exact Or.inl (mem_biUnion h ⟨z, hz, hr.symm⟩)
        · exact Or.inr (mem_biUnion h ⟨z, hz, hr.symm⟩)
      have hdis : U ∩ V = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro w ⟨h1, h2⟩
        obtain ⟨r, hr, z, hz, he⟩ := mem_iUnion₂.1 h1
        obtain ⟨r', hr', z', hz', he'⟩ := mem_iUnion₂.1 h2
        obtain ⟨k, -, hk⟩ := hJE z hz z' hz' (r - r')
          (by push_cast; simp only [] at he he'; linear_combination he' - he)
        refine hr' ?_
        have : r' = r - k * n := by omega
        rw [this]; exact dvd_sub hr (dvd_mul_left _ _)
      obtain ⟨w, hw⟩ : (S δ).Nonempty := ⟨_, mid_mem hδ⟩
      have hw1 : w + 1 ∈ S δ := by have := add_int_mem hw 1; rwa [Int.cast_one] at this
      have shift : ∀ w, ∀ r : ℤ, (∃ z ∈ S μ, J z + r = w) → ∀ l : ℤ, w + l ∈ (fun z => J z + (r +
          l : ℤ)) '' S μ := fun w r ⟨z, hz, hr⟩ l =>
        ⟨z, hz, by simp only []; rw [← hr]; push_cast; ring⟩
      rcases isPreconnected_iff_subset_of_disjoint.1 (convex_S δ).isPreconnected U V
          (isOpen_biUnion fun r _ => hopen r) (isOpen_biUnion fun r _ => hopen r) hUV
        (by rw [hdis, inter_empty]) with h | h
      · obtain ⟨r, hr, z, hz, he⟩ := mem_iUnion₂.1 (h hw)
        have h1 := shift w r ⟨z, hz, he⟩ 1
        rw [Int.cast_one] at h1
        have h2 : w + 1 ∈ V := mem_biUnion (show ¬ n ∣ r + 1 from fun h => hnd ((dvd_add_right
            hr).1 h)) h1
        have : w + 1 ∈ U ∩ V := ⟨h hw1, h2⟩
        rw [hdis] at this; exact this
      · obtain ⟨r, hr, z, hz, he⟩ := mem_iUnion₂.1 (h hw)
        have h1 := shift w r ⟨z, hz, he⟩ (-r)
        have h2 : w + (-r : ℤ) ∈ U := mem_biUnion (show n ∣ r + -r by simp) h1
        have : w + (-r : ℤ) ∈ U ∩ V := ⟨h2, h (add_int_mem hw _)⟩
        rw [hdis] at this; exact this
    rcases Int.isUnit_iff.1 (isUnit_of_dvd_one hdvd) with h | h
    · exact h
    · exfalso
      refine no_reverse hμ0 hJd (fun z hz => (J2 (hsub hz)).1)
          (fun z hz => by rw [hper z (hsub hz), h]; push_cast; ring) fun η hη => ?_
      obtain ⟨d, hd, k⟩ := lower η hη
      exact ⟨d, hd, fun z hz => k z (hsub hz)⟩
  refine ⟨J, ⟨J1, J2, fun z hz => by rw [hper z hz, hn1, Int.cast_one], lower, ⟨μ, hμ0,
      fun z hz w hw h1 h2 h3 => ?_⟩, fun t ht => ?_,
    ⟨μ, hμ0, hJd.mono fun z hz => ⟨hz.1.1, hz.2⟩⟩⟩, J3⟩
  · obtain ⟨k, hk, hk'⟩ := hJE z ⟨hz.1, h1⟩ w ⟨hw.1, h2⟩ 0 (by rw [h3]; simp)
    rw [hn1, mul_one] at hk'
    rw [hk, ← hk']; simp
  · obtain ⟨d, hd, k⟩ := hcov t ht
    refine ⟨d, hd, fun w hw hwd => ?_⟩
    obtain ⟨z, hz, hzt, r, hr⟩ := k w hw hwd
    exact ⟨z + r, add_int_mem (hsub hz) r, by simpa using hzt,
        by rw [hperk z (hsub hz) r, hn1, hr]; simp⟩

end MLC.CoverFacts
end

section
open Set Filter Topology Complex Metric Function
open scoped Real ComplexConjugate

namespace MLC.CoverFacts
open MLC.Annul MLC.Harnack MLC.ArmLoop MLC.Cusp MLC.Funnel

/-! ## 6. One step of the pullback -/

lemma simply_S {m : ℝ} (hm : 0 < m) : IsSimplyConnected (S m) := by
  have : ContractibleSpace (S m) := (convex_S m).contractibleSpace ⟨_, mid_mem hm⟩
  unfold IsSimplyConnected; infer_instance

lemma add_one_mem {m : ℝ} {z : ℂ} (hz : z ∈ S m) : z + 1 ∈ S m := by
  have := add_int_mem hz 1; rwa [Int.cast_one] at this

/-- the square root of a function on a cylinder without zeros -/
lemma exists_root {m : ℝ} (hm : 0 < m) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (S m))
    (h0 : ∀ z ∈ S m, G z ≠ 0) (hp : ∀ z ∈ S m, G (z + 1) = G z) :
    ∃ (R : ℂ → ℂ) (τ : ℂ),
      DifferentiableOn ℂ R (S m) ∧
        (∀ z ∈ S m, R z ^ 2 = G z) ∧ (τ = 1 ∨ τ = -1) ∧ ∀ z ∈ S m, R (z + 1) = τ * R z :=
  by
  obtain ⟨L, hL, hLe⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp (simply_S hm) (isOpen_S m) hG.continuousOn
      (by rintro ⟨z, hz, h⟩; exact h0 z hz h)
  have hLe : ∀ z ∈ S m, exp (L z) = G z := fun z hz => hLe hz
  have hsq : ∀ z ∈ S m, exp (L z / 2) ^ 2 = G z := fun z hz => by
    rw [← exp_natCast_mul, ← hLe z hz]; congr 1; push_cast; ring
  have hc : ∀ z ∈ S m, ∀ w ∈ S m, L (z + 1) - L z = L (w + 1) - L w := fun z hz w hw =>
    const_of_exp_eq_one (f := fun z => L (z + 1) - L z) (convex_S m).isPreconnected
      ((hL.comp (by fun_prop) fun z hz => add_one_mem hz).sub hL)
      (fun z hz => by
        rw [exp_sub, hLe _ (add_one_mem hz), hLe z hz, hp z hz, div_self (h0 z hz)])
      hz hw
  set z₀ : ℂ := ((m / 2 : ℝ) : ℂ) * I
  have hz₀ : z₀ ∈ S m := mid_mem hm
  set k := L (z₀ + 1) - L z₀ with hk
  have hk1 : exp (k / 2) ^ 2 = 1 := by
    rw [← exp_natCast_mul,
      show ((2 : ℕ) : ℂ) * (k / 2) = L (z₀ + 1) - L z₀ by rw [← hk]; push_cast; ring,
      exp_sub, hLe _ (add_one_mem hz₀), hLe _ hz₀, hp _ hz₀, div_self (h0 _ hz₀)]
  refine
    ⟨fun z => exp (L z / 2), exp (k / 2), ?_, hsq,
      sq_eq_sq_iff_eq_or_eq_neg.1 (hk1.trans (one_pow 2).symm), fun z hz => ?_⟩
  · exact
      differentiableOn_of_lift (p := fun u => u ^ 2) (isOpen_S m) hG
        (continuous_exp.comp_continuousOn (hL.div_const _)) hsq fun z hz =>
        ⟨2 * exp (L z / 2), mul_ne_zero two_ne_zero (exp_ne_zero _), by
          simpa using hasStrictDerivAt_pow 2 (exp (L z / 2))⟩
  · have := hc z hz z₀ hz₀
    rw [← hk] at this
    have h2 : L (z + 1) / 2 = k / 2 + L z / 2 := by linear_combination this / 2
    change exp (L (z + 1) / 2) = exp (k / 2) * exp (L z / 2)
    rw [h2, exp_add]

variable {c : ℂ} {φ : ℂ ≃ₜ ℂ}

lemma F_cont (c : ℂ) (φ : ℂ ≃ₜ ℂ) : Continuous fun w => f c (φ w) := by
  have : Continuous (f c) := by unfold f; fun_prop
  exact this.comp φ.continuous

lemma F_nbhd {K : Set ℂ} {O : Set ℂ} (hO : IsOpen O) (h : ∀ u, f c (φ u) ∈ K → u ∈ O) :
    ∃ O', IsOpen O' ∧ K ⊆ O' ∧ ∀ u, f c (φ u) ∈ O' → u ∈ O :=
  by
  have h1 : IsClosedMap fun w => f c (φ w) :=
    ((Height.isProperMap_f c).comp φ.isProperMap).isClosedMap
  refine
    ⟨((fun w => f c (φ w)) '' Oᶜ)ᶜ, (h1 _ hO.isClosed_compl).isOpen_compl, ?_, fun u hu =>
      by_contra fun h => hu ⟨u, h, rfl⟩⟩
  rintro x hx ⟨u, hu, rfl⟩; exact hu (h u hx)

lemma F_eq {u v : ℂ} : f c (φ u) = f c (φ v) ↔ φ u = φ v ∨ φ u = -φ v := by
  unfold f; rw [add_left_inj, sq_eq_sq_iff_eq_or_eq_neg]

/-- `φ` is holomorphic where `f_c ∘ φ` is, away from `0` -/
lemma phi_analytic {w : ℂ} (h : AnalyticAt ℂ (fun w => f c (φ w)) w) (h0 : φ w ≠ 0) :
    AnalyticAt ℂ φ w :=
  by
  obtain ⟨U, hU, hUo, hwU⟩ :=
    _root_.mem_nhds_iff.1
      (h.eventually_analyticAt.and (φ.continuous.continuousAt.eventually_ne h0))
  refine DifferentiableOn.analyticAt (s := U) ?_ (hUo.mem_nhds hwU)
  refine
    differentiableOn_of_lift (p := f c) (f := fun w => f c (φ w)) hUo
      (fun z hz => (hU hz).1.differentiableAt.differentiableWithinAt)
      φ.continuous.continuousOn (fun _ _ => rfl) fun z hz =>
      ⟨2 * φ z, mul_ne_zero two_ne_zero (hU hz).2, ?_⟩
  have := (hasStrictDerivAt_pow 2 (φ z)).add_const c
  have h2 : HasStrictDerivAt (f c) (((2 : ℕ) : ℂ) * φ z ^ (2 - 1)) (φ z) := this
  simpa using h2

/-- where `φ` is holomorphic, a continuous map `E` is holomorphic if `φ ∘ E` is -/
lemma diff_of_phi {U : Set ℂ} (hU : IsOpen U) {E : ℂ → ℂ} (hE : ContinuousOn E U)
    (hN : ∀ z ∈ U, AnalyticAt ℂ φ (E z)) {R : ℂ → ℂ} (hR : DifferentiableOn ℂ R U)
    (he : ∀ z ∈ U, φ (E z) = R z) : DifferentiableOn ℂ E U :=
  by
  have ho : IsOpen {w | AnalyticAt ℂ φ w} := isOpen_analyticAt ℂ φ
  have hd : DifferentiableOn ℂ φ {w | AnalyticAt ℂ φ w} := fun w hw =>
    (AnalyticAt.differentiableAt hw).differentiableWithinAt
  exact
    differentiableOn_of_lift hU hR hE he fun z hz =>
      ⟨_, MLC.Koebe.deriv_ne_zero_of_injOn ho hd φ.injective.injOn (hN z hz),
        (hN z hz).hasStrictDerivAt⟩

/-- the data of a step: `F = f_c ∘ φ` maps `K₁` to `K₂`, and `Y` contains its preimage -/
structure StepD (c : ℂ) (φ : ℂ ≃ₜ ℂ) (K₁ K₂ Y : Set ℂ) (P P' : ℂ → ℂ) (h h' : ℝ) : Prop where
  A : AC K₁ Y P h
  A' : AC K₂ Y P' h'
  compact : IsCompact K₁
  disj : Disjoint K₁ Y
  disj' : Disjoint K₂ Y
  back : ∀ u, f c (φ u) ∈ Y → u ∈ Y
  cv : c ∉ Y
  maps : ∀ u ∈ K₁, f c (φ u) ∈ K₂
  hol : ∀ u ∈ K₁, AnalyticAt ℂ φ u

variable {K₁ K₂ Y : Set ℂ} {P P' : ℂ → ℂ} {h h' : ℝ} (D : StepD c φ K₁ K₂ Y P P' h h')
include D
namespace StepD

lemma root :
    ∃ (R : ℂ → ℂ) (τ : ℂ),
      DifferentiableOn ℂ R (S h') ∧
        (∀ z ∈ S h', f c (R z) = P' z) ∧
          (∀ z ∈ S h', R z ≠ 0) ∧ (τ = 1 ∨ τ = -1) ∧ ∀ z ∈ S h', R (z + 1) = τ * R z :=
  by
  have h0 : ∀ z ∈ S h', P' z - c ≠ 0 := fun z hz h =>
    D.cv (by rw [← sub_eq_zero.1 h]; exact D.A'.maps hz)
  obtain ⟨R, τ, r1, r2, r3, r4⟩ :=
    exists_root D.A'.h_pos (G := fun z => P' z - c) (D.A'.diff.sub_const c) h0 fun z hz =>
      by rw [D.A'.period z hz]
  exact
    ⟨R, τ, r1, fun z hz => by unfold f; rw [r2 z hz]; ring, fun z hz h =>
      h0 z hz (by rw [← r2 z hz, h]; ring), r3, r4⟩

/-- **The step at the critical point**: the double cover -/
theorem two (hpre : ∀ u, f c (φ u) ∈ K₂ → u ∈ K₁) : ∃ J, LM J (h' / 2) h ∧ (∀ z ∈ S (h' / 2),
    f c (φ (P (J z))) = P' (2 * z)) ∧ ((∀ u, AnalyticAt ℂ φ u) → DifferentiableOn ℂ J (S (h' /
    2))) := by
  obtain ⟨R, τ, r1, r2, r3, r4, r5⟩ := D.root
  have hh' := D.A'.h_pos
  have hi' : ∀ z : ℂ, (2 * z).im = 2 * z.im := fun z => by simp
  have hi : ∀ z : ℂ, (z / 2).im = z.im / 2 := fun z => by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ)
      by norm_num, div_ofReal_im]
  have hF : ∀ v ∈ S h', f c (φ (φ.symm (R v))) = P' v := fun v hv => by rw [φ.apply_symm_apply,
      r2 v hv]
  have hF' : ∀ v ∈ S h', f c (φ (φ.symm (-R v))) = P' v :=
    fun v hv => by rw [φ.apply_symm_apply, ← r2 v hv]; unfold f; ring
  have hYK : ∀ v ∈ S h', P' v ∉ K₂ := fun v hv h => disjoint_left.1 D.disj' h (D.A'.maps hv)
  have near : ∀ O, IsOpen O → K₁ ⊆ O → ∃ ε > 0, ∀ v ∈ S h', v.im < ε → φ.symm (R v)
      ∈ O ∧ φ.symm (-R v) ∈ O := fun O hO hKO => by
    obtain ⟨O', q1, q2, q3⟩ := F_nbhd (c := c) (φ := φ) (K := K₂) hO fun u hu => hKO (hpre u hu)
    obtain ⟨ε, hε, k⟩ := D.A'.low O' q1 q2
    exact ⟨ε, hε, fun v hv h => ⟨q3 _ (by rw [hF v hv]; exact k v hv h),
        q3 _ (by rw [hF' v hv]; exact k v hv h)⟩⟩
  -- preimages near `K₁`
  have back : ∀ t > 0, ∃ O, IsOpen O ∧ K₁ ⊆ O ∧ ∀ u ∈ O, u ∉ K₁ → ∃ v ∈ S h', v.im < t ∧ (φ u =
      R v ∨ φ u = -R v) := fun t ht => by
    obtain ⟨O, q1, q2, q3⟩ := D.A'.onto t ht
    refine ⟨(fun u => f c (φ u)) ⁻¹' O, q1.preimage (F_cont c φ), fun u hu => q2 (D.maps u hu),
        fun u hu huK => ?_⟩
    obtain ⟨v, hv, hvt, he⟩ := q3 _ hu fun h => huK (hpre u h)
    refine ⟨v, hv, hvt, ?_⟩
    rw [← hF v hv] at he
    have := F_eq.1 he.symm
    rwa [φ.apply_symm_apply] at this
  obtain ⟨e, he, i1⟩ := D.A'.inj
  -- the sign
  have hτ : τ = -1 := by
    refine r4.resolve_left fun hτ1 => ?_
    set μ := min e h' with hμ
    have hμ0 : 0 < μ := lt_min he hh'
    have hsub : S μ ⊆ S h' := S_mono (min_le_right _ _)
    obtain ⟨O, q1, q2, q3⟩ := back μ hμ0
    obtain ⟨d, hd, k⟩ := D.A.low O q1 q2
    set δ := min d h with hδ
    have hδ0 : 0 < δ := lt_min hd D.A.h_pos
    have hsubδ : S δ ⊆ S h := S_mono (min_le_right _ _)
    have hC : IsPreconnected (P '' S δ) := (convex_S δ).isPreconnected.image _
        (D.A.diff.continuousOn.mono hsubδ)
    obtain ⟨O₃, p1, p2, p3⟩ := D.A.onto δ hδ0
    obtain ⟨e', he', k'⟩ := near O₃ p1 p2
    have hopen : IsOpen (R '' S μ) := by
      have hz₀ : (((μ / 2 : ℝ) : ℂ) * I) ∈ S μ := mid_mem hμ0
      have hz₁ : (((μ / 2 : ℝ) : ℂ) * I) + 1 / 2 ∈ S μ := ⟨by simpa using hz₀.1, by simpa using
          hz₀.2⟩
      refine isOpen_image_of_ne (r1.mono hsub) hz₀ hz₁ (fun h => ?_) (isOpen_S μ) subset_rfl
      obtain ⟨n, hn⟩ := i1 _ (hsub hz₀) _ (hsub hz₁) (hz₀.2.trans_le (min_le_left _ _))
          (hz₁.2.trans_le (min_le_left _ _)) (by rw [← r2 _ (hsub hz₀), ← r2 _ (hsub hz₁), h])
      have h1 : (1 : ℂ) = ((2 * n : ℤ) : ℂ) := by push_cast; linear_combination 2 * hn
      have h2 : (1 : ℤ) = 2 * n := by exact_mod_cast h1
      omega
    set v₀ : ℂ := ((min e' h' / 2 : ℝ) : ℂ) * I
    have hv₀ : v₀ ∈ S (min e' h') := mid_mem (lt_min he' hh')
    have hv₀' : v₀ ∈ S h' := S_mono (min_le_right _ _) hv₀
    obtain ⟨m1, m2⟩ := k' v₀ hv₀' (hv₀.2.trans_le (min_le_left _ _))
    have inC : ∀ u ∈ O₃, f c (φ u) = P' v₀ → u ∈ P '' S δ := fun u hu h => by
      obtain ⟨z, hz, hzt, rfl⟩ := p3 u hu fun h' => hYK v₀ hv₀' (h ▸ D.maps u h')
      exact ⟨z, ⟨hz.1, hzt⟩, rfl⟩
    have m1' := inC _ m1 (hF v₀ hv₀')
    have m2' := inC _ m2 (hF' v₀ hv₀')
    have cov : ∀ u ∈ P '' S δ, φ u ∈ R '' S μ ∨ -φ u ∈ R '' S μ := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨v, hv, hvt, h | h⟩ := q3 (P z) (k z (hsubδ hz) (hz.2.trans_le (min_le_left _ _)))
          fun h => disjoint_left.1 D.disj h (D.A.maps (hsubδ hz))
      · exact Or.inl ⟨v, ⟨hv.1, hvt⟩, h.symm⟩
      · exact Or.inr ⟨v, ⟨hv.1, hvt⟩, by rw [h, neg_neg]⟩
    have hR1 : ∀ v ∈ S h', ∀ n : ℤ, R (v + n) = R v := fun v hv n => by
      have := per_int (f := R) (c := 0) (fun z hz => by rw [r5 z hz, hτ1, one_mul, add_zero])
          hv n; rwa [mul_zero, add_zero] at this
    have nn : ∀ v ∈ S μ, ∀ w ∈ S μ, R v ≠ -R w := fun v hv w hw h => by
      obtain ⟨n, hn⟩ := i1 v (hsub hv) w (hsub hw) (hv.2.trans_le (min_le_left _ _))
          (hw.2.trans_le (min_le_left _ _)) (by
        rw [← r2 v (hsub hv), ← r2 w (hsub hw), h]; unfold f; ring)
      rw [hn, hR1 v (hsub hv) n] at h
      exact r3 v (hsub hv) (by linear_combination h / 2)
    obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ : (∃ x ∈ P '' S δ, φ x ∈ R '' S μ) ∧ ∃ y ∈ P '' S δ,
        -φ y ∈ R '' S μ := by
      rcases cov _ m1' with h | h
      · exact ⟨⟨_, m1', h⟩, _, m2', by rw [φ.apply_symm_apply] at h ⊢; rwa [neg_neg]⟩
      · exact ⟨⟨_, m2', by rw [φ.apply_symm_apply] at h ⊢; exact h⟩, _, m1', h⟩
    obtain ⟨u₁, h6, h7, h8⟩ := hC {u | φ u ∈ R '' S μ} {u | -φ u ∈ R '' S μ} (hopen.preimage
        φ.continuous) (hopen.preimage φ.continuous.neg) (fun u hu => cov u hu)
      ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
    obtain ⟨v1, hv1, e1⟩ := h7
    obtain ⟨v2, hv2, e2⟩ := h8
    exact nn v1 hv1 v2 hv2 (by rw [e1, e2, neg_neg])
  have r5' : ∀ v ∈ S h', R (v + 1) = -R v := fun v hv => by rw [r5 v hv, hτ, neg_one_mul]
  have r6 : ∀ z ∈ S (h' / 2), ∀ n : ℤ, R (2 * (z + n)) = R (2 * z) := fun z hz n => by
    have := per_int (f := fun z => R (2 * z)) (c := 0) (fun z hz => by
      rw [show 2 * (z + 1) = 2 * z + 1 + 1 by ring, r5' _ (add_one_mem (two_mem hz)),
          r5' _ (two_mem hz), neg_neg, add_zero]) hz n
    simpa using this
  have hEc : ContinuousOn (fun z => φ.symm (R (2 * z))) (S (h' / 2)) :=
      φ.symm.continuous.comp_continuousOn (r1.continuousOn.comp (by fun_prop) fun z hz => two_mem
      hz)
  have hRd : DifferentiableOn ℂ (fun z => R (2 * z)) (S (h' / 2)) := r1.comp (by fun_prop)
      fun z hz => two_mem hz
  have hlow : ∀ O, IsOpen O → K₁ ⊆ O → ∃ ε > 0, ∀ z ∈ S (h' / 2), z.im < ε → φ.symm (R (2 * z))
      ∈ O := fun O hO hKO => by
    obtain ⟨ε, hε, k⟩ := near O hO hKO
    exact ⟨ε / 2, by positivity, fun z hz h => (k _ (two_mem hz) (by rw [hi']; linarith)).1⟩
  obtain ⟨J, hJ, hJe⟩ := D.A.lift_LM D.disj (m := h' / 2) (by positivity) (E := fun z => φ.symm (R
      (2 * z))) hEc
    (fun z hz => D.back _ (by rw [hF _ (two_mem hz)]; exact D.A'.maps (two_mem hz)))
    (fun z hz => by have := r6 z hz 1; rw [Int.cast_one] at this; rw [this]) hlow
    ⟨e / 2, by positivity, fun z hz w hw h1 h2 h3 => by
      have h4 : R (2 * z) = R (2 * w) := φ.symm.injective h3
      obtain ⟨n, hn⟩ := i1 _ (two_mem hz) _ (two_mem hw) (by rw [hi']; linarith)
          (by rw [hi']; linarith) (by rw [← r2 _ (two_mem hz), ← r2 _ (two_mem hw), h4])
      rcases Int.even_or_odd' n with ⟨k, hk | hk⟩
      · exact ⟨k, by rw [hk] at hn; push_cast at hn; linear_combination hn / 2⟩
      · exfalso
        have h5 : 2 * w = 2 * (z + k) + 1 := by rw [hn, hk]; push_cast; ring
        rw [h5, r5' _ (two_mem (add_int_mem hz k)), r6 z hz k] at h4
        exact r3 _ (two_mem hz) (by linear_combination h4 / 2)⟩
    (fun t ht => by
      obtain ⟨O, q1, q2, q3⟩ := back (2 * t) (by positivity)
      refine ⟨O, q1, q2, fun u hu huK => ?_⟩
      obtain ⟨v, hv, hvt, h | h⟩ := q3 u hu huK
      · exact ⟨v / 2, half_mem hv, by rw [hi]; linarith, by rw [mul_div_cancel₀ _ (two_ne_zero'
          ℂ), ← h, φ.symm_apply_apply]⟩
      · refine ⟨(v + 1) / 2, half_mem (add_one_mem hv), by rw [hi]; simp; linarith, ?_⟩
        rw [mul_div_cancel₀ _ (two_ne_zero' ℂ), r5' v hv, ← h, φ.symm_apply_apply])
    (by
      obtain ⟨ε, hε, k⟩ := hlow {u | AnalyticAt ℂ φ u} (isOpen_analyticAt ℂ φ) D.hol
      exact ⟨ε, hε, diff_of_phi ((isOpen_S _).inter (isOpen_lt continuous_im continuous_const))
          (hEc.mono inter_subset_left) (fun z hz => k z hz.1 hz.2) (hRd.mono inter_subset_left)
        fun z _ => φ.apply_symm_apply _⟩)
  refine ⟨J, hJ, fun z hz => by rw [hJe z hz, hF _ (two_mem hz)], fun hφ => D.A.lift_diff
      (isOpen_S _) ?_ hJ.cont hJ.maps hJe⟩
  exact diff_of_phi (isOpen_S _) hEc (fun z _ => hφ _) hRd fun z _ => φ.apply_symm_apply _

/-- **The step away from the critical point** -/
theorem one (hpre : ∀ u, f c (φ u) ∈ K₂ → u ∈ K₁ ∨ φ.symm (-φ u) ∈ K₁) (hdis : ∀ u ∈ K₁,
    φ.symm (-φ u) ∉ K₁) :
    ∃ J, LM J h' h ∧ (∀ z ∈ S h', f c (φ (P (J z))) = P' z) ∧ ((∀ u, AnalyticAt ℂ φ u)
        → DifferentiableOn ℂ J (S h')) := by
  have hh' := D.A'.h_pos
  set ι : ℂ → ℂ := fun u => φ.symm (-φ u) with hι
  have hιc : Continuous ι := φ.symm.continuous.comp φ.continuous.neg
  have hιι : ∀ u, ι (ι u) = u := fun u => by simp [hι]
  -- the two disjoint neighborhoods
  obtain ⟨U, V, u1, u2, u3, u4, u5⟩ := SeparatedNhds.of_isCompact_isCompact D.compact
      (D.compact.image hιc) (disjoint_left.2 (by rintro _ h ⟨u, hu, rfl⟩; exact hdis u hu h))
  set O1 : Set ℂ := U ∩ ι ⁻¹' V with hO1
  have o1 : IsOpen O1 := u1.inter (u2.preimage hιc)
  have o2 : IsOpen (ι ⁻¹' O1) := o1.preimage hιc
  have o3 : K₁ ⊆ O1 := fun u hu => ⟨u3 hu, u4 ⟨u, hu, rfl⟩⟩
  have o4 : ∀ u ∈ O1, ι u ∉ O1 := fun u hu h => disjoint_left.1 u5 h.1 hu.2
  obtain ⟨O', q1, q2, q3⟩ := F_nbhd (c := c) (φ := φ) (K := K₂) (o1.union o2) fun u hu => (hpre u
      hu).imp (fun h => o3 h) fun h => o3 h
  obtain ⟨e0, he0, k0⟩ := D.A'.low O' q1 q2
  set μ := min e0 h' with hμ
  have hμ0 : 0 < μ := lt_min he0 hh'
  have hsub : S μ ⊆ S h' := S_mono (min_le_right _ _)
  have hz₀ : (((μ / 2 : ℝ) : ℂ) * I) ∈ S μ := mid_mem hμ0
  set z₀ : ℂ := ((μ / 2 : ℝ) : ℂ) * I
  -- the root with the right sign
  obtain ⟨R, τ, r1, r2, r3, r4, r5, r6⟩ : ∃ (R : ℂ → ℂ) (τ : ℂ), DifferentiableOn ℂ R (S h')
      ∧ (∀ z ∈ S h', f c (R z) = P' z) ∧ (∀ z ∈ S h', R z ≠ 0) ∧ (τ = 1 ∨ τ = -1) ∧
      (∀ z ∈ S h', R (z + 1) = τ * R z) ∧ φ.symm (R z₀) ∈ O1 := by
    obtain ⟨R, τ, r1, r2, r3, r4, r5⟩ := D.root
    rcases q3 (φ.symm (R z₀)) (by
        rw [φ.apply_symm_apply, r2 _ (hsub hz₀)]
        exact k0 _ (hsub hz₀) (hz₀.2.trans_le (min_le_left _ _))) with h | h
    · exact ⟨R, τ, r1, r2, r3, r4, r5, h⟩
    · refine ⟨fun z => -R z, τ, r1.neg, fun z hz => by rw [← r2 z hz]; unfold f; ring,
        fun z hz => neg_ne_zero.2 (r3 z hz), r4, fun z hz => by simp only []; rw [r5 z hz]; ring,
        ?_⟩
      have h' : φ.symm (-φ (φ.symm (R z₀))) ∈ O1 := h
      rwa [φ.apply_symm_apply] at h'
  set E : ℂ → ℂ := fun z => φ.symm (R z) with hE
  have hφE : ∀ z, φ (E z) = R z := fun z => φ.apply_symm_apply _
  have hF : ∀ v ∈ S h', f c (φ (E v)) = P' v := fun v hv => by rw [hφE, r2 v hv]
  have hEc : ContinuousOn E (S h') := φ.symm.continuous.comp_continuousOn r1.continuousOn
  have hEO : ∀ z ∈ S μ, E z ∈ O1 := fun z hz => by
    have h1 : IsPreconnected (E '' S μ) := (convex_S μ).isPreconnected.image _ (hEc.mono hsub)
    refine h1.subset_left_of_subset_union o1 o2 (disjoint_left.2 fun u hu h => o4 u hu h)
        ?_ ⟨E z₀, mem_image_of_mem _ hz₀, r6⟩ (mem_image_of_mem _ hz)
    rintro _ ⟨v, hv, rfl⟩
    exact q3 _ (by rw [hF v (hsub hv)]; exact k0 v (hsub hv) (hv.2.trans_le (min_le_left _ _)))
  have hτ : τ = 1 := r4.resolve_right fun h => by
    have h1 := hEO _ (add_one_mem hz₀)
    have h2 : E (z₀ + 1) = ι (E z₀) := by simp only [hE, hι]; rw [r5 _ (hsub hz₀), h, neg_one_mul,
        φ.apply_symm_apply]
    rw [h2] at h1; exact o4 _ (hEO _ hz₀) h1
  have hlow : ∀ O, IsOpen O → K₁ ⊆ O → ∃ ε > 0, ∀ z ∈ S h', z.im < ε → E z ∈ O := fun O hO hKO => by
    obtain ⟨O'', s1, s2, s3⟩ := F_nbhd (c := c) (φ := φ) (K := K₂) ((hO.inter o1).union o2)
        fun u hu => (hpre u hu).imp (fun h => ⟨hKO h, o3 h⟩) fun h => o3 h
    obtain ⟨ε, hε, k⟩ := D.A'.low O'' s1 s2
    refine ⟨min ε μ, lt_min hε hμ0, fun z hz h => ?_⟩
    have h1 := hEO z ⟨hz.1, h.trans_le (min_le_right _ _)⟩
    rcases s3 (E z) (by rw [hF z hz]; exact k z hz (h.trans_le (min_le_left _ _))) with h2 | h2
    · exact h2.1
    · exact absurd h2 (o4 _ h1)
  obtain ⟨e, he, i1⟩ := D.A'.inj
  obtain ⟨J, hJ, hJe⟩ := D.A.lift_LM D.disj hh' hEc (fun z hz => D.back _ (by
      rw [hF z hz]; exact D.A'.maps hz))
    (fun z hz => by simp only [hE]; rw [r5 z hz, hτ, one_mul]) hlow
    ⟨e, he, fun z hz w hw h1 h2 h3 => i1 z hz w hw h1 h2 (by rw [← hF z hz, ← hF w hw, h3])⟩
    (fun t ht => by
      obtain ⟨O, s1, s2, s3⟩ := D.A'.onto (min t μ) (lt_min ht hμ0)
      refine ⟨(fun u => f c (φ u)) ⁻¹' O ∩ O1, (s1.preimage (F_cont c φ)).inter o1,
          fun u hu => ⟨s2 (D.maps u hu), o3 hu⟩, fun u hu huK => ?_⟩
      obtain ⟨v, hv, hvt, h1⟩ := s3 _ hu.1 fun h => (hpre u h).elim huK fun h => o4 u hu.2 (o3 h)
      have hvμ : v ∈ S μ := ⟨hv.1, hvt.trans_le (min_le_right _ _)⟩
      refine ⟨v, hv, hvt.trans_le (min_le_left _ _), ?_⟩
      rw [← hF v hv] at h1
      rcases F_eq.1 h1 with h | h
      · exact φ.injective h
      · exfalso
        refine o4 u hu.2 ?_
        have : ι u = E v := by simp only [hι]; rw [← h, φ.symm_apply_apply]
        rw [this]; exact hEO v hvμ)
    (by
      obtain ⟨ε, hε, k⟩ := hlow {u | AnalyticAt ℂ φ u} (isOpen_analyticAt ℂ φ) D.hol
      exact ⟨ε, hε, diff_of_phi ((isOpen_S _).inter (isOpen_lt continuous_im continuous_const))
          (hEc.mono inter_subset_left) (fun z hz => k z hz.1 hz.2) (r1.mono inter_subset_left)
        fun z _ => hφE z⟩)
  refine ⟨J, hJ, fun z hz => by rw [hJe z hz, hF z hz], fun hφ => D.A.lift_diff (isOpen_S _)
      ?_ hJ.cont hJ.maps hJe⟩
  exact diff_of_phi (isOpen_S _) hEc (fun z _ => hφ _) r1 fun z _ => hφE z

end StepD
end MLC.CoverFacts
end

section
open Set Filter Topology Complex Metric Function
open scoped Real ComplexConjugate

namespace MLC.CoverFacts
open MLC.Annul MLC.Harnack MLC.ArmLoop MLC.Cusp MLC.Funnel

/-! ## 7. The pullbacks -/

lemma LM.id {h : ℝ} (_ : 0 < h) : LM (fun z => z) h h :=
  ⟨continuousOn_id, fun _ hz => hz, fun _ _ => rfl, fun η hη => ⟨η, hη, fun _ _ h => h.le⟩,
    ⟨1, one_pos, fun _ _ _ _ _ _ h => h⟩, fun t ht =>
    ⟨t, ht, fun w hw h => ⟨w, hw, h, rfl⟩⟩, ⟨1, one_pos, differentiableOn_id⟩⟩

lemma LM.toHol {J : ℂ → ℂ} {m h : ℝ} (A : LM J m h) (hJ : DifferentiableOn ℂ J (S m)) :
    Hol J m h :=
  ⟨hJ, A.period, A.maps, A.lower⟩

lemma orb_zero {F : ℂ → ℂ} {x y : ℂ} {U : Set ℂ} (e : F x = y) (hy : y ∈ U) :
    F^[0] x ∈ F ⁻¹' U := by rw [iterate_zero, mem_preimage, id, e]; exact hy

lemma orb_succ {F : ℂ → ℂ} {x y : ℂ} (e : F x = y) (l : ℕ) : F^[l + 1] x = F^[l] y := by
  rw [iterate_succ_apply, e]

variable {c : ℂ} {φ : ℂ ≃ₜ ℂ} {p : ℕ} {κ ε : ℝ} {K : ℕ → Set ℂ}

/-- The step at `K i` for a planar pair -/
lemma step_of (H : Pseudo.PlanarPair c φ p κ ε K) (hp : 2 ≤ p) {i : ℕ} (hi : i < p)
    {P P' : ℂ → ℂ} {h h' : ℝ} (A : AC (K i) (ball 0 8 \ ⋃ j ∈ Iio p, K j) P h)
    (A' : AC (K (i + 1)) (ball 0 8 \ ⋃ j ∈ Iio p, K j) P' h') :
    StepD c φ (K i) (K (i + 1)) (ball 0 8 \ ⋃ j ∈ Iio p, K j) P P' h h' :=
  by
  have hst : ∀ j < p, ∀ u ∈ K j, f c (φ u) ∈ K (j + 1) := fun j hj u hu =>
    H.cycle.step j hj ▸ ⟨u, hu, rfl⟩
  have hd : ∀ j < p, Disjoint (K j) (ball 0 8 \ ⋃ j ∈ Iio p, K j) := fun j hj =>
    disjoint_left.2 fun x hx h => h.2 (mem_biUnion (show j ∈ Iio p from hj) hx)
  have hd' : ∀ j ≤ p, Disjoint (K j) (ball 0 8 \ ⋃ j ∈ Iio p, K j) := fun j hj =>
    by
    rcases hj.lt_or_eq with h | rfl
    · exact hd j h
    · rw [H.cycle.cyc]; exact hd 0 (by omega)
  refine
    ⟨A, A', H.cycle.compact i hi, hd i hi, hd' _ hi, fun u hu =>
      ⟨H.dom (subset_closure hu.1), fun h => ?_⟩, fun h => ?_, hst i hi, fun u hu => ?_⟩
  · obtain ⟨j, hj, huj⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hd' _ (Nat.succ_le_of_lt hj)) (hst j hj u huj) hu
  · refine disjoint_left.1 (hd 1 (by omega)) ?_ h
    have := hst 0 (by omega) 0 H.cycle.zero_mem
    rw [H.fix] at this; simpa [f] using this
  · by_cases h0 : φ u = 0
    · have : u = 0 := φ.injective (h0.trans H.fix.symm)
      rw [this]; exact H.holo
    · exact phi_analytic (H.cycle.holo i hi u hu) h0

/--
**The pullbacks of the annular covers** by the iterates of `F = f_c ∘ φ`, before the change of the
complex structure
-/
theorem exists_lifts (H : Pseudo.PlanarPair c φ p κ ε K) (hp : 2 ≤ p) {P : ℕ → ℂ → ℂ}
    {h : ℕ → ℝ} (A : ∀ i < p, AC (K i) (ball 0 8 \ ⋃ j ∈ Iio p, K j) (P i) (h i)) :
    ∃ G : ℕ → ℂ → ℂ,
      ∀ i < p,
        LM (G i) (h 0 / deg i) (h i) ∧
          (∀ z ∈ S (h 0 / deg i),
              ∀ l < p - i,
                (fun w => f c (φ w))^[l] (P i (G i z)) ∈
                  (fun w => f c (φ w)) ⁻¹' ball 0 8) ∧
            (∀ z ∈ S (h 0 / deg i),
                (fun w => f c (φ w))^[p - i] (P i (G i z)) = P 0 (deg i * z)) ∧
              ((∀ u, AnalyticAt ℂ φ u) → DifferentiableOn ℂ (G i) (S (h 0 / deg i))) :=
  by
  set F : ℂ → ℂ := fun w => f c (φ w) with hF
  have hp0 : 0 < p := by
    omega
      -- the covers with `p` read as `0`
  set r : ℕ → ℕ := fun i => if i = p then 0 else i with hr
  have hrp : r p = 0 := ite_eq_left rfl
  have hri : ∀ i < p, r i = i := fun i hi => ite_eq_right hi.ne
  have A' : ∀ i ≤ p, AC (K i) (ball 0 8 \ ⋃ j ∈ Iio p, K j) (P (r i)) (h (r i)) :=
    fun i hi => by
    rcases hi.lt_or_eq with h | rfl
    · rw [hri i h]; exact A i h
    · rw [hrp, H.cycle.cyc]; exact A 0 hp0
  have hS :
    ∀ i < p,
      StepD c φ (K i) (K (i + 1)) (ball 0 8 \ ⋃ j ∈ Iio p, K j) (P i) (P (r (i + 1))) (h i)
        (h (r (i + 1))) :=
    fun i hi => step_of H hp hi (A i hi) (A' _ hi)
  have key :
    ∀ k i,
      1 ≤ i →
        i + k = p →
          ∃ J,
            LM J (h 0) (h (r i)) ∧
              (∀ z ∈ S (h 0), ∀ l < k, F^[l] (P (r i) (J z)) ∈ F ⁻¹' ball 0 8) ∧
                (∀ z ∈ S (h 0), F^[k] (P (r i) (J z)) = P 0 z) ∧
                  ((∀ u, AnalyticAt ℂ φ u) → DifferentiableOn ℂ J (S (h 0))) :=
    by
    intro k
    induction k with
    | zero =>
      intro i _ hi
      have : i = p := by omega
      subst this
      rw [hrp]
      exact
        ⟨_, LM.id (A 0 hp0).h_pos, fun _ _ l hl => absurd hl (by omega), fun _ _ => rfl,
          fun _ => differentiableOn_id⟩
    | succ k ih =>
      intro i hi1 hi
      have hip : i < p := by omega
      obtain ⟨J, J1, J2, J3, J4⟩ := ih (i + 1) (by omega) (by omega)
      have hu0 : ∀ u ∈ K i, φ u ≠ 0 := fun u hu h0 =>
        by
        have : u = 0 := φ.injective (h0.trans H.fix.symm)
        exact
          disjoint_left.1 (H.cycle.disj 0 hp0 i hip (by omega)) H.cycle.zero_mem (this ▸ hu)
      obtain ⟨j, j1, j2, j3⟩ :=
        (hS i hip).one
          (fun u hu => by
            rw [← H.cycle.step i hip] at hu
            obtain ⟨v, hv, he⟩ := hu
            rcases F_eq.1 he with h | h
            · exact Or.inl (φ.injective h ▸ hv)
            · right; rw [← h, φ.symm_apply_apply]; exact hv)
          fun u hu h =>
          by
          have h1 :=
            H.cycle.inj i hi1 hip hu h
              (by simp only []; rw [φ.apply_symm_apply]; unfold f; ring)
          have h2 : φ u = -φ u := by conv_lhs => rw [h1, φ.apply_symm_apply]
          exact hu0 u hu (by linear_combination h2 / 2)
      rw [hri i hip]
      have e : ∀ z ∈ S (h 0), F (P i (j (J z))) = P (r (i + 1)) (J z) := fun z hz =>
        j2 _ (J1.maps hz)
      refine
        ⟨_, J1.comp j1, fun z hz l hl => ?_, fun z hz => ?_, fun hφ =>
          (j3 hφ).comp (J4 hφ) J1.maps⟩
      · rcases l with _ | l
        · exact orb_zero (e z hz) ((A' (i + 1) (by omega)).maps (J1.maps hz)).1
        · have := J2 z hz l (by omega)
          rw [← orb_succ (e z hz)] at this; exact this
      · exact (orb_succ (e z hz) k).trans (J3 z hz)
  have all :
    ∀ i,
      ∃ J : ℂ → ℂ,
        i < p →
          LM J (h 0 / deg i) (h i) ∧
            (∀ z ∈ S (h 0 / deg i), ∀ l < p - i, F^[l] (P i (J z)) ∈ F ⁻¹' ball 0 8) ∧
              (∀ z ∈ S (h 0 / deg i), F^[p - i] (P i (J z)) = P 0 (deg i * z)) ∧
                ((∀ u, AnalyticAt ℂ φ u) → DifferentiableOn ℂ J (S (h 0 / deg i))) :=
    fun i => by
    by_cases hi : i < p
    swap
    · exact ⟨fun z => z, fun h => absurd h hi⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · obtain ⟨J, J1, J2, J3, J4⟩ := key (p - 1) 1 le_rfl (by omega)
      obtain ⟨j, j1, j2, j3⟩ := (hS 0 hp0).two fun u hu => by rw [← H.cycle.pre]; exact hu
      have hd : ((deg 0 : ℕ) : ℝ) = 2 := by norm_num [deg]
      have hd' : ((deg 0 : ℕ) : ℂ) = 2 := by norm_num [deg]
      rw [hd, hd']
      have e : ∀ z ∈ S (h 0 / 2), F (P 0 (j (J (2 * z) / 2))) = P (r 1) (J (2 * z)) :=
        fun z hz => by
        have := j2 _ (J1.half.maps hz)
        rwa [mul_div_cancel₀ _ (two_ne_zero' ℂ)] at this
      have hp' : p - 0 = p - 1 + 1 := by omega
      refine
        ⟨_, fun _ =>
          ⟨J1.half.comp j1, fun z hz l hl => ?_, fun z hz => ?_, fun hφ =>
            (j3 hφ).comp (((J4 hφ).comp (by fun_prop) fun z hz => two_mem hz).div_const _)
              J1.half.maps⟩⟩
      · rcases l with _ | l
        · exact orb_zero (e z hz) ((A' 1 (by omega)).maps (J1.maps (two_mem hz))).1
        · have := J2 _ (two_mem hz) l (by omega)
          rw [← orb_succ (e z hz)] at this; exact this
      · rw [hp']; exact (orb_succ (e z hz) _).trans (J3 _ (two_mem hz))
    · obtain ⟨J, J1, J2, J3, J4⟩ := key (p - i) i hi0 (by omega)
      have hd : ((deg i : ℕ) : ℝ) = 1 := by simp [deg, hi0.ne']
      have hd' : ((deg i : ℕ) : ℂ) = 1 := by simp [deg, hi0.ne']
      rw [hri i hi] at J1 J2 J3
      rw [hd, hd', div_one]
      exact ⟨J, fun _ => ⟨J1, J2, fun z hz => by rw [one_mul]; exact J3 z hz, J4⟩⟩
  choose G hG using all
  exact ⟨G, hG⟩

/--
**`Primitive.CoverConf` holds**: the annular covers and their pullbacks in the conformal case,
from the uniformization theorem for plane domains (`PlaneUnif`) and the exterior Riemann mapping
(from `Ident.RiemannMapping`), both ACCEPTED. -/
theorem coverConf (hU : PlaneUnif) (hRM : Ident.RiemannMapping) : Primitive.CoverConf :=
  by
  have hR := extRiemann hRM
  intro c p K H hp
  obtain ⟨P, h, A⟩ :=
    exists_family hU hR isOpen_ball (isConnected_ball (by norm_num)) isBounded_ball
      H.cycle.compact H.cycle.conn H.cycle.full H.cycle.nondeg H.cycle.disj fun i hi =>
      (H.sub5 i hi).trans (ball_subset_ball (by norm_num : (5 : ℝ) ≤ 8))
  obtain ⟨G, hG⟩ := exists_lifts H hp A
  have hφ : ∀ u, AnalyticAt ℂ (Homeomorph.refl ℂ) u := fun u => analyticAt_id
  refine
    ⟨h, P, fun _ z => z + ((0 : ℝ) : ℂ), G, fun i => h 0 / deg i, funnels_of H (by omega) A,
      fun i hi => ⟨rfl, 0, rfl⟩, fun i hi => (hG i hi).1.toHol ((hG i hi).2.2.2 hφ),
      fun i hi => (hG i hi).1.inj, fun i hi => (hG i hi).1.onto, fun i hi z hz l hl => ?_,
      fun i hi z hz => ?_⟩
  · simp only [ofReal_zero, add_zero]; exact (hG i hi).2.1 z hz l hl
  · simp only [ofReal_zero, add_zero]; exact (hG i hi).2.2.1 z hz

end MLC.CoverFacts
end

section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ComplexConjugate ContDiff

namespace MLC.CoverFacts
open MLC.Funnel MLC.Pseudo

/-! ## 12. Integrals over the period rectangle -/

lemma add_mem_S {h x y : ℝ} (hy : 0 < y) (hy' : y < h) : (x + y * I : ℂ) ∈ S h := by
  simpa [S] using ⟨hy, hy'⟩

/-- the mean over the circle of height `y` -/
noncomputable def N (g : ℂ → ℝ) (y : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, g (x + y * I)

/-- a function on the strip agrees on a substrip with a continuous function of two variables
-/
lemma clamp {g : ℂ → ℝ} {h : ℝ} (hg : ContinuousOn g (S h)) {a b : ℝ} (ha : 0 < a)
    (hb : b < h) (hab : a ≤ b) :
    ∃ G : ℝ → ℝ → ℝ,
      Continuous (uncurry G) ∧ ∀ y ∈ Icc a b, ∀ x : ℝ, G y x = g (x + y * I) :=
  by
  refine
    ⟨fun y x => g (x + (max a (min y b) : ℝ) * I), ?_, fun y hy x => by
      simp only []
      rw [min_eq_left hy.2, max_eq_right hy.1]⟩
  have hc : Continuous fun p : ℝ × ℝ => ((p.2 : ℂ) + (max a (min p.1 b) : ℝ) * I) := by
    fun_prop
  exact
    hg.comp_continuous hc fun p =>
      add_mem_S (ha.trans_le (le_max_left _ _))
        ((max_le hab (min_le_right _ _)).trans_lt hb)

lemma slice_cont {g : ℂ → ℝ} {h : ℝ} (hg : ContinuousOn g (S h)) {y : ℝ}
    (hy : y ∈ Ioo 0 h) : Continuous fun x : ℝ => g (x + y * I) :=
  hg.comp_continuous (by fun_prop) fun x => add_mem_S hy.1 hy.2

lemma N_cont {g : ℂ → ℝ} {h : ℝ} (hg : ContinuousOn g (S h)) :
    ContinuousOn (N g) (Ioo 0 h) := by
  intro y hy
  obtain ⟨G, h1, h2⟩ :=
    clamp hg (a := y / 2) (b := (y + h) / 2) (by linarith [hy.1]) (by linarith [hy.2])
      (by linarith [hy.1, hy.2])
  have h3 : Continuous fun y => ∫ x in (0 : ℝ)..1, G y x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 0 1
  refine (h3.continuousAt.congr ?_).continuousWithinAt
  filter_upwards [Icc_mem_nhds (show y / 2 < y by linarith [hy.1])
      (show y < (y + h) / 2 by linarith [hy.2])] with
    v hv
  exact intervalIntegral.integral_congr fun x _ => h2 v hv x

lemma N_int {g : ℂ → ℝ} {h : ℝ} (hg : ContinuousOn g (S h)) {a b : ℝ} (ha : 0 < a)
    (hb : b < h) (hab : a ≤ b) : IntervalIntegrable (N g) volume a b :=
  ((N_cont hg).mono fun y hy => by
      rw [uIcc_of_le hab] at hy
      exact ⟨ha.trans_le hy.1, hy.2.trans_lt hb⟩).intervalIntegrable

lemma N_mono {g g' : ℂ → ℝ} {h : ℝ} (hg : ContinuousOn g (S h))
    (hg' : ContinuousOn g' (S h)) (hle : ∀ z ∈ S h, g z ≤ g' z) {y : ℝ} (hy : y ∈ Ioo 0 h) :
    N g y ≤ N g' y :=
  intervalIntegral.integral_mono_on zero_le_one ((slice_cont hg hy).intervalIntegrable _ _)
    ((slice_cont hg' hy).intervalIntegrable _ _) fun _x _ => hle _ (add_mem_S hy.1 hy.2)

lemma N_lin {g g' : ℂ → ℝ} {h : ℝ} (hg : ContinuousOn g (S h)) (hg' : ContinuousOn g' (S h))
    (α β : ℝ) {y : ℝ} (hy : y ∈ Ioo 0 h) :
    N (fun z => α * g z + β * g' z) y = α * N g y + β * N g' y :=
  by
  unfold N
  rw [intervalIntegral.integral_add
      (((slice_cont hg hy).intervalIntegrable _ _).const_mul _)
      (((slice_cont hg' hy).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Fubini on the rectangle -/
lemma rect_int {g : ℂ → ℝ} {h : ℝ} (hg : ContinuousOn g (S h)) {a b : ℝ} (ha : 0 < a)
    (hb : b < h) (hab : a ≤ b) :
    ∫ z in Ioc 0 1 ×ℂ Ioc a b, g z = ∫ y in a..b, N g y ∧
      ∫ x in (0 : ℝ)..1, ∫ y in a..b, g (x + y * I) = ∫ y in a..b, N g y :=
  by
  obtain ⟨G, h1, h2⟩ := clamp hg ha hb hab
  have hi :
    Integrable (uncurry G) ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 1))) :=
    by
    rw [Measure.prod_restrict]
    exact
      (h1.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have e1 : ∫ y in a..b, N g y = ∫ y in Ioc a b, ∫ x in Ioc (0 : ℝ) 1, G y x :=
    by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    simp only [N]; rw [intervalIntegral.integral_of_le zero_le_one]
    exact
      setIntegral_congr_fun measurableSet_Ioc fun x _ =>
        (h2 y (Ioc_subset_Icc_self hy) x).symm
  have e2 :
    ∫ x in (0 : ℝ)..1, ∫ y in a..b, g (x + y * I) =
      ∫ x in Ioc (0 : ℝ) 1, ∫ y in Ioc a b, G y x :=
    by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    rw [intervalIntegral.integral_of_le hab]
    exact
      setIntegral_congr_fun measurableSet_Ioc fun y hy =>
        (h2 y (Ioc_subset_Icc_self hy) x).symm
  have e3 :
    ∫ y in Ioc a b, ∫ x in Ioc (0 : ℝ) 1, G y x =
      ∫ x in Ioc (0 : ℝ) 1, ∫ y in Ioc a b, G y x :=
    integral_integral_swap hi
  refine ⟨?_, by rw [e1, e2, e3]⟩
  have hpre :
    measurableEquivRealProd.symm ⁻¹' (Ioc 0 1 ×ℂ Ioc a b) = Ioc (0 : ℝ) 1 ×ˢ Ioc a b := by
    ext ⟨x, y⟩; simp [mem_reProdIm]
  rw [e1, e3, ←
    volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
      measurableEquivRealProd.symm.measurableEmbedding,
    hpre, Measure.volume_eq_prod, setIntegral_prod]
  · refine
      setIntegral_congr_fun measurableSet_Ioc fun x _ =>
        setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    rw [h2 y (Ioc_subset_Icc_self hy) x, measurableEquivRealProd_symm_apply,
      mk_eq_add_mul_I]
  · have h3 : Continuous fun p : ℝ × ℝ => G p.2 p.1 := h1.comp continuous_swap
    refine
      ((h3.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).congr_fun
        (fun p hp => ?_) (measurableSet_Ioc.prod measurableSet_Ioc)
    simp only [];
    rw [h2 p.2 (Ioc_subset_Icc_self hp.2) p.1, measurableEquivRealProd_symm_apply,
      mk_eq_add_mul_I]

/-- Cauchy-Schwarz for the mean -/
lemma mean_sq {v : ℝ → ℝ} (hv : Continuous v) :
    (∫ x in (0 : ℝ)..1, v x) ^ 2 ≤ ∫ x in (0 : ℝ)..1, v x ^ 2 :=
  by
  set m := ∫ x in (0 : ℝ)..1, v x with hm
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..1, (v x - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  have h2 : ∫ x in (0 : ℝ)..1, (v x - m) ^ 2 = (∫ x in (0 : ℝ)..1, v x ^ 2) - m ^ 2 :=
    by
    have e : (fun x => (v x - m) ^ 2) = fun x => v x ^ 2 - (2 * m * v x - m ^ 2) := by
      ext x; ring
    have c1 : Continuous fun x => v x ^ 2 := hv.pow 2
    have c2 : Continuous fun x => 2 * m * v x := hv.const_mul _
    have c3 : Continuous fun x => 2 * m * v x - m ^ 2 := c2.sub continuous_const
    rw [e,
      intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
      intervalIntegral.integral_sub (c2.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, ← hm]
    simp; ring
  linarith

/--
**The differential inequality**: if `(E - c)² ≤ λ E'` on an interval of length `ℓ`, then `E ≤
c + λ/ℓ` at its left end. -/
lemma ode {g : ℝ → ℝ} {a b c E₀ lam : ℝ} (hab : a < b) (hlam : 0 < lam)
    (hg : ContinuousOn g (Icc a b)) (hg0 : ∀ y ∈ Icc a b, 0 ≤ g y)
    (h : ∀ y ∈ Icc a b, E₀ + (∫ s in a..y, g s) - c ≤ √(lam * g y)) :
    E₀ ≤ c + lam / (b - a) := by
  by_contra! hc
  have hba : 0 < b - a := sub_pos.2 hab
  have hu : lam / (b - a) < E₀ - c := by linarith
  have hu0 : 0 < E₀ - c := (by positivity : 0 < lam / (b - a)).trans hu
  set U : ℝ → ℝ := fun y => E₀ + (∫ s in a..y, g s) - c with hU
  have hint : ∀ y ∈ Icc a b, IntervalIntegrable g volume a y := fun y hy =>
    (hg.mono
        (by rw [uIcc_of_le hy.1]; exact Icc_subset_Icc_right hy.2)).intervalIntegrable
  have hUpos : ∀ y ∈ Icc a b, 0 < U y := fun y hy =>
    by
    have : 0 ≤ ∫ s in a..y, g s :=
      intervalIntegral.integral_nonneg hy.1 fun s hs => hg0 s ⟨hs.1, hs.2.trans hy.2⟩
    simp only [hU]; linarith
  have hUc : ContinuousOn U (Icc a b) :=
    by
    have :=
      intervalIntegral.continuousOn_primitive_interval (a := a) (b := b) (μ := volume)
        (f := g) (by rw [uIcc_of_le hab.le]; exact hg.integrableOn_Icc)
    rw [uIcc_of_le hab.le] at this
    exact (continuousOn_const.add this).sub continuousOn_const
  have hUd : ∀ y ∈ Ioo a b, HasDerivAt U (g y) y := fun y hy =>
    by
    have h1 :=
      intervalIntegral.integral_hasDerivAt_right (hint y (Ioo_subset_Icc_self hy))
        (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc y |>.filter_mono
          (by rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds hy.1 hy.2)]))
        (hg.continuousAt (Icc_mem_nhds hy.1 hy.2))
    exact (h1.const_add E₀).sub_const c
  have hanti : AntitoneOn (fun y => (U y)⁻¹ + y / lam) (Icc a b) :=
    by
    refine
      antitoneOn_of_deriv_nonpos (convex_Icc a b)
        ((hUc.inv₀ fun y hy => (hUpos y hy).ne').add (by fun_prop)) ?_ ?_
    · rw [interior_Icc]
      exact fun y hy =>
        (((hUd y hy).inv (hUpos y (Ioo_subset_Icc_self hy)).ne').add
            ((hasDerivAt_id' y).div_const
              lam)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      have hy' := Ioo_subset_Icc_self hy
      have h0 := hUpos y hy'
      rw [(((hUd y hy).fun_inv h0.ne').fun_add
            ((hasDerivAt_id' y).div_const lam)).deriv]
      have h1 : U y ^ 2 ≤ lam * g y :=
        by
        have := pow_le_pow_left₀ h0.le (h y hy') 2
        rwa [Real.sq_sqrt (mul_nonneg hlam.le (hg0 y hy'))] at this
      have h2 : 1 / lam ≤ g y / U y ^ 2 := by
        rw [div_le_div_iff₀ hlam (by positivity)]; linarith
      rw [neg_div]; linarith
  have h1 := hanti (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.le
  have h2 : 0 < (U b)⁻¹ := inv_pos.2 (hUpos b (right_mem_Icc.2 hab.le))
  have h3 : U a = E₀ - c := by simp [hU]
  simp only [] at h1
  rw [h3] at h1
  have h4 : (E₀ - c)⁻¹ < (lam / (b - a))⁻¹ := (inv_lt_inv₀ hu0 (by positivity)).2 hu
  rw [inv_div, sub_div] at h4
  linarith

/-! ### Area -/

/-- a set in the strip that is disjoint from its translates has area at most the height -/
lemma strip_area {A : Set ℂ} (hA : MeasurableSet A) {H : ℝ}
    (hd : ∀ n : ℤ, n ≠ 0 → ∀ a ∈ A, a + n ∉ A) (hs : ∀ a ∈ A, 0 < a.im ∧ a.im ≤ H) :
    volume A ≤ ENNReal.ofReal H :=
  by
  set C : ℤ → Set ℂ := fun n => {z | (n : ℝ) ≤ z.re ∧ z.re < n + 1} with hC
  have hCm : ∀ n, MeasurableSet (C n) := fun n =>
    (measurableSet_le measurable_const measurable_re).inter
      (measurableSet_lt measurable_re measurable_const)
  have h1 : A ⊆ ⋃ n, A ∩ C n := fun z hz =>
    mem_iUnion.2 ⟨⌊z.re⌋, hz, Int.floor_le _, Int.lt_floor_add_one _⟩
  set B : ℤ → Set ℂ := fun n => (fun z => z + (n : ℂ)) ⁻¹' (A ∩ C n) with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n =>
    (measurable_add_const _) (hA.inter (hCm n))
  have h2 : Pairwise (Disjoint on B) := fun n m hnm =>
    disjoint_left.2 fun z hz hz' =>
      by
      refine hd (m - n) (sub_ne_zero.2 hnm.symm) _ hz.1 ?_
      have : z + (n : ℂ) + ((m - n : ℤ) : ℂ) = z + m := by push_cast; ring
      rw [this]; exact hz'.1
  have h3 : ⋃ n, B n ⊆ Ico 0 1 ×ℂ Ioc 0 H :=
    iUnion_subset fun n z hz => by
      have a1 := hs _ hz.1
      have a2 : (n : ℝ) ≤ (z + (n : ℂ)).re ∧ (z + (n : ℂ)).re < n + 1 := hz.2
      simp only [add_re, intCast_re, add_im, intCast_im, add_zero] at a1 a2
      exact ⟨⟨by linarith, by linarith⟩, a1⟩
  have h4 : volume (Ico (0 : ℝ) 1 ×ℂ Ioc 0 H) = ENNReal.ofReal H :=
    by
    have hpre :
      measurableEquivRealProd.symm ⁻¹' (Ico 0 1 ×ℂ Ioc 0 H) = Ico (0 : ℝ) 1 ×ˢ Ioc 0 H := by
      ext ⟨x, y⟩; simp [mem_reProdIm]
    rw [← volume_preserving_equiv_real_prod.symm.measure_preimage_equiv, hpre,
      Measure.volume_eq_prod, Measure.prod_prod];
    simp
  calc
    volume A ≤ ∑' n, volume (A ∩ C n) := (measure_mono h1).trans (measure_iUnion_le _)
    _ = ∑' n, volume (B n) := by congr 1; ext n; exact (measure_preimage_add_right volume _ _).symm
    _ = volume (⋃ n, B n) := (measure_iUnion h2 hBm).symm
    _ ≤ _ := (measure_mono h3).trans h4.le

/-- reduction of a point of a circle modulo the period -/
lemma im_red {χ : ℂ → ℂ} {h y : ℝ} (hp : ∀ z ∈ S h, χ (z + 1) = χ z + 1) (hy : y ∈ Ioo 0 h)
    {z : ℂ} (hz : z.im = y) : ∃ x ∈ Icc (0 : ℝ) 1, (χ z).im = (χ (x + y * I)).im :=
  by
  refine ⟨Int.fract z.re, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  have hzS : z ∈ S h := by rw [S, mem_ofPred_eq, hz]; exact hy
  have h2 := per_int (f := χ) (c := 1) hp hzS (-⌊z.re⌋)
  have e : z + ((-⌊z.re⌋ : ℤ) : ℂ) = (Int.fract z.re : ℝ) + y * I :=
    by
    have h3 : ((Int.fract z.re : ℝ) : ℂ) = z.re - (⌊z.re⌋ : ℂ) := by rw [Int.fract]; push_cast; rfl
    have h4 := re_add_im z
    rw [hz] at h4
    rw [h3]; push_cast; linear_combination -h4
  rw [e] at h2; rw [h2]; simp

/-- the height attains its maximum on a circle -/
lemma circle_max {χ : ℂ → ℂ} {h y : ℝ} (hp : ∀ z ∈ S h, χ (z + 1) = χ z + 1)
    (hc : ContinuousOn χ (S h)) (hy : y ∈ Ioo 0 h) :
    ∃ z₀ : ℂ, z₀.im = y ∧ ∀ z : ℂ, z.im = y → (χ z).im ≤ (χ z₀).im :=
  by
  have hc' : ContinuousOn (fun x : ℝ => (χ (x + y * I)).im) (Icc 0 1) :=
    continuous_im.comp_continuousOn (hc.comp (by fun_prop) fun x _ => add_mem_S hy.1 hy.2)
  obtain ⟨x₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hc'
  refine ⟨x₀ + y * I, by simp, fun z hz => ?_⟩
  obtain ⟨x, hx, e⟩ := im_red hp hy hz
  rw [e]; exact hmax hx

/--
**The class of maps.** `χ` is (a lift of) a continuously differentiable embedding of the cylinder
`A_h` in a cylinder, of degree one and with dilatation at most `κ`.
-/
structure QI (κ h : ℝ) (χ : ℂ → ℂ) : Prop where
  smooth : ContDiffOn ℝ 1 χ (S h)
  dil : ∀ z ∈ S h, 0 < (fderiv ℝ χ z).det ∧ QR κ (fderiv ℝ χ z)
  period : ∀ z ∈ S h, χ (z + 1) = χ z + 1
  inj : InjOn χ (S h)

namespace QI
variable {κ h : ℝ} {χ : ℂ → ℂ} (X : QI κ h χ)
include X

lemma mono {h' : ℝ} (hh : h' ≤ h) : QI κ h' χ :=
  ⟨X.smooth.mono (S_mono hh), fun z hz => X.dil z (S_mono hh hz), fun z hz =>
    X.period z (S_mono hh hz), X.inj.mono (S_mono hh)⟩

lemma hasF {z : ℂ} (hz : z ∈ S h) : HasFDerivAt χ (fderiv ℝ χ z) z :=
  ((X.smooth.contDiffAt ((isOpen_S h).mem_nhds hz)).differentiableAt
      one_ne_zero).hasFDerivAt

lemma D_cont : ContinuousOn (fderiv ℝ χ) (S h) :=
  X.smooth.continuousOn_fderiv_of_isOpen (isOpen_S h) le_rfl

lemma a_cont (v : ℂ) : ContinuousOn (fun z => fderiv ℝ χ z v) (S h) :=
  X.D_cont.clm_apply continuousOn_const

lemma det_cont : ContinuousOn (fun z => (fderiv ℝ χ z).det) (S h) :=
  by
  simp only [det_eq]
  exact
    ((continuous_re.comp_continuousOn (X.a_cont 1)).mul
          (continuous_im.comp_continuousOn (X.a_cont I))).sub
      ((continuous_re.comp_continuousOn (X.a_cont I)).mul
        (continuous_im.comp_continuousOn (X.a_cont 1)))

lemma aI_cont : ContinuousOn (fun z => (fderiv ℝ χ z I).im) (S h) :=
  continuous_im.comp_continuousOn (X.a_cont I)

lemma a1_cont : ContinuousOn (fun z => (fderiv ℝ χ z 1).re) (S h) :=
  continuous_re.comp_continuousOn (X.a_cont 1)

lemma im_cont : ContinuousOn (fun z => (χ z).im) (S h) :=
  continuous_im.comp_continuousOn X.smooth.continuousOn

lemma hor {x y : ℝ} (hy : y ∈ Ioo 0 h) :
    HasDerivAt (fun x : ℝ => χ (x + y * I)) (fderiv ℝ χ (x + y * I) 1) x :=
  by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + y * I) 1 x :=
    (hasDerivAt_id x).ofReal_comp.add_const _
  exact (X.hasF (add_mem_S hy.1 hy.2)).comp_hasDerivAt x h1

lemma ver {x y : ℝ} (hy : y ∈ Ioo 0 h) :
    HasDerivAt (fun y : ℝ => χ (x + y * I)) (fderiv ℝ χ (x + y * I) I) y :=
  by
  have h1 : HasDerivAt (fun y : ℝ => (x : ℂ) + y * I) I y := by
    simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x : ℂ)
  exact (X.hasF (add_mem_S hy.1 hy.2)).comp_hasDerivAt y h1

/-- the area of the image of a rectangle -/
lemma area_le {H a b : ℝ} (hH : 0 ≤ H) (ha : 0 < a) (hb : b < h) (hab : a ≤ b)
    (hs : ∀ z : ℂ, z.im ∈ Icc a b → 0 < (χ z).im ∧ (χ z).im ≤ H) :
    ∫ y in a..b, N (fun z => (fderiv ℝ χ z).det) y ≤ H :=
  by
  rw [← (rect_int X.det_cont ha hb hab).1]
  set R : Set ℂ := Ioc 0 1 ×ℂ Ioc a b with hR
  have hRS : R ⊆ S h := fun z hz => ⟨ha.trans hz.2.1, hz.2.2.trans_lt hb⟩
  have hRm : MeasurableSet R :=
    (measurable_re measurableSet_Ioc).inter (measurable_im measurableSet_Ioc)
  have hd : ∀ z ∈ R, HasFDerivWithinAt χ (fderiv ℝ χ z) R z := fun z hz =>
    (X.hasF (hRS hz)).hasFDerivWithinAt
  have hi : InjOn χ R := X.inj.mono hRS
  have h1 :=
    integral_image_eq_integral_abs_det_fderiv_smul volume hRm hd hi (fun _ => (1 : ℝ))
  have h2 : ∫ z in R, |(fderiv ℝ χ z).det| • (1 : ℝ) = ∫ z in R, (fderiv ℝ χ z).det :=
    setIntegral_congr_fun hRm fun z hz => by
      rw [smul_eq_mul, mul_one, abs_of_pos (X.dil z (hRS hz)).1]
  rw [← h2, ← h1]
  have hAm : MeasurableSet (χ '' R) := measurable_image_of_fderivWithin hRm hd hi
  have h3 : volume (χ '' R) ≤ ENNReal.ofReal H :=
    by
    refine strip_area hAm (fun n hn => ?_) ?_
    · rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
      have hpn : χ (z + n) = χ z + n := by
        have := per_int (f := χ) (c := 1) X.period (hRS hz) n; rwa [mul_one] at this
      rw [← hpn] at he
      have h4 := X.inj (hRS hw) (add_int_mem (hRS hz) n) he
      have h5 := congrArg re h4
      simp only [add_re, intCast_re] at h5
      have a1 := hz.1; have a2 := hw.1
      simp only [mem_preimage, mem_Ioc] at a1 a2
      have a3 : (n : ℝ) < 1 := by linarith
      have a4 : (-1 : ℝ) < n := by linarith
      have a5 : n < 1 := by exact_mod_cast a3
      have a6 : -1 < n := by exact_mod_cast a4
      omega
    · rintro _ ⟨z, hz, rfl⟩; exact hs z (Ioc_subset_Icc_self hz.2)
  rw [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
  exact ENNReal.toReal_le_of_le_ofReal hH h3

/-- the horizontal derivative has mean one -/
lemma mean_a {y : ℝ} (hy : y ∈ Ioo 0 h) : ∫ x in (0 : ℝ)..1, fderiv ℝ χ (x + y * I) 1 = 1 :=
  by
  have hc : Continuous fun x : ℝ => fderiv ℝ χ (x + y * I) 1 :=
    (X.a_cont 1).comp_continuous (by fun_prop) fun x => add_mem_S hy.1 hy.2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => X.hor hy)
      (hc.intervalIntegrable _ _)]
  have := X.period _ (add_mem_S (x := 0) hy.1 hy.2)
  rw [show ((1 : ℝ) : ℂ) + y * I = ((0 : ℝ) : ℂ) + y * I + 1 by push_cast; ring, this]; ring

lemma a_sq {z : ℂ} (hz : z ∈ S h) (v : ℂ) (hv : ‖v‖ = 1) :
    ‖fderiv ℝ χ z v‖ ^ 2 ≤ κ * (fderiv ℝ χ z).det :=
  by
  refine le_trans ?_ (X.dil z hz).2
  have := (fderiv ℝ χ z).le_opNorm v
  rw [hv, mul_one] at this; gcongr

/-- `1 ≤ κ ∫ det` on every circle -/
lemma one_le {y : ℝ} (hy : y ∈ Ioo 0 h) : 1 ≤ κ * N (fun z => (fderiv ℝ χ z).det) y :=
  by
  have hc : Continuous fun x : ℝ => fderiv ℝ χ (x + y * I) 1 :=
    (X.a_cont 1).comp_continuous (by fun_prop) fun x => add_mem_S hy.1 hy.2
  have h1 : 1 ≤ ∫ x in (0 : ℝ)..1, ‖fderiv ℝ χ (x + y * I) 1‖ :=
    by
    have :=
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun x : ℝ =>
        fderiv ℝ χ (x + y * I) 1) (zero_le_one' ℝ)
    rwa [X.mean_a hy, norm_one] at this
  have h2 := mean_sq hc.norm
  have h3 :
    ∫ x in (0 : ℝ)..1, ‖fderiv ℝ χ (x + y * I) 1‖ ^ 2 ≤
      ∫ x in (0 : ℝ)..1, κ * (fderiv ℝ χ (x + y * I)).det :=
    intervalIntegral.integral_mono_on zero_le_one ((hc.norm.pow 2).intervalIntegrable _ _)
      (((slice_cont X.det_cont hy).const_mul κ).intervalIntegrable _ _) fun x _ =>
      X.a_sq (add_mem_S hy.1 hy.2) 1 norm_one
  rw [intervalIntegral.integral_const_mul] at h3
  exact (one_le_pow₀ h1).trans (h2.trans h3)

/-- **Grötzsch's inequality** -/
theorem grotzsch (hκ : 1 ≤ κ) (hh : 0 < h) {H : ℝ}
    (hs : ∀ z ∈ S h, 0 < (χ z).im ∧ (χ z).im ≤ H) : h ≤ κ * H :=
  by
  have hH : 0 < H := by
    have := hs _ (add_mem_S (x := 0) (y := h / 2) (by linarith) (by linarith));
    linarith [this.1, this.2]
  have hκH : 0 < κ * H := mul_pos (one_pos.trans_le hκ) hH
  by_contra! hlt
  set d := (h - κ * H) / 4 with hd
  have hd0 : 0 < d := by linarith
  have h1 :=
    X.area_le hH.le hd0 (show h - d < h by linarith) (by linarith) fun z hz =>
      hs z ⟨hd0.trans_le hz.1, hz.2.trans_lt (by linarith)⟩
  have h2 :
    ∫ _ in d..h - d, (1 : ℝ) ≤ ∫ y in d..h - d, κ * N (fun z => (fderiv ℝ χ z).det) y :=
    intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _)
      ((N_int X.det_cont hd0 (by linarith) (by linarith)).const_mul κ) fun y hy =>
      X.one_le ⟨hd0.trans_le hy.1, hy.2.trans_lt (by linarith)⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    mul_one] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hκ)
  linarith

/-! ### The energy of `χ - id` -/

/-- the energy density of `χ - id` -/
noncomputable def _root_.MLC.CoverFacts.En (χ : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖fderiv ℝ χ z 1 - 1‖ ^ 2 + ‖fderiv ℝ χ z I - I‖ ^ 2

lemma En_cont : ContinuousOn (En χ) (S h) :=
  (((X.a_cont 1).sub continuousOn_const).norm.pow 2).add
    (((X.a_cont I).sub continuousOn_const).norm.pow 2)
lemma im_mean {a b : ℝ} (ha : 0 < a) (hb : b < h) (hab : a ≤ b) :
    N (fun z => (χ z).im) b - N (fun z => (χ z).im) a =
      ∫ y in a..b, N (fun z => (fderiv ℝ χ z I).im) y :=
  by
  have hc := X.aI_cont
  have hab' : b ∈ Ioo 0 h := ⟨ha.trans_le hab, hb⟩
  have haa : a ∈ Ioo 0 h := ⟨ha, hab.trans_lt hb⟩
  rw [← (rect_int hc ha hb hab).2]
  unfold N
  rw [←
    intervalIntegral.integral_sub
      ((slice_cont X.im_cont hab').intervalIntegrable _ _)
      ((slice_cont X.im_cont haa).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hsub : ∀ y ∈ uIcc a b, y ∈ Ioo 0 h := fun y hy => by
    rw [uIcc_of_le hab] at hy; exact ⟨ha.trans_le hy.1, hy.2.trans_lt hb⟩
  refine
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ =>
        (χ (x + y * I)).im) (fun y hy => ?_) ?_).symm
  · exact (imCLM.hasFDerivAt.comp_hasDerivAt y (X.ver (hsub y hy)))
  · refine
      ContinuousOn.intervalIntegrable
        (hc.comp (by fun_prop) fun y hy =>
          add_mem_S (hsub y hy).1 (hsub y hy).2)

/-- the energy of a circle in terms of area and mean height -/
lemma En_le {y : ℝ} (hy : y ∈ Ioo 0 h) :
    N (En χ) y ≤
      2 * κ * N (fun z => (fderiv ℝ χ z).det) y - 2 * N (fun z => (fderiv ℝ χ z I).im) y :=
  by
  have hdc := X.det_cont
  have hIc := X.aI_cont
  have hac := X.a1_cont
  have h1 : N (fun z => (fderiv ℝ χ z 1).re) y = 1 :=
    by
    have hc : Continuous fun x : ℝ => fderiv ℝ χ (x + y * I) 1 :=
      (X.a_cont 1).comp_continuous (by fun_prop) fun x => add_mem_S hy.1 hy.2
    have :=
      Complex.reCLM.intervalIntegral_comp_comm (μ := volume) (hc.intervalIntegrable 0 1)
    rw [X.mean_a hy] at this
    simpa [N] using this
  have h2 :
    N (En χ) y ≤
      N
        (fun z =>
          1 * (2 * κ * (fderiv ℝ χ z).det + (-2) * (fderiv ℝ χ z I).im) +
            (-2) * ((fderiv ℝ χ z 1).re - 1))
        y :=
    by
    refine N_mono X.En_cont ?_ (fun z hz => ?_) hy
    · exact
        (continuousOn_const.mul
              ((continuousOn_const.mul hdc).add (continuousOn_const.mul hIc))).add
          (continuousOn_const.mul (hac.sub continuousOn_const))
    · have a1 := X.a_sq hz 1 norm_one
      have a2 := X.a_sq hz I norm_I
      have e1 :
        ∀ u v : ℂ, ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * (u.re * v.re + u.im * v.im) + ‖v‖ ^ 2 :=
        fun u v => by simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im]; ring
      rw [En, e1, e1, norm_one, norm_I]; simp only [one_re, one_im, I_re, I_im]; linarith
  have h3 : N (fun z => (fderiv ℝ χ z 1).re - 1) y = 0 :=
    by
    have := N_lin hac (continuousOn_const (c := (1 : ℝ))) 1 (-1) hy
    have h4 : N (fun _ => (1 : ℝ)) y = 1 := by simp [N]
    rw [h4] at this
    have e :
      (fun z => (fderiv ℝ χ z 1).re - 1) = fun z => 1 * (fderiv ℝ χ z 1).re + (-1) * 1 := by
      ext z; ring
    rw [e, this, h1]; ring
  have h5 : N (fun z => 2 * κ * (fderiv ℝ χ z).det + (-2) * (fderiv ℝ χ z I).im) y = _ :=
    N_lin hdc hIc (2 * κ) (-2) hy
  have h7 :
    N
        (fun z =>
          1 * (2 * κ * (fderiv ℝ χ z).det + (-2) * (fderiv ℝ χ z I).im) +
            (-2) * ((fderiv ℝ χ z 1).re - 1))
        y =
      _ :=
    N_lin (g := fun z => 2 * κ * (fderiv ℝ χ z).det + (-2) * (fderiv ℝ χ z I).im) (g' :=
      fun z => (fderiv ℝ χ z 1).re - 1)
      ((continuousOn_const.mul hdc).add (continuousOn_const.mul hIc))
      (hac.sub continuousOn_const) 1 (-2) hy
  rw [h7, h5, h3] at h2
  linarith

/-- the oscillation of the height on a circle -/
lemma osc_c (c : ℝ) {y : ℝ} (hy : y ∈ Ioo 0 h) {z w : ℂ} (hz : z.im = y) (hw : w.im = y) :
    |(χ z).im - (χ w).im| ≤ ∫ x in (0 : ℝ)..1, ‖fderiv ℝ χ (x + y * I) 1 - c‖ :=
  by
  have hc : Continuous fun x : ℝ => fderiv ℝ χ (x + y * I) 1 :=
    (X.a_cont 1).comp_continuous (by fun_prop) fun x => add_mem_S hy.1 hy.2
  have hcn : Continuous fun x : ℝ => ‖fderiv ℝ χ (x + y * I) 1 - c‖ :=
    (hc.sub continuous_const).norm
  set J := ∫ x in (0 : ℝ)..1, ‖fderiv ℝ χ (x + y * I) 1 - c‖ with hJ
  have key :
    ∀ x ∈ Icc (0 : ℝ) 1,
      ∀ x' ∈ Icc (0 : ℝ) 1, x ≤ x' → |(χ (x' + y * I)).im - (χ (x + y * I)).im| ≤ J :=
    fun x hx x' hx' hxx =>
    by
    have e :
      ∫ s in x..x', (fderiv ℝ χ (s + y * I) 1 - c) =
        χ (x' + y * I) - χ (x + y * I) - (x' - x) * c :=
      by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => X.hor hy)
          (hc.intervalIntegrable _ _)]
      simp
    have h2 :=
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun s : ℝ =>
        fderiv ℝ χ (s + y * I) 1 - c) hxx
    have h3 : ∫ s in x..x', ‖fderiv ℝ χ (s + y * I) 1 - c‖ ≤ J :=
      intervalIntegral.integral_mono_interval hx.1 hxx hx'.2
        (Filter.Eventually.of_forall fun s => norm_nonneg _) (hcn.intervalIntegrable _ _)
    rw [e] at h2
    have h4 := abs_im_le_norm (χ (x' + y * I) - χ (x + y * I) - (x' - x) * c)
    have h5 :
      (χ (x' + y * I) - χ (x + y * I) - ((x' : ℂ) - x) * c).im =
        (χ (x' + y * I)).im - (χ (x + y * I)).im :=
      by simp
    rw [h5] at h4; linarith
  have key' :
    ∀ x ∈ Icc (0 : ℝ) 1,
      ∀ x' ∈ Icc (0 : ℝ) 1, |(χ (x' + y * I)).im - (χ (x + y * I)).im| ≤ J :=
    fun x hx x' hx' => by
    rcases le_total x x' with h | h
    · exact key x hx x' hx' h
    · rw [abs_sub_comm]; exact key x' hx' x hx h
  obtain ⟨x, hx, e1⟩ := im_red X.period hy hz
  obtain ⟨x', hx', e2⟩ := im_red X.period hy hw
  rw [e1, e2]; exact key' x' hx' x hx

lemma osc {y : ℝ} (hy : y ∈ Ioo 0 h) {z w : ℂ} (hz : z.im = y) (hw : w.im = y) :
    |(χ z).im - (χ w).im| ≤ √(N (En χ) y) :=
  by
  have hc : Continuous fun x : ℝ => fderiv ℝ χ (x + y * I) 1 :=
    (X.a_cont 1).comp_continuous (by fun_prop) fun x => add_mem_S hy.1 hy.2
  have hcn : Continuous fun x : ℝ => ‖fderiv ℝ χ (x + y * I) 1 - (1 : ℝ)‖ :=
    (hc.sub continuous_const).norm
  refine (X.osc_c 1 hy hz hw).trans (Real.le_sqrt_of_sq_le ((mean_sq hcn).trans ?_))
  refine
    intervalIntegral.integral_mono_on zero_le_one ((hcn.pow 2).intervalIntegrable _ _)
      ((slice_cont X.En_cont hy).intervalIntegrable _ _) fun x _ => ?_
  rw [En, ofReal_one]; exact le_add_of_nonneg_right (sq_nonneg _)

lemma osc' {y : ℝ} (hy : y ∈ Ioo 0 h) {z w : ℂ} (hz : z.im = y) (hw : w.im = y) :
    |(χ z).im - (χ w).im| ≤ √(κ * N (fun z => (fderiv ℝ χ z).det) y) :=
  by
  have hc : Continuous fun x : ℝ => fderiv ℝ χ (x + y * I) 1 :=
    (X.a_cont 1).comp_continuous (by fun_prop) fun x => add_mem_S hy.1 hy.2
  have hcn : Continuous fun x : ℝ => ‖fderiv ℝ χ (x + y * I) 1 - (0 : ℝ)‖ :=
    (hc.sub continuous_const).norm
  refine (X.osc_c 0 hy hz hw).trans (Real.le_sqrt_of_sq_le ((mean_sq hcn).trans ?_))
  unfold N
  rw [← intervalIntegral.integral_const_mul]
  refine
    intervalIntegral.integral_mono_on zero_le_one ((hcn.pow 2).intervalIntegrable _ _)
      (((slice_cont X.det_cont hy).const_mul κ).intervalIntegrable _ _) fun x _ => ?_
  rw [ofReal_zero, sub_zero]; exact X.a_sq (add_mem_S hy.1 hy.2) 1 norm_one
lemma near_mean {y : ℝ} (hy : y ∈ Ioo 0 h) {z : ℂ} (hz : z.im = y) :
    |(χ z).im - N (fun z => (χ z).im) y| ≤ √(N (En χ) y) :=
  by
  have hc := slice_cont X.im_cont hy
  have e :
    (χ z).im - N (fun z => (χ z).im) y =
      ∫ x in (0 : ℝ)..1, ((χ z).im - (χ (x + y * I)).im) :=
    by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)];
    simp [N]
  rw [e, ← Real.norm_eq_abs]
  have :=
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C :=
      √(N (En χ) y)) (f := fun x : ℝ => (χ z).im - (χ (x + y * I)).im) fun x _ => by
      rw [Real.norm_eq_abs]; exact X.osc hy hz (by simp)
  simpa using this

/-- energy, area and mean height -/
lemma energy {a b : ℝ} (ha : 0 < a) (hb : b < h) (hab : a ≤ b) :
    ∫ y in a..b, N (En χ) y ≤
      2 * κ * (∫ y in a..b, N (fun z => (fderiv ℝ χ z).det) y) -
        2 * (N (fun z => (χ z).im) b - N (fun z => (χ z).im) a) :=
  by
  have i1 := N_int X.det_cont ha hb hab
  have i2 := N_int X.aI_cont ha hb hab
  rw [X.im_mean ha hb hab, ← intervalIntegral.integral_const_mul, ←
    intervalIntegral.integral_const_mul, ←
    intervalIntegral.integral_sub (i1.const_mul _) (i2.const_mul _)]
  exact
    intervalIntegral.integral_mono_on hab (N_int X.En_cont ha hb hab)
      ((i1.const_mul _).sub (i2.const_mul _)) fun y hy =>
      X.En_le ⟨ha.trans_le hy.1, hy.2.trans_lt hb⟩

/-- the mean height is near the height -/
lemma mean_near {a b s : ℝ} (ha : 0 < a) (hb : b < h) (hab : a ≤ b) (hs : 0 < s) :
    |N (fun z => (χ z).im) b - b| ≤
      |N (fun z => (χ z).im) a - a| +
        (s * (b - a) / 2 + (∫ y in a..b, N (En χ) y) / (2 * s)) :=
  by
  have hc := X.aI_cont
  have hE := N_int X.En_cont ha hb hab
  have h1 := X.im_mean ha hb hab
  have h2 :
    ‖∫ y in a..b, (N (fun z => (fderiv ℝ χ z I).im) y - 1)‖ ≤
      ∫ y in a..b, (s / 2 + N (En χ) y / (2 * s)) :=
    by
    refine
      intervalIntegral.norm_integral_le_of_norm_le hab
        (Filter.Eventually.of_forall fun y hy => ?_)
        ((continuous_const.intervalIntegrable _ _).add (hE.div_const _))
    have hy' : y ∈ Ioo 0 h := ⟨ha.trans hy.1, hy.2.trans_lt hb⟩
    have hcs := slice_cont hc hy'
    have e1 :
      N (fun z => (fderiv ℝ χ z I).im) y - 1 =
        ∫ x in (0 : ℝ)..1, ((fderiv ℝ χ (x + y * I) I).im - 1) :=
      by
      rw [intervalIntegral.integral_sub (hcs.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)];
      simp [N]
    have e2 : (N (fun z => (fderiv ℝ χ z I).im) y - 1) ^ 2 ≤ N (En χ) y :=
      by
      rw [e1]
      refine
        (mean_sq (hcs.sub continuous_const)).trans
          (intervalIntegral.integral_mono_on zero_le_one
            (((hcs.sub continuous_const).pow 2).intervalIntegrable _ _)
            ((slice_cont X.En_cont hy').intervalIntegrable _ _) fun x _ => ?_)
      have h3 := abs_im_le_norm (fderiv ℝ χ (x + y * I) I - I)
      rw [sub_im, I_im] at h3
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [sq_abs] at h4
      change ((fderiv ℝ χ (x + y * I) I).im - 1) ^ 2 ≤ _
      rw [En]; linarith [sq_nonneg ‖fderiv ℝ χ (x + y * I) 1 - 1‖]
    set v := N (fun z => (fderiv ℝ χ z I).im) y - 1 with hv
    have e3 : |v| ≤ s / 2 + v ^ 2 / (2 * s) :=
      by
      have h3 : 0 ≤ (|v| - s) ^ 2 / (2 * s) := by positivity
      have h4 : (|v| - s) ^ 2 / (2 * s) = v ^ 2 / (2 * s) + s / 2 - |v| := by
        rw [sub_sq, sq_abs]; field_simp; ring
      linarith
    rw [Real.norm_eq_abs]
    refine e3.trans (add_le_add_right ?_ _)
    gcongr
  have h3 :
    ∫ y in a..b, (N (fun z => (fderiv ℝ χ z I).im) y - 1) =
      (N (fun z => (χ z).im) b - b) - (N (fun z => (χ z).im) a - a) :=
    by
    rw [intervalIntegral.integral_sub (N_int hc ha hb hab)
        (continuous_const.intervalIntegrable _ _),
      ← h1];
    simp; ring
  have h4 :
    ∫ y in a..b, (s / 2 + N (En χ) y / (2 * s)) =
      s * (b - a) / 2 + (∫ y in a..b, N (En χ) y) / (2 * s) :=
    by
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        (hE.div_const _),
      intervalIntegral.integral_div];
    simp; ring
  rw [h3, h4, Real.norm_eq_abs] at h2
  have h5 :=
    abs_sub_abs_le_abs_sub (N (fun z => (χ z).im) b - b) (N (fun z => (χ z).im) a - a)
  linarith

end QI

/-! ### Inverses -/

/-- a continuous lift of a smooth map through a local diffeomorphism is smooth -/
lemma smooth_lift {p g : ℂ → ℂ} {z : ℂ} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hp : ContDiffAt ℝ n p (g z)) (hd : (fderiv ℝ p (g z)).det ≠ 0) (hg : ContinuousAt g z)
    (hpg : ContDiffAt ℝ n (fun z => p (g z)) z) : ContDiffAt ℝ n g z :=
  by
  set A := (fderiv ℝ p (g z)).toContinuousLinearEquivOfDetNeZero hd with hA
  have hf : HasFDerivAt p (A : ℂ →L[ℝ] ℂ) (g z) := by
    rw [hA, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero];
    exact (hp.differentiableAt hn).hasFDerivAt
  have h1 := hp.to_localInverse hf hn
  have h2 := (hp.hasStrictFDerivAt hf hn).eventually_left_inverse
  refine (h1.comp z hpg).congr_of_eventuallyEq ?_
  filter_upwards [hg.eventually h2] with v hv
  exact hv.symm

lemma det_bound (A : ℂ →L[ℝ] ℂ) (v : ℂ) : A.det * ‖v‖ ≤ ‖A‖ * ‖A v‖ :=
  by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' := norm_pos_iff.2 hv
  have h1 : ∀ v : ℂ, A v = v.re • A 1 + v.im • A I := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; apply Complex.ext <;> simp
  have h2 : A.det * ‖v‖ ^ 2 = (A v).re * (A (I * v)).im - (A (I * v)).re * (A v).im := by
    rw [det_eq, h1 v, h1 (I * v), Complex.sq_norm, normSq_apply]; simp; ring
  have h3 :
    (A v).re * (A (I * v)).im - (A (I * v)).re * (A v).im = (conj (A v) * A (I * v)).im :=
    by simp; ring
  have h4 : A.det * ‖v‖ ^ 2 ≤ ‖A v‖ * (‖A‖ * ‖v‖) :=
    by
    rw [h2, h3]
    refine (le_abs_self _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, RCLike.norm_conj]
    have := A.le_opNorm (I * v)
    rw [norm_mul, norm_I, one_mul] at this; gcongr
  have h5 : A.det * ‖v‖ * ‖v‖ ≤ ‖A‖ * ‖A v‖ * ‖v‖ := by
    linarith [h4, show A.det * ‖v‖ ^ 2 = A.det * ‖v‖ * ‖v‖ by ring]
  exact le_of_mul_le_mul_right h5 hv'

/-- a linear map `B` with `A ∘ B = r`, `r ≠ 0`, has the dilatation of `A` -/
lemma QR_inv {κ : ℝ} {A B : ℂ →L[ℝ] ℂ} {r : ℂ} (hr : r ≠ 0) (h : ∀ v, A (B v) = r * v)
    (hA : 0 < A.det ∧ QR κ A) : 0 < B.det ∧ QR κ B :=
  by
  have hr' := norm_pos_iff.2 hr
  have hd : A.det * B.det = ‖r‖ ^ 2 :=
    by
    have h1 : (A.comp B).det = A.det * B.det := by
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp]
    rw [← h1, det_eq]; simp only [ContinuousLinearMap.comp_apply, h];
    rw [Complex.sq_norm, normSq_apply]; simp
  have hB : 0 < B.det := pos_of_mul_pos_right (by rw [hd]; positivity) hA.1.le
  refine ⟨hB, ?_⟩
  have h2 : ‖B‖ ≤ ‖A‖ * ‖r‖ / A.det :=
    B.opNorm_le_bound (by have := hA.1; positivity) fun v =>
      by
      have := det_bound A (B v)
      rw [h, norm_mul] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ hA.1]; linarith
  have h3 : ‖A‖ ^ 2 ≤ κ * A.det := hA.2
  unfold QR
  calc
    ‖B‖ ^ 2 ≤ (‖A‖ * ‖r‖ / A.det) ^ 2 := by gcongr
    _ = ‖A‖ ^ 2 * (A.det * B.det) / A.det ^ 2 := by rw [hd]; ring
    _ ≤ κ * A.det * (A.det * B.det) / A.det ^ 2 := by have := hA.1; gcongr
    _ = κ * B.det := by have := hA.1.ne'; field_simp

/-- the inverse of a map of the class -/
lemma QI.inv {κ h h' : ℝ} {χ χ' : ℂ → ℂ} (X : QI κ h χ) (hc : ContinuousOn χ' (S h'))
    (hm : MapsTo χ' (S h') (S h)) (hr : ∀ w ∈ S h', χ (χ' w) = w) : QI κ h' χ' :=
  by
  have hs : ∀ w ∈ S h', ContDiffAt ℝ 1 χ' w := fun w hw =>
    by
    refine
      smooth_lift one_ne_zero (p := χ) (X.smooth.contDiffAt ((isOpen_S h).mem_nhds (hm hw)))
        (X.dil _ (hm hw)).1.ne' (hc.continuousAt ((isOpen_S h').mem_nhds hw)) ?_
    exact
      contDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_S h').mem_nhds hw) hr)
  refine
    ⟨fun w hw => (hs w hw).contDiffWithinAt, fun w hw => ?_, fun w hw => ?_,
      fun w hw w' hw' h => by rw [← hr w hw, h, hr w' hw']⟩
  · refine QR_inv (r := 1) one_ne_zero (fun v => ?_) (X.dil _ (hm hw))
    have h1 := (X.hasF (hm hw)).comp w ((hs w hw).differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (χ ∘ χ') (ContinuousLinearMap.id ℝ ℂ) w :=
      (hasFDerivAt_id w).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_S h').mem_nhds hw) hr)
    have h3 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h1.unique h2)
    simpa using h3
  · have hw1 : w + 1 ∈ S h' := by have := add_int_mem hw 1; rwa [Int.cast_one] at this
    have hz1 : χ' w + 1 ∈ S h := by have := add_int_mem (hm hw) 1; rwa [Int.cast_one] at this
    exact X.inj (hm hw1) hz1 (by rw [hr _ hw1, X.period _ (hm hw), hr w hw])

end MLC.CoverFacts
end

section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ComplexConjugate ContDiff

namespace MLC.CoverFacts
open MLC.Funnel MLC.Pseudo

/-! ## 13. The class of quasiconformal maps of cylinders, and `QCFacts` -/

/--
**`χ` is a lift of a smooth `κ`-quasiconformal homeomorphism `A_h₁ → A_h₂` that preserves the two
ends.** This is the class `Q` for which `QCFacts` and `CoverFact` are proved below.
-/
structure Qs (κ h₁ h₂ : ℝ) (χ : ℂ → ℂ) : Prop where
  homeo : CylHomeo h₁ h₂ χ
  smooth : ContDiffOn ℝ ∞ χ (S h₁)
  dil : ∀ z ∈ S h₁, 0 < (fderiv ℝ χ z).det ∧ QR κ (fderiv ℝ χ z)

lemma Qs.qi {κ h₁ h₂ : ℝ} {χ : ℂ → ℂ} (X : Qs κ h₁ h₂ χ) : QI κ h₁ χ :=
  ⟨X.smooth.of_le (by exact_mod_cast le_top), X.dil, X.homeo.period, X.homeo.injOn⟩

lemma circle_mem {h y : ℝ} (hy : y ∈ Ioo 0 h) {z : ℂ} (hz : z.im = y) : z ∈ S h := by
  rw [S, mem_ofPred_eq, hz]; exact hy

section
variable {h₁ h₂ : ℝ} {χ : ℂ → ℂ} (H : CylHomeo h₁ h₂ χ)
include H

/-- the region above a circle goes above any height below the image of the circle -/
lemma above {y s : ℝ} (hy : y ∈ Ioo 0 h₁) (hs : ∀ z : ℂ, z.im = y → s ≤ (χ z).im) {z : ℂ}
    (hz : z ∈ S h₁) (hzy : y ≤ z.im) : s ≤ (χ z).im :=
  by
  by_contra! hlt
  obtain ⟨χ', c1, c2, c3, c4⟩ := H.inv
  have hzm := H.maps hz
  obtain ⟨d, hd, hd'⟩ := H.lower' y hy.1
  set v := (χ z).im with hv
  have hv0 : 0 < v :=
    hzm.1
      -- the convex set of points of height at most `v`
  have hC : Convex ℝ {w : ℂ | 0 < w.im ∧ w.im ≤ v} :=
    (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_le v)
  have hCS : {w : ℂ | 0 < w.im ∧ w.im ≤ v} ⊆ S h₂ := fun w hw => ⟨hw.1, hw.2.trans_lt hzm.2⟩
  have hpre : IsPreconnected ((fun w => (χ' w).im) '' {w : ℂ | 0 < w.im ∧ w.im ≤ v}) :=
    hC.isPreconnected.image _ (continuous_im.comp_continuousOn (c1.mono hCS))
  set w₀ : ℂ := ((min (d / 2) v : ℝ) : ℂ) * I with hw₀
  have hw₀i : w₀.im = min (d / 2) v := by simp [hw₀]
  have hw₀m : w₀ ∈ {w : ℂ | 0 < w.im ∧ w.im ≤ v} :=
    ⟨by rw [hw₀i]; exact lt_min (by positivity) hv0, by rw [hw₀i]; exact min_le_right _ _⟩
  obtain ⟨u, hu, huy, hue⟩ :=
    hd' w₀ (hCS hw₀m) (by rw [hw₀i]; exact (min_le_left _ _).trans_lt (by linarith))
  have h1 : (χ' w₀).im < y := by rw [← hue, c3 hu]; exact huy
  have h2 : y ≤ (χ' (χ z)).im := by rw [c3 hz]; exact hzy
  obtain ⟨w, hw, hwy⟩ :=
    hpre.ordConnected.out ⟨w₀, hw₀m, rfl⟩ ⟨χ z, ⟨hv0, le_rfl⟩, rfl⟩ ⟨h1.le, h2⟩
  have h3 := hs (χ' w) hwy
  rw [c4 (hCS hw)] at h3
  linarith [hw.2]

/-- the height is bounded on a circle, away from the upper end -/
lemma circle_lt {y : ℝ} (hy : y ∈ Ioo 0 h₁) : ∃ T < h₂, ∀ z : ℂ, z.im = y → (χ z).im ≤ T := by
  obtain ⟨z₀, h1, h2⟩ := circle_max H.period H.cont hy
  exact ⟨_, (H.maps (circle_mem hy h1)).2, h2⟩

/-- the upper end goes to the upper end -/
lemma upper (h0 : 0 < h₁) {η : ℝ} (hη : 0 < η) : ∃ y ∈ Ioo 0 h₁, ∀ z ∈ S h₁, y < z.im → h₂ - η ≤
    (χ z).im := by
  obtain ⟨χ', c1, c2, c3, c4⟩ := H.inv
  have hh₂ : 0 < h₂ := by have := H.maps (add_mem_S (x := 0) (y := h₁ / 2)
      (by linarith) (by linarith)); exact this.1.trans this.2
  set s := max (h₂ - η) (h₂ / 2) with hs
  have hs0 : s ∈ Ioo 0 h₂ := ⟨lt_max_of_lt_right (by linarith), max_lt (by linarith) (by linarith)⟩
  -- the preimage of the circle of height `s` lies below some height `y`
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ Ioo 0 h₁, ∀ w : ℂ, w.im = s → (χ' w).im ≤ y := by
    have hper : ∀ w ∈ S h₂, χ' (w + 1) = χ' w + 1 := fun w hw => by
      have a1 : χ' w + 1 ∈ S h₁ := by have := add_int_mem (c2 hw) 1; rwa [Int.cast_one] at this
      rw [← c3 a1, H.period _ (c2 hw), c4 hw]
    obtain ⟨w₀, h1, h2⟩ := circle_max hper c1 hs0
    exact ⟨_, c2 (circle_mem hs0 h1), h2⟩
  refine ⟨y, hy, fun z hz hzy => ?_⟩
  suffices hsuff : s ≤ (χ z).im from (le_max_left _ _).trans hsuff
  by_contra! hlt
  -- then the whole region above `y` is mapped below `s`
  have hU : Convex ℝ {u : ℂ | y < u.im ∧ u.im < h₁} := (convex_halfSpace_im_gt y).inter
      (convex_halfSpace_im_lt h₁)
  have hUS : {u : ℂ | y < u.im ∧ u.im < h₁} ⊆ S h₁ := fun u hu => ⟨hy.1.trans hu.1, hu.2⟩
  have hpre : IsPreconnected ((fun u => (χ u).im) '' {u : ℂ | y < u.im ∧ u.im < h₁}) :=
      hU.isPreconnected.image _ (continuous_im.comp_continuousOn (H.cont.mono hUS))
  have hall : ∀ u ∈ {u : ℂ | y < u.im ∧ u.im < h₁}, (χ u).im < s := fun u hu => by
    by_contra! hle
    obtain ⟨w, hw, hws⟩ := hpre.ordConnected.out ⟨z, ⟨hzy, hz.2⟩, rfl⟩ ⟨u, hu, rfl⟩ ⟨hlt.le, hle⟩
    have := hy' (χ w) hws
    rw [c3 (hUS hw)] at this
    linarith [hw.1]
  obtain ⟨T, hT, hT'⟩ := circle_lt H hy
  set v := (max T s + h₂) / 2 with hv
  have hTs : max T s < h₂ := max_lt hT hs0.2
  have hvm : (0 : ℝ) < v ∧ v < h₂ := by
    have hsmax := hs0.1.trans_le (le_max_right T s)
    rw [hv]
    constructor <;> linarith
  have hwS := add_mem_S (x := 0) hvm.1 hvm.2
  have h1 := c4 hwS
  have h2 : (χ (χ' ((0 : ℝ) + v * I))).im = v := by rw [h1]; simp
  have h3 := c2 hwS
  rcases le_or_gt (χ' ((0 : ℝ) + v * I)).im y with h | h
  · have := H.below hy.2 hT' h3.1 h
    rw [h2] at this; have := le_max_left T s; linarith
  · have := hall _ ⟨h, h3.2⟩
    rw [h2] at this; have := le_max_right T s; linarith

/-- the mean height of low circles is small -/
lemma mean_low (hc : ContinuousOn χ (S h₁)) {η : ℝ} (hη : 0 < η) :
    ∃ d > 0,
      ∀ y ∈ Ioo 0 h₁, y < d → 0 ≤ N (fun z => (χ z).im) y ∧ N (fun z => (χ z).im) y ≤ η :=
  by
  obtain ⟨d, hd, hd'⟩ := H.lower η hη
  have hci : ContinuousOn (fun z => (χ z).im) (S h₁) := continuous_im.comp_continuousOn hc
  refine
    ⟨d, hd, fun y hy hyd =>
      ⟨intervalIntegral.integral_nonneg zero_le_one fun x _ =>
          (H.maps (add_mem_S hy.1 hy.2)).1.le,
        ?_⟩⟩
  have :=
    intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((slice_cont hci hy).intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable (μ := volume) (u := fun _ : ℝ => η) 0 1)
      fun x _ => hd' _ (add_mem_S (x := x) hy.1 hy.2) (by simpa using hyd)
  simpa [N] using this

end

section
variable {κ h₁ h₂ : ℝ} {χ : ℂ → ℂ} (X : Qs κ h₁ h₂ χ)
include X

lemma Qs.inv_qi {h : ℝ} (hh : h ≤ h₂) :
    ∃ χ' : ℂ → ℂ,
      QI κ h χ' ∧ (∀ w ∈ S h, χ' w ∈ S h₁ ∧ χ (χ' w) = w) ∧ ∀ z ∈ S h₁, χ' (χ z) = z :=
  by
  obtain ⟨χ', c1, c2, c3, c4⟩ := X.homeo.inv
  exact
    ⟨χ',
      X.qi.inv (c1.mono (S_mono hh)) (c2.mono_left (S_mono hh)) fun w hw =>
        c4 (S_mono hh hw),
      fun w hw => ⟨c2 (S_mono hh hw), c4 (S_mono hh hw)⟩, fun z hz => c3 hz⟩

/-- the modulus changes by at most the factor `κ` -/
theorem Qs.modulus (hκ : 1 ≤ κ) (h0 : 0 < h₁) : h₁ ≤ κ * h₂ ∧ h₂ ≤ κ * h₁ :=
  by
  have hh₂ : 0 < h₂ := by
    have := X.homeo.maps (add_mem_S (x := 0) (y := h₁ / 2) (by linarith) (by linarith));
    exact this.1.trans this.2
  obtain ⟨χ', d1, d2, -⟩ := X.inv_qi le_rfl
  exact
    ⟨X.qi.grotzsch hκ h0 fun z hz => ⟨(X.homeo.maps hz).1, (X.homeo.maps hz).2.le⟩,
      d1.grotzsch hκ hh₂ fun w hw => ⟨(d2 w hw).1.1, (d2 w hw).1.2.le⟩⟩

/-- the lowest point of the image of a circle -/
lemma Qs.low_le (hκ : 1 ≤ κ) {y s : ℝ} (hy : y ∈ Ioo 0 h₁)
    (hs : ∀ z : ℂ, z.im = y → s ≤ (χ z).im) : s ≤ κ * y :=
  by
  by_contra! hlt
  have hs0 : 0 < s := (mul_pos (one_pos.trans_le hκ) hy.1).trans hlt
  have hsh : s ≤ h₂ := by have := hs (y * I) (by simp); exact this.trans (X.homeo.maps (circle_mem
      hy (by simp))).2.le
  obtain ⟨χ', d1, d2, d3⟩ := X.inv_qi hsh
  have :=
    d1.grotzsch hκ hs0 (H := y) fun w hw =>
      ⟨(d2 w hw).1.1, by
        by_contra! h
        have h1 := above X.homeo hy hs (d2 w hw).1 h.le
        rw [(d2 w hw).2] at h1; exact absurd hw.2 (not_lt.2 h1)⟩
  linarith

/-- area below a circle -/
lemma Qs.area {a b H : ℝ} (ha : 0 < a) (hb : b < h₁) (hab : a ≤ b) (hH : ∀ z : ℂ, z.im =
    b → (χ z).im ≤ H) : ∫ y in a..b, N (fun z => (fderiv ℝ χ z).det) y ≤ H := by
  have hbm : b ∈ Ioo 0 h₁ := ⟨ha.trans_le hab, hb⟩
  have hH0 : 0 ≤ H := by have := hH (b * I) (by simp); exact (X.homeo.maps (circle_mem hbm
      (by simp))).1.le.trans this
  exact X.qi.area_le hH0 ha hb hab fun z hz => ⟨(X.homeo.maps ⟨ha.trans_le hz.1,
      hz.2.trans_lt hb⟩).1, X.homeo.below hb hH (ha.trans_le hz.1) hz.2⟩

lemma Qs.det_nonneg {y : ℝ} (hy : y ∈ Ioo 0 h₁) : 0 ≤ N (fun z => (fderiv ℝ χ z).det) y :=
  intervalIntegral.integral_nonneg zero_le_one fun _x _ => (X.dil _ (add_mem_S hy.1 hy.2)).1.le

/--
**The energy estimate.** The energy of `χ - id` below height `y₁` is small, if `κ` is near one
and `T` is large. No assumption on the position of the upper end. -/
theorem Qs.energy_le (hκ : 1 ≤ κ) {δ y₁ T : ℝ} (hδ : 0 < δ) (hδy : δ ≤ y₁) (hy₁ : y₁ < h₁)
    (hT : y₁ < T) :
    ∫ y in δ..y₁, N (En χ) y ≤
      2 * (κ - 1) * (κ * (T + 2)) + 2 * N (fun z => (χ z).im) δ + 4 / (T - y₁) :=
  by
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  have hδh : δ ∈ Ioo 0 h₁ := ⟨hδ, hδy.trans_lt hy₁⟩
  have hEn0 : ∀ y, 0 ≤ N (En χ) y := fun y =>
    intervalIntegral.integral_nonneg zero_le_one fun x _ => by unfold En; positivity
  have hEc := N_cont X.qi.En_cont
  have hdc := N_cont X.qi.det_cont
  have hTy : 0 < 4 / (T - y₁) := div_pos four_pos (by linarith)
  set M := fun y => N (fun z => (χ z).im) y with hM
  set a := fun y => ∫ s in δ..y, N (fun z => (fderiv ℝ χ z).det) s with ha
  have hen :
    ∀ y, δ ≤ y → y < h₁ → ∫ s in δ..y, N (En χ) s ≤ 2 * κ * a y - 2 * (M y - M δ) :=
    fun y h1 h2 => X.qi.energy hδ h2 h1
  rcases le_or_gt h₁ (T + 1) with hcase | hcase
  · -- the whole cylinder
    have hh := (X.modulus hκ (hδ.trans hδh.2)).2
    have hh2 : h₂ ≤ κ * (T + 2) := hh.trans (by gcongr; linarith)
    suffices hsuff : ∫ y in δ..y₁, N (En χ) y ≤ 2 * (κ - 1) * h₂ + 2 * M δ
      by
      have : 2 * (κ - 1) * h₂ ≤ 2 * (κ - 1) * (κ * (T + 2)) :=
        mul_le_mul_of_nonneg_left hh2 (by linarith)
      linarith
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨y, hy, hy'⟩ := upper X.homeo (hδ.trans hδh.2) (η := η / 2) (by positivity)
    set Y := (max y y₁ + h₁) / 2 with hY
    have hm : max y y₁ < h₁ := max_lt hy.2 hy₁
    have hY1 : max y y₁ < Y := by rw [hY]; linarith
    have hY2 : Y < h₁ := by rw [hY]; linarith
    have hYy : y₁ ≤ Y := (le_max_right _ _).trans hY1.le
    have hYm : Y ∈ Ioo 0 h₁ := ⟨(hδ.trans_le hδy).trans_le hYy, hY2⟩
    have h1 := hen Y (hδy.trans hYy) hY2
    have h2 : a Y ≤ h₂ :=
      X.area hδ hY2 (hδy.trans hYy) fun z hz => (X.homeo.maps (circle_mem hYm hz)).2.le
    have h3 : h₂ - η / 2 ≤ M Y :=
      by
      have :=
        intervalIntegral.integral_mono_on (μ := volume) zero_le_one
          (continuous_const.intervalIntegrable (μ := volume) (u := fun _ : ℝ => h₂ - η / 2)
            0 1)
          ((slice_cont X.qi.im_cont hYm).intervalIntegrable 0 1) fun x _ =>
          hy' _ (add_mem_S (x := x) hYm.1 hYm.2)
            (by simpa using (le_max_left _ _).trans_lt hY1)
      simpa [N, hM] using this
    have h4 : ∫ s in δ..y₁, N (En χ) s ≤ ∫ s in δ..Y, N (En χ) s :=
      intervalIntegral.integral_mono_interval le_rfl hδy hYy
        (Filter.Eventually.of_forall fun s => hEn0 s)
        (N_int X.qi.En_cont hδ hY2 (hδy.trans hYy))
    have h5 : 2 * κ * a Y ≤ 2 * κ * h₂ := by gcongr
    linarith
  · -- a long cylinder
    have hsubT : Icc T (T + 1) ⊆ Ioo 0 h₁ := fun y hy =>
      ⟨(hδ.trans_le hδy).trans (hT.trans_le hy.1), hy.2.trans_lt hcase⟩
    have hsub1 : Icc y₁ T ⊆ Ioo 0 h₁ := fun y hy =>
      ⟨(hδ.trans_le hδy).trans_le hy.1, hy.2.trans_lt (by linarith)⟩
    have hδT : δ ≤ T := hδy.trans hT.le
    have hadd :
      ∀ {g : ℂ → ℝ},
        ContinuousOn g (S h₁) →
          ∀ u v,
            δ ≤ u →
              u ≤ v →
                v < h₁ → (∫ s in δ..u, N g s) + ∫ s in u..v, N g s = ∫ s in δ..v, N g s :=
      fun hg u v h1 h2 h3 =>
      intervalIntegral.integral_add_adjacent_intervals (N_int hg hδ (h2.trans_lt h3) h1)
        (N_int hg (hδ.trans_le h1) h3 h2)
    have haT : a T ≤ κ * (T + 2) :=
      by
      have h1 :=
        ode (g := N fun z => (fderiv ℝ χ z).det) (a := T) (b := T + 1) (c := κ * (T + 1))
          (E₀ := a T) (lam := κ) (by linarith) hκ0 (hdc.mono hsubT)
          (fun y hy => X.det_nonneg (hsubT hy)) fun y hy =>
          by
          have hy' := hsubT hy
          rw [hadd X.qi.det_cont T y hδT hy.1 hy'.2]
          obtain ⟨z₀, hz₀, hmax⟩ := circle_max X.homeo.period X.homeo.cont hy'
          have h2 := X.area hδ hy'.2 (hδT.trans hy.1) hmax
          have h3 :=
            X.low_le hκ hy' (s := (χ z₀).im - √(κ * N (fun z => (fderiv ℝ χ z).det) y))
              fun z hz => by have := (abs_le.1 (X.qi.osc' hy' hz₀ hz)).2; linarith
          have h4 : κ * y ≤ κ * (T + 1) := by gcongr; exact hy.2
          linarith
      rw [add_sub_cancel_left, div_one] at h1
      linarith
    have h1 :=
      ode (g := N (En χ)) (a := y₁) (b := T) (c := 2 * (κ - 1) * (κ * (T + 2)) + 2 * M δ)
        (E₀ := ∫ y in δ..y₁, N (En χ) y) (lam := 4) hT four_pos (hEc.mono hsub1)
        (fun y _ => hEn0 y) fun y hy =>
        by
        have hy' := hsub1 hy
        rw [hadd X.qi.En_cont y₁ y hδy hy.1 hy'.2]
        have h2 := hen y (hδy.trans hy.1) hy'.2
        have h3 : a y ≤ M y + √(N (En χ) y) :=
          X.area hδ hy'.2 (hδy.trans hy.1) fun z hz => by
            have := (abs_le.1 (X.qi.near_mean hy' hz)).2; simp only [hM]; linarith
        have h4 : a y ≤ a T :=
          intervalIntegral.integral_mono_interval le_rfl (hδy.trans hy.1) hy.2
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
              X.det_nonneg ⟨hδ.trans hs.1, hs.2.trans_lt (by linarith)⟩)
            (N_int X.qi.det_cont hδ (by linarith) hδT)
        have h5 : 2 * (κ - 1) * a y ≤ 2 * (κ - 1) * (κ * (T + 2)) :=
          mul_le_mul_of_nonneg_left (h4.trans haT) (by linarith)
        have h6 : √(4 * N (En χ) y) = 2 * √(N (En χ) y) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        rw [h6]; linarith
    exact h1

end

/-- a continuous function with a small integral is small somewhere -/
lemma exists_small {g : ℝ → ℝ} {u v σ : ℝ} (huv : u < v) (hg : ContinuousOn g (Icc u v))
    (h : ∫ y in u..v, g y ≤ σ) : ∃ y ∈ Icc u v, g y ≤ σ / (v - u) :=
  by
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 huv.le) hg
  refine ⟨y, hy, ?_⟩
  have h1 :=
    intervalIntegral.integral_mono_on (μ := volume) huv.le
      (continuous_const.intervalIntegrable (μ := volume) (u := fun _ : ℝ => g y) u v)
      (hg.mono (by rw [uIcc_of_le huv.le])).intervalIntegrable fun s hs => hmin hs
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [le_div_iff₀ (sub_pos.2 huv)]; linarith

/--
**[Jas26a, Section 6.1]: compactness.** As `κ → 1`, the height of a fixed circle changes by
`o(1)`, uniformly in the cylinders. This is proved here by the length-area method, without the
compactness theorem for quasiconformal maps and Weyl's lemma. -/
theorem Qs_compact :
    ∀ t > 0,
      ∀ ε > 0,
        ∃ κ₀ > 1,
          ∀ κ h₁ h₂ χ,
            1 ≤ κ →
              κ ≤ κ₀ → t < h₁ → Qs κ h₁ h₂ χ → ∀ z : ℂ, z.im = t → |(χ z).im - t| ≤ ε :=
  by
  intro t ht ε hε
  set d := min (ε / 4) (t / 2) with hd
  have hd0 : 0 < d := lt_min (by positivity) (by positivity)
  have hdε : d ≤ ε / 4 := min_le_left _ _
  have hdt : d ≤ t / 2 := min_le_right _ _
  set b := t + d with hb
  have hb0 : 0 < b := by positivity
  set s := ε / (8 * (b + 1)) with hs
  have hs0 : 0 < s := by positivity
  set σ := min (d * (ε / 8) ^ 2) (s * ε / 8) with hσ
  have hσ0 : 0 < σ := lt_min (by positivity) (by positivity)
  set T := b + 1 + 16 / σ with hT
  have hT0 : 0 < T := by positivity
  refine
    ⟨1 + min 1 (min (σ / (16 * (T + 2))) (ε / (4 * (b + 1)))), by
      linarith [show 0 < min 1 (min (σ / (16 * (T + 2))) (ε / (4 * (b + 1)))) by
          positivity],
      fun κ h₁ h₂ χ hκ hκ₀ hth X => ?_⟩
  have k1 : κ - 1 ≤ 1 := by
    have := min_le_left 1 (min (σ / (16 * (T + 2))) (ε / (4 * (b + 1)))); linarith
  have k2 : κ - 1 ≤ σ / (16 * (T + 2)) := by
    have :=
      (min_le_right 1 (min (σ / (16 * (T + 2))) (ε / (4 * (b + 1))))).trans
        (min_le_left _ _);
    linarith
  have k3 : κ - 1 ≤ ε / (4 * (b + 1)) := by
    have :=
      (min_le_right 1 (min (σ / (16 * (T + 2))) (ε / (4 * (b + 1))))).trans
        (min_le_right _ _);
    linarith
      -- circles of almost constant height
  have circ :
    ∀ u v : ℝ,
      t / 2 ≤ u →
        v - u = d →
          v ≤ b → v < h₁ → ∃ y ∈ Icc u v, ∀ z : ℂ, z.im = y → |(χ z).im - y| ≤ ε / 2 :=
    by
    intro u v hu huv hvb hvh
    have huv' : u < v := by linarith
    have hu0 : 0 < u := by linarith
    obtain ⟨d₁, hd₁, hlow⟩ :=
      mean_low X.homeo X.homeo.cont (η := min (σ / 8) (ε / 16)) (by positivity)
    set δ := min (min (d₁ / 2) u) (ε / 16) with hδ
    have hδ0 : 0 < δ := by positivity
    have hδu : δ ≤ u := (min_le_left _ _).trans (min_le_right _ _)
    have hδε : δ ≤ ε / 16 := min_le_right _ _
    have hδd : δ < d₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    obtain ⟨m0, m1⟩ := hlow δ ⟨hδ0, by linarith⟩ hδd
    have m2 := m1.trans (min_le_left _ _)
    have m3 := m1.trans (min_le_right _ _)
    have hEn0 : ∀ y, 0 ≤ N (En χ) y := fun y =>
      intervalIntegral.integral_nonneg zero_le_one fun x _ => by unfold En; positivity
    have hT16 : 16 / σ ≤ T - v := by rw [hT]; linarith
    have hE : ∫ y in δ..v, N (En χ) y ≤ σ :=
      by
      have h1 :=
        X.energy_le hκ hδ0 (hδu.trans huv'.le) hvh (T := T)
          (by linarith [show 0 < 16 / σ by positivity])
      have h2 : 4 / (T - v) ≤ σ / 4 := by
        calc
          4 / (T - v) ≤ 4 / (16 / σ) := by gcongr
          _ = σ / 4 := by field_simp; norm_num
      have h3 : 2 * (κ - 1) * (κ * (T + 2)) ≤ σ / 4 := by
        calc
          2 * (κ - 1) * (κ * (T + 2)) ≤ 2 * (σ / (16 * (T + 2))) * (2 * (T + 2)) := by
            gcongr; linarith
          _ = σ / 4 := by field_simp; norm_num
      linarith
    have hE' : ∀ y ∈ Icc u v, ∫ y in δ..y, N (En χ) y ≤ σ := fun y hy =>
      (intervalIntegral.integral_mono_interval le_rfl (hδu.trans hy.1) hy.2
            (Filter.Eventually.of_forall fun s => hEn0 s)
            (N_int X.qi.En_cont hδ0 hvh (hδu.trans huv'.le))).trans
        hE
    have hE'' : ∫ y in u..v, N (En χ) y ≤ σ :=
      (intervalIntegral.integral_mono_interval hδu huv'.le le_rfl
            (Filter.Eventually.of_forall fun s => hEn0 s)
            (N_int X.qi.En_cont hδ0 hvh (hδu.trans huv'.le))).trans
        hE
    obtain ⟨y, hy, hy'⟩ :=
      exists_small huv'
        ((N_cont X.qi.En_cont).mono fun y hy => ⟨hu0.trans_le hy.1, hy.2.trans_lt hvh⟩) hE''
    refine ⟨y, hy, fun z hz => ?_⟩
    have hyh : y ∈ Ioo 0 h₁ := ⟨hu0.trans_le hy.1, hy.2.trans_lt hvh⟩
    have h1 := X.qi.near_mean hyh hz
    have h2 : √(N (En χ) y) ≤ ε / 8 :=
      by
      refine Real.sqrt_le_iff.2 ⟨by positivity, hy'.trans ?_⟩
      rw [huv, div_le_iff₀ hd0]; exact (min_le_left _ _).trans (by rw [mul_comm])
    have h3 := X.qi.mean_near hδ0 hyh.2 (hδu.trans hy.1) hs0
    have h4 : |N (fun z => (χ z).im) δ - δ| ≤ ε / 16 := abs_le.2 ⟨by linarith, by linarith⟩
    have h5 : s * (y - δ) / 2 ≤ ε / 16 :=
      by
      have a1 : s * (y - δ) ≤ s * (b + 1) := by gcongr; linarith [hy.2]
      have a2 : s * (b + 1) = ε / 8 := by rw [hs]; field_simp
      linarith
    have h6 : (∫ y in δ..y, N (En χ) y) / (2 * s) ≤ ε / 16 :=
      by
      rw [div_le_iff₀ (by positivity)]
      have := (hE' y hy).trans (min_le_right _ _); linarith
    have h7 := abs_sub_le (χ z).im (N (fun z => (χ z).im) y) y
    linarith
  intro z hz
  have hzS : z ∈ S h₁ := circle_mem ⟨ht, hth⟩ hz
  obtain ⟨y₁, hy₁, hc₁⟩ := circ (t - d) t (by linarith) (by ring) (by linarith) hth
  have hlow : t - ε ≤ (χ z).im :=
    by
    have hy1 : y₁ ∈ Ioo 0 h₁ := ⟨by linarith [hy₁.1], hy₁.2.trans_lt hth⟩
    refine
      le_trans ?_
        (above X.homeo hy1 (s := y₁ - ε / 2)
          (fun w hw => by have := (abs_le.1 (hc₁ w hw)).1; linarith) hzS
          (by rw [hz]; exact hy₁.2))
    linarith [hy₁.1]
  have hup : (χ z).im ≤ t + ε :=
    by
    rcases le_or_gt h₁ b with h | h
    · have h1 := (X.homeo.maps hzS).2
      have h2 := (X.modulus hκ (ht.trans hth)).2
      have h3 : κ * h₁ ≤ κ * b := by gcongr
      have h4 : (κ - 1) * b ≤ ε / 4 := by
        calc
          (κ - 1) * b ≤ ε / (4 * (b + 1)) * (b + 1) := by gcongr; linarith
          _ = ε / 4 := by field_simp
      nlinarith
    · obtain ⟨y₂, hy₂, hc₂⟩ := circ t b (by linarith) (by rw [hb]; ring) le_rfl h
      have :=
        X.homeo.below (hy₂.2.trans_lt h) (T := y₂ + ε / 2)
          (fun w hw => by have := (abs_le.1 (hc₂ w hw)).2; linarith) (z := z)
          (by rw [hz]; exact ht) (by rw [hz]; exact hy₂.1)
      linarith [hy₂.2]
  exact abs_le.2 ⟨by linarith, by linarith⟩

end MLC.CoverFacts
end

section
open Set Filter Topology Complex Metric Function
open scoped Real ComplexConjugate ContDiff

namespace MLC.CoverFacts
open MLC.Annul MLC.Harnack MLC.Funnel MLC.Pseudo

/-! ## 14. Round annuli -/

/-- the exponential covering `z ↦ e^{-2πiz}` -/
noncomputable def ex (z : ℂ) : ℂ := exp (-(2 * π * I) * z)

/-- a logarithm for `ex` -/
noncomputable def lo (v : ℂ) : ℂ := I * log v / (2 * π)

/-- the round annulus of modulus `H` -/
def Ra (H : ℝ) : Set ℂ := {v | 1 < ‖v‖ ∧ ‖v‖ < Real.exp (2 * π * H)}

lemma tpi : (2 * π * I : ℂ) ≠ 0 := by
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp [this]

lemma ex_ne (z : ℂ) : ex z ≠ 0 := exp_ne_zero _

lemma ex_norm (z : ℂ) : ‖ex z‖ = Real.exp (2 * π * z.im) := by rw [ex, norm_exp]; congr 1; simp

lemma ex_eq {z w : ℂ} : ex z = ex w ↔ ∃ n : ℤ, w = z + n := by
  unfold ex
  rw [exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, mul_left_cancel₀ tpi (by linear_combination hn)⟩
  · rintro ⟨n, rfl⟩; exact ⟨n, by ring⟩

lemma ex_add (z : ℂ) (n : ℤ) : ex (z + n) = ex z := (ex_eq.2 ⟨n, rfl⟩).symm

lemma ex_add_one (z : ℂ) : ex (z + 1) = ex z := by have := ex_add z 1; rwa [Int.cast_one] at this

lemma ex_lo {v : ℂ} (hv : v ≠ 0) : ex (lo v) = v :=
  by
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have : -(2 * π * I) * (I * log v / (2 * π)) = log v := by field_simp; linear_combination (-log
      v) * I_sq
  rw [ex, lo, this, exp_log hv]

lemma ex_mem {H : ℝ} {z : ℂ} : ex z ∈ Ra H ↔ z ∈ S H := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  change 1 < ‖ex z‖ ∧ ‖ex z‖ < _ ↔ 0 < z.im ∧ z.im < H
  rw [ex_norm, Real.one_lt_exp_iff, Real.exp_lt_exp, mul_lt_mul_iff_right₀ h2]
  exact and_congr_left' (mul_pos_iff_of_pos_left h2)

lemma ex_strict (z : ℂ) : HasStrictDerivAt ex (ex z * -(2 * π * I)) z :=
  by
  have :=
    (hasStrictDerivAt_exp (-(2 * π * I) * z)).comp z
      ((hasStrictDerivAt_id z).const_mul (-(2 * π * I)))
  rw [mul_one] at this; exact this

lemma ex_diff : Differentiable ℂ ex := fun z => (ex_strict z).hasDerivAt.differentiableAt

lemma ex_d (z : ℂ) : ex z * -(2 * π * I) ≠ 0 := mul_ne_zero (ex_ne z) (neg_ne_zero.2 tpi)

lemma Ra_ne {H : ℝ} {v : ℂ} (hv : v ∈ Ra H) : v ≠ 0 := norm_pos_iff.1 (one_pos.trans hv.1)

lemma Ra_open (H : ℝ) : IsOpen (Ra H) := by
  have h1 : IsOpen {v : ℂ | 1 < ‖v‖} := isOpen_lt continuous_const continuous_norm
  exact h1.inter (isOpen_lt continuous_norm continuous_const)

lemma lo_mem {H : ℝ} {v : ℂ} (hv : v ∈ Ra H) : lo v ∈ S H := ex_mem.1 (by rwa [ex_lo (Ra_ne hv)])

lemma Ra_eq (H : ℝ) : Ra H = ex '' S H := by
  ext v; exact ⟨fun h => ⟨_, lo_mem h, ex_lo (Ra_ne h)⟩, by rintro ⟨z, hz, rfl⟩; exact ex_mem.2 hz⟩

/-- lifts to the logarithm on convex sets -/
lemma ex_lift {C : Set ℂ} (hC : Convex ℝ C) {g : ℂ → ℂ} (hg : ContinuousOn g C)
    (h0 : ∀ y ∈ C, g y ≠ 0) {y₀ a : ℂ} (hy : y₀ ∈ C) (ha : ex a = g y₀) :
    ∃ G : ℂ → ℂ, ContinuousOn G C ∧ (∀ y ∈ C, ex (G y) = g y) ∧ G y₀ = a := by
  classical
  have : ContractibleSpace C := hC.contractibleSpace ⟨_, hy⟩
  have : LocallyPathConnectedSpace C := hC.locallyPathConnectedSpace
  obtain ⟨L, ⟨h1, h2⟩, -⟩ :=
    isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      (⟨fun y : C => g y, continuousOn_iff_continuous_domRestrict.1 hg⟩ : C(C, ℂ)) (a₀ :=
      ⟨y₀, hy⟩) (e₀ := -(2 * π * I) * a) ha (fun y => h0 y y.property)
  have h2 : ∀ y : C, exp (L y) = g y := fun y => congrFun h2 y
  have hn := neg_ne_zero.2 tpi
  refine ⟨fun y => if h : y ∈ C then L ⟨y, h⟩ / -(2 * π * I) else 0, ?_, fun y hy => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have :
      (C.domRestrict fun y => if h : y ∈ C then L ⟨y, h⟩ / -(2 * π * I) else 0) = fun y =>
        L y / -(2 * π * I) :=
      by ext y; simp [Set.domRestrict]
    rw [this]; exact L.continuous.div_const _
  · simp only [hy, dite_true]; rw [ex, mul_div_cancel₀ _ hn, h2]
  · simp only [hy, dite_true]; rw [h1, mul_div_cancel_left₀ _ hn]

/-- the round annulus as an annular cover -/
theorem round_AC {H : ℝ} (hH : 0 < H) : AC (closedBall 0 1) (Ra H) ex H :=
  by
  have hp : 0 < 2 * π := by positivity
  refine
    ⟨hH, ex_diff.differentiableOn, fun z hz => ex_mem.2 hz, fun z _ => by
      rw [(ex_strict z).hasDerivAt.deriv]; exact ex_d z, fun z _ => ex_add_one z,
      fun y hy => ⟨_, lo_mem hy, ex_lo (Ra_ne hy)⟩, fun C hC g hg hgm y₀ hy a ha hPa => ?_,
      fun O hO hKO => ?_, ⟨1, one_pos, fun z _ w _ _ _ h => ex_eq.1 h⟩, fun t ht => ?_⟩
  · obtain ⟨G, h1, h2, h3⟩ := ex_lift hC hg (fun y hy => Ra_ne (hgm hy)) hy hPa
    exact ⟨G, h1, fun y hy => ex_mem.1 (by rw [h2 y hy]; exact hgm hy), h2, h3⟩
  · obtain ⟨δ, hδ, h1⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hO hKO
    rw [thickening_closedBall hδ zero_le_one] at h1
    refine
      ⟨Real.log (δ + 1) / (2 * π), div_pos (Real.log_pos (by linarith)) hp, fun z hz h =>
        h1 ?_⟩
    rw [lt_div_iff₀ hp] at h
    rw [mem_ball_zero_iff, ex_norm, ← Real.lt_log_iff_exp_lt (by linarith)]; linarith
  · refine
      ⟨ball 0 (Real.exp (2 * π * min t H)), isOpen_ball,
        closedBall_subset_ball (Real.one_lt_exp_iff.2 (by positivity)), fun u hu hu' => ?_⟩
    rw [mem_ball_zero_iff] at hu
    rw [mem_closedBall_zero_iff, not_le] at hu'
    have h1 := lo_mem (H := min t H) ⟨hu', hu⟩
    exact
      ⟨lo u, S_mono (min_le_right _ _) h1, h1.2.trans_le (min_le_left _ _),
        ex_lo (norm_pos_iff.1 (by linarith))⟩

/-- the disk as a full continuum -/
lemma ext_disk : Ext (closedBall 0 1) (fun z => z) (fun z => z) :=
  ⟨differentiableOn_id, fun w hw h => by rw [mem_closedBall_zero_iff] at h; linarith,
    tendsto_id, tendsto_id, fun u hu => by rwa [mem_closedBall_zero_iff, not_le] at hu,
    fun _ _ => rfl, fun _ _ => rfl⟩

lemma disk_nontrivial : (closedBall (0 : ℂ) 1).Nontrivial := ⟨0, by simp, 1, by simp, zero_ne_one⟩

lemma int_diff {C : Set ℂ} (hC : IsPreconnected C) {f g : ℂ → ℂ} (hf : ContinuousOn f C)
    (hg : ContinuousOn g C) (h : ∀ z ∈ C, ex (f z) = ex (g z)) (hn : C.Nonempty) :
    ∃ N : ℤ, ∀ z ∈ C, f z = g z + N :=
  by
  obtain ⟨z₀, hz₀⟩ := hn
  obtain ⟨N, hN⟩ := ex_eq.1 (h z₀ hz₀).symm
  refine ⟨N, fun z hz => ?_⟩
  have h1 :=
    const_of_exp_eq_one (f := fun z => -(2 * π * I) * (f z - g z)) hC
      (continuousOn_const.mul (hf.sub hg))
      (fun s hs => by
        have := h s hs
        unfold ex at this
        rw [mul_sub, exp_sub, this, div_self (exp_ne_zero _)])
      hz hz₀
  have h2 := mul_left_cancel₀ (neg_ne_zero.2 tpi) h1
  linear_combination h2 + hN

/-! ## 15. Homeomorphic parametrizations of ring domains -/

/--
`V` is a parametrization of the ring domain `Y` by the cylinder `A_H`, and `j` lifts the
uniformization `P` of `Y` through `V`. Then the lift of `V` through `P` is a homeomorphism of
cylinders.
-/
theorem ring_homeo {K Y : Set ℂ} {P V j : ℂ → ℂ} {m H : ℝ} (A : AC K Y P m)
    (hd : Disjoint K Y) (hVc : ContinuousOn V (S H)) (hVm : MapsTo V (S H) Y)
    (hVi : ∀ z ∈ S H, ∀ w ∈ S H, V z = V w → ∃ n : ℤ, w = z + n)
    (hjc : ContinuousOn j (S m)) (hjm : MapsTo j (S m) (S H))
    (hjp : ∀ z ∈ S m, j (z + 1) = j z + 1) (hj : ∀ z ∈ S m, V (j z) = P z)
    (hlow : ∀ O, IsOpen O → K ⊆ O → ∃ ε > 0, ∀ z ∈ S H, z.im < ε → V z ∈ O)
    (hlow' : ∀ t > 0, ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ z ∈ S H, V z ∈ O → z.im < t) :
    ∃ χ,
      CylHomeo H m χ ∧
        (∀ z ∈ S H, P (χ z) = V z) ∧ (∀ z ∈ S m, χ (j z) = z) ∧ ∀ z ∈ S H, j (χ z) = z :=
  by
  have ha := mid_mem A.h_pos
  set a : ℂ := ((m / 2 : ℝ) : ℂ) * I
  obtain ⟨χ, c1, c2, c3, c4⟩ :=
    A.lift _ (convex_S H) V hVc hVm (j a) (hjm ha) a ha (hj a ha).symm
  have h1 : ∀ z ∈ S m, χ (j z) = z :=
    A.uniq (convex_S m).isPreconnected (f := fun z => χ (j z)) (g := fun z => z)
      (c1.comp hjc hjm) continuousOn_id (fun z hz => c2 (hjm hz))
      (fun z hz => by rw [c3 _ (hjm hz), hj z hz]) ha c4
  have h2 : ∀ z ∈ S H, ∃ n : ℤ, j (χ z) = z + n := fun z hz =>
    hVi z hz _ (hjm (c2 hz)) (by rw [hj _ (c2 hz), c3 z hz])
  have h3 : ∀ z ∈ S H, j (χ z) = z := fun z hz =>
    by
    obtain ⟨N, hN⟩ :=
      int_diff (convex_S H).isPreconnected (hjc.comp c1 c2) continuousOn_id
        (fun z hz => by
          obtain ⟨n, hn⟩ := h2 z hz
          change ex (j (χ z)) = ex z
          rw [hn, ex_add])
        ⟨_, hjm ha⟩
    have h4 : j (χ (j a)) = j a + N := hN _ (hjm ha)
    rw [c4] at h4
    have h5 : j (χ z) = z + N := hN z hz
    rw [h5]; linear_combination -h4
  have h4 : ∀ z ∈ S H, χ (z + 1) = χ z + 1 := fun z hz =>
    by
    have := h1 _ (add_one_mem (c2 hz))
    rwa [hjp _ (c2 hz), h3 z hz] at this
  refine
    ⟨χ, ⟨c1, c2, h4, ⟨j, hjc, hjm, h3, h1⟩, fun η hη => ?_, fun t ht => ?_⟩, c3, h1, h3⟩
  · obtain ⟨O, o1, o2, o3⟩ := A.onto η hη
    obtain ⟨d, hd', k⟩ := hlow O o1 o2
    refine ⟨d, hd', fun z hz hzd => ?_⟩
    obtain ⟨z', hz', hzt, he⟩ := o3 _ (k z hz hzd) fun h => disjoint_left.1 hd h (hVm hz)
    obtain ⟨n, hn⟩ := hVi z hz _ (hjm hz') (by rw [hj z' hz', he])
    have h5 := h1 z' hz'
    rw [hn, per_int (f := χ) (c := 1) h4 hz n] at h5
    have h6 := congrArg im h5
    simp at h6; linarith
  · obtain ⟨O, o1, o2, o3⟩ := hlow' t ht
    obtain ⟨d, hd', k⟩ := A.low O o1 o2
    exact
      ⟨d, hd', fun w hw hwd =>
        ⟨j w, hjm hw, o3 _ (hjm hw) (by rw [hj w hw]; exact k w hw hwd), h1 w hw⟩⟩

/-! ## 16. Conformal changes of the dilatation -/

lemma dil_conf {κ : ℝ} {A B : ℂ →L[ℝ] ℂ} {a a' b b' : ℂ} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hb : b ≠ 0) (hb' : b' ≠ 0) (h : ∀ v, a * B (a' * v) = b * A (b' * v))
    (hA : 0 < A.det ∧ QR κ A) : 0 < B.det ∧ QR κ B :=
  by
  set M : ℂ → ℂ →L[ℝ] ℂ := fun u => (ContinuousLinearMap.mul ℂ ℂ u).restrictScalars ℝ with
    hM
  have hMv : ∀ u v, M u v = u * v := fun u v => rfl
  have hMd : ∀ u ≠ 0, 0 < (M u).det := fun u hu =>
    by
    have h1 : (M u).det = ‖u‖ ^ 2 := by
      rw [det_eq]; simp only [hMv]
      rw [Complex.sq_norm, normSq_apply]; simp
    rw [h1]; have := norm_pos_iff.2 hu; positivity
  have hc : B = (M (b / a)).comp (A.comp (M (b' / a'))) := by
    ext1 v
    have := h (v / a')
    simp only [ContinuousLinearMap.comp_apply, hMv]
    rw [mul_div_cancel₀ _ ha', show b' * (v / a') = b' / a' * v by ring] at this
    refine mul_left_cancel₀ ha (this.trans ?_)
    rw [← mul_assoc, mul_div_cancel₀ _ ha]
  have hdc : ∀ A B : ℂ →L[ℝ] ℂ, (A.comp B).det = A.det * B.det := fun A B => by
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp]
  refine ⟨?_, ?_⟩
  · rw [hc, hdc, hdc];
    exact mul_pos (hMd _ (div_ne_zero hb ha)) (mul_pos hA.1 (hMd _ (div_ne_zero hb' ha')))
  · have := (QR_holo (hMv (b / a))).comp (hA.2.comp (QR_holo (hMv (b' / a'))))
    rw [hc]; rwa [one_mul, mul_one] at this

/-- A continuous lift `χ` of a smooth quasiconformal `W` through a holomorphic covering, `P ∘ χ =
W ∘ Q`, is smooth and quasiconformal. -/
lemma lift_dil {κ : ℝ} {n : WithTop ℕ∞} (hn : n ≠ 0) (hn' : n ≤ ∞) {P Q W χ : ℂ → ℂ} {z : ℂ} (hP :
    AnalyticAt ℂ P (χ z)) (hP' : deriv P (χ z) ≠ 0) (hQ : AnalyticAt ℂ Q z) (hQ' : deriv Q z ≠ 0)
    (hW : ContDiffAt ℝ n W (Q z)) (hWd : 0 < (fderiv ℝ W (Q z)).det ∧ QR κ (fderiv ℝ W (Q z))) (hχ
        : ContinuousAt χ z) (he : ∀ᶠ y in 𝓝 z, P (χ y) = W (Q y)) :
    ContDiffAt ℝ n χ z ∧ 0 < (fderiv ℝ χ z).det ∧ QR κ (fderiv ℝ χ z) := by
  have sm : ∀ {f : ℂ → ℂ} {x : ℂ}, AnalyticAt ℂ f x → ContDiffAt ℝ n f x ∧ ∀ v, fderiv ℝ f x v =
      deriv f x * v := fun {f x} hf => by
    refine ⟨((hf.contDiffAt (n := ∞)).restrict_scalars ℝ).of_le hn', fun v => ?_⟩
    rw [(hf.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]; simp [mul_comm]
  obtain ⟨p1, p2⟩ := sm hP
  obtain ⟨q1, q2⟩ := sm hQ
  have hdet : (fderiv ℝ P (χ z)).det ≠ 0 := by
    have h1 : (fderiv ℝ P (χ z)).det = ‖deriv P (χ z)‖ ^ 2 := by
      rw [det_eq]
      simp only [p2]
      rw [Complex.sq_norm, normSq_apply]
      simp
    rw [h1]; have := norm_pos_iff.2 hP'; positivity
  have hs : ContDiffAt ℝ n χ z := smooth_lift hn p1 hdet hχ ((hW.comp z q1).congr_of_eventuallyEq
      he)
  refine ⟨hs, dil_conf (A := fderiv ℝ W (Q z)) (a := deriv P (χ z)) (a' := 1) (b := 1) (b' :=
      deriv Q z) hP' one_ne_zero one_ne_zero hQ' (fun v => ?_) hWd⟩
  have h1 := (p1.differentiableAt hn).hasFDerivAt.comp z (hs.differentiableAt hn).hasFDerivAt
  have h2 := ((hW.differentiableAt hn).hasFDerivAt.comp z (q1.differentiableAt
      hn).hasFDerivAt).congr_of_eventuallyEq he
  have h3 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, p2, q2] at h3
  rw [one_mul, one_mul]; exact h3

/-! ## 17. `QCFacts` -/

/-- uniformization of the image of the lower part of a cylinder -/
theorem Qs_sub (hU : PlaneUnif) {κ h₁ h₂ : ℝ} {χ : ℂ → ℂ} {t : ℝ} (hκ : 1 ≤ κ)
    (X : Qs κ h₁ h₂ χ) (ht : 0 < t) (hth : t < h₁) :
    ∃ m' e,
      t / κ ≤ m' ∧
        DifferentiableOn ℂ e (S m') ∧
          InjOn e (S m') ∧
            (∀ z ∈ S m', e (z + 1) = e z + 1) ∧
              e '' S m' = χ '' S t ∧
                (∀ η > 0, ∃ d > 0, ∀ z ∈ S m', z.im < d → (e z).im ≤ η) :=
  by
  have hh₂ : 0 < h₂ := by have := X.homeo.maps (mid_mem (ht.trans hth)); exact this.1.trans this.2
  have hsub : S t ⊆ S h₁ := S_mono hth.le
  obtain ⟨χ', c1, c2, c3, c4⟩ := X.homeo.inv
  set Y : Set ℂ := (fun z => ex (χ z)) '' S t with hY
  have hYR : Y ⊆ Ra h₂ := by rintro _ ⟨z, hz, rfl⟩; exact ex_mem.2 (X.homeo.maps (hsub hz))
  have hKY : Disjoint (closedBall (0 : ℂ) 1) Y :=
    disjoint_left.2 fun v hv hv' => by
      rw [mem_closedBall_zero_iff] at hv
      linarith [(hYR hv').1]
        -- the filled ring domain is open
  have hYo : IsOpen Y :=
    by
    have h1 := X.homeo.isOpen_image (isOpen_S t) hsub
    have h2 : Y = ex '' (χ '' S t) := by rw [image_image]
    rw [h2, isOpen_iff_mem_nhds]
    rintro _ ⟨w, hw, rfl⟩
    rw [← (ex_strict w).map_nhds_eq (ex_d w)]; exact image_mem_map (h1.mem_nhds hw)
  have hKYo : IsOpen (closedBall (0 : ℂ) 1 ∪ Y) :=
    by
    obtain ⟨d, hd, k⟩ := X.homeo.lower' t ht
    have hd' : 0 < min d h₂ := lt_min hd hh₂
    have h1 : closedBall (0 : ℂ) 1 ∪ Y = ball 0 (Real.exp (2 * π * min d h₂)) ∪ Y :=
      by
      refine
        Subset.antisymm
          (union_subset_union_left _
            (closedBall_subset_ball (Real.one_lt_exp_iff.2 (by positivity))))
          (union_subset (fun v hv => ?_) subset_union_right)
      rcases le_or_gt ‖v‖ 1 with h | h
      · exact Or.inl (mem_closedBall_zero_iff.2 h)
      · right
        have h2 : v ∈ Ra (min d h₂) := ⟨h, mem_ball_zero_iff.1 hv⟩
        have h3 := lo_mem h2
        obtain ⟨z, hz, hzt, he⟩ :=
          k _ (S_mono (min_le_right _ _) h3) (h3.2.trans_le (min_le_left _ _))
        exact ⟨z, ⟨hz.1, hzt⟩, by simp only []; rw [he, ex_lo (Ra_ne h2)]⟩
    rw [h1]; exact isOpen_ball.union hYo
  have hYeq : (closedBall (0 : ℂ) 1 ∪ (closedBall (0 : ℂ) 1 ∪ Y)ᶜ)ᶜ = Y :=
    by
    ext v; simp only [mem_compl_iff, Set.mem_union]
    have : v ∈ closedBall (0 : ℂ) 1 → v ∉ Y := fun h h' => disjoint_left.1 hKY h h'
    tauto
  have hYc : IsConnected Y :=
    ((convex_S t).isConnected ⟨_, mid_mem ht⟩).image _
      (ex_diff.continuous.comp_continuousOn (X.homeo.cont.mono hsub))
  obtain ⟨P, m, A⟩ :=
    exists_AC hU ext_disk (isCompact_closedBall 0 1) disk_nontrivial hKYo.isClosed_compl
      (disjoint_left.2 fun v hv h => h (Or.inl hv)) (by rw [hYeq]; exact hYc)
      (by
        rw [hYeq]
        exact isBounded_ball.subset
            (fun v hv => mem_ball_zero_iff.2 (hYR hv).2 :
              Y ⊆ ball 0 (Real.exp (2 * π * h₂))))
  rw [hYeq] at A
  obtain ⟨e, he, hee⟩ :=
    (round_AC hh₂).lift_LM
      (disjoint_left.2 fun v hv h => by rw [mem_closedBall_zero_iff] at hv; linarith [h.1])
      A.h_pos A.diff.continuousOn (fun z hz => hYR (A.maps hz)) A.period A.low A.inj A.onto
      ⟨1, one_pos, A.diff.mono inter_subset_left⟩
        -- `e` maps into the image of the lower part
  have him : ∀ z ∈ S m, ∃ w ∈ S t, χ w = e z := fun z hz =>
    by
    obtain ⟨w, hw, hwe⟩ := A.maps hz
    obtain ⟨n, hn⟩ := ex_eq.1 (hwe.trans (hee z hz).symm)
    refine ⟨w + n, add_int_mem hw n, ?_⟩
    have := per_int (f := χ) (c := 1) X.homeo.period (hsub hw) n
    rw [this, hn, mul_one]
  have hj : ∀ z ∈ S m, χ' (e z) ∈ S t ∧ χ (χ' (e z)) = e z := fun z hz =>
    by
    obtain ⟨w, hw, hwe⟩ := him z hz
    exact ⟨by rw [← hwe, c3 (hsub hw)]; exact hw, c4 (he.maps hz)⟩
  have hjc : ContinuousOn (fun z => χ' (e z)) (S m) := c1.comp he.cont he.maps
  obtain ⟨g, g1, g2, g3, g4⟩ :=
    ring_homeo (V := fun z => ex (χ z)) (j := fun z => χ' (e z)) (H := t) A hKY
      (ex_diff.continuous.comp_continuousOn (X.homeo.cont.mono hsub))
      (fun z hz => ⟨z, hz, rfl⟩)
      (fun z hz w hw h => by
        obtain ⟨n, hn⟩ := ex_eq.1 h
        have h1 := per_int (f := χ) (c := 1) X.homeo.period (hsub hz) n
        exact
          ⟨n, X.homeo.injOn (hsub hw) (hsub (add_int_mem hz n)) (by rw [h1, hn, mul_one])⟩)
      hjc (fun z hz => (hj z hz).1)
      (fun z hz =>
        X.homeo.injOn (hsub (hj _ (add_one_mem hz)).1) (hsub (add_one_mem (hj z hz).1))
          (by
            rw [(hj _ (add_one_mem hz)).2, X.homeo.period _ (hsub (hj z hz).1), (hj z hz).2,
              he.period z hz]))
      (fun z hz => by rw [(hj z hz).2, hee z hz])
      (fun O hO hKO => by
        obtain ⟨ε, hε, k⟩ := (round_AC hh₂).low O hO hKO
        obtain ⟨d, hd, k'⟩ := X.homeo.lower (ε / 2) (by positivity)
        exact
          ⟨d, hd, fun z hz h =>
            k _ (X.homeo.maps (hsub hz)) ((k' z (hsub hz) h).trans_lt (by linarith))⟩)
      (fun s hs => by
        obtain ⟨d, hd, k⟩ := X.homeo.lower' s hs
        refine
          ⟨ball 0 (Real.exp (2 * π * d)), isOpen_ball,
            closedBall_subset_ball (Real.one_lt_exp_iff.2 (by positivity)), fun z hz h =>
            ?_⟩
        rw [mem_ball_zero_iff, ex_norm, Real.exp_lt_exp,
          mul_lt_mul_iff_right₀ (by positivity)] at h
        obtain ⟨w, hw, hws, hwe⟩ := k _ (X.homeo.maps (hsub hz)) h
        rwa [← X.homeo.injOn hw (hsub hz) hwe])
  have hinj : InjOn e (S m) := fun z hz w hw h => by
    rw [← g3 z hz, ← g3 w hw]
    simp only [h]
      -- the modulus
  have hgd : ∀ z ∈ S t, ContDiffAt ℝ 1 g z ∧ 0 < (fderiv ℝ g z).det ∧ QR κ (fderiv ℝ g z) :=
    fun z hz => by
    have hgz := g1.maps hz
    have hz1 :=
      (isOpen_S h₁).mem_nhds
        (hsub hz)
          -- first `g` is a lift of `χ` through `e`
    have he2 : ∀ᶠ y in 𝓝 z, e (g y) = χ (_root_.id y) :=
      by
      filter_upwards [(isOpen_S t).mem_nhds hz] with y hy
      have := congrArg χ (g4 y hy)
      rw [(hj _ (g1.maps hy)).2] at this; exact this
    have hed : DifferentiableOn ℂ e (S m) :=
      (round_AC hh₂).lift_diff (isOpen_S m) A.diff he.cont he.maps hee
    refine
      lift_dil one_ne_zero (by exact_mod_cast le_top) (P := e) (Q := _root_.id) (W := χ)
        (hed.analyticAt ((isOpen_S m).mem_nhds hgz))
        (MLC.Koebe.deriv_ne_zero_of_injOn (isOpen_S m) hed hinj hgz) analyticAt_id
        (by rw [deriv_id]; exact one_ne_zero)
        ((X.smooth.contDiffAt hz1).of_le (by exact_mod_cast le_top)) (X.dil z (hsub hz))
        (g1.cont.continuousAt ((isOpen_S t).mem_nhds hz)) he2
  have hq : QI κ t g :=
    ⟨fun z hz => (hgd z hz).1.contDiffWithinAt, fun z hz => (hgd z hz).2, g1.period,
      g1.injOn⟩
  refine
    ⟨m, e, ?_, (round_AC hh₂).lift_diff (isOpen_S m) A.diff he.cont he.maps hee, hinj,
      he.period, ?_, he.lower⟩
  · rw [div_le_iff₀ (one_pos.trans_le hκ), mul_comm]
    exact hq.grotzsch hκ ht fun z hz => ⟨(g1.maps hz).1, (g1.maps hz).2.le⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩; exact him z hz
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨g w, g1.maps hw, ?_⟩
      have := congrArg χ (g4 w hw)
      rwa [(hj _ (g1.maps hw)).2] at this

/--
**`Funnel.QCFacts` holds for the class `Qs`** of smooth `κ`-quasiconformal maps of cylinders. The
only hypothesis is the uniformization theorem for plane domains; neither the compactness theorem
for
quasiconformal maps nor Weyl's lemma is used. -/
theorem qcFacts (hU : PlaneUnif) : QCFacts Qs
    where
  homeo _ _ _ _ X := X.homeo
  modulus κ h₁ h₂ χ hκ h0
    X := by
    have := X.modulus hκ h0
    exact ⟨by rw [div_le_iff₀ (one_pos.trans_le hκ)]; linarith [this.1], this.2⟩
  sub _ _ _ _ _ hκ X ht hth := Qs_sub hU hκ X ht hth
  compact := Qs_compact

end MLC.CoverFacts
end

section
open Set Filter Topology Complex Metric Function
open scoped Real ComplexConjugate ContDiff

namespace MLC.CoverFacts
open MLC.Annul MLC.Harnack MLC.Funnel MLC.Pseudo

/-! ## 18. The change of the complex structure -/

/--
PROVED (`Mr.smoothMRMT`; measurable Riemann mapping theorem with smooth dependence on the point,
in the form of the Stoilow factorization; [Ahlfors, Lectures on quasiconformal mappings, Chapter V
and Chapter II B]).
Let `g` be a smooth map of an open set `U` of the plane with positive Jacobian and dilatation at
most `κ`. The Beltrami coefficient of `g`, extended by `0`, is that of a homeomorphism `w` of the
plane. On `U` the map `w` is smooth with positive Jacobian and dilatation at most `κ`, and `g ∘
w⁻¹` is holomorphic on `w(U)`.
-/
def SmoothMRMT : Prop :=
  ∀ (κ : ℝ) (U : Set ℂ) (g : ℂ → ℂ), 1 ≤ κ → IsOpen U → ContDiffOn ℝ ∞ g U → (∀ z ∈ U, 0 < (fderiv
      ℝ g z).det ∧ QR κ (fderiv ℝ g z)) →
  ∃ w : ℂ ≃ₜ ℂ, ContDiffOn ℝ ∞ w U ∧ (∀ z ∈ U, 0 < (fderiv ℝ w z).det ∧ QR κ (fderiv ℝ w z)) ∧
      DifferentiableOn ℂ (fun u => g (w.symm u)) (w '' U)

lemma hol_real {n : WithTop ℕ∞} (hn : n ≤ ∞) {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) :
    ContDiffAt ℝ n f x ∧ ∀ v, fderiv ℝ f x v = deriv f x * v := by
  refine ⟨((hf.contDiffAt (n := ∞)).restrict_scalars ℝ).of_le hn, fun v => ?_⟩
  rw [(hf.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]; simp [mul_comm]

/-- `P ∘ W ∘ Q` with `P`, `Q` conformal -/
lemma comp_dil {κ : ℝ} {P Q W B : ℂ → ℂ} {z : ℂ} (hP : AnalyticAt ℂ P (W (Q z))) (hP' : deriv P (W
    (Q z)) ≠ 0) (hQ : AnalyticAt ℂ Q z) (hQ' : deriv Q z ≠ 0)
    (hW : ContDiffAt ℝ ∞ W (Q z)) (hWd : 0 < (fderiv ℝ W (Q z)).det ∧ QR κ (fderiv ℝ W (Q z))) (he
        : ∀ᶠ y in 𝓝 z, B y = P (W (Q y))) :
    ContDiffAt ℝ ∞ B z ∧ 0 < (fderiv ℝ B z).det ∧ QR κ (fderiv ℝ B z) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨p1, p2⟩ := hol_real (n := ∞) le_rfl hP
  obtain ⟨q1, q2⟩ := hol_real (n := ∞) le_rfl hQ
  have hs : ContDiffAt ℝ ∞ (fun y => P (W (Q y))) z := p1.comp z (hW.comp z q1)
  refine ⟨hs.congr_of_eventuallyEq he, dil_conf (A := fderiv ℝ W (Q z)) (a := 1) (a' := 1) (b :=
      deriv P (W (Q z))) (b' := deriv Q z) one_ne_zero one_ne_zero hP' hQ' (fun v => ?_) hWd⟩
  have h1 := ((p1.differentiableAt hn).hasFDerivAt.comp z ((hW.differentiableAt
      hn).hasFDerivAt.comp z (q1.differentiableAt hn).hasFDerivAt)).congr_of_eventuallyEq he
  rw [h1.fderiv, one_mul, one_mul]
  simp only [ContinuousLinearMap.comp_apply, p2, q2]

lemma LM.shift {J J' : ℂ → ℂ} {m h : ℝ} (A : LM J m h) (N : ℤ)
    (he : ∀ z ∈ S m, J' z = J z + N) : LM J' m h :=
  by
  have him : ∀ z ∈ S m, (J' z).im = (J z).im := fun z hz => by rw [he z hz]; simp
  refine
    ⟨(A.cont.add continuousOn_const).congr he, fun z hz => by
      rw [he z hz]
      exact add_int_mem (A.maps hz) N, fun z hz => by
      rw [he _ (add_one_mem hz), he z hz, A.period z hz]; ring, fun η hη => ?_, ?_,
      fun t ht => ?_, ?_⟩
  · obtain ⟨d, hd, k⟩ := A.lower η hη
    exact ⟨d, hd, fun z hz h => by rw [him z hz]; exact k z hz h⟩
  · obtain ⟨ε, hε, k⟩ := A.inj
    exact
      ⟨ε, hε, fun z hz w hw h1 h2 h =>
        k z hz w hw h1 h2 (by rw [he z hz, he w hw] at h; exact add_right_cancel h)⟩
  · obtain ⟨d, hd, k⟩ := A.onto t ht
    refine ⟨d, hd, fun w hw hwd => ?_⟩
    obtain ⟨z, hz, hzt, h⟩ := k (w + (-N : ℤ)) (add_int_mem hw _) (by simpa using hwd)
    exact ⟨z, hz, hzt, by rw [he z hz, h]; push_cast; ring⟩
  · obtain ⟨ε, hε, k⟩ := A.hol
    exact ⟨ε, hε, (k.add_const (N : ℂ)).congr fun z hz => he z hz.1⟩

/-- **Factorization of a smooth quasiregular map of a cylinder.** A smooth map `G` of degree one
of cylinders with dilatation at most `κ` that is an isomorphism of the lower ends is `J ∘ χ` with
`χ` a `κ`-quasiconformal
homeomorphism onto a cylinder `A_m` and `J` holomorphic. -/
theorem stoilow (hU : PlaneUnif) (hR : ExtRiemann) (hM : SmoothMRMT) {κ H h : ℝ} {G : ℂ → ℂ} (hκ :
    1 ≤ κ) (hH : 0 < H) (L : LM G H h) (hGs : ContDiffOn ℝ ∞ G (S H))
    (hGd : ∀ z ∈ S H, 0 < (fderiv ℝ G z).det ∧ QR κ (fderiv ℝ G z)) : ∃ m χ J, Qs κ H m χ ∧ LM J m
        h ∧ DifferentiableOn ℂ J (S m) ∧ ∀ z ∈ S H, J (χ z) = G z := by
  have hh : 0 < h := by have := L.maps (mid_mem hH); exact this.1.trans this.2
  have hGp : ∀ z ∈ S H, ∀ n : ℤ, G (z + n) = G z + n := fun z hz n => by
    simpa only [mul_one] using per_int (f := G) (c := 1) L.period hz n
  -- the map of the round annulus
  set g : ℂ → ℂ := fun v => ex (G (lo v)) with hg
  have hge : ∀ z ∈ S H, g (ex z) = ex (G z) := fun z hz => by
    obtain ⟨n, hn⟩ := ex_eq.1 (ex_lo (ex_ne z)).symm
    simp only [hg]; rw [hn, hGp z hz, ex_add]
  have hgm : MapsTo g (Ra H) (Ra h) := fun v hv => ex_mem.2 (L.maps (lo_mem hv))
  have hgd : ∀ v ∈ Ra H, ContDiffAt ℝ ∞ g v ∧ 0 < (fderiv ℝ g v).det ∧ QR κ (fderiv ℝ g v) := fun
      v hv => by
    have hv0 := Ra_ne hv
    have hz := lo_mem hv
    -- a local logarithm
    set l : ℂ → ℂ := fun u => lo (u / v) + lo v with hl
    have l1 : AnalyticAt ℂ l v := by
      have h1 : AnalyticAt ℂ (fun u : ℂ => u / v) v := analyticAt_id.div_const
      have h2 : AnalyticAt ℂ (fun u : ℂ => log (u / v)) v := h1.clog (by rw [div_self hv0]; exact
          one_mem_slitPlane)
      exact ((analyticAt_const.mul h2).div_const).add analyticAt_const
    have l2 : l v = lo v := by simp [hl, lo, div_self hv0]
    have l3 : ∀ u ≠ 0, ex (l u) = u := fun u hu => by
      have h1 : ex (lo (u / v) + lo v) = ex (lo (u / v)) * ex (lo v) := by
        unfold ex
        rw [mul_add, exp_add]
      simp only [hl]; rw [h1, ex_lo (div_ne_zero hu hv0), ex_lo hv0, div_mul_cancel₀ _ hv0]
    have l4 : deriv l v ≠ 0 := fun h0 => by
      have h1 := (ex_strict (l v)).hasDerivAt.comp v l1.differentiableAt.hasDerivAt
      have h2 : HasDerivAt (ex ∘ l) 1 v := (hasDerivAt_id v).congr_of_eventuallyEq (by
          filter_upwards [isOpen_ne.mem_nhds hv0] with u hu using l3 u hu)
      rw [h0, mul_zero] at h1
      exact zero_ne_one (h1.unique h2)
    have hz' : l v ∈ S H := by rw [l2]; exact hz
    refine comp_dil (P := ex) (W := G) (Q := l) (ex_diff.analyticAt _) (by
        rw [(ex_strict _).hasDerivAt.deriv]
        exact ex_d _) l1 l4 (hGs.contDiffAt ((isOpen_S H).mem_nhds hz'))
        (hGd _ hz') ?_
    filter_upwards [l1.continuousAt.preimage_mem_nhds ((isOpen_S H).mem_nhds hz'),
        isOpen_ne.mem_nhds hv0] with u hu hu0
    rw [← hge _ hu, l3 u hu0]
  obtain ⟨w, w1, w2, w3⟩ := hM κ (Ra H) g hκ (Ra_open H) (fun v hv => (hgd v
      hv).1.contDiffWithinAt) fun v hv => (hgd v hv).2
  -- the ring domain
  set R := Real.exp (2 * π * H) with hRdef
  have hR1 : 1 < R := Real.one_lt_exp_iff.2 (by positivity)
  set K : Set ℂ := w '' closedBall 0 1 with hK
  set Y : Set ℂ := w '' Ra H with hY
  have hKY : Disjoint K Y := (disjoint_image_iff w.injective).2 (disjoint_left.2 fun v hv h => by
      rw [mem_closedBall_zero_iff] at hv; linarith [h.1])
  have hKYe : K ∪ Y = w '' ball 0 R := by
    rw [hK, hY, ← image_union]; congr 1; ext v
    simp only [Set.mem_union, mem_closedBall_zero_iff, mem_ball_zero_iff]
    constructor
    · rintro (h | h)
      · linarith
      · exact h.2
    · intro h
      rcases le_or_gt ‖v‖ 1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h⟩
  have hKYo : IsOpen (K ∪ Y) := by rw [hKYe]; exact w.isOpenMap _ isOpen_ball
  have hYeq : (K ∪ (K ∪ Y)ᶜ)ᶜ = Y := by
    ext v; simp only [mem_compl_iff, Set.mem_union]
    have : v ∈ K → v ∉ Y := fun h h' => disjoint_left.1 hKY h h'
    tauto
  have hYc : IsConnected Y := by
    rw [hY, Ra_eq]
    exact (((convex_S H).isConnected ⟨_, mid_mem hH⟩).image _
        ex_diff.continuous.continuousOn).image _ w.continuous.continuousOn
  have hKc : IsCompact K := (isCompact_closedBall 0 1).image w.continuous
  have hKcompl : IsPreconnected Kᶜ := by
    have h1 : Kᶜ = w '' (ex '' {z | 0 < z.im}) := by
      rw [hK, ← image_compl_eq w.bijective]; congr 1; ext v
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      constructor
      · intro h
        have h0 : v ≠ 0 := norm_pos_iff.1 (one_pos.trans h)
        refine ⟨lo v, ?_, ex_lo h0⟩
        rw [← ex_lo h0, ex_norm, Real.one_lt_exp_iff] at h
        exact pos_of_mul_pos_right h (by positivity)
      · rintro ⟨z, hz, rfl⟩
        rw [ex_norm, Real.one_lt_exp_iff]; exact mul_pos (by positivity) hz
    rw [h1]
    exact ((convex_halfSpace_im_gt 0).isPreconnected.image _
        ex_diff.continuous.continuousOn).image _ w.continuous.continuousOn
  obtain ⟨Φ, Θ, X⟩ := hR K hKc ((isConnected_closedBall zero_le_one).image _
      w.continuous.continuousOn) hKcompl (disk_nontrivial.image w.injective)
  obtain ⟨P, m, A⟩ := exists_AC hU X hKc (disk_nontrivial.image w.injective) hKYo.isClosed_compl
      (disjoint_left.2 fun v hv h => h (Or.inl hv)) (by rw [hYeq]; exact hYc)
    (by
      rw [hYeq]
      exact ((isCompact_closedBall 0 R).image w.continuous).isBounded.subset
        (image_mono fun v hv => mem_closedBall_zero_iff.2 hv.2.le))
  rw [hYeq] at A
  have B := round_AC hH
  have B' := round_AC hh
  -- the lift of `w⁻¹ ∘ P`
  have hwP : ∀ z ∈ S m, w.symm (P z) ∈ Ra H := fun z hz => by
    obtain ⟨v, hv, he⟩ := A.maps hz
    rw [← he, w.symm_apply_apply]; exact hv
  obtain ⟨b, hb, hbe⟩ := B.surj _ (hwP _ (mid_mem A.h_pos))
  obtain ⟨j, j1, j2, j3, -⟩ := B.lift _ (convex_S m) (fun z => w.symm (P z))
      (w.symm.continuous.comp_continuousOn A.diff.continuousOn) hwP _ (mid_mem A.h_pos) b hb hbe
  have hV : ∀ z ∈ S m, w (ex (j z)) = P z := fun z hz => by rw [j3 z hz, w.apply_symm_apply]
  have hjn : ∀ z ∈ S m, ∀ z' ∈ S H, w (ex z') = P z → ∃ n : ℤ, j z = z' + n := fun z hz z' _ h =>
      ex_eq.1 (w.injective (h.trans (hV z hz).symm))
  -- heights
  have hlowV : ∀ O, IsOpen O → K ⊆ O → ∃ ε > 0, ∀ z ∈ S H, z.im < ε → w (ex z) ∈ O := fun O hO hKO
      =>
    B.low (w ⁻¹' O) (hO.preimage w.continuous) fun v hv => hKO ⟨v, hv, rfl⟩
  have hlowV' : ∀ t > 0, ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ z ∈ S H, w (ex z) ∈ O → z.im < t := fun t ht =>
      by
    refine ⟨w '' ball 0 (Real.exp (2 * π * t)), w.isOpenMap _ isOpen_ball, image_mono
        (closedBall_subset_ball (Real.one_lt_exp_iff.2 (by positivity))), fun z hz h => ?_⟩
    obtain ⟨v, hv, he⟩ := h
    rw [w.injective he, mem_ball_zero_iff, ex_norm, Real.exp_lt_exp, mul_lt_mul_iff_right₀ (by
        positivity)] at hv
    exact hv
  have hjlow : ∀ t > 0, ∃ d > 0, ∀ z ∈ S m, z.im < d → (j z).im < t := fun t ht => by
    obtain ⟨O, o1, o2, o3⟩ := hlowV' t ht
    obtain ⟨d, hd, k⟩ := A.low O o1 o2
    exact ⟨d, hd, fun z hz h => o3 _ (j2 hz) (by rw [hV z hz]; exact k z hz h)⟩
  have hE : ∀ z ∈ S m, ex (G (j z)) = g (w.symm (P z)) := fun z hz => by rw [← j3 z hz, hge _ (j2
      hz)]
  have hEd : DifferentiableOn ℂ (fun z => ex (G (j z))) (S m) := (w3.comp A.diff A.maps).congr hE
  have hdisj : Disjoint (closedBall (0 : ℂ) 1) (Ra h) := by
    refine disjoint_left.2 fun v hv hh' => ?_
    rw [mem_closedBall_zero_iff] at hv
    exact (not_lt_of_ge hv) hh'.1
  obtain ⟨J, J1, J2⟩ := B'.lift_LM hdisj A.h_pos hEd.continuousOn
    (fun z hz => ex_mem.2 (L.maps (j2 hz)))
    (fun z hz => by rw [hE _ (add_one_mem hz), hE z hz, A.period z hz])
    (fun O hO hKO => by
      obtain ⟨ε, hε, k⟩ := B'.low O hO hKO
      obtain ⟨d, hd, k'⟩ := L.lower (ε / 2) (by positivity)
      obtain ⟨d', hd', k''⟩ := hjlow d hd
      exact ⟨d', hd', fun z hz h => k _ (L.maps (j2 hz)) ((k' _ (j2 hz) (k'' z hz h)).trans_lt (by
          linarith))⟩)
    (by
      obtain ⟨ε, hε, k⟩ := L.inj
      obtain ⟨d, hd, k'⟩ := hjlow ε hε
      obtain ⟨e, he, k''⟩ := A.inj
      refine ⟨min d e, lt_min hd he, fun z hz z' hz' h1 h2 h => k'' z hz z' hz' (h1.trans_le
          (min_le_right _ _)) (h2.trans_le (min_le_right _ _)) ?_⟩
      obtain ⟨n, hn⟩ := ex_eq.1 h
      rw [← hGp _ (j2 hz)] at hn
      have h3 := k _ (j2 hz') _ (add_int_mem (j2 hz) n) (k' z' hz' (h2.trans_le (min_le_left _
          _))) (by simpa using k' z hz (h1.trans_le (min_le_left _ _))) hn
      rw [← hV z hz, ← hV z' hz', h3, ex_add])
    (fun t ht => by
      obtain ⟨O, o1, o2, o3⟩ := A.onto t ht
      obtain ⟨s, hs, k⟩ := hlowV O o1 o2
      obtain ⟨d, hd, k'⟩ := L.onto s hs
      obtain ⟨O', q1, q2, q3⟩ := B'.onto d hd
      refine ⟨O', q1, q2, fun u hu hu' => ?_⟩
      obtain ⟨y, hy, hyd, rfl⟩ := q3 u hu hu'
      obtain ⟨z₁, hz₁, hzs, rfl⟩ := k' y hy hyd
      obtain ⟨z, hz, hzt, he⟩ := o3 _ (k z₁ hz₁ hzs) fun h => disjoint_left.1 hKY h ⟨_, ex_mem.2
          hz₁, rfl⟩
      obtain ⟨n, hn⟩ := hjn z hz z₁ hz₁ he.symm
      exact ⟨z, hz, hzt, by rw [hn, hGp z₁ hz₁, ex_add]⟩)
    ⟨1, one_pos, hEd.mono inter_subset_left⟩
  have hJd : DifferentiableOn ℂ J (S m) := B'.lift_diff (isOpen_S m) hEd J1.cont J1.maps J2
  obtain ⟨N, hN⟩ := int_diff (convex_S m).isPreconnected (f := fun z => G (j z)) (g := J)
      (L.cont.comp j1 j2) J1.cont (fun z hz => (J2 z hz).symm) ⟨_, mid_mem A.h_pos⟩
  have J1' : LM (fun z => G (j z)) m h := J1.shift N hN
  have hjp : ∀ z ∈ S m, j (z + 1) = j z + 1 := fun z hz => by
    obtain ⟨n, hn⟩ := hjn _ (add_one_mem hz) (j z) (j2 hz) (by rw [A.period z hz, hV z hz])
    have h1 : G (j (z + 1)) = G (j z) + 1 := J1'.period z hz
    rw [hn, hGp _ (j2 hz)] at h1
    rw [hn, add_left_cancel h1]
  obtain ⟨χ, x1, x2, x3, x4⟩ := ring_homeo (V := fun z => w (ex z)) A hKY (w.continuous.comp
      ex_diff.continuous).continuousOn (fun z hz => ⟨_, ex_mem.2 hz, rfl⟩)
    (fun z _ z' _ h => ex_eq.1 (w.injective h)) j1 j2 hjp hV hlowV hlowV'
  have hχ : ∀ z ∈ S H, ContDiffAt ℝ ∞ χ z ∧ 0 < (fderiv ℝ χ z).det ∧ QR κ (fderiv ℝ χ z) := fun z
      hz =>
    lift_dil (by simp) le_rfl (P := P) (Q := ex) (W := w) (A.diff.analyticAt ((isOpen_S
        m).mem_nhds (x1.maps hz))) (A.deriv_ne _ (x1.maps hz)) (ex_diff.analyticAt z)
      (by rw [(ex_strict z).hasDerivAt.deriv]; exact ex_d z) (w1.contDiffAt ((Ra_open H).mem_nhds
          (ex_mem.2 hz))) (w2 _ (ex_mem.2 hz)) (x1.cont.continuousAt ((isOpen_S H).mem_nhds hz))
      (Filter.eventually_of_mem ((isOpen_S H).mem_nhds hz) x2)
  exact ⟨m, χ, fun z => G (j z), ⟨x1, fun z hz => (hχ z hz).1.contDiffWithinAt, fun z hz => (hχ z
      hz).2⟩, J1', (hJd.add_const _).congr hN, fun z hz => congrArg G (x4 z hz)⟩

/-! ## 19. `CoverFact` -/

section
variable {c : ℂ} {φ : ℂ ≃ₜ ℂ}

lemma F_smooth (hs : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ fun w => f c (φ w) := by
  unfold f; exact (hs.pow 2).add contDiff_const

lemma det_iter (hs : ContDiff ℝ ∞ φ) (hs' : ContDiff ℝ ∞ φ.symm) : ∀ n : ℕ, ∀ x : ℂ, (∀ l < n, φ
    ((fun w => f c (φ w))^[l] x) ≠ 0) → (fderiv ℝ (fun w => f c (φ w))^[n] x).det ≠ 0 := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hdc : ∀ A B : ℂ →L[ℝ] ℂ, (A.comp B).det = A.det * B.det := fun A B => by simp only
      [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  have hφ : ∀ x, (fderiv ℝ φ x).det ≠ 0 := fun x h0 => by
    have h1 := ((hs'.differentiable hn) (φ x)).hasFDerivAt.comp x ((hs.differentiable hn)
        x).hasFDerivAt
    have h2 : HasFDerivAt (φ.symm ∘ φ) (ContinuousLinearMap.id ℝ ℂ) x := by
      have : (φ.symm ∘ φ : ℂ → ℂ) = _root_.id := by ext y; simp
      rw [this]; exact hasFDerivAt_id x
    have h3 := congrArg ContinuousLinearMap.det (h1.unique h2)
    rw [hdc, h0, mul_zero, det_eq] at h3
    simp at h3
  set F : ℂ → ℂ := fun w => f c (φ w) with hF
  have hFs : ContDiff ℝ ∞ F := F_smooth hs
  intro n
  induction n with
  | zero => intro x _; rw [iterate_zero, fderiv_id, det_eq]; simp
  | succ n ih =>
    intro x hx
    have hf : AnalyticAt ℂ (f c) (φ (F^[n] x)) := (f_iter_diff c 1).analyticAt _
    have e1 : fderiv ℝ F^[n + 1] x = ((fderiv ℝ (f c) (φ (F^[n] x))).comp (fderiv ℝ φ (F^[n]
        x))).comp (fderiv ℝ F^[n] x) := by
      rw [iterate_succ', fderiv_comp x ((hFs.differentiable hn) _) (((hFs.differentiable
          hn).iterate n) x), hF]
      congr 1
      exact fderiv_comp (F^[n] x) ((hol_real le_rfl hf).1.differentiableAt hn) ((hs.differentiable
          hn) _)
    rw [e1, hdc, hdc]
    refine mul_ne_zero (mul_ne_zero ?_ (hφ _)) (ih x fun l hl => hx l (by omega))
    have h1 : deriv (f c) (φ (F^[n] x)) = 2 * φ (F^[n] x) := by
      have h3 : HasDerivAt (f c) (((2 : ℕ) : ℂ) * φ (F^[n] x) ^ (2 - 1)) (φ (F^[n] x)) :=
          (hasDerivAt_pow 2 (φ (F^[n] x))).add_const c
      rw [h3.deriv]; norm_num
    have h2 : (fderiv ℝ (f c) (φ (F^[n] x))).det = ‖deriv (f c) (φ (F^[n] x))‖ ^ 2 := by
      rw [det_eq]; simp only [(hol_real le_rfl hf).2]; rw [Complex.sq_norm, normSq_apply]; simp
    rw [h2, h1]
    have := norm_pos_iff.2 (mul_ne_zero (two_ne_zero (α := ℂ)) (hx n (by omega))); positivity
end

/-- **`Pseudo.CoverFact` holds for the class `Qs`**, from the uniformization theorem for plane
domains, the exterior Riemann mapping and the measurable Riemann mapping theorem. -/
theorem coverFact (hU : PlaneUnif) (hRM : Ident.RiemannMapping) (hM : SmoothMRMT) :
    Pseudo.CoverFact Qs := by
  have hR := extRiemann hRM
  intro c φ p κ ε K H hp hκ
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨P, h, A⟩ := exists_family hU hR isOpen_ball (isConnected_ball (by norm_num))
      isBounded_ball H.cycle.compact H.cycle.conn H.cycle.full H.cycle.nondeg H.cycle.disj
    fun i hi => (H.sub5 i hi).trans (ball_subset_ball (by norm_num : (5 : ℝ) ≤ 8))
  obtain ⟨G, hG⟩ := exists_lifts H hp A
  have h0 := (A 0 (by omega)).h_pos
  set F : ℂ → ℂ := fun w => f c (φ w) with hF
  have hFs : ContDiff ℝ ∞ F := F_smooth H.smooth
  have hinv : MapsTo F (⋃ j ∈ Iio p, K j) (⋃ j ∈ Iio p, K j) := fun x hx => by
    obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 hx
    have h1 : F x ∈ K (j + 1) := H.cycle.step j hj ▸ ⟨x, hx, rfl⟩
    rcases (Nat.succ_le_of_lt hj).lt_or_eq with h | h
    · exact mem_biUnion (show j + 1 ∈ Iio p from h) h1
    · rw [show j + 1 = p from h, H.cycle.cyc] at h1
      exact mem_biUnion (show 0 ∈ Iio p from by rw [mem_Iio]; omega) h1
  have all : ∀ i, ∃ (m : ℝ) (χ J : ℂ → ℂ), i < p → Qs κ (h 0 / deg i) m χ ∧ LM J m (h i) ∧
      DifferentiableOn ℂ J (S m) ∧ ∀ z ∈ S (h 0 / deg i), J (χ z) = G i z := fun i => by
    by_cases hi : i < p
    swap
    · exact ⟨0, fun z => z, fun z => z, fun h => absurd h hi⟩
    obtain ⟨L, L1, L2, -⟩ := hG i hi
    have hd0 : (0 : ℝ) < deg i := by exact_mod_cast deg_pos i
    have hdc : ((deg i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (deg_pos i).ne'
    have hdm : ∀ z ∈ S (h 0 / deg i), (deg i : ℂ) * z ∈ S (h 0) := fun z hz => by
      have h2 := hz.2
      rw [lt_div_iff₀ hd0] at h2
      have h3 : ((deg i : ℂ) * z).im = deg i * z.im := by simp
      exact ⟨by rw [h3]; exact mul_pos hd0 hz.1, by rw [h3]; linarith⟩
    have hsm : ∀ z ∈ S (h 0 / deg i), ContDiffAt ℝ ∞ (G i) z ∧ 0 < (fderiv ℝ (G i) z).det ∧ QR κ
        (fderiv ℝ (G i) z) := fun z hz => by
      have hO := (isOpen_S (h 0 / deg i)).mem_nhds hz
      have hw := L.maps hz
      have hPa : AnalyticAt ℂ (P i) (G i z) := (A i hi).diff.analyticAt ((isOpen_S _).mem_nhds hw)
      have hP' := (A i hi).deriv_ne _ hw
      obtain ⟨p1, p2⟩ := hol_real (n := ∞) le_rfl hPa
      -- the covering `z ↦ P 0 (deg i * z)`
      have hQa : AnalyticAt ℂ (fun z => P 0 (deg i * z)) z :=
        ((A 0 (by omega)).diff.analyticAt ((isOpen_S _).mem_nhds (hdm z hz))).comp (f := fun z =>
            (deg i : ℂ) * z) (analyticAt_const.mul analyticAt_id)
      have hQ' : deriv (fun z => P 0 (deg i * z)) z ≠ 0 := by
        have h1 := ((A 0 (by omega)).strict (hdm z hz)).hasDerivAt.comp z ((hasDerivAt_id
            z).const_mul (deg i : ℂ))
        have h2 := h1.deriv
        change deriv (fun z => P 0 (deg i * z)) z = _ at h2
        rw [h2, mul_one]; exact mul_ne_zero ((A 0 (by omega)).deriv_ne _ (hdm z hz)) hdc
      obtain ⟨q1, q2⟩ := hol_real (n := ∞) le_rfl hQa
      -- the iterate
      have hFn : ContDiff ℝ ∞ F^[p - i] := by
        generalize p - i = k
        induction k with
        | zero => exact contDiff_id
        | succ k ih => rw [iterate_succ']; exact hFs.comp ih
      have hne : ∀ l < p - i, φ (F^[l] (P i (G i z))) ≠ 0 := fun l hl h => by
        have h1 : F^[l] (P i (G i z)) = 0 := φ.injective (h.trans H.fix.symm)
        have h2 : F^[p - i] (P i (G i z)) = F^[p - i - l] (F^[l] (P i (G i z))) := by
          rw [← iterate_add_apply]
          congr 1
          omega
        have hzero : 0 ∈ Iio p := by rw [mem_Iio]; omega
        have h3 := hinv.iterate (p - i - l) (mem_biUnion hzero H.cycle.zero_mem)
        rw [← h1, ← h2, L2 z hz] at h3
        exact ((A 0 (by omega)).maps (hdm z hz)).2 h3
      have hdet := det_iter (c := c) H.smooth H.smooth' (p - i) _ hne
      have hq := (H.dil (p - i) (by omega) (P i (G i z)) (L1 z hz)).2
      have hAd : 0 < (fderiv ℝ F^[p - i] (P i (G i z))).det ∧ QR κ (fderiv ℝ F^[p - i] (P i (G i
          z))) := by
        refine ⟨lt_of_le_of_ne ?_ (Ne.symm hdet), hq⟩
        exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hq) (by linarith)
      have hPd : 0 < (fderiv ℝ (P i) (G i z)).det := by
        have h1 : (fderiv ℝ (P i) (G i z)).det = ‖deriv (P i) (G i z)‖ ^ 2 := by
          rw [det_eq]
          simp only [p2]
          rw [Complex.sq_norm, normSq_apply]
          simp
        rw [h1]; have := norm_pos_iff.2 hP'; positivity
      have hcomp := ((hFn.differentiable hn) (P i (G i z))).hasFDerivAt.comp (G i z)
          (p1.differentiableAt hn).hasFDerivAt
      have he : ∀ᶠ y in 𝓝 z, F^[p - i] (P i (G i y)) = P 0 (deg i * y) := Filter.eventually_of_mem
          hO L2
      have hs : ContDiffAt ℝ ∞ (G i) z := by
        refine smooth_lift hn (p := fun u => F^[p - i] (P i u)) (hFn.contDiffAt.comp _ p1) ?_
            (L.cont.continuousAt hO) (q1.congr_of_eventuallyEq he)
        have h1 : fderiv ℝ (fun u => F^[p - i] (P i u)) (G i z) = _ := hcomp.fderiv
        rw [h1]; simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
            LinearMap.det_comp]
        exact mul_ne_zero hdet hPd.ne'
      refine ⟨hs, ?_⟩
      have h1 := hcomp.comp z (hs.differentiableAt hn).hasFDerivAt
      have h2 := h1.unique ((q1.differentiableAt hn).hasFDerivAt.congr_of_eventuallyEq he)
      have h3 := QR_inv (A := fderiv ℝ F^[p - i] (P i (G i z))) (B := (fderiv ℝ (P i) (G i
          z)).comp (fderiv ℝ (G i) z)) hQ' (fun v => by
        have := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h2
        rw [q2] at this; exact this) hAd
      exact dil_conf (a := deriv (P i) (G i z)) (a' := 1) (b := 1) (b' := 1) hP' one_ne_zero
          one_ne_zero one_ne_zero (fun v => by
        rw [one_mul, one_mul, ContinuousLinearMap.comp_apply, p2]) h3
    obtain ⟨m, χ, J, s1, s2, s3, s4⟩ := stoilow hU hR hM hκ (div_pos h0 hd0) L (fun z hz => (hsm z
        hz).1.contDiffWithinAt) fun z hz => (hsm z hz).2
    exact ⟨m, χ, J, fun _ => ⟨s1, s2, s3, s4⟩⟩
  choose m χ J hJ using all
  refine ⟨h, P, χ, J, m, funnels_of H (by omega) A, fun i hi => (hJ i hi).1, fun i hi => (hJ i
      hi).2.1.toHol (hJ i hi).2.2.1, fun i hi => (hJ i hi).2.1.inj, fun i hi => (hJ i
      hi).2.1.onto,
    fun i hi z hz l hl => ?_, fun i hi z hz => ?_⟩
  · rw [(hJ i hi).2.2.2 z hz]; exact (hG i hi).2.1 z hz l hl
  · rw [(hJ i hi).2.2.2 z hz]; exact (hG i hi).2.2.1 z hz

end MLC.CoverFacts
end
