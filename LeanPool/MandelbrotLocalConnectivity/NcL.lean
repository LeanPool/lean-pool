/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcK

/-! # Visits

`notes-review/AL-blueprint-B.md`, package T12, (S2): **`visit`** (a leaf at time `t` has a piece
in each star of time `t` that separates its two flowers) and `outerStars`.

`R` is a closed part of the star of `w`, `f^t(w)` a center. The curve is watched at its hits of
`F⁻¹(C)` only, they are off `R`.
* `side_step`: the two ends of a piece are in the same component of `ℂ ∖ R`, or the piece is in
  the star of `w`. For the star path of its arc, lifted to time `t`, meets the star of `w` at most
  at its middle.
* `side_walk`: so without a piece in the star of `w` all hits are in one component. -/

public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Nc
open MLC.StarRot MLC.Prim MLC.Funnel MLC.CanonProof
open MLC.CoverFacts (convex_S)

noncomputable section
variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ} {U U' : Set ℂ} {C : ZMod p → Set ℂ}
  {Θ Θ' F : ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {t : ℕ} {w : ℂ} {R : Set ℂ}

/-! ## 1. Topology of the line -/

/--
**a curve that is watched at the times of a closed set `H` only**: if both ends of each gap of `H`
are in one component, all are
-/
lemma walk {G : Set ℂ} (hG : IsOpen G) {γ : ℝ → ℂ} {H : Set ℝ} (hH : IsClosed H) {x₁ x₂ : ℝ}
    (h12 : x₁ ≤ x₂) (hγ : ContinuousOn γ (Icc x₁ x₂)) (h1 : x₁ ∈ H) (h2 : x₂ ∈ H)
    (hm : ∀ x ∈ H, x ∈ Icc x₁ x₂ → γ x ∈ G)
    (hs :
      ∀ s u,
        x₁ ≤ s →
          s < u →
            u ≤ x₂ →
              s ∈ H →
                u ∈ H →
                  (∀ v ∈ Ioo s u, v ∉ H) →
                    connectedComponentIn G (γ s) = connectedComponentIn G (γ u)) :
    connectedComponentIn G (γ x₁) = connectedComponentIn G (γ x₂) :=
  by
  let O := connectedComponentIn G (γ x₁)
  have hO : IsOpen O := hG.connectedComponentIn
  have hO' : IsOpen (G \ O) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hy, hyO⟩
    filter_upwards [(hG.connectedComponentIn (x := y)).mem_nhds
        (mem_connectedComponentIn hy)] with
      v hv
    refine ⟨connectedComponentIn_subset _ _ hv, fun hv' => hyO ?_⟩
    have e1 := connectedComponentIn_eq hv
    have e2 : O = connectedComponentIn G v := connectedComponentIn_eq hv'
    rw [e2, ← e1]; exact mem_connectedComponentIn hy
  let A := (Icc x₁ x₂ ∩ γ ⁻¹' (G \ O)ᶜ) ∩ H
  have hA : IsClosed A :=
    (hγ.preimage_isClosed_of_isClosed isClosed_Icc hO'.isClosed_compl).inter hH
  have mA : ∀ x ∈ A, γ x ∈ O := fun x hx => by
    by_contra hc
    exact hx.1.2 ⟨hm x hx.2 hx.1.1, hc⟩
  have a1 : x₁ ∈ A :=
    ⟨⟨⟨le_rfl, h12⟩, fun hc => hc.2 (mem_connectedComponentIn (hm x₁ h1 ⟨le_rfl, h12⟩))⟩,
      h1⟩
  have hb : BddAbove A := ⟨x₂, fun x hx => hx.1.1.2⟩
  have hT := hA.csSup_mem ⟨_, a1⟩ hb
  set T := sSup A
  have hTO := mA T hT
  rcases hT.1.1.2.eq_or_lt with e | hlt
  · rw [← e]; exact connectedComponentIn_eq hTO
  exfalso
    -- no hit just after `T`
  have h3 : ∀ᶠ x in 𝓝[Icc x₁ x₂] T, γ x ∈ O := (hγ T hT.1.1).eventually (hO.mem_nhds hTO)
  obtain ⟨ε, hε, h4⟩ : ∃ ε > 0, ∀ x, dist x T < ε → x ∈ Icc x₁ x₂ → γ x ∈ O :=
    by
    obtain ⟨ε, h1, h2⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h3)
    exact ⟨ε, h1, fun x hx => h2 hx⟩
  have h5 : ∀ x ∈ H, T < x → x ≤ x₂ → T + ε ≤ x := fun x hx hTx hx2 =>
    by
    by_contra hc
    have hx' : x ∈ Icc x₁ x₂ := ⟨hT.1.1.1.trans hTx.le, hx2⟩
    have := h4 x (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith) hx'
    exact not_le.2 hTx (le_csSup hb ⟨⟨hx', fun hc => hc.2 this⟩, hx⟩)
  let B := H ∩ Icc (T + ε) x₂
  have hB : IsClosed B := hH.inter isClosed_Icc
  have hBb : BddBelow B := ⟨T + ε, fun x hx => hx.2.1⟩
  have hu := hB.csInf_mem ⟨x₂, h2, h5 x₂ h2 hlt le_rfl, le_rfl⟩ hBb
  set u := sInf B
  have hTu : T < u := by linarith [hu.2.1]
  have h6 :=
    hs T u hT.1.1.1 hTu hu.2.2 hT.2 hu.1 fun v hv hvH =>
      not_le.2 hv.2
        (csInf_le hBb ⟨hvH, h5 v hvH hv.1 (hv.2.le.trans hu.2.2), hv.2.le.trans hu.2.2⟩)
  have hu' : u ∈ Icc x₁ x₂ := ⟨hT.1.1.1.trans hTu.le, hu.2.2⟩
  refine not_le.2 hTu (le_csSup hb ⟨⟨hu', fun hc => hc.2 ?_⟩, hu.1⟩)
  have h7 : O = connectedComponentIn G (γ T) := connectedComponentIn_eq hTO
  rw [h7, h6]; exact mem_connectedComponentIn (hm u hu.1 hu')

/-! ## 2. The star of `w` at time `t` -/
section
variable (N : Nest c r p q K a θ Z) (hw : (f c)^[t] w ∈ Z)
include N hw

lemma w_fill : w ∈ fill c := Gr.fill_iter t (N.z_sub hw)

/-- `f^t` maps the star of `w` into the stars -/
lemma st_stars {v : ℂ} (hv : v ∈ St r w) : (f c)^[t] v ∈ Gr.Stars r Z :=
  by
  obtain ⟨g, X⟩ := N.dyn
  rcases hv with rfl | ⟨x, s, hs, hx, rfl⟩
  · exact ⟨_, hw, Or.inl rfl⟩
  · exact
      ⟨_, hw,
        Or.inr ⟨2 ^ t * x, 2 ^ t * s, X.ld_iter hx t, by positivity, X.step_iter t x s hs⟩⟩
end

section
variable (N : Nest c r p q K a θ Z) (T : Tm c K t U U' C Θ Θ' F) (hw : (f c)^[t] w ∈ Z)
  (hR : IsClosed R) (hRS : R ⊆ St r w)
include N T hw hRS

lemma off_R {x : ℂ} (hx : x ∈ U') (h1 : Θ (F x) ∉ Gr.Stars r Z) : Θ' x ∉ R := fun hc =>
  h1 (by rw [← T.semi x hx]; exact st_stars N hw (hRS hc))

lemma hit_off {x : ℂ} (hx : x ∈ U') {i : ZMod p} (h1 : F x ∈ C i) : Θ' x ∉ R := by
  obtain ⟨l, -, hl⟩ := T.m.petal h1
  exact off_R N T hw hRS hx (Gr.petal_star N hl)

include hR

/--
near its lower line a lifted strip is in the component of the point where the curve starts
-/
lemma low_comp (hA : ∀ j, Height.AnnularCover U (⋃ i, C i) (C j) (h j) (P j)) {j : ZMod p}
    {χ : ℂ → ℂ} (hχ : Lf F (P j) U' (h j) χ) {g G : ℝ → ℂ}
    (hG : ContinuousWithinAt G (Ioi 0) 0) (h0 : G 0 ∈ U') (h0' : Θ' (G 0) ∉ R)
    (g1 : ∀ v ∈ Ioo (0 : ℝ) 1, g v ∈ S (h j) ∧ χ (g v) = G v)
    (g3 : Tendsto (fun v => (g v).im) (𝓝[>] 0) (𝓝 0)) :
    ∃ ε > 0,
      ∀ z ∈ S (h j),
        z.im < ε →
          connectedComponentIn Rᶜ (Θ' (χ z)) = connectedComponentIn Rᶜ (Θ' (G 0)) :=
  by
  obtain ⟨h₀, P₀, Sy⟩ := exists_sys T.m hA
  have h2 : IsOpen (U ∩ Θ ⁻¹' (Gr.Stars r Z)ᶜ) :=
    T.m.cont.isOpen_inter_preimage T.m.holes.open' (Gr.stars_closed N).isOpen_compl
  obtain ⟨ε, e1, e2⟩ :=
    (Sy.af (some j)).low _
      (h2.mem_nhdsSet.2 fun u hu =>
        ⟨T.m.holes.sub _ hu, fun hc => by
          obtain ⟨l, -, hl⟩ := T.m.petal hu
          exact Gr.petal_star N hl hc⟩)
  refine ⟨ε, e1, fun z hz hz' => ?_⟩
  have hoff : ∀ z ∈ S (h j), z.im < ε → Θ' (χ z) ∉ R := fun z hz hz' =>
    off_R N T hw hRS (hχ.2.1 hz) (by rw [hχ.2.2 z hz]; exact (e2 z hz hz').2)
  have hO : IsOpen (connectedComponentIn Rᶜ (Θ' (G 0))) :=
    hR.isOpen_compl.connectedComponentIn
  have h3 : ∀ᶠ v in 𝓝[>] (0 : ℝ), Θ' (G v) ∈ connectedComponentIn Rᶜ (Θ' (G 0)) :=
    ((T.cont.continuousAt (T.opn'.mem_nhds h0)).comp_continuousWithinAt hG).eventually
      (hO.mem_nhds (mem_connectedComponentIn h0'))
  obtain ⟨v, h4, h5, h6⟩ :=
    ((g3.eventually_lt_const e1).and
        ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT one_pos).and
          h3)).exists
  rw [← (g1 v h5).2] at h6
  have h7 : IsPreconnected ((fun z => Θ' (χ z)) '' (S (h j) ∩ {z | z.im < ε})) :=
    ((convex_S _).inter (convex_halfSpace_im_lt ε)).isPreconnected.image _
      (T.cont.comp (hχ.1.mono inter_subset_left) fun z hz => hχ.2.1 hz.1)
  have h8 :=
    h7.subset_connectedComponentIn (F := Rᶜ) ⟨g v, ⟨(g1 v h5).1, h4⟩, rfl⟩
      (by rintro _ ⟨z, hz, rfl⟩; exact hoff z hz.1 hz.2) ⟨z, ⟨hz, hz'⟩, rfl⟩
  rw [connectedComponentIn_eq h6]; exact (connectedComponentIn_eq h8).symm

/-- **One piece**: its ends are in one component, or it is in the star of `y`. -/
theorem side_step (hA : ∀ j, Height.AnnularCover U (⋃ i, C i) (C j) (h j) (P j)) {y : ℂ}
    (hy : y ∈ U') (hyw : Θ' y = w) {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (hγU : MapsTo γ (Icc 0 1) U') {s u : ℝ} (hp : PcF F C γ s u) {τ : Cl p q}
    (hτ : InC r K a θ (fun v => Θ (F (γ (s + v * (u - s))))) τ) (ho : Okay τ) :
    connectedComponentIn Rᶜ (Θ' (γ s)) = connectedComponentIn Rᶜ (Θ' (γ u)) ∨
      ∃ e : CanonProof.Arc P h, e.e ≠ e.f ∧ AtStar r Z U' Θ F γ s u e y :=
  by
  obtain ⟨p1, p2, p3, ⟨i, hi⟩, ⟨i', hi'⟩, p6⟩ := hp
  have hpos := fun j => (hA j).pos
  let G : ℝ → ℂ := fun v => γ (s + v * (u - s))
  have m1 : ∀ v ∈ Icc (0 : ℝ) 1, s + v * (u - s) ∈ Icc (0 : ℝ) 1 := fun v hv =>
    ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  have m2 : ∀ v ∈ Ioo (0 : ℝ) 1, s + v * (u - s) ∈ Ioo s u := fun v hv =>
    ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  have G0 : G 0 = γ s := by simp [G]
  have G1 : G 1 = γ u := by simp [G]
  have cG : ContinuousOn G (Icc 0 1) := hγ.comp (by fun_prop) m1
  have mG : MapsTo G (Icc 0 1) U' := fun v hv => hγU (m1 v hv)
  have cG' : ContinuousOn (fun v => G (1 - v)) (Icc 0 1) :=
    cG.comp (by fun_prop) fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have cw : ∀ {f : ℝ → ℂ}, ContinuousOn f (Icc 0 1) → ContinuousWithinAt f (Ioi 0) 0 :=
    fun hf => (hf 0 ⟨le_rfl, zero_le_one⟩).mono_left (by
        rw [nhdsWithin_Icc_eq_nhdsGE one_pos]
        exact nhdsWithin_mono _ Ioi_subset_Ici_self)
  have off : ∀ v ∈ Ioo (0 : ℝ) 1, F (G v) ∉ ⋃ j, C j := fun v hv hc => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hc; exact p6 _ (m2 v hv) j hj
  have d4 : ∀ v ∈ Ioo (0 : ℝ) 1, F (G v) ∈ U \ ⋃ i, C i := fun v hv =>
    T.cov.1 ⟨mG (Ioo_subset_Icc_self hv), off v hv⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have d0 : F (G 0) ∈ C i := by rw [G0]; exact hi
  have d1 : F (G 1) ∈ C i' := by rw [G1]; exact hi'
  have o0 := hit_off N T hw hRS (mG h0) d0
  have o1 := hit_off N T hw hRS (mG h1) d1
  have dU : MapsTo (fun v => F (G v)) (Icc 0 1) U := fun v hv =>
    by
    rcases hv.1.eq_or_lt with rfl | h2
    · exact T.m.holes.sub _ d0
    rcases hv.2.eq_or_lt with rfl | h3
    · exact T.m.holes.sub _ d1
    exact (d4 v ⟨h2, h3⟩).1
  rw [← G0, ← G1]
    -- a lift along the piece
  have lft :
    ∀ {j : ZMod p} {g : ℝ → ℂ},
      ContinuousOn g (Ioo 0 1) →
        (∀ v ∈ Ioo (0 : ℝ) 1, g v ∈ S (h j) ∧ P j (g v) = F (G v)) →
          ∃ χ, Lf F (P j) U' (h j) χ ∧ ∀ v ∈ Ioo (0 : ℝ) 1, χ (g v) = G v :=
    fun {j g} g1 g2 =>
    by
    obtain ⟨χ, hχ, h2⟩ :=
      T.lift_strip hA (g2 _ half_mem).1 (mG (Ioo_subset_Icc_self half_mem))
        (g2 _ half_mem).2.symm
    have h3 : ∀ v ∈ Ioo (0 : ℝ) 1, F (χ (g v)) = F (G v) := fun v hv => by
      rw [hχ.2.2 _ (g2 v hv).1, (g2 v hv).2]
    exact
      ⟨χ, hχ,
        T.uniq isPreconnected_Ioo (hχ.1.comp g1 fun v hv => (g2 v hv).1)
          (cG.mono Ioo_subset_Icc_self) (fun v hv => hχ.2.1 (g2 v hv).1)
          (fun v hv => mG (Ioo_subset_Icc_self hv))
          (fun v hv => by rw [h3 v hv]; exact off v hv) h3 half_mem h2⟩
  rcases piece_arc T.m hA (T.holo.continuousOn.comp cG mG) d0 d1 d4 with
    ⟨g, g1, g2, g3, g4⟩ | ⟨e, hJ⟩
  · -- back to the same line
    left
    obtain ⟨χ, hχ, h2⟩ := lft g1 g2
    obtain ⟨ε, e1, e2⟩ :=
      low_comp N T hw hR hRS hA hχ (cw cG) (mG h0) o0 (fun v hv => ⟨(g2 v hv).1, h2 v hv⟩)
        g3
    obtain ⟨ε', e1', e2'⟩ :=
      low_comp N T hw hR hRS hA hχ (g := fun v => g (1 - v)) (G := fun v => G (1 - v))
        (cw cG') (by simpa using mG h1) (by simpa using o1)
        (fun v hv => ⟨(g2 _ (one_sub_mem hv)).1, h2 _ (one_sub_mem hv)⟩) (g4.comp tends_sub)
    obtain ⟨b, b1, b2⟩ := exists_low (hpos i) (lt_min e1 e1')
    rw [← e2 b b1 (b2.trans_le (min_le_left _ _)),
      e2' b b1 (b2.trans_le (min_le_right _ _)), sub_zero]
  · have hne := okay_ne T.m hA N hJ dU hτ ho
    obtain ⟨z', ⟨hz', κ, X⟩, -⟩ := starStrip N T.m hA hJ dU hτ ho hne
    obtain ⟨g, g1, g2, g3, g4⟩ := hJ
    obtain ⟨χ, hχ, h2⟩ := lft g1 g2
    have hmid : Θ (F (χ (κ (1 / 2)))) = z' := by
      rw [hχ.2.2 _ (X.maps half_mem)]
      exact X.mid
    by_cases hc : χ (κ (1 / 2)) = y
    · right
      exact
        ⟨e, hne, g, κ, χ, g1, fun v hv => (g2 v hv).1, g3, g4, by rw [← hc, hmid]; exact X,
          hχ, h2, hc⟩
    left
      -- the lifted star path is off `R`
    have hoff : ∀ v ∈ Ioo (0 : ℝ) 1, Θ' (χ (κ v)) ∉ R := fun v hv hv' =>
      by
      have hx := X.maps hv
      by_cases h3 : v = 1 / 2
      · subst h3
        rcases hRS hv' with h4 | ⟨x, l, hl, hx', h4⟩
        · exact hc (T.inj (hχ.2.1 hx) hy (h4.trans hyw.symm))
        · obtain ⟨g', Y⟩ := N.dyn
          have h5 := T.semi _ (hχ.2.1 hx)
          rw [h4, Y.step_iter t x l hl, hmid] at h5
          exact N.ex.esc _ _ (by positivity) (h5 ▸ N.z_sub hz')
      · refine off_R N T hw hRS (hχ.2.1 hx) (fun h4 => ?_) hv'
        rw [hχ.2.2 _ hx] at h4
        obtain ⟨y', hy', h5 | ⟨x, l, hx', hl, h5⟩⟩ := h4
        · exact (X.off v hv h3 y' hy').1 h5
        · exact (X.off v hv h3 y' hy').2 x l hx' hl h5
    have hχ' : Lf F (P e.f) U' (h e.f) fun z => χ (e.T' z) :=
      ⟨hχ.1.comp e.L.d'.continuousOn e.L.m', fun z hz => hχ.2.1 (e.L.m' hz), fun z hz =>
        (hχ.2.2 _ (e.L.m' hz)).trans (e.L.symm.c z hz)⟩
    obtain ⟨ε, e1, e2⟩ :=
      low_comp N T hw hR hRS hA hχ (cw cG) (mG h0) o0 (fun v hv => ⟨(g2 v hv).1, h2 v hv⟩)
        g3
    obtain ⟨ε', e1', e2'⟩ :=
      low_comp N T hw hR hRS hA hχ' (g := fun v => e.T (g (1 - v))) (G := fun v =>
        G (1 - v)) (cw cG') (by simpa using mG h1) (by simpa using o1)
        (fun v hv =>
          ⟨e.L.m (g2 _ (one_sub_mem hv)).1, by
            rw [e.L.l _ (g2 _ (one_sub_mem hv)).1]
            exact h2 _ (one_sub_mem hv)⟩)
        (g4.comp tends_sub)
    obtain ⟨v, v1, v2⟩ :=
      ((X.low.eventually_lt_const e1).and
          (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT one_pos)).exists
    obtain ⟨v', v1', v2'⟩ :=
      ((X.up.eventually_lt_const e1').and
          (show ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsLT one_pos)).exists
    have h3 := e2 _ (X.maps v2) v1
    have h4 := e2' _ (e.L.m (X.maps v2')) v1'
    rw [e.L.l _ (X.maps v2'), sub_zero] at h4
    rw [← h3, ← h4]
    have h7 : IsPreconnected ((fun v => Θ' (χ (κ v))) '' Ioo 0 1) :=
      isPreconnected_Ioo.image _
        (T.cont.comp (hχ.1.comp X.cont X.maps) fun z hz => hχ.2.1 (X.maps hz))
    exact
      connectedComponentIn_eq
        (h7.subset_connectedComponentIn (F := Rᶜ) ⟨v, v2, rfl⟩
          (by rintro _ ⟨z, hz, rfl⟩; exact hoff z hz) ⟨v', v2', rfl⟩)

/-- **Hits without a piece in the star of `y` between them are in one component.** -/
theorem side_walk (hA : ∀ j, Height.AnnularCover U (⋃ i, C i) (C j) (h j) (P j)) {y : ℂ}
    (hy : y ∈ U') (hyw : Θ' y = w) {γ : ℝ → ℂ} {j j' : ZMod p}
    (X : Leaf c r K a θ t U' C Θ Θ' F γ j j') {x₁ x₂ : ℝ} (h0 : 0 ≤ x₁) (h12 : x₁ ≤ x₂)
    (h1 : x₂ ≤ 1) (hx₁ : ∃ i, F (γ x₁) ∈ C i) (hx₂ : ∃ i, F (γ x₂) ∈ C i)
    (hno :
      ∀ s u,
        x₁ ≤ s →
          u ≤ x₂ →
            PcF F C γ s u →
              ∀ e : CanonProof.Arc P h, e.e ≠ e.f → ¬AtStar r Z U' Θ F γ s u e y) :
    connectedComponentIn Rᶜ (Θ' (γ x₁)) = connectedComponentIn Rᶜ (Θ' (γ x₂)) :=
  by
  have hsub : Icc x₁ x₂ ⊆ Icc 0 1 := Icc_subset_Icc h0 h1
  have hH : IsClosed (Icc (0 : ℝ) 1 ∩ (fun x => F (γ x)) ⁻¹' ⋃ i, C i) :=
    (T.holo.continuousOn.comp X.cont X.maps).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_iUnion_of_finite fun i => (T.m.holes.compact i).isClosed)
  refine
    walk (γ := fun x => Θ' (γ x)) hR.isOpen_compl hH h12
      (T.cont.comp (X.cont.mono hsub) fun x hx => X.maps (hsub hx))
      ⟨hsub ⟨le_rfl, h12⟩, mem_iUnion.2 hx₁⟩ ⟨hsub ⟨h12, le_rfl⟩, mem_iUnion.2 hx₂⟩
      (fun x hx _ => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hx.2
        exact hit_off N T hw hRS (X.maps hx.1) hi)
      fun s u hs hsu hu hs' hu' hgap => ?_
  have hp : PcF F C γ s u :=
    ⟨hs'.1.1, hsu, hu'.1.2, mem_iUnion.1 hs'.2, mem_iUnion.1 hu'.2, fun v hv i hi =>
      hgap v hv ⟨⟨hs'.1.1.trans hv.1.le, hv.2.le.trans hu'.1.2⟩, mem_iUnion.2 ⟨i, hi⟩⟩⟩
  obtain ⟨τ, h2, h3⟩ := X.piece s u hp
  exact
    (side_step N T hw hR hRS hA hy hyw X.cont X.maps hp h2 h3).resolve_right
      fun ⟨e, h4, h5⟩ => hno s u hs hu hp e h4 h5
end

/-! ## 3. Visits -/
section
variable (N : Nest c r p q K a θ Z)
include N

/-- the petal with its ray is off the star of `w` -/
lemma petal_st (hw : (f c)^[t] w ∈ Z) (k : Pt p q) :
    Disjoint (K k ∪ ry r (a (fl k)) (θ k)) (St r w) :=
  by
  obtain ⟨g, X⟩ := N.dyn
  have h1 : ∀ v ∈ K k, v ∉ St r w := fun v hv hc =>
    by
    rcases hc with rfl | ⟨x, s, hs, -, rfl⟩
    · exact Gr.off_petal N t hw k hv
    · exact N.ex.esc x s hs (N.sub k hv)
  refine disjoint_left.2 ?_
  rintro v (hv | hv) hc
  · exact h1 v hv hc
  rcases hv with rfl | ⟨s, hs, rfl⟩
  · exact h1 _ (N.mem k) hc
  rcases hc with h2 | ⟨x, l, hl, hx, h2⟩
  · exact N.ex.esc _ s hs (h2 ▸ w_fill N hw)
  · have h3 : a (fl k) ≠ w := fun e => Gr.off_petal N t hw k (e ▸ N.mem k)
    exact
      disjoint_left.1 (X.ry_disj (N.sub k (N.mem k)) (w_fill N hw) (N.land k) hx h3)
        (Or.inr ⟨s, hs, rfl⟩) (Or.inr ⟨l, hl, h2.symm⟩)

/-- the two flowers are on the two sides of the two rays -/
lemma sep_comp (hw : (f c)^[t] w ∈ Z) {u v : ℝ} (hu : Ld r u w) (hv : Ld r v w)
    (huv : u < v) (hvu : v < u + 1) {k k' : Pt p q} (h1 : InA (An r (a (fl k))) u v)
    (h2 : InA (An r (a (fl k'))) v (u + 1)) {x x' : ℂ} (hx : x ∈ K k) (hx' : x' ∈ K k') :
    connectedComponentIn (ry r w u ∪ ry r w v)ᶜ x ≠
      connectedComponentIn (ry r w u ∪ ry r w v)ᶜ x' :=
  fun e =>
  by
  have hs : ry r w u ∪ ry r w v ⊆ St r w := union_subset (Dyn.ry_sub hu) (Dyn.ry_sub hv)
  have key :
    ∀ (k : Pt p q) (x : ℂ),
      x ∈ K k → r (θ k) 1 ∈ connectedComponentIn (ry r w u ∪ ry r w v)ᶜ x :=
    fun k x hx =>
    by
    have h3 : IsPreconnected (K k ∪ ry r (a (fl k)) (θ k)) :=
      (N.conn k).isPreconnected.union (a (fl k)) (N.mem k) (Or.inl rfl)
        (N.ex.ry_conn (N.land k))
    have h4 : K k ∪ ry r (a (fl k)) (θ k) ⊆ (ry r w u ∪ ry r w v)ᶜ := fun y hy hc =>
      disjoint_left.1 (petal_st N hw k) hy (hs hc)
    exact
      h3.subset_connectedComponentIn (Or.inl hx) h4
        (Or.inr (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩))
  have k1 := key k x hx
  have k2 := key k' x' hx'
  rw [← e] at k2
  obtain ⟨n, hn⟩ := h1 _ (N.land k)
  obtain ⟨m, hm⟩ := h2 _ (N.land k')
  have dis :
    ∀ y,
      ry r w y ⊆ ry r w u ∪ ry r w v →
        Disjoint (connectedComponentIn (ry r w u ∪ ry r w v)ᶜ x) (ry r w y) :=
    fun y hy => disjoint_left.2 fun z hz hz' => connectedComponentIn_subset _ _ hz (hy hz')
  obtain ⟨l, hl⟩ :=
    Rg.arc_of N.ex RayL.janiszewski (w_fill N hw) hu hv huv hvu
      isPreconnected_connectedComponentIn (dis u subset_union_left)
      (dis v subset_union_right) one_pos one_pos hn (by rw [N.ex.add _ _ one_pos]; exact k1)
      k2
  have h3 : (l : ℝ) < m := by linarith [hl.2, hm.1]
  have h4 : (m : ℝ) < l + 1 := by linarith [hl.1, hm.2]
  have h5 : l < m := by exact_mod_cast h3
  have h6 : m < l + 1 := by exact_mod_cast h4
  omega

/-- the ends of a leaf are hits -/
lemma leaf_ends (T : Tm c K t U U' C Θ Θ' F) {γ : ℝ → ℂ} {x : ℝ} (hx : γ x ∈ U')
    {k : Pt p q} (hk : Θ' (γ x) ∈ K k) : ∃ i, F (γ x) ∈ C i :=
  by
  by_contra hc
  push Not at hc
  have h1 : F (γ x) ∈ U \ ⋃ i, C i :=
    T.cov.1 ⟨hx, fun h => by obtain ⟨i, hi⟩ := mem_iUnion.1 h; exact hc i hi⟩
  have h2 : ∀ (n : ℕ) (k : Pt p q) (z : ℂ), z ∈ K k → ∃ l, (f c)^[n] z ∈ K l := fun n => by
    induction n with
    | zero => exact fun k z hz => ⟨k, hz⟩
    | succ n ih =>
      exact fun k z hz => by
        rw [Function.iterate_succ_apply]
        exact ih _ _ (Gr.petal_f N.toNestP hz)
  obtain ⟨l, hl⟩ := h2 t k _ hk
  rw [T.semi _ hx] at hl
  exact T.m.off h1 l hl

/--
**`Visit`**: if the star of `y` separates the two flowers, the leaf has a piece in this star.
-/
theorem visit (T : Tm c K t U U' C Θ Θ' F)
    (hA : ∀ j, Height.AnnularCover U (⋃ i, C i) (C j) (h j) (P j)) {γ : ℝ → ℂ}
    {j j' : ZMod p} (X : Leaf c r K a θ t U' C Θ Θ' F γ j j') {y : ℂ} (hy : y ∈ U')
    (hz : Θ (F y) ∈ Z) (hs : SepA r (Θ' y) (An r (a j)) (An r (a j'))) :
    ∃ (s u : ℝ) (e : CanonProof.Arc P h),
      PcF F C γ s u ∧ e.e ≠ e.f ∧ AtStar r Z U' Θ F γ s u e y :=
  by
  by_contra hno
  push Not at hno
  have hw : (f c)^[t] (Θ' y) ∈ Z := by rw [T.semi y hy]; exact hz
  obtain ⟨u, v, hu, hv, huv, hvu, h1, h2⟩ := hs
  obtain ⟨k, k', rfl, rfl, hc⟩ := X.crv
  refine sep_comp N hw hu hv huv hvu h1 h2 hc.start hc.stop ?_
  exact
    side_walk N T hw ((N.ex.ry_closed hu).union (N.ex.ry_closed hv))
      (union_subset (Dyn.ry_sub hu) (Dyn.ry_sub hv)) hA hy rfl X le_rfl zero_le_one le_rfl
      (leaf_ends N T (X.maps ⟨le_rfl, zero_le_one⟩) hc.start)
      (leaf_ends N T (X.maps ⟨zero_le_one, le_rfl⟩) hc.stop) fun s u _ _ hp e he =>
      hno s u e hp he

/-! ## 4. Outer stars -/

/-- a center separates two flowers that it faces -/
theorem sep_of_adj {z : ℂ} (hz : z ∈ Z) {j j' : ZMod p} (hne : j ≠ j')
    (h1 : Gr.Adj r a θ Z z j) (h2 : Gr.Adj r a θ Z z j') :
    SepA r z (An r (a j)) (An r (a j')) :=
  by
  obtain ⟨σ, rfl, rfl, ho, γ, hσ, -⟩ := Gr.starArc N hz h1 h2
  obtain ⟨z', -, h3, -, -, h4⟩ := Gr.coStar' N hσ ho hne
  rwa [h4 z hz h1 h2]

/--
**`OuterStars`**: `m + 1` star points of time `m p` separate two flowers next to an outer center.
They depend on the center and the flowers only.
-/
theorem outerStars {z : ℂ} (hz : z ∈ Z) (ho : Outer c r p z) {j j' : ZMod p} (hne : j ≠ j')
    (h1 : Gr.Adj r a θ Z z j) (h2 : Gr.Adj r a θ Z z j') (m : ℕ) :
    ∃ Y : Finset ℂ,
      Y.card = m + 1 ∧
        z ∈ Y ∧ ∀ y ∈ Y, (f c)^[m * p] y ∈ Z ∧ SepA r y (An r (a j)) (An r (a j')) :=
  by
  classical
  obtain ⟨g, X⟩ := N.dyn
  have sy : ∀ {y A B}, SepA r y A B → SepA r y B A := fun h =>
    h.symm fun θ n y => X.ld_add n
  have h3 := sep_of_adj N hz hne h1 h2
  obtain ⟨Y, y1, y2⟩ := Gr.growth N hz h1 ho m
  refine
    ⟨insert z Y, by rw [Finset.card_insert_of_notMem fun h => (y2 z h).1 rfl, y1],
      Finset.mem_insert_self _ _, fun y hy => ?_⟩
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact ⟨Gr.z_iter N hz _, h3⟩
  · obtain ⟨i, rfl⟩ := Ga.fl_surj (p := p) (q := q) j
    exact ⟨(y2 y hy).2.1, sy (SepA.trans (Gr.cusp_ang N i) (sy h3) (y2 y hy).2.2)⟩
end
end
end MLC.Nc
