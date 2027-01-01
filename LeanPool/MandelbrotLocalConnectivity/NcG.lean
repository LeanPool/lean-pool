/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzR
public import LeanPool.MandelbrotLocalConnectivity.NcB

/-! # The word determines the lift

`notes-review/AL-blueprint-B.md`, package T11, `WordInj`. `E`: a simply connected covering of the
plane without the flowers, `G` its projection, `s` a choice of one ray `s j` at each flower `j`.
**`word_inj`**: two points of `E` over one point, with the same word in the rays `s j`, are equal.

*Proof.* `D`: the plane without the flowers and the rays `s j`. Its components are simply
connected (`sc_comp`), so there is a section `τ` over `D`. The coordinate `(x, t) ↦ r x t` of the
rays has ONE lift `ρ`, over the half plane `t > 0`.
On the positive side of the ray `s j` it is `α j ∘ τ`, on the negative side `β j ∘ τ`, with deck
maps `α j`, `β j`. So the sheet index `m`, where `y = m (τ (G y))`, is a second reader, with
values in the group of the deck maps:
it is changed by `(β j)⁻¹ * α j` on the right. So it is a constant times the image of the word.
The word determines the sheet. ∎ -/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Nc
open MLC.StarRot MLC.Prim

noncomputable section

/-! ## 1. Slit planes -/

/--
if each point of the closed set `R` is in an unbounded connected part of `R`, the components of
the complement are simply connected
-/
lemma sc_comp {R : Set ℂ} (hR : IsClosed R)
    (h : ∀ x ∈ R, ∃ T ⊆ R, x ∈ T ∧ IsPreconnected T ∧ ¬Bornology.IsBounded T) {z : ℂ}
    (hz : z ∈ Rᶜ) : IsSimplyConnected (connectedComponentIn Rᶜ z) :=
  by
  refine
    Yoc.sc_of_holes hR.isOpen_compl.connectedComponentIn
      ⟨⟨z, mem_connectedComponentIn hz⟩, isPreconnected_connectedComponentIn⟩
      fun V hV hb _ hf x hx => ?_
  have hsub := connectedComponentIn_subset Rᶜ z
  have h1 : V ⊆ Rᶜ := fun y hy hyR =>
    by
    obtain ⟨T, t1, t2, t3, t4⟩ := h y hyR
    obtain ⟨w, hw, hw'⟩ :=
      t3.inter_frontier_nonempty (V := V) ⟨y, t2, hy⟩
        (by
          by_contra hc
          exact t4 (hb.subset fun w hw => by by_contra hv; exact hc ⟨w, hw, hv⟩))
    exact
      hsub (hf hw')
        (t1 hw)
          -- go to the right until the boundary of `V`
  have hl : Continuous fun t : ℝ => x + (t : ℂ) := by fun_prop
  let S : Set ℝ := {t | 0 ≤ t ∧ x + t ∉ V}
  have hS : IsClosed S := isClosed_Ici.inter (hV.isClosed_compl.preimage hl)
  have hne : S.Nonempty := by
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    have hC0 := (norm_nonneg x).trans (hC x hx)
    refine ⟨C + ‖x‖ + 1, by positivity, fun hm => ?_⟩
    have h3 : ‖((C + ‖x‖ + 1 : ℝ) : ℂ)‖ ≤ ‖x + ((C + ‖x‖ + 1 : ℝ) : ℂ)‖ + ‖x‖ := by
      calc
        _ = ‖(x + ((C + ‖x‖ + 1 : ℝ) : ℂ)) - x‖ := by rw [add_sub_cancel_left]
        _ ≤ _ := norm_sub_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs] at h3
    linarith [le_abs_self (C + ‖x‖ + 1), hC _ hm]
  have hbd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  have hm := hS.csInf_mem hne hbd
  set T := sInf S with hT
  have h2 : ∀ t : ℝ, 0 ≤ t → t < T → x + (t : ℂ) ∈ V := fun t h0 ht => by
    by_contra hc
    exact not_le.2 ht (csInf_le hbd ⟨h0, hc⟩)
  have hT0 : 0 < T := lt_of_le_of_ne hm.1 fun e => hm.2 (by rw [← e]; simpa using hx)
  have h3 : x + (T : ℂ) ∈ frontier V :=
    by
    refine ⟨?_, by rw [hV.interior_eq]; exact hm.2⟩
    exact
      mem_closure_of_tendsto ((hl.tendsto T).mono_left (nhdsWithin_le_nhds (s := Iio T)))
        (by filter_upwards [Ioo_mem_nhdsLT hT0] with t ht using h2 t ht.1.le ht.2)
  have h5 : (fun t : ℝ => x + (t : ℂ)) '' Icc 0 T ⊆ connectedComponentIn Rᶜ (x + (T : ℂ)) :=
    (isPreconnected_Icc.image _ hl.continuousOn).subset_connectedComponentIn
      ⟨T, ⟨hT0.le, le_rfl⟩, rfl⟩
      (by
        rintro _ ⟨t, ht, rfl⟩
        rcases ht.2.eq_or_lt with e | e
        · rw [e]; exact hsub (hf h3)
        · exact h1 (h2 t ht.1 e))
  rw [← connectedComponentIn_eq (hf h3)] at h5
  exact h5 ⟨0, ⟨le_rfl, hT0.le⟩, by simp⟩

/-! ## 2. Coverings of plane sets -/
section
variable {E : Type*} [TopologicalSpace E] {X : Set ℂ} {G : E → ℂ}

/-- `G` is a covering of `X` -/
structure Cvr (G : E → ℂ) (X : Set ℂ) : Prop where
  cov : ∃ hm : ∀ e, G e ∈ X, IsCoveringMap (codRestrict G X hm)
  surj : ∀ x ∈ X, ∃ e, G e = x

namespace Cvr
variable (H : Cvr G X)
include H

lemma maps (e : E) : G e ∈ X := H.cov.1 e
lemma cont : Continuous G := by
  obtain ⟨hm, h⟩ := H.cov; exact continuous_subtypeVal.comp h.continuous

lemma loc (e : E) : ∃ N ∈ 𝓝 e, InjOn G N := by
  obtain ⟨hm, h⟩ := H.cov
  obtain ⟨φ, h1, h2⟩ := h.isLocalHomeomorph e
  refine ⟨φ.source, φ.open_source.mem_nhds h1, fun x hx y hy e' => φ.injOn hx hy ?_⟩
  rw [← h2]; exact Subtype.ext e'

/-- the lift of a map of a simply connected space -/
lemma lift {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {φ : A → ℂ} (hφ : Continuous φ) (hX : ∀ a, φ a ∈ X)
    {a₀ : A} {e₀ : E} (h0 : G e₀ = φ a₀) :
    ∃ F : A → E, Continuous F ∧ F a₀ = e₀ ∧ ∀ a, G (F a) = φ a :=
  by
  obtain ⟨hm, h⟩ := H.cov
  obtain ⟨F, ⟨h1, h2⟩, -⟩ :=
    h.existsUnique_continuousMap_lifts (A := A) ⟨codRestrict φ X hX, hφ.codRestrict hX⟩ a₀
      e₀ (Subtype.ext h0)
  exact ⟨F, F.continuous, h1, fun a => congrArg Subtype.val (congrFun h2 a)⟩

/-- two lifts that agree at a point -/
lemma uniq {A : Type*} [TopologicalSpace A] {s : Set A} (hs : IsPreconnected s)
    {F F' : A → E} (hF : ContinuousOn F s) (hF' : ContinuousOn F' s)
    (h : ∀ a ∈ s, G (F a) = G (F' a)) {a₀ : A} (ha : a₀ ∈ s) (h0 : F a₀ = F' a₀) :
    EqOn F F' s := by
  obtain ⟨hm, hc⟩ := H.cov
  exact hc.eqOn_of_comp_eqOn hs hF hF' (fun a ha => Subtype.ext (h a ha)) ha h0

/-- a section over an open set with simply connected components -/
lemma sect [Nonempty E] {D : Set ℂ} (hD : IsOpen D) (hDX : D ⊆ X)
    (hs : ∀ z ∈ D, IsSimplyConnected (connectedComponentIn D z)) :
    ∃ τ : ℂ → E, ContinuousOn τ D ∧ ∀ z ∈ D, G (τ z) = z := by
  classical
  have key :
    ∀ V : Set ℂ,
      ∃ F : ℂ → E,
        (∃ z ∈ D, V = connectedComponentIn D z) → ContinuousOn F V ∧ ∀ w ∈ V, G (F w) = w :=
    fun V => by
    by_cases h : ∃ z ∈ D, V = connectedComponentIn D z
    swap; · exact ⟨fun _ => Classical.arbitrary E, fun h' => absurd h' h⟩
    obtain ⟨z, hz, rfl⟩ := h
    have h1 := (hs z hz).simplyConnectedSpace
    have h2 := (hD.connectedComponentIn (x := z)).locallyPathConnectedSpace
    obtain ⟨e, he⟩ := H.surj z (hDX hz)
    obtain ⟨F, f1, -, f3⟩ :=
      H.lift (φ := fun w : connectedComponentIn D z => (w : ℂ)) continuous_subtypeVal
        (fun w => hDX (connectedComponentIn_subset _ _ w.property)) (a₀ :=
        ⟨z, mem_connectedComponentIn hz⟩) he
    refine
      ⟨fun w => if h : w ∈ connectedComponentIn D z then F ⟨w, h⟩ else e, fun _ =>
        ⟨?_, fun w hw => ?_⟩⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      convert f1 using 1
      funext w; simp [domRestrict]
    · simp only [hw, dite_true]; exact f3 _
  choose F hF using key
  refine
    ⟨fun z => F (connectedComponentIn D z) z, fun z hz => ?_, fun z hz =>
      (hF _ ⟨z, hz, rfl⟩).2 z (mem_connectedComponentIn hz)⟩
  have hO := (hD.connectedComponentIn (x := z)).mem_nhds (mem_connectedComponentIn hz)
  refine
    ContinuousAt.continuousWithinAt ((((hF _ ⟨z, hz, rfl⟩).1.continuousAt hO)).congr ?_)
  filter_upwards [hO] with w hw
  rw [connectedComponentIn_eq hw]

/-- a deck map -/
def _root_.MLC.Nc.Dk (G : E → ℂ) (g : E ≃ₜ E) : Prop := ∀ x, G (g x) = G x

omit H in
lemma dk_mul {g g' : E ≃ₜ E} (h : Dk G g) (h' : Dk G g') : Dk G (g * g') := fun x =>
  (h _).trans (h' x)

lemma dk_uniq [PreconnectedSpace E] {g g' : E ≃ₜ E} (h : Dk G g) (h' : Dk G g') {x : E}
    (e : g x = g' x) : g = g' :=
  Homeomorph.ext fun y =>
    H.uniq isPreconnected_univ g.continuous.continuousOn g'.continuous.continuousOn
      (fun a _ => (h a).trans (h' a).symm) (mem_univ x) e (mem_univ y)

lemma dk_ex [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {x y : E}
    (e : G x = G y) : ∃ g : E ≃ₜ E, Dk G g ∧ g x = y :=
  by
  obtain ⟨F, f1, f2, f3⟩ := H.lift H.cont H.maps (a₀ := x) (e₀ := y) e.symm
  obtain ⟨F', k1, k2, k3⟩ := H.lift H.cont H.maps (a₀ := y) (e₀ := x) e
  refine ⟨⟨⟨F, F', fun a => ?_, fun a => ?_⟩, f1, k1⟩, f3, f2⟩
  · exact
      H.uniq isPreconnected_univ (k1.comp f1).continuousOn continuousOn_id
        (fun a _ => (k3 _).trans (f3 a)) (mem_univ x) (by simp [f2, k2]) (mem_univ a)
  · exact
      H.uniq isPreconnected_univ (f1.comp k1).continuousOn continuousOn_id
        (fun a _ => (f3 _).trans (k3 a)) (mem_univ y) (by simp [f2, k2]) (mem_univ a)
end Cvr
end

/-! ## 3. The sheets -/
section
variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} (N : NestP c r p q K a θ) {s : ZMod p → Pt p q}

/-- the flowers and one ray at each flower -/
def Slt (r : ℝ → ℝ → ℂ) (K : Pt p q → Set ℂ) (a : ZMod p → ℂ) (θ : Pt p q → ℝ)
    (s : ZMod p → Pt p q) : Set ℂ :=
  (⋃ i, K i) ∪ ⋃ j, ry r (a j) (θ (s j))

omit [NeZero p] [NeZero q] in
lemma mem_slt {w : ℂ} (h : w ∈ Slt r K a θ s) (h' : w ∉ ⋃ i, K i)
    (ha : ∀ j, a j ∈ ⋃ i, K i) : ∃ j t, 0 < t ∧ w = r (θ (s j)) t :=
  by
  rcases h with h | h
  · exact absurd h h'
  obtain ⟨j, rfl | ⟨t, ht, rfl⟩⟩ := mem_iUnion.1 h
  · exact absurd (ha j) h'
  · exact ⟨j, t, ht, rfl⟩

/-- the angles are discrete -/
lemma gap (θ : Pt p q → ℝ) :
    ∃ ε > 0, ε ≤ 1 / 2 ∧ ∀ i j : Pt p q, ∀ n : ℤ, |θ i + n - θ j| < ε → θ i + n = θ j :=
  by
  have key : ∀ x : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n : ℤ, |x + n| < ε → x + n = 0 := fun x =>
    by
    by_cases h : x - round x = 0
    · filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with ε hε n hn
      have h1 : x + n = ((round x + n : ℤ) : ℝ) := by push_cast; linarith
      rw [h1] at hn ⊢
      have h2 : |round x + n| < 1 := by exact_mod_cast hn.trans hε.2
      rw [Int.abs_lt_one_iff.1 h2]; simp
    · filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 h)] with ε hε n hn
      have h1 := round_le x (-n)
      push_cast at h1; rw [sub_neg_eq_add] at h1
      linarith [hε.2]
  have h1 :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ i j : Pt p q, ∀ n : ℤ, |θ i - θ j + n| < ε → θ i - θ j + n = 0 :=
    eventually_all.2 fun i => eventually_all.2 fun j => key _
  obtain ⟨ε, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  refine ⟨ε, h3.1, h3.2.le, fun i j n hn => ?_⟩
  have := h2 i j n (by rwa [show θ i - θ j + n = θ i + n - θ j by ring])
  linarith

open Classical in
/-- a reader, seen through `proj s` -/
lemma proj_rdr {X : Type*} [TopologicalSpace X] {G : X → ℂ} {W : X → FL p q} {F : Set ℂ}
    (E : Ex r F) (hs : ∀ j, fl (s j) = j) {t : Set X} (h : Rdr r θ G t W) {x : X}
    (hx : x ∈ t) :
    ∀ᶠ y in 𝓝[t] x,
      (∀ j,
          On r θ (s j) (G x) →
            proj s (W y) =
              if Pl r θ (s j) (G y) then proj s (W x) * FreeGroup.of j else proj s (W x)) ∧
        ((∀ j, ¬On r θ (s j) (G x)) → proj s (W y) = proj s (W x)) :=
  by
  filter_upwards [(rdr_iff E).1 h x hx] with y hy
  refine ⟨fun j hj => ?_, fun hj => ?_⟩
  · rw [hy.1 _ hj]; split_ifs
    · rw [map_mul]; congr 1; simp [proj, hs]
    · rfl
  · by_cases ho : ∃ l, On r θ l (G x)
    · obtain ⟨l, hl⟩ := ho
      have hl' : s (fl l) ≠ l := fun e => hj (fl l) (by rwa [e])
      rw [hy.1 l hl]; split_ifs
      · rw [map_mul]; simp [proj, hl']
      · rfl
    · push Not at ho; rw [hy.2 ho]

include N
lemma NestP.land' (hs : ∀ j, fl (s j) = j) (j : ZMod p) : Ld r (θ (s j)) (a j) := by
  have := N.land (s j); rwa [hs j] at this
lemma NestP.cusp_mem (hs : ∀ j, fl (s j) = j) (j : ZMod p) : a j ∈ ⋃ i, K i :=
  mem_iUnion.2 ⟨s j, by have := N.mem (s j); rwa [hs j] at this⟩

lemma NestP.slt_closed (hs : ∀ j, fl (s j) = j) : IsClosed (Slt r K a θ s) :=
  (isClosed_iUnion_of_finite fun i => (N.cpt i).isClosed).union
    (isClosed_iUnion_of_finite fun j => N.ex.ry_closed (N.land' hs j))

lemma NestP.slt_sc (hs : ∀ j, fl (s j) = j) {z : ℂ} (hz : z ∈ (Slt r K a θ s)ᶜ) :
    IsSimplyConnected (connectedComponentIn (Slt r K a θ s)ᶜ z) :=
  by
  have hu : ∀ j, ¬Bornology.IsBounded (ry r (a j) (θ (s j))) := fun j hb =>
    by
    obtain ⟨T, hT⟩ := N.ex.inf _ hb
    exact
      hT (θ (s j)) (max T 1) (le_max_left _ _) (lt_of_lt_of_le one_pos (le_max_right _ _))
        (Or.inr ⟨_, mem_Ioi.2 (lt_of_lt_of_le one_pos (le_max_right _ _)), rfl⟩)
  refine sc_comp (N.slt_closed hs) (fun x hx => ?_) hz
  rcases hx with hx | hx
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    refine
      ⟨K i ∪ ry r (a (fl i)) (θ (s (fl i))),
        union_subset_union (subset_iUnion K i)
          (subset_iUnion (fun j => ry r (a j) (θ (s j))) (fl i)),
        Or.inl hi, ?_, fun hb => hu _ (hb.subset subset_union_right)⟩
    exact
      (N.conn i).isPreconnected.union (a (fl i)) (N.mem i) (Or.inl rfl)
        (N.ex.ry_conn (N.land' hs _))
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    exact
      ⟨_, (subset_iUnion (fun j => ry r (a j) (θ (s j))) j).trans subset_union_right, hj,
        N.ex.ry_conn (N.land' hs j), hu j⟩

/-- **The word determines the lift.** -/
theorem NestP.word_inj {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] {G : E → ℂ} (H : Cvr G (⋃ i, K i)ᶜ)
    (hs : ∀ j, fl (s j) = j) {W : E → FL p q} (hW : Rdr r θ G univ W) {z z' : E}
    (e : G z = G z') (e' : proj s (W z) = proj s (W z')) : z = z' := by
  classical
  have : Nonempty E := ⟨z⟩
  set D := (Slt r K a θ s)ᶜ with hD
  have hDX : D ⊆ (⋃ i, K i)ᶜ := compl_subset_compl.2 subset_union_left
  have hDo : IsOpen D := (N.slt_closed hs).isOpen_compl
  obtain ⟨τ, t1, t2⟩ := H.sect hDo hDX fun z hz => N.slt_sc hs hz
  have hray : ∀ x t, 0 < t → r x t ∈ (⋃ i, K i)ᶜ := fun x t ht h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h;
    exact
      N.ex.esc x t ht
        (N.sub i hi)
          -- the lift of the coordinate
  let A : Set (ℝ × ℝ) := univ ×ˢ Ioi 0
  have hAc : Convex ℝ A := convex_univ.prod (convex_Ioi 0)
  have hAo : IsOpen A := isOpen_univ.prod isOpen_Ioi
  obtain ⟨ρ, r1, r2⟩ : ∃ ρ : ℝ × ℝ → E, ContinuousOn ρ A ∧ ∀ q ∈ A, G (ρ q) = r q.1 q.2 :=
    by
    have := hAc.contractibleSpace ⟨(0, 1), mem_univ _, mem_Ioi.2 one_pos⟩
    have := hAc.locallyPathConnectedSpace
    obtain ⟨e₀, he⟩ := H.surj _ (hray 0 1 one_pos)
    obtain ⟨F, f1, -, f3⟩ :=
      H.lift (A := A) (φ := fun q => r q.val.1 q.val.2)
        (continuousOn_iff_continuous_domRestrict.1 N.ex.cont) (fun q => hray _ _ q.property.2)
        (a₀ := ⟨(0, 1), mem_univ _, mem_Ioi.2 one_pos⟩) he
    refine ⟨fun q => if h : q ∈ A then F ⟨q, h⟩ else e₀, ?_, fun q hq => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      convert f1 using 1
      funext w; simp [domRestrict]
    · simp only [hq, dite_true]; exact f3 _
  obtain ⟨ε, e1, e2, e3⟩ := gap θ
  have hin : ∀ j x t, 0 < t → |x - θ (s j)| < ε → x ≠ θ (s j) → r x t ∈ D :=
    fun j x t ht hx hne h =>
    by
    obtain ⟨i, t', ht', h1⟩ := mem_slt h (hray x t ht) (N.cusp_mem hs)
    obtain ⟨-, n, hn⟩ := (N.ex.inj _ _ _ _ ht' ht).1 h1.symm
    exact
      hne
        (hn ▸ e3 _ _ n (by rwa [← hn]))
          -- the two sides of a ray
  have side :
    ∀ j,
      ∀ B : Set ℝ,
        Convex ℝ B →
          B.Nonempty →
            (∀ x ∈ B, |x - θ (s j)| < ε ∧ x ≠ θ (s j)) →
              ∃ g : E ≃ₜ E, Dk G g ∧ ∀ x ∈ B, ∀ t, 0 < t → g (τ (r x t)) = ρ (x, t) :=
    fun j B hB ⟨x₀, h0⟩ h =>
    by
    have hm : ∀ q ∈ B ×ˢ Ioi (0 : ℝ), r q.1 q.2 ∈ D := fun q hq =>
      hin j _ _ hq.2 (h _ hq.1).1 (h _ hq.1).2
    have hsub : B ×ˢ Ioi (0 : ℝ) ⊆ A := prod_mono (subset_univ _) Subset.rfl
    have h1 : (x₀, (1 : ℝ)) ∈ B ×ˢ Ioi (0 : ℝ) := ⟨h0, mem_Ioi.2 one_pos⟩
    obtain ⟨g, g1, g2⟩ :=
      H.dk_ex (x := τ (r x₀ 1)) (y := ρ (x₀, 1)) (by rw [t2 _ (hm _ h1), r2 _ (hsub h1)])
    refine ⟨g, g1, fun x hx t ht => ?_⟩
    exact
      H.uniq (hB.prod (convex_Ioi 0)).isPreconnected (F := fun q => g (τ (r q.1 q.2)))
        (g.continuous.comp_continuousOn
          (t1.comp (f := fun q : ℝ × ℝ => r q.1 q.2) (N.ex.cont.mono hsub) hm))
        (r1.mono hsub) (fun q hq => by rw [g1, t2 _ (hm q hq), r2 _ (hsub hq)]) h1 g2
        (show (x, t) ∈ B ×ˢ Ioi (0 : ℝ) from ⟨hx, ht⟩)
  choose α a1 a2 using fun j =>
    side j (Ioo (θ (s j)) (θ (s j) + ε)) (convex_Ioo _ _) (nonempty_Ioo.2 (by linarith))
      fun x hx => ⟨by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2], hx.1.ne'⟩
  choose β b1 b2 using fun j =>
    side j (Ioo (θ (s j) - ε) (θ (s j))) (convex_Ioo _ _) (nonempty_Ioo.2 (by linarith))
      fun x hx =>
      ⟨by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2], hx.2.ne⟩
        -- the sheet index
  let I : E → (E ≃ₜ E) → Prop := fun y m =>
    (G y ∈ D ∧ Dk G m ∧ m (τ (G y)) = y) ∨
      ∃ j t δ, 0 < t ∧ G y = r (θ (s j)) t ∧ Dk G δ ∧ δ (ρ (θ (s j), t)) = y ∧ m = δ * β j
  have onD : ∀ j t, 0 < t → r (θ (s j)) t ∉ D := fun j t ht h =>
    h (Or.inr (mem_iUnion.2 ⟨j, Or.inr ⟨t, ht, rfl⟩⟩))
  have same :
    ∀ j t i t', 0 < t → 0 < t' → r (θ (s j)) t = r (θ (s i)) t' → j = i ∧ t = t' :=
    fun j t i t' ht ht' h =>
    by
    obtain ⟨h1, n, h2⟩ := (N.ex.inj _ _ _ _ ht ht').1 h
    exact ⟨by rw [← hs j, ← hs i, N.ang_inj _ _ n h2], h1⟩
  have I_ex : ∀ y, ∃ m, I y m := fun y =>
    by
    by_cases h : G y ∈ D
    · obtain ⟨g, g1, g2⟩ := H.dk_ex (x := τ (G y)) (y := y) (t2 _ h);
      exact ⟨g, Or.inl ⟨h, g1, g2⟩⟩
    · obtain ⟨j, t, ht, h1⟩ := mem_slt (not_not.1 h) (H.maps y) (N.cusp_mem hs)
      obtain ⟨g, g1, g2⟩ :=
        H.dk_ex (x := ρ (θ (s j), t)) (y := y) (by rw [r2 _ ⟨mem_univ _, mem_Ioi.2 ht⟩, h1])
      exact ⟨g * β j, Or.inr ⟨j, t, g, ht, h1, g1, g2, rfl⟩⟩
  have I_eq : ∀ y y' m m', I y m → I y' m' → G y = G y' → (y = y' ↔ m = m') :=
    by
    rintro y y' m m' (⟨h1, h2, h3⟩ | ⟨j, t, δ, ht, h1, h2, h3, rfl⟩)
      (⟨k1, k2, k3⟩ | ⟨i, t', δ', ht', k1, k2, k3, rfl⟩) h
    · refine ⟨fun h' => ?_, fun h' => by rw [← h3, ← k3, h', h]⟩
      subst h'; exact H.dk_uniq h2 k2 (h3.trans k3.symm)
    · exact absurd (h ▸ h1) (k1 ▸ onD i t' ht')
    · exact absurd (h ▸ k1) (h1 ▸ onD j t ht)
    · obtain ⟨rfl, rfl⟩ := same j t i t' ht ht' (h1.symm.trans (h.trans k1))
      refine ⟨fun h' => ?_, fun h' => by rw [← h3, ← k3, mul_right_cancel h']⟩
      subst h'; rw [H.dk_uniq h2 k2 (h3.trans k3.symm)]
  choose M hM using I_ex
  have M_eq : ∀ y m, I y m → M y = m := fun y m h => ((I_eq y y _ _ (hM y) h rfl).1 rfl)
  let γ : ZMod p → (E ≃ₜ E) := fun j => (β j)⁻¹ * α j
  let Φ : FreeGroup (ZMod p) →* (E ≃ₜ E) := FreeGroup.lift γ
  have hlc : IsLocallyConstant fun y => M y * (Φ (proj s (W y)))⁻¹ :=
    by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    obtain ⟨V, hV, hVi⟩ := H.loc y
    have hr := proj_rdr N.ex hs hW (mem_univ y)
    rw [nhdsWithin_univ] at hr
    rcases hM y with ⟨h1, h2, h3⟩ | ⟨j, t, δ, ht, h1, h2, h3, h4⟩
    · have hc : ContinuousAt (fun x => M y (τ (G x))) y :=
        (M y).continuous.continuousAt.comp
          ((t1.continuousAt (hDo.mem_nhds h1)).comp H.cont.continuousAt)
      have hc' : ∀ᶠ x in 𝓝 y, M y (τ (G x)) ∈ V :=
        hc.eventually (by beta_reduce; rw [h3]; exact hV)
      filter_upwards [hr, hc', hV, H.cont.continuousAt.eventually (hDo.mem_nhds h1)] with x
        k1 k2 k3 k4
      have k5 : M x = M y := M_eq x _ (Or.inl ⟨k4, h2, hVi k2 k3 ((h2 _).trans (t2 _ k4))⟩)
      rw [k5, k1.2 fun j ⟨t, ht, h⟩ => onD j t ht (h ▸ h1)]
    · have hq : (θ (s j), t) ∈ A := ⟨mem_univ _, mem_Ioi.2 ht⟩
      have hc : ContinuousAt (fun q => δ (ρ q)) (θ (s j), t) :=
        δ.continuous.continuousAt.comp (r1.continuousAt (hAo.mem_nhds hq))
      have hc' : ∀ᶠ q in 𝓝 (θ (s j), t), δ (ρ q) ∈ V :=
        hc.eventually (by beta_reduce; rw [h3]; exact hV)
      have hb : ∀ᶠ q : ℝ × ℝ in 𝓝 (θ (s j), t), |q.1 - θ (s j)| < ε :=
        by
        have : Continuous fun q : ℝ × ℝ => |q.1 - θ (s j)| := by fun_prop
        exact this.continuousAt.eventually_lt continuousAt_const (by simpa using e1)
      obtain ⟨O, o1, o2, o3⟩ :=
        _root_.eventually_nhds_iff.1 (hc'.and (hb.and (hAo.mem_nhds hq)))
      have hO := N.ex.opn O (fun q hq => (o1 q hq).2.2) o2
      filter_upwards [hr, hV,
        H.cont.continuousAt.eventually (hO.mem_nhds ⟨_, o3, h1.symm⟩)] with x k1 k2 k3
      obtain ⟨⟨x', t'⟩, k4, k5⟩ := k3
      obtain ⟨l1, l2, -, l3⟩ := o1 _ k4
      have ht' : 0 < t' := l3
      change r x' t' = G x at k5
      change |x' - θ (s j)| < ε at l2
      rw [abs_lt] at l2
      have k6 : δ (ρ (x', t')) = x :=
        hVi l1 k2 (by rw [h2, r2 _ ⟨mem_univ _, mem_Ioi.2 ht'⟩, ← k5])
      have k7 := k1.1 j ⟨t, ht, h1⟩
      have hp : Pl r θ (s j) (G x) ↔ θ (s j) < x' :=
        by
        rw [← k5, pl_iff N.ex ht']
        refine
          ⟨fun ⟨n, n1, n2⟩ => ?_, fun h =>
            ⟨0, by push_cast; linarith, by push_cast; linarith⟩⟩
        by_contra h
        have : (0 : ℝ) < n := by linarith
        have : (1 : ℝ) ≤ n := by exact_mod_cast (Int.cast_pos.1 this)
        linarith
      rw [k7, h4]
      rcases lt_trichotomy x' (θ (s j)) with h | h | h
      · rw [ite_eq_right (by rw [hp]; exact h.not_gt)]
        congr 1
        refine
          M_eq x _
            (Or.inl ⟨k5 ▸ hin j x' t' ht' (abs_lt.2 l2) h.ne, Cvr.dk_mul h2 (b1 j), ?_⟩)
        rw [← k5]; exact (congrArg δ (b2 j x' ⟨by linarith, h⟩ t' ht')).trans k6
      · rw [ite_eq_right (by rw [hp]; exact h.not_gt)]
        subst h
        congr 1
        exact M_eq x _ (Or.inr ⟨j, t', δ, ht', k5.symm, h2, k6, rfl⟩)
      · rw [ite_eq_left (hp.2 h), map_mul,
          show Φ (FreeGroup.of j) = (β j)⁻¹ * α j from FreeGroup.lift_apply_of]
        have : M x = δ * α j :=
          by
          refine
            M_eq x _
              (Or.inl ⟨k5 ▸ hin j x' t' ht' (abs_lt.2 l2) h.ne', Cvr.dk_mul h2 (a1 j), ?_⟩)
          rw [← k5]; exact (congrArg δ (a2 j x' ⟨h, by linarith⟩ t' ht')).trans k6
        rw [this]; group
  have h1 := hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ z) (mem_univ z')
  simp only [e'] at h1
  exact (I_eq z z' _ _ (hM z) (hM z') e).2 (mul_right_cancel h1)
end
end
end MLC.Nc
