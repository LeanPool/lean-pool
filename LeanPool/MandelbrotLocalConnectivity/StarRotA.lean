/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PlaneArcsB

/-!
# Sectors at a repelling fixed point: plane topology

For the field `rot` of `Prim.StarFacts` ([Jas26a, proof of Lemma A.3]). `Ex r K`: the external
rays `r θ`, parametrized by the potential, outside the compact set `K`.
* `Ex.sep2`: a full continuum `S` of `K` with two rays that land in it separates the angles of the
  two arcs. From Janiszewski's theorem (`Sides.crosscut`), and since an arc does not separate the
  plane;
* `Ex.sep`: the case of a point: two rays that land at one point separate the angles of the two
  arcs between them;
* `Ex.near`: from a point near `y` one reaches the near side of a ray at `y` along a circle around
  `y`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.StarRot

/-- external rays: `r θ t` is the point of angle `θ` (in turns) and potential `t > 0` -/
structure Ex (r : ℝ → ℝ → ℂ) (K : Set ℂ) : Prop where
  cont : ContinuousOn (fun q : ℝ × ℝ => r q.1 q.2) (univ ×ˢ Ioi 0)
  opn : ∀ O ⊆ univ ×ˢ Ioi (0 : ℝ), IsOpen O → IsOpen ((fun q : ℝ × ℝ => r q.1 q.2) '' O)
  inj : ∀ θ θ' t t', 0 < t → 0 < t' → (r θ t = r θ' t' ↔ t = t' ∧ ∃ n : ℤ, θ' = θ + n)
  inf : ∀ B : Set ℂ, Bornology.IsBounded B → ∃ T : ℝ, ∀ θ t, T ≤ t → 0 < t → r θ t ∉ B
  esc : ∀ θ t, 0 < t → r θ t ∉ K

/-- the ray `r θ` lands at `y` -/
def Ld (r : ℝ → ℝ → ℂ) (θ : ℝ) (y : ℂ) : Prop := Tendsto (r θ) (𝓝[>] 0) (𝓝 y)

/-- the ray with its landing point -/
def ry (r : ℝ → ℝ → ℂ) (y : ℂ) (θ : ℝ) : Set ℂ := {y} ∪ r θ '' Ioi 0

/--
**First hit.** A path that starts outside the closed set `G` and meets it comes arbitrarily near
to a point of `G` in the component of its starting point.
-/
lemma hit {G : Set ℂ} (hG : IsClosed G) {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1))
    (h0 : c 0 ∉ G) (h1 : ∃ s ∈ Icc (0 : ℝ) 1, c s ∈ G) :
    ∃ s ∈ Icc (0 : ℝ) 1,
      c s ∈ G ∧ ∀ U ∈ 𝓝 (c s), ∃ w ∈ U, w ∈ connectedComponentIn Gᶜ (c 0) :=
  by
  let T := Icc (0 : ℝ) 1 ∩ c ⁻¹' G
  have hT : IsClosed T := hc.preimage_isClosed_of_isClosed isClosed_Icc hG
  have hTc : IsCompact T := isCompact_Icc.of_isClosed_subset hT inter_subset_left
  have hTn : T.Nonempty := by obtain ⟨s, h2, h3⟩ := h1; exact ⟨s, h2, h3⟩
  have hm := hTc.sInf_mem hTn
  set s := sInf T
  have hs0 : 0 < s := lt_of_le_of_ne hm.1.1 fun h => h0 (by rw [h]; exact hm.2)
  have hlt : ∀ x ∈ Ico 0 s, c x ∉ G := fun x hx h =>
    absurd (csInf_le hTc.bddBelow (show x ∈ T from ⟨⟨hx.1, hx.2.le.trans hm.1.2⟩, h⟩))
      (not_le.2 hx.2)
  refine ⟨s, hm.1, hm.2, fun U hU => ?_⟩
  have h2 : Tendsto c (𝓝[Ico 0 s] s) (𝓝 (c s)) :=
    (hc s hm.1).mono_left (nhdsWithin_mono _ fun x hx => ⟨hx.1, hx.2.le.trans hm.1.2⟩)
  have h3 : (𝓝[Ico 0 s] s).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hs0.ne];
    exact right_mem_Icc.2 hs0.le
  obtain ⟨x, hx, hx'⟩ := ((h2.eventually hU).and self_mem_nhdsWithin).exists
  refine ⟨c x, hx, ?_⟩
  have h4 : IsPreconnected (c '' Ico 0 s) :=
    isPreconnected_Ico.image _ (hc.mono fun x hx => ⟨hx.1, hx.2.le.trans hm.1.2⟩)
  exact
    h4.subset_connectedComponentIn ⟨0, ⟨le_rfl, hs0⟩, rfl⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact hlt x hx) ⟨x, hx', rfl⟩

/-- an arc does not separate the plane -/
lemma arc_compl {x z : ℂ} {A : Set ℂ} (h : Prim.Arc x z A) : IsPreconnected Aᶜ := by
  obtain ⟨γ, a, b, hab, hc, hi, -, -, rfl⟩ := h; exact Sides.arc_full hab hc hi

namespace Ex
variable {r : ℝ → ℝ → ℂ} {K : Set ℂ} (E : Ex r K) {y : ℂ} {A B : ℝ}
include E

lemma add (θ : ℝ) (n : ℤ) {t : ℝ} (ht : 0 < t) : r (θ + n) t = r θ t :=
  ((E.inj θ (θ + n) t t ht ht).2 ⟨rfl, n, rfl⟩).symm

lemma ld_add {θ : ℝ} (n : ℤ) (h : Ld r θ y) : Ld r (θ + n) y := by
  refine Tendsto.congr' ?_ h
  filter_upwards [self_mem_nhdsWithin] with t ht using (E.add θ n ht).symm

lemma ry_add (θ : ℝ) (n : ℤ) : ry r y (θ + n) = ry r y θ := by
  unfold ry; congr 1; exact image_congr fun t ht => E.add θ n ht

lemma cray (θ : ℝ) : ContinuousOn (r θ) (Ioi 0) :=
  E.cont.comp (f := fun t => (θ, t)) (by fun_prop) fun t ht => ⟨mem_univ _, ht⟩

/-- the image of a preconnected set of parameters -/
lemma pre {O : Set (ℝ × ℝ)} (hO : IsPreconnected O) (h : O ⊆ univ ×ˢ Ioi 0) :
    IsPreconnected ((fun q : ℝ × ℝ => r q.1 q.2) '' O) :=
  hO.image _ (E.cont.mono h)

lemma ry_closed {θ : ℝ} (h : Ld r θ y) : IsClosed (ry r y θ) :=
  by
  refine isClosed_of_closure_subset fun z hz => ?_
  by_contra hcon
  obtain ⟨T, hT⟩ := E.inf (ball z 1) isBounded_ball
  have hzy : z ≠ y := fun h => hcon (Or.inl h)
  obtain ⟨U, V, hU, hV, hzU, hyV, hUV⟩ := t2_separation hzy
  obtain ⟨δ, hδ, hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h (hV.mem_nhds hyV))
  have hc : IsClosed (r θ '' Icc δ (max δ T)) :=
    (isCompact_Icc.image_of_continuousOn
        ((E.cray θ).mono fun t ht => show (0 : ℝ) < t from lt_of_lt_of_le hδ ht.1)).isClosed
  have hz' : z ∉ r θ '' Icc δ (max δ T) := fun ⟨t, ht, e⟩ =>
    hcon (Or.inr ⟨t, show (0 : ℝ) < t from lt_of_lt_of_le hδ ht.1, e⟩)
  obtain ⟨w, ⟨⟨h1, h2⟩, h3⟩, h4⟩ :=
    mem_closure_iff.1 hz _ ((hU.inter isOpen_ball).inter hc.isOpen_compl)
      ⟨⟨hzU, mem_ball_self one_pos⟩, hz'⟩
  rcases h4 with rfl | ⟨t, ht, rfl⟩
  · exact disjoint_left.1 hUV h1 hyV
  · rcases lt_or_ge t δ with h5 | h5
    · exact disjoint_left.1 hUV h1 (hδ' ⟨ht, h5⟩)
    · rcases le_total t (max δ T) with h6 | h6
      · exact h3 ⟨t, ⟨h5, h6⟩, rfl⟩
      · exact hT θ t ((le_max_right _ _).trans h6) ht h2

lemma ry_conn {θ : ℝ} (h : Ld r θ y) : IsPreconnected (ry r y θ) :=
  by
  have h1 : IsPreconnected (r θ '' Ioi 0) := isPreconnected_Ioi.image _ (E.cray θ)
  refine h1.subset_closure (subset_union_right) ?_
  rintro z (rfl | hz)
  · exact
      mem_closure_of_tendsto h
        (by filter_upwards [self_mem_nhdsWithin] with t ht using ⟨t, ht, rfl⟩)
  · exact subset_closure hz

/-- the two rays up to potential `T`, with the landing point, form an arc -/
lemma arc (hA : Ld r A y) (hB : Ld r B y) (hy : ∀ θ t, 0 < t → r θ t ≠ y)
    (h : ∀ n : ℤ, B ≠ A + n) {T : ℝ} (hT : 0 < T) :
    Prim.Arc (r A T) (r B T) ({ y } ∪ (r A '' Ioc 0 T ∪ r B '' Ioc 0 T)) :=
  by
  let γ : ℝ → ℂ := fun s => if s < 0 then r A (-s) else if 0 < s then r B s else y
  have gn : ∀ s, s < 0 → γ s = r A (-s) := fun s hs => ite_eq_left hs
  have gp : ∀ s, 0 < s → γ s = r B s := fun s hs => by
    simp only [γ, ite_eq_right (not_lt.2 hs.le), ite_eq_left hs]
  have g0 : γ 0 = y := by simp [γ]
  have hc : Continuous γ :=
    by
    refine continuous_iff_continuousAt.2 fun s => ?_
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · have h1 : ContinuousAt (fun s : ℝ => r A (-s)) s :=
        ContinuousAt.comp (g := r A) ((E.cray A).continuousAt (Ioi_mem_nhds (by linarith)))
          continuous_neg.continuousAt
      exact h1.congr (by filter_upwards [Iio_mem_nhds hs] with u hu using (gn u hu).symm)
    · rw [ContinuousAt, g0, ← nhdsNE_sup_pure, ← nhdsLT_sup_nhdsGT]
      refine ((Tendsto.sup ?_ ?_).sup ?_)
      · have h1 : Tendsto (fun s : ℝ => -s) (𝓝[<] 0) (𝓝[>] 0) :=
          by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have := (continuous_neg (G := ℝ)).tendsto 0; rw [neg_zero] at this;
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with s hs using neg_pos.2 (mem_Iio.1 hs)
        exact
          (Tendsto.comp hA h1).congr'
            (by filter_upwards [self_mem_nhdsWithin] with u hu using (gn u hu).symm)
      · exact
          Tendsto.congr'
            (by filter_upwards [self_mem_nhdsWithin] with u hu using (gp u hu).symm) hB
      · rw [tendsto_pure_left]; intro s hs; rw [g0]; exact mem_of_mem_nhds hs
    · exact
        ((E.cray B).continuousAt (Ioi_mem_nhds hs)).congr
          (by filter_upwards [Ioi_mem_nhds hs] with u hu using (gp u hu).symm)
  have hAB : ∀ s t, 0 < s → 0 < t → r A s ≠ r B t := fun s t hs ht e => by
    obtain ⟨-, n, hn⟩ := (E.inj _ _ _ _ hs ht).1 e; exact h n hn
  refine ⟨γ, -T, T, by linarith, hc.continuousOn, fun s _ s' _ e => ?_, ?_, gp T hT, ?_⟩
  · rcases lt_trichotomy s 0 with hs | rfl | hs <;>
      rcases lt_trichotomy s' 0 with hs' | rfl | hs'
    · rw [gn s hs, gn s' hs'] at e;
      linarith [((E.inj _ _ _ _ (neg_pos.2 hs) (neg_pos.2 hs')).1 e).1]
    · rw [gn s hs, g0] at e; exact absurd e (hy _ _ (neg_pos.2 hs))
    · rw [gn s hs, gp s' hs'] at e; exact absurd e (hAB _ _ (neg_pos.2 hs) hs')
    · rw [gn s' hs', g0] at e; exact absurd e.symm (hy _ _ (neg_pos.2 hs'))
    · rfl
    · rw [gp s' hs', g0] at e; exact absurd e.symm (hy _ _ hs')
    · rw [gp s hs, gn s' hs'] at e; exact absurd e.symm (hAB _ _ (neg_pos.2 hs') hs)
    · rw [gp s hs, g0] at e; exact absurd e (hy _ _ hs)
    · rw [gp s hs, gp s' hs'] at e; exact ((E.inj _ _ _ _ hs hs').1 e).1
  · rw [gn _ (by linarith), neg_neg]
  · ext z; constructor
    · rintro ⟨s, hs, rfl⟩
      rcases lt_trichotomy s 0 with h1 | rfl | h1
      · exact Or.inr (Or.inl ⟨-s, ⟨by linarith, by linarith [hs.1]⟩, (gn s h1).symm⟩)
      · exact Or.inl g0
      · exact Or.inr (Or.inr ⟨s, ⟨h1, hs.2⟩, (gp s h1).symm⟩)
    · rintro (rfl | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact ⟨0, ⟨by linarith, hT.le⟩, g0⟩
      · exact
          ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by
            rw [gn _ (by linarith [hs.1]), neg_neg]⟩
      · exact ⟨s, ⟨by linarith [hs.1], hs.2⟩, gp s hs.1⟩

/-- the points of a ray up to potential `T`, with the landing point -/
def stub (r : ℝ → ℝ → ℂ) (y : ℂ) (θ T : ℝ) : Set ℂ := {y} ∪ r θ '' Ioc 0 T

/-- such a piece is compact, connected and does not separate the plane -/
lemma stub_facts (hA : Ld r A y) (hy : ∀ θ t, 0 < t → r θ t ≠ y) {T : ℝ} (hT : 0 < T) :
    IsCompact (stub r y A T) ∧
      IsPreconnected (stub r y A T) ∧ IsPreconnected (stub r y A T)ᶜ :=
  by
  classical
  let γ : ℝ → ℂ := fun s => if 0 < s then r A s else y
  have gp : ∀ s, 0 < s → γ s = r A s := fun s hs => ite_eq_left hs
  have g0 : γ 0 = y := by simp [γ]
  have hc : ContinuousOn γ (Icc 0 T) := fun s hs =>
    by
    rcases hs.1.eq_or_lt with rfl | h
    · rw [ContinuousWithinAt, g0]
      have h1 : Tendsto γ (𝓝[>] 0) (𝓝 y) :=
        hA.congr' (by filter_upwards [self_mem_nhdsWithin] with u hu using (gp u hu).symm)
      have h2 : 𝓝[Icc 0 T] (0 : ℝ) ≤ 𝓝[>] 0 ⊔ pure 0 := by
        rw [sup_comm, ← nhdsWithin_insert];
        exact
          nhdsWithin_mono _ fun x hx => by
            rcases hx.1.eq_or_lt with h | h
            · exact Or.inl h.symm
            · exact Or.inr h
      refine (Tendsto.sup h1 ?_).mono_left h2
      rw [tendsto_pure_left]; intro s hs; rw [g0]; exact mem_of_mem_nhds hs
    · exact
        (((E.cray A).continuousAt (Ioi_mem_nhds h)).congr
            (by
              filter_upwards [Ioi_mem_nhds h] with u hu using
                (gp u hu).symm)).continuousWithinAt
  have ha : Prim.Arc y (r A T) (stub r y A T) :=
    by
    refine ⟨γ, 0, T, hT.le, hc, fun s hs s' hs' e => ?_, g0, gp T hT, ?_⟩
    · rcases hs.1.eq_or_lt with rfl | h <;> rcases hs'.1.eq_or_lt with rfl | h'
      · rfl
      · rw [g0, gp s' h'] at e; exact absurd e.symm (hy _ _ h')
      · rw [g0, gp s h] at e; exact absurd e (hy _ _ h)
      · rw [gp s h, gp s' h'] at e; exact ((E.inj _ _ _ _ h h').1 e).1
    · ext w; constructor
      · rintro ⟨s, hs, rfl⟩
        rcases hs.1.eq_or_lt with rfl | h
        · exact Or.inl g0
        · exact Or.inr ⟨s, ⟨h, hs.2⟩, (gp s h).symm⟩
      · rintro (rfl | ⟨s, hs, rfl⟩)
        · exact ⟨0, ⟨le_rfl, hT.le⟩, g0⟩
        · exact ⟨s, ⟨hs.1.le, hs.2⟩, gp s hs.1⟩
  refine ⟨PlaneArcs.arc_compact ha, ?_, arc_compl ha⟩
  obtain ⟨γ, a, b, -, hc, -, -, -, e⟩ := ha; rw [← e]; exact isPreconnected_Icc.image _ hc

open MLC.Sides (crosscut link noint two_points) in
/--
**A full continuum with two rays that land in it separates the angles of the two arcs between
them.**
-/
theorem sep2 (hJ : Fib.Janiszewski) {z z' : ℂ} {S : Set ℂ} (hS : IsCompact S)
    (hSc : IsPreconnected S) (hSf : IsPreconnected Sᶜ) (hy : ∀ θ t, 0 < t → r θ t ∉ S)
    (hz : z ∈ S) (hz' : z' ∈ S) (hA : Ld r A z) (hB : Ld r B z') (hAB : A < B)
    (hB1 : B < A + 1) {α β s s' : ℝ} (hα : α ∈ Ioo A B) (hβ : β ∈ Ioo B (A + 1))
    (hs : 0 < s) (hs' : 0 < s') {C : Set ℂ} (hC : IsPreconnected C) (h1 : r α s ∈ C)
    (h2 : r β s' ∈ C) (hd : C ⊆ (S ∪ (ry r z A ∪ ry r z' B))ᶜ) : False :=
  by
  obtain ⟨L, L1, L2, L3, L4, L5⟩ :=
    link (hS.isClosed.union ((E.ry_closed hA).union (E.ry_closed hB))).isOpen_compl hC hd h1
      h2
  obtain ⟨T₀, hT₀⟩ := E.inf L L2.isBounded
  obtain ⟨T, t0, t1, t2⟩ : ∃ T, T₀ ≤ T ∧ s < T ∧ s' < T :=
    ⟨T₀ ⊔ (s ⊔ s' + 1), le_sup_left, lt_sup_of_lt_right (by linarith [le_max_left s s']),
      lt_sup_of_lt_right (by linarith [le_max_right s s'])⟩
  have hT : 0 < T := hs.trans t1
  have hzy : ∀ θ t, 0 < t → r θ t ≠ z := fun θ t ht e => hy θ t ht (e ▸ hz)
  have hzy' : ∀ θ t, 0 < t → r θ t ≠ z' := fun θ t ht e => hy θ t ht (e ▸ hz')
  obtain ⟨a1, a2, a3⟩ := E.stub_facts hA hzy hT
  obtain ⟨b1, b2, b3⟩ := E.stub_facts hB hzy' hT
  let P : Set ℂ := S ∪ stub r z A T ∪ stub r z' B T
  let Q : Set ℂ := (fun θ => r θ T) '' Icc A B
  have cQ : Continuous fun θ => r θ T :=
    E.cont.comp_continuous (f := fun θ => (θ, T)) (by fun_prop) fun θ => ⟨mem_univ _, hT⟩
  have hPsub : P ⊆ S ∪ (ry r z A ∪ ry r z' B) :=
    by
    rintro w ((hw | rfl | ⟨t, ht, rfl⟩) | rfl | ⟨t, ht, rfl⟩)
    exacts [.inl hw, .inl hz, .inr (.inl (.inr ⟨t, ht.1, rfl⟩)), .inl hz',
      .inr (.inr (.inr ⟨t, ht.1, rfl⟩))]
      -- the points of the rays on `P` and on `Q`
  have mP :
    ∀ θ t, 0 < t → r θ t ∈ P → t ≤ T ∧ ((∃ n : ℤ, θ = A + n) ∨ ∃ n : ℤ, θ = B + n) :=
    by
    rintro θ t ht ((h | h | ⟨u, hu, h⟩) | h | ⟨u, hu, h⟩)
    · exact absurd h (hy θ t ht)
    · exact absurd h (hzy θ t ht)
    · obtain ⟨rfl, hn⟩ := (E.inj _ _ _ _ hu.1 ht).1 h; exact ⟨hu.2, .inl hn⟩
    · exact absurd h (hzy' θ t ht)
    · obtain ⟨rfl, hn⟩ := (E.inj _ _ _ _ hu.1 ht).1 h; exact ⟨hu.2, .inr hn⟩
  have mQ : ∀ θ t, 0 < t → r θ t ∈ Q → t = T ∧ ∃ θ' ∈ Icc A B, ∃ n : ℤ, θ = θ' + n :=
    by
    rintro θ t ht ⟨θ', h, e⟩
    obtain ⟨rfl, hn⟩ := (E.inj _ _ _ _ hT ht).1 e; exact ⟨rfl, θ', h, hn⟩
  have fP : IsPreconnected Pᶜ :=
    by
    refine
      Sides.full_union_pt (a := z') (hS.union a1) b1
        (Sides.full_union_pt (a := z) hS a1 hSf a3 ?_) b3 ?_
    · rintro w ⟨h, h' | ⟨t, ht, rfl⟩⟩
      exacts [h', absurd h (hy _ _ ht.1)]
    · rintro w ⟨h, h' | ⟨t, ht, rfl⟩⟩
      · exact h'
      · rcases h with h | h | ⟨u, hu, h⟩
        · exact absurd h (hy _ _ ht.1)
        · exact absurd h (hzy _ _ ht.1)
        · obtain ⟨-, n, hn⟩ := (E.inj _ _ _ _ hu.1 ht.1).1 h;
          exact absurd hn (noint hAB hB1 n)
  obtain ⟨U, V, X, XU, XV⟩ :=
    crosscut hJ (P := P) (Q := Q) (A :=
      (fun q : ℝ × ℝ => r q.1 q.2) '' (Ioo A B ×ˢ Ioo 0 T)) (B :=
      (fun q : ℝ × ℝ => r q.1 q.2) '' ({ β } ×ˢ Ioi 0 ∪ univ ×ˢ Ioi T))
      ((hS.union a1).union b1)
      ((hSc.union z hz (Or.inl rfl) a2).union z' (Or.inl hz') (Or.inl rfl) b2) fP
      (isCompact_Icc.image cQ) (isPreconnected_Icc.image _ cQ.continuousOn)
      (two_points (x := r A T) (y := r B T)
        (by
          rintro _ ⟨h4, θ, hθ, rfl⟩
          exact
            (mP θ T hT h4).2.imp (fun ⟨n, hn⟩ => by simp only [hn, E.add _ _ hT])
              fun ⟨n, hn⟩ => by simp only [hn, E.add _ _ hT]; rfl)
        ⟨.inl (.inr (.inr ⟨T, ⟨hT, le_rfl⟩, rfl⟩)), A, ⟨le_rfl, hAB.le⟩, rfl⟩
        ⟨.inr (.inr ⟨T, ⟨hT, le_rfl⟩, rfl⟩), B, ⟨hAB.le, le_rfl⟩, rfl⟩ fun e => by
        obtain ⟨-, n, hn⟩ := (E.inj _ _ _ _ hT hT).1 e; exact noint hAB hB1 n hn)
      (E.pre (isPreconnected_Ioo.prod isPreconnected_Ioo)
        (prod_mono (subset_univ _) fun t ht => ht.1))
      (E.pre
        (IsPreconnected.union (β, T + 1) ⟨rfl, by simp; linarith⟩ ⟨trivial, by simp⟩
          (isPreconnected_singleton.prod isPreconnected_Ioi)
          (isPreconnected_univ.prod isPreconnected_Ioi))
        (union_subset (prod_mono_left (subset_univ _))
          (prod_mono_right fun t (ht : T < t) => hT.trans ht)))
      ⟨_, (α, s), ⟨hα, hs, t1⟩, rfl⟩ ⟨_, (β, s'), .inl ⟨rfl, hs'⟩, rfl⟩
      (by
        rintro _ ⟨⟨θ, t⟩, ⟨hθ, ht⟩, rfl⟩ (h | h)
        · rcases (mP _ _ ht.1 h).2 with ⟨n, hn⟩ | ⟨n, hn⟩
          exacts [noint hθ.1 (hθ.2.trans hB1) n hn,
            noint hθ.2 (by linarith [hθ.1]) (-n) (by push_cast; linarith)]
        · exact ht.2.ne (mQ _ _ ht.1 h).1)
      (by
        rintro _ ⟨⟨θ, t⟩, ⟨rfl, ht⟩ | ⟨-, ht⟩, rfl⟩ (h | h)
        · rcases (mP _ _ ht h).2 with ⟨n, hn⟩ | ⟨n, hn⟩
          exacts [noint (hAB.trans hβ.1) hβ.2 n hn, noint hβ.1 (by linarith [hβ.2]) n hn]
        · obtain ⟨-, θ', h3, n, hn⟩ := mQ _ _ ht h
          rcases h3.1.eq_or_lt with rfl | h5
          exacts [noint (hAB.trans hβ.1) hβ.2 n hn,
            noint (h3.2.trans_lt hβ.1) (by linarith [hβ.2]) n hn]
        · exact absurd (mP _ _ (hT.trans ht) h).1 (not_le.2 ht)
        · exact absurd (mQ _ _ (hT.trans ht) h).1 (ne_of_gt ht))
      (by
        rintro _ ⟨φ, hφ, rfl⟩ hn
        have hφ' : φ ∈ Ioo A B :=
          ⟨lt_of_le_of_ne hφ.1 fun h =>
              hn (.inl (.inr (.inr ⟨T, ⟨hT, le_rfl⟩, by rw [h]⟩))),
            lt_of_le_of_ne hφ.2 fun h => hn (.inr (.inr ⟨T, ⟨hT, le_rfl⟩, by rw [h]⟩))⟩
        filter_upwards [(E.opn (Ioo A B ×ˢ Ioi 0) (prod_mono_left (subset_univ _))
                (isOpen_Ioo.prod isOpen_Ioi)).mem_nhds
            ⟨(φ, T), ⟨hφ', hT⟩, rfl⟩]
        rintro _ ⟨⟨θ, t⟩, ⟨hθ, ht⟩, rfl⟩ hw
        rcases lt_trichotomy t T with h | rfl | h
        exacts [.inl ⟨(θ, t), ⟨hθ, ht, h⟩, rfl⟩,
          absurd (.inr ⟨θ, Ioo_subset_Icc_self hθ, rfl⟩) hw,
          .inr ⟨(θ, t), .inr ⟨trivial, h⟩, rfl⟩])
  refine
    X.no_cross L3 (fun w hw h => h.elim (fun h => L1 hw (hPsub h)) ?_) L4
      (XU ⟨(α, s), ⟨hα, hs, t1⟩, rfl⟩) L5 (XV ⟨(β, s'), .inl ⟨rfl, hs'⟩, rfl⟩)
  rintro ⟨θ, -, rfl⟩
  exact hT₀ θ T t0 hT hw

/-- **Two rays that land at one point separate the angles of the two arcs between them.** -/
theorem sep (hJ : Fib.Janiszewski) (hA : Ld r A y) (hB : Ld r B y)
    (hy : ∀ θ t, 0 < t → r θ t ≠ y) (hAB : A < B) (hB1 : B < A + 1) {α β s s' : ℝ}
    (hα : α ∈ Ioo A B) (hβ : β ∈ Ioo B (A + 1)) (hs : 0 < s) (hs' : 0 < s') {C : Set ℂ}
    (hC : IsPreconnected C) (h1 : r α s ∈ C) (h2 : r β s' ∈ C)
    (hd : C ⊆ (ry r y A ∪ ry r y B)ᶜ) : False :=
  E.sep2 hJ (isCompact_singleton (x := y)) isPreconnected_singleton
    (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex])
        y).isPreconnected
    hy rfl rfl hA hB hAB hB1 hα hβ hs hs' hC h1 h2
    (by
      rwa [union_eq_self_of_subset_left
          (singleton_subset_iff.2 (Or.inl (Or.inl rfl) : y ∈ ry r y A ∪ ry r y B))])

/-- `sep` for angles that are near to two rays, on the same side -/
theorem sep_near (hJ : Fib.Janiszewski) (hA : Ld r A y) (hB : Ld r B y)
    (hy : ∀ θ t, 0 < t → r θ t ≠ y) (hAB : ∀ n : ℤ, B ≠ A + n) :
    ∃ ε > 0,
      ∀ δ δ' : ℝ,
        |δ| < ε →
          |δ'| < ε →
            0 < δ * δ' →
              ∀ s s',
                0 < s →
                  0 < s' →
                    ∀ C : Set ℂ,
                      IsPreconnected C →
                        r (A + δ) s ∈ C →
                          r (B + δ') s' ∈ C → C ⊆ (ry r y A ∪ ry r y B)ᶜ → False :=
  by
  let k : ℤ := -⌊B - A⌋
  have h1 : A < B + k := by
    have h2 := Int.floor_le (B - A)
    refine
      lt_of_le_of_ne (by simp only [k]; push_cast; linarith) fun h =>
        hAB (-k) (by push_cast; linarith)
  have h2 : B + k < A + 1 := by
    have := Int.lt_floor_add_one (B - A)
    simp only [k]
    push_cast
    linarith
  refine
    ⟨min (B + k - A) (A + 1 - (B + k)), lt_min (by linarith) (by linarith),
      fun δ δ' hδ hδ' hpos s s' hs hs' C hC c1 c2 hd => ?_⟩
  have a1 := hδ.trans_le (min_le_left _ _); have a2 := hδ.trans_le (min_le_right _ _)
  have b1 := hδ'.trans_le (min_le_left _ _); have b2 := hδ'.trans_le (min_le_right _ _)
  rw [abs_lt] at a1 a2 b1 b2
  have hB' := E.ld_add k hB
  have hd' : C ⊆ (ry r y A ∪ ry r y (B + k))ᶜ := by rwa [E.ry_add]
  have c2' : r (B + k + δ') s' ∈ C := by
    rwa [show B + k + δ' = B + δ' + k by ring, E.add _ _ hs']
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨p1, p2⟩ | ⟨p1, p2⟩
  · exact
      E.sep hJ hA hB' hy h1 h2 (α := A + δ) (β := B + k + δ') ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ hs hs' hC c1 c2' hd'
  · have c1' : r (A + 1 + δ) s ∈ C := by
      rw [show A + 1 + δ = A + δ + (1 : ℤ) by push_cast; ring, E.add _ _ hs]; exact c1
    exact
      E.sep hJ hA hB' hy h1 h2 (α := B + k + δ') (β := A + 1 + δ) ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ hs' hs hC c2' c1' hd'

/-- **From a point near `y` to a side of a ray at `y`**, along the circle around `y`. -/
theorem near {G : Set ℂ} (hG : IsClosed G) {ρ : ℝ} {Θ : Set ℝ} (hΘ : ∀ h ∈ G, h ∈ ball y ρ → h ≠ y →
  ∃ θ ∈ Θ, ∃ t, 0 < t ∧ h = r θ t) (hΘG : ∀ θ ∈ Θ, ∀ t, 0 < t → r θ t ∈ G)
    {θ₀ : ℝ} (h0 : θ₀ ∈ Θ) (hl : Ld r θ₀ y) (hout : ∃ t, 0 < t ∧ r θ₀ t ∉ ball y ρ) {u : ℂ}
      (hu : u ∈ ball y ρ) (huG : u ∉ G) (huy : u ≠ y) :
    ∃ θ ∈ Θ, ∀ ε > 0, ∃ δ t, δ ≠ 0 ∧ |δ| < ε ∧ 0 < t ∧ r (θ + δ) t ∈ connectedComponentIn Gᶜ u := by
  have hd : 0 < ‖u - y‖ := norm_pos_iff.2 (sub_ne_zero.2 huy)
  have hdρ : ‖u - y‖ < ρ := by rwa [mem_ball, dist_eq_norm] at hu
  -- the ray meets the circle
  obtain ⟨t₁, ht₁, h1⟩ := hout
  obtain ⟨t₂, h2, ht₂⟩ := ((hl.eventually (ball_mem_nhds y hd)).and self_mem_nhdsWithin).exists
  obtain ⟨_, ⟨t, ht, rfl⟩, h3⟩ : ∃ z ∈ r θ₀ '' Ioi 0, ‖z - y‖ = ‖u - y‖ := by
    have h4 : IsPreconnected (r θ₀ '' Ioi 0) := isPreconnected_Ioi.image _ (E.cray θ₀)
    have h5 := h4.intermediate_value (f := fun z => ‖z - y‖) ⟨t₂, ht₂, rfl⟩ ⟨t₁, ht₁, rfl⟩
      (by fun_prop)
    exact h5 ⟨by rw [dist_eq_norm] at h2; exact h2.le,
      by rw [mem_ball, dist_eq_norm, not_lt] at h1; exact hdρ.le.trans h1⟩
  let c : ℝ → ℂ := fun s => y + (u - y) * exp ((2 * π * s : ℝ) * I)
  have hcn : ∀ s, ‖c s - y‖ = ‖u - y‖ := fun s => by simp only [c, add_sub_cancel_left, norm_mul,
    norm_exp_ofReal_mul_I, mul_one]
  have hc0 : c 0 = u := by simp [c]
  obtain ⟨s, hs, h4⟩ : ∃ s ∈ Icc (0 : ℝ) 1, c s = r θ₀ t := by
    let w := (r θ₀ t - y) / (u - y)
    have hw : ‖w‖ = 1 := by rw [norm_div, h3, div_self hd.ne']
    have hw2 : exp ((arg w : ℝ) * I) = w := by have := norm_mul_exp_arg_mul_I w; rwa [hw,
      ofReal_one, one_mul] at this
    refine ⟨Int.fract (arg w / (2 * π)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    have h6 : exp ((2 * π * Int.fract (arg w / (2 * π)) : ℝ) * I) = w := by
      conv_rhs => rw [← hw2]
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-⌊arg w / (2 * π)⌋, ?_⟩
      have h7 : 2 * π * Int.fract (arg w / (2 * π)) = arg w - ⌊arg w / (2 * π)⌋ * (2 * π) := by
        rw [Int.fract]; field_simp [Real.pi_ne_zero]
      rw [h7]; push_cast; ring
    simp only [c, h6, w]
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 huy)]; ring
  obtain ⟨x, -, h5, h6⟩ := hit hG (c := c) (by fun_prop) (by rw [hc0]; exact huG) ⟨s, hs,
    by rw [h4]; exact hΘG θ₀ h0 t ht⟩
  obtain ⟨θ, hθ, τ, hτ, h7⟩ := hΘ _ h5 (by rw [mem_ball, dist_eq_norm, hcn]; exact hdρ)
    fun h => by have := hcn x; rw [h, sub_self, norm_zero] at this; exact hd.ne this
  refine ⟨θ, hθ, fun ε hε => ?_⟩
  obtain ⟨_, ⟨⟨φ, t'⟩, ⟨hφ, ht'⟩, rfl⟩, h8⟩ := h6 _ ((E.opn (Ioo (θ - ε) (θ + ε) ×ˢ Ioi 0)
    (prod_mono_left (subset_univ _)) (isOpen_Ioo.prod isOpen_Ioi)).mem_nhds
    ⟨(θ, τ), ⟨⟨by linarith, by linarith⟩, hτ⟩, h7.symm⟩)
  rw [hc0] at h8
  refine ⟨φ - θ, t', fun h => ?_, abs_lt.2 ⟨by linarith [hφ.1], by linarith [hφ.2]⟩, ht',
    by rwa [add_sub_cancel]⟩
  obtain rfl := sub_eq_zero.1 h
  exact connectedComponentIn_subset _ _ h8 (hΘG _ hθ _ ht')

end Ex
end MLC.StarRot
