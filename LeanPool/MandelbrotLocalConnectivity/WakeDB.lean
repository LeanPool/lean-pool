/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Surface
public import LeanPool.MandelbrotLocalConnectivity.StarRotA

/-!
# The wake theorem for all parameters, II: plane topology

Paper proof: notes-review/WakeRoot-proof.md, Section 2, step (d).
`Ex.across`: two external rays that land at DIFFERENT points do not separate the plane; in the
form that is used: every component of the complement contains points of rays with angles on either
arc.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.WakeD
open MLC.StarRot (Ex Ld ry)
open MLC.Prim (Arc)

variable {r : ℝ → ℝ → ℂ} {K : Set ℂ} {y y' : ℂ} {A B : ℝ}

/-- a ray up to potential `T`, with its landing point, is an arc -/
lemma ray_arc (E : Ex r K) (hy : y ∈ K) (h : Ld r A y) {T : ℝ} (hT : 0 < T) :
    Arc y (r A T) ({ y } ∪ r A '' Ioc 0 T) :=
  by
  have ne : ∀ u, 0 < u → r A u ≠ y := fun u hu e => E.esc A u hu (e ▸ hy)
  refine
    ⟨Pseudo.withEnd y (r A), 0, T, hT.le, fun s hs => ?_, fun s hs s' hs' e => ?_,
      Pseudo.withEnd_zero _ _, Pseudo.withEnd_ne _ _ hT.ne', ?_⟩
  · rcases hs.1.eq_or_lt with rfl | h0
    · have h1 : ContinuousWithinAt (Pseudo.withEnd y (r A)) (Ioi 0) 0 :=
        by
        rw [ContinuousWithinAt, Pseudo.withEnd_zero]
        exact
          Tendsto.congr'
            (by
              filter_upwards [self_mem_nhdsWithin] with u hu using
                (Pseudo.withEnd_ne _ _ (ne_of_gt hu)).symm)
            h
      exact
        (continuousWithinAt_insert_self.2 h1).mono fun u hu => by
          rw [insert_Ioi]
          exact hu.1
    · refine (((E.cray A).continuousAt (Ioi_mem_nhds h0)).congr ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds h0] with u hu using
        (Pseudo.withEnd_ne _ _ (ne_of_gt hu)).symm
  · rcases hs.1.eq_or_lt with rfl | h0 <;> rcases hs'.1.eq_or_lt with rfl | h0'
    · rfl
    · rw [Pseudo.withEnd_zero, Pseudo.withEnd_ne _ _ h0'.ne'] at e;
      exact absurd e.symm (ne _ h0')
    · rw [Pseudo.withEnd_zero, Pseudo.withEnd_ne _ _ h0.ne'] at e; exact absurd e (ne _ h0)
    · rw [Pseudo.withEnd_ne _ _ h0.ne', Pseudo.withEnd_ne _ _ h0'.ne'] at e;
      exact ((E.inj _ _ _ _ h0 h0').1 e).1
  · ext z; constructor
    · rintro ⟨u, hu, rfl⟩
      rcases hu.1.eq_or_lt with rfl | h0
      · exact Or.inl (Pseudo.withEnd_zero _ _)
      · exact Or.inr ⟨u, ⟨h0, hu.2⟩, (Pseudo.withEnd_ne _ _ h0.ne').symm⟩
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨0, ⟨le_rfl, hT.le⟩, Pseudo.withEnd_zero _ _⟩
      · exact ⟨u, ⟨hu.1.le, hu.2⟩, Pseudo.withEnd_ne _ _ hu.1.ne'⟩

lemma noint {x : ℝ} (h : 0 < x) (h' : x < 1) (m : ℤ) : x ≠ m := fun e => by
  rw [e] at h h'
  have h : (0 : ℤ) < m := by exact_mod_cast h
  have h' : m < (1 : ℤ) := by exact_mod_cast h'
  omega

open MLC.StarRot (arc_compl) in
open MLC.Sides (crosscut link two_points spread) in
/-- **Two rays that land at different points do not separate the plane.** `G` is the potential. -/
theorem across (E : Ex r K) (hy : y ∈ K) (hy' : y' ∈ K) (hne : y ≠ y') (hA : Ld r A y)
    (hB : Ld r B y') (hAB : A < B) (hB1 : B < A + 1) {G : ℂ → ℝ} (hG : Continuous G) (hgr : ∀ θ u,
    0 < u → G (r θ u) = u)
    (hsur : ∀ z, 0 < G z → ∃ θ, z = r θ (G z)) {c : ℂ} (hc : c ∉ ry r y A ∪ ry r y' B) :
    ∃ θ ∈ Ioo B (A + 1), ∃ u, 0 < u ∧ r θ u ∈ connectedComponentIn (ry r y A ∪ ry r y' B)ᶜ c := by
  obtain ⟨T, hT, hcT⟩ : ∃ T, 0 < T ∧ G c < T := ⟨G c ⊔ 0 + 1, by linarith [le_max_right (G c) 0],
      by linarith [le_max_left (G c) 0]⟩
  let P : Set ℂ := {y} ∪ r A '' Ioc 0 T
  let P' : Set ℂ := {y'} ∪ r B '' Ioc 0 T
  let Q : Set ℂ := (fun θ => r θ T) '' Icc A B
  have aP : Arc y (r A T) P := ray_arc E hy hA hT
  have aP' : Arc y' (r B T) P' := ray_arc E hy' hB hT
  have cQ : Continuous fun θ => r θ T := E.cont.comp_continuous (f := fun θ => (θ, T))
      (by fun_prop) fun θ => ⟨mem_univ _, hT⟩
  have aQ : Arc (r A T) (r B T) Q := by
    refine ⟨fun θ => r θ T, A, B, hAB.le, cQ.continuousOn, fun θ hθ θ' hθ' e => ?_, rfl, rfl, rfl⟩
    obtain ⟨-, m, hm⟩ := (E.inj _ _ _ _ hT hT).1 e
    rcases lt_trichotomy θ θ' with h | h | h
    exacts [absurd hm (Sides.noint h (by linarith [hθ.1, hθ'.2]) m), h,
        absurd (by push_cast; linarith) (Sides.noint h (by linarith [hθ'.1, hθ.2]) (-m))]
  -- a ray meets another one, or the level `T`, only where it should
  have ne : ∀ {x θ u}, x ∈ K → 0 < u → r θ u ≠ x := fun hx hu e => E.esc _ _ hu (e ▸ hx)
  have hit : ∀ {x φ θ u}, x ∈ K → 0 < u → r θ u ∈ ({x} ∪ r φ '' Ioc 0 T : Set ℂ) → u ≤ T ∧ ∃ m :
      ℤ, θ = φ + m := by
    rintro x φ θ u hx hu (h | ⟨v, hv, h⟩)
    exacts [absurd h (ne hx hu), by obtain ⟨rfl, hn⟩ := (E.inj _ _ _ _ hv.1 hu).1 h; exact ⟨hv.2,
        hn⟩]
  have hitQ : ∀ {θ u}, 0 < u → r θ u ∈ Q → u = T := by
    rintro θ u hu ⟨θ', -, h⟩
    exact ((E.inj _ _ _ _ hT hu).1 h).1.symm
  have i1 : P ∩ Q ⊆ {r A T} := by
    rintro _ ⟨h, θ, hθ, rfl⟩
    obtain ⟨-, m, rfl⟩ := hit hy hT h
    exact E.add A m hT
  have i2 : (P ∪ Q) ∩ P' ⊆ {r B T} := by
    rintro z ⟨h, h2 | ⟨u, hu, rfl⟩⟩
    · rw [mem_singleton_iff.1 h2] at h
      rcases h with (h | ⟨u, hu, h⟩) | ⟨θ, -, h⟩
      exacts [absurd h.symm hne, absurd h (ne hy' hu.1), absurd h (ne hy' hT)]
    · rcases h with h | h
      · obtain ⟨-, m, hm⟩ := hit hy hu.1 h; exact absurd hm (Sides.noint hAB hB1 m)
      · rw [hitQ hu.1 h]; rfl
  have kP := PlaneArcs.arc_compact aP; have kP' := PlaneArcs.arc_compact aP'; have kQ :=
      PlaneArcs.arc_compact aQ
  have full : IsPreconnected (P ∪ Q ∪ P')ᶜ := Sides.full_union_pt (kP.union kQ) kP'
      (Sides.full_union_pt kP kQ (arc_compl aP) (arc_compl aQ) i1) (arc_compl aP')
    i2
  have sub : ∀ {x φ}, ry r x φ ⊆ ({x} ∪ r φ '' Ioc 0 T) ∪ {z | T ≤ G z} := fun {x φ} => by
    rintro z (h | ⟨u, hu, rfl⟩)
    · exact .inl (.inl h)
    · exact (le_total u T).imp (fun h => .inr ⟨u, ⟨hu, h⟩, rfl⟩)
        fun h => by rw [mem_ofPred_eq, hgr φ u hu]; exact h
  set Z : Set ℂ := P ∪ Q ∪ P' ∪ {z | T ≤ G z}
  have hZ : IsClosed Z := ((kP.union kQ).union kP').isClosed.union (isClosed_le continuous_const hG)
  have hmono := connectedComponentIn_mono c (show Zᶜ ⊆ (ry r y A ∪ ry r y' B)ᶜ from
      compl_subset_compl.2 (union_subset (sub.trans (union_subset_union_left _
      (subset_union_left.trans subset_union_left))) (sub.trans (union_subset_union_left _
      subset_union_right))))
  have hcK : c ∉ P ∪ Q ∪ P' := by
    have up : ∀ {x φ}, ({x} ∪ r φ '' Ioc 0 T : Set ℂ) ⊆ ry r x φ := fun {x φ} =>
        union_subset_union_right _ (image_mono Ioc_subset_Ioi_self)
    rintro ((h | ⟨θ, -, h⟩) | h)
    exacts [hc (.inl (up h)), by rw [← h, hgr θ T hT] at hcT; exact lt_irrefl _ hcT,
        hc (.inr (up h))]
  by_contra! hno
  -- the component spreads over the complement of the tripod
  have key : (P ∪ Q ∪ P')ᶜ ⊆ connectedComponentIn Zᶜ c := spread hZ.isOpen_compl full ⟨c, hcK,
      mem_connectedComponentIn fun h => h.elim hcK (not_le.2 hcT)⟩ fun w hw hwZ hcl => by
    have h1 : T ≤ G w := (not_not.1 hwZ).resolve_left hw
    have h2 : G w = T := le_antisymm (closure_minimal (fun z hz => show G z ≤ T from le_of_not_ge
        fun h => (connectedComponentIn_subset _ _ hz : z ∉ Z) (.inr h)) (isClosed_le hG
        continuous_const) hcl) h1
    obtain ⟨θ, hθ⟩ := hsur w (h2 ▸ hT)
    rw [h2, ← E.add θ (-⌊θ - A⌋) hT] at hθ
    set φ := θ + (-⌊θ - A⌋ : ℤ) with hφ
    have f1 : A ≤ φ ∧ φ < A + 1 := by rw [hφ]; push_cast; constructor <;> linarith [Int.floor_le (θ
            - A), Int.lt_floor_add_one (θ - A)]
    have f3 : B < φ := lt_of_not_ge fun h => hw (.inl (.inr ⟨φ, ⟨f1.1, h⟩, hθ.symm⟩))
    obtain ⟨_, ⟨⟨θ', u⟩, ⟨g1, g2⟩, rfl⟩, h3⟩ := mem_closure_iff_nhds.1 hcl _ ((E.opn (Ioo B (A +
        1) ×ˢ Ioi 0) (prod_mono_left (subset_univ _)) (isOpen_Ioo.prod isOpen_Ioi)).mem_nhds ⟨(φ,
        T), ⟨⟨f3, f1.2⟩, hT⟩, hθ.symm⟩)
    exact hno θ' g1 u g2 (hmono h3)
  have hβ : (B + (A + 1)) / 2 ∈ Ioo B (A + 1) := ⟨by linarith, by linarith⟩
  refine hno _ hβ (T / 2) (by linarith) (hmono (key ?_))
  rintro ((h | h) | h)
  · obtain ⟨-, m, hm⟩ := hit hy (by linarith) h; exact Sides.noint (by linarith) (by linarith) m hm
  · linarith [hitQ (by linarith) h]
  · obtain ⟨-, m, hm⟩ := hit hy' (by linarith) h; exact Sides.noint (by linarith) (by linarith) m hm

end MLC.WakeD
