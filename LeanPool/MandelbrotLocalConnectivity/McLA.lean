/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NearTools
public import LeanPool.MandelbrotLocalConnectivity.Shorten
public import LeanPool.MandelbrotLocalConnectivity.StarRotA

/-! # The `β` fixed point does not disconnect the filled Julia set: plane topology

`Pc K b D`: `D` is a piece of `K \ {b}`, open and closed relative to `K \ {b}`.
* `Pc.conn`: `D ∪ {b}` is connected.
* `Pc.near`: a piece comes near to `b`, in the frontier of `K`.
* `split`: two rays that land on the complement of a piece split it. From Janiszewski's theorem. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.McL
open MLC.StarRot

variable {K : Set ℂ} {b : ℂ} {D D' : Set ℂ}

/-- a piece of `K \ {b}` -/
structure Pc (K : Set ℂ) (b : ℂ) (D : Set ℂ) : Prop where
  sub : D ⊆ K
  nb : b ∉ D
  cl : IsClosed (D ∪ {b})
  op : IsClosed (K \ D)

lemma Pc.compl (h : Pc K b D) (hb : b ∈ K) : Pc K b ((K \ D) \ { b })
    where
  sub := fun _ hz => hz.1.1
  nb := fun h => h.2 rfl
  cl :=
    by
    have : (K \ D) \ { b } ∪ { b } = K \ D :=
      sdiff_union_of_subset (singleton_subset_iff.2 (show b ∈ K \ D from ⟨hb, h.nb⟩))
    rw [this]; exact h.op
  op :=
    by
    have : K \ ((K \ D) \ { b }) = D ∪ { b } :=
      by
      ext z; constructor
      · rintro ⟨h1, h2⟩
        by_contra h3
        exact h2 ⟨⟨h1, fun h => h3 (Or.inl h)⟩, fun h => h3 (Or.inr h)⟩
      · rintro (h1 | rfl)
        exacts [⟨h.sub h1, fun h2 => h2.1.2 h1⟩, ⟨hb, fun h2 => h2.2 rfl⟩]
    rw [this]; exact h.cl

lemma Pc.inter (h : Pc K b D) (h' : Pc K b D') : Pc K b (D ∩ D') where
  sub := fun _ hz => h.sub hz.1
  nb := fun hz => h.nb hz.1
  cl := by rw [inter_union_distrib_right]; exact h.cl.inter h'.cl
  op := by rw [sdiff_inter]; exact h.op.union h'.op

/-- a part of a piece cut out by two disjoint open sets -/
lemma Pc.cut (h : Pc K b D) (hbK : b ∈ K) {O O' : Set ℂ} (hO : IsOpen O) (hO' : IsOpen O')
    (hd : Disjoint O O') (hs : D ⊆ O ∪ O') : Pc K b (D ∩ O)
    where
  sub := fun _ hz => h.sub hz.1
  nb := fun hz => h.nb hz.1
  cl :=
    by
    have : D ∩ O ∪ { b } = (D ∪ { b }) ∩ O'ᶜ ∪ { b } :=
      by
      ext z; constructor
      · rintro (hz | hz)
        exacts [Or.inl ⟨Or.inl hz.1, disjoint_left.1 hd hz.2⟩, Or.inr hz]
      · rintro (⟨hz | hz, h2⟩ | hz)
        exacts [Or.inl ⟨hz, (hs hz).resolve_right h2⟩, Or.inr hz, Or.inr hz]
    rw [this]; exact (h.cl.inter hO'.isClosed_compl).union isClosed_singleton
  op :=
    by
    have : K \ (D ∩ O) = K \ D ∪ (D ∪ { b }) ∩ Oᶜ :=
      by
      ext z; constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : z ∈ D
        · exact Or.inr ⟨Or.inl h3, fun h4 => h2 ⟨h3, h4⟩⟩
        · exact Or.inl ⟨h1, h3⟩
      · rintro (⟨h1, h2⟩ | ⟨h1 | rfl, h2⟩)
        exacts [⟨h1, fun h3 => h2 h3.1⟩, ⟨h.sub h1, fun h3 => h2 h3.2⟩,
          ⟨hbK, fun h3 => h.nb h3.1⟩]
    rw [this]; exact h.op.union (h.cl.inter hO.isClosed_compl)

/-- a piece with `b` is connected -/
lemma Pc.conn (h : Pc K b D) (hK : IsPreconnected K) (hb : b ∈ K) :
    IsPreconnected (D ∪ { b }) :=
  by
  have key :
    ∀ t t' : Set ℂ,
      IsClosed t →
        IsClosed t' →
          D ∪ { b } ⊆ t ∪ t' →
            ((D ∪ { b }) ∩ t').Nonempty → b ∈ t → ((D ∪ { b }) ∩ (t ∩ t')).Nonempty :=
    by
    rintro t t' ht ht' hs ⟨y, hy, hy'⟩ hbt
    by_cases hbt' : b ∈ t'
    · exact ⟨b, Or.inr rfl, hbt, hbt'⟩
    have hyD : y ∈ D := hy.resolve_right fun e => hbt' (e ▸ hy')
    obtain ⟨z, -, z1, z2⟩ :=
      isPreconnected_closed_iff.1 hK (K \ D ∪ (D ∪ { b }) ∩ t) ((D ∪ { b }) ∩ t')
        (h.op.union (h.cl.inter ht)) (h.cl.inter ht')
        (fun z hz => by
          by_cases hzD : z ∈ D
          · rcases hs (Or.inl hzD) with h1 | h1
            exacts [Or.inl (Or.inr ⟨Or.inl hzD, h1⟩), Or.inr ⟨Or.inl hzD, h1⟩]
          · exact Or.inl (Or.inl ⟨hz, hzD⟩))
        ⟨b, hb, Or.inl ⟨hb, h.nb⟩⟩ ⟨y, h.sub hyD, hy, hy'⟩
    rcases z1 with z1 | z1
    · rcases z2.1 with z3 | z3
      · exact absurd z3 z1.2
      · exact absurd (z3 ▸ z2.2) hbt'
    · exact ⟨z, z1.1, z1.2, z2.2⟩
  refine isPreconnected_closed_iff.2 fun t t' ht ht' hs h1 h2 => ?_
  rcases hs (Or.inr rfl) with h3 | h3
  · exact key t t' ht ht' hs h2 h3
  · rw [inter_comm t t']; exact key t' t ht' ht (by rwa [union_comm t' t]) h1 h3

/-- a bounded nonempty open set has a frontier point different from `b` -/
lemma no_front {V : Set ℂ} (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hn : V.Nonempty)
    (hb : b ∉ V) (h : frontier V ⊆ { b }) : False :=
  by
  have h1 : IsPreconnected ({ b }ᶜ : Set ℂ) :=
    ((countable_singleton b).isConnected_compl_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)).isPreconnected
  have h2 : { b }ᶜ ⊆ V ∪ (closure V)ᶜ := fun z hz =>
    by
    by_cases h3 : z ∈ V
    · exact Or.inl h3
    · exact Or.inr fun h4 => hz (h ⟨h4, by rwa [hV.interior_eq]⟩)
  have h3 : (({ b }ᶜ : Set ℂ) ∩ (closure V)ᶜ).Nonempty :=
    by
    by_contra hcon
    have h4 : (univ : Set ℂ) ⊆ closure V ∪ { b } := fun z _ =>
      by
      by_contra h5
      exact hcon ⟨z, fun h6 => h5 (Or.inr h6), fun h6 => h5 (Or.inl h6)⟩
    exact
      NormedSpace.unbounded_univ ℝ ℂ
        ((hVb.closure.union Bornology.isBounded_singleton).subset h4)
  obtain ⟨v, hv⟩ := hn
  obtain ⟨z, -, z1, z2⟩ :=
    h1 V (closure V)ᶜ hV isClosed_closure.isOpen_compl h2 ⟨v, fun e => hb (e ▸ hv), hv⟩ h3
  exact z2 (subset_closure z1)

/-- **A piece comes near to `b` in the frontier of `K`.** -/
lemma Pc.near (h : Pc K b D) (hK : IsPreconnected K) (hb : b ∈ K) (hbi : b ∉ interior K)
    (hn : D.Nonempty) {ε : ℝ} (hε : 0 < ε) : ∃ z ∈ D, ‖z - b‖ < ε ∧ z ∉ interior K :=
  by
  by_contra! hcon
  have h1 : ∀ z ∈ D ∩ ball b ε, z ∈ interior K := fun z hz =>
    hcon z hz.1
      (mem_ball_iff_norm.1 hz.2)
        -- `D` meets the ball
  obtain ⟨y, hyD, hy⟩ : (D ∩ ball b ε).Nonempty :=
    by
    by_contra h2
    obtain ⟨d, hd⟩ := hn
    obtain ⟨z, z0, z1, z2⟩ :=
      (h.conn hK hb) (ball b ε) (closedBall b (ε / 2))ᶜ isOpen_ball
        isClosed_closedBall.isOpen_compl
        (fun z _ => by
          by_cases h3 : z ∈ ball b ε
          · exact Or.inl h3
          · exact Or.inr fun h4 => h3 (closedBall_subset_ball (by linarith) h4))
        ⟨b, Or.inr rfl, mem_ball_self hε⟩
        ⟨d, Or.inl hd, fun h4 => h2 ⟨d, hd, closedBall_subset_ball (by linarith) h4⟩⟩
    rcases z0 with z0 | rfl
    · exact h2 ⟨z, z0, z1⟩
    · exact z2 (mem_closedBall_self (by linarith))
  have hVo : IsOpen (D ∩ ball b ε) :=
    by
    have : D ∩ ball b ε = interior K ∩ (K \ D)ᶜ ∩ ball b ε :=
      by
      ext z; constructor
      · intro hz; exact ⟨⟨h1 z hz, fun h2 => h2.2 hz.1⟩, hz.2⟩
      · rintro ⟨⟨h2, h3⟩, h4⟩
        exact ⟨by by_contra h5; exact h3 ⟨interior_subset h2, h5⟩, h4⟩
    rw [this]; exact (isOpen_interior.inter h.op.isOpen_compl).inter isOpen_ball
  have hpc : IsPreconnected (ball b ε \ { b }) := Short.isPreconnected_punctured b hε
  have h2 : ball b ε \ { b } ⊆ D :=
    by
    have h3 :=
      hpc.subset_left_of_subset_union hVo h.cl.isOpen_compl
        (disjoint_left.2 fun z hz h4 => h4 (Or.inl hz.1))
        (fun z hz => by
          by_cases h4 : z ∈ D
          · exact Or.inl ⟨h4, hz.1⟩
          · exact Or.inr fun h5 => h5.elim h4 hz.2)
        ⟨y, (show y ∈ ball b ε \ { b } from ⟨hy, fun e => h.nb (e ▸ hyD)⟩), hyD, hy⟩
    exact fun z hz => (h3 hz).1
  refine hbi (mem_interior.2 ⟨ball b ε, fun z hz => ?_, isOpen_ball, mem_ball_self hε⟩)
  by_cases h3 : z = b
  · rw [h3]; exact hb
  · exact h.sub (h2 ⟨hz, h3⟩)

/-! ## Two rays split a piece -/

variable {r : ℝ → ℝ → ℂ}

/-- a ray up to the potential `T`, with its landing point -/
lemma seg (E : Ex r K) {θ : ℝ} {y : ℂ} (h : Ld r θ y) {T : ℝ} (hT : 0 < T) :
    IsCompact ({ y } ∪ r θ '' Ioc 0 T) ∧ IsPreconnected ({ y } ∪ r θ '' Ioc 0 T) :=
  by
  let γ : ℝ → ℂ := fun t => if 0 < t then r θ t else y
  have gp : ∀ t, 0 < t → γ t = r θ t := fun t ht => ite_eq_left ht
  have g0 : γ 0 = y := ite_eq_right (lt_irrefl _)
  have hc : ContinuousOn γ (Icc 0 T) := fun t ht =>
    by
    rcases ht.1.eq_or_lt with rfl | h1
    · have h2 : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)) := by
        rw [g0]
        exact
          Tendsto.congr'
            (by filter_upwards [self_mem_nhdsWithin] with t ht using (gp t ht).symm) h
      have h3 : ContinuousWithinAt γ (Ici 0) 0 := continuousWithinAt_Ioi_iff_Ici.1 h2
      exact h3.mono Icc_subset_Ici_self
    · exact
        (((E.cray θ).continuousAt (Ioi_mem_nhds h1)).congr
            (by
              filter_upwards [Ioi_mem_nhds h1] with u hu using
                (gp u hu).symm)).continuousWithinAt
  have e : γ '' Icc 0 T = { y } ∪ r θ '' Ioc 0 T :=
    by
    ext z; constructor
    · rintro ⟨t, ht, rfl⟩
      rcases ht.1.eq_or_lt with rfl | h1
      · exact Or.inl g0
      · exact Or.inr ⟨t, ⟨h1, ht.2⟩, (gp t h1).symm⟩
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, ⟨le_rfl, hT.le⟩, g0⟩
      · exact ⟨t, ⟨ht.1.le, ht.2⟩, gp t ht.1⟩
  rw [← e]
  exact ⟨isCompact_Icc.image_of_continuousOn hc, isPreconnected_Icc.image _ hc⟩

lemma noint {x x' : ℝ} (h : x < x') (h' : x' < x + 1) (n : ℤ) : x' ≠ x + n := fun e => by
  have h3 : (0 : ℝ) < n := by linarith
  have h4 : (n : ℝ) < 1 := by linarith
  have : (0 : ℤ) < n := by exact_mod_cast h3
  have : n < (1 : ℤ) := by exact_mod_cast h4
  omega

/-- **Two rays split a piece**: the rays `A`, `B` land on the complement of the piece `D`; then
the points of `D` where the rays between `A` and `B` land, and the points where the other rays
land, are in complementary pieces. -/
theorem split (E : Ex r K) (hJ : Fib.Janiszewski) (hsur : ∀ z ∉ K, ∃ θ t, 0 < t ∧ z = r θ t)
    (hK : IsCompact K) (hKc : IsPreconnected K) (hb : b ∈ K) (h : Pc K b D) {A B : ℝ}
    (hAB : A < B) (hB1 : B < A + 1)
    {a' b' : ℂ} (hA : Ld r A a') (hB : Ld r B b') (ha : a' ∈ K \ D) (hb' : b' ∈ K \ D) :
    ∃ D₁, Pc K b D₁ ∧ D₁ ⊆ D ∧ ∀ p y, Ld r p y → y ∈ D → (p ∈ Ioo A B → y ∈ D₁) ∧ (p ∈ Ioo B (A +
        1) → y ∉ D₁) := by
  set C := K \ D with hC
  have hCc : IsPreconnected C := by
    have h1 := (h.compl hb).conn hKc hb
    rwa [sdiff_union_of_subset (singleton_subset_iff.2 (show b ∈ K \ D from ⟨hb, h.nb⟩))] at h1
  have hCk : IsCompact C := hK.of_isClosed_subset h.op sdiff_subset
  obtain ⟨sA, sA'⟩ := seg E hA one_pos
  obtain ⟨sB, sB'⟩ := seg E hB one_pos
  let P : Set ℂ := (C ∪ ({a'} ∪ r A '' Ioc 0 1)) ∪ ({b'} ∪ r B '' Ioc 0 1)
  let Q : Set ℂ := (fun θ => r θ 1) '' Icc A B
  have cQ : Continuous fun θ => r θ 1 := E.cont.comp_continuous (f := fun θ => (θ, (1 : ℝ)))
      (by fun_prop) fun θ => ⟨mem_univ _, mem_Ioi.2 one_pos⟩
  have hQc : IsCompact Q := isCompact_Icc.image cQ
  have hPc : IsCompact P := (hCk.union sA).union sB
  have hPcon : IsPreconnected P := IsPreconnected.union b' (Or.inl hb') (Or.inl rfl)
      (hCc.union a' ha (Or.inl rfl) sA') sB'
  have mP : ∀ θ t, 0 < t → r θ t ∈ P → t ≤ 1 ∧ ((∃ n : ℤ, θ = A + n) ∨ ∃ n : ℤ, θ = B + n) := by
    rintro θ t ht ((h | (h | ⟨u, hu, h⟩)) | (h | ⟨u, hu, h⟩))
    · exact absurd h.1 (E.esc θ t ht)
    · exact absurd (h ▸ ha.1) (E.esc θ t ht)
    · obtain ⟨rfl, hn⟩ := (E.inj _ _ _ _ hu.1 ht).1 h; exact ⟨hu.2, Or.inl hn⟩
    · exact absurd (h ▸ hb'.1) (E.esc θ t ht)
    · obtain ⟨rfl, hn⟩ := (E.inj _ _ _ _ hu.1 ht).1 h; exact ⟨hu.2, Or.inr hn⟩
  have mQ : ∀ θ t, 0 < t → r θ t ∈ Q → t = 1 ∧ ∃ θ' ∈ Icc A B, ∃ n : ℤ, θ = θ' + n := by
    rintro θ t ht ⟨θ', h, e⟩
    obtain ⟨rfl, hn⟩ := (E.inj _ _ _ _ one_pos ht).1 e; exact ⟨rfl, θ', h, hn⟩
  have hDPQ : D ⊆ (P ∪ Q)ᶜ := by
    rintro z hz (((h1 | (h1 | ⟨u, hu, h1⟩)) | (h1 | ⟨u, hu, h1⟩)) | ⟨u, hu, h1⟩)
    · exact h1.2 hz
    · exact ha.2 (h1 ▸ hz)
    · exact E.esc A u hu.1 (h1 ▸ h.sub hz)
    · exact hb'.2 (h1 ▸ hz)
    · exact E.esc B u hu.1 (h1 ▸ h.sub hz)
    · exact E.esc u 1 one_pos (by rw [show r u 1 = z from h1]; exact h.sub hz)
  -- the complement of `P ∪ Q` is not connected
  have hnc : ¬ IsPreconnected (P ∪ Q)ᶜ := fun hpre => by
    have h3 := hJ P Q hPc hQc hPcon (isPreconnected_Icc.image _ cQ.continuousOn) hpre
    have h4 : P ∩ Q ⊆ {r A 1, r B 1} := by
      rintro _ ⟨h4, θ, hθ, rfl⟩
      rcases (mP θ 1 one_pos h4).2 with ⟨n, hn⟩ | ⟨n, hn⟩
      · left; change r θ 1 = _; rw [hn, E.add _ _ one_pos]
      · right; change r θ 1 = _; rw [hn, E.add _ _ one_pos]
    have h5 : r A 1 = r B 1 := by
      by_contra hne
      exact h3.infinite_of_nontrivial ⟨_, ⟨Or.inl (Or.inr (Or.inr ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩)),
          A, ⟨le_rfl, hAB.le⟩, rfl⟩, _, ⟨Or.inr (Or.inr ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩), B, ⟨hAB.le,
          le_rfl⟩, rfl⟩, hne⟩
        ((toFinite {r A 1, r B 1}).subset h4)
    obtain ⟨-, n, hn⟩ := (E.inj _ _ _ _ one_pos one_pos).1 h5
    exact noint hAB hB1 n hn
  -- the two connected parts of the basin of infinity
  let I : Set ℂ := (fun q : ℝ × ℝ => r q.1 q.2) '' (Ioo A B ×ˢ Ioo 0 1)
  let J : Set ℂ := (fun q : ℝ × ℝ => r q.1 q.2) '' (Ioo B (A + 1) ×ˢ Ioi 0) ∪ (fun q : ℝ × ℝ => r
      q.1 q.2) '' (univ ×ˢ Ioi 1)
  have hI : IsPreconnected I := E.pre (isPreconnected_Ioo.prod isPreconnected_Ioo)
      (prod_mono (subset_univ _) fun t ht => ht.1)
  have hJc : IsPreconnected J := by
    refine IsPreconnected.union (r ((B + (A + 1)) / 2) 2) ⟨((B + (A + 1)) / 2, 2),
        ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp⟩, rfl⟩ ⟨((B + (A + 1)) / 2, 2),
        ⟨mem_univ _, by simp⟩, rfl⟩
      (E.pre (isPreconnected_Ioo.prod isPreconnected_Ioi) (prod_mono_left (subset_univ _)))
          (E.pre (isPreconnected_univ.prod isPreconnected_Ioi) (prod_mono_right fun t (ht : 1 < t)
          => one_pos.trans ht))
  have hBA : ∀ θ ∈ Ioo B (A + 1), ∀ θ' ∈ Icc A B, ∀ n : ℤ, θ ≠ θ' + n := fun β hβ θ' h n e => by
    rcases h.1.eq_or_lt with rfl | h5
    · exact noint (hAB.trans hβ.1) hβ.2 n e
    · exact noint (h.2.trans_lt hβ.1) (by linarith [hβ.2]) n e
  have hIs : I ⊆ (P ∪ Q)ᶜ := by
    rintro _ ⟨⟨θ, t⟩, ⟨hθ, ht⟩, rfl⟩ (h | h)
    · rcases (mP _ _ ht.1 h).2 with ⟨n, hn⟩ | ⟨n, hn⟩
      · exact noint hθ.1 (hθ.2.trans hB1) n hn
      · exact noint hθ.2 (by linarith [hθ.1]) (-n) (by push_cast; linarith)
    · exact absurd (mQ _ _ ht.1 h).1 ht.2.ne
  have hJs : J ⊆ (P ∪ Q)ᶜ := by
    rintro _ (⟨⟨θ, t⟩, ⟨hθ, ht⟩, rfl⟩ | ⟨⟨θ, t⟩, ⟨-, ht⟩, rfl⟩)
    · rintro (h | h)
      · rcases (mP _ _ ht h).2 with ⟨n, hn⟩ | ⟨n, hn⟩
        exacts [hBA θ hθ A ⟨le_rfl, hAB.le⟩ n hn, hBA θ hθ B ⟨hAB.le, le_rfl⟩ n hn]
      · obtain ⟨-, θ', h3, n, hn⟩ := mQ _ _ ht h; exact hBA θ hθ θ' h3 n hn
    · have ht : 1 < t := ht
      rintro (h | h)
      · exact absurd (mP _ _ (one_pos.trans ht) h).1 (not_le.2 ht)
      · exact absurd (mQ _ _ (one_pos.trans ht) h).1 (ne_of_gt ht)
  have hall : ∀ z ∈ (P ∪ Q)ᶜ, z ∈ K ∨ z ∈ I ∨ z ∈ J := fun z hz => by
    by_cases hzK : z ∈ K
    · exact Or.inl hzK
    obtain ⟨θ, t, ht, rfl⟩ := hsur z hzK
    right
    let θ' := A + Int.fract (θ - A)
    have e : r θ t = r θ' t := by
      have h1 := E.add θ' ⌊θ - A⌋ ht
      rw [← h1]; congr 1; have := Int.floor_add_fract (θ - A); simp only [θ']; linarith
    have f0 := Int.fract_nonneg (θ - A)
    have f1 := Int.fract_lt_one (θ - A)
    rw [e] at hz ⊢
    rcases lt_or_ge 1 t with h1 | h1
    · exact Or.inr (Or.inr ⟨(θ', t), ⟨mem_univ _, h1⟩, rfl⟩)
    have hA' : θ' ≠ A := fun h2 => hz (Or.inl (Or.inl (Or.inr (Or.inr ⟨t, ⟨ht, h1⟩, by rw [h2]⟩))))
    have hB' : θ' ≠ B := fun h2 => hz (Or.inl (Or.inr (Or.inr ⟨t, ⟨ht, h1⟩, by rw [h2]⟩)))
    have h2 : A < θ' := lt_of_le_of_ne (by simp only [θ']; linarith) hA'.symm
    rcases lt_or_gt_of_ne hB' with h3 | h3
    · rcases h1.eq_or_lt with rfl | h4
      · exact (hz (Or.inr ⟨θ', ⟨h2.le, h3.le⟩, rfl⟩)).elim
      · exact Or.inl ⟨(θ', t), ⟨⟨h2, h3⟩, ht, h4⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨(θ', t), ⟨⟨h3, by simp only [θ']; linarith⟩, ht⟩, rfl⟩)
  -- the separation
  have hPQ : IsClosed (P ∪ Q) := (hPc.union hQc).isClosed
  obtain ⟨O, O', hO, hO', hcov, ⟨u, hu, huO⟩, ⟨u', hu', huO'⟩, hdis⟩ : ∃ O O' : Set ℂ,
      IsOpen O ∧ IsOpen O' ∧ (P ∪ Q)ᶜ ⊆ O ∪ O' ∧ ((P ∪ Q)ᶜ ∩ O).Nonempty ∧ ((P ∪ Q)ᶜ ∩
      O').Nonempty ∧ ¬ ((P ∪ Q)ᶜ ∩ (O ∩ O')).Nonempty := by
    rw [IsPreconnected] at hnc; push Not at hnc
    obtain ⟨O, O', h1, h2, h3, h4, h5, h6⟩ := hnc
    exact ⟨O, O', h1, h2, h3, h4, h5, by rw [h6]; exact not_nonempty_empty⟩
  set V := (P ∪ Q)ᶜ ∩ O with hV
  set V' := (P ∪ Q)ᶜ ∩ O' with hV'
  have hVo : IsOpen V := hPQ.isOpen_compl.inter hO
  have hVo' : IsOpen V' := hPQ.isOpen_compl.inter hO'
  have hVd : Disjoint V V' := disjoint_left.2 fun z h1 h2 => hdis ⟨z, h1.1, h1.2, h2.2⟩
  have hVu : (P ∪ Q)ᶜ ⊆ V ∪ V' := fun z hz => (hcov hz).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩
  have hbP : b ∈ P := Or.inl (Or.inl ⟨hb, h.nb⟩)
  -- an open part of the complement meets the basin of infinity
  have hbas : ∀ W W' : Set ℂ, IsOpen W → IsOpen W' → Disjoint W W' → (P ∪ Q)ᶜ ⊆ W ∪ W' → W ⊆ (P ∪
      Q)ᶜ → W.Nonempty → ¬ (I ∪ J ⊆ W') := fun W W' h1 h2 h3 h4 h5 h6 h7 => by
    have h8 : W ⊆ K := fun z hz => (hall z (h5 hz)).resolve_right fun h => disjoint_left.1 h3 hz
        (h7 h)
    have h9 : W ⊆ D := fun z hz => by
      by_contra h
      exact h5 hz (Or.inl (Or.inl (Or.inl ⟨h8 hz, h⟩)))
    refine no_front (b := b) h1 (hK.isBounded.subset h8) h6 (fun hbW => h5 hbW (Or.inl hbP))
        fun z hz => ?_
    rcases closure_minimal (h9.trans subset_union_left) h.cl hz.1 with h10 | h10
    · rcases h4 (hDPQ h10) with h11 | h11
      · exact absurd (show z ∈ interior W by rw [h1.interior_eq]; exact h11) hz.2
      · obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 hz.1 W' h2 h11
        exact absurd y1 (disjoint_left.1 h3 y2)
    · exact h10
  have side : ∀ S : Set ℂ, IsPreconnected S → S ⊆ (P ∪ Q)ᶜ → S ⊆ V ∨ S ⊆ V' := fun S h1 h2 => by
    rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · exact Or.inl (empty_subset _)
    rcases hVu (h2 hs) with h3 | h3
    · exact Or.inl (h1.subset_left_of_subset_union hVo hVo' hVd (h2.trans hVu) ⟨s, hs, h3⟩)
    · exact Or.inr (h1.subset_right_of_subset_union hVo hVo' hVd (h2.trans hVu) ⟨s, hs, h3⟩)
  -- the conclusion from the two sides
  have fin : ∀ W W' : Set ℂ, IsOpen W → IsOpen W' → Disjoint W W' → (P ∪ Q)ᶜ ⊆ W ∪ W' → I ⊆ W → J
      ⊆ W' → ∃ D₁, Pc K b D₁ ∧ D₁ ⊆ D ∧ ∀ p y, Ld r p y → y ∈ D → (p ∈ Ioo A B → y ∈ D₁)
      ∧ (p ∈ Ioo B (A + 1) → y ∉ D₁) := by
    intro W W' h1 h2 h3 h4 h5 h6
    refine ⟨D ∩ W, h.cut hb h1 h2 h3 (hDPQ.trans h4), inter_subset_left, fun p y hy hyD => ⟨fun hp
        => ⟨hyD, ?_⟩, fun hp h7 => ?_⟩⟩
    · refine (h4 (hDPQ hyD)).resolve_right fun h7 => ?_
      obtain ⟨t, t1, t2⟩ := ((hy.eventually (h2.mem_nhds h7)).and (Ioo_mem_nhdsGT one_pos)).exists
      exact disjoint_left.1 h3 (h5 ⟨(p, t), ⟨hp, t2⟩, rfl⟩) t1
    · obtain ⟨t, t1, t2⟩ := ((hy.eventually (h1.mem_nhds h7.2)).and self_mem_nhdsWithin).exists
      exact disjoint_left.1 h3 t1 (h6 (Or.inl ⟨(p, t), ⟨hp, t2⟩, rfl⟩))
  rcases side I hI hIs with i1 | i1 <;> rcases side J hJc hJs with j1 | j1
  · exact (hbas V' V hVo' hVo hVd.symm (by rwa [union_comm V' V]) inter_subset_left ⟨u', hu',
      huO'⟩ (union_subset i1 j1)).elim
  · exact fin V V' hVo hVo' hVd hVu i1 j1
  · exact fin V' V hVo' hVo hVd.symm (by rwa [union_comm V' V]) i1 j1
  · exact (hbas V V' hVo hVo' hVd hVu inter_subset_left ⟨u, hu, huO⟩ (union_subset i1 j1)).elim

end MLC.McL
