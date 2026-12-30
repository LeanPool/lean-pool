/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CanonH
public import LeanPool.MandelbrotLocalConnectivity.CoverA

/-!
# Canonical weighted arc diagrams, part I: the ends of `U \ (K_0 ∪ … ∪ K_{p-1})`

The annular covers of `CanonicalDiagram` and an annular cover at the ideal boundary of `U` form a
system `Sys` with `p + 1` ends. Lifting of proper homotopies.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.CanonProof
open MLC.Funnel MLC.Surf MLC.CoverFacts

/--
`P`, on the strip `0 < Im z < h`, is the annular cover of `U \ 𝒦` at the ideal boundary of `U`
-/
structure OuterCover (U 𝒦 : Set ℂ) (h : ℝ) (P : ℂ → ℂ) : Prop where
  pos : 0 < h
  holo : DifferentiableOn ℂ P (S h)
  period : ∀ z ∈ S h, P (z + 1) = P z
  cover : ∃ hm : MapsTo P (S h) (U \ 𝒦), IsCoveringMap hm.restrict
  inj : ∀ z ∈ S (h / 2), ∀ w ∈ S (h / 2), P z = P w → ∃ n : ℤ, w = z + n
  low : ∀ C ⊆ U, IsCompact C → ∃ ε > 0, ∀ z ∈ S h, z.im < ε → P z ∉ C

lemma cov_of {P : ℂ → ℂ} {h : ℝ} {Y : Set ℂ} (hY : IsOpen Y)
    (hd : DifferentiableOn ℂ P (S h))
    (hc : ∃ hm : MapsTo P (S h) Y, IsCoveringMap hm.restrict) : Cusp.Cov P (S h) Y :=
  by
  obtain ⟨hm, hc⟩ := hc
  refine ⟨isOpen_S h, hd, ?_⟩
  have hO : IsOpen ((S h).domRestrict P ⁻¹' Y) := by
    rw [show (S h).domRestrict P ⁻¹' Y = univ from eq_univ_of_forall fun z => hm z.property];
    exact isOpen_univ
  refine IsCoveringMapOn.of_isCoveringMap_restrictPreimage _ hY hO ?_
  let ψ : ((S h).domRestrict P ⁻¹' Y) ≃ₜ S h :=
    ⟨⟨fun x => x.val, fun x => ⟨x, hm x.property⟩, fun _ => rfl, fun _ => rfl⟩, by fun_prop, by
      fun_prop⟩
  exact (IsCoveringMap.comp_homeomorph_iff (f := hm.restrict) ψ).2 hc

lemma cov_surj {P : ℂ → ℂ} {h : ℝ} {Y : Set ℂ} (hY : IsOpen Y)
    (hYc : IsPreconnected Y) (hh : 0 < h) (C : Cusp.Cov P (S h) Y)
    (hm : MapsTo P (S h) Y) : ∀ y ∈ Y, ∃ z ∈ S h, P z = y :=
  by
  have key :
    ∀ y ∈ Y,
      ∀ ε, ball y ε ⊆ Y → ∀ y' ∈ ball y ε, (y' ∈ P '' S h → ball y ε ⊆ P '' S h) :=
    by
    rintro y hy ε hε y' hy' ⟨b, hb, hb'⟩ x hx
    obtain ⟨G, -, g2, g3, -⟩ :=
      C.lift isOpen_ball (convex_ball y ε) (f := id) differentiableOn_id hε hy' hb hb'
    exact ⟨G x, g2 hx, g3 x hx⟩
  have h1 : IsOpen (P '' S h) :=
    isOpen_iff_mem_nhds.2 fun y hy =>
      by
      have hyY : y ∈ Y := by obtain ⟨z, hz, rfl⟩ := hy; exact hm hz
      obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 hY y hyY
      exact
        mem_of_superset (ball_mem_nhds y hε) (key y hyY ε h2 y (mem_ball_self hε) hy)
  have h2 : IsOpen (Y \ P '' S h) :=
    isOpen_iff_mem_nhds.2 fun y hy =>
      by
      obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 hY y hy.1
      exact
        mem_of_superset (ball_mem_nhds y hε) fun x hx =>
          ⟨h3 hx, fun h4 => hy.2 (key y hy.1 ε h3 x hx h4 (mem_ball_self hε))⟩
  obtain ⟨z, hz⟩ : (S h).Nonempty :=
    ⟨((h / 2 : ℝ) : ℂ) * I, by
      simp only [S, mem_ofPred_eq, im_ofReal_mul, I_im, mul_one];
      constructor <;> linarith⟩
  intro y hy
  exact
    hYc.subset_left_of_subset_union h1 h2 disjoint_sdiff_right
      (fun x hx => by by_cases h : x ∈ P '' S h; exacts [.inl h, .inr ⟨hx, h⟩])
      ⟨P z, hm hz, z, hz, rfl⟩ hy

lemma AF.of {P : ℂ → ℂ} {h : ℝ} {Y : Set ℂ} {F : Filter ℂ} (hY : IsOpen Y)
    (hYc : IsPreconnected Y) (hh : 0 < h) (hd : DifferentiableOn ℂ P (S h))
    (hp : ∀ z ∈ S h, P (z + 1) = P z)
    (hc : ∃ hm : MapsTo P (S h) Y, IsCoveringMap hm.restrict)
    (hi : ∀ z ∈ S (h / 2), ∀ w ∈ S (h / 2), P z = P w → ∃ n : ℤ, w = z + n)
    (hl : ∀ O ∈ F, ∃ ε > 0, ∀ z ∈ S h, z.im < ε → P z ∈ O) : AF Y F P h :=
  by
  have C := cov_of hY hd hc
  obtain ⟨hm, -⟩ := hc
  exact
    ⟨hh, hd, hm, fun z hz => C.deriv_ne hz (hm hz), hp, cov_surj hY hYc hh C hm,
      fun Ω h1 h2 g h3 h4 y₀ h5 a h6 h7 => C.lift h1 h2 h3 h4 h5 h6 h7, hl, h / 2, by
      linarith, fun z hz w hw h1 h2 => hi z ⟨hz.1, h1⟩ w ⟨hw.1, h2⟩⟩

/-- the filter of the neighborhoods of the ideal boundary of `U` -/
def outF (U : Set ℂ) : Filter ℂ
    where
  sets := {O | ∃ C ⊆ U, IsCompact C ∧ Cᶜ ⊆ O}
  univ_sets := ⟨∅, empty_subset _, isCompact_empty, subset_univ _⟩
  sets_of_superset := fun ⟨C, h1, h2, h3⟩ h => ⟨C, h1, h2, h3.trans h⟩
  inter_sets := fun ⟨C, h1, h2, h3⟩ ⟨C', h1', h2', h3'⟩ => ⟨C ∪ C', union_subset h1 h1',
      h2.union h2', by
    rw [compl_union];
      exact inter_subset_inter h3 h3'⟩

lemma AF.of_cover {U 𝒦 K₀ : Set ℂ} {h : ℝ} {P : ℂ → ℂ} (A : Height.AnnularCover U 𝒦 K₀ h P)
    (hY : IsOpen (U \ 𝒦)) (hYc : IsPreconnected (U \ 𝒦)) : AF (U \ 𝒦) (𝓝ˢ K₀) P h :=
  by
  refine AF.of hY hYc A.pos A.holo A.period A.cover A.collar.inj fun O hO => ?_
  obtain ⟨V, h1, h2, h3⟩ := mem_nhdsSet_iff_exists.1 hO
  obtain ⟨ε, h4, h5⟩ := A.collar.low V h1 h2
  exact
    ⟨min ε (h / 2), lt_min h4 (by linarith [A.pos]), fun z hz h6 =>
      h3 (h5 z ⟨hz.1, h6.trans_le (min_le_right _ _)⟩ (h6.trans_le (min_le_left _ _)))⟩

lemma AF.of_outer {U 𝒦 : Set ℂ} {h : ℝ} {P : ℂ → ℂ} (A : OuterCover U 𝒦 h P)
    (hY : IsOpen (U \ 𝒦)) (hYc : IsPreconnected (U \ 𝒦)) : AF (U \ 𝒦) (outF U) P h :=
  by
  refine AF.of hY hYc A.pos A.holo A.period A.cover A.inj fun O ⟨C, h1, h2, h3⟩ => ?_
  obtain ⟨ε, h4, h5⟩ := A.low C h1 h2
  exact ⟨ε, h4, fun z hz h6 => h3 (h5 z hz h6)⟩

/-- standing hypotheses of `CanonicalDiagram` -/
structure Holes (U : Set ℂ) {p : ℕ} [NeZero p] (K : ZMod p → Set ℂ) : Prop where
  two_le : 2 ≤ p
  unif : ∃ ψ a, Unif ψ U a
  compact : ∀ i, IsCompact (K i)
  conn : ∀ i, IsConnected (K i)
  nontriv : ∀ i, (K i).Nontrivial
  full : ∀ i, IsPreconnected (K i)ᶜ
  sub : ∀ i, K i ⊆ U
  disj : ∀ i j, i ≠ j → Disjoint (K i) (K j)

namespace Holes
variable {U : Set ℂ} {p : ℕ} [NeZero p] {K : ZMod p → Set ℂ} (H : Holes U K)
include H

lemma open' : IsOpen U := PlanarPairs.isOpen_of_unif H.unif

lemma closed : IsClosed (⋃ i, K i) := isClosed_iUnion_of_finite fun i => (H.compact i).isClosed

lemma isOpen : IsOpen (U \ ⋃ i, K i) := H.open'.sdiff H.closed

lemma preconn (hR : Annul.ExtRiemann) : IsPreconnected (U \ ⋃ i, K i) := by
  classical
  have key : ∀ s : Finset (ZMod p), IsPreconnected (U \ ⋃ i ∈ s, K i) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨ψ, a, hψ⟩ := H.unif
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, sdiff_empty]
      rw [← hψ.image]; exact (convex_ball _ _).isPreconnected.image _ hψ.diff.continuousOn
    | insert j s hj
      ih =>
      obtain ⟨φ, Θ, X⟩ := hR _ (H.compact j) (H.conn j) (H.full j) (H.nontriv j)
      have h1 :=
        conn_sdiff X (H.compact j).isClosed
          (H.open'.sdiff (isClosed_biUnion_finset fun i _ => (H.compact i).isClosed)) ih
          fun x hx =>
          ⟨H.sub j hx, fun h =>
            by
            obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
            exact disjoint_left.1 (H.disj j i (by rintro rfl; exact hj hi)) hx hxi⟩
      convert h1 using 1
      rw [Finset.set_biUnion_insert, union_comm, ← sdiff_sdiff_left]
  simpa using key Finset.univ

lemma nhds_disj {i j : ZMod p} (hij : i ≠ j) : Disjoint (𝓝ˢ (K i)) (𝓝ˢ (K j)) :=
  (SeparatedNhds.of_isCompact_isCompact (H.compact i) (H.compact j)
      (H.disj i j hij)).disjoint_nhdsSet

lemma out_disj (i : ZMod p) : Disjoint (𝓝ˢ (K i)) (outF U) :=
  by
  obtain ⟨C, h1, h2, h3⟩ := exists_compact_between (H.compact i) H.open' (H.sub i)
  exact
    Filter.disjoint_iff.2
      ⟨interior C, isOpen_interior.mem_nhdsSet.2 h2, Cᶜ, ⟨C, h3, h1, subset_rfl⟩,
        disjoint_compl_right.mono_left interior_subset⟩
end Holes

section
variable {U : Set ℂ} {p : ℕ} [NeZero p] {K : ZMod p → Set ℂ} {h : ZMod p → ℝ}
  {P : ZMod p → ℂ → ℂ} {h₀ : ℝ} {P₀ : ℂ → ℂ}

/-- data at all ends: `none` is the ideal boundary of `U` -/
noncomputable def allF (U : Set ℂ) (K : ZMod p → Set ℂ) (e : Option (ZMod p)) : Filter ℂ :=
  e.elim (outF U) fun i => 𝓝ˢ (K i)
/-- the annular covers at all ends -/
noncomputable def allP (P : ZMod p → ℂ → ℂ) (P₀ : ℂ → ℂ) (e : Option (ZMod p)) : ℂ → ℂ :=
  e.elim P₀ P
/-- the heights at all ends -/
noncomputable def allh (h : ZMod p → ℝ) (h₀ : ℝ) (e : Option (ZMod p)) : ℝ := e.elim h₀ h

theorem sys (H : Holes U K) (hR : Annul.ExtRiemann)
    (hA : ∀ i, Height.AnnularCover U (⋃ i, K i) (K i) (h i) (P i))
    (hO : OuterCover U (⋃ i, K i) h₀ P₀) :
    Sys (U \ ⋃ i, K i) (allF U K) (allP P P₀) (allh h h₀) :=
  by
  have h1 := H.preconn hR
  refine ⟨?_, ?_, fun e f => ?_⟩
  · rintro (_ | i)
    · exact AF.of_outer hO H.isOpen h1
    · exact AF.of_cover (hA i) H.isOpen h1
  · rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · exact (H.out_disj j).symm
    · exact H.out_disj i
    · exact H.nhds_disj fun h => hij (by rw [h])
  · classical
    have h2 :
      ({ e, f } : Finset (Option (ZMod p))).card <
        (Finset.univ : Finset (Option (ZMod p))).card :=
      by
        rw [Finset.card_univ, Fintype.card_option, ZMod.card]
        have := Finset.card_le_two (a := e) (b := f)
        have := H.two_le
        omega
    obtain ⟨g, -, hg⟩ := Finset.exists_mem_notMem_of_card_lt_card h2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
    exact ⟨g, hg⟩

lemma allCov (H : Holes U K) (hA : ∀ i, Height.AnnularCover U (⋃ i, K i) (K i) (h i) (P i))
    (hO : OuterCover U (⋃ i, K i) h₀ P₀) (e : Option (ZMod p)) :
    Cusp.Cov (allP P P₀ e) (S (allh h h₀ e)) (U \ ⋃ i, K i) :=
  by
  rcases e with _ | i
  · exact cov_of H.isOpen hO.holo hO.cover
  · exact cov_of H.isOpen (hA i).holo (hA i).cover
end

/-! ## Lifting of homotopies -/

section
variable {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ} (H : Sys Y F P h)
include H

/-- A connected set over the half strips of the ends stays in one half strip. -/
lemma stay {X : Type*} [TopologicalSpace X] {C : Set X} (hC : IsPreconnected C) {e : ι}
    {α : X → ℂ} (hα : ContinuousOn α C) (hm : MapsTo α C (S (h e)))
    (hP : ∀ x ∈ C, ∃ i, P e (α x) ∈ P i '' S (h i / 2)) {x₀ : X} (hx₀ : x₀ ∈ C)
    (h0 : α x₀ ∈ S (h e / 2)) : ∀ x ∈ C, α x ∈ S (h e / 2) :=
  by
  let A : Set ℂ := S (h e / 2)
  let B : Set ℂ :=
    {z |
      z ∈ S (h e) ∧
        ∃ i T T', Lift (P e) (P i) (h e) (h i) T T' ∧ Nt (h e) (h i) T ∧ T z ∈ S (h i / 2)}
  have hB : IsOpen B :=
    by
    have :
      B =
        ⋃ i,
          ⋃ T,
            ⋃ T',
              ⋃ (_ : Lift (P e) (P i) (h e) (h i) T T' ∧ Nt (h e) (h i) T),
                S (h e) ∩ T ⁻¹' S (h i / 2) :=
      by
        ext z
        simp only [B, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, exists_prop]
        tauto
    rw [this]
    exact
      isOpen_iUnion fun i =>
        isOpen_iUnion fun T =>
          isOpen_iUnion fun T' =>
            isOpen_iUnion fun L =>
              L.1.d.continuousOn.isOpen_inter_preimage (isOpen_S _) (isOpen_S _)
  have hAB : Disjoint A B := disjoint_left.2 fun z hz ⟨_, i, T, T', _, N, h1⟩ => N z hz h1
  have hcov : α '' C ⊆ A ∪ B := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, w, hw, he⟩ := hP x hx
    obtain ⟨T, T', L, hT⟩ :=
      (H.af e).exists_lift (H.af i) (hm hx) (half_sub (H.pos i) hw) he.symm
    rcases H.dich L with N | ⟨rfl, n, hn⟩
    · exact .inr ⟨hm hx, i, T, T', L, N, by rw [hT]; exact hw⟩
    · left
      rw [← hT, hn _ (hm hx)] at hw
      simpa [A, S] using hw
  have :=
    (hC.image α hα).subset_left_of_subset_union (isOpen_S _) hB hAB hcov
      ⟨α x₀, ⟨x₀, hx₀, rfl⟩, h0⟩
  exact fun x hx => this ⟨x, hx, rfl⟩

/--
**Lifting of a proper homotopy.** `G s` is a homotopy of paths of `Y` that are uniformly near the
ends for small parameters and for parameters near one. The lift of `G 1` that begins with a lift
of `G 0`
which joins `I` and `J` joins the same half strips. -/
theorem hom_lift (hC : ∀ e, Cusp.Cov (P e) (S (h e)) Y) (a : Arc P h) {G : ℝ × ℝ → ℂ}
    (hG : ContinuousOn G (Icc 0 1 ×ˢ Ioo 0 1)) (hGY : MapsTo G (Icc 0 1 ×ˢ Ioo 0 1) Y)
    {δ : ℝ} (hδ : 0 < δ)
    (hs :
      ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ t ∈ Ioo (0 : ℝ) 1, t < δ ∨ 1 - t < δ → ∃ i, G (s, t) ∈ P i '' S (h i / 2))
    (hJ : a.Joins fun t => G (0, t)) :
    ∃ g : ℝ → ℂ,
      ContinuousOn g (Ioo 0 1) ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ S (h a.e) ∧ P a.e (g t) = G (1, t)) ∧
          (∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ S (h a.e / 2)) ∧
            ∀ᶠ t in 𝓝[<] (1 : ℝ), a.T (g t) ∈ S (h a.f / 2) :=
  by
  obtain ⟨g₀, g1, g2, g3, g4⟩ := hJ
  have hmem :
    ∀ x : unitInterval × Ioo (0 : ℝ) 1,
      ((x.1 : ℝ), (x.2 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
    fun x => ⟨x.1.property, x.2.property⟩
  obtain ⟨Γ, k1, k2, k3, k4, -⟩ :=
    (hC a.e).homotopy (A := Ioo (0 : ℝ) 1) (H := fun x => G (x.1, x.2))
      (hG.comp_continuous (by fun_prop) hmem) (fun x => hGY (hmem x)) (f₀ := fun t => g₀ t)
      (g1.comp_continuous continuous_subtypeVal fun t => t.property) (fun t => (g2 t t.property).1)
      (fun t => by simpa using (g2 t t.property).2.symm)
  have k5 : ∀ t : Ioo (0 : ℝ) 1, Γ (0, t) = g₀ t := k4
  have near :
    ∀ t : Ioo (0 : ℝ) 1,
      (t : ℝ) < δ ∨ 1 - (t : ℝ) < δ → g₀ t ∈ S (h a.e / 2) → Γ (1, t) ∈ S (h a.e / 2) :=
    fun t ht h1 =>
    by
    have c1 : Continuous fun s : unitInterval => Γ (s, t) := by fun_prop
    have c2 : ∀ s ∈ (univ : Set unitInterval), ∃ i, P a.e (Γ (s, t)) ∈ P i '' S (h i / 2) :=
      fun s _ => by rw [k3]; exact hs s s.property t t.property ht
    have c3 : Γ (0, t) ∈ S (h a.e / 2) := by rw [k5]; exact h1
    exact
      stay H (e := a.e) (α := fun s : unitInterval => Γ (s, t)) isPreconnected_univ
        c1.continuousOn (fun s _ => k2 _) c2 (mem_univ 0) c3 1 (mem_univ _)
  have near' :
    ∀ t : Ioo (0 : ℝ) 1,
      (t : ℝ) < δ ∨ 1 - (t : ℝ) < δ →
        a.T (g₀ t) ∈ S (h a.f / 2) → a.T (Γ (1, t)) ∈ S (h a.f / 2) :=
    fun t ht h1 =>
    by
    have c1 : Continuous fun s : unitInterval => Γ (s, t) := by fun_prop
    have c4 : ContinuousOn (fun s : unitInterval => a.T (Γ (s, t))) univ :=
      a.L.d.continuousOn.comp c1.continuousOn fun s _ => k2 _
    have c2 :
      ∀ s ∈ (univ : Set unitInterval), ∃ i, P a.f (a.T (Γ (s, t))) ∈ P i '' S (h i / 2) :=
      fun s _ => by rw [a.L.c _ (k2 _), k3]; exact hs s s.property t t.property ht
    have c3 : a.T (Γ (0, t)) ∈ S (h a.f / 2) := by rw [k5]; exact h1
    exact
      stay H (e := a.f) (α := fun s : unitInterval => a.T (Γ (s, t))) isPreconnected_univ c4
        (fun s _ => a.L.m (k2 _)) c2 (mem_univ 0) c3 1 (mem_univ _)
  classical
  let g : ℝ → ℂ := fun t => if ht : t ∈ Ioo (0 : ℝ) 1 then Γ (1, ⟨t, ht⟩) else 0
  have hg : ∀ t (ht : t ∈ Ioo (0 : ℝ) 1), g t = Γ (1, ⟨t, ht⟩) := fun t ht =>
    dite_eq_left ht
  refine
    ⟨g, ?_, fun t ht => ⟨by rw [hg t ht]; exact k2 _, by rw [hg t ht, k3]; simp⟩, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (Ioo (0 : ℝ) 1).domRestrict g = fun t => Γ (1, t) := by ext t; exact hg t t.property
    rw [this]; fun_prop
  · filter_upwards [g3.eventually_lt_const
        (show (0 : ℝ) < h a.e / 2 by linarith [H.pos a.e]), Ioo_mem_nhdsGT one_pos,
      Ioo_mem_nhdsGT hδ] with t h1 h2 h3
    rw [hg t h2]; exact near ⟨t, h2⟩ (.inl h3.2) ⟨(g2 t h2).1.1, h1⟩
  · filter_upwards [g4.eventually_lt_const
        (show (0 : ℝ) < h a.f / 2 by linarith [H.pos a.f]), Ioo_mem_nhdsLT one_pos,
      Ioo_mem_nhdsLT (show 1 - δ < 1 by linarith)] with t h1 h2 h3
    rw [hg t h2];
    exact
      near' ⟨t, h2⟩ (.inr (by change 1 - t < δ; linarith [h3.1]))
        ⟨(a.L.m (g2 t h2).1).1, h1⟩

/-- a path that joins `I` and `J` is not homotopic into the half strips of the ends -/
theorem not_triv (hC : ∀ e, Cusp.Cov (P e) (S (h e)) Y) (a : Arc P h) {G : ℝ × ℝ → ℂ}
    (hG : ContinuousOn G (Icc 0 1 ×ˢ Ioo 0 1)) (hGY : MapsTo G (Icc 0 1 ×ˢ Ioo 0 1) Y)
    {δ : ℝ} (hδ : 0 < δ)
    (hs :
      ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ t ∈ Ioo (0 : ℝ) 1, t < δ ∨ 1 - t < δ → ∃ i, G (s, t) ∈ P i '' S (h i / 2))
    (hJ : a.Joins fun t => G (0, t))
    (h1 : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ i, G (1, t) ∈ P i '' S (h i / 2)) : False :=
  by
  obtain ⟨g, g1, g2, g3, g4⟩ := hom_lift H hC a hG hGY hδ hs hJ
  obtain ⟨t₀, h2, h3⟩ :=
    (g3.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨t₁, h4, h5⟩ :=
    (g4.and (show ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsLT one_pos)).exists
  exact
    a.N _
      (stay H isPreconnected_Ioo g1 (fun t ht => (g2 t ht).1)
        (fun t ht => by rw [(g2 t ht).2]; exact h1 t ht) h3 h2 t₁ h5)
      h4

/-- properly homotopic paths join equivalent pairs -/
theorem eqv_of_hom (hC : ∀ e, Cusp.Cov (P e) (S (h e)) Y) (a b : Arc P h) {G : ℝ × ℝ → ℂ}
    (hG : ContinuousOn G (Icc 0 1 ×ˢ Ioo 0 1)) (hGY : MapsTo G (Icc 0 1 ×ˢ Ioo 0 1) Y)
    {δ : ℝ} (hδ : 0 < δ)
    (hs :
      ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ t ∈ Ioo (0 : ℝ) 1, t < δ ∨ 1 - t < δ → ∃ i, G (s, t) ∈ P i '' S (h i / 2))
    (hJ : a.Joins fun t => G (0, t)) (hJ' : b.Joins fun t => G (1, t)) : a.Eqv b :=
  by
  obtain ⟨g, g1, g2, g3, g4⟩ := hom_lift H hC a hG hGY hδ hs hJ
  obtain ⟨k, k1, k2, k3, k4⟩ := hJ'
  obtain ⟨t₀, ⟨h2, h2'⟩, h3⟩ :=
    ((g3.and
            (k3.eventually_lt_const (show (0 : ℝ) < h b.e / 2 by linarith [H.pos b.e]))).and
        (show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨t₁, ⟨h4, h4'⟩, h5⟩ :=
    ((g4.and
            (k4.eventually_lt_const (show (0 : ℝ) < h b.f / 2 by linarith [H.pos b.f]))).and
        (show ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsLT one_pos)).exists
  obtain ⟨V, V', L, hV⟩ :=
    (H.af a.e).exists_lift (H.af b.e) (g2 t₀ h3).1 (k2 t₀ h3).1
      (by rw [(g2 t₀ h3).2, (k2 t₀ h3).2])
  obtain ⟨he, n, hn⟩ :=
    H.triv L h2
      (by rw [hV]; exact ⟨(k2 t₀ h3).1.1, h2'⟩)
        -- the lifts differ by a translation
  have hk : ∀ t ∈ Ioo (0 : ℝ) 1, k t = V (g t) :=
    (H.af b.e).uniq isPreconnected_Ioo k1 (L.d.continuousOn.comp g1 fun t ht => (g2 t ht).1)
      (fun t ht => (k2 t ht).1)
      (fun t ht => by rw [(k2 t ht).2, L.c _ (g2 t ht).1, (g2 t ht).2]) h3 hV.symm
  have M := (a.L.symm.trans L).trans b.L
  obtain ⟨hf, m, hm⟩ :=
    H.triv M h4
      (by
        simp only [a.L.l _ (g2 t₁ h5).1]
        rw [← hk t₁ h5]; exact ⟨(b.L.m (k2 t₁ h5).1).1, h4'⟩)
  refine ⟨he, hf, n, m, fun z hz => ?_⟩
  have := hm _ (a.L.m hz)
  simp only [a.L.l z hz, hn z hz] at this
  exact this
end

end MLC.CanonProof
