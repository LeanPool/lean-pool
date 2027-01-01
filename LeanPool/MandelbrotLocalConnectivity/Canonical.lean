/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CanonL
public import LeanPool.MandelbrotLocalConnectivity.CanonK

/-!
# The canonical weighted arc diagram

`Surf.CanonicalDiagram`, `Surf.CanonicalQuads` ([Jas26a, 2.3]; [KL26, Theorem 3.9; KKL26, Theorem
A.3]) as theorems, with the constant 53. The proof is in `CanonA` … `CanonL`; it uses no preprint.

* `canonicalQuads`: `Surf.CanonicalQuads 53`, and `canonicalDiagram`: `Surf.CanonicalDiagram 53`.
* `canonicalComplete`: one diagram with its quadrilaterals, positive weights, nontrivial leaves
  (`AlignM.Essential`), such that every pair of ideal intervals of width greater than 2 is listed.

Hypotheses, all ACCEPTED: `Ident.RiemannMapping`, `CoverFacts.PlaneUnif`, `QuadMap` (`CanonD`),
`CoreArea`; for `canonicalComplete` also `ArcCount`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.CanonProof
open MLC.Funnel MLC.Surf

/-! ## The hypotheses -/

/--
PROVED (`CoreA.coreArea`; Gauss-Bonnet theorem for the compact convex core): the core of a disk
with `p` holes, the complement of the half annuli that the closed geodesics around the ends cut
off, has
hyperbolic area `-2π χ = 2π(p-1)`. Only `≤` is used. The metric `Cusp.lam` has curvature `-1`
(`lam_ball` in `CanonL`).
-/
def CoreArea : Prop :=
  ∀ (U : Set ℂ) (p : ℕ) [NeZero p] (K : ZMod p → Set ℂ) (h : ZMod p → ℝ)
    (P : ZMod p → ℂ → ℂ) (h₀ : ℝ) (P₀ : ℂ → ℂ),
    Holes U K →
      (∀ i, Height.AnnularCover U (⋃ i, K i) (K i) (h i) (P i)) →
        OuterCover U (⋃ i, K i) h₀ P₀ →
          ∫⁻ z in (U \ ⋃ i, K i) \ ((⋃ i, P i '' S (h i / 2)) ∪ P₀ '' S (h₀ / 2)),
              ENNReal.ofReal (Cusp.lam (U \ ⋃ i, K i) z ^ 2) ≤
            ENNReal.ofReal (2 * π * (p - 1))

/--
PROVED (`ArcFrom.arcCount`) [Kahn, Lyubich, Ann. of Math. 169 (2009), Lemma 2.6]: disjoint,
nontrivial, pairwise not properly homotopic proper arcs in a surface `S` of finite type with `χ(S)
< 0` number at most
`-3χ(S)`. Here `S` is a disk without `p ≥ 2` disjoint full continua, `-3χ(S) = 3(p - 1)`, and the
arcs go from `𝒦` to `𝒦`. Homotopies are proper, uniform at the ends (`AlignM.OHomV`); an arc is
trivial if it can be pushed into every neighborhood of `𝒦` (`AlignM.OTriv`). Purely topological.
-/
def ArcCount : Prop :=
  ∀ (U : Set ℂ) (p : ℕ) [NeZero p] (K : ZMod p → Set ℂ),
    Holes U K →
      ∀ (n : ℕ) (γ : Fin n → ℝ → ℂ),
        (∀ k, AlignM.OPath (⋃ i, K i) (γ k)) →
          (∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, γ k t ∈ U) →
            (∀ k, InjOn (γ k) (Ioo 0 1)) →
              (∀ k l, k ≠ l → Disjoint (γ k '' Ioo 0 1) (γ l '' Ioo 0 1)) →
                (∀ k, ¬AlignM.OTriv U (⋃ i, K i) (γ k)) →
                  (∀ k l,
                      k ≠ l →
                        ¬AlignM.OHomV U (⋃ i, K i) (γ k) (γ l) ∧
                          ¬AlignM.OHomV U (⋃ i, K i) (γ k) fun t => γ l (1 - t)) →
                    n + 3 ≤ 3 * p

section
variable {U : Set ℂ} {p : ℕ} [NeZero p] {K : ZMod p → Set ℂ} {h : ZMod p → ℝ}
  {P : ZMod p → ℂ → ℂ} {h₀ : ℝ} {P₀ : ℂ → ℂ}

/-- the leaves of a constructed diagram are not trivial -/
theorem Listed.essential (H : Holes U K) (hR : Annul.ExtRiemann)
    (hA : ∀ i, Height.AnnularCover U (⋃ i, K i) (K i) (h i) (P i))
    (hO : OuterCover U (⋃ i, K i) h₀ P₀) {lw : ZMod p → ℝ} {C : ℝ} {D : Canon U K lw C}
    {E : D.Quads h P} (L : Listed E) (hX : ∀ a, 0 < D.XH a) : AlignM.Essential D := fun i =>
  by
  refine ⟨hX i, ?_⟩
  obtain ⟨b, b1, b2, -, -, b5⟩ := L (i, true)
  have hx : D.XH i / 2 ∈ Ioo 0 (D.XH i) := ⟨by linarith [hX i], by linarith [hX i]⟩
  have hx' : D.XH i / 2 ∈ Ioo (-1) (D.XH i + 1) := ⟨by linarith [hX i], by linarith [hX i]⟩
  have hB : ∀ y ∈ Ioo (0 : ℝ) 1, (((D.XH i / 2 : ℝ) : ℂ) + y * I) ∈ Bx (D.XH i) :=
    fun y hy => bx_pt hx hy
  have hm :
    ∀ y ∈ Ioo (0 : ℝ) 1,
      E.Φ (i, true) (((D.XH i / 2 : ℝ) : ℂ) + y * I) ∈ S (h (D.src (i, true))) :=
    fun y hy => (E.bij (i, true)).mapsTo (Bx_sub_Qd _ (hB y hy))
  refine
    joins_not_triv H hR hA hO (a := up P₀ h₀ b)
      ⟨fun y => E.Φ (i, true) (((D.XH i / 2 : ℝ) : ℂ) + y * I),
        (E.hol (i, true)).continuousOn.comp (by fun_prop) fun y hy => Bx_sub_Qd _ (hB y hy),
        fun y hy => ⟨?_, ?_⟩, E.leaf_start (i, true) _ hx', ?_⟩
  · change _ ∈ S (h b.e); rw [b1]; exact hm y hy
  · change P b.e _ = _; rw [b1]; exact E.base i _ (hB y hy)
  · refine ((E.leaf_start (D.bar (i, true)) _ hx').comp one_sub_lt).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy
    change _ = (b.T _).im
    rw [← b5 _ (hm y hy)]
    refine congrArg Complex.im ?_
    change _ = E.Φ (D.bar (i, true)) (rot (D.XH i) (E.Ψ (i, true) (E.Φ (i, true) _)))
    rw [E.Ψ_Φ (i, true) (Bx_sub_Qd _ (hB y hy))]
    refine congrArg _ ?_
    simp only [rot]; push_cast; ring

open scoped Classical in
/--
the family of the good arcs, normalized so that an arc with an end at the boundary of `U` ends there
-/
theorem exists_fam (hC : CoreArea) (H : Holes U K)
    (hA : ∀ i, Height.AnnularCover U (⋃ i, K i) (K i) (h i) (P i))
    (hO : OuterCover U (⋃ i, K i) h₀ P₀)
    (Sy : Sys (U \ ⋃ i, K i) (allF U K) (allP P P₀) (allh h h₀)) :
    ∃ (m : ℕ) (A : Fin m → Arc (allP P P₀) (allh h h₀)) (E : Option (ZMod p) → ℝ),
      Fam Sy A E ∧
        (∀ b : Arc (allP P P₀) (allh h h₀), b.Good → ∃ k, b.Rel Sy.pos (A k)) ∧
          ∑ e, E e + 4 * m +
              2 * ∑ k ∈ Finset.univ.filter (fun k : Fin m => 3 * p ≤ k.val), (A k).ell ≤
            53 * p :=
  by
  have hB :
    ∫⁻ z in core (U \ ⋃ i, K i) (allP P P₀) (allh h h₀),
        ENNReal.ofReal (Cusp.lam (U \ ⋃ i, K i) z ^ 2) ≤
      ENNReal.ofReal (2 * π * (p - 1)) :=
    by
    have := hC U p K h P h₀ P₀ H hA hO
    rw [union_comm] at this
    rw [core, iUnion_option]; exact this
  obtain ⟨m, A, E, h1, h2, h3, h4, h5⟩ := select Sy H.isOpen H.two_le hB
  let A' : Fin m → Arc (allP P P₀) (allh h h₀) := fun k =>
    if (A k).e = none then (A k).rev Sy.pos else A k
  have hr : ∀ k, (A k).Rel Sy.pos (A' k) := fun k =>
    by
    simp only [A']; split_ifs
    · exact .inr (Arc.Eqv.refl _)
    · exact .inl (Arc.Eqv.refl _)
  have hl : ∀ k, (A' k).ell = (A k).ell := fun k =>
    by
    simp only [A']; split_ifs
    · exact Arc.ell_rev Sy _
    · rfl
  refine
    ⟨m, A', E,
      ⟨fun i j hij h => h1 i j hij ((hr i).trans (h.trans (hr j).symm)), fun k => ?_, h3,
        fun e => ?_⟩,
      fun b hb => ?_, by simpa only [hl] using h5⟩
  · simp only [A']; split_ifs with he
    · intro _; exact he
    · intro h; exact absurd h he
  · refine (h4 e).trans (le_of_eq ?_)
    congr 1
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool, hl]
    have q1 : (ori Sy.pos A (k, true)).e = (A k).e := rfl
    have q2 : (ori Sy.pos A (k, false)).e = (A k).f := rfl
    simp only [q1, q2, A']
    by_cases he : (A k).e = none
    · have r1 : ((A k).rev Sy.pos).e = (A k).f := rfl
      have r2 : ((A k).rev Sy.pos).f = (A k).e := rfl
      simp only [ite_eq_left he, r1, r2]
      split_ifs <;> ring
    · simp only [ite_eq_right he]
      split_ifs <;> ring
  · obtain ⟨k, hk⟩ := h2 b hb
    exact ⟨k, hk.trans (hr k)⟩

/-- the family satisfies the hypotheses of `ArcCount` -/
theorem count (hT : ArcCount) (H : Holes U K) (hR : Annul.ExtRiemann)
    (hA : ∀ i, Height.AnnularCover U (⋃ i, K i) (K i) (h i) (P i))
    (hO : OuterCover U (⋃ i, K i) h₀ P₀)
    (Sy : Sys (U \ ⋃ i, K i) (allF U K) (allP P P₀) (allh h h₀)) {m : ℕ}
    {A : Fin m → Arc (allP P P₀) (allh h h₀)} (hne : ∀ i j, i ≠ j → ¬(A i).Rel Sy.pos (A j))
    (R : ∀ k, Rec (A k)) (s : Finset (Fin m))
    (hs : ∀ k ∈ s, 2 < (R k).W ∧ (A k).e ≠ none ∧ (A k).f ≠ none) : s.card ≤ 3 * p :=
  by
  let k : Fin s.card → Fin m := fun a => (s.equivFin.symm a : Fin m)
  have hk : Injective k := Subtype.val_injective.comp s.equivFin.symm.injective
  have hk' := fun a => hs (k a) (s.equivFin.symm a).property
  have Q := middle_rects Sy A R (k := k) hne hk fun a => (hk' a).1
  let x : Fin s.card → ℝ := fun a => ((R (k a)).W - 2) / 2
  have hx : ∀ a, x a ∈ Ioo 0 ((R (k a)).W - 2) := fun a =>
    ⟨by simp only [x]; linarith [(hk' a).1], by simp only [x]; linarith [(hk' a).1]⟩
  let γ : Fin s.card → ℝ → ℂ := fun a y =>
    allP P P₀ (A (k a)).e ((R (k a)).Φ ((x a + y * I : ℂ) + 1))
  have j : ∀ a, (A (k a)).Joins (γ a) := fun a => mid_joins Sy A R (hx a)
  have hp : ∀ a, _ := fun a => joins_opath H hR hA hO (j a) (hk' a).2.1 (hk' a).2.2
  have :=
    hT U p K H _ γ (fun a => (hp a).1) (fun a => (hp a).2) (fun a y hy y' hy' e => ?_)
      (fun a b hab => ?_) (fun a => joins_not_triv H hR hA hO (j a)) fun a b hab =>
      ⟨fun e => ?_, fun e => ?_⟩
  · omega
  · have := congrArg Complex.im (Q.inj a (bx_pt (hx a) hy) (bx_pt (hx a) hy') e)
    simpa using this
  · refine (Q.disj a b hab).mono ?_ ?_ <;> rintro _ ⟨y, hy, rfl⟩
    exacts [⟨_, bx_pt (hx a) hy, rfl⟩, ⟨_, bx_pt (hx b) hy, rfl⟩]
  · exact hne _ _ (fun h => hab (hk h)) (.inl (joins_eqv H hR hA hO (j a) (j b) e))
  · exact hne _ _ (fun h => hab (hk h)) (.inr (joins_eqv H hR hA hO (j a) ((j b).rev Sy) e))
end

/-! ## The theorems -/

/--
**The canonical weighted arc diagram, complete.** One diagram with the quadrilaterals `E`; the
weights are positive; the leaves are not trivial; every arc comes from a pair of ideal intervals
`I ≠ J`,
with weight `W(I, J) - 2`; and every pair over the ends `K i`, `K j` of width greater than 2 is
listed, once.
-/
def CanonicalComplete (C : ℝ) : Prop :=
  ∀ (U : Set ℂ) (p : ℕ) [NeZero p] (K : ZMod p → Set ℂ) (h : ZMod p → ℝ)
    (P : ZMod p → ℂ → ℂ),
    2 ≤ p →
      (∃ ψ a, Unif ψ U a) →
        (∀ i, IsCompact (K i)) →
          (∀ i, IsConnected (K i)) →
            (∀ i, (K i).Nontrivial) →
              (∀ i, IsPreconnected (K i)ᶜ) →
                (∀ i, K i ⊆ U) →
                  (∀ i j, i ≠ j → Disjoint (K i) (K j)) →
                    (∀ i, Height.AnnularCover U (⋃ i, K i) (K i) (h i) (P i)) →
                      ∃ (D : Canon U K (fun i => 1 / h i) C) (E : D.Quads h P),
                        (∀ a, 0 < D.XH a) ∧ AlignM.Essential D ∧ Listed E ∧ Complete E

theorem canonicalComplete (hRM : Ident.RiemannMapping) (hQ : QuadMap)
    (hU : CoverFacts.PlaneUnif) (hC : CoreArea) (hT : ArcCount) : CanonicalComplete 53 := by
  classical
  intro U p _ K h P h1 h2 h3 h4 h5 h6 h7 h8 hA
  have H : Holes U K := ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hR := extRiemann hRM
  obtain ⟨h₀, P₀, O⟩ := outerCoverExists hU hRM U p K H
  have Sy := sys H hR hA O
  obtain ⟨m, A, E, G, g1, g2⟩ := exists_fam hC H hA O Sy
  have R : ∀ k, Rec (A k) := fun k => (exists_rec Sy hQ (A k)).some
  have h0 : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin m => 3 * p ≤ k.val), (A k).ell :=
    Finset.sum_nonneg fun k _ => (Arc.ell_pos Sy _).le
  obtain ⟨D, Q, d1, d2, d3⟩ :=
    build (C := 53) hQ Sy G R Finset.univ
      (count hT H hR hA O Sy G.neq R _ fun k hk => (Finset.mem_filter.1 hk).2)
      (by rw [Finset.filter_false_of_mem (by simp), Finset.sum_empty]; linarith)
  refine ⟨D, Q, d1, d2.essential H hR hA O d1, d2, fun b hb => d3 b ?_ hb⟩
  obtain ⟨R'⟩ := exists_rec Sy hQ (up P₀ h₀ b)
  obtain ⟨k, hk⟩ := g1 _ (R'.good (Sy.pos _) (by rw [← R'.wid]; exact hb.le))
  exact ⟨k, Finset.mem_univ _, hk⟩

end MLC.CanonProof
