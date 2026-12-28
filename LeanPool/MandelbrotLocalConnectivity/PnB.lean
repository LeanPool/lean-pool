/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PnA
public import LeanPool.MandelbrotLocalConnectivity.LcB
public import LeanPool.MandelbrotLocalConnectivity.NcF
public import LeanPool.MandelbrotLocalConnectivity.SdH

/-!
# The side class of a piece, upstairs and downstairs

`notes-review/AL-blueprint-A.md`, package B5. `φ : U' → U` is an immersion under which the flowers
correspond (`Tw.Imm`), `J e` its lift to the annular covers, with boundary values `B e` (`Tw.Bd`).
The marks upstairs are
the preimages of the marks downstairs.

* `off_mark`: a curve of the strip whose image lands at a point of a flower, but not at the cusp,
  does not end at a mark.
* `push`: **a piece `δ` in `U'` has a side class with full sides upstairs, and one downstairs,
  which is at least as wide, and `Θ ∘ φ ∘ δ` is a curve of the class of the latter one.**
* `wide_mem`: a nontrivial side class with full sides and width greater than 2, perhaps infinite,
  is in the finite family of `Sd.exists_flat`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real ENNReal

namespace MLC.Pn
open MLC.CanonProof MLC.Funnel MLC.CoverFacts MLC.Surf MLC.Sd MLC.Nc MLC.Tw

variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ} {U U' : Set ℂ} {C C' : ZMod p → Set ℂ}
  {Θ φ : ℂ → ℂ}

omit [NeZero q] in
/-- **A curve that does not land at the cusp ends on a side.** -/
theorem off_mark (M : Mrk K U C Θ) (hUb : Bornology.IsBounded U) {P : ℂ → ℂ} {h : ℝ}
    {j : ZMod p} (A : AC (C j) (U \ ⋃ i, C i) P h) {x : ℤ → ℝ} {pt : ℤ → Pt p q}
    (Si : Side r K a θ Θ P h j x pt) {κ : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ)
    (hκ : ContinuousOn κ (Ioo 0 τ)) (hm : MapsTo κ (Ioo 0 τ) (S h)) {y : ℝ}
    (hy : Tendsto κ (𝓝[>] 0) (𝓝 (y : ℂ))) {v : ℂ}
    (hv : Tendsto (fun t => P (κ t)) (𝓝[>] 0) (𝓝 v)) (hne : Θ v ≠ a j) :
    ∃ n, y ∈ Ioo (x n) (x (n + 1)) :=
  by
  obtain ⟨n, h1, h2⟩ := enum_side Si.mono Si.per y
  refine ⟨n, h1.lt_of_ne fun e => hne ?_, h2⟩
  obtain ⟨β, τ', b, b1, b2, b3, b4, b5, b6⟩ := Si.mark n
  have h3 : 0 < min τ τ' := lt_min hτ b1
  have s1 : Ioo 0 (min τ τ') ⊆ Ioo 0 τ := Ioo_subset_Ioo_right (min_le_left _ _)
  have s2 : Ioo 0 (min τ τ') ⊆ Ioo 0 τ' := Ioo_subset_Ioo_right (min_le_right _ _)
  rw [← b6,
    Sd.koebe A
      (M.holes.open'.sdiff
        (isClosed_iUnion_of_finite fun i => (M.holes.compact i).isClosed))
      (hUb.subset sdiff_subset) h3 (hκ.mono s1) (b2.mono s2) (hm.mono_left s1)
      (b3.mono_left s2) hy (e ▸ b4) hv b5]

lemma hol_int {J : ℂ → ℂ} {m h : ℝ} (H : Hol J m h) (n : ℤ) :
    ∀ z ∈ S m, J (z + n) = J z + n := fun z hz =>
  by
  have h1 :=
    Pw.per_int (f := fun z => J z - z) (fun z hz => by rw [H.period z hz]; ring) n z hz
  linear_combination h1

/-- the marks upstairs -/
noncomputable def mk' (x : ZMod p → ℤ → ℝ) (B : ZMod p → ℝ ≃o ℝ) : ZMod p → ℤ → ℝ :=
  fun e n => (B e).symm (x e n)

/-- a curve `δ : [0, 1] → ℂ` crosses the side class `b` -/
def Crs {P : ZMod p → ℂ → ℂ} {h : ZMod p → ℝ} {x : ZMod p → ℤ → ℝ} (b : SC P h x)
    (δ : ℝ → ℂ) : Prop :=
  ∃ (κ : ℝ → ℂ) (s t : ℝ),
    ContinuousOn κ (Ioo 0 1) ∧
      MapsTo κ (Ioo 0 1) (S (h b.e)) ∧
        (∀ y ∈ Ioo (0 : ℝ) 1, P b.e (κ y) = δ y) ∧
          s ∈ sd x b.e b.k ∧
            t ∈ sd x b.f b.k' ∧
              Tendsto κ (𝓝[>] 0) (𝓝 (s : ℂ)) ∧
                Tendsto (fun y => b.T (κ y)) (𝓝[<] 1) (𝓝 (t : ℂ))

section
variable {P P' : ZMod p → ℂ → ℂ} {h h' : ZMod p → ℝ} {x : ZMod p → ℤ → ℝ}
  {pt : ZMod p → ℤ → Pt p q} {R : ZMod p → ℂ → FL p q} {g : ZMod p → ℤ → FL p q}

theorem push (N : Nest c r p q K a θ Z) (M : Mrk K U C Θ) (hUb : Bornology.IsBounded U)
    (hUb' : Bornology.IsBounded U') (I : Imm U' C' U C φ)
    (A : ∀ e, AC (C e) (U \ ⋃ i, C i) (P e) (h e))
    (A' : ∀ e, AC (C' e) (U' \ ⋃ i, C' i) (P' e) (h' e)) (X : Marks q x)
    (Si : ∀ e, Side r K a θ Θ (P e) (h e) e (x e) (pt e)) (Wo : Words r θ Θ P h x R g)
    {J : ZMod p → ℂ → ℂ} {B : ZMod p → ℝ ≃o ℝ} (hB : ∀ e, Bd (J e) (h' e) (h e) (B e))
    (hJ : ∀ e, ∀ z ∈ S (h' e), P e (J e z) = φ (P' e z)) {i i' : ZMod p} {δ : ℝ → ℂ}
    (d1 : ContinuousOn δ (Icc 0 1)) (d2 : MapsTo δ (Ioo 0 1) (U' \ ⋃ i, C' i))
    (d3 : δ 0 ∈ C' i) (d4 : δ 1 ∈ C' i') (d5 : Θ (φ (δ 0)) ≠ a i)
    (d6 : Θ (φ (δ 1)) ≠ a i') :
    ∃ (b' : SC P' h' (mk' x B)) (b : SC P h x),
      b'.Full ∧
        b.Full ∧
          b'.e = i ∧
            b'.w ≤ b.w ∧
              (b'.Trv q → b.Trv q) ∧
                Crs b' δ ∧
                  Crs b (fun y => φ (δ y)) ∧
                    InC r K a θ (fun y => Θ (φ (δ y))) (b.cl pt R g) :=
  by
  have hsub : ∀ e, C' e ⊆ U' := fun e z hz => by rw [← I.pre e] at hz; exact hz.1
  have hd : ∀ e, Disjoint (C' e) (U' \ ⋃ i, C' i) := fun e =>
    disjoint_left.2 fun z hz h => h.2 (mem_iUnion.2 ⟨e, hz⟩)
  obtain ⟨T, T', L, κ, s, t, k1, k2, k3, k4, k5⟩ :=
    piece (A' i) (A' i') (hd i) (hd i') (hUb'.subset sdiff_subset) d1 d2 d3 d4
  obtain ⟨T₀, T₀', L₀, hT₀⟩ :=
    I.exists_change (A' i) (A' i') (A i) (A i') (hB i) (hJ i) (hB i') (hJ i') L
  have hUo' : ∀ y ∈ Icc (0 : ℝ) 1, δ y ∈ U' := fun y hy =>
    by
    rcases hy.1.eq_or_lt with rfl | h1
    · exact hsub _ d3
    rcases hy.2.eq_or_lt with rfl | h2
    · exact hsub _ d4
    · exact (d2 ⟨h1, h2⟩).1
  have hφδ : ContinuousOn (fun y => φ (δ y)) (Icc 0 1) := I.holo.continuousOn.comp d1 hUo'
  have l0 : Tendsto (fun y => φ (δ y)) (𝓝[>] 0) (𝓝 (φ (δ 0))) :=
    (hφδ 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left
      (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Icc_self))
  have l1 : Tendsto (fun y => φ (δ y)) (𝓝[<] 1) (𝓝 (φ (δ 1))) :=
    (hφδ 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT one_pos) Ioo_subset_Icc_self))
        -- the curve downstairs
  have ev0 : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have ev1 : ∀ᶠ y in 𝓝[<] (1 : ℝ), y ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have m1 : ContinuousOn (fun y => J i (κ y)) (Ioo 0 1) :=
    (hB i).hol.diff.continuousOn.comp k1 k2
  have m2 : MapsTo (fun y => J i (κ y)) (Ioo 0 1) (S (h i)) := fun y hy =>
    (hB i).hol.maps _ (k2 hy)
  have m3 : ∀ y ∈ Ioo (0 : ℝ) 1, P i (J i (κ y)) = φ (δ y) := fun y hy => by
    rw [hJ i _ (k2 hy), k3 y hy]
  have m4 : Tendsto (fun y => J i (κ y)) (𝓝[>] 0) (𝓝 (B i s : ℂ)) :=
    ((hB i).lim s).comp (tendsto_nhdsWithin_iff.2 ⟨k4, ev0.mono fun y hy => k2 hy⟩)
  have m5 : Tendsto (fun y => T₀ (J i (κ y))) (𝓝[<] 1) (𝓝 (B i' t : ℂ)) :=
    (((hB i').lim t).comp
          (tendsto_nhdsWithin_iff.2 ⟨k5, ev1.mono fun y hy => L.m (k2 hy)⟩)).congr'
      (ev1.mono fun y hy => hT₀ _ (k2 hy))
  have m6 : ∀ y ∈ Ioo (0 : ℝ) 1, P i' (T₀ (J i (κ y))) = φ (δ y) := fun y hy => by
    rw [L₀.c _ (m2 hy), m3 y hy]
  obtain ⟨n, hn⟩ :=
    off_mark M hUb (A i) (Si i) one_pos m1 m2 m4
      (l0.congr' (ev0.mono fun y hy => (m3 y hy).symm)) d5
  obtain ⟨n', hn'⟩ :=
    off_mark M hUb (A i') (Si i') (κ := fun y => T₀ (J i (κ (1 - y)))) one_pos
      ((L₀.d.continuousOn.comp m1 m2).comp (by fun_prop) fun y hy => flip_mem hy)
      (fun y hy => L₀.m (m2 (flip_mem hy))) (m5.comp flip_lt)
      ((l1.comp flip_lt).congr' (ev0.mono fun y hy => (m6 _ (flip_mem hy)).symm)) d6
  have X' : Marks q (mk' x B) := X.pull B fun e => (hB e).per
  have key : ∀ e n {s : ℝ}, B e s ∈ Ioo (x e n) (x e (n + 1)) → s ∈ sd (mk' x B) e n :=
    fun e n s hs => ⟨((B e).symm_apply_lt).2 hs.1, ((B e).lt_symm_apply).2 hs.2⟩
  have hw :=
    side_le QuadMap.quadMap (A' i).h_pos (A' i').h_pos (A i).h_pos (A i').h_pos L L₀ (hB i)
      (hB i') hT₀ (X.mono i (lt_add_one n)) (X.mono i' (lt_add_one n'))
  have ht : (SC.full X' L n n').Trv q → (SC.full X L₀ n n').Trv q :=
    by
    rintro ⟨h1, n₀, h2, h3⟩
    change i = i' at h1
    subst h1
    refine
      ⟨rfl, n₀,
        (A i).uniq (convex_S _).isPreconnected L₀.d.continuousOn (by fun_prop) L₀.m
          (fun z hz => ?_) (m2 (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)) ?_,
        h3⟩
    · change P i (T₀ z) = _
      rw [L₀.c z hz, per_int' (A i) hz n₀]
    · have hz := k2 (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
      have h4 : T (κ (1 / 2)) = κ (1 / 2) + n₀ := h2 _ hz
      change T₀ (J i (κ (1 / 2))) = J i (κ (1 / 2)) + n₀
      rw [← hT₀ _ hz, h4, hol_int (hB i).hol n₀ _ hz]
  refine
    ⟨SC.full X' L n n', SC.full X L₀ n n', SC.full_full X' L n n', SC.full_full X L₀ n n',
      rfl, hw, ht, ⟨κ, s, t, k1, k2, k3, key _ _ hn, key _ _ hn', k4, k5⟩,
      ⟨_, _, _, m1, m2, m3, hn, hn', m4, m5⟩, ?_⟩
  obtain ⟨γ, g1, g2, g3, g4⟩ :=
    Wo.inC_of N M A Si (SC.full X L₀ n n') (κ := fun y => J i (κ y)) m1 m2 hn m4 hn' m5
      (l0.congr' (ev0.mono fun y hy => (m3 y hy).symm))
      (l1.congr' (ev1.mono fun y hy => (m3 y hy).symm)) d5 d6
  refine g1.congr fun y hy => ?_
  rcases hy.1.eq_or_lt with rfl | h1
  · exact g2.symm
  rcases hy.2.eq_or_lt with rfl | h2
  · exact g3.symm
  · rw [g4 y ⟨h1, h2⟩]; exact congrArg Θ (m3 y ⟨h1, h2⟩).symm

omit [NeZero q] in
/-- **Wide classes are in the family.** -/
theorem wide_mem (H : Holes U C)
    (hA : ∀ i, Height.AnnularCover U (⋃ i, C i) (C i) (h i) (P i)) (X : Marks q x)
    {b : SC P h x} (hf : b.Full) (hb : ¬b.Trv q) (hw : 2 < b.w) :
    ∃ b₁ : SC P h x, b₁.Big q ∧ b₁.Rel q b :=
  by
  have hh : ∀ e, 0 < h e := fun e => (hA e).pos
  by_cases ht : b.w = ⊤
  · have hR := extRiemann riemannMapping
    obtain ⟨h₀, P₀, O⟩ := outerCoverExists Uz.planeUnif riemannMapping U p C H
    have Sy := sys H hR hA O
    obtain ⟨h1, n, h2, h3⟩ :=
      Lc.top_hop Sy QuadMap.quadMap (allx_marks X) (b :=
        ⟨some b.e, some b.f, b.T, b.T', b.L, b.k, b.k', b.s, b.t, b.u, b.v, b.hst, b.huv,
          b.hI, b.hJ⟩)
        hf ht
    have h1 : b.e = b.f := Option.some_injective _ h1
    dsimp only at h2 h3
    have L : Lift (P b.e) (P b.e) (h b.e) (h b.e) id id :=
      ⟨differentiableOn_id, mapsTo_id _, differentiableOn_id, mapsTo_id _, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl⟩
    rcases h3 with h3 | h3 | h3
    · exact absurd ⟨h1, n, h2, h3⟩ hb
    · obtain ⟨b₁, c1, c2, c3, c4, c5, c6⟩ := hop_big hh X b.e b.k
      refine
        ⟨b₁, c1, id, id, by rw [c2]; exact L,
          .inl
            ⟨c2, c3.trans h1, 0, n, fun z hz => ⟨by simp, ?_⟩, by rw [c5]; ring, by
              rw [c6, h3]; ring⟩⟩
      rw [c4]; exact h2 z (c2 ▸ hz)
    · obtain ⟨b₁, c1, c2, c3, c4, c5, c6⟩ := hop_big hh X b.e (b.k - 1)
      refine
        ⟨b₁, c1, id, id, by rw [c2]; exact L,
          .inr
            ⟨c2.trans h1, c3, 0, n, fun z hz => ⟨by rw [c4]; simp, h2 z (c2 ▸ hz)⟩, by
              rw [c6]; ring, by rw [c5, h3]; ring⟩⟩
  · obtain ⟨e, f, T, T', L, k, k', s, t, u, v, h1, h2, h3, h4⟩ := b
    change s = x e k ∧ t = x e (k + 1) ∧ u = x f k' ∧ v = x f (k' + 1) at hf
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
    have h5 := full_big hh X L hb hw ht
    have L' : Lift (P e) (P e) (h e) (h e) id id :=
      ⟨differentiableOn_id, mapsTo_id _, differentiableOn_id, mapsTo_id _, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl⟩
    exact
      ⟨_, h5, id, id, L',
        .inl
          ⟨rfl, rfl, 0, 0, fun z hz => ⟨by simp, by simp [SC.full]⟩, by simp [SC.full], by
            simp [SC.full]⟩⟩
end

end MLC.Pn
