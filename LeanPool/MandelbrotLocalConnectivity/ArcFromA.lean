/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ArcCntB
public import LeanPool.MandelbrotLocalConnectivity.PunctB
public import LeanPool.MandelbrotLocalConnectivity.Canonical
public import LeanPool.MandelbrotLocalConnectivity.CoverF

/-!
# `CanonProof.ArcCount` from `ArcCnt.ArcBound` and `ArcCnt.PunctRank`

Both `ArcCount` and `ArcBound` quote [Kahn, Lyubich, Ann. of Math. 169 (2009), Lemma 2.6]. Here
the first is derived from the second. The surface is `T = U \ ⋃ K i`; the simultaneous collapse of
the
continua `K i` to points (`Pseudo.Fam.homeo`) shows that it is homeomorphic to `U` without `p`
points, so its fundamental group is free of rank `p` by `PunctRank`. A proper homotopy in `T` of a
path
from `⋃ K i` to `⋃ K i` stays near `⋃ K i` at both ends (`ends`), so the two notions of homotopy
and of trivial paths agree.
-/

@[expose] public section

open Set Filter Topology Function
open scoped unitInterval Manifold ContDiff

noncomputable section
namespace MLC.ArcFrom
open MLC.SCov MLC.ArcCnt MLC.AlignM

/-! ## 1. The ends of a proper homotopy -/

section
variable {U F : Set ℂ}

/-- a compact neighborhood of `F` -/
lemma exists_nhd (hF : IsCompact F) {O : Set ℂ} (hO : IsOpen O) (h : F ⊆ O) :
    ∃ N, IsCompact N ∧ F ⊆ interior N ∧ N ⊆ O :=
  by
  obtain ⟨N, h1, h2, h3⟩ := exists_compact_between hF hO h
  exact ⟨N, h1, h2, h3⟩

lemma frontier_compact {N : Set ℂ} (hN : IsCompact N) (h1 : F ⊆ interior N) (h2 : N ⊆ U) :
    IsCompact ((Subtype.val : ↥(U \ F) → ℂ) ⁻¹' frontier N) :=
  by
  rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2]
  · exact hN.of_isClosed_subset isClosed_frontier hN.isClosed.frontier_subset
  · exact fun x hx => ⟨h2 (hN.isClosed.frontier_subset hx), fun h => hx.2 (h1 h)⟩

/-- the paths end at `F` -/
def At (F : Set ℂ) (g : Ioo (0 : ℝ) 1 → ℂ) : Prop :=
  ∀ O, IsOpen O → F ⊆ O → ∃ δ > 0, ∀ t : Ioo (0 : ℝ) 1, (t : ℝ) < δ → g t ∈ O

/--
**A connected family of proper paths in `U \ F` that starts at `F` for one parameter starts at `F`
uniformly.**
-/
lemma ends (hF : IsCompact F) (hU : IsOpen U) (hFU : F ⊆ U)
    {H : I × Ioo (0 : ℝ) 1 → ↥(U \ F)} (hH : IsProperMap H) (a : I)
    (h0 : At F fun t => H (a, t)) {O : Set ℂ} (hO : IsOpen O) (hFO : F ⊆ O) :
    ∃ δ > 0, ∀ b (t : Ioo (0 : ℝ) 1), (t : ℝ) < δ → (H (b, t) : ℂ) ∈ O :=
  by
  obtain ⟨N, hN, hFN, hNO⟩ := exists_nhd hF (hO.inter hU) (subset_inter hFO hFU)
  have h3 := frontier_compact hN hFN (hNO.trans inter_subset_right)
  have h4 : IsCompact (Prod.snd '' (H ⁻¹' (Subtype.val ⁻¹' frontier N))) :=
    (hH.isCompact_preimage h3).image continuous_snd
  have h5 : ∃ δ > 0, ∀ t : Ioo (0 : ℝ) 1, (t : ℝ) < δ → ∀ b, (H (b, t) : ℂ) ∉ frontier N :=
    by
    rcases (Prod.snd '' (H ⁻¹' (Subtype.val ⁻¹' frontier N))).eq_empty_or_nonempty with h |
      h
    · exact
        ⟨1, one_pos, fun t _ b hb =>
          (h ▸ (⟨(b, t), hb, rfl⟩ : t ∈ Prod.snd '' (H ⁻¹' (Subtype.val ⁻¹' frontier N))) :
            t ∈ (∅ : Set _))⟩
    · obtain ⟨t₀, -, ht₀⟩ := h4.exists_isMinOn h continuous_subtypeVal.continuousOn
      exact ⟨t₀, t₀.property.1, fun t ht b hb => absurd (ht₀ ⟨(b, t), hb, rfl⟩) (not_le.2 ht)⟩
  obtain ⟨δ, hδ, h6⟩ := h5
  refine ⟨δ, hδ, fun b t ht => (hNO ?_).1⟩
  obtain ⟨δ', hδ', h7⟩ := h0 _ isOpen_interior hFN
  let P : Set (Ioo (0 : ℝ) 1) := {t | (t : ℝ) < δ}
  have hP : IsPreconnected P :=
    by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    have : Subtype.val '' P = Ioo 0 (min 1 δ) :=
      by
      ext x; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x.property.1, lt_min x.property.2 hx⟩
      · exact fun hx =>
          ⟨⟨x, hx.1, hx.2.trans_le (min_le_left _ _)⟩, hx.2.trans_le (min_le_right _ _),
            rfl⟩
    rw [this]; exact isPreconnected_Ioo
  have h8 : IsPreconnected ((fun z => (H z : ℂ)) '' (univ ×ˢ P)) :=
    (isPreconnected_univ.prod hP).image _
      (continuous_subtypeVal.comp hH.continuous).continuousOn
  by_contra hb
  let u : Ioo (0 : ℝ) 1 :=
    ⟨min t (δ' / 2), lt_min t.property.1 (by positivity), (min_le_left _ _).trans_lt t.property.2⟩
  obtain ⟨x, ⟨⟨b', t'⟩, ⟨-, h9⟩, rfl⟩, h10⟩ :=
    meet (s := N) h8
      ⟨_, ⟨(a, u), ⟨trivial, (min_le_left _ _).trans_lt ht⟩, rfl⟩,
        interior_subset (h7 u ((min_le_right _ _).trans_lt (by linarith)))⟩
      ⟨_, ⟨(b, t), ⟨trivial, ht⟩, rfl⟩, hb⟩
  exact h6 t' h9 b' h10

lemma ends' (hF : IsCompact F) (hU : IsOpen U) (hFU : F ⊆ U)
    {H : I × Ioo (0 : ℝ) 1 → ↥(U \ F)} (hH : IsProperMap H) (a : I)
    (h0 : At F fun t => H (a, rev t)) {O : Set ℂ} (hO : IsOpen O) (hFO : F ⊆ O) :
    ∃ δ > 0, ∀ b (t : Ioo (0 : ℝ) 1), 1 - (t : ℝ) < δ → (H (b, t) : ℂ) ∈ O :=
  by
  have h1 : IsProperMap (H ∘ Prod.map id rev) :=
    hH.comp ((Homeomorph.refl I).prodCongr revH).isProperMap
  obtain ⟨δ, h2, h3⟩ := ends hF hU hFU h1 a h0 hO hFO
  refine ⟨δ, h2, fun b t ht => ?_⟩
  have := h3 b (rev t) ht
  simpa only [comp_apply, Prod.map_apply, id, rev_rev] using this

/-! ## 2. The two notions of homotopy -/

/-- an open path as a path in `U \ F` -/
def res (γ : ℝ → ℂ) (h : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ U \ F) (t : Ioo (0 : ℝ) 1) : ↥(U \ F) :=
  ⟨γ t, h t t.property⟩

variable {γ δ : ℝ → ℂ} {h : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ U \ F}
  {h' : ∀ t ∈ Ioo (0 : ℝ) 1, δ t ∈ U \ F}

lemma at0 (hγ : OPath F γ) : At F fun t => (res γ h t : ℂ) := fun O hO hFO => by
  obtain ⟨d, h1, h2⟩ := hγ.src O hO hFO
  exact ⟨d, h1, fun t ht => h2 t t.property ht⟩

lemma at1 (hγ : OPath F γ) : At F fun t => (res γ h (rev t) : ℂ) := fun O hO hFO => by
  obtain ⟨d, h1, h2⟩ := hγ.tgt O hO hFO
  exact ⟨d, h1, fun t ht => h2 _ (rev t).property (by change 1 - (1 - (t : ℝ)) < d; linarith)⟩

lemma res_proper (hγ : OPath F γ) : IsProperMap (res γ h) :=
  by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨(hγ.cont.domRestrict).subtype_mk _, fun K hK => ?_⟩
  have hc := hK.image continuous_subtypeVal
  have hFK : F ⊆ (Subtype.val '' K)ᶜ := by rintro x hx ⟨y, -, rfl⟩; exact y.property.2 hx
  obtain ⟨a, ha, h1⟩ := hγ.src _ hc.isClosed.isOpen_compl hFK
  obtain ⟨b, hb, h2⟩ := hγ.tgt _ hc.isClosed.isOpen_compl hFK
  have h3 : IsCompact {t : Ioo (0 : ℝ) 1 | a ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 - b} :=
    by
    rw [Subtype.isCompact_iff]
    convert isCompact_Icc (a := a) (b := 1 - b)
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩; exact ht
    · exact fun hx => ⟨⟨x, ha.trans_le hx.1, by linarith [hx.2]⟩, hx, rfl⟩
  refine
    h3.of_isClosed_subset (hK.isClosed.preimage ((hγ.cont.domRestrict).subtype_mk _))
      fun t ht => ⟨?_, ?_⟩
  · by_contra h4; exact h1 t t.property (not_le.1 h4) ⟨_, ht, rfl⟩
  · by_contra h4; exact h2 t t.property (by linarith [not_le.1 h4]) ⟨_, ht, rfl⟩

open Classical in
/-- a homotopy in `U \ F` as a function on the plane -/
def ex2 (H : I × Ioo (0 : ℝ) 1 → ↥(U \ F)) (z : ℝ × ℝ) : ℂ :=
  if hz : z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Ioo (0 : ℝ) 1 then H (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩) else 0

lemma ex2_eq (H : I × Ioo (0 : ℝ) 1 → ↥(U \ F)) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : ex2 H (s, t) = H (⟨s, hs⟩, ⟨t, ht⟩) :=
  dite_eq_left ⟨hs, ht⟩

lemma ohomV (hF : IsCompact F) (hU : IsOpen U) (hFU : F ⊆ U) (hγ : OPath F γ)
    {H : I × Ioo (0 : ℝ) 1 → ↥(U \ F)} (hH : IsProperMap H) (h0 : ∀ t, H (0, t) = res γ h t)
    (h1 : ∀ t : Ioo (0 : ℝ) 1, (H (1, t) : ℂ) = δ t) : OHomV U F γ δ :=
  by
  refine
    ⟨ex2 H, ⟨?_, fun s hs t ht => ?_, fun O hO hFO => ?_, fun O hO hFO => ?_⟩,
      fun s hs t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have :
      (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).domRestrict (ex2 H) = fun z =>
        (H (⟨z.val.1, z.property.1⟩, ⟨z.val.2, z.property.2⟩) : ℂ) :=
      funext fun z => ex2_eq H z.property.1 z.property.2
    rw [this]
    have := hH.continuous
    fun_prop
  · rw [ex2_eq H hs ht]; exact (H _).property.2
  · obtain ⟨d, h2, h3⟩ := ends hF hU hFU hH 0 (by simp only [h0]; exact at0 hγ) hO hFO
    exact ⟨d, h2, fun s hs t ht h4 => by rw [ex2_eq H hs ht]; exact h3 _ ⟨t, ht⟩ h4⟩
  · obtain ⟨d, h2, h3⟩ := ends' hF hU hFU hH 0 (by simp only [h0]; exact at1 hγ) hO hFO
    exact ⟨d, h2, fun s hs t ht h4 => by rw [ex2_eq H hs ht]; exact h3 _ ⟨t, ht⟩ h4⟩
  · rw [ex2_eq H hs ht]; exact (H _).property.1
  · rw [ex2_eq H i0 ht]; exact congrArg Subtype.val (h0 ⟨t, ht⟩)
  · rw [ex2_eq H i1 ht]; exact h1 ⟨t, ht⟩

open Classical in
/-- a path trivial in the sense of `ArcBound` is trivial in the sense of `ArcCount` -/
lemma otriv (hF : IsCompact F) (hU : IsOpen U) (hFU : F ⊆ U) (hγ : OPath F γ)
    (hT : PTriv (res γ h)) : OTriv U F γ := fun O hO hFO =>
  by
  obtain ⟨N, hN, hFN, hNO⟩ := exists_nhd hF (hO.inter hU) (subset_inter hFO hFU)
  obtain ⟨ε, ⟨H, hH, h0, h1⟩, h2⟩ :=
    hT _ (frontier_compact hN hFN (hNO.trans inter_subset_right))
  let ε' : ℝ → ℂ := fun t => if ht : t ∈ Ioo (0 : ℝ) 1 then ε ⟨t, ht⟩ else 0
  have e1 : ∀ t : Ioo (0 : ℝ) 1, ε' t = ε t := fun t => dite_eq_left t.property
  refine ⟨ε', ohomV hF hU hFU hγ hH h0 fun t => by rw [h1, e1], fun u hu => ?_⟩
  have h3 : (ε ⟨u, hu⟩ : ℂ) ∈ N := by
    by_contra hb
    have hc : Continuous ε := by have := hH.continuous; rw [show ε = fun t => H (1, t)
        from funext fun t => (h1 t).symm]; fun_prop
    have h8 : IsPreconnected (range fun t => (ε t : ℂ)) :=
      by
      have : PreconnectedSpace (Ioo (0 : ℝ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
      exact isPreconnected_range (continuous_subtypeVal.comp hc)
    obtain ⟨d, hd, h4⟩ :=
      ends hF hU hFU hH 0 (by simp only [h0]; exact at0 hγ) isOpen_interior hFN
    let v : Ioo (0 : ℝ) 1 := ⟨min d 1 / 2, by positivity, by linarith [min_le_right d 1]⟩
    have h5 :=
      h4 1 v (by change min d 1 / 2 < d; linarith [min_le_left d 1, lt_min hd one_pos])
    rw [h1] at h5
    obtain ⟨x, ⟨t, rfl⟩, h6⟩ :=
      meet (s := N) h8 ⟨_, ⟨v, rfl⟩, interior_subset h5⟩ ⟨_, ⟨⟨u, hu⟩, rfl⟩, hb⟩
    exact h2 t h6
  rw [show ε' u = ε ⟨u, hu⟩ from e1 ⟨u, hu⟩]; exact (hNO h3).1

end

/-! ## 3. The surface `U \ ⋃ K i` -/

section
variable {U : Set ℂ} {p : ℕ} [NeZero p] {K : ZMod p → Set ℂ}

/-- `U` without `p` disjoint full continua is homeomorphic to `U` without `p` points -/
lemma exists_homeo (hCF : Pseudo.CollapseFact) (hU : IsOpen U) (H : CanonProof.Holes U K) :
    ∃ Q : Set ↥U, Q.Finite ∧ Q.ncard = p ∧ Nonempty (↥(U \ ⋃ i, K i) ≃ₜ ↥Qᶜ) :=
  by
  choose x hx using fun i => (H.conn i).nonempty
  have hinj : ∀ i < p, ∀ j < p, i ≠ j → ((i : ℕ) : ZMod p) ≠ j := fun i hi j hj hij h => hij (by
    have := congrArg ZMod.val h;
        rwa [ZMod.val_cast_of_lt hi, ZMod.val_cast_of_lt hj] at this)
  obtain ⟨β, R, pr, sg, F, hN⟩ :=
    Pseudo.exists_fam hCF (p := p) (K := fun n => K n) (N := fun _ => U) (x := fun n => x n)
      (fun i _ => H.compact i) (fun i _ => H.conn i) (fun i _ => H.full i) (fun i _ => hx i)
      (fun i hi j hj hij => H.disj _ _ (hinj i hi j hj hij)) fun i _ => ⟨hU, H.sub i⟩
  have e1 : (⋃ i, K i) = Pseudo.un p fun n => K n :=
    by
    ext w; rw [mem_iUnion]; constructor
    · rintro ⟨i, hi⟩;
      exact ⟨i.val, ZMod.val_lt i, by change w ∈ K _; rwa [ZMod.natCast_zmod_val]⟩
    · rintro ⟨i, -, hi⟩; exact ⟨_, hi⟩
  have e2 : (range x) = Pseudo.pt p fun n => x n :=
    by
    ext w; constructor
    · rintro ⟨i, rfl⟩;
      exact ⟨i.val, ZMod.val_lt i, by change x i = x _; rw [ZMod.natCast_zmod_val]⟩
    · rintro ⟨i, -, rfl⟩; exact ⟨_, rfl⟩
  obtain ⟨⟨c1, m1, -⟩, ⟨c2, m2, -⟩, l1, l2⟩ := F.homeo
  set P := Pseudo.gl p (Pseudo.Fam.V β) pr
  set S := Pseudo.gl p (Pseudo.Fam.V β) sg
  have hPU : ∀ w ∈ U, w ∉ Pseudo.un p (fun n => K n) → P w ∈ U := fun w hw h =>
    by
    by_cases G : ∃ i < p, w ∈ Pseudo.Fam.V β i
    · obtain ⟨i, hi, h1⟩ := G
      change Pseudo.gl _ _ _ _ ∈ U
      rw [Pseudo.gl_mem F.disj hi h1];
      exact hN i hi ((F.col i hi).π_mem h1 fun h2 => h ⟨i, hi, h2⟩)
    · push Not at G; change Pseudo.gl _ _ _ _ ∈ U; rwa [Pseudo.gl_notMem G]
  have hSU : ∀ w ∈ U, w ∉ Pseudo.pt p (fun n => x n) → S w ∈ U := fun w hw h =>
    by
    by_cases G : ∃ i < p, w ∈ Pseudo.Fam.V β i
    · obtain ⟨i, hi, h1⟩ := G
      change Pseudo.gl _ _ _ _ ∈ U
      rw [Pseudo.gl_mem F.disj hi h1];
      exact hN i hi ((F.col i hi).σ_mem h1 fun h2 => h ⟨i, hi, h2⟩)
    · push Not at G; change Pseudo.gl _ _ _ _ ∈ U; rwa [Pseudo.gl_notMem G]
  let y : ZMod p → ↥U := fun i => ⟨x i, H.sub i (hx i)⟩
  have hy : Injective y := fun i j h => by
    by_contra hij
    exact
      disjoint_left.1 (H.disj i j hij) (hx i)
        (by rw [show x i = x j from congrArg Subtype.val h]; exact hx j)
  have hyQ : ∀ u : ↥U, u ∈ range y ↔ (u : ℂ) ∈ Pseudo.pt p fun n => x n := fun u =>
    by
    rw [← e2]; constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩
  have hT : ∀ w : ↥(U \ ⋃ i, K i), (w : ℂ) ∉ Pseudo.un p fun n => K n := fun w => e1 ▸ w.property.2
  have hQ : ∀ w : ↥(range y)ᶜ, ((w : ↥U) : ℂ) ∉ Pseudo.pt p fun n => x n := fun w h =>
    w.property ((hyQ _).2 h)
  refine
    ⟨range y, finite_range y, ?_,
      ⟨⟨⟨fun w => ⟨⟨P w, hPU w w.property.1 (hT w)⟩, fun h => m1 (hT w) ((hyQ _).1 h)⟩, fun w =>
            ⟨S w, hSU w w.val.property (hQ w), e1 ▸ m2 (hQ w)⟩, fun w => Subtype.ext (l1 w (hT w)),
            fun w => Subtype.ext (Subtype.ext (l2 _ (hQ w)))⟩,
          ?_, ?_⟩⟩⟩
  · rw [← image_univ, ncard_image_of_injective _ hy, ncard_univ, Nat.card_zmod]
  · exact ((c1.comp_continuous continuous_subtypeVal hT).subtype_mk _).subtype_mk _
  · exact
      (c2.comp_continuous (continuous_subtypeVal.comp continuous_subtypeVal)
            hQ).subtype_mk
        _

/-- the disk `U` is simply connected, in the form used here -/
lemma gen_zero (H : CanonProof.Holes U K) : IsOpen U ∧ SCov.Gen 0 ↥U :=
  by
  obtain ⟨ψ, a, hψ⟩ := H.unif
  have ho : ∀ V ⊆ Metric.ball (0 : ℂ) 1, IsOpen V → IsOpen (ψ '' V) := fun V hV hVo =>
    CoverFacts.inj_open hψ.diff hψ.inj hV hVo
  have hUo : IsOpen U := hψ.image ▸ ho _ Subset.rfl Metric.isOpen_ball
  refine ⟨hUo, ?_⟩
  let g : ↥(Metric.ball (0 : ℂ) 1) → ↥U := fun z => ⟨ψ z, hψ.image ▸ mem_image_of_mem ψ z.property⟩
  have g1 : Continuous g := (hψ.diff.continuousOn.domRestrict).subtype_mk _
  have g2 : Bijective g :=
    ⟨fun z w h => Subtype.ext (hψ.inj z.property w.property (congrArg Subtype.val h)), fun u =>
      by
      obtain ⟨z, hz, h⟩ : (u : ℂ) ∈ ψ '' Metric.ball 0 1 := hψ.image ▸ u.property
      exact ⟨⟨z, hz⟩, Subtype.ext h⟩⟩
  have g3 : IsOpenMap g := fun V hV =>
    by
    have h1 :=
      ho _ (by rintro _ ⟨z, -, rfl⟩; exact z.property)
        (Metric.isOpen_ball.isOpenMap_subtypeVal V hV)
    convert h1.preimage (continuous_subtypeVal : Continuous (Subtype.val : ↥U → ℂ))
    ext u; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩; exact ⟨z, hz, Subtype.ext h⟩
  exact
    Punct.gen_homeo ((Equiv.ofBijective g g2).toHomeomorphOfContinuousOpen g1 g3)
      (Punct.gen_convex (convex_ball _ _) ⟨0, Metric.mem_ball_self one_pos⟩)

end

/-- **`ArcCount` from `ArcBound` and `PunctRank`.** -/
theorem arcCount (hA : ArcBound) (hP : PunctRank) (hCF : Pseudo.CollapseFact) :
    CanonProof.ArcCount := fun U p _ K hK n γ hγ hU hi hd ht hh => by
  obtain ⟨hUo, hG⟩ := gen_zero hK
  obtain ⟨Q, hQ, hQp, ⟨e⟩⟩ := exists_homeo hCF hUo hK
  have hF : IsCompact (⋃ i, K i) := isCompact_iUnion hK.compact
  have hFU : (⋃ i, K i) ⊆ U := iUnion_subset hK.sub
  have hψ : IsLocalHomeomorph (Subtype.val : ↥U → ℂ) :=
      hUo.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  obtain ⟨_, _⟩ := riem hψ
  have hπ := hP ↥U 0 hG.hgen Q hQ
  rw [hQp, zero_add] at hπ
  have := hπ.1
  have hψ' : IsLocalHomeomorph ((Subtype.val : ↥U → ℂ) ∘ (Subtype.val : ↥Qᶜ → ↥U)) :=
      hψ.comp hQ.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  obtain ⟨_, _⟩ := riem hψ'
  have := noncpt hψ'
  have hm : ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, γ k t ∈ U \ ⋃ i, K i := fun k t h => ⟨hU k t h,
      (hγ k).avoid t h⟩
  have back : ∀ {a b : Ioo (0 : ℝ) 1 → ↥(U \ ⋃ i, K i)}, PHom (e ∘ a) (e ∘ b) → PHom a b := by
    rintro a b ⟨H, h1, h2, h3⟩
    exact ⟨e.symm ∘ H, e.symm.isProperMap.comp h1, fun t => by simp [h2], fun t => by simp [h3]⟩
  refine hA ↥Qᶜ ((Sf.Hyp.plane.sub hUo).sub hQ.isClosed.isOpen_compl) p hK.two_le hπ n (fun k => e
      ∘ res (γ k) (hm k)) (fun k => ⟨e.isProperMap.comp (res_proper (hγ k)), e.injective.comp fun
      t t' h => ?_, fun h => ht k ?_⟩)
    fun k l hkl => ⟨?_, fun h => (hh k l hkl).1 ?_, fun h => (hh k l hkl).2 ?_⟩
  · exact Subtype.ext (hi k t.property t'.property (congrArg Subtype.val h))
  · refine otriv (h := hm k) hF hUo hFU (hγ k) fun C hC => ?_
    obtain ⟨δ, h1, h2⟩ := h (e '' C) (hC.image e.continuous)
    refine ⟨e.symm ∘ δ, back (by convert h1; ext t; simp), fun t h3 => h2 t ⟨_, h3, by simp⟩⟩
  · rw [disjoint_left]; rintro _ ⟨t, rfl⟩ ⟨t', h⟩
    exact disjoint_left.1 (hd k l hkl) ⟨t, t.property, rfl⟩ ⟨t', t'.property,
        congrArg Subtype.val (e.injective
        h)⟩
  · obtain ⟨H, h1, h2, h3⟩ := back h
    exact ohomV (h := hm k) hF hUo hFU (hγ k) h1 h2 fun t => by rw [h3]; rfl
  · obtain ⟨H, h1, h2, h3⟩ := back (b := res (γ l) (hm l) ∘ rev) h
    exact ohomV (h := hm k) hF hUo hFU (hγ k) h1 h2 fun t => by rw [h3]; rfl

end MLC.ArcFrom
end
