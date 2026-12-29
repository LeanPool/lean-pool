/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcA

/-! # Readers: calculus and existence

`notes-review/AL-blueprint-B.md`, package T2.
* `glue`: functions into a group that are given locally up to left multiplication by constants can
  be glued on a simply connected space;
* `Rdr.eq_self`, `Rdr.comp`, `Rdr.union`: the constant of a reader at `x` is its value at `x`;
  composition; gluing on closed sets;
* `readerE`: **a map of a convex set into the plane without the cusps has a reader.** -/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Nc
open MLC.StarRot MLC.Prim

noncomputable section

/-! ## 1. Gluing -/
section
variable {B : Type*} [TopologicalSpace B] {G : Type*} [Group G] {ι : Type*}

/-- the bundle of the local functions `w i` on `U i` -/
def gcore (U : ι → Set B) (hU : ∀ i, IsOpen (U i)) (ix : B → ι) (hix : ∀ b, b ∈ U (ix b))
    (w : ι → B → G)
    (h : ∀ i j, ∀ b ∈ U i ∩ U j, ∀ᶠ y in 𝓝 b, w i y * (w j y)⁻¹ = w i b * (w j b)⁻¹) :
    letI : TopologicalSpace G := ⊥;
    FiberBundleCore ι B G :=
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  { baseSet := U
    isOpen_baseSet := hU
    indexAt := ix
    mem_baseSet_at := hix
    coordChange := fun i j x v => v * (w i x * (w j x)⁻¹)
    coordChange_self := fun i x _ v => by group
    continuousOn_coordChange := fun i j =>
      by
      rintro ⟨x, v⟩ ⟨hx, -⟩
      refine
        ContinuousAt.continuousWithinAt
          (continuousAt_const.congr (f := fun _ => v * (w i x * (w j x)⁻¹)) ?_)
      rw [nhds_prod_eq, nhds_discrete G]
      filter_upwards [prod_mem_prod (h i j x hx) (mem_pure.2 (mem_singleton v))] with
        ⟨x', v'⟩ ⟨h1, h2⟩
      have h1' : w i x' * (w j x')⁻¹ = w i x * (w j x)⁻¹ := h1
      have h2' : v' = v := h2
      subst h2'; simp only [h1']
    coordChange_comp := fun i j k x _ v => by group }

/-- **Gluing** on a simply connected space. -/
theorem glue [SimplyConnectedSpace B] [LocallyPathConnectedSpace B] (U : ι → Set B)
    (hU : ∀ i, IsOpen (U i)) (hc : ∀ b, ∃ i, b ∈ U i) (w : ι → B → G)
    (h : ∀ i j, ∀ b ∈ U i ∩ U j, ∀ᶠ y in 𝓝 b, w i y * (w j y)⁻¹ = w i b * (w j b)⁻¹) :
    ∃ W : B → G, ∀ i, ∀ b ∈ U i, ∀ᶠ y in 𝓝 b, W y * (w i y)⁻¹ = W b * (w i b)⁻¹ :=
  by
  choose ix hix using hc
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let Z := gcore U hU ix hix w h
  have hcov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (F := G) (E := Z.Fiber)
  obtain ⟨b₀⟩ : Nonempty B := inferInstance
  obtain ⟨σ, ⟨-, h2⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id B) (a₀ := b₀) (e₀ :=
      (⟨b₀, (1 : G)⟩ : Z.TotalSpace)) rfl
  have h3 : ∀ y, (σ y).proj = y := fun y => congrFun h2 y
  let W : B → G := fun y => (show G from (σ y).snd) * w (ix (σ y).proj) (σ y).proj
  refine ⟨W, fun i b hb => ?_⟩
  have h4 : ContinuousAt (Z.localTriv i) (σ b) :=
    (Z.localTriv i).continuousAt
      ((Z.mem_localTriv_source i (σ b)).2 (by rw [h3 b]; exact hb))
  have h5 : ContinuousAt (fun y => (Z.localTriv i (σ y)).2) b :=
    continuous_snd.continuousAt.comp (h4.comp σ.continuous.continuousAt)
  have h6 : ∀ᶠ y in 𝓝 b, (Z.localTriv i (σ y)).2 = (Z.localTriv i (σ b)).2 :=
    h5.eventually (p := fun g => g = (Z.localTriv i (σ b)).2)
      (by rw [nhds_discrete]; exact mem_pure.2 rfl)
  have h7 : ∀ y, (Z.localTriv i (σ y)).2 = W y * (w i y)⁻¹ := fun y =>
    by
    have h8 : ∀ (g : G) (u v v' : G), v = v' → g * (u * v⁻¹) = g * u * v'⁻¹ :=
      fun g u v v' e => by rw [e, mul_assoc]
    exact h8 _ _ _ _ (congrArg (w i) (h3 y))
  filter_upwards [h6] with y hy
  rw [← h7, ← h7, hy]
end

/-! ## 2. Coordinates near a ray -/
section
variable {r : ℝ → ℝ → ℂ} {F : Set ℂ} (E : Ex r F)
include E

/-- the points near a point of a ray are on rays with nearby angles -/
lemma near {x t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 (r x t), ∃ x' t', |x' - x| < ε ∧ 0 < t' ∧ y = r x' t' :=
  by
  have h1 : IsOpen (Ioo (x - ε) (x + ε) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioo.prod isOpen_Ioi
  have h2 := E.opn _ (prod_mono (subset_univ _) Subset.rfl) h1
  filter_upwards [h2.mem_nhds ⟨(x, t), ⟨⟨by linarith, by linarith⟩, ht⟩, rfl⟩]
  rintro _ ⟨⟨x', t'⟩, ⟨h3, h4⟩, rfl⟩
  exact ⟨x', t', by rw [abs_lt]; constructor <;> linarith [h3.1, h3.2], h4, rfl⟩

variable {p q : ℕ} [NeZero p] [NeZero q] {θ : Pt p q → ℝ} {l m : Pt p q} {x t : ℝ} {z : ℂ}

omit [NeZero p] [NeZero q] in
lemma on_iff (ht : 0 < t) : On r θ l (r x t) ↔ ∃ n : ℤ, x = θ l + n := by
  constructor
  · rintro ⟨t', h1, h2⟩; exact ((E.inj _ _ _ _ h1 ht).1 h2.symm).2
  · rintro ⟨n, rfl⟩; exact ⟨t, ht, E.add _ n ht⟩

omit [NeZero p] [NeZero q] in
lemma pl_iff (ht : 0 < t) : Pl r θ l (r x t) ↔ ∃ n : ℤ, x + n ∈ Ioo (θ l) (θ l + 1 / 2) := by
  constructor
  · rintro ⟨x', t', h1, h2, h3⟩
    obtain ⟨-, n, hn⟩ := (E.inj _ _ _ _ ht h1).1 h3
    exact ⟨n, hn ▸ h2⟩
  · rintro ⟨n, hn⟩; exact ⟨x + n, t, ht, hn, (E.add _ n ht).symm⟩

omit [NeZero p] [NeZero q] in
/-- a point of a ray is not on its positive side -/
lemma on_npl (h : On r θ l z) : ¬ Pl r θ l z := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [pl_iff E ht]
  rintro ⟨n, h1, h2⟩
  have h3 : (0 : ℝ) < n := by linarith
  have h4 : (n : ℝ) < 1 := by linarith
  have h5 : (0 : ℤ) < n := by exact_mod_cast h3
  have h6 : n < 1 := by exact_mod_cast h4
  omega

omit [NeZero p] [NeZero q] in
/-- near a point off the ray `l` and its opposite the side does not change -/
lemma pl_loc (ht : 0 < t) (h1 : ∀ n : ℤ, x ≠ θ l + n) (h2 : ∀ n : ℤ, x ≠ θ l + 1 / 2 + n) :
    ∀ᶠ y in 𝓝 (r x t), (Pl r θ l y ↔ Pl r θ l (r x t)) := by
  -- the representative of `x` in `(θ l, θ l + 1)`
  obtain ⟨m, hm⟩ : ∃ m : ℤ, x + m ∈ Ioo (θ l) (θ l + 1) :=
    by
    refine ⟨-⌊x - θ l⌋, ?_, ?_⟩
    · push_cast
      refine
        lt_of_le_of_ne (by linarith [Int.floor_le (x - θ l)]) fun h =>
          h1 ⌊x - θ l⌋ (by linarith)
    · push_cast; linarith [Int.lt_floor_add_one (x - θ l)]
  have hne : x + m ≠ θ l + 1 / 2 := fun h => h2 (-m) (by push_cast; linarith)
  have key :
    ∀ x' t' : ℝ,
      0 < t' → x' + m ∈ Ioo (θ l) (θ l + 1) → (Pl r θ l (r x' t') ↔ x' + m < θ l + 1 / 2) :=
    fun x' t' ht' hx' => by
    rw [pl_iff E ht']
    constructor
    · rintro ⟨n, h3, h4⟩
      have h5 : ((n - m : ℤ) : ℝ) < 1 := by push_cast; linarith [hx'.1]
      have h6 : (-1 : ℝ) < ((n - m : ℤ) : ℝ) := by push_cast; linarith [hx'.2]
      have h7 : n = m := by
        have h8 : n - m < 1 := by exact_mod_cast h5
        have h9 : -1 < n - m := by exact_mod_cast h6
        omega
      rwa [h7] at h4
    · exact fun h => ⟨m, hx'.1, h⟩
  have hδ : 0 < min (min (x + m - θ l) (θ l + 1 - (x + m))) |x + m - (θ l + 1 / 2)| :=
    lt_min (lt_min (by linarith [hm.1]) (by linarith [hm.2]))
      (abs_pos.2 (sub_ne_zero.2 hne))
  filter_upwards [near E ht hδ] with y ⟨x', t', h3, h4, h5⟩
  rw [lt_min_iff, lt_min_iff] at h3
  obtain ⟨⟨h6, h8⟩, h10⟩ := h3
  obtain ⟨h6, h7⟩ := abs_lt.1 h6; obtain ⟨h8, h9⟩ := abs_lt.1 h8
  rw [h5, key x' t' h4 ⟨by linarith, by linarith⟩, key x t ht hm]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_of_neg (show x + m - (θ l + 1 / 2) < 0 by linarith)] at h10
    have := (abs_lt.1 h10).2
    exact ⟨fun _ => h, fun _ => by linarith⟩
  · rw [abs_of_pos (show 0 < x + m - (θ l + 1 / 2) by linarith)] at h10
    have := (abs_lt.1 h10).1
    exact ⟨fun h' => by linarith, fun h' => by linarith⟩

/-! ## 3. Calculus of readers -/
variable {X : Type*} [TopologicalSpace X] {G : X → ℂ} {s s' : Set X} {W W' : X → FL p q}

open Classical in
/-- the constant of a reader at `x` is its value at `x` -/
lemma rdr_iff :
    Rdr r θ G s W ↔
      ∀ x ∈ s,
        ∀ᶠ y in 𝓝[s] x,
          (∀ l,
              On r θ l (G x) → W y = if Pl r θ l (G y) then W x * FreeGroup.of l else W x) ∧
            ((∀ l, ¬On r θ l (G x)) → W y = W x) :=
  by
  refine ⟨fun h x hx => ?_, fun h x hx => ⟨W x, h x hx⟩⟩
  obtain ⟨g, hg⟩ := h x hx
  have h1 := hg.self_of_nhdsWithin hx
  have h2 : W x = g := by
    by_cases ho : ∃ l, On r θ l (G x)
    · obtain ⟨l, hl⟩ := ho; rw [h1.1 l hl, ite_eq_right (on_npl E hl)]
    · push Not at ho; exact h1.2 ho
  rw [h2]; exact hg

omit E [NeZero p] [NeZero q] in
lemma Rdr.mono (h : Rdr r θ G s W) (hs : s' ⊆ s) : Rdr r θ G s' W := fun x hx => by
  obtain ⟨g, hg⟩ := h x (hs hx); exact ⟨g, hg.filter_mono (nhdsWithin_mono _ hs)⟩

omit E [NeZero p] [NeZero q] in
lemma Rdr.mul (h : Rdr r θ G s W) (g : FL p q) : Rdr r θ G s (fun x => g * W x) := fun x hx => by
  obtain ⟨g', hg⟩ := h x hx
  refine ⟨g * g', ?_⟩
  filter_upwards [hg] with y hy
  refine ⟨fun l hl => ?_, fun ho => by rw [hy.2 ho]⟩
  rw [hy.1 l hl]; split_ifs
  · rw [mul_assoc]
  · rfl

omit E [NeZero p] [NeZero q] in
lemma Rdr.comp {Y : Type*} [TopologicalSpace Y] {φ : Y → X} {u : Set Y} (h : Rdr r θ G s W)
    (hφ : ContinuousOn φ u) (hm : MapsTo φ u s) :
    Rdr r θ (fun y => G (φ y)) u (fun y => W (φ y)) := fun y hy =>
  by
  obtain ⟨g, hg⟩ := h _ (hm hy)
  exact
    ⟨g,
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hφ y hy)
            (eventually_mem_nhdsWithin.mono fun z hz => hm hz)).eventually
        hg⟩

omit E [NeZero p] [NeZero q] in
lemma Rdr.congr {G' : X → ℂ} (h : Rdr r θ G s W) (h1 : EqOn G' G s) (h2 : EqOn W' W s) :
    Rdr r θ G' s W' := fun x hx =>
  by
  obtain ⟨g, hg⟩ := h x hx
  refine ⟨g, ?_⟩
  filter_upwards [hg, self_mem_nhdsWithin] with y hy hys
  rw [h1 hx, h1 hys, h2 hys]; exact hy

/-- gluing on two closed sets -/
lemma Rdr.union (h : Rdr r θ G s W) (h' : Rdr r θ G s' W) (hs : IsClosed s)
    (hs' : IsClosed s') : Rdr r θ G (s ∪ s') W := by
  classical
  rw [rdr_iff E] at h h' ⊢
  intro x _
  have key :
    ∀ (u : Set X) (P : X → Prop),
      IsClosed u → (x ∈ u → ∀ᶠ y in 𝓝[u] x, P y) → ∀ᶠ y in 𝓝[u] x, P y :=
    fun u P hu hx => by
    by_cases hxu : x ∈ u
    · exact hx hxu
    · have : 𝓝[u] x = ⊥ := by rwa [← notMem_closure_iff_nhdsWithin_eq_bot, hu.closure_eq]
      rw [this]; exact eventually_bot
  rw [nhdsWithin_union, eventually_sup]
  exact ⟨key s _ hs (h x), key s' _ hs' (h' x)⟩

omit E [NeZero p] [NeZero q] in
/-- off the rays the constant is a reader -/
lemma rdr_const (g : FL p q) (h : ∀ x ∈ s, ∀ l, ¬On r θ l (G x)) : Rdr r θ G s fun _ => g :=
  fun x hx =>
  ⟨g, Eventually.of_forall fun _ => ⟨fun l hl => absurd hl (h x hx l), fun _ => rfl⟩⟩
end

/-! ## 4. Existence -/
section
variable {c : ℂ} {p q : ℕ} [NeZero p] [NeZero q] {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} (N : NestP c r p q K a θ)
include N

lemma NestP.ex : Ex r (fill c) := by obtain ⟨g, hg⟩ := N.dyn; exact hg.toEx

lemma NestP.on_inj {l m : Pt p q} {z : ℂ} (h : On r θ l z) (h' : On r θ m z) : l = m := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨n, hn⟩ := (on_iff N.ex ht).1 h'
  exact N.ang_inj _ _ n hn

/-- the closed rays at the cusps are closed -/
lemma NestP.closed (l : Pt p q) : IsClosed (ry r (a (fl l)) (θ l)) := N.ex.ry_closed (N.land l)

omit N [NeZero p] [NeZero q] in
lemma on_ry {l : Pt p q} {z : ℂ} : On r θ l z → z ∈ ry r (a (fl l)) (θ l) :=
  fun ⟨t, ht, e⟩ => Or.inr ⟨t, ht, e.symm⟩

/-- a reader near a point that is not a cusp -/
lemma NestP.loc {z : ℂ} (hz : ∀ j, z ≠ a j) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ ∃ w : ℂ → FL p q, Rdr r θ id U w := by
  classical
  have key :
    ∀ S : Set (Pt p q),
      (∀ l ∈ S, ¬On r θ l z) →
        IsOpen (⋂ l ∈ S, (ry r (a (fl l)) (θ l))ᶜ) ∧
          z ∈ ⋂ l ∈ S, (ry r (a (fl l)) (θ l))ᶜ :=
    fun S hS =>
    by
    refine
      ⟨S.toFinite.isOpen_biInter fun l _ => (N.closed l).isOpen_compl,
        mem_iInter₂.2 fun l hl h => ?_⟩
    rcases h with h | ⟨t, ht, e⟩
    · exact hz _ h
    · exact hS l hl ⟨t, ht, e.symm⟩
  by_cases h : ∃ l, On r θ l z
  · obtain ⟨l, t, ht, rfl⟩ := h
    obtain ⟨h1, h2⟩ := key { l }ᶜ fun m hm ho => hm (N.on_inj ho ⟨t, ht, rfl⟩)
    refine
      ⟨_ ∩ (fun q : ℝ × ℝ => r q.1 q.2) '' (Ioo (θ l - 1 / 4) (θ l + 1 / 4) ×ˢ Ioi 0),
        h1.inter
          (N.ex.opn _ (prod_mono (subset_univ _) Subset.rfl) (isOpen_Ioo.prod isOpen_Ioi)),
        ⟨h2, (θ l, t), ⟨⟨by linarith, by linarith⟩, ht⟩, rfl⟩, fun y =>
        if Pl r θ l y then FreeGroup.of l else 1, ?_⟩
    rintro _ ⟨h3, ⟨x, s⟩, ⟨h4, hs⟩, rfl⟩
    simp only [id]
    have h5 : ∀ m, On r θ m (r x s) → m = l := fun m hm =>
      by_contra fun hne => mem_iInter₂.1 h3 m hne (on_ry hm)
    by_cases h6 : On r θ l (r x s)
    · refine ⟨1, Eventually.of_forall fun y => ⟨fun m hm => ?_, fun h => absurd h6 (h l)⟩⟩
      obtain rfl := h5 m hm; rw [one_mul]
    · refine ⟨if Pl r θ l (r x s) then FreeGroup.of l else 1, ?_⟩
      have h7 : ∀ n : ℤ, x ≠ θ l + n := fun n e => h6 ((on_iff N.ex hs).2 ⟨n, e⟩)
      have h8 : ∀ n : ℤ, x ≠ θ l + 1 / 2 + n := fun n e =>
        by
        have h9 : (-1 : ℝ) < n := by linarith [h4.1]
        have h10 : (n : ℝ) < 0 := by linarith [h4.2]
        have : -1 < n := by exact_mod_cast h9
        have : n < 0 := by exact_mod_cast h10
        omega
      filter_upwards [nhdsWithin_le_nhds (pl_loc N.ex hs h7 h8)] with y hy
      refine ⟨fun m hm => absurd (h5 m hm ▸ hm) h6, fun _ => by simp only [hy]⟩
  · push Not at h
    obtain ⟨h1, h2⟩ := key univ fun l _ => h l
    exact
      ⟨_, h1, h2, fun _ => 1,
        rdr_const 1 fun x hx l hl => mem_iInter₂.1 hx l (mem_univ l) (on_ry hl)⟩

/-- **Readers exist on convex sets.** -/
theorem readerE {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : X → ℂ} {s : Set X}
    (hs : Convex ℝ s) (hG : ContinuousOn G s) (ha : ∀ x ∈ s, ∀ j, G x ≠ a j) :
    ∃ W : X → FL p q, Rdr r θ G s W :=
  by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 1, fun x hx => absurd hx (notMem_empty x)⟩
  have := hs.contractibleSpace hne
  have := hs.locallyPathConnectedSpace
  choose U h1 h2 w h3 using fun b : s => N.loc (ha b.val b.property)
  let G' : s → ℂ := fun b => G b
  have hG' : Continuous G' := continuousOn_iff_continuous_domRestrict.1 hG
  have h4 : ∀ i, IsOpen (G' ⁻¹' U i) := fun i => (h1 i).preimage hG'
  have h5 : ∀ i, Rdr r θ G' (G' ⁻¹' U i) fun b => w i (G' b) := fun i =>
    (h3 i).comp hG'.continuousOn fun b hb => hb
  have h6 :
    ∀ (W W' : s → FL p q) (V V' : Set s),
      IsOpen V →
        IsOpen V' →
          Rdr r θ G' V W →
            Rdr r θ G' V' W' → ∀ b ∈ V ∩ V', ∀ᶠ y in 𝓝 b, W y * (W' y)⁻¹ = W b * (W' b)⁻¹ :=
    fun W W' V V' hV hV' h h' b hb =>
    by
    have k1 := (rdr_iff N.ex).1 h b hb.1
    have k2 := (rdr_iff N.ex).1 h' b hb.2
    rw [hV.nhdsWithin_eq hb.1] at k1; rw [hV'.nhdsWithin_eq hb.2] at k2
    filter_upwards [k1, k2] with y h7 h8
    by_cases ho : ∃ l, On r θ l (G' b)
    · obtain ⟨l, hl⟩ := ho
      rw [h7.1 l hl, h8.1 l hl]; split_ifs <;> group
    · push Not at ho; rw [h7.2 ho, h8.2 ho]
  obtain ⟨W, hW⟩ :=
    glue (fun i => G' ⁻¹' U i) h4 (fun b => ⟨b, h2 b⟩) (fun i b => w i (G' b))
      fun i j b hb => h6 _ _ _ _ (h4 i) (h4 j) (h5 i) (h5 j) b hb
  classical
  refine ⟨fun x => if h : x ∈ s then W ⟨x, h⟩ else 1, fun x hx => ?_⟩
  have h7 := hW ⟨x, hx⟩ ⟨x, hx⟩ (h2 ⟨x, hx⟩)
  obtain ⟨g, hg⟩ := h5 ⟨x, hx⟩ ⟨x, hx⟩ (h2 _)
  rw [(h4 _).nhdsWithin_eq (h2 ⟨x, hx⟩)] at hg
  refine ⟨W ⟨x, hx⟩ * (w ⟨x, hx⟩ (G x))⁻¹ * g, ?_⟩
  rw [nhdsWithin_eq_map_subtypeVal hx, eventually_map]
  filter_upwards [h7, hg] with y h8 h9
  have h10 :
    (if h : (y : X) ∈ s then W ⟨y, h⟩ else 1) =
      W ⟨x, hx⟩ * (w ⟨x, hx⟩ (G x))⁻¹ * w ⟨x, hx⟩ (G y) :=
    by
    rw [dite_eq_left y.property]; change W y = _
    have h11 : W y * (w ⟨x, hx⟩ (G y))⁻¹ = W ⟨x, hx⟩ * (w ⟨x, hx⟩ (G x))⁻¹ := h8
    rw [← h11]; group
  simp only [h10]
  refine ⟨fun l hl => ?_, fun ho => by rw [show w ⟨x, hx⟩ (G y) = g from h9.2 ho]⟩
  rw [show w ⟨x, hx⟩ (G y) = _ from h9.1 l hl];
  change _ * (if Pl r θ l (G y) then _ else _) = _; split_ifs
  · group
  · rfl
end
end
end MLC.Nc
