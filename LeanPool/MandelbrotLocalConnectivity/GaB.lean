/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.GaA
public import LeanPool.MandelbrotLocalConnectivity.NcB

/-! # The gauge at a flower: package T8 of `notes-review/AL-blueprint-B.md`

* `NestP.gauge_fun`: for a vertical arc `v` at the flower `j`, next to the ray `l`, there is an
  integer-valued function `N` on the plane that changes only at the ray `l`, by `1`,
  and that has ONE value on all other flowers and their rays.
* `gauge`: **a class that does not cross `v`, read with one ray at each flower, is `j^m · h ·
  j^n`**, with `h` a word in the other letters; `m = 0` if it does not start at `j`, `n = 0` if it
  does not end there.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Ga
open MLC.StarRot MLC.Prim MLC.Nc

variable {c : ℂ} {p q : ℕ} [NeZero p] [NeZero q] {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ}

/-- the flower `j` -/
def Flw (K : Pt p q → Set ℂ) (j : ZMod p) : Set ℂ := ⋃ i ∈ {i : Pt p q | fl i = j}, K i

omit [NeZero p] [NeZero q] in
lemma mem_flw {j : ZMod p} {z : ℂ} : z ∈ Flw K j ↔ ∃ i, fl i = j ∧ z ∈ K i := by simp [Flw]

section
variable (H : NestP c r p q K a θ)
include H

lemma cusp_mem (i : Pt p q) : a (fl i) ∈ K i := H.mem i

lemma flw_cpt (j : ZMod p) : IsCompact (Flw K j) :=
  (Set.toFinite _).isCompact_biUnion fun i _ => H.cpt i

lemma flw_sub (j : ZMod p) : Flw K j ⊆ fill c := iUnion₂_subset fun i _ => H.sub i

lemma flw_conn (j : ZMod p) : IsPreconnected (Flw K j) :=
  isPreconnected_of_forall (a j) fun z hz => by
    obtain ⟨i, rfl, h⟩ := mem_flw.1 hz
    exact ⟨K i, fun w hw => mem_flw.2 ⟨i, rfl, hw⟩, cusp_mem H i, h, (H.conn i).isPreconnected⟩

lemma flw_disj {j : ZMod p} {i : Pt p q} (h : fl i ≠ j) {z : ℂ} (hz : z ∈ K i) :
    z ∉ Flw K j := fun h1 => by
  obtain ⟨i', rfl, h2⟩ := mem_flw.1 h1
  exact disjoint_left.1 (H.disj i i' h) hz h2

lemma ray_fill (x : ℝ) {t : ℝ} (ht : 0 < t) : r x t ∉ fill c := H.ex.esc x t ht

/-- the image of a vertical arc is closed -/
lemma vrt_closed {k : Pt p q} {x : ℝ} {v : ℝ → ℂ} (hv : Vrt r K a Z k x v) :
    IsClosed (v '' Ici 0) :=
  by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨T, hT, h1⟩ := hv.far
  obtain ⟨T', hT'⟩ := H.ex.inf (ball z 1) isBounded_ball
  have hc : IsClosed (v '' Icc 0 (max T T')) :=
    (isCompact_Icc.image_of_continuousOn (hv.cont.mono fun t ht => ht.1)).isClosed
  by_contra hcon
  obtain ⟨w, ⟨h2, h3⟩, t, ht, rfl⟩ :=
    _root_.mem_closure_iff.1 hz _ (isOpen_ball.inter hc.isOpen_compl)
      ⟨mem_ball_self one_pos, fun h => hcon (image_mono Icc_subset_Ici_self h)⟩
  rcases le_total t (max T T') with h4 | h4
  · exact h3 ⟨t, ⟨ht, h4⟩, rfl⟩
  · have h5 := (le_max_left T T').trans h4
    exact hT' x t ((le_max_right T T').trans h4) (hT.trans_le h5) (h1 t h5 ▸ h2)

lemma vrt_unb {k : Pt p q} {x : ℝ} {v : ℝ → ℂ} (hv : Vrt r K a Z k x v) :
    ¬Bornology.IsBounded (v '' Ici 0) := fun hb =>
  by
  obtain ⟨T, hT, h1⟩ := hv.far
  obtain ⟨T', hT'⟩ := H.ex.inf _ hb
  have h2 : 0 < max T T' := hT.trans_le (le_max_left _ _)
  exact hT' x (max T T') (le_max_right _ _) h2 ⟨max T T', h2.le, h1 _ (le_max_left _ _)⟩

/-- a vertical arc without crossings does not meet the rays at the cusps -/
lemma vrt_ray {k : Pt p q} {x : ℝ} {v : ℝ → ℂ} (hv : Vrt r K a Z k x v)
    (h0 : cr r a Z v = 0) (l : Pt p q) {t : ℝ} (ht : 0 < t) : r (θ l) t ∉ v '' Ici 0 :=
  by
  rintro ⟨s, hs, e⟩
  rcases (mem_Ici.1 hs).eq_or_lt with rfl | hs
  · exact ray_fill H _ ht (H.sub k (e ▸ hv.start))
  · have h1 : s ∈ {t | 0 < t ∧ v t ∈ Rays r a Z} :=
      ⟨hs, θ l, Or.inl ⟨_, H.land l⟩, t, ht, e⟩
    rw [encard_eq_zero.1 h0] at h1; exact h1

/-- a petal of another flower does not meet the arc -/
lemma vrt_petal {k i : Pt p q} (hk : fl i ≠ fl k) {x : ℝ} {v : ℝ → ℂ}
    (hv : Vrt r K a Z k x v) {z : ℂ} (hz : z ∈ K i) : z ∉ v '' Ici 0 :=
  by
  rintro ⟨s, hs, rfl⟩
  rcases (mem_Ici.1 hs).eq_or_lt with rfl | hs
  · exact disjoint_left.1 (H.disj i k hk) hz hv.start
  · exact hv.off s hs i hz

omit H in
/-- a locally constant function is constant on connected sets -/
lemma const_on {N : ℂ → ℤ} {B O : Set ℂ} (hB : IsPreconnected B)
    (hO : ∀ z ∈ O, ∀ᶠ y in 𝓝 z, N y = N z) (h : B ⊆ O) {x y : ℂ} (hx : x ∈ B) (hy : y ∈ B) :
    N x = N y :=
  hB.induction₂ (fun x y => N x = N y)
    (fun z hz => by
      filter_upwards [nhdsWithin_le_nhds (hO z (h hz))] with y hy using hy.symm)
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h => h.symm) hx hy

/-- **the gauge function** -/
theorem gauge_fun {l k : Pt p q} {x : ℝ} {v : ℝ → ℂ} (hk : fl k = fl l) (hv : Vrt r K a Z k x v)
    (h0 : cr r a Z v = 0) (hx : ∃ n : ℤ, Nb {y | y ∈ Th r a Z ∧ ¬ Ld r y (a (fl l))} x (θ l + n)) :
    ∃ (N : ℂ → ℤ) (n₀ : ℤ), (∀ z ∉ Flw K (fl l), z ∉ v '' Ici 0 → ¬ On r θ l z → ∀ᶠ y in 𝓝 z,
        N y = N z) ∧
      (∀ z, On r θ l z → ∀ᶠ y in 𝓝 z, (Pl r θ l y → N y = N z + 1) ∧ (¬ Pl r θ l y → N y = N z))
          ∧ ∀ i, fl i ≠ fl l → ∀ z, (z ∈ K i ∨ On r θ i z) → N z = n₀ := by
  set C := Flw K (fl l)
  set V := v '' Ici 0
  have X := H.ex
  have haC : a (fl l) ∈ C := mem_flw.2 ⟨l, rfl, cusp_mem H l⟩
  have hVc : IsPreconnected (C ∪ V) := (flw_conn H _).union (v 0) (mem_flw.2 ⟨k, hk, hv.start⟩)
      ⟨0, self_mem_Ici, rfl⟩ (isPreconnected_Ici.image _ hv.cont)
  obtain ⟨N, h1, h2⟩ := gauge X (flw_cpt H _) (flw_conn H _) (flw_sub H _) haC (H.land l)
      ((flw_cpt H _).isClosed.union (vrt_closed H hv)) hVc
    (fun hb => vrt_unb H hv (hb.subset subset_union_right)) fun t ht => vrt_ray H hv h0 l ht
  let O : Set ℂ := {z | z ∉ C ∪ V ∧ z ∉ r (θ l) '' Ioi 0}
  have hO : ∀ z ∈ O, ∀ᶠ y in 𝓝 z, N y = N z := fun z hz => h1 z hz.1 hz.2
  have on : ∀ z, z ∈ r (θ l) '' Ioi 0 ↔ On r θ l z := fun z => ⟨fun ⟨t, ht, e⟩ => ⟨t, ht, e.symm⟩,
      fun ⟨t, ht, e⟩ => ⟨t, ht, e.symm⟩⟩
  obtain ⟨n₀, hn⟩ : ∃ n₀ : ℤ, ∀ i, fl i ≠ fl l → ∀ z, (z ∈ K i ∨ On r θ i z) → N z = n₀ := by
    by_cases hi : ∃ i : Pt p q, fl i ≠ fl l
    swap
    · push Not at hi; exact ⟨0, fun i h => absurd (hi i) h⟩
    obtain ⟨n, hn⟩ := hx
    -- the angles on the far side
    have ang : ∀ i, fl i ≠ fl l → ∃ n' : ℤ, θ i + n' ∈ Ioo (max x (θ l + n)) (min x (θ l + n) + 1)
        := fun i hi => by
      set m := min x (θ l + n) with hm
      refine ⟨-⌊θ i - m⌋, ?_, ?_⟩
      · set y := θ i + ((-⌊θ i - m⌋ : ℤ) : ℝ) with hy
        have g1 : m ≤ y := by rw [hy]; push_cast; linarith [Int.floor_le (θ i - m)]
        have g2 : Ld r y (a (fl i)) := X.ld_add _ (H.land i)
        have g3 : a (fl i) ≠ a (fl l) := fun e => disjoint_left.1 (H.disj i l hi) (cusp_mem H i)
            (e ▸ cusp_mem H l)
        have g4 : y ∈ Th r a Z := Or.inl ⟨_, g2⟩
        have g5 := hn y ⟨g4, fun g => g3 (tendsto_nhds_unique g2 g)⟩
        have g6 : y ≠ x := fun e => hv.ang (e ▸ g4)
        have g7 : y ≠ θ l + n := fun e => hi (congrArg fl (H.ang_inj i l (n + ⌊θ i - m⌋)
            (by rw [hy] at e; push_cast at e ⊢; linarith)))
        by_contra! g8
        refine g5 ⟨lt_of_le_of_ne g1 fun e => ?_, lt_of_le_of_ne g8 fun e => ?_⟩
        · rcases min_choice x (θ l + n) with e' | e'
          exacts [g6 (e.symm.trans e'), g7 (e.symm.trans e')]
        · rcases max_choice x (θ l + n) with e' | e'
          exacts [g6 (e.trans e'), g7 (e.trans e')]
      · push_cast; linarith [Int.lt_floor_add_one (θ i - m)]
    -- the sector near infinity
    obtain ⟨T, hT, hT'⟩ := hv.far
    obtain ⟨T₁, hT₁⟩ := X.inf (v '' Icc 0 T) ((isCompact_Icc.image_of_continuousOn (hv.cont.mono
        fun t ht => ht.1)).isBounded)
    let T₂ := max T₁ 1
    have hT₂ : 0 < T₂ := lt_of_lt_of_le one_pos (le_max_right _ _)
    let A : Set ℂ := (fun q : ℝ × ℝ => r q.1 q.2) '' (Ioo (max x (θ l + n)) (min x (θ l + n) + 1)
        ×ˢ Ici T₂)
    have hA : IsPreconnected A := X.pre (isPreconnected_Ioo.prod isPreconnected_Ici)
        fun q hq => ⟨mem_univ _, hT₂.trans_le hq.2⟩
    have hAO : A ⊆ O := by
      rintro _ ⟨⟨φ, t⟩, ⟨⟨f1, f2⟩, ht⟩, rfl⟩
      replace ht : T₂ ≤ t := ht
      have ht0 := hT₂.trans_le ht
      simp only at f1 f2 ⊢
      have f3 := (max_lt_iff.1 f1).1; have f4 := (max_lt_iff.1 f1).2
      have f5 : φ < x + 1 := f2.trans_le (by linarith [min_le_left x (θ l + n)])
      have f6 : φ < θ l + n + 1 := f2.trans_le (by linarith [min_le_right x (θ l + n)])
      refine ⟨?_, ?_⟩
      · rintro (h | ⟨s, hs, e⟩)
        · exact ray_fill H _ ht0 (flw_sub H _ h)
        · rcases le_total s T with h | h
          · exact hT₁ φ t ((le_max_left _ _).trans ht) ht0 ⟨s, ⟨hs, h⟩, e⟩
          · rw [hT' s h] at e
            obtain ⟨-, m, hm⟩ := (X.inj _ _ _ _ (hT.trans_le h) ht0).1 e
            have := noint (abs_lt.2 ⟨by linarith, by linarith⟩) hm
            rw [this] at hm; simp at hm; linarith
      · rintro ⟨s, hs, e⟩
        obtain ⟨-, m, hm⟩ := (X.inj _ _ _ _ hs ht0).1 e
        have := noint (x := θ l + n) (x' := φ) (n := m - n) (abs_lt.2 ⟨by linarith, by linarith⟩)
            (by push_cast; linarith)
        have e2 : m = n := by omega
        rw [e2] at hm; linarith
    -- a petal with its ray reaches the sector
    have far : ∀ i, fl i ≠ fl l → ∃ w ∈ A, ∀ z, (z ∈ K i ∨ On r θ i z) → N z = N w := fun i hi => by
      obtain ⟨n', hn'⟩ := ang i hi
      refine ⟨r (θ i) T₂, ⟨(θ i + n', T₂), ⟨hn', self_mem_Ici⟩, X.add _ _ hT₂⟩, fun z hz => ?_⟩
      refine const_on (B := K i ∪ ry r (a (fl i)) (θ i)) ((H.conn i).isPreconnected.union _
          (cusp_mem H i) (Or.inl rfl) (X.ry_conn (H.land i))) hO ?_ ?_ (Or.inr (Or.inr ⟨T₂, hT₂,
          rfl⟩))
      · have key : ∀ w ∈ K i, w ∈ O := fun w hw => ⟨fun h => h.elim (flw_disj H hi hw)
          (vrt_petal H (by rwa [hk]) hv hw), fun ⟨t, ht, e⟩ => ray_fill H _ ht (H.sub i (e ▸ hw))⟩
        rintro w (hw | rfl | ⟨t, ht, rfl⟩)
        · exact key w hw
        · exact key _ (cusp_mem H i)
        · exact ⟨fun h => h.elim (fun h => ray_fill H _ ht (flw_sub H _ h)) (vrt_ray H hv h0 i
            ht), fun h => hi (congrArg fl (H.on_inj ⟨t, ht, rfl⟩ ((on _).1 h)))⟩
      · rcases hz with hz | ⟨t, ht, rfl⟩
        exacts [Or.inl hz, Or.inr (Or.inr ⟨t, ht, rfl⟩)]
    obtain ⟨i₀, hi₀⟩ := hi
    obtain ⟨w₀, hw₀, -⟩ := far i₀ hi₀
    refine ⟨N w₀, fun i hi z hz => ?_⟩
    obtain ⟨w, hw, h3⟩ := far i hi
    rw [h3 z hz]; exact const_on hA hO hAO hw hw₀
  refine ⟨N, n₀, fun z g1 g2 g3 => h1 z (fun h => h.elim g1 g2) fun h => g3 ((on z).1 h), ?_, hn⟩
  rintro z ⟨t, ht, rfl⟩
  exact h2 t ht

omit H in
/-- the subgroup of the words without the letter `j` -/
abbrev Oth (j : ZMod p) : Subgroup (FreeGroup (ZMod p)) := Subgroup.closure (FreeGroup.of '' {j}ᶜ)

/-- **The gauge** (V3 of the hand proof). -/
theorem gauge_word {l k : Pt p q} {x : ℝ} {v : ℝ → ℂ} {σ : Cl p q} (hk : fl k = fl l)
    (hv : Vrt r K a Z k x v) (h0 : cr r a Z v = 0) (hx : ∃ n : ℤ, Nb {y | y ∈ Th r a Z ∧ ¬ Ld r y
    (a (fl l))} x (θ l + n))
    (hσ : NC r K a θ v σ) {s : ZMod p → Pt p q} (hl : s (fl l) = l) :
    ∃ m n : ℤ, ∃ h ∈ Oth (fl l), proj s σ.w = FreeGroup.of (fl l) ^ m * h * FreeGroup.of (fl l)
        ^ n ∧ (fl σ.k ≠ fl l → m = 0) ∧ (fl σ.k' ≠ fl l → n = 0) := by
  classical
  obtain ⟨N, n₀, N1, N2, N3⟩ := gauge_fun H hk hv h0 hx
  obtain ⟨γ, ⟨hγ, W, hW, W0, W1⟩, hav⟩ := hσ
  replace hW := (rdr_iff H.ex).1 hW
  set j := fl l with hj
  let g : FreeGroup (ZMod p) := FreeGroup.of j
  let w : ℝ → FreeGroup (ZMod p) := fun t => proj s (W t)
  have pl : ∀ i, proj s (FreeGroup.of i) = if s (fl i) = i then FreeGroup.of (fl i) else 1 :=
      fun i => by simp [proj]
  -- the times off the flower
  let S : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ γ t ∉ Flw K j}
  have hSo : Ioo 0 1 ⊆ S := fun t ht => ⟨⟨ht.1.le, ht.2.le⟩, fun h => by
      obtain ⟨i, -, h⟩ := mem_flw.1 h; exact hγ.off t ht i h⟩
  have hSc : IsPreconnected S := by
    refine OrdConnected.isPreconnected ⟨fun t ht t' ht' u hu => ?_⟩
    rcases hu.1.eq_or_lt with rfl | h1
    · exact ht
    rcases hu.2.eq_or_lt with rfl | h2
    · exact ht'
    exact hSo ⟨ht.1.1.trans_lt h1, h2.trans_le ht'.1.2⟩
  have key : ∀ t ∈ S, ∀ᶠ t' in 𝓝[S] t, ∃ h ∈ Oth j, w t' = w t * g ^ (n₀ - N (γ t))
      * h * g ^ (N (γ t') - n₀) := fun t ht => by
    have h1 := (hW t ht.1).filter_mono (nhdsWithin_mono t (fun u (hu : u ∈ S) => hu.1))
    have h2 : Tendsto γ (𝓝[S] t) (𝓝 (γ t)) := (hγ.cont t ht.1).mono_left (nhdsWithin_mono _ fun u
        hu => hu.1)
    have hV : γ t ∉ v '' Ici 0 := fun ⟨u, hu, e⟩ => hav t ht.1 u hu e.symm
    by_cases ho : ∃ i, On r θ i (γ t)
    swap
    · push Not at ho
      filter_upwards [h1, h2.eventually (N1 _ ht.2 hV (ho l))] with t' h3 h4
      refine ⟨1, one_mem _, ?_⟩
      simp only [w]; rw [h3.2 ho, h4]; group
    obtain ⟨i, hi⟩ := ho
    by_cases hil : i = l
    · subst hil
      filter_upwards [h1, h2.eventually (N2 _ hi)] with t' h3 h4
      refine ⟨1, one_mem _, ?_⟩
      simp only [w]; rw [h3.1 i hi]
      by_cases h5 : Pl r θ i (γ t')
      · rw [ite_eq_left h5, h4.1 h5, map_mul, pl, ite_eq_left hl]; simp only [g, hj]; group
      · rw [ite_eq_right h5, h4.2 h5]; group
    · have hn : ¬ On r θ l (γ t) := fun h => hil (H.on_inj hi h)
      filter_upwards [h1, h2.eventually (N1 _ ht.2 hV hn)] with t' h3 h4
      have h6 : w t' = w t ∨ (s (fl i) = i ∧ w t' = w t * FreeGroup.of (fl i)) := by
        simp only [w]; rw [h3.1 i hi]
        split_ifs
        · rw [map_mul, pl]; split_ifs with h7
          · exact Or.inr ⟨h7, rfl⟩
          · left; rw [mul_one]
        · exact Or.inl rfl
      rcases h6 with h6 | ⟨h6, h7⟩
      · exact ⟨1, one_mem _, by rw [h6, h4]; group⟩
      · have h8 : fl i ≠ j := fun e => hil (by rw [← h6, e]; exact hl)
        refine ⟨FreeGroup.of (fl i), Subgroup.subset_closure ⟨_, h8, rfl⟩, ?_⟩
        rw [h7, h4, N3 i h8 _ (Or.inr hi)]; group
  have all : ∀ t ∈ S, ∀ t' ∈ S, ∃ h ∈ Oth j, w t' = w t * g ^ (n₀ - N (γ t)) * h * g ^ (N (γ t')
      - n₀) := fun t ht t' ht' =>
    hSc.induction₂ (fun t t' => ∃ h ∈ Oth j, w t' = w t * g ^ (n₀ - N (γ t)) * h * g ^ (N (γ t')
        - n₀)) key
      (fun _ _ _ _ _ _ ⟨h, hh, e⟩ ⟨h', hh', e'⟩ => ⟨h * h', mul_mem hh hh', by rw [e', e]; group⟩)
          (fun _ _ _ _ ⟨h, hh, e⟩ => ⟨h⁻¹, inv_mem hh, by rw [e]; group⟩) ht ht'
  -- the two ends
  have ends : ∀ e ∈ Icc (0 : ℝ) 1, ∀ i, γ e ∈ K i → e ∈ closure (Ioo (0 : ℝ) 1) → ∃ t ∈ S, w t =
      w e ∧ (fl i ≠ j → N (γ t) = n₀) := fun e he i hi hc => by
    by_cases h1 : fl i = j
    · have h2 : ∀ᶠ t in 𝓝[Icc 0 1] e, W t = W e := by
        filter_upwards [hW e he] with t ht
        exact ht.2 fun m ⟨u, hu, h3⟩ => ray_fill H _ hu (H.sub i (h3 ▸ hi))
      have : (𝓝[Ioo (0 : ℝ) 1] e).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hc
      obtain ⟨t, h3, h4⟩ := ((h2.filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self)).and
          self_mem_nhdsWithin).exists
      exact ⟨t, hSo h4, by simp only [w]; rw [h3], fun h => absurd h1 h⟩
    · exact ⟨e, ⟨he, flw_disj H h1 hi⟩, rfl, fun _ => N3 i h1 _ (Or.inl hi)⟩
  have cl : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨t, ht, e1, e2⟩ := ends 0 m0 σ.k hγ.start (cl ▸ m0)
  obtain ⟨t', ht', e3, e4⟩ := ends 1 m1 σ.k' hγ.stop (cl ▸ m1)
  obtain ⟨h, hh, e5⟩ := all t ht t' ht'
  refine ⟨n₀ - N (γ t), N (γ t') - n₀, h, hh, ?_, fun h => by rw [e2 h, sub_self],
      fun h => by rw [e4 h, sub_self]⟩
  have e6 : w 0 = 1 := by simp only [w]; rw [W0, map_one]
  have e7 : w 1 = proj s σ.w := by simp only [w]; rw [W1]
  rw [e1, e6, one_mul] at e5
  rw [← e7, ← e3, e5]

end
end MLC.Ga
