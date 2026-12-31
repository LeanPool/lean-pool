/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WzH

/-!
# Waves, E6, part E: the index of a curve that is seen at two times

**`index`**: one curve of the plane, lifted at the time 0 (period 1) and at the time 1 (period at
least 2), that starts at least 5 turns away from the mark 0: in the strip of `S` it passes from
one side of the interval between the marks of `θ₂`
and `θ₁` to the other. All is in the plane; the towers come in `MLC/WzK.lean`.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Wz
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Delay MLC.FinOrb MLC.Rg MLC.Wy MLC.Wv
open MLC.HC MLC.StarRot MLC.Lit
open MLC.Prim (fill)
open MLC.Btt (Rb)

variable {c : ℂ}

section shift
variable {E : Set ℂ} {q : ℂ → ℂ} {h : ℝ} {Λ : ℝ → ℝ → ℂ} (L : La c E q h Λ)
include L

lemma off_shift {θ : ℝ} {V : Set ℂ} (hV : V ⊆ S h \ Λ θ '' Ioo 0 1) (n : ℤ) :
    (fun z => z + (n : ℂ)) '' V ⊆ S h \ Λ (θ - n) '' Ioo 0 1 :=
  by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨add_int_mem (hV hz).1 n, fun ⟨s, hs, e⟩ => (hV hz).2 ⟨s, hs, ?_⟩⟩
  have := L.per_int θ (-n) hs
  push_cast at this
  rw [← sub_eq_add_neg, e] at this
  linear_combination -this

lemma ray_shift {θ s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (n : ℤ) : Λ (θ - n) s = Λ θ s + n := by
  have := L.per_int θ (-n) hs
  push_cast at this
  rw [sub_eq_add_neg, this]; ring

lemma rt_shift {θ : ℝ} {z : ℂ} (hz : z ∈ Rt h Λ θ) (n : ℤ) : z + n ∈ Rt h Λ (θ - n) :=
  by
  obtain ⟨V, v1, v2, v3, θ', h1, s, hs, v4⟩ := hz
  exact
    ⟨_, off_shift L v1 n, v2.image _ (by fun_prop), mem_image_of_mem _ v3, θ' - n, by
      linarith, s, hs, by rw [ray_shift L hs]; exact mem_image_of_mem _ v4⟩

lemma lf_shift {θ : ℝ} {z : ℂ} (hz : z ∈ Lf h Λ θ) (n : ℤ) : z + n ∈ Lf h Λ (θ - n) :=
  by
  obtain ⟨V, v1, v2, v3, θ', h1, s, hs, v4⟩ := hz
  exact
    ⟨_, off_shift L v1 n, v2.image _ (by fun_prop), mem_image_of_mem _ v3, θ' - n, by
      linarith, s, hs, by rw [ray_shift L hs]; exact mem_image_of_mem _ v4⟩
end shift

/-- the sides seen through an inclusion -/
lemma pull_rt {E E' : Set ℂ} {q q' : ℂ → ℂ} {h h' : ℝ} {Λ Λ' : ℝ → ℝ → ℂ} (L : La c E q h Λ)
    (L' : La c E' q' h' Λ') {θ m m' : ℝ} (hm : Tendsto (Λ θ) (𝓝[>] 0) (𝓝 (m : ℂ)))
    (hm' : Tendsto (Λ' θ) (𝓝[>] 0) (𝓝 (m' : ℂ))) {μ : ℂ → ℂ}
    (h1 : ∀ s ∈ Ioo (0 : ℝ) 1, μ (Λ θ s) = Λ' θ s) (h3 : MapsTo μ (Lf h Λ θ) (Lf h' Λ' θ))
    {z : ℂ} (hz : z ∈ S h) (hr : μ z ∈ Rt h' Λ' θ) : z ∈ Rt h Λ θ :=
  by
  have h4 : z ∈ S h \ Λ θ '' Ioo 0 1 :=
    ⟨hz, by rintro ⟨s, hs, rfl⟩; rw [h1 s hs] at hr; exact (rt_sub hr).2 ⟨s, hs, rfl⟩⟩
  rw [← (L.sides hm).2.2.2.1] at h4
  exact h4.resolve_right fun h5 => disjoint_left.1 (L'.sides hm').2.2.1 hr (h3 h5)

lemma pull_lf {E E' : Set ℂ} {q q' : ℂ → ℂ} {h h' : ℝ} {Λ Λ' : ℝ → ℝ → ℂ} (L : La c E q h Λ)
    (L' : La c E' q' h' Λ') {θ m m' : ℝ} (hm : Tendsto (Λ θ) (𝓝[>] 0) (𝓝 (m : ℂ)))
    (hm' : Tendsto (Λ' θ) (𝓝[>] 0) (𝓝 (m' : ℂ))) {μ : ℂ → ℂ}
    (h1 : ∀ s ∈ Ioo (0 : ℝ) 1, μ (Λ θ s) = Λ' θ s) (h3 : MapsTo μ (Rt h Λ θ) (Rt h' Λ' θ))
    {z : ℂ} (hz : z ∈ S h) (hr : μ z ∈ Lf h' Λ' θ) : z ∈ Lf h Λ θ :=
  by
  have h4 : z ∈ S h \ Λ θ '' Ioo 0 1 :=
    ⟨hz, by rintro ⟨s, hs, rfl⟩; rw [h1 s hs] at hr; exact (lf_sub hr).2 ⟨s, hs, rfl⟩⟩
  rw [← (L.sides hm).2.2.2.1] at h4
  exact h4.resolve_left fun h5 => disjoint_left.1 (L'.sides hm').2.2.1 (h3 h5) hr

/-- the outer region of a pair of rays of `S`, with the hypotheses of `La.sector` -/
lemma outer {SS : Set ℂ} {z z' : ℂ} {θ₁ θ₂ : ℝ} (R : Rg2 c SS z z' θ₁ θ₂) :
    Rg2 c SS z' z (θ₂ - 1) θ₁ :=
  ⟨R.hc, R.cpt, R.conn, R.full, R.sub, R.hz', R.hz, by
    have := (dynM R.hc).ld_add (-1) R.l'; push_cast at this; rwa [sub_eq_add_neg],
    R.l, by linarith [R.lt1], by linarith [R.lt]⟩

/-- `La.sector` for a region -/
theorem sec_rgn {E : Set ℂ} {q : ℂ → ℂ} {h : ℝ} {Λ : ℝ → ℝ → ℂ} (L : La c E q h Λ)
    {z z' : ℂ} {θ₁ θ₂ m₁ m₂ : ℝ} (R : Rg2 c E z z' θ₁ θ₂)
    (h1 : Tendsto (Λ θ₁) (𝓝[>] 0) (𝓝 (m₁ : ℂ))) (h2 : Tendsto (Λ θ₂) (𝓝[>] 0) (𝓝 (m₂ : ℂ)))
    {Z : Set ℂ} (hZ : IsPreconnected Z) (hZS : Z ⊆ S h)
    (hq : MapsTo q Z (Rgn c E z z' θ₁ θ₂)) (hZn : Z.Nonempty) :
    ∃ k : ℤ, Z ⊆ Lf h Λ (θ₁ + k) ∩ Rt h Λ (θ₂ + k) :=
  by
  have sub : Rgn c E z z' θ₁ θ₂ ⊆ (E ∪ (ry (Rb c) z θ₁ ∪ ry (Rb c) z' θ₂))ᶜ :=
    connectedComponentIn_subset _ _
  refine
    L.sector h1 h2 R.lt1 R.isOpen isPreconnected_connectedComponentIn
      (disjoint_left.2 fun w hw hE => sub hw (Or.inl hE))
      (fun s hs hw => sub hw (Or.inr (Or.inl (Or.inr ⟨s, hs, rfl⟩))))
      (fun s hs hw => sub hw (Or.inr (Or.inr (Or.inr ⟨s, hs, rfl⟩)))) ⟨_, 1, one_pos, R.mid⟩
      (fun α s hs hw => ?_) hZ hZS hq hZn
  by_contra! hcon
  exact R.ray hcon hs hw

/-- a curve that ends on the left of the mark is on the left side near its end -/
lemma rt_end' {E : Set ℂ} {q : ℂ → ℂ} {h : ℝ} {Λ : ℝ → ℝ → ℂ} (L : La c E q h Λ) {θ m x : ℝ}
    (hm : Tendsto (Λ θ) (𝓝[>] 0) (𝓝 (m : ℂ))) {α : Type*} {F : Filter α} {g : α → ℂ}
    (hg : Tendsto g F (𝓝 (x : ℂ))) (h1 : ∃ᶠ s in F, g s ∉ Lf h Λ θ)
    (hS : ∀ᶠ s in F, g s ∈ S h) : m ≤ x :=
  by
  by_contra! hx
  obtain ⟨s, h2, h3⟩ :=
    (h1.and_eventually
        ((tendsto_nhdsWithin_iff.2 ⟨hg, hS⟩).eventually
          ((L.sides hm).2.2.2.2.2 x hx))).exists
  exact h2 h3

/-- the largest integer that is smaller than `x ≥ 5` -/
lemma below {x : ℝ} (hx : 5 ≤ x) : ∃ n₀ : ℕ, 4 ≤ n₀ ∧ (n₀ : ℝ) < x ∧ x ≤ n₀ + 1 := by
  have h1 : 5 ≤ ⌈x⌉₊ := by have := Nat.le_ceil x; exact_mod_cast hx.trans this
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  have h3 := Nat.le_ceil x
  have h4 : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = ⌈x⌉₊ - 1 := by rw [Nat.cast_sub (by omega)]; simp
  exact ⟨⌈x⌉₊ - 1, by omega, by rw [h4]; linarith, by rw [h4]; linarith⟩

/--
**the closed outer region**: a connected set of the strip over the outer region and the ray `θ₁`,
that meets the sector `j`, is in the closed sector `j`
-/
theorem sec_cl {E : Set ℂ} {q : ℂ → ℂ} {h : ℝ} {Λ : ℝ → ℝ → ℂ} (L : La c E q h Λ) {z z' : ℂ}
    {θ₁ θ₂ : ℝ} (R : Rg2 c E z z' θ₁ θ₂) {Z : Set ℂ} (hZ : IsPreconnected Z) (hZS : Z ⊆ S h)
    (hq : ∀ x ∈ Z, q x ∈ Rgn c E z' z (θ₂ - 1) θ₁ ∨ ∃ s > 0, q x = Rb c θ₁ s) {j : ℤ}
    (hj : (Z ∩ (Lf h Λ (θ₂ - 1 + j) ∩ Rt h Λ (θ₁ + j))).Nonempty) :
    ∀ x ∈ Z, x ∈ Lf h Λ (θ₂ - 1 + j) ∧ x ∉ Lf h Λ (θ₁ + j) :=
  by
  obtain ⟨m₁, M1⟩ := L.exists_mk R.hz R.l
  obtain ⟨m₂, M2⟩ := L.exists_mk R.hz' (outer R).l
  have O1 := fun k : ℤ => L.sides (L.mark_add M1 k)
  have O2 := fun k : ℤ =>
    L.sides
      (L.mark_add M2 k)
        -- each point is in a closed sector
  have pt :
    ∀ x ∈ Z,
      ∃ k : ℤ,
        x ∈ Lf h Λ (θ₂ - 1 + k) ∧ x ∈ Rt h Λ (θ₂ - 1 + (k + 1 : ℤ)) ∧ x ∉ Lf h Λ (θ₁ + k) :=
    fun x hx => by
    rcases hq x hx with h1 | ⟨s, s0, h1⟩
    · obtain ⟨k, hk⟩ :=
        sec_rgn L (outer R) M2 M1 isPreconnected_singleton (singleton_subset_iff.2 (hZS hx))
          (mapsTo_singleton.2 h1) (singleton_nonempty _)
      have hk := hk rfl
      exact
        ⟨k, hk.1, L.rt_mono (L.mark_add M1 k) (by push_cast; linarith [R.lt]) hk.2,
          fun h2 => disjoint_left.1 (O1 k).2.2.1 hk.2 h2⟩
    · have hs : s ∈ Ioo (0 : ℝ) 1 :=
        ⟨s0, (rb_om R.hc θ₁ s0).1 (h1 ▸ (L.dsk.ac.maps (hZS hx)).1)⟩
      obtain ⟨k, rfl⟩ := L.ovr hs (hZS hx) h1
      exact
        ⟨k, L.ray_lf hs (by linarith [R.lt1]), L.ray_rt hs (by push_cast; linarith [R.lt]),
          fun h2 => (lf_sub h2).2 ⟨s, hs, rfl⟩⟩
  have dj :
    ∀ {k i : ℤ} {x : ℂ},
      x ∈ Rt h Λ (θ₂ - 1 + (k + 1 : ℤ)) → x ∈ Lf h Λ (θ₂ - 1 + i) → ¬k < i :=
    fun {k i x} h1 h2 hl =>
    by
    have h3 : ((k + 1 : ℤ) : ℝ) ≤ i := by exact_mod_cast hl
    exact
      disjoint_left.1 (O2 i).2.2.1 (L.rt_mono (L.mark_add M2 (k + 1)) (by linarith) h1) h2
  have uq :
    ∀ {k i : ℤ} {x : ℂ},
      x ∈ Lf h Λ (θ₂ - 1 + k) →
        x ∈ Rt h Λ (θ₂ - 1 + (k + 1 : ℤ)) →
          x ∈ Lf h Λ (θ₂ - 1 + i) → x ∈ Rt h Λ (θ₂ - 1 + (i + 1 : ℤ)) → k = i :=
    fun h1 h2 h3 h4 => le_antisymm (not_lt.1 (dj h4 h1)) (not_lt.1 (dj h2 h3))
  have op : ∀ k : ℤ, IsOpen (Lf h Λ (θ₂ - 1 + k) ∩ Rt h Λ (θ₂ - 1 + (k + 1 : ℤ))) :=
    fun k => (O2 k).2.1.inter (O2 (k + 1)).1
  obtain ⟨x₀, hx₀, h1, h2⟩ := hj
  have h2' : x₀ ∈ Rt h Λ (θ₂ - 1 + (j + 1 : ℤ)) :=
    L.rt_mono (L.mark_add M1 j) (by push_cast; linarith [R.lt]) h2
  have key : Z ⊆ Lf h Λ (θ₂ - 1 + j) ∩ Rt h Λ (θ₂ - 1 + (j + 1 : ℤ)) :=
    by
    refine
      hZ.subset_left_of_subset_union (op j)
        (isOpen_biUnion fun k (_ : k ∈ {k : ℤ | k ≠ j}) => op k)
        (disjoint_iUnion₂_right.2 fun k hk =>
          disjoint_left.2 fun x hx hx' => hk (uq hx'.1 hx'.2 hx.1 hx.2))
        (fun x hx => ?_) ⟨x₀, hx₀, h1, h2'⟩
    obtain ⟨k, k1, k2, -⟩ := pt x hx
    by_cases h3 : k = j
    exacts [.inl (h3 ▸ ⟨k1, k2⟩),
      .inr (mem_biUnion (show k ∈ {k : ℤ | k ≠ j} from h3) ⟨k1, k2⟩)]
  intro x hx
  obtain ⟨k, k1, k2, k3⟩ := pt x hx
  obtain rfl := uq k1 k2 (key hx).1 (key hx).2
  exact ⟨k1, k3⟩

section index
variable {SS FF II : Set ℂ} {qS qF qI : ℂ → ℂ} {hS hF hI : ℝ} {ΛS ΛF ΛI : ℝ → ℝ → ℂ}
  {z z' : ℂ} {θ₁ θ₂ : ℝ} {h : ℝ} {G₀ G₁ μ₀ μ₁ : ℂ → ℂ} {β₀ β₁ : ℝ ≃o ℝ} {k₁ : ℕ}
  {N₀ N₁ : Set ℂ} {a₀ ξ₀ ξ u v : ℝ} {g₀ g₁ kk w : ℝ → ℂ} {Q : Set ℝ}

private lemma trace_sector {G ν : ℂ → ℂ} {g : ℝ → ℂ} {N : Set ℂ}
    (LS : La c SS qS hS ΛS) (R : Rg2 c SS z z' θ₁ θ₂)
    (hνc : ContinuousOn ν (S h)) (hνS : MapsTo ν (S h) (S hS))
    (hν : ∀ x ∈ S h, qS (ν x) = G x) (hg : ContinuousOn g (Ioo 0 1))
    (hgS : MapsTo g (Ioo 0 1) (S h))
    (hgW : ∀ y ∈ Ioo (0 : ℝ) 1,
      G (g y) ∈ Rgn c SS z' z (θ₂ - 1) θ₁ ∨ ∃ t > 0, G (g y) = Rb c θ₁ t)
    (hgN : ∃ y ∈ Ioo (0 : ℝ) 1, g y ∈ N) {j : ℤ}
    (hN : ν '' N ⊆ Lf hS ΛS (θ₂ - 1 + j) ∩ Rt hS ΛS (θ₁ + j)) :
    ∀ y ∈ Ioo (0 : ℝ) 1, ν (g y) ∈ Lf hS ΛS (θ₂ - 1 + j) ∧
      ν (g y) ∉ Lf hS ΛS (θ₁ + j) := by
  obtain ⟨y, hy, hyN⟩ := hgN
  have htrace := sec_cl LS R (Z := (fun y => ν (g y)) '' Ioo 0 1)
    (isPreconnected_Ioo.image _ (hνc.comp hg hgS))
    (image_subset_iff.2 fun t ht => hνS (hgS ht))
    (by
      rintro _ ⟨t, ht, rfl⟩
      rw [hν _ (hgS ht)]
      exact hgW t ht)
    ⟨ν (g y), ⟨y, hy, rfl⟩, hN (mem_image_of_mem _ hyN)⟩
  exact fun t ht => htrace _ ⟨t, ht, rfl⟩

private lemma sector_index_unique (LS : La c SS qS hS ΛS) (hlt : θ₁ < θ₂) {m₁ m₂ : ℝ}
    (S1 : Tendsto (ΛS θ₁) (𝓝[>] 0) (𝓝 (m₁ : ℂ)))
    (S2 : Tendsto (ΛS (θ₂ - 1)) (𝓝[>] 0) (𝓝 (m₂ : ℂ))) {k j : ℤ} {x : ℂ}
    (hk : x ∈ Lf hS ΛS (θ₂ - 1 + k) ∩ Rt hS ΛS (θ₁ + k))
    (hj : x ∈ Lf hS ΛS (θ₂ - 1 + j) ∩ Rt hS ΛS (θ₁ + j)) : k = j := by
  have key : ∀ {k j : ℤ}, x ∈ Rt hS ΛS (θ₁ + k) → x ∈ Lf hS ΛS (θ₂ - 1 + j) → ¬k < j :=
    fun {k j} h1 h2 hl => by
      have h3 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hl
      exact disjoint_left.1 (LS.sides (LS.mark_add S2 j)).2.2.1
        (LS.rt_mono (LS.mark_add S1 k) (by linarith) h1) h2
  exact le_antisymm (not_lt.1 (key hj.2 hk.1)) (not_lt.1 (key hk.2 hj.1))

/-- a curve that starts at least `n₀` turns after the mark: the bounds for its two ends -/
private lemma end_bounds_of_right (P0 : Pl qF hF G₀ h μ₀ β₀ 1) (P1 : Pl qI hI G₁ h μ₁ β₁ k₁)
    (hk₁ : 2 ≤ k₁) {p r : ℝ} {j₀ j₁ : ℤ} (hp : p - j₀ ≤ β₀ a₀) (hr : β₁ a₀ < r - (j₁ - 1 : ℤ))
    (hξ : ξ - ξ₀ ≤ 1) {n₀ : ℕ} (k1 : 4 ≤ n₀) (k2 : (n₀ : ℝ) < ξ₀ - a₀)
    (k3 : ξ₀ - a₀ ≤ n₀ + 1) :
    p - ((j₀ - n₀ : ℤ) : ℝ) < β₀ ξ₀ ∧ β₁ ξ < r - ((j₁ - n₀ : ℤ) : ℝ) := by
  have k1' : (4 : ℝ) ≤ n₀ := by exact_mod_cast k1
  have h9 : ((n₀ - 1 : ℕ) : ℝ) = n₀ - 1 := by rw [Nat.cast_sub (by omega)]; simp
  constructor
  · have h7 := P0.eq_int a₀ n₀
    have h8 : β₀ (a₀ + n₀ * (1 : ℕ)) < β₀ ξ₀ := β₀.strictMono (by push_cast; linarith)
    push_cast at h7 h8 ⊢; linarith
  · have h7 := P1.up hk₁ a₀ (n₀ - 1)
    have h8 : β₁ ξ ≤ β₁ (a₀ + (n₀ - 1 : ℕ) * (2 : ℕ)) := β₁.monotone (by
        rw [h9]; push_cast; linarith)
    rw [h9] at h7 h8; push_cast at h7 h8 hr ⊢; linarith

/-- a curve that starts at least `n₀` turns before the mark: the bounds for its two ends -/
private lemma end_bounds_of_left (P0 : Pl qF hF G₀ h μ₀ β₀ 1) (P1 : Pl qI hI G₁ h μ₁ β₁ k₁)
    (hk₁ : 2 ≤ k₁) {p r : ℝ} {j₀ j₁ : ℤ} (hp : β₀ a₀ ≤ p - (j₀ - 1 : ℤ)) (hr : r - j₁ < β₁ a₀)
    (hξ : -1 ≤ ξ - ξ₀) {n₀ : ℕ} (k1 : 4 ≤ n₀) (k2 : (n₀ : ℝ) < a₀ - ξ₀)
    (k3 : a₀ - ξ₀ ≤ n₀ + 1) :
    β₀ ξ₀ < p - ((j₀ - 1 + n₀ : ℤ) : ℝ) ∧ r - ((j₁ - 1 + n₀ : ℤ) : ℝ) < β₁ ξ := by
  have k1' : (4 : ℝ) ≤ n₀ := by exact_mod_cast k1
  have h9 : ((n₀ - 1 : ℕ) : ℝ) = n₀ - 1 := by rw [Nat.cast_sub (by omega)]; simp
  constructor
  · have h7 := P0.eq_int (a₀ - n₀) n₀
    have h8 : β₀ ξ₀ < β₀ (a₀ - n₀) := β₀.strictMono (by linarith)
    rw [show a₀ - (n₀ : ℝ) + n₀ * (1 : ℕ) = a₀ by push_cast; ring] at h7
    push_cast at h7 hp ⊢; linarith
  · have h7 := P1.down hk₁ a₀ (n₀ - 1)
    have h8 : β₁ (a₀ - (n₀ - 1 : ℕ) * (2 : ℕ)) ≤ β₁ ξ := β₁.monotone (by
        rw [h9]; push_cast; linarith)
    rw [h9] at h7 h8; push_cast at h7 h8 hr ⊢; linarith

/-- **The index.** `kk`: the curve in the strip at the time 0, `w`: its part over `(u, v)` in the
strip at the time 1; `N₀`, `N₁`: the points of these strips near the far island; `Q`: the times in
`(v, 1)` at which the curve is in the far island. -/
theorem index (LS : La c SS qS hS ΛS) (LF : La c FF qF hF ΛF) (LI : La c II qI hI ΛI) (hSF : SS ⊆
    FF) (hSI : SS ⊆ II) (R : Rg2 c SS z z' θ₁ θ₂) (P0 : Pl qF hF G₀ h μ₀ β₀ 1) (P1 : Pl qI hI G₁ h
    μ₁ β₁ k₁) (hk₁ : 2 ≤ k₁) (n0 : IsPreconnected N₀) (n0' : N₀ ⊆ S h) (n0W : MapsTo G₀ N₀ (Rgn c
    SS z' z (θ₂ - 1) θ₁)) (n1 : IsPreconnected N₁) (n1' : N₁ ⊆ S h) (n1W : MapsTo G₁ N₁ (Rgn c SS
    z' z (θ₂ - 1) θ₁)) (c0 : ContinuousOn g₀ (Ioo 0 1)) (c0' : MapsTo g₀ (Ioo 0 1) (S h)) (c0W : ∀
    y ∈ Ioo (0 : ℝ) 1, G₀ (g₀ y) ∈ Rgn c SS z' z (θ₂ - 1) θ₁ ∨ ∃ s > 0, G₀ (g₀ y) = Rb c θ₁ s)
    (c0s : Tendsto g₀ (𝓝[>] 0) (𝓝 (a₀ : ℂ))) (c0N : ∃ y ∈ Ioo (0 : ℝ) 1, g₀ y ∈ N₀) (c1 :
    ContinuousOn g₁ (Ioo 0 1)) (c1' : MapsTo g₁ (Ioo 0 1) (S h)) (c1W : ∀ y ∈ Ioo (0 : ℝ) 1, G₁
    (g₁ y) ∈ Rgn c SS z' z (θ₂ - 1) θ₁ ∨ ∃ s > 0, G₁ (g₁ y) = Rb c θ₁ s) (c1s : Tendsto g₁ (𝓝[>]
    0) (𝓝 (a₀ : ℂ))) (c1N : ∃ y ∈ Ioo (0 : ℝ) 1, g₁ y ∈ N₁) (st : ∀ m : ℝ, ∀ j : ℤ, (Tendsto (ΛI
    θ₁) (𝓝[>] 0) (𝓝 (m : ℂ)) ∨ Tendsto (ΛI θ₂) (𝓝[>] 0) (𝓝 (m : ℂ))) → β₁ a₀ ≠ m + j) (hk :
    ContinuousOn kk (Ioo 0 1)) (hk' : MapsTo kk (Ioo 0 1) (S h)) (hks : Tendsto kk (𝓝[>] 0) (𝓝 (ξ₀
    : ℂ))) (hkN : ∀ᶠ y in 𝓝[<] (1 : ℝ), kk y ∈ N₀) (u0 : 0 ≤ u) (uv : u < v) (v1 : v ≤ 1) (hw :
    ContinuousOn w (Ioo u v)) (hw' : MapsTo w (Ioo u v) (S h)) (hws : Tendsto w (𝓝[>] u) (𝓝 (ξ :
    ℂ))) (hwN : ∀ᶠ y in 𝓝[<] v, w y ∈ N₁) (hwk : ∀ y ∈ Ioo u v, G₁ (w y) = G₀ (kk y)) (hQc : ∀ s ∈
    Ioo (0 : ℝ) 1, s ∈ closure Q → s ∈ Q) (hQW : ∀ y ∈ Q, y ∈ Ioo (0 : ℝ) 1 ∧ G₀ (kk y) ∈ Rgn c SS
    z' z (θ₂ - 1) θ₁) (hv : v < 1 → v ∈ Q) (hR : ∀ y ∈ Ioo v 1, y ∉ Q → ∃ r r', y ∈ Ioo r r' ∧ v ≤
    r ∧ r' ≤ 1 ∧ r ∈ Q ∧ (r' < 1 → r' ∈ Q) ∧ Disjoint (Ioo r r') Q ∧ ∃ w' : ℝ → ℂ, ContinuousOn w'
    (Ioo r r') ∧ MapsTo w' (Ioo r r') (S h) ∧ (∀ t ∈ Ioo r r', G₁ (w' t) = G₀ (kk t)) ∧ (∀ᶠ t in
    𝓝[>] r, w' t ∈ N₁) ∧ ∀ᶠ t in 𝓝[<] r', w' t ∈ N₁) (hξ : |ξ - ξ₀| ≤ 1) (hξ₀ : a₀ + 5 ≤ ξ₀ ∨ ξ₀ ≤
    a₀ - 5) : ∃ H : ℝ → ℂ, ContinuousOn H (Ioo 0 1) ∧ MapsTo H (Ioo 0 1) (S hS) ∧ (∀ y ∈ Ioo (0 :
    ℝ) 1, qS (H y) = G₀ (kk y)) ∧ ∃ n : ℤ, ((∀ᶠ y in 𝓝[>] (0 : ℝ), H y ∈ Rt hS ΛS (θ₁ + n)) ∧ ∀ᶠ y
    in 𝓝[>] u, H y ∈ Lf hS ΛS (θ₂ + n)) ∨ ((∀ᶠ y in 𝓝[>] (0 : ℝ), H y ∈ Lf hS ΛS (θ₂ + n)) ∧ ∀ᶠ y
    in 𝓝[>] u, H y ∈ Rt hS ΛS (θ₁ + n)) := by
  have R' := outer R
  obtain ⟨μF, f1, f2, f3, f4, f5, f6, f7⟩ := side_mono LF LS hSF
  obtain ⟨μI, i1, i2, i3, i4, i5, i6, i7⟩ := side_mono LI LS hSI
  -- the marks
  obtain ⟨s₁, S1⟩ := LS.exists_mk R.hz R.l
  obtain ⟨s₂, S2⟩ := LS.exists_mk R.hz' R.l'
  obtain ⟨p₁, F1⟩ := LF.exists_mk (hSF R.hz) R.l
  obtain ⟨p₂, F2⟩ := LF.exists_mk (hSF R.hz') R.l'
  obtain ⟨r₁, I1⟩ := LI.exists_mk (hSI R.hz) R.l
  obtain ⟨r₂, I2⟩ := LI.exists_mk (hSI R.hz') R.l'
  have ang : ∀ k : ℤ, θ₂ - 1 + k = θ₂ + (k - 1 : ℤ) := fun k => by push_cast; ring
  have S2' : Tendsto (ΛS (θ₂ - 1)) (𝓝[>] 0) (𝓝 ((s₂ + 1 : ℝ) : ℂ)) :=
      by have := LS.mark_add S2 (-1); push_cast at this ⊢; rwa [←
      sub_eq_add_neg, sub_neg_eq_add] at this
  -- the sectors
  let sec : ℤ → Set ℂ := fun k => Lf hS ΛS (θ₂ - 1 + k) ∩ Rt hS ΛS (θ₁ + k)
  have secO : ∀ k, IsOpen (sec k) := fun k => (LS.sides (LS.mark_add S2' k)).2.1.inter (LS.sides
      (LS.mark_add S1 k)).1
  have secU : ∀ {k j : ℤ} {x : ℂ}, x ∈ sec k → x ∈ sec j → k = j :=
    fun h1 h2 => sector_index_unique LS R.lt S1 S2' h1 h2
  have secA : ∀ {k : ℤ} {x : ℂ}, x ∈ sec k → ∀ n : ℤ, x + n ∈ sec (k - n) := fun {k x} hx n => by
    refine ⟨?_, ?_⟩
    · have := lf_shift LS hx.1 n; rwa [show θ₂ - 1 + (k : ℝ) - n = θ₂ - 1 + ((k - n : ℤ) : ℝ)
        by push_cast; ring] at this
    · have := rt_shift LS hx.2 n; rwa [show θ₁ + (k : ℝ) - n = θ₁ + ((k - n : ℤ) : ℝ)
        by push_cast; ring] at this
  have secE : ∀ Z : Set ℂ, IsPreconnected Z → Z ⊆ S hS → MapsTo qS Z (Rgn c SS z' z (θ₂ - 1) θ₁)
      → Z.Nonempty → ∃ k, Z ⊆ sec k := fun Z h1 h2 h3 h4 => sec_rgn LS R' S2' S1 h1 h2 h3 h4
  -- the two lifts to the strip of `S`
  let ν₀ : ℂ → ℂ := fun x => μF (μ₀ x)
  let ν₁ : ℂ → ℂ := fun x => μI (μ₁ x)
  have a1 : ContinuousOn ν₀ (S h) := f1.continuousOn.comp P0.hol.continuousOn P0.maps
  have b1 : ContinuousOn ν₁ (S h) := i1.continuousOn.comp P1.hol.continuousOn P1.maps
  have a2 : MapsTo ν₀ (S h) (S hS) := fun x hx => f2 (P0.maps hx)
  have b2 : MapsTo ν₁ (S h) (S hS) := fun x hx => i2 (P1.maps hx)
  have a3 : ∀ x ∈ S h, qS (ν₀ x) = G₀ x := fun x hx => by
    change qS (μF (μ₀ x)) = G₀ x
    rw [f3 _ (P0.maps hx), P0.eq x hx]
  have b3 : ∀ x ∈ S h, qS (ν₁ x) = G₁ x := fun x hx => by
    change qS (μI (μ₁ x)) = G₁ x
    rw [i3 _ (P1.maps hx), P1.eq x hx]
  -- the numbers of the far island
  obtain ⟨j₀, J0⟩ := secE (ν₀ '' N₀) (n0.image _ (a1.mono n0')) (image_subset_iff.2 fun x hx
      => a2 (n0' hx)) (by rintro _ ⟨x, hx, rfl⟩; rw [a3 x (n0' hx)]; exact n0W hx)
      (by obtain ⟨y, -, h1⟩ := c0N; exact ⟨_, mem_image_of_mem _ h1⟩)
  obtain ⟨j₁, J1⟩ := secE (ν₁ '' N₁) (n1.image _ (b1.mono n1')) (image_subset_iff.2 fun x hx
      => b2 (n1' hx)) (by rintro _ ⟨x, hx, rfl⟩; rw [b3 x (n1' hx)]; exact n1W hx)
      (by obtain ⟨y, -, h1⟩ := c1N; exact ⟨_, mem_image_of_mem _ h1⟩)
  have T0 := trace_sector LS R a1 a2 a3 c0 c0' c0W c0N J0
  have T1 := trace_sector LS R b1 b2 b3 c1 c1' c1W c1N J1
  have e01 : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  -- the bounds for `a₀`
  have lim0 : ∀ {g : ℝ → ℂ} {F : Filter ℝ} {x : ℝ}, Tendsto g F (𝓝 (x : ℂ)) → (∀ᶠ y in F,
      g y ∈ S h) → Tendsto (fun y => μ₀ (g y)) F (𝓝 (β₀ x : ℂ)) := fun h1 h2 => (P0.lim _).comp
      (tendsto_nhdsWithin_iff.2 ⟨h1, h2⟩)
  have lim1 : ∀ {g : ℝ → ℂ} {F : Filter ℝ} {x : ℝ}, Tendsto g F (𝓝 (x : ℂ)) → (∀ᶠ y in F,
      g y ∈ S h) → Tendsto (fun y => μ₁ (g y)) F (𝓝 (β₁ x : ℂ)) := fun h1 h2 => (P1.lim _).comp
      (tendsto_nhdsWithin_iff.2 ⟨h1, h2⟩)
  have A1 : p₁ - j₀ ≤ β₀ a₀ := rt_end' LF (LF.mark_add F1 j₀) (lim0 c0s (e01.mono fun y hy => c0'
      hy)) (e01.mono fun y hy h1 => (T0 y hy).2 (f7 _ h1)).frequently (e01.mono fun y hy =>
      P0.maps (c0' hy))
  have A2 : β₀ a₀ ≤ p₂ - (j₀ - 1 : ℤ) := LF.lf_end (LF.mark_add F2 (j₀ - 1)) (lim0 c0s (e01.mono
      fun y hy => c0' hy)) (e01.mono fun y hy => pull_lf LF LS (LF.mark_add F2 (j₀ - 1))
      (LS.mark_add S2 (j₀ - 1)) (f4 _) (f6 _) (P0.maps (c0' hy)) (ang j₀ ▸ (T0 y
      hy).1)).frequently (e01.mono fun y hy => P0.maps (c0' hy))
  have B1 : r₁ - j₁ ≤ β₁ a₀ := rt_end' LI (LI.mark_add I1 j₁) (lim1 c1s (e01.mono fun y hy => c1'
      hy)) (e01.mono fun y hy h1 => (T1 y hy).2 (i7 _ h1)).frequently (e01.mono fun y hy =>
      P1.maps (c1' hy))
  have B2 : β₁ a₀ ≤ r₂ - (j₁ - 1 : ℤ) := LI.lf_end (LI.mark_add I2 (j₁ - 1)) (lim1 c1s (e01.mono
      fun y hy => c1' hy)) (e01.mono fun y hy => pull_lf LI LS (LI.mark_add I2 (j₁ - 1))
      (LS.mark_add S2 (j₁ - 1)) (i4 _) (i6 _) (P1.maps (c1' hy)) (ang j₁ ▸ (T1 y
      hy).1)).frequently (e01.mono fun y hy => P1.maps (c1' hy))
  have B1' : r₁ - j₁ < β₁ a₀ := lt_of_le_of_ne B1 fun e => st r₁ (-j₁) (Or.inl I1)
      (by push_cast; linarith)
  have B2' : β₁ a₀ < r₂ - (j₁ - 1 : ℤ) := lt_of_le_of_ne B2 fun e => st r₂ (-(j₁ - 1)) (Or.inr I2)
      (by push_cast at e ⊢; linarith)
  -- the curve
  set H : ℝ → ℂ := fun y => ν₀ (kk y) with hH
  have H1 : ContinuousOn H (Ioo 0 1) := a1.comp hk hk'
  have H2 : MapsTo H (Ioo 0 1) (S hS) := fun y hy => a2 (hk' hy)
  have H3 : ∀ y ∈ Ioo (0 : ℝ) 1, qS (H y) = G₀ (kk y) := fun y hy => a3 _ (hk' hy)
  have Hc : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ {k : ℤ}, H s ∈ sec k → ∀ᶠ y in 𝓝 s, H y ∈ sec k :=
      fun s hs k h1 => (H1.continuousAt (isOpen_Ioo.mem_nhds hs)).eventually ((secO k).mem_nhds h1)
  have Hend : ∀ᶠ y in 𝓝[<] (1 : ℝ), H y ∈ sec j₀ := hkN.mono fun y hy => J0 (mem_image_of_mem _ hy)
  -- two lifts differ by an integer
  have diff : ∀ {r r' : ℝ} {w' : ℝ → ℂ}, r < r' → Ioo r r' ⊆ Ioo 0 1 → ContinuousOn w' (Ioo r r')
      → MapsTo w' (Ioo r r') (S h) → (∀ t ∈ Ioo r r', G₁ (w' t) = G₀ (kk t)) → ∃ m : ℤ,
      ∀ t ∈ Ioo r r', H t = ν₁ (w' t) + m := fun {r r' w'} hr hsub h1 h2 h3 =>
    int_diffX isPreconnected_Ioo (H1.mono hsub) (b1.comp h1 h2) (fun t ht => LS.dsk.fib _ (b2 (h2
        ht)) _ (H2 (hsub ht)) (by rw [b3 _ (h2 ht), H3 t (hsub ht), h3 t ht])) (nonempty_Ioo.2 hr)
  -- at the time `v` the curve is in the sector `j₀`
  have Hv : ∀ᶠ y in 𝓝[<] v, H y ∈ sec j₀ := by
    rcases v1.eq_or_lt with rfl | v1
    · exact Hend
    have hvI : v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, v1⟩
    suffices hb : H v ∈ sec j₀ from (Hc v hvI hb).filter_mono nhdsWithin_le_nhds
    by_contra hbad
    set B : Set ℝ := {y | y ∈ Q ∧ v ≤ y ∧ H y ∉ sec j₀} with hB
    have hBv : v ∈ B := ⟨hv v1, le_rfl, hbad⟩
    obtain ⟨δ, d1, d2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' one_pos).1 Hend
    have hBb : BddAbove B := ⟨1, fun y hy => (hQW y hy.1).1.2.le⟩
    set s := sSup B with hs
    have s1 : v ≤ s := le_csSup hBb hBv
    have s2 : s ≤ max δ v := csSup_le ⟨v, hBv⟩ fun y hy => by
      by_contra! hc
      exact hy.2.2 (d2 ⟨(le_max_left _ _).trans_lt hc, (hQW y hy.1).1.2⟩)
    have s3 : s ∈ Ioo (0 : ℝ) 1 := ⟨hvI.1.trans_le s1, s2.trans_lt (max_lt d1 v1)⟩
    have s4 : s ∈ closure B := csSup_mem_closure ⟨v, hBv⟩ hBb
    have s5 : s ∈ Q := hQc s s3 (closure_mono (show B ⊆ Q from fun y hy => hy.1) s4)
    have s6 : H s ∉ sec j₀ := fun h1 => by
      obtain ⟨y, h2, h3⟩ := (mem_closure_iff_frequently.1 s4).and_eventually (Hc s s3 h1) |>.exists
      exact h2.2.2 h3
    obtain ⟨j, hj⟩ := secE {H s} isPreconnected_singleton (singleton_subset_iff.2 (H2 s3))
        (by rintro _ rfl; rw [H3 s s3]; exact (hQW s s5).2) (singleton_nonempty _)
    have hj : H s ∈ sec j := hj rfl
    have hjj : j ≠ j₀ := fun e => s6 (e ▸ hj)
    have after : ∀ y ∈ Q, s < y → H y ∈ sec j₀ := fun y hy h1 => by
      by_contra h2
      exact absurd (le_csSup hBb (show y ∈ B from ⟨hy, s1.trans h1.le, h2⟩)) (not_le.2 h1)
    obtain ⟨ε, e1, e2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' s3.2).1 (((Hc s s3 hj).filter_mono
        nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT s3.2))
    have e1 : s < ε := e1
    have y0 : (s + ε) / 2 ∈ Ioo s ε := ⟨by linarith, by linarith⟩
    have noQ : ∀ y ∈ Ioo s ε, y ∉ Q := fun y hy hyQ => hjj (secU (e2 hy).1 (after y hyQ hy.1))
    obtain ⟨r, r', k1, k2, k3, k4, k5, k6, w', w1, w2, w3, w4, w5⟩ := hR _ ⟨s1.trans_lt y0.1,
        (e2 y0).2.2⟩ (noQ _ y0)
    clear_value s
    have k7 : r = s := le_antisymm (by
      by_contra! h1
      exact noQ r ⟨h1, k1.1.trans y0.2⟩ k4) (by
      by_contra! h1
      exact disjoint_left.1 k6 ⟨h1, y0.1.trans k1.2⟩ s5)
    subst k7
    have k8 : r < r' := k1.1.trans k1.2
    obtain ⟨m, hm⟩ := diff k8 (Ioo_subset_Ioo s3.1.le k3) w1 w2 w3
    have q1 : j₁ - m = j := by
      obtain ⟨t, t1, t2, t3⟩ := (w4.and (((Hc r s3 hj).filter_mono nhdsWithin_le_nhds).and
          (Ioo_mem_nhdsGT k8))).exists
      refine secU ?_ t2
      rw [hm t t3]; exact secA (J1 (mem_image_of_mem _ t1)) m
    have q2 : ∀ᶠ t in 𝓝[<] r', H t ∈ sec j₀ := by
      rcases k3.eq_or_lt with rfl | h1
      · exact Hend
      · exact (Hc r' ⟨s3.1.trans k8, h1⟩ (after r' (k5 h1) k8)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, t1, t2, t3⟩ := (w5.and (q2.and (Ioo_mem_nhdsLT k8))).exists
    refine hjj (secU ?_ t2)
    rw [hm t t3, ← q1]; exact secA (J1 (mem_image_of_mem _ t1)) m
  obtain ⟨m, hm⟩ := diff uv (Ioo_subset_Ioo u0 v1) hw hw' hwk
  have hmj : j₁ - m = j₀ := by
    obtain ⟨t, t1, t2, t3⟩ := (hwN.and (Hv.and (Ioo_mem_nhdsLT uv))).exists
    refine secU ?_ t2
    rw [hm t t3]; exact secA (J1 (mem_image_of_mem _ t1)) m
  -- the start and the end
  have euv : ∀ᶠ y in 𝓝[>] u, y ∈ Ioo u v := Ioo_mem_nhdsGT uv
  have St := lim0 hks (e01.mono fun y hy => hk' hy)
  have En := lim1 hws (euv.mono fun y hy => hw' hy)
  have St' := tendsto_nhdsWithin_iff.2 ⟨St, e01.mono fun y hy => P0.maps (hk' hy)⟩
  have En' := tendsto_nhdsWithin_iff.2 ⟨En, euv.mono fun y hy => P1.maps (hw' hy)⟩
  have hξ1 := abs_le.1 hξ
  refine ⟨H, H1, H2, H3, ?_⟩
  rcases hξ₀ with h5 | h5
  · obtain ⟨n₀, k1, k2, k3⟩ := below (x := ξ₀ - a₀) (by linarith)
    obtain ⟨h6, h6'⟩ := end_bounds_of_right P0 P1 hk₁ A1 B2' hξ1.2 k1 k2 k3
    refine ⟨j₀ - n₀, Or.inl ⟨?_, ?_⟩⟩
    · filter_upwards [St'.eventually ((LF.sides (LF.mark_add F1 (j₀ - n₀))).2.2.2.2.1 _ h6)]
          with y hy using f6 _ hy
    · filter_upwards [En'.eventually ((LI.sides (LI.mark_add I2 (j₁ - n₀))).2.2.2.2.2 _ h6'), euv]
          with y hy hy'
      have h7 := lf_shift LS (i7 _ hy) m
      rw [hm y hy']
      rwa [show θ₂ + ((j₁ - n₀ : ℤ) : ℝ) - m = θ₂ + ((j₀ - n₀ : ℤ) : ℝ)
          by rw [← hmj]; push_cast; ring] at h7
  · obtain ⟨n₀, k1, k2, k3⟩ := below (x := a₀ - ξ₀) (by linarith)
    obtain ⟨h6, h6'⟩ := end_bounds_of_left P0 P1 hk₁ A2 B1' hξ1.1 k1 k2 k3
    refine ⟨j₀ - 1 + n₀, Or.inr ⟨?_, ?_⟩⟩
    · filter_upwards [St'.eventually ((LF.sides (LF.mark_add F2 (j₀ - 1 + n₀))).2.2.2.2.2 _ h6)]
          with y hy using f7 _ hy
    · filter_upwards [En'.eventually ((LI.sides (LI.mark_add I1 (j₁ - 1 + n₀))).2.2.2.2.1 _ h6'),
          euv] with y hy hy'
      have h7 := rt_shift LS (i6 _ hy) m
      rw [hm y hy']
      rwa [show θ₁ + ((j₁ - 1 + n₀ : ℤ) : ℝ) - m = θ₁ + ((j₀ - 1 + n₀ : ℤ) : ℝ)
          by rw [← hmj]; push_cast; ring] at h7
end index

end MLC.Wz
