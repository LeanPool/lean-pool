/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WzF
public import LeanPool.MandelbrotLocalConnectivity.WyM
public import LeanPool.MandelbrotLocalConnectivity.WzE

/-!
# Waves, E6, part C: the two sides of a lifted ray in the strip of a plane set

`Λ` = the lifts of the rays to the strip of `E` (`La`).

* `Rt θ`, `Lf θ`: the points that are joined, off the lifted ray `Λ θ`, to a lifted ray with a
  smaller, or a larger, angle.
* **`La.sides`**: if `Λ θ` ends at the real point `m`, then both are open and connected, they are
  disjoint and cover the strip without `Λ θ`; the points near a real `x > m` are in `Rt θ`, those
  near `x < m` in `Lf θ`.
* `La.mark_anti`: the marks fall when the angles grow.
* **`side_mono`**: the inclusions of the strips keep the sides.
* **`La.sector`**: a set of the plane between the rays `θ₁ < θ₂ < θ₁ + 1` lifts into the
  translates of `Lf θ₁ ∩ Rt θ₂`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Wz
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Delay MLC.FinOrb MLC.Rg MLC.Wy MLC.Wv
open MLC.HC MLC.StarRot MLC.Lit
open MLC.Prim (fill)
open MLC.Btt (Rb)

variable {c : ℂ} {E : Set ℂ} {q : ℂ → ℂ} {h : ℝ} {Λ : ℝ → ℝ → ℂ}

/--
two continuous functions on a connected set that differ by integers differ by a constant integer
-/
lemma int_diffX {X : Type*} [TopologicalSpace X] {C : Set X} (hC : IsPreconnected C)
    {f g : X → ℂ} (hf : ContinuousOn f C) (hg : ContinuousOn g C)
    (h : ∀ z ∈ C, ∃ n : ℤ, f z = g z + n) (hn : C.Nonempty) :
    ∃ N : ℤ, ∀ z ∈ C, f z = g z + N :=
  by
  obtain ⟨z₀, hz₀⟩ := hn
  obtain ⟨N, hN⟩ := h z₀ hz₀
  refine ⟨N, fun z hz => ?_⟩
  obtain ⟨n, hn⟩ := h z hz
  have h1 : IsPreconnected ((fun z => (f z - g z).re) '' C) :=
    hC.image _ (continuous_re.comp_continuousOn (hf.sub hg))
  have h2 := h1.ordConnected
  have e : ∀ w, ∀ k : ℤ, f w = g w + k → (f w - g w).re = k := fun w k hk => by
    rw [hk]
    simp
  have key : ∀ w ∈ C, ∀ w' ∈ C, ∀ k k' : ℤ, f w = g w + k → f w' = g w' + k' → ¬k < k' :=
    fun w hw w' hw' k k' a b hl =>
    by
    have h3 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hl
    obtain ⟨u, hu, h4⟩ :=
      h2.out ⟨w, hw, e w k a⟩ ⟨w', hw', e w' k' b⟩
        (show (k : ℝ) + 1 / 2 ∈ Icc (k : ℝ) k' from ⟨by linarith, by linarith⟩)
    obtain ⟨j, hj⟩ := h u hu
    have h5 : (j : ℝ) = k + 1 / 2 := by rw [← e u j hj]; exact h4
    have h6 : (k : ℝ) < j := by linarith
    have h7 : (j : ℝ) < k + 1 := by linarith
    have h8 : k < j := by exact_mod_cast h6
    have h9 : j < k + 1 := by exact_mod_cast h7
    omega
  have h3 : n = N :=
    le_antisymm (not_lt.1 (key _ hz₀ _ hz _ _ hN hn)) (not_lt.1 (key _ hz _ hz₀ _ _ hn hN))
  rw [hn, h3]

/-- the points on the right of the lifted ray `θ` -/
def Rt (h : ℝ) (Λ : ℝ → ℝ → ℂ) (θ : ℝ) : Set ℂ :=
  {z |
    ∃ V ⊆ S h \ Λ θ '' Ioo 0 1,
      IsPreconnected V ∧ z ∈ V ∧ ∃ θ' < θ, ∃ s ∈ Ioo (0 : ℝ) 1, Λ θ' s ∈ V}

/-- the points on the left of the lifted ray `θ` -/
def Lf (h : ℝ) (Λ : ℝ → ℝ → ℂ) (θ : ℝ) : Set ℂ :=
  {z |
    ∃ V ⊆ S h \ Λ θ '' Ioo 0 1,
      IsPreconnected V ∧ z ∈ V ∧ ∃ θ' > θ, ∃ s ∈ Ioo (0 : ℝ) 1, Λ θ' s ∈ V}

lemma rt_sub {θ : ℝ} : Rt h Λ θ ⊆ S h \ Λ θ '' Ioo 0 1 := fun _ ⟨_, h1, _, h3, _⟩ => h1 h3

lemma lf_sub {θ : ℝ} : Lf h Λ θ ⊆ S h \ Λ θ '' Ioo 0 1 := fun _ ⟨_, h1, _, h3, _⟩ => h1 h3

/-- a connected set off the lifted ray that meets the right side is in it -/
lemma sub_rt {θ : ℝ} {V : Set ℂ} (h1 : V ⊆ S h \ Λ θ '' Ioo 0 1) (h2 : IsPreconnected V)
    (h3 : (V ∩ Rt h Λ θ).Nonempty) : V ⊆ Rt h Λ θ :=
  by
  obtain ⟨w, hw, W, v1, v2, v3, θ', h4, s, hs, v4⟩ := h3
  exact fun z hz =>
    ⟨V ∪ W, union_subset h1 v1, h2.union w hw v3 v2, .inl hz, θ', h4, s, hs, .inr v4⟩

lemma sub_lf {θ : ℝ} {V : Set ℂ} (h1 : V ⊆ S h \ Λ θ '' Ioo 0 1) (h2 : IsPreconnected V)
    (h3 : (V ∩ Lf h Λ θ).Nonempty) : V ⊆ Lf h Λ θ :=
  by
  obtain ⟨w, hw, W, v1, v2, v3, θ', h4, s, hs, v4⟩ := h3
  exact fun z hz =>
    ⟨V ∪ W, union_subset h1 v1, h2.union w hw v3 v2, .inl hz, θ', h4, s, hs, .inr v4⟩

namespace La

variable (L : La c E q h Λ)
include L

lemma per_int (θ : ℝ) (n : ℤ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : Λ (θ + n) s = Λ θ s - n :=
  by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => have := L.per (θ + n) s hs; push_cast at ih ⊢; rw [← add_assoc, this, ih]; ring
  | pred n ih =>
    have := L.per (θ + (-n - 1)) s hs
    push_cast at ih ⊢
    rw [show θ + (-(n : ℝ) - 1) + 1 = θ + -n by ring, ih] at this; linear_combination -this
/-- different lifted rays do not meet -/
lemma inj {θ θ' s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1)
    (e : Λ θ s = Λ θ' s') : θ = θ' ∧ s = s' :=
  by
  have h1 : Rb c θ s = Rb c θ' s' := by rw [← L.eq θ s hs, e, L.eq θ' s' hs']
  obtain ⟨rfl, n, hn⟩ := (Btt.Rb_inj L.hc hs.1 hs'.1).1 h1
  rw [hn, L.per_int _ _ hs] at e
  have h2 : (n : ℂ) = 0 := by linear_combination e
  rw [hn, Int.cast_eq_zero.1 h2]; simp

/-- a point over a ray is on a lift of it -/
lemma ovr {θ s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {z : ℂ} (hz : z ∈ S h) (e : q z = Rb c θ s) :
    ∃ n : ℤ, z = Λ (θ + n) s :=
  by
  obtain ⟨n, hn⟩ := L.dsk.fib _ (L.mem θ s hs) _ hz (by rw [L.eq θ s hs, e])
  exact ⟨-n, by rw [L.per_int _ _ hs, hn]; push_cast; ring⟩

lemma cont1 (θ : ℝ) : ContinuousOn (Λ θ) (Ioo 0 1) :=
  L.cont.comp (f := fun s => (θ, s)) (by fun_prop) fun _ hs => ⟨mem_univ _, hs⟩

/-- the lifted rays with angles in an interval form a connected set -/
lemma fan_conn {J : Set ℝ} (hJ : IsPreconnected J) :
    IsPreconnected ((fun p : ℝ × ℝ => Λ p.1 p.2) '' (J ×ˢ Ioo 0 1)) :=
  (hJ.prod isPreconnected_Ioo).image _ (L.cont.mono (prod_mono_left (subset_univ _)))

lemma ray_off {θ θ' s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hne : θ' ≠ θ) :
    Λ θ' s ∈ S h \ Λ θ '' Ioo 0 1 :=
  ⟨L.mem _ _ hs, fun ⟨_, h1, h2⟩ => hne (L.inj h1 hs h2).1.symm⟩

lemma ray_rt {θ θ' s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hl : θ' < θ) : Λ θ' s ∈ Rt h Λ θ :=
  ⟨{Λ θ' s}, singleton_subset_iff.2 (L.ray_off hs hl.ne), isPreconnected_singleton, rfl, θ',
    hl, s, hs, rfl⟩

lemma ray_lf {θ θ' s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hl : θ < θ') : Λ θ' s ∈ Lf h Λ θ :=
  ⟨{Λ θ' s}, singleton_subset_iff.2 (L.ray_off hs hl.ne'), isPreconnected_singleton, rfl,
    θ', hl, s, hs, rfl⟩

/-- the right side is connected -/
lemma rt_conn (θ : ℝ) : IsPreconnected (Rt h Λ θ) :=
  by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine
    isPreconnected_of_forall (Λ (θ - 1) (1 / 2)) fun z ⟨V, v1, v2, v3, θ', h1, s, hs, v4⟩ =>
      ?_
  refine
    ⟨V ∪ (fun p : ℝ × ℝ => Λ p.1 p.2) '' (Iio θ ×ˢ Ioo 0 1), ?_,
      .inr ⟨(θ - 1, 1 / 2), ⟨by simp, hhalf⟩, rfl⟩, .inl v3,
      v2.union _ v4 ⟨(θ', s), ⟨h1, hs⟩, rfl⟩ (L.fan_conn isPreconnected_Iio)⟩
  rintro w (hw | ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩)
  exacts [⟨V, v1, v2, hw, θ', h1, s, hs, v4⟩, L.ray_rt ht ha]

/-- the left side is connected -/
lemma lf_conn (θ : ℝ) : IsPreconnected (Lf h Λ θ) :=
  by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine
    isPreconnected_of_forall (Λ (θ + 1) (1 / 2)) fun z ⟨V, v1, v2, v3, θ', h1, s, hs, v4⟩ =>
      ?_
  refine
    ⟨V ∪ (fun p : ℝ × ℝ => Λ p.1 p.2) '' (Ioi θ ×ˢ Ioo 0 1), ?_,
      .inr ⟨(θ + 1, 1 / 2), ⟨by simp, hhalf⟩, rfl⟩, .inl v3,
      v2.union _ v4 ⟨(θ', s), ⟨h1, hs⟩, rfl⟩ (L.fan_conn isPreconnected_Ioi)⟩
  rintro w (hw | ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩)
  exacts [⟨V, v1, v2, hw, θ', h1, s, hs, v4⟩, L.ray_lf ht ha]

/-- the points outside the filled Julia set, in the strip, are the points of the lifted rays -/
lemma ray_of {z : ℂ} (hz : z ∈ S h) (hf : q z ∉ fill c) : ∃ θ, ∃ s ∈ Ioo (0 : ℝ) 1, z = Λ θ s := by
  obtain ⟨θ, s, s0, e⟩ := ray_pt L.hc hf
  have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨s0, (rb_om L.hc θ s0).1 (e ▸ (L.dsk.ac.maps hz).1)⟩
  obtain ⟨n, hn⟩ := L.ovr hs hz e
  exact ⟨_, s, hs, hn⟩

/-- **the two sides of a lifted ray that ends at the real point `m`** -/
theorem sides {θ m : ℝ} (hm : Tendsto (Λ θ) (𝓝[>] 0) (𝓝 (m : ℂ))) :
    IsOpen (Rt h Λ θ) ∧
      IsOpen (Lf h Λ θ) ∧
        Disjoint (Rt h Λ θ) (Lf h Λ θ) ∧
          Rt h Λ θ ∪ Lf h Λ θ = S h \ Λ θ '' Ioo 0 1 ∧
            (∀ x > m, ∀ᶠ w in 𝓝[S h] (x : ℂ), w ∈ Rt h Λ θ) ∧
              ∀ x < m, ∀ᶠ w in 𝓝[S h] (x : ℂ), w ∈ Lf h Λ θ :=
  by
  have low : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨A, B, X, a5, a6⟩ := Sides.cut one_pos (L.cont1 θ) (L.mem θ) hm (L.top θ)
  set G := S h \ Λ θ '' Ioo 0 1 with hG
  have near : ∀ k : ℤ, Tendsto (Λ (θ - k)) (𝓝[>] 0) (𝓝[S h] ((m + k : ℝ) : ℂ)) := fun k =>
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, low.mono fun s hs => L.mem _ _ hs⟩
    rw [ofReal_add]; refine (hm.add_const _).congr' (low.mono fun s hs => ?_)
    have := L.per_int θ (-k) hs
    push_cast at this ⊢; rw [sub_eq_add_neg, this]; ring
  have rB : Rt h Λ θ ⊆ B :=
    X.symm.stays_near (a6 _ (by push_cast; linarith)) (L.rt_conn θ) rt_sub (near 1)
      (low.mono fun s hs => L.ray_rt hs (by push_cast; linarith))
  have lA : Lf h Λ θ ⊆ A :=
    X.stays_near (a5 _ (by push_cast; linarith)) (L.lf_conn θ) lf_sub (near (-1))
      (low.mono fun s hs => L.ray_lf hs (by push_cast; linarith))
  have cov : G ⊆ Rt h Λ θ ∪ Lf h Λ θ := fun z hz =>
    by
    have v1 : connectedComponentIn G z ⊆ G := connectedComponentIn_subset _ _
    by_cases hf : ∃ w ∈ connectedComponentIn G z, q w ∉ fill c
    · obtain ⟨w, hw, h1⟩ := hf
      obtain ⟨θ', s, hs, rfl⟩ := L.ray_of (v1 hw).1 h1
      have hne : θ' ≠ θ := fun e => (v1 hw).2 ⟨s, hs, by rw [e]⟩
      exact
        hne.lt_or_gt.imp
          (fun h2 =>
            ⟨_, v1, isPreconnected_connectedComponentIn, mem_connectedComponentIn hz, θ',
              h2, s, hs, hw⟩)
          fun h2 =>
          ⟨_, v1, isPreconnected_connectedComponentIn, mem_connectedComponentIn hz, θ', h2,
            s, hs, hw⟩
            -- a component without rays spreads over the ray
    · push Not at hf
      have h1 :=
        Sides.spread (X.cover ▸ X.opnl.union X.opnr : IsOpen G) (convex_S h).isPreconnected
          ⟨z, hz.1, mem_connectedComponentIn hz⟩ fun w hw hwG hc =>
          by
          obtain ⟨s, hs, rfl⟩ := not_not.1 fun h2 => hwG ⟨hw, h2⟩
          have h2 :=
            closure_minimal
              (show q '' connectedComponentIn G z ⊆ fill c from image_subset_iff.2 hf)
              (Tn.fill_compact L.hc).isClosed
              (((L.dsk.ac.diff.continuousOn _ hw).mono fun _ h =>
                    (v1 h).1).mem_closure_image
                hc)
          rw [L.eq θ s hs] at h2; exact rb_fill L.hc θ hs.1 h2
      exact absurd ⟨1 / 2, by norm_num, rfl⟩ (v1 (h1 (L.mem θ (1 / 2) (by norm_num)))).2
  have eB : Rt h Λ θ = B :=
    Subset.antisymm rB fun z hz =>
      (cov (X.cover.subset (.inr hz))).resolve_right fun h1 =>
        disjoint_left.1 X.disj (lA h1) hz
  have eA : Lf h Λ θ = A :=
    Subset.antisymm lA fun z hz =>
      (cov (X.cover.subset (.inl hz))).resolve_left fun h1 =>
        disjoint_left.1 X.disj hz (rB h1)
  rw [eA, eB]
  exact ⟨X.opnr, X.opnl, X.disj.symm, X.symm.cover, a6, a5⟩

/-- the mark of the ray `θ + n` -/
lemma mark_add {θ m : ℝ} (hm : Tendsto (Λ θ) (𝓝[>] 0) (𝓝 (m : ℂ))) (n : ℤ) :
    Tendsto (Λ (θ + n)) (𝓝[>] 0) (𝓝 ((m - n : ℝ) : ℂ)) :=
  by
  have h2 : Tendsto (fun s => Λ θ s - n) (𝓝[>] 0) (𝓝 ((m - n : ℝ) : ℂ)) := by
    push_cast; exact hm.sub_const _
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
  rw [L.per_int θ n hs]

/-- a curve of the strip with values on the right of `Λ θ` ends on the right of `m` -/
lemma rt_end {θ m x : ℝ} (hm : Tendsto (Λ θ) (𝓝[>] 0) (𝓝 (m : ℂ))) {α : Type*}
    {F : Filter α} {g : α → ℂ} (hg : Tendsto g F (𝓝 (x : ℂ)))
    (h1 : ∃ᶠ s in F, g s ∈ Rt h Λ θ) (hS : ∀ᶠ s in F, g s ∈ S h) : m ≤ x :=
  by
  by_contra! hx
  obtain ⟨-, -, a3, -, -, a6⟩ := L.sides hm
  obtain ⟨s, h2, h3⟩ :=
    (h1.and_eventually ((tendsto_nhdsWithin_iff.2 ⟨hg, hS⟩).eventually (a6 x hx))).exists
  exact disjoint_left.1 a3 h2 h3

lemma lf_end {θ m x : ℝ} (hm : Tendsto (Λ θ) (𝓝[>] 0) (𝓝 (m : ℂ))) {α : Type*}
    {F : Filter α} {g : α → ℂ} (hg : Tendsto g F (𝓝 (x : ℂ)))
    (h1 : ∃ᶠ s in F, g s ∈ Lf h Λ θ) (hS : ∀ᶠ s in F, g s ∈ S h) : x ≤ m :=
  by
  by_contra! hx
  obtain ⟨-, -, a3, -, a5, -⟩ := L.sides hm
  obtain ⟨s, h2, h3⟩ :=
    (h1.and_eventually ((tendsto_nhdsWithin_iff.2 ⟨hg, hS⟩).eventually (a5 x hx))).exists
  exact disjoint_left.1 a3 h3 h2

/-- **the marks fall when the angles grow** -/
theorem mark_anti {θ θ' m m' : ℝ} (hm : Tendsto (Λ θ) (𝓝[>] 0) (𝓝 (m : ℂ)))
    (hm' : Tendsto (Λ θ') (𝓝[>] 0) (𝓝 (m' : ℂ))) (hl : θ ≤ θ') : m' ≤ m :=
  by
  rcases hl.eq_or_lt with rfl | hl
  · exact (ofReal_injective (tendsto_nhds_unique hm' hm)).le
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  exact
    L.lf_end hm hm' (h1.mono fun s hs => L.ray_lf hs hl).frequently
      (h1.mono fun s hs => L.mem _ _ hs)

/-- the right sides grow with the angle -/
lemma rt_mono {θ θ' : ℝ} {m : ℝ} (hm : Tendsto (Λ θ) (𝓝[>] 0) (𝓝 (m : ℂ))) (hl : θ ≤ θ') :
    Rt h Λ θ ⊆ Rt h Λ θ' := by
  rcases hl.eq_or_lt with rfl | hl
  · exact Subset.rfl
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine
    sub_rt (fun z hz => ⟨(rt_sub hz).1, ?_⟩) (L.rt_conn θ)
      ⟨Λ (θ - 1) (1 / 2), L.ray_rt hhalf (by linarith), L.ray_rt hhalf (by linarith)⟩
  rintro ⟨s, hs, rfl⟩
  exact disjoint_left.1 (L.sides hm).2.2.1 hz (L.ray_lf hs hl)

/-- the left sides shrink -/
lemma lf_anti {θ θ' : ℝ} {m : ℝ} (hm : Tendsto (Λ θ') (𝓝[>] 0) (𝓝 (m : ℂ))) (hl : θ ≤ θ') :
    Lf h Λ θ' ⊆ Lf h Λ θ := by
  rcases hl.eq_or_lt with rfl | hl
  · exact Subset.rfl
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine
    sub_lf (fun z hz => ⟨(lf_sub hz).1, ?_⟩) (L.lf_conn θ')
      ⟨Λ (θ' + 1) (1 / 2), L.ray_lf hhalf (by linarith), L.ray_lf hhalf (by linarith)⟩
  rintro ⟨s, hs, rfl⟩
  exact disjoint_left.1 (L.sides hm).2.2.1 (L.ray_rt hs hl) hz

end La

/-! ## Inclusions -/

/-- **inclusions keep the sides** -/
theorem side_mono {E' : Set ℂ} {q' : ℂ → ℂ} {h' : ℝ} {Λ' : ℝ → ℝ → ℂ} (L : La c E q h Λ)
    (L' : La c E' q' h' Λ') (hE : E' ⊆ E) :
    ∃ μ : ℂ → ℂ,
      DifferentiableOn ℂ μ (S h) ∧
        MapsTo μ (S h) (S h') ∧
          (∀ z ∈ S h, q' (μ z) = q z) ∧
            (∀ θ, ∀ s ∈ Ioo (0 : ℝ) 1, μ (Λ θ s) = Λ' θ s) ∧
              (∀ z ∈ S h, μ (z + 1) = μ z + 1) ∧
                (∀ θ, MapsTo μ (Rt h Λ θ) (Rt h' Λ' θ)) ∧
                  ∀ θ, MapsTo μ (Lf h Λ θ) (Lf h' Λ' θ) :=
  by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨μ, m1, m2, m3, m4⟩ :=
    L'.dsk.ac.lift (S h) (convex_S h) q L.dsk.ac.diff.continuousOn
      (fun z hz => ⟨(L.dsk.ac.maps hz).1, fun h1 => (L.dsk.ac.maps hz).2 (hE h1)⟩)
      (Λ 0 (1 / 2)) (L.mem _ _ hhalf) (Λ' 0 (1 / 2)) (L'.mem _ _ hhalf)
      (by rw [L.eq _ _ hhalf, L'.eq _ _ hhalf])
  have md := L'.dsk.ac.lift_diff (isOpen_S h) L.dsk.ac.diff m1 m2 m3
  obtain ⟨d, hd⟩ :
    ∃ d : ℤ, ∀ p ∈ (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1, μ (Λ p.1 p.2) = Λ' p.1 p.2 + d :=
    int_diffX (isPreconnected_univ.prod isPreconnected_Ioo) (f := fun p : ℝ × ℝ =>
      μ (Λ p.1 p.2)) (g := fun p : ℝ × ℝ => Λ' p.1 p.2)
      (m1.comp L.cont fun p hp => L.mem _ _ hp.2) L'.cont
      (fun p hp =>
        by
        obtain ⟨n, hn⟩ :=
          L'.dsk.fib _ (L'.mem p.1 _ hp.2) _ (m2 (L.mem p.1 _ hp.2))
            (by rw [m3 _ (L.mem _ _ hp.2), L.eq _ _ hp.2, L'.eq _ _ hp.2])
        exact ⟨n, hn⟩)
      ⟨(0, 1 / 2), mem_univ _, hhalf⟩
  have hd0 : (d : ℂ) = 0 :=
    by
    have := hd (0, 1 / 2) ⟨mem_univ _, hhalf⟩
    simp only [m4] at this; linear_combination -this
  have ray : ∀ θ, ∀ s ∈ Ioo (0 : ℝ) 1, μ (Λ θ s) = Λ' θ s := fun θ s hs => by
    rw [hd (θ, s) ⟨mem_univ _, hs⟩, hd0, add_zero]
  have off : ∀ θ, ∀ V ⊆ S h \ Λ θ '' Ioo 0 1, μ '' V ⊆ S h' \ Λ' θ '' Ioo 0 1 :=
    by
    rintro θ V hV _ ⟨z, hz, rfl⟩
    refine ⟨m2 (hV hz).1, fun ⟨s, hs, e⟩ => ?_⟩
    obtain ⟨n, hn⟩ := L.ovr hs (hV hz).1 (by rw [← m3 z (hV hz).1, ← e, L'.eq θ s hs])
    rw [hn, ray _ _ hs] at e
    have h1 := (L'.inj hs hs e).1
    refine (hV hz).2 ⟨s, hs, ?_⟩
    rw [hn, ← h1]
  refine ⟨μ, md, m2, m3, ray, ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ z ∈ S h, μ (z + 1) = μ z + k :=
      int_diffX (convex_S h).isPreconnected (f := fun z => μ (z + 1)) (g := μ)
        (m1.comp (by fun_prop) fun z hz => Fl.add_one_mem hz) m1
        (fun z hz =>
          by
          obtain ⟨n, hn⟩ :=
            L'.dsk.fib _ (m2 hz) _ (m2 (Fl.add_one_mem hz))
              (by rw [m3 _ hz, m3 _ (Fl.add_one_mem hz), L.dsk.ac.period z hz])
          exact ⟨n, hn⟩)
        ⟨_, L.mem 0 _ hhalf⟩
    have h1 := hk _ (L.mem (0 + 1) _ hhalf)
    rw [L.per 0 _ hhalf, sub_add_cancel, ray _ _ hhalf,
      show Λ 0 (1 / 2) - 1 = Λ (0 + 1) (1 / 2) from (L.per 0 _ hhalf).symm, ray _ _ hhalf,
      L'.per 0 _ hhalf] at h1
    have h2 : (k : ℂ) = 1 := by linear_combination -h1
    exact fun z hz => by rw [hk z hz, h2]
  · rintro θ z ⟨V, v1, v2, v3, θ', h1, s, hs, v4⟩
    exact
      ⟨μ '' V, off θ V v1, v2.image _ (m1.mono fun w hw => (v1 hw).1),
        mem_image_of_mem _ v3, θ', h1, s, hs, ray θ' s hs ▸ mem_image_of_mem _ v4⟩
  · rintro θ z ⟨V, v1, v2, v3, θ', h1, s, hs, v4⟩
    exact
      ⟨μ '' V, off θ V v1, v2.image _ (m1.mono fun w hw => (v1 hw).1),
        mem_image_of_mem _ v3, θ', h1, s, hs, ray θ' s hs ▸ mem_image_of_mem _ v4⟩

/-! ## Marks and sectors -/
namespace La
variable (L : La c E q h Λ)
include L

/-- **a ray that lands in `E` has a mark** -/
theorem exists_mk {θ : ℝ} {z : ℂ} (hz : z ∈ E) (l : Ld (Rb c) θ z) :
    ∃ m : ℝ, Tendsto (Λ θ) (𝓝[>] 0) (𝓝 (m : ℂ)) :=
  by
  obtain ⟨x, ε, e0, g, g1, g2, g3⟩ := L.dsk.exists_mark L.hc (by rwa [image_id]) l
  set δ := min ε 1
  have d0 : 0 < δ := lt_min e0 one_pos
  have d1 : Ioo 0 δ ⊆ Ioo 0 ε := Ioo_subset_Ioo_right (min_le_left _ _)
  have d2 : Ioo 0 δ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right (min_le_right _ _)
  obtain ⟨N, hN⟩ :=
    int_diffX (isPreconnected_Ioo (a := 0) (b := δ)) ((L.cont1 θ).mono d2) (g1.mono d1)
      (fun s hs => by
        exact
          L.dsk.fib _ (g2 s (d1 hs)).1 _ (L.mem θ s (d2 hs))
            (by rw [L.eq θ s (d2 hs)]; exact (g2 s (d1 hs)).2))
      ⟨δ / 2, by constructor <;> linarith⟩
  refine ⟨x + N, ?_⟩
  push_cast
  refine (g3.add_const (N : ℂ)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT d0] with s hs
  exact (hN s hs).symm

/-- **the part of the plane between two rays, in the strip** -/
theorem sector {θ₁ θ₂ m₁ m₂ : ℝ} (h1 : Tendsto (Λ θ₁) (𝓝[>] 0) (𝓝 (m₁ : ℂ)))
    (h2 : Tendsto (Λ θ₂) (𝓝[>] 0) (𝓝 (m₂ : ℂ))) (hl' : θ₂ < θ₁ + 1) {W : Set ℂ}
    (Wo : IsOpen W) (Wc : IsPreconnected W) (WE : Disjoint W E)
    (W1 : ∀ s > 0, Rb c θ₁ s ∉ W) (W2 : ∀ s > 0, Rb c θ₂ s ∉ W)
    (W3 : ∃ α, ∃ s > 0, Rb c α s ∈ W)
    (W4 : ∀ α, ∀ s > 0, Rb c α s ∈ W → ∃ n : ℤ, α + n ∈ Ioo θ₁ θ₂) {Z : Set ℂ}
    (hZ : IsPreconnected Z) (hZS : Z ⊆ S h) (hq : MapsTo q Z W) (hZn : Z.Nonempty) :
    ∃ k : ℤ, Z ⊆ Lf h Λ (θ₁ + k) ∩ Rt h Λ (θ₂ + k) :=
  by
  have A := L.dsk.ac
  have M1 := L.mark_add h1
  have M2 := L.mark_add h2
  have pt : ∀ z ∈ Z, ∃ k : ℤ, z ∈ Lf h Λ (θ₁ + k) ∩ Rt h Λ (θ₂ + k) := fun z hz =>
    by
    have hzS := hZS hz
    have hzW : q z ∈ W ∩ Om c 0 := ⟨hq hz, (A.maps hzS).1⟩
    have Oo : IsOpen (W ∩ Om c 0) := Wo.inter (isOpen_Om c 0)
    set V := connectedComponentIn (W ∩ Om c 0) (q z) with hV
    have v1 : V ⊆ W ∩ Om c 0 := connectedComponentIn_subset _ _
    have v3 : q z ∈ V := mem_connectedComponentIn hzW
    have v4 : IsOpen V := Oo.connectedComponentIn
    have hf : ∃ w ∈ V, w ∉ fill c := by
      by_contra! hf
      have h3 : W ⊆ V :=
        by
        refine Wc.subset_of_closure_inter_subset v4 ⟨q z, hzW.1, v3⟩ ?_
        rintro w ⟨hw, hwW⟩
        have h4 : w ∈ W ∩ Om c 0 :=
          ⟨hwW, fill_om (closure_minimal hf (Tn.fill_compact L.hc).isClosed hw)⟩
        have h5 : IsPreconnected (insert w V) :=
          isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
            (insert_subset hw subset_closure)
        exact
          h5.subset_connectedComponentIn (mem_insert_of_mem _ v3) (insert_subset h4 v1)
            (mem_insert _ _)
      obtain ⟨α, s, s0, h4⟩ := W3
      exact rb_fill L.hc α s0 (hf _ (h3 h4))
    obtain ⟨w, hw, hwf⟩ := hf
    obtain ⟨α, s, s0, e⟩ := ray_pt L.hc hwf
    have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨s0, (rb_om L.hc α s0).1 (e ▸ (v1 hw).2)⟩
    have v5 : IsPathConnected V :=
      v4.isConnected_iff_isPathConnected.1 ⟨⟨_, v3⟩, isPreconnected_connectedComponentIn⟩
    obtain ⟨γ, hγ⟩ := v5.joinedIn _ v3 _ hw
    have gV : ∀ t : ℝ, γ.extend t ∈ V := fun t => hγ _
    obtain ⟨G, g1, g2, g3, g4⟩ :=
      A.lift univ convex_univ (fun z => γ.extend z.re)
        (γ.continuous_extend.comp continuous_re).continuousOn
        (fun t _ => ⟨(v1 (gV _)).2, disjoint_left.1 WE (v1 (gV _)).1⟩) 0 (mem_univ _) z hzS
        (by simp)
    have g5 : q (G 1) = Rb c α s := by rw [g3 1 (mem_univ _)]; simp [e]
    obtain ⟨n, hn⟩ := L.ovr hs (g2 (mem_univ 1)) g5
    obtain ⟨j, hj⟩ := W4 α s s0 (e ▸ (v1 hw).1)
    refine ⟨n - j, ?_, ?_⟩
    · refine
        sub_lf (V := G '' univ) ?_ (isPreconnected_univ.image _ g1)
          ⟨G 1, mem_image_of_mem _ (mem_univ _),
            hn ▸ L.ray_lf hs (by push_cast; linarith [hj.1])⟩
          ⟨0, mem_univ _, g4⟩
      rintro _ ⟨t, -, rfl⟩
      refine ⟨g2 (mem_univ _), fun ⟨u, hu, h3⟩ => W1 u hu.1 ?_⟩
      rw [← (dynM L.hc).add θ₁ (n - j) hu.1, ← L.eq _ u hu, h3, g3 t (mem_univ _)];
      exact (v1 (gV _)).1
    · refine
        sub_rt (V := G '' univ) ?_ (isPreconnected_univ.image _ g1)
          ⟨G 1, mem_image_of_mem _ (mem_univ _),
            hn ▸ L.ray_rt hs (by push_cast; linarith [hj.2])⟩
          ⟨0, mem_univ _, g4⟩
      rintro _ ⟨t, -, rfl⟩
      refine ⟨g2 (mem_univ _), fun ⟨u, hu, h3⟩ => W2 u hu.1 ?_⟩
      rw [← (dynM L.hc).add θ₂ (n - j) hu.1, ← L.eq _ u hu, h3, g3 t (mem_univ _)];
      exact (v1 (gV _)).1
  have op : ∀ k : ℤ, IsOpen (Lf h Λ (θ₁ + k) ∩ Rt h Λ (θ₂ + k)) := fun k =>
    (L.sides (M1 k)).2.1.inter (L.sides (M2 k)).1
  have dj :
    ∀ k j : ℤ,
      k < j →
        Disjoint (Lf h Λ (θ₁ + k) ∩ Rt h Λ (θ₂ + k)) (Lf h Λ (θ₁ + j) ∩ Rt h Λ (θ₂ + j)) :=
    fun k j hk =>
    disjoint_left.2 fun z hz hz' =>
      by
      have h3 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
      exact
        disjoint_left.1 (L.sides (M1 j)).2.2.1 (L.rt_mono (M2 k) (by linarith) hz.2) hz'.1
  obtain ⟨z₀, hz₀⟩ := hZn
  obtain ⟨k, hk⟩ := pt z₀ hz₀
  refine
    ⟨k,
      hZ.subset_left_of_subset_union (op k)
        (isOpen_biUnion fun j (_ : j ∈ {j : ℤ | j ≠ k}) => op j)
        (disjoint_iUnion₂_right.2 fun j hj => ?_) (fun z hz => ?_) ⟨z₀, hz₀, hk⟩⟩
  · rcases (show j ≠ k from hj).lt_or_gt with h3 | h3
    exacts [(dj _ _ h3).symm, dj _ _ h3]
  · obtain ⟨j, hj⟩ := pt z hz
    by_cases h3 : j = k
    exacts [.inl (h3 ▸ hj), .inr (mem_biUnion (show j ∈ {j : ℤ | j ≠ k} from h3) hj)]

end La
end MLC.Wz
