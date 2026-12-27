/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.GaD
public import LeanPool.MandelbrotLocalConnectivity.NcE
public import LeanPool.MandelbrotLocalConnectivity.NcR
public import LeanPool.MandelbrotLocalConnectivity.RgH

/-! # A first vertical arc: package T6 of `notes-review/AL-blueprint-B.md`

* `core_conn`: the petals do not separate the plane.
* `th_fin`, `raysC`: the rays in play are finitely many, and closed with their landing points.
* `Lk`, `lk_all`: two points of a domain without centers and cusps are joined by a path in it that
  meets the rays in play finitely often. Near a point of a ray the path is a parabola in the
  coordinates angle, potential.
* `startV`: **disjoint rectangles have leaves, one in each, and a vertical arc that avoids them
  and crosses finitely many rays.**

*Proof of `startV`.* Take a leaf in each rectangle. The component `Ω` of the rest that contains
the far part of a ray has a boundary point off the petals, for the petals do not separate the
plane. It is on one of the leaves. So `Ω` meets the
rectangle of this leaf beside it, and contains one of its two halves. Take another leaf in this
half, from its start to a point near it, and go on in `Ω` to the ray. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Ga
open MLC.StarRot MLC.Prim MLC.Nc

/-! ## 1. The petals do not separate the plane; the rays in play -/
section
variable {c : ℂ} {p q : ℕ} [NeZero p] [NeZero q] {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ} (N : Nest c r p q K a θ Z)
include N

theorem core_conn : IsPreconnected (⋃ i, K i)ᶜ := by
  classical
  have H := N.toNestP
  have e : (⋃ i, K i) = ⋃ j, Flw K j := by
    ext z; simp only [mem_iUnion, mem_flw]
    exact ⟨fun ⟨i, h⟩ => ⟨_, i, rfl, h⟩, fun ⟨_, i, _, h⟩ => ⟨i, h⟩⟩
  have hf (j : ZMod p) : IsPreconnected (Flw K j)ᶜ :=
    by
    have :=
      Rg.full_biUnion (K := K) (a := a j) (Finset.univ.filter fun i : Pt p q => fl i = j)
        (fun i _ => N.cpt i) (fun i _ => N.full i)
        (fun i hi => (Finset.mem_filter.1 hi).2 ▸ N.mem i)
        (fun i hi k hk hik => by
          rw [N.touch i k hik
              ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hk).2.symm),
            (Finset.mem_filter.1 hi).2])
    simpa [Flw] using this
  rw [e]
  refine Sides.full_iUnion (flw_cpt H) hf fun j j' hne => disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨i, rfl, hi⟩ := mem_flw.1 hz
  exact flw_disj H hne hi hz'

/-- finitely many angles in play in a bounded interval -/
lemma th_fin (A B : ℝ) : {x | x ∈ Th r a Z ∧ x ∈ Icc A B}.Finite :=
  by
  set D : Set ℝ :=
    (range fun i => Int.fract (θ i)) ∪ ⋃ z ∈ Z, (fun x : ℝ => Int.fract x) '' An r z with hD
  have h1 : D.Finite := (finite_range _).union (N.z_fin.biUnion fun z hz => N.z_ang z hz)
  refine ((h1.prod (finite_Icc ⌊A⌋ ⌊B⌋)).image fun u : ℝ × ℤ => u.1 + u.2).subset ?_
  rintro x ⟨hx, h2, h3⟩
  refine
    ⟨(Int.fract x, ⌊x⌋), ⟨?_, Int.floor_le_floor h2, Int.floor_le_floor h3⟩,
      Int.fract_add_floor x⟩
  rcases hx with ⟨j, hj⟩ | ⟨z, hz, h⟩
  · obtain ⟨i, -, n, rfl⟩ := N.all x j hj
    exact Or.inl ⟨i, (Int.fract_add_intCast _ _).symm⟩
  · exact Or.inr (mem_biUnion hz ⟨x, h, rfl⟩)

/-- the rays in play lie in a closed set that has only centers and cusps besides -/
lemma raysC :
    ∃ S, IsClosed S ∧ Rays r a Z ⊆ S ∧ ∀ z ∈ S, z ∈ Rays r a Z ∨ z ∈ Z ∨ ∃ j, z = a j :=
  by
  have E := N.ex
  have hfl (x : ℝ) : x = Int.fract x + (⌊x⌋ : ℤ) := (Int.fract_add_floor x).symm
  have hld {x : ℝ} {z : ℂ} (h : Ld r x z) : Ld r (Int.fract x) z :=
    by
    have := E.ld_add (-⌊x⌋) h
    rwa [show x + ((-⌊x⌋ : ℤ) : ℝ) = Int.fract x by push_cast; rw [Int.fract]; ring] at this
  refine
    ⟨(⋃ i, ry r (a (fl i)) (θ i)) ∪
        ⋃ z ∈ Z, ⋃ x ∈ (fun x : ℝ => Int.fract x) '' An r z, ry r z x,
      ?_, ?_, ?_⟩
  · refine
      (isClosed_iUnion_of_finite fun i => N.closed i).union
        (N.z_fin.isClosed_biUnion fun z hz => (N.z_ang z hz).isClosed_biUnion ?_)
    rintro _ ⟨x, hx, rfl⟩; exact E.ry_closed (hld hx)
  · rintro _ ⟨x, hx, t, ht, rfl⟩
    rcases hx with ⟨j, hj⟩ | ⟨z, hz, h⟩
    · obtain ⟨i, -, n, rfl⟩ := N.all x j hj
      exact Or.inl (mem_iUnion.2 ⟨i, Or.inr ⟨t, ht, (E.add _ n ht).symm⟩⟩)
    · refine Or.inr (mem_biUnion hz (mem_biUnion ⟨x, h, rfl⟩ (Or.inr ⟨t, ht, ?_⟩)))
      conv_rhs => rw [hfl x]
      exact (E.add _ _ ht).symm
  · rintro w (h | h)
    · obtain ⟨i, h | ⟨t, ht, rfl⟩⟩ := mem_iUnion.1 h
      · exact Or.inr (Or.inr ⟨_, h⟩)
      · exact Or.inl ⟨_, Or.inl ⟨_, N.land i⟩, t, ht, rfl⟩
    · obtain ⟨z, hz, h⟩ := mem_iUnion₂.1 h
      obtain ⟨_, ⟨x, hx, rfl⟩, h | ⟨t, ht, rfl⟩⟩ := mem_iUnion₂.1 h
      · exact Or.inr (Or.inl (h ▸ hz))
      · exact Or.inl ⟨_, Or.inr ⟨z, hz, hld hx⟩, t, ht, rfl⟩
end

/-! ## 2. Paths that meet a set finitely often -/

/-- a path in `Ω` from `z` to `w` that meets `R` finitely often -/
def Lk (Ω R : Set ℂ) (z w : ℂ) : Prop :=
  ∃ g : ℝ → ℂ,
    ContinuousOn g (Icc 0 1) ∧
      g 0 = z ∧
        g 1 = w ∧ (∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Ω) ∧ {t | t ∈ Icc (0 : ℝ) 1 ∧ g t ∈ R}.Finite

lemma Lk.symm {Ω R : Set ℂ} {z w : ℂ} (h : Lk Ω R z w) : Lk Ω R w z :=
  by
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := h
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine
    ⟨fun t => g (1 - t), h1.comp (by fun_prop) hm, by simpa using h3, by simpa using h2,
      fun t ht => h4 _ (hm t ht), (h5.image fun t => 1 - t).subset ?_⟩
  rintro t ⟨ht, h⟩; exact ⟨1 - t, ⟨hm t ht, h⟩, by ring⟩

lemma Lk.trans {Ω R : Set ℂ} {x y z : ℂ} (h : Lk Ω R x y) (h' : Lk Ω R y z) : Lk Ω R x z :=
  by
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨g', h1', h2', h3', h4', h5'⟩ := h'
  have e : g 1 = g' 0 := h3.trans h2'.symm
  refine
    ⟨cat g g', cat_cont e h1 h1', cat_zero.trans h2, cat_one.trans h3', cat_all h4 h4',
      ((h5.image fun t => t / 2).union (h5'.image fun t => (t + 1) / 2)).subset ?_⟩
  rintro t ⟨ht, h⟩
  rcases le_total t (1 / 2) with h6 | h6
  · rw [cat_left h6] at h
    exact Or.inl ⟨2 * t, ⟨⟨by linarith [ht.1], by linarith⟩, h⟩, by ring⟩
  · rw [cat_right e h6] at h
    exact Or.inr ⟨2 * t - 1, ⟨⟨by linarith, by linarith [ht.2]⟩, h⟩, by ring⟩

/-- a parabola takes a value at most twice -/
lemma parab {x d h u : ℝ} (hh : 0 < h) : {s : ℝ | x + d * s + h * (s * (1 - s)) = u}.Finite := by
  rcases eq_empty_or_nonempty {s : ℝ | x + d * s + h * (s * (1 - s)) = u} with e | ⟨s₀, h0⟩
  · rw [e]; exact finite_empty
  refine (toFinite {s₀, (d + h) / h - s₀}).subset fun s hs => ?_
  rw [mem_ofPred_eq] at h0 hs
  have h1 : (s - s₀) * (h * (s + s₀) - (d + h)) = 0 := by linear_combination h0 - hs
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact Or.inl (by linarith)
  · refine Or.inr ?_
    rw [mem_singleton_iff, eq_sub_iff_add_eq, eq_div_iff hh.ne']; linarith

section
variable {r : ℝ → ℝ → ℂ} {F Ω : Set ℂ} (E : Ex r F) {T : Set ℝ}
include E

/-- near a point of a ray -/
lemma lk_ray (hΩ : IsOpen Ω) (hT : ∀ A B : ℝ, {x | x ∈ T ∧ x ∈ Icc A B}.Finite)
    (hT1 : ∀ x ∈ T, ∀ n : ℤ, x + n ∈ T) {x₀ t₀ : ℝ} (ht₀ : 0 < t₀) (hz : r x₀ t₀ ∈ Ω) :
    ∀ᶠ y in 𝓝 (r x₀ t₀), Lk Ω {w | ∃ x ∈ T, ∃ t, 0 < t ∧ w = r x t} (r x₀ t₀) y :=
  by
  have hc : ContinuousAt (fun q : ℝ × ℝ => r q.1 q.2) (x₀, t₀) :=
    E.cont.continuousAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, ht₀⟩)
  obtain ⟨ε, hε, h1⟩ :=
    Metric.mem_nhds_iff.1
      (inter_mem (hc (hΩ.mem_nhds hz))
        ((isOpen_univ.prod isOpen_Ioi).mem_nhds
          (show (x₀, t₀) ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨mem_univ _, ht₀⟩)))
  have h2 (x t : ℝ) (hx : |x - x₀| < ε) (ht : |t - t₀| < ε) : 0 < t ∧ r x t ∈ Ω :=
    by
    have := @h1 (x, t) (by rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hx, ht⟩)
    exact ⟨this.2.2, this.1⟩
  have hO : IsOpen (Ioo (x₀ - ε / 2) (x₀ + ε / 2) ×ˢ (Ioo (t₀ - ε) (t₀ + ε) ∩ Ioi 0)) :=
    isOpen_Ioo.prod (isOpen_Ioo.inter isOpen_Ioi)
  have h3 := E.opn _ (prod_mono (subset_univ _) inter_subset_right) hO
  filter_upwards [h3.mem_nhds
      ⟨(x₀, t₀), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ht₀⟩, rfl⟩]
  rintro _ ⟨⟨x, t⟩, ⟨⟨hx1, hx2⟩, ⟨ht1, ht2⟩, ht⟩, rfl⟩
  simp only at hx1 hx2 ht1 ht2 ht ⊢
  set X : ℝ → ℝ := fun s => x₀ + (x - x₀) * s + ε / 2 * (s * (1 - s)) with hX
  set Y : ℝ → ℝ := fun s => t₀ + (t - t₀) * s with hY
  have hXY : ∀ s ∈ Icc (0 : ℝ) 1, |X s - x₀| < ε ∧ |Y s - t₀| < ε := fun s ⟨s0, s1⟩ =>
    by
    have a1 : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    have a2 : 0 ≤ s * (1 - s) := mul_nonneg s0 (by linarith)
    have a3 : |(x - x₀) * s| ≤ ε / 2 :=
      by
      rw [abs_mul, abs_of_nonneg s0]
      have : |x - x₀| ≤ ε / 2 := (abs_lt.2 ⟨by linarith, by linarith⟩).le
      nlinarith [abs_nonneg (x - x₀)]
    have a4 : |t - t₀| < ε := abs_lt.2 ⟨by linarith, by linarith⟩
    have a5 := abs_le.1 a3
    refine ⟨by rw [hX, abs_lt]; constructor <;> nlinarith, ?_⟩
    rw [hY, show t₀ + (t - t₀) * s - t₀ = (t - t₀) * s by ring, abs_mul, abs_of_nonneg s0]
    nlinarith [abs_nonneg (t - t₀)]
  refine
    ⟨fun s => r (X s) (Y s),
      E.cont.comp (f := fun s => (X s, Y s)) (by fun_prop) fun s hs =>
        ⟨mem_univ _, (h2 _ _ (hXY s hs).1 (hXY s hs).2).1⟩,
      by simp [hX, hY], by simp [hX, hY], fun s hs => (h2 _ _ (hXY s hs).1 (hXY s hs).2).2,
      ?_⟩
  refine
    ((hT (x₀ - ε) (x₀ + ε)).biUnion fun u _ =>
          parab (x := x₀) (d := x - x₀) (h := ε / 2) (u := u) (by positivity)).subset
      ?_
  rintro s ⟨hs, u, hu, v, hv, e⟩
  obtain ⟨-, n, hn⟩ := (E.inj _ _ _ _ (h2 _ _ (hXY s hs).1 (hXY s hs).2).1 hv).1 e
  have h4 := abs_lt.1 (hXY s hs).1
  refine mem_biUnion (x := X s) ⟨?_, by linarith, by linarith⟩ rfl
  have := hT1 u hu (-n)
  rwa [hn, show X s + n + ((-n : ℤ) : ℝ) = X s by push_cast; ring] at this

/-- **in a domain any two points are joined by a path that meets the rays finitely often**
-/
theorem lk_all (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    (hT : ∀ A B : ℝ, {x | x ∈ T ∧ x ∈ Icc A B}.Finite) (hT1 : ∀ x ∈ T, ∀ n : ℤ, x + n ∈ T)
    {S : Set ℂ} (hS : IsClosed S) (h1 : {w | ∃ x ∈ T, ∃ t, 0 < t ∧ w = r x t} ⊆ S)
    (h2 : ∀ z ∈ S, z ∈ Ω → z ∈ {w | ∃ x ∈ T, ∃ t, 0 < t ∧ w = r x t}) {z w : ℂ} (hz : z ∈ Ω)
    (hw : w ∈ Ω) : Lk Ω {w | ∃ x ∈ T, ∃ t, 0 < t ∧ w = r x t} z w :=
  by
  refine
    hc.induction₂ (Lk Ω {w | ∃ x ∈ T, ∃ t, 0 < t ∧ w = r x t})
      (fun x hx => mem_nhdsWithin_of_mem_nhds ?_) (fun _ _ _ _ _ _ h h' => h.trans h')
      (fun _ _ _ _ h => h.symm) hz hw
  by_cases hxS : x ∈ S
  · obtain ⟨u, -, t, ht, rfl⟩ := h2 x hxS hx
    exact lk_ray E hΩ hT hT1 ht hx
  · obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 (hΩ.inter hS.isOpen_compl) x ⟨hx, hxS⟩
    filter_upwards [ball_mem_nhds x hε] with y hy
    have h4 : ∀ s ∈ Icc (0 : ℝ) 1, x + (s : ℂ) * (y - x) ∈ Ω ∩ Sᶜ := fun s hs =>
      h3
        (by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
            Real.norm_of_nonneg hs.1]
          rw [mem_ball, dist_eq_norm] at hy
          nlinarith [hs.2, norm_nonneg (y - x)])
    refine
      ⟨fun s => x + (s : ℂ) * (y - x), by fun_prop, by simp, by simp, fun s hs =>
        (h4 s hs).1, finite_empty.subset ?_⟩
    rintro s ⟨hs, h⟩; exact (h4 s hs).2 (h1 h)
end

/-! ## 3. The arc -/
section
variable {c : ℂ} {p q : ℕ} [NeZero p] [NeZero q] {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ} (N : Nest c r p q K a θ Z)
include N

/-- from a curve that starts at a petal and goes on in the domain `Ω`, and a ray that ends in `Ω`:
a vertical arc in `Ω` with the same start -/
lemma asm {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hK : ∀ i, ∀ z ∈ K i, z ∉ Ω)
    {k : Pt p q} {γ : ℝ → ℂ} (g1 : ContinuousOn γ (Icc 0 1)) (g2 : γ 0 ∈ K k) (g3 : ∀ j,
    γ 0 ≠ a j) (g4 : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ Ω)
    {x : ℝ} (hx : x ∉ Th r a Z) {T₁ : ℝ} (hT₁ : ∀ t, T₁ ≤ t → 0 < t → r x t ∈ Ω) : ∃ v,
        Vrt r K a Z k x v ∧ cr r a Z v ≠ ⊤ ∧ v 0 = γ 0 ∧ ∀ t, 0 < t → v t ∈ Ω \ Z := by
  have E := N.ex
  obtain ⟨S, s1, s2, s3⟩ := raysC N
  have h0 : γ 0 ∉ S ∪ Z := by
    rintro (h | h)
    · rcases s3 _ h with ⟨x, -, t, ht, e⟩ | h | ⟨j, h⟩
      · exact E.esc x t ht (e ▸ N.sub k g2)
      · exact N.z_off _ h k g2
      · exact g3 j h
    · exact N.z_off _ h k g2
  -- the first piece does not meet the rays
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ > 0, δ < 1 ∧ ∀ t ∈ Icc 0 δ, γ t ∉ S ∪ Z := by
    have h1 := (g1 0 ⟨le_rfl, zero_le_one⟩).eventually ((s1.union
        N.z_fin.isClosed).isOpen_compl.mem_nhds h0)
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨min (ε / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
        fun t ht => h2 ⟨?_, ht.1, ?_⟩⟩
    · rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2, min_le_left (ε /
        2) (1 / 2)]
    · linarith [ht.2, min_le_right (ε / 2) (1 / 2)]
  set T := max T₁ 1 with hT
  have hT0 : 0 < T := one_pos.trans_le (le_max_right _ _)
  have hδT : δ < T := hδ1.trans_le (le_max_right _ _)
  have hray (t : ℝ) (ht : T ≤ t) : r x t ∈ Ω := hT₁ t ((le_max_left _ _).trans ht) (hT0.trans_le ht)
  obtain ⟨g, k1, k2, k3, k4, k5⟩ : Lk (Ω \ Z) (Rays r a Z) (γ δ) (r x T) := by
    refine lk_all E (hΩ.sdiff N.z_fin.isClosed) (Surf.isPreconnected_sdiff_finite hΩ hc N.z_fin)
        (th_fin N) ?_ s1 s2 ?_ ⟨g4 δ ⟨hδ0, hδ1⟩, fun h => hδ δ ⟨hδ0.le, le_rfl⟩ (Or.inr h)⟩
        ⟨hray T le_rfl, fun h => E.esc x T hT0 (N.z_sub h)⟩
    · rintro y (⟨j, h⟩ | ⟨z, hz, h⟩) n
      exacts [Or.inl ⟨j, E.ld_add n h⟩, Or.inr ⟨z, hz, E.ld_add n h⟩]
    · rintro z h ⟨h1, h2⟩
      rcases s3 z h with h | h | ⟨j, h⟩
      · exact h
      · exact absurd h h2
      · obtain ⟨i, hi⟩ := fl_surj (p := p) (q := q) j
        exact absurd h1 (hK i _ (by rw [h, ← hi]; exact N.mem i))
  set v : ℝ → ℂ := fun t => if t ≤ δ then γ t else if t ≤ T then g ((t - δ) / (T - δ))
      else r x t with hv
  have hd : 0 < T - δ := sub_pos.2 hδT
  have e1 : EqOn v γ (Icc 0 δ) := fun t ht => ite_eq_left ht.2
  have e2 : EqOn v (fun t => g ((t - δ) / (T - δ))) (Icc δ T) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h
    · simp [hv, k2]
    · simp [hv, not_le.2 h, ht.2]
  have e3 : EqOn v (r x) (Ici T) := fun t ht => by
    rcases (mem_Ici.1 ht).eq_or_lt with rfl | h
    · simp [hv, not_le.2 hδT, div_self hd.ne', k3]
    · simp [hv, not_le.2 h, not_le.2 (hδT.trans h)]
  have hm : ∀ t ∈ Icc δ T, (t - δ) / (T - δ) ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨div_nonneg (by
      linarith [ht.1]) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩
  have hin : ∀ t, 0 < t → v t ∈ Ω \ Z := fun t ht => by
    rcases le_total t δ with h | h
    · rw [e1 ⟨ht.le, h⟩]; exact ⟨g4 t ⟨ht, h.trans_lt hδ1⟩, fun h' => hδ t ⟨ht.le, h⟩ (Or.inr h')⟩
    rcases le_total t T with h' | h'
    · rw [e2 ⟨h, h'⟩]; exact k4 _ (hm t ⟨h, h'⟩)
    · rw [e3 h']; exact ⟨hray t h', fun h => E.esc x t ht (N.z_sub h)⟩
  have hv0 : v 0 = γ 0 := e1 ⟨le_rfl, hδ0.le⟩
  refine ⟨v, ⟨hx, ?_, hv0 ▸ g2, fun j => hv0 ▸ g3 j, fun t ht i h => hK i _ h (hin t ht).1, T,
      hT0, fun t ht => e3 ht⟩, ?_, hv0, hin⟩
  · have c1 : ContinuousOn v (Icc 0 δ) := (g1.mono (Icc_subset_Icc_right hδ1.le)).congr e1
    have c2 : ContinuousOn v (Icc δ T) := (k1.comp (by fun_prop) hm).congr e2
    have c3 : ContinuousOn v (Ici T) := ((E.cray x).mono fun t ht => hT0.trans_le ht).congr e3
    refine ((c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc).union_of_isClosed c3
        (isClosed_Icc.union isClosed_Icc) isClosed_Ici).mono fun t ht => ?_
    rcases le_total t δ with h | h
    · exact Or.inl (Or.inl ⟨ht, h⟩)
    rcases le_total t T with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr h'
  · rw [cr, encard_ne_top_iff]
    refine (k5.image fun s => δ + s * (T - δ)).subset ?_
    rintro t ⟨ht, h⟩
    rcases le_total t δ with h1 | h1
    · rw [e1 ⟨ht.le, h1⟩] at h; exact absurd (Or.inl (s2 h)) (hδ t ⟨ht.le, h1⟩)
    rcases le_total t T with h' | h'
    · rw [e2 ⟨h1, h'⟩] at h
      exact ⟨_, ⟨hm t ⟨h1, h'⟩, h⟩, by simp only; rw [div_mul_cancel₀ _ hd.ne']; ring⟩
    · rw [e3 h'] at h
      obtain ⟨y, hy, s, hs, e⟩ := h
      obtain ⟨-, n, rfl⟩ := (E.inj _ _ _ _ (hT0.trans_le h') hs).1 e
      refine absurd ?_ hx
      have hn (z : ℂ) (h : Ld r (x + n) z) : Ld r x z := by
        have := E.ld_add (-n) h
        rwa [show x + n + ((-n : ℤ) : ℝ) = x by push_cast; ring] at this
      rcases hy with ⟨j, h⟩ | ⟨z, hz, h⟩
      exacts [Or.inl ⟨j, hn _ h⟩, Or.inr ⟨z, hz, hn _ h⟩]

omit N in
lemma gen {P : ℝ → Prop} (h : ∀ᵐ x : ℝ, P x) {u v : ℝ} (huv : u < v) : ∃ x ∈ Ioo u v, P x := by
  by_contra! hc
  have h1 : volume (Ioo u v) ≤ volume {x | ¬ P x} := measure_mono fun x hx => hc x hx
  rw [ae_iff.1 h, Real.volume_Ioo] at h1
  exact absurd (ENNReal.ofReal_eq_zero.1 (le_antisymm h1 zero_le)) (by linarith)

/--
**T6**: disjoint rectangles, a leaf in each, and a vertical arc that avoids these leaves and the
centers, and meets the rays in play finitely often
-/
theorem startV (ι : Type) [Finite ι] [Nonempty ι] (W : ι → ℝ) (Q : ι → ℂ → ℂ)
    (σ : ι → Cl p q) (R : Real r K a θ ι W Q σ) :
    ∃ k x v,
      Vrt r K a Z k x v ∧
        cr r a Z v ≠ ⊤ ∧ (∀ t, 0 ≤ t → v t ∉ Z) ∧ ∀ i, NC r K a θ v (σ i) :=
  by
  have E := N.ex
  have h1 (i : ι) :
    ∃ x ∈ Ioo 0 (W i),
      ∃ γ, InC r K a θ γ (σ i) ∧ ∀ y ∈ Ioo (0 : ℝ) 1, γ y = Q i (x + y * I) :=
    by
    obtain ⟨x, hx, h⟩ := gen (R.leaf i ∅ countable_empty) (R.pos i)
    obtain ⟨γ, h2, -, -, h3⟩ := h hx
    exact ⟨x, hx, γ, h2, h3⟩
  choose X hX γ hγ hQ using h1
  have hbx (i : ι) {x y : ℝ} (hx : x ∈ Ioo 0 (W i)) (hy : y ∈ Ioo (0 : ℝ) 1) :
    (x + y * I : ℂ) ∈ Surf.Bx (W i) := by rw [Surf.Bx, mem_reProdIm]; simpa using ⟨hx, hy⟩
  set C : Set ℂ := ⋃ i, K i with hC
  set Γ : Set ℂ := C ∪ ⋃ i, γ i '' Icc 0 1 with hΓ
  have hCc : IsCompact C := isCompact_iUnion N.cpt
  have hΓc : IsCompact Γ :=
    hCc.union (isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn (hγ i).1.cont)
  obtain ⟨x, hx⟩ : ∃ x, x ∉ Th r a Z :=
    by
    obtain ⟨x, hx, h⟩ := (Icc_infinite (zero_lt_one' ℝ)).exists_notMem_finite (th_fin N 0 1)
    exact ⟨x, fun h' => h ⟨h', hx⟩⟩
  obtain ⟨T, hT⟩ := E.inf Γ hΓc.isBounded
  have hT0 : 0 < max T 1 := one_pos.trans_le (le_max_right _ _)
  set Ω := connectedComponentIn Γᶜ (r x (max T 1)) with hΩ
  have hP : r x (max T 1) ∈ Γᶜ := hT x _ (le_max_left _ _) hT0
  have hΩo : IsOpen Ω := hΓc.isClosed.isOpen_compl.connectedComponentIn
  have hΩΓ : ∀ z ∈ Ω, z ∉ Γ := fun z hz => connectedComponentIn_subset _ _ hz
  have hΩp : IsPreconnected Ω := isPreconnected_connectedComponentIn
  have hmax {A : Set ℂ} (hA : IsPreconnected A) (h : ∀ z ∈ A, z ∉ Γ) {z : ℂ} (hz : z ∈ A)
      (hz' : z ∈ Ω) : A ⊆ Ω := by
    rw [hΩ, connectedComponentIn_eq hz']; exact hA.subset_connectedComponentIn hz h
  have hray : ∀ t, max T 1 ≤ t → 0 < t → r x t ∈ Ω := fun t ht _ =>
    (isPreconnected_Ici.image _ ((E.cray x).mono fun s hs => hT0.trans_le
        hs)).subset_connectedComponentIn ⟨_, self_mem_Ici, rfl⟩ (by
      rintro _ ⟨s, hs, rfl⟩;
        exact hT x s ((le_max_left _ _).trans hs) (hT0.trans_le hs))
      ⟨t, ht, rfl⟩
        -- a boundary point off the petals, on a leaf
  obtain ⟨w, hw1, hw2, hw3⟩ : ∃ w ∈ closure Ω, w ∉ C ∧ w ∉ Ω :=
    by
    by_contra! hcon
    have h2 : Cᶜ ⊆ Ω :=
      (core_conn N).subset_of_closure_inter_subset hΩo
        ⟨_, fun h => hP (Or.inl h), mem_connectedComponentIn hP⟩ fun z hz =>
        hcon z hz.1 hz.2
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h3 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    refine
      hΩΓ (γ i (1 / 2)) (h2 fun h => ?_)
        (Or.inr (mem_iUnion.2 ⟨i, _, Ioo_subset_Icc_self h3, rfl⟩))
    obtain ⟨j, h⟩ := mem_iUnion.1 h
    exact (hγ i).1.off _ h3 j h
  have hw4 : w ∈ Γ := by
    by_contra h
    obtain ⟨z, h2, h3⟩ :=
      _root_.mem_closure_iff.1 hw1 _ hΓc.isClosed.isOpen_compl.connectedComponentIn
        (mem_connectedComponentIn (F := Γᶜ) h)
    exact
      hw3
        (hmax isPreconnected_connectedComponentIn
          (fun z hz => connectedComponentIn_subset _ _ hz) h2 h3
          (mem_connectedComponentIn (F := Γᶜ) h))
  obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 (hw4.resolve_left hw2)
  have hy' : y ∈ Ioo (0 : ℝ) 1 :=
    by
    refine ⟨hy.1.lt_of_ne ?_, hy.2.lt_of_ne ?_⟩ <;> rintro rfl
    exacts [hw2 (mem_iUnion.2 ⟨_, (hγ i).1.start⟩), hw2 (mem_iUnion.2 ⟨_, (hγ i).1.stop⟩)]
      -- a point of `Ω` in the rectangle
  obtain ⟨_, ⟨z, hz, rfl⟩, hzΩ⟩ :=
    _root_.mem_closure_iff.1 hw1 _ (R.opn i _ Subset.rfl (Surf.isOpen_Bx _))
      ⟨_, hbx i (hX i) hy', (hQ i y hy').symm⟩
        -- the rectangle meets the rest in one leaf only
  have hoff : ∀ u ∈ Surf.Bx (W i), u.re ≠ X i → Q i u ∉ Γ := fun u hu hne h =>
    by
    rcases h with h | h
    · obtain ⟨j, h⟩ := mem_iUnion.1 h; exact R.off i u hu j h
    · obtain ⟨j, t, ht, e⟩ := mem_iUnion.1 h
      have ht' : t ∈ Ioo (0 : ℝ) 1 :=
        by
        refine ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩ <;> rintro rfl
        exacts [R.off i u hu _ (e ▸ (hγ j).1.start), R.off i u hu _ (e ▸ (hγ j).1.stop)]
      rw [hQ j t ht'] at e
      by_cases hij : i = j
      · subst hij
        have := R.inj i (hbx i (hX i) ht') hu e
        exact hne (by rw [← this]; simp)
      · exact disjoint_left.1 (R.disj i j hij) ⟨u, hu, rfl⟩ ⟨_, hbx j (hX j) ht', e⟩
  have hre : z.re ≠ X i := fun h =>
    by
    refine hΩΓ _ hzΩ (Or.inr (mem_iUnion.2 ⟨i, z.im, Ioo_subset_Icc_self hz.2, ?_⟩))
    rw [hQ i _ hz.2, ← h, re_add_im]
  have hzW : z.re ∈ Ioo 0 (W i) :=
    hz.1
      -- the half of the rectangle
  obtain ⟨u, v, huv, hsub, hzu, hne⟩ :
    ∃ u v, u < v ∧ Ioo u v ⊆ Ioo 0 (W i) ∧ z.re ∈ Ioo u v ∧ X i ∉ Ioo u v :=
    by
    rcases lt_or_gt_of_ne hre with h | h
    · exact
        ⟨0, X i, (hX i).1, Ioo_subset_Ioo_right (hX i).2.le, ⟨hzW.1, h⟩, fun h =>
          lt_irrefl _ h.2⟩
    · exact
        ⟨X i, W i, (hX i).2, Ioo_subset_Ioo_left (hX i).1.le, ⟨h, hzW.2⟩, fun h =>
          lt_irrefl _ h.1⟩
  have hhalf : Q i '' (Ioo u v ×ℂ Ioo 0 1) ⊆ Ω :=
    by
    have h2 : Ioo u v ×ℂ Ioo 0 1 ⊆ Surf.Bx (W i) := fun w hw => ⟨hsub hw.1, hw.2⟩
    refine
      hmax
        ((((convex_Ioo u v).linear_preimage reLm).inter
              ((convex_Ioo (0 : ℝ) 1).linear_preimage imLm)).isPreconnected.image
          _ ((R.cont i).mono h2))
        ?_ ⟨z, ⟨hzu, hz.2⟩, rfl⟩ hzΩ
    rintro _ ⟨w, hw, rfl⟩;
    exact
      hoff w (h2 hw) fun e =>
        hne
          (e ▸ hw.1)
            -- another leaf in it
  obtain ⟨x', hx', h⟩ :=
    gen
      (R.leaf i ((range fun j => γ j 0) ∪ range fun j => γ j 1)
        ((countable_range _).union (countable_range _)))
      huv
  obtain ⟨β, b1, b2, -, b3⟩ := h (hsub hx')
  obtain ⟨V, v1, v2, v3, v4⟩ :=
    asm N hΩo hΩp (fun j z hz h => hΩΓ z h (Or.inl (mem_iUnion.2 ⟨j, hz⟩))) b1.1.cont
      b1.1.start (b1.1.cusp 0 ⟨le_rfl, zero_le_one⟩)
      (fun t ht => by
        rw [b3 t ht]
        exact hhalf ⟨_, by rw [mem_reProdIm]; simpa using ⟨hx', ht⟩, rfl⟩)
      hx hray
  refine ⟨_, x, V, v1, v2, fun t ht h => ?_, fun j => ⟨γ j, hγ j, fun t ht s hs e => ?_⟩⟩
  · rcases ht.eq_or_lt with rfl | ht
    · exact N.z_off _ h _ (v3 ▸ b1.1.start)
    · exact (v4 t ht).2 h
  rcases hs.eq_or_lt with rfl | hs
  · rw [v3] at e
    rcases ht.1.eq_or_lt with rfl | h0
    · exact b2 (Or.inl ⟨j, e⟩)
    rcases ht.2.eq_or_lt with rfl | h1
    · exact b2 (Or.inr ⟨j, e⟩)
    · exact (hγ j).1.off t ⟨h0, h1⟩ _ (e ▸ b1.1.start)
  · exact hΩΓ _ (v4 s hs).1 (Or.inr (mem_iUnion.2 ⟨j, t, ht, e⟩))
end
end MLC.Ga
