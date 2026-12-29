/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.UzD
public import LeanPool.MandelbrotLocalConnectivity.Linearize

/-! # The comparison map (package B12), II: covering maps with convex total space

`Cv B X p`: a holomorphic covering `p : B → X` of a plane domain, `B` open and convex (the disk or
the plane; the plane is needed because the plane with at most one puncture is not covered by the
disk).

* `Cv.lift_param`, `Cv.lift_on`, `Cv.lift_path`: lifts of homotopies, of maps on convex sets, of
  paths;
* `cv_univ`, `cv_exp`, `cv_id`, `exists_cv`: instances; every plane domain with finite complement
  has such a covering. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real unitInterval

noncomputable section
namespace MLC.Rd
open MLC.Cusp MLC.ArmLoop

/-- a holomorphic covering with convex total space -/
structure Cv (B X : Set ℂ) (p : ℂ → ℂ) : Prop where
  op : IsOpen B
  cx : Convex ℝ B
  diff : DifferentiableOn ℂ p B
  maps : MapsTo p B X
  dne : ∀ z ∈ B, deriv p z ≠ 0
  sec :
    ∀ (x : ℂ) (r : ℝ),
      0 < r →
        ball x r ⊆ X →
          ∀ z ∈ B,
            p z ∈ ball x r →
              ∃ s : ℂ → ℂ,
                ContinuousOn s (ball x r) ∧
                  MapsTo s (ball x r) B ∧ (∀ y ∈ ball x r, p (s y) = y) ∧ s (p z) = z

variable {B X : Set ℂ} {p : ℂ → ℂ}

lemma Cv.loc (h : Cv B X p) : IsLocalHomeomorph (fun z : B => p z) := by
  refine IsLocalHomeomorph.mk _ fun z => ?_
  have hs := (h.diff.analyticAt (h.op.mem_nhds z.property)).hasStrictDerivAt
  let e := (hs.hasStrictFDerivAt_equiv (h.dne z z.property)).toOpenPartialHomeomorph p
  have : Nonempty B := ⟨z⟩
  let i := h.op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : B → ℂ)
  exact ⟨i.trans e, by
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    exact ⟨mem_univ _, HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _⟩, fun x _ => rfl⟩

lemma Cv.inj_near (h : Cv B X p) {u : ℂ} (hu : u ∈ B) : ∃ V, IsOpen V ∧ u ∈ V ∧ InjOn p V := by
  have hs := (h.diff.analyticAt (h.op.mem_nhds hu)).hasStrictDerivAt
  let e := (hs.hasStrictFDerivAt_equiv (h.dne u hu)).toOpenPartialHomeomorph p
  exact ⟨e.source, e.open_source, HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _, e.injOn⟩

/-- two lifts of one map that agree at a point agree -/
lemma Cv.uniq (h : Cv B X p) {T : Type*} [TopologicalSpace T] {S : Set T}
    (hS : IsPreconnected S) {f g : T → ℂ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hm : ∀ t ∈ S, f t ∈ B) (he : ∀ t ∈ S, p (f t) = p (g t)) {t₀ : T} (ht₀ : t₀ ∈ S)
    (h0 : f t₀ = g t₀) : ∀ t ∈ S, f t = g t :=
  lift_eq hS hf hg (fun t ht => h.inj_near (hm t ht)) he ht₀ h0

lemma Cv.path_lift (h : Cv B X p) (hX : IsOpen X) {γ : I → ℂ} (hγ : Continuous γ)
    (hγX : ∀ t, γ t ∈ X) {a : ℂ} (ha : a ∈ B) (haγ : p a = γ 0) :
    ∃ δ : I → ℂ, Continuous δ ∧ (∀ t, δ t ∈ B) ∧ (∀ t, p (δ t) = γ t) ∧ δ 0 = a := by
  classical
  choose! r hr hrX using fun x (hx : x ∈ X) => Metric.isOpen_iff.1 hX x hx
  obtain ⟨t, t0, tm, ⟨N, hN⟩, ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (ι := X) (c := fun x =>
      γ ⁻¹' ball x.val (r x.val)) (fun x => isOpen_ball.preimage hγ)
      (fun s _ =>
        mem_iUnion.2
          ⟨⟨γ s, hγX s⟩, show γ s ∈ ball (γ s) (r (γ s)) from mem_ball_self (hr _ (hγX s))⟩)
  have key :
    ∀ m : ℕ,
      ∃ δ : I → ℂ,
        ContinuousOn δ (Icc 0 (t m)) ∧
          (∀ s ∈ Icc 0 (t m), δ s ∈ B ∧ p (δ s) = γ s) ∧ δ 0 = a :=
    by
    intro m
    induction m with
    | zero =>
      exact
        ⟨fun _ => a, continuousOn_const, fun s hs =>
          by
          have : s = 0 := le_antisymm (t0 ▸ hs.2) hs.1
          rw [this]; exact ⟨ha, haγ⟩, rfl⟩
    | succ m ih =>
      obtain ⟨δ, h1, h2, h3⟩ := ih
      obtain ⟨x, hx⟩ := ht m
      have hm : t m ∈ Icc 0 (t m) := ⟨bot_le, le_rfl⟩
      have hmm : t m ≤ t (m + 1) := tm m.le_succ
      obtain ⟨s, k1, k2, k3, k4⟩ :=
        h.sec _ _ (hr _ x.property) (hrX _ x.property) _ (h2 _ hm).1
          (by rw [(h2 _ hm).2]; exact hx ⟨le_rfl, hmm⟩)
      rw [(h2 _ hm).2] at k4
      refine ⟨fun u => if u ≤ t m then δ u else s (γ u), ?_, fun u hu => ?_, by simp [h3]⟩
      · have hsub : Icc 0 (t (m + 1)) = Icc 0 (t m) ∪ Icc (t m) (t (m + 1)) :=
          (Icc_union_Icc_eq_Icc bot_le hmm).symm
        rw [hsub]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · exact h1.congr fun u hu => ite_eq_left hu.2
        · have : ContinuousOn (fun u => s (γ u)) (Icc (t m) (t (m + 1))) :=
            k1.comp hγ.continuousOn hx
          refine this.congr fun u hu => ?_
          rcases eq_or_lt_of_le hu.1 with h' | h'
          · simp only [← h', le_refl, ite_true, k4]
          · exact ite_eq_right (not_le.2 h')
      · by_cases hum : u ≤ t m
        · simp only [hum, ite_true]; exact h2 u ⟨hu.1, hum⟩
        · have hu' := hx ⟨(not_le.1 hum).le, hu.2⟩
          simp only [hum, ite_false]; exact ⟨k2 hu', k3 _ hu'⟩
  obtain ⟨δ, h1, h2, h3⟩ := key N
  have hu : Icc 0 (t N) = univ := by rw [hN N le_rfl]; exact eq_univ_of_forall fun s => ⟨bot_le,
      le_top⟩
  rw [hu] at h1 h2
  exact
    ⟨δ, continuousOn_univ.1 h1, fun s => (h2 s (mem_univ _)).1, fun s =>
      (h2 s (mem_univ _)).2, h3⟩

/-- **homotopy lifting** -/
theorem Cv.lift_param (h : Cv B X p) (hX : IsOpen X) {Y : Type*} [TopologicalSpace Y]
    {g : I × Y → ℂ} (hg : Continuous g) (hgX : ∀ x, g x ∈ X) {f : Y → ℂ} (hf : Continuous f)
    (hfB : ∀ y, f y ∈ B) (he : ∀ y, p (f y) = g (0, y)) :
    ∃ G : I × Y → ℂ,
      Continuous G ∧ (∀ x, G x ∈ B) ∧ (∀ x, p (G x) = g x) ∧ ∀ y, G (0, y) = f y :=
  by
  choose δ h1 h2 h3 h4 using fun y : Y =>
    h.path_lift hX (γ := fun t : I => g (t, y)) (hg.comp (Continuous.prodMk_left y))
      (fun t => hgX (t, y)) (hfB y) (he y)
  have hcont :=
    h.loc.continuous_lift (T2Space.isSeparatedMap _) (A := Y) ⟨_, hg⟩ (g := fun x =>
      ⟨δ x.2 x.1, h2 _ _⟩) (by ext x; exact h3 _ _)
      (by
        have : (fun y : Y => (⟨δ y 0, h2 _ _⟩ : B)) = fun y => ⟨f y, hfB y⟩ :=
          funext fun y => Subtype.ext (h4 y)
        change Continuous (fun y : Y => (⟨δ y 0, h2 _ _⟩ : B))
        rw [this]; exact hf.subtype_mk _)
      (fun y => (h1 y).subtype_mk _)
  exact
    ⟨fun x => δ x.2 x.1, continuous_subtypeVal.comp hcont, fun x => h2 _ _, fun x =>
      h3 _ _, h4⟩

/-- a map of a convex set lifts -/
theorem Cv.lift_on (h : Cv B X p) (hX : IsOpen X) {K : Set ℂ} (hK : Convex ℝ K)
    {g : ℂ → ℂ} (hg : ContinuousOn g K) (hgX : MapsTo g K X) {y₀ a : ℂ}
    (hy₀ : y₀ ∈ K) (ha : a ∈ B) (hPa : p a = g y₀) :
    ∃ G : ℂ → ℂ,
      ContinuousOn G K ∧ MapsTo G K B ∧ (∀ y ∈ K, p (G y) = g y) ∧ G y₀ = a :=
  by
  classical
  have hmem : ∀ x : I × K, y₀ + ((x.1 : ℝ) : ℂ) * (x.2 - y₀) ∈ K := fun x =>
    by
    have := hK hy₀ x.2.property (sub_nonneg.2 x.1.property.2) x.1.property.1 (by ring)
    convert this using 1
    simp only [Complex.real_smul]; push_cast; ring
  have hc : Continuous fun x : I × K => g (y₀ + ((x.1 : ℝ) : ℂ) * (x.2 - y₀)) :=
    hg.comp_continuous (by fun_prop) hmem
  obtain ⟨L, l1, l2, l3, l4⟩ :=
    h.lift_param hX hc (fun x => hgX (hmem x)) (f := fun _ => a)
      continuous_const (fun _ => ha) (fun y => by simp [hPa])
  refine
    ⟨fun y => if hy : y ∈ K then L (1, ⟨y, hy⟩) else 0, ?_, fun y hy => by
      simp only [hy, dite_true]; exact l2 _, fun y hy => by
      simp only [hy, dite_true]; rw [l3]; simp, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have :
      K.domRestrict (fun y => if hy : y ∈ K then L (1, ⟨y, hy⟩) else 0) =
        fun y => L (1, y) :=
      funext fun y => dite_eq_left y.property
    rw [this]; exact l1.comp (Continuous.prodMk_right (1 : I))
  · simp only [hy₀, dite_true]
    have :=
      h.uniq (S := (univ : Set I)) isPreconnected_univ (f := fun t : I =>
        L (t, ⟨y₀, hy₀⟩)) (g := fun _ => a)
        (l1.comp (Continuous.prodMk_left _)).continuousOn continuousOn_const
        (fun t _ => l2 _) (fun t _ => by rw [l3, hPa]; simp) (mem_univ 0) (l4 _)
        1 (mem_univ _)
    exact this

/-- a path on `[0, 1]` lifts, with a given value at one time -/
theorem Cv.lift_path (h : Cv B X p) (hX : IsOpen X) {γ : ℝ → ℂ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hm : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ X) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {a : ℂ} (ha : a ∈ B) (he : p a = γ t₀) :
    ∃ δ : ℝ → ℂ,
      ContinuousOn δ (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, δ t ∈ B ∧ p (δ t) = γ t) ∧ δ t₀ = a :=
  by
  have hK : Convex ℝ {z : ℂ | z.re ∈ Icc (0 : ℝ) 1} :=
    (convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm
  obtain ⟨G, g1, g2, g3, g4⟩ :=
    h.lift_on hX hK (g := fun z => γ z.re)
      (hγ.comp continuous_re.continuousOn fun z hz => hz) (fun z hz => hm _ hz) (y₀ :=
      (t₀ : ℂ)) (by simpa using ht₀) ha (by simpa using he)
  have m : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) ∈ {z : ℂ | z.re ∈ Icc (0 : ℝ) 1} := fun t ht => by
    simpa using ht
  exact
    ⟨fun t => G t, g1.comp continuous_ofReal.continuousOn m, fun t ht =>
      ⟨g2 (m t ht), by simpa using g3 _ (m t ht)⟩, g4⟩

/-! ## Instances -/

lemma cv_univ (h : Univ X p) : Cv (ball 0 1) X p :=
  ⟨isOpen_ball, convex_ball 0 1, h.diff, h.maps, h.deriv_ne, fun x r hr hb z hz hzx => by
    obtain ⟨s, h1, h2, h3, h4⟩ := h.disk_section hr hb (mem_ball_zero_iff.1 hz) hzx
    exact ⟨s, h1.continuousOn, h2, h3, h4⟩⟩

lemma cv_id : Cv univ univ id :=
  ⟨isOpen_univ, convex_univ, differentiableOn_id, mapsTo_id _, fun z _ => by simp,
    fun x r _ _ z _ _ => ⟨id, continuousOn_id, fun _ _ => mem_univ _, fun _ _ => rfl, rfl⟩⟩

/-- `z ↦ a + exp z` -/
lemma cv_exp (a : ℂ) : Cv univ { a }ᶜ (fun z => a + exp z) :=
  by
  refine
    ⟨isOpen_univ, convex_univ, by fun_prop, fun z _ h => exp_ne_zero z (by simp at h),
      fun z _ => by simp [exp_ne_zero], fun x r hr hb z _ hz => ?_⟩
  obtain ⟨G, g1, g2⟩ :=
    Lin.exists_log isOpen_ball (convex_ball x r) ⟨x, mem_ball_self hr⟩ (f := fun y => y - a)
      (by fun_prop) (fun y hy => sub_ne_zero.2 (hb hy))
  refine
    ⟨fun y => G y - G (a + exp z) + z,
      (g1.continuousOn.sub continuousOn_const).add continuousOn_const, fun _ _ =>
      mem_univ _, fun y hy => ?_, by simp⟩
  have h1 := g2 y hy
  have h2 := g2 _ hz
  rw [exp_add, exp_sub, h1, h2, add_sub_cancel_left, div_mul_cancel₀ _ (exp_ne_zero z)];
  ring

/-- the complement of a finite set has a covering of this kind -/
theorem exists_cv {A : Set ℂ} (hA : A.Finite) :
    ∃ B p, Cv B Aᶜ p ∧ ∀ x ∈ Aᶜ, ∃ u ∈ B, p u = x :=
  by
  by_cases h : A.Nontrivial
  · have hc : IsConnected Aᶜ :=
      hA.countable.isConnected_compl_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num)
    obtain ⟨p, hp⟩ := Uz.planeUnif Aᶜ hA.isClosed.isOpen_compl hc (by rwa [compl_compl])
    exact
      ⟨_, p, cv_univ hp, fun x hx =>
        hp.surj hA.isClosed.isOpen_compl hc.isPreconnected x hx⟩
  · rcases (not_nontrivial_iff.1 h).eq_empty_or_singleton with rfl | ⟨a, rfl⟩
    · exact ⟨univ, id, by rw [compl_empty]; exact cv_id, fun x _ => ⟨x, mem_univ _, rfl⟩⟩
    · exact
        ⟨univ, _, cv_exp a, fun x hx =>
          ⟨log (x - a), mem_univ _, by rw [exp_log (sub_ne_zero.2 hx)]; ring⟩⟩

end MLC.Rd
