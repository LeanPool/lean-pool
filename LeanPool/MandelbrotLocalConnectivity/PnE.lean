/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PnD
public import LeanPool.MandelbrotLocalConnectivity.CtF
public import LeanPool.MandelbrotLocalConnectivity.LcD

/-!
# Almost all leaves are good

`notes-review/AL-blueprint-A.md`, package B6; `AL-proof.md`, 5.4.

* `Cv.res`: a part of a curve. `mem_of_crs`: a curve that crosses a side class is a curve of this
  class.
* `light_mass`: **leaves with a light piece at the time `t` have width at most `2 ^ t p lightC`.**
  (W4) for `𝐟^t`, then (W3) for `ι^N`.
* `csp_finite`: the images of the cusps in level 0 are a finite set. `lift_end`: a lift that is
  complete in the sense of `Ct.Full` converges at both ends.
* `mass_le`: the leaves with a complete lift that is not good have mass at most `massC p q N ϑ`.
* **`leaves_aligned`, `leaves_leaf`: the theorem.** `full_mono`: a complete lift for `N` gives one
  for `s ≤ N`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Pn
open MLC.CanonProof MLC.Funnel MLC.CoverFacts MLC.Surf MLC.Sd MLC.Nc MLC.Tw MLC.Pw

/-! ## 1. Parts of curves -/

/-- a part of a curve -/
def res (c : Cv) (u v : ℝ) (h : u < v) (hs : Ioo u v ⊆ Ioo c.a c.b) : Cv where
  a := u
  b := v
  γ := c.γ
  γ' := c.γ'
  X := c.X
  lt := h
  cont := c.cont.mono hs
  cnt := c.cnt
  der t ht := c.der t ⟨hs ht.1, ht.2⟩

variable {p q : ℕ} [NeZero p] [NeZero q]

omit [NeZero p] [NeZero q] in
/-- a curve that crosses a side class is a curve of the class -/
theorem mem_of_crs {P : ZMod p → ℂ → ℂ} {h : ZMod p → ℝ} {x : ZMod p → ℤ → ℝ} {b : SC P h x}
    (hf : b.Full) (hP : DifferentiableOn ℂ (P b.e) (S (h b.e)))
    (hP' : ∀ z ∈ S (h b.e), deriv (P b.e) z ≠ 0) {c : Cv} {δ : ℝ → ℂ}
    (hc : ∀ y ∈ Ioo c.a c.b, c.γ y = δ y) (H : Crs b fun y => δ (c.a + y * (c.b - c.a))) :
    b.Mem c := by
  obtain ⟨κ, s, t, k1, k2, k3, k4, k5, k6, k7⟩ := H
  have hd : 0 < c.b - c.a := sub_pos.2 c.lt
  set φ : ℝ → ℝ := fun y => (y - c.a) / (c.b - c.a) with hφ
  have p1 : MapsTo φ (Ioo c.a c.b) (Ioo 0 1) := fun y hy =>
    ⟨div_pos (by linarith [hy.1]) hd, (div_lt_one hd).2 (by linarith [hy.2])⟩
  have p2 : Continuous φ := by fun_prop
  have p3 : ∀ y, c.a + φ y * (c.b - c.a) = y := fun y => by
    rw [hφ]; dsimp only
    rw [div_mul_cancel₀ _ hd.ne']; ring
  have p4 : Tendsto φ (𝓝[>] c.a) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨(p2.tendsto' _ _ (by simp [hφ])).mono_left nhdsWithin_le_nhds, by
        filter_upwards [Ioo_mem_nhdsGT c.lt] with y hy using (p1 hy).1⟩
  have p5 : Tendsto φ (𝓝[<] c.b) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2
      ⟨(p2.tendsto' _ _ (by rw [hφ]; exact div_self hd.ne')).mono_left nhdsWithin_le_nhds,
        by filter_upwards [Ioo_mem_nhdsLT c.lt] with y hy using (p1 hy).2⟩
  have k8 : ∀ y ∈ Ioo c.a c.b, κ (φ y) ∈ S (h b.e) ∧ P b.e (κ (φ y)) = c.γ y := fun y hy =>
    ⟨k2 (p1 hy), by rw [k3 _ (p1 hy)]; dsimp only; rw [p3, hc y hy]⟩
  refine
    ⟨c.lift (isOpen_S _) hP hP' (g := fun y => κ (φ y)) (k1.comp p2.continuousOn p1) k8, ?_,
      rfl, rfl, fun y hy => (k8 y hy).2.symm⟩
  obtain ⟨e1, e2, e3, e4⟩ := hf
  refine mem_sides.2 ⟨fun y hy => (k8 y hy).1, ⟨s, ?_, k6.comp p4⟩, t, ?_, k7.comp p5⟩
  · rw [e1, e2]; exact k4
  · rw [e3, e4]; exact k5

/-! ## 2. The width of the leaves with a light piece -/
section
variable {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ} {a : ZMod p → ℂ} {θ : Pt p q → ℝ}
  {Z : Set ℂ} {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ} {Θ Θ' : ℂ → ℂ}
  {h : ℕ → ZMod p → ℝ} {P J : ℕ → ZMod p → ℂ → ℂ} {B : ℕ → ZMod p → ℝ ≃o ℝ}
  {x : ZMod p → ℤ → ℝ} {pt : ZMod p → ℤ → Pt p q} {R : ZMod p → ℂ → FL p q}
  {g : ZMod p → ℤ → FL p q} (F : Frm c r K a θ Z U C fs is Θ h P J B x pt R g)
include F

/-- **The leaves with a light piece at the time `t`.** -/
theorem light_mass (hh : ∀ i, h 0 i ≤ 1) (ϑ : ℝ≥0∞) (t s : ℕ) {Γ : Set Cv}
    (hΓ : ∀ c ∈ Γ, c.a = 0 ∧ c.b = 1 ∧ ∃ l : ℝ → ℂ, ContinuousOn l (Icc 0 1) ∧ MapsTo l (Icc 0 1)
        (U (t + s)) ∧ (∀ y ∈ Ioo (0 : ℝ) 1, ft is 0 (t + s) (l y) = c.γ y) ∧
      ∃ u v, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧ ∃ b : SC (P s) (h s) (mk' x (B s)), b.Full ∧ b.w ≤ ϑ ∧ Crs b
          fun y => ft fs s t (l (u + y * (v - u)))) : pw Γ ≤ 2 ^ t * (p * Lc.lightC p q ϑ) := by
  have T := F.tow
  have hA := fun k => ac_of (T.holes k) (F.cvs.cov k)
  have hs : ∀ i, h s i ≤ 1 := fun i => ((imm0 T s).height (hA s i) (hA 0 i)).trans (hh i)
  have X' : Marks q (mk' x (B s)) := F.mks.pull (B s) fun e => (F.cvs.bd s e).per
  -- the light curves in level `s`
  set L : Set Cv := ⋃ e ∈ (Finset.univ : Finset (ZMod p)), {c | ∃ b : SC (P s) (h s)
      (mk' x (B s)), b.e = e ∧ b.Full ∧ b.w ≤ ϑ ∧ b.Mem c} with hL
  have L1 : pw L ≤ p * Lc.lightC p q ϑ := (Lc.pw_fin _ _ fun e _ => Lc.light_le (T.holes s)
      (F.cvs.cov s) X' e (hs e) ϑ).trans (by rw [Finset.card_univ, ZMod.card])
  have L2 : ∀ c c' : Cv, c ∈ L → c'.a = c.a → c'.b = c.b → (∀ y ∈ Ioo c.a c.b, c'.γ y = c.γ y)
      → c' ∈ L := fun c c' hc e1 e2 e3 => by
    obtain ⟨e, he, b, b1, b2, b3, k, b4, b5, b6, b7⟩ := mem_iUnion₂.1 hc
    exact mem_iUnion₂.2 ⟨e, he, b, b1, b2, b3, k, b4, b5.trans e1.symm, b6.trans e2.symm,
        fun y hy => by rw [e3 y (by rw [← b5, ← b6]; exact hy)]; exact b7 y hy⟩
  have hU : U (s + t) = U (t + s) := by rw [add_comm]
  have hF : DifferentiableOn ℂ (ft fs s t) (U (t + s)) := hU ▸ T.ft_holo s t
  -- the pieces in `U N`
  set G : Set Cv := {g | In g (U (t + s)) ∧ ∃ c ∈ L, Img (ft fs s t) g c} with hG
  have G1 : pw G ≤ 2 ^ t * (p * Lc.lightC p q ϑ) := by
    refine (w4 (d := 2 ^ t) (Γ := G) (T.opn _) hF (fun w => by rw [← hU]; exact T.f_fib s t w)
        fun g hg => hg.1).trans ?_
    push_cast
    gcongr
    refine (pw_mono ?_).trans L1
    rintro c ⟨g, ⟨-, c', hc', h1, h2, h3⟩, h4, h5, h6⟩
    exact L2 c' c hc' (h4.symm.trans h1) (h5.symm.trans h2) fun y hy => by
      have hy' : y ∈ Ioo g.a g.b := by rw [h1, h2]; exact hy
      rw [h6 y hy', h3 y hy']
  have I := imm0 T (t + s)
  refine (w3 (Γ' := G) (T.opn (t + s)) I.holo (by
    convert countable_empty using 1
    exact eq_empty_of_forall_notMem fun z hz => I.imm z hz.1 hz.2)
    (fun g hg => hg.1) fun c hc => ?_).trans G1
  obtain ⟨c0, c1, l, l1, l2, l3, u, v, hu, huv, hv, b, b1, b2, b3⟩ := hΓ c hc
  have hsub : Ioo c.a c.b ⊆ Icc (0 : ℝ) 1 := by rw [c0, c1]; exact Ioo_subset_Icc_self
  set k : Cv := c.lift (T.opn (t + s)) I.holo I.imm (g := l) (l1.mono hsub) fun y hy => ⟨l2 (hsub
      hy), l3 y (by rwa [c0, c1] at hy)⟩ with hk
  have hs' : Ioo u v ⊆ Ioo c.a c.b := by rw [c0, c1]; exact Ioo_subset_Ioo hu hv
  set k' : Cv := res k u v huv hs' with hk'
  have hin : In k' (U (t + s)) := fun y hy => l2 (hsub (hs' hy))
  refine ⟨k', ⟨hin, k'.map (T.opn _) hF hin, mem_iUnion₂.2 ⟨b.e, Finset.mem_univ _, b, rfl, b1,
      b2, ?_⟩, k'.map_img _ hF hin⟩, res c u v huv hs', ⟨rfl, rfl, fun y hy => ?_⟩, hs',
      fun y _ => rfl⟩
  · exact mem_of_crs b1 (hA s b.e).diff (hA s b.e).deriv_ne (δ := fun y => ft fs s t (l y))
      (fun y _ => rfl) b3
  · exact (l3 y (by have := hs' hy; rwa [c0, c1] at this)).symm

/-! ## 3. The cusps, and complete lifts -/

/-- the points of level 0 over which there is a cusp at a time `t ≤ N` -/
def csp (a : ZMod p → ℂ) (U : ℕ → Set ℂ) (fs is : ℕ → ℂ → ℂ) (Θ : ℂ → ℂ) (N : ℕ) : Set ℂ :=
  {w |
    ∃ t s, t + s = N ∧ ∃ z ∈ U N, ft is 0 N z = w ∧ ∃ j, Θ (ft fs 0 t (ft is t s z)) = a j}

omit [NeZero q] F in
lemma fin_of_fib {A : Set ℂ} {φ : ℂ → ℂ} {d : ℕ} (h : ∀ w, {z ∈ A | φ z = w}.encard ≤ d)
    {E : Set ℂ} (hE : E.Finite) : {z ∈ A | φ z ∈ E}.Finite :=
  by
  have : {z ∈ A | φ z ∈ E} = ⋃ w ∈ E, {z ∈ A | φ z = w} := by ext z; simp
  rw [this]
  exact hE.biUnion fun w _ => finite_of_encard_le_coe (h w)

theorem csp_finite (N : ℕ) : (csp a U fs is Θ N).Finite := by
  have T := F.tow
  -- one time
  have key : ∀ t s, t + s = N → {z ∈ U N | ∃ j, Θ (ft fs 0 t (ft is t s z)) = a j}.Finite :=
      fun t s hN => by
    subst hN
    have hE : {w ∈ U s | ∃ j, w ∈ ⋃ i, C s i ∧ Θ (ft is 0 s w) = a j}.Finite := by
      have h1 : ∀ i j, {w ∈ C s i | Θ (ft is 0 s w) = a j}.Subsingleton := fun i j w hw w' hw' => by
        obtain ⟨O, o1, o2, o3, o4⟩ := (imm0 T s).near i
        refine o4 (o2 hw.1) (o2 hw'.1) (F.mrk.inj ((imm0 T s).maps (o3 (o2 hw.1)))
            ((imm0 T s).maps (o3 (o2 hw'.1))) (hw.2.trans hw'.2.symm))
      refine (finite_iUnion fun i => finite_iUnion fun j => (h1 i j).finite).subset ?_
      rintro w ⟨-, j, h2, h3⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 h2
      exact mem_iUnion₂.2 ⟨i, j, hi, h3⟩
    refine (fin_of_fib (A := U (t + s)) (fun w => by rw [add_comm t s]; exact T.f_fib s t w)
        hE).subset ?_
    rintro z ⟨hz, j, hj⟩
    refine ⟨hz, cm_mem T hz, j, ?_, by rw [← cm T hz]; exact hj⟩
    obtain ⟨i, -, hi⟩ := cusp_mem F.nest j
    rw [← hj, cm T hz] at hi
    have h1 := F.mrk.mem_of ((imm0 T s).maps (cm_mem T hz)) hi
    exact mem_iUnion.2 ⟨fl i, by rw [← (imm0 T s).pre]; exact ⟨cm_mem T hz, h1⟩⟩
  have h1 : csp a U fs is Θ N ⊆ ⋃ t ∈ Finset.range (N + 1), ft is 0 N '' {z ∈ U N | ∃ j,
      Θ (ft fs 0 t (ft is t (N - t) z)) = a j} := by
    rintro w ⟨t, s, hN, z, hz, rfl, h2⟩
    refine mem_iUnion₂.2 ⟨t, Finset.mem_range.2 (by omega), z, ⟨hz, ?_⟩, rfl⟩
    rwa [show N - t = s by omega]
  exact ((Finset.range (N + 1)).finite_toSet.biUnion fun t ht => (key t (N - t)
      (by have := Finset.mem_range.1 ht; omega)).image _).subset h1

omit F [NeZero q] in
/-- a lift by `ι^N` that tends to a flower, converges, if its image converges -/
theorem lift_end (T : Tower p U C fs is) {N : ℕ} {i : ZMod p} {l : ℝ → ℂ} {f : Filter ℝ}
    [f.NeBot] (hl : Tendsto l f (𝓝ˢ (C N i))) {v : ℂ}
    (hv : Tendsto (fun y => ft is 0 N (l y)) f (𝓝 v)) :
    ∃ w ∈ C N i, ft is 0 N w = v ∧ Tendsto l f (𝓝 w) :=
  by
  have I := imm0 T N
  obtain ⟨O, o1, o2, o3, o4⟩ := I.near i
  refine
    land_lift o1 ((T.holes N).compact i) o2 o4 (I.holo.continuousOn.mono o3)
      (fun V hV hVo => isOpen_iff_mem_nhds.2 ?_) hl hv
  rintro _ ⟨z, hz, rfl⟩
  have hz' := o3 (hV hz)
  rw [←
    ((I.holo.analyticAt ((T.opn N).mem_nhds hz')).hasStrictDerivAt).map_nhds_eq
      (I.imm z hz')]
  exact image_mem_map (hVo.mem_nhds hz)
end

/-! ## 4. Almost all leaves are good -/
section
variable {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ} {a : ZMod p → ℂ} {θ : Pt p q → ℝ}
  {Z : Set ℂ} {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ} {Θ Θ' : ℂ → ℂ}
  {h : ℕ → ZMod p → ℝ} {P J : ℕ → ZMod p → ℂ → ℂ} {B : ℕ → ZMod p → ℝ ≃o ℝ}
  {x : ZMod p → ℤ → ℝ} {pt : ZMod p → ℤ → Pt p q} {R : ZMod p → ℂ → FL p q}
  {g : ZMod p → ℤ → FL p q} (F : Frm c r K a θ Z U C fs is Θ h P J B x pt R g)
include F

/-- a complete lift that avoids the cusps is good, or has a light piece at some time -/
theorem good_or {N : ℕ} (ϑ : ℝ≥0∞) {i i' : ZMod p} {G : ℝ → ℂ} (hG : ContinuousOn G (Ioo 0 1))
    (hGU : ∀ y ∈ Ioo (0 : ℝ) 1, G y ∈ U N) (h0 : Tendsto G (𝓝[>] 0) (𝓝ˢ (C N i)))
    (h1 : Tendsto G (𝓝[<] 1) (𝓝ˢ (C N i')))
    (ho : ∀ y ∈ Ioo (0 : ℝ) 1, ∀ j, ft is 0 N (G y) ∉ C 0 j) (hc : ∀ y ∈ Ioo (0 : ℝ) 1,
        ft is 0 N (G y) ∉ csp a U fs is Θ N) {v v' : ℂ} (hv : Tendsto (fun y => ft is 0 N (G y))
        (𝓝[>] 0) (𝓝 v))
    (hv' : Tendsto (fun y => ft is 0 N (G y)) (𝓝[<] 1) (𝓝 v')) (hvc : v ∉ csp a U fs is Θ N)
        (hvc' : v' ∉ csp a U fs is Θ N) :
    ∃ l : ℝ → ℂ, ContinuousOn l (Icc 0 1) ∧ MapsTo l (Icc 0 1) (U N) ∧ (∀ y ∈ Ioo (0 : ℝ) 1, l y =
        G y) ∧ (Good a U C fs is Θ h P B x q N ϑ i i' l ∨
      ∃ t s, t + s = N ∧ ∃ u v, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧ ∃ b : SC (P s) (h s) (mk' x (B s)),
          b.Full ∧ b.w ≤ ϑ ∧ Crs b fun y => ft fs s t (l (u + y * (v - u)))) := by
  have T := F.tow
  have I := imm0 T N
  obtain ⟨w, w1, w2, w3⟩ := lift_end T h0 hv
  obtain ⟨w', w1', w2', w3'⟩ := lift_end T h1 hv'
  obtain ⟨l, l1, l2, l3, l4⟩ := ext_of hG w3 w3'
  -- the three kinds of points
  have key : ∀ y ∈ Icc (0 : ℝ) 1, l y ∈ U N ∧ ft is 0 N (l y) ∉ csp a U fs is Θ N := fun y hy => by
    rcases hy.1.eq_or_lt with rfl | h2
    · rw [l2, w2]; exact ⟨(T.holes N).sub i w1, hvc⟩
    rcases hy.2.eq_or_lt with rfl | h3
    · rw [l3, w2']; exact ⟨(T.holes N).sub i' w1', hvc'⟩
    · rw [l4 y ⟨h2, h3⟩]; exact ⟨hGU y ⟨h2, h3⟩, hc y ⟨h2, h3⟩⟩
  refine ⟨l, l1, fun y hy => (key y hy).1, l4, ?_⟩
  by_cases hw : ∃ t s, t + s = N ∧ ∃ u v, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧ ∃ b : SC (P s) (h s)
      (mk' x (B s)), b.Full ∧ b.w ≤ ϑ ∧ Crs b fun y => ft fs s t (l (u + y * (v - u)))
  · exact .inr hw
  · refine .inl ⟨l1, fun y hy => (key y hy).1, l2 ▸ w1, l3 ▸ w1', fun y hy j hj => ho y hy j ?_,
      fun t s hN y hy j e => (key y hy).2 ⟨t, s, hN, l y, (key y hy).1, rfl, j, e⟩,
      fun t s hN u v hp b b1 b2 => .inr (not_le.1 fun b3 => ?_)⟩
    · rw [← l4 y hy]
      rw [← I.pre j] at hj; exact hj.2
    · exact hw ⟨t, s, hN, u, v, hp.1, hp.2.1, hp.2.2.1, b, b1, b3, b2⟩

/-- the leaf `ℓ` has a good lift by `ι^N` -/
def GoodL {lw : ZMod p → ℝ} {Ce : ℝ} (a : ZMod p → ℂ) (fs is : ℕ → ℂ → ℂ) (Θ : ℂ → ℂ)
    (h : ℕ → ZMod p → ℝ) (P : ℕ → ZMod p → ℂ → ℂ) (B : ℕ → ZMod p → ℝ ≃o ℝ)
    (x : ZMod p → ℤ → ℝ) (q N : ℕ) (ϑ : ℝ≥0∞) (D : Canon (U 0) (C 0) lw Ce)
    (ℓ : Fin D.m × ℝ) : Prop :=
  ∃ l : ℝ → ℂ,
    (∀ y ∈ Ioo (0 : ℝ) 1, ft is 0 N (l y) = lp D.qh (ℓ, y)) ∧
      Good a U C fs is Θ h P B x q N ϑ (D.hs ℓ.1) (D.ht ℓ.1) l

/-- the constant: the mass of the leaves with a light piece -/
noncomputable def massC (p q N : ℕ) (ϑ : ℝ≥0∞) : ℝ≥0∞ :=
  (3 * p : ℕ) * ((N + 1 : ℕ) * (2 ^ N * (p * Lc.lightC p q ϑ)))

/-- **The leaves with a complete lift that is not good have bounded mass.** -/
theorem mass_le (hh : ∀ i, h 0 i ≤ 1) {lw : ZMod p → ℝ} {Ce : ℝ} (D : Canon (U 0) (C 0) lw Ce)
    (N : ℕ) (ϑ : ℝ≥0∞) :
    lm D.XH {ℓ | ℓ ∈ Lv D.XH ∧ Ct.Full is N D ℓ ∧ ¬ GoodL a fs is Θ h P B x q N ϑ D ℓ}
        ≤ massC p q N ϑ := by
  set Bad := {ℓ | ℓ ∈ Lv D.XH ∧ Ct.Full is N D ℓ ∧ ¬ GoodL a fs is Θ h P B x q N ϑ D ℓ} with hBad
  -- one rectangle
  have one : ∀ α, volume {y | (α, y) ∈ Bad} ≤ (N + 1 : ℕ) * (2 ^ N * (p * Lc.lightC p q ϑ)) :=
      fun α => by
    have hq := D.rh.hol α
    have hi := D.rh.inj α
    have hsub : D.qh α '' Bx (D.XH α) ⊆ U 0 \ ⋃ i, C 0 i :=
      by rintro _ ⟨z, hz, rfl⟩; exact D.rh.maps α hz
    have hl := leaves_land hq hi ((F.bdd 0).subset (hsub.trans sdiff_subset)) (csp_finite F
        N).countable
    set X : ℕ → Set ℝ := fun t => {y | y ∈ Ioo 0 (D.XH α) ∧ ∃ s, t + s = N ∧ ∃ l : ℝ → ℂ,
        ContinuousOn l (Icc 0 1) ∧ MapsTo l (Icc 0 1) (U N) ∧ (∀ z ∈ Ioo (0 : ℝ) 1,
        ft is 0 N (l z) = D.qh α (y + z * I)) ∧
      ∃ u v, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧ ∃ b : SC (P s) (h s) (mk' x (B s)), b.Full ∧ b.w ≤ ϑ ∧ Crs b
          fun y => ft fs s t (l (u + y * (v - u)))} with hX
    have X1 : ∀ t ∈ Finset.range (N + 1), volume (X t) ≤ 2 ^ N * (p * Lc.lightC p q ϑ) :=
        fun t ht => by
      have htN : t ≤ N := by have := Finset.mem_range.1 ht; omega
      refine (leaf_lower (X := X t) hq hi fun y hy => hy.1).trans ((light_mass F hh ϑ t (N - t)
          ?_).trans (by gcongr; exact one_le_two))
      rintro c ⟨y, ⟨-, s, hs, l, l1, l2, l3, l4⟩, c1, c2, c3⟩
      obtain rfl : s = N - t := by omega
      rw [hs]
      exact ⟨c1, c2, l, l1, l2, fun z hz => (l3 z hz).trans (c3 z hz).symm, l4⟩
    have X2 : {y | (α, y) ∈ Bad} ⊆ {y | ¬ (y ∈ Ioo 0 (D.XH α) → (∃ z ∉ csp a U fs is Θ N,
        Tendsto (fun w : ℝ => D.qh α (y + w * I)) (𝓝[>] 0) (𝓝 z)) ∧ (∃ z ∉ csp a U fs is Θ N,
        Tendsto (fun w : ℝ => D.qh α (y + w * I)) (𝓝[<] 1) (𝓝 z)) ∧
        ∀ w ∈ Ioo (0 : ℝ) 1, D.qh α (y + w * I) ∉ csp a U fs is Θ N)} ∪ ⋃ t ∈ Finset.range (N +
            1), X t := by
      rintro y ⟨hy, ⟨G, g1, g2, g3, g4⟩, hng⟩
      by_cases hland : y ∈ Ioo 0 (D.XH α) → (∃ z ∉ csp a U fs is Θ N, Tendsto (fun w : ℝ => D.qh α
          (y + w * I)) (𝓝[>] 0) (𝓝 z)) ∧ (∃ z ∉ csp a U fs is Θ N, Tendsto (fun w : ℝ => D.qh α (y
          + w * I)) (𝓝[<] 1) (𝓝 z)) ∧
        ∀ w ∈ Ioo (0 : ℝ) 1, D.qh α (y + w * I) ∉ csp a U fs is Θ N
      · right
        obtain ⟨⟨z, z1, z2⟩, ⟨z', z1', z2'⟩, h3⟩ := hland hy
        have e : ∀ w ∈ Ioo (0 : ℝ) 1, ft is 0 N (G w) = D.qh α (y + w * I) := fun w hw => (g2 w
            hw).2
        obtain ⟨l, l1, l2, l3, l4⟩ := good_or F ϑ g1 (fun w hw => (g2 w hw).1) g3 g4 (fun w hw j
            hj => (hsub ⟨_, bx_pt hy hw, rfl⟩).2 (mem_iUnion.2 ⟨j, by rw [← e w hw]; exact hj⟩))
            (fun w hw => by rw [e w hw]; exact h3 w hw)
          (z2.congr' (by filter_upwards [Ioo_mem_nhdsGT one_pos] with w hw using (e w hw).symm))
              (z2'.congr' (by filter_upwards [Ioo_mem_nhdsLT one_pos] with w hw using (e w
              hw).symm)) z1 z1'
        have e' : ∀ w ∈ Ioo (0 : ℝ) 1, ft is 0 N (l w) = D.qh α (y + w * I) := fun w hw => by rw
            [l3 w hw, e w hw]
        rcases l4 with l4 | ⟨t, s, hN, l4⟩
        · exact absurd ⟨l, e', l4⟩ hng
        · exact mem_iUnion₂.2 ⟨t, Finset.mem_range.2 (by omega), hy, s, hN, l, l1, l2, e', l4⟩
      · exact .inl hland
    refine (measure_mono X2).trans ((measure_union_le _ _).trans ?_)
    rw [show volume {y | ¬ (y ∈ Ioo 0 (D.XH α) → _)} = 0 from hl, zero_add]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum X1).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [lm, FunLike.coe_sum, Finset.sum_apply]
  calc _ ≤ ∑ _α : Fin D.m, ((N + 1 : ℕ) * (2 ^ N * (p * Lc.lightC p q ϑ)) : ℝ≥0∞) :=
      Finset.sum_le_sum fun α _ => by
        rw [(measurableEmbedding_prodMk_left α).map_apply]
        exact (Measure.restrict_apply_le _ _).trans (one α)
    _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, massC]
        gcongr; exact D.card
end

omit [NeZero p] [NeZero q] in
lemma massC_ne_top (N : ℕ) {ϑ : ℝ≥0∞} (h : ϑ ≠ ⊤) : massC p q N ϑ ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top (by simp)
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (Lc.lightC_ne_top p q h))))

/-! ## 5. The theorem -/

/--
**A good leaf at the time `t`** in the sense of `Nc.Leaf`, for a marking `Θt` of the level `t`.
-/
theorem Good.leaf {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ} {a : ZMod p → ℂ}
    {θ : Pt p q → ℝ} {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ}
    {Θ Θt : ℂ → ℂ} {h : ℕ → ZMod p → ℝ} {P : ℕ → ZMod p → ℂ → ℂ} {B : ℕ → ZMod p → ℝ ≃o ℝ}
    {x : ZMod p → ℤ → ℝ} (Ne : NestP c r p q K a θ) (T : Tower p U C fs is) {N : ℕ}
    {ϑ : ℝ≥0∞} {i i' : ZMod p} {l : ℝ → ℂ} (G : Good a U C fs is Θ h P B x q N ϑ i i' l)
    {t s : ℕ} (hN : t + s = N) (M : Mrk K (U t) (C t) Θt)
    (hs : ∀ z ∈ U t, (f c)^[t] (Θt z) = Θ (ft fs 0 t z))
    (hp :
      ∀ u v,
        PcF (ft fs 0 t) (C 0) (fun y => ft is t s (l y)) u v →
          ∃ τ,
            InC r K a θ (fun y => Θ (ft fs 0 t (ft is t s (l (u + y * (v - u)))))) τ ∧
              Okay τ) :
    Nc.Leaf c r K a θ t (U t) (C 0) Θ Θt (ft fs 0 t) (fun y => ft is t s (l y)) i i' :=
  by
  subst hN
  have I := T.imm t s
  have hm : MapsTo (fun y => ft is t s (l y)) (Icc 0 1) (U t) := fun y hy =>
    I.maps (G.maps hy)
  have hc : ContinuousOn (fun y => ft is t s (l y)) (Icc 0 1) :=
    I.holo.continuousOn.comp G.cont G.maps
  have hcu : ∀ y ∈ Icc (0 : ℝ) 1, ∀ j, (f c)^[t] (Θt (ft is t s (l y))) ≠ a j :=
    fun y hy j => by rw [hs _ (hm hy)]; exact G.cusp t s rfl y hy j
  have hit : ∀ (t : ℕ) j, (f c)^[t] (a j) = a (j + t) := fun t => by
    induction t with
    | zero => simp
    | succ t ih => intro j; rw [iterate_succ_apply, Ne.cyc, ih]; congr 1; push_cast; ring
  obtain ⟨k, k1, k2⟩ :=
    M.petal (show ft is t s (l 0) ∈ C t i from I.img i ▸ mem_image_of_mem _ G.start)
  obtain ⟨k', k1', k2'⟩ :=
    M.petal (show ft is t s (l 1) ∈ C t i' from I.img i' ▸ mem_image_of_mem _ G.stop)
  refine
    ⟨hc, hm,
      ⟨k, k', k1, k1', M.cont.comp hc hm, k2, k2', fun y hy j e =>
        hcu y hy (j + t) (by rw [e, hit]), fun y hy j hj => ?_⟩,
      hcu, hp⟩
  have h1 := M.mem_of (hm (Ioo_subset_Icc_self hy)) hj
  exact G.off y hy (fl j) (by rw [← I.pre]; exact ⟨G.maps (Ioo_subset_Icc_self hy), h1⟩)

end MLC.Pn
