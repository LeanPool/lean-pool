/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PnC
public import LeanPool.MandelbrotLocalConnectivity.GaG
public import LeanPool.MandelbrotLocalConnectivity.PnB
public import LeanPool.MandelbrotLocalConnectivity.PwE

/-!
# Good leaves are aligned

`notes-review/AL-blueprint-A.md`, package B6; `AL-proof.md`, 5.4 and 6.

* `Cvs`: the annular covers of all levels `U k`, with the lifts of `ι^k`. `Frm`: the setting: a
  nest, a tower, a marking of level 0, covers, marks, words.
* `Good N ϑ i i' l`: `l` is a curve in `U N` from the flower `i` to the flower `i'`, without cusps
  at the times `t ≤ N`, and each piece at each time is trivial or has a side class of width
  greater than `ϑ`.
* `piece_class`: each piece of a good leaf has a side class in level 0 that is trivial or wider
  than `ϑ`.
* `aligned`: **the classes of the pieces of good leaves are aligned** at the times `t ≤ N - L`, `L
  = 2 (3 (q + 1)² + q²) p`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real ENNReal

namespace MLC.Pn
open MLC.CanonProof MLC.Funnel MLC.CoverFacts MLC.Surf MLC.Sd MLC.Nc MLC.Tw

variable {p q : ℕ} [NeZero p] [NeZero q]

/--
annular covers at all levels, and the lifts `J k` of `ι^k` to them, with boundary values `B k`
-/
structure Cvs (U : ℕ → Set ℂ) (C : ℕ → ZMod p → Set ℂ) (is : ℕ → ℂ → ℂ) (h : ℕ → ZMod p → ℝ)
    (P J : ℕ → ZMod p → ℂ → ℂ) (B : ℕ → ZMod p → ℝ ≃o ℝ) : Prop where
  cov : ∀ k i, Height.AnnularCover (U k) (⋃ j, C k j) (C k i) (h k i) (P k i)
  bd : ∀ k i, Bd (J k i) (h k i) (h 0 i) (B k i)
  eq : ∀ k i, ∀ z ∈ S (h k i), P 0 i (J k i z) = ft is 0 k (P k i z)

omit [NeZero q] in
/-- the covers of level 0 are given -/
theorem exists_cvs {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ}
    (T : Tower p U C fs is) (hb : ∀ k, Bornology.IsBounded (U k)) {h₀ : ZMod p → ℝ}
    {P₀ : ZMod p → ℂ → ℂ}
    (hA : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h₀ i) (P₀ i)) :
    ∃ h P J B, h 0 = h₀ ∧ P 0 = P₀ ∧ Cvs U C is h P J B :=
  by
  have h1 :
    ∀ k i,
      ∃ h P,
        Height.AnnularCover (U k) (⋃ j, C k j) (C k i) h P ∧
          (k = 0 → h = h₀ i ∧ P = P₀ i) :=
    fun k i => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨_, _, hA i, fun _ => ⟨rfl, rfl⟩⟩
    · have H := T.holes k
      obtain ⟨ψ, a, u⟩ := H.unif
      obtain ⟨h, P, A, -⟩ :=
        Pw.exists_annular_family (T.opn k)
          (u.image ▸
            ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩).image _
              u.diff.continuousOn)
          (hb k) H.compact H.conn H.full H.nontriv H.disj H.sub i
      exact ⟨h, P, A, fun e => absurd e hk.ne'⟩
  choose h P A h2 using h1
  have e1 : h 0 = h₀ := funext fun i => (h2 0 i rfl).1
  have e2 : P 0 = P₀ := funext fun i => (h2 0 i rfl).2
  choose J B h3 h4 using fun k i =>
    (imm0 T k).exists_lift (i := i) (ac_of (T.holes k) (A k) i) (ac_of (T.holes 0) (A 0) i)
  exact ⟨h, P, J, B, e1, e2, A, h3, h4⟩

/-- **The setting.** -/
structure Frm (c : ℂ) (r : ℝ → ℝ → ℂ) (K : Pt p q → Set ℂ) (a : ZMod p → ℂ) (θ : Pt p q → ℝ)
    (Z : Set ℂ) (U : ℕ → Set ℂ) (C : ℕ → ZMod p → Set ℂ) (fs is : ℕ → ℂ → ℂ) (Θ : ℂ → ℂ)
    (h : ℕ → ZMod p → ℝ) (P J : ℕ → ZMod p → ℂ → ℂ) (B : ℕ → ZMod p → ℝ ≃o ℝ)
    (x : ZMod p → ℤ → ℝ) (pt : ZMod p → ℤ → Pt p q) (R : ZMod p → ℂ → FL p q)
    (g : ZMod p → ℤ → FL p q) : Prop where
  nest : Nest c r p q K a θ Z
  tow : Tower p U C fs is
  mrk : Mrk K (U 0) (C 0) Θ
  bdd : ∀ k, Bornology.IsBounded (U k)
  cvs : Cvs U C is h P J B
  mks : Marks q x
  side : ∀ e, Side r K a θ Θ (P 0 e) (h 0 e) e (x e) (pt e)
  wds : Words r θ Θ (P 0) (h 0) x R g

/-- **A good leaf** `l` of `U N`: no cusps, no light pieces. -/
structure Good (a : ZMod p → ℂ) (U : ℕ → Set ℂ) (C : ℕ → ZMod p → Set ℂ) (fs is : ℕ → ℂ → ℂ)
    (Θ : ℂ → ℂ) (h : ℕ → ZMod p → ℝ) (P : ℕ → ZMod p → ℂ → ℂ) (B : ℕ → ZMod p → ℝ ≃o ℝ)
    (x : ZMod p → ℤ → ℝ) (q N : ℕ) (ϑ : ℝ≥0∞) (i i' : ZMod p) (l : ℝ → ℂ) : Prop where
  cont : ContinuousOn l (Icc 0 1)
  maps : MapsTo l (Icc 0 1) (U N)
  start : l 0 ∈ C N i
  stop : l 1 ∈ C N i'
  off : ∀ y ∈ Ioo (0 : ℝ) 1, ∀ j, l y ∉ C N j
  cusp : ∀ t s, t + s = N → ∀ y ∈ Icc (0 : ℝ) 1, ∀ j, Θ (ft fs 0 t (ft is t s (l y))) ≠ a j
  wide :
    ∀ t s,
      t + s = N →
        ∀ u v,
          PcF (ft fs 0 t) (C 0) (fun y => ft is t s (l y)) u v →
            ∀ b : SC (P s) (h s) (mk' x (B s)),
              b.Full → Crs b (fun y => ft fs s t (l (u + y * (v - u)))) → b.Trv q ∨ ϑ < b.w

section
variable {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ} {a : ZMod p → ℂ} {θ : Pt p q → ℝ}
  {Z : Set ℂ} {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ} {Θ Θ' : ℂ → ℂ}
  {h : ℕ → ZMod p → ℝ} {P J : ℕ → ZMod p → ℂ → ℂ} {B : ℕ → ZMod p → ℝ ≃o ℝ}
  {x : ZMod p → ℤ → ℝ} {pt : ZMod p → ℤ → Pt p q} {R : ZMod p → ℂ → FL p q}
  {g : ZMod p → ℤ → FL p q} (F : Frm c r K a θ Z U C fs is Θ h P J B x pt R g)
include F

/--
a piece at time `t` of a curve in `U N`, upstairs and downstairs. No condition on the width.
-/
theorem piece_push {t s : ℕ} {l : ℝ → ℂ} (l1 : ContinuousOn l (Icc 0 1))
    (l2 : MapsTo l (Icc 0 1) (U (t + s)))
    (l3 : ∀ y ∈ Icc (0 : ℝ) 1, ∀ j, Θ (ft fs 0 t (ft is t s (l y))) ≠ a j) {u v : ℝ}
    (hp : PcF (ft fs 0 t) (C 0) (fun y => ft is t s (l y)) u v) :
    ∃ (b' : SC (P s) (h s) (mk' x (B s))) (b : SC (P 0) (h 0) x),
      b'.Full ∧
        b.Full ∧
          b'.w ≤ b.w ∧
            (b'.Trv q → b.Trv q) ∧
              Crs b' (fun y => ft fs s t (l (u + y * (v - u)))) ∧
                Crs b (fun y => ft fs 0 t (ft is t s (l (u + y * (v - u))))) ∧
                  InC r K a θ (fun y => Θ (ft fs 0 t (ft is t s (l (u + y * (v - u))))))
                    (b.cl pt R g) :=
  by
  obtain ⟨hu, huv, hv, ⟨i, hi⟩, ⟨i', hi'⟩, ho⟩ := hp
  have T := F.tow
  have hA := fun k => ac_of (T.holes k) (F.cvs.cov k)
  have hz : ∀ y ∈ Icc (0 : ℝ) 1, l (u + y * (v - u)) ∈ U (t + s) := fun y hy =>
    l2 (aff_mem hu huv hv hy)
  have e :
    ∀ y ∈ Icc (0 : ℝ) 1,
      ft is 0 s (ft fs s t (l (u + y * (v - u)))) =
        ft fs 0 t (ft is t s (l (u + y * (v - u)))) :=
    fun y hy => (cm T (hz y hy)).symm
  have e0 : u + 0 * (v - u) = u := by ring
  have e1 : u + 1 * (v - u) = v := by ring
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have d1 : ContinuousOn (fun y => ft fs s t (l (u + y * (v - u)))) (Icc 0 1) :=
    (T.ft_holo s t).continuousOn.comp
      (l1.comp (by fun_prop) fun y hy => aff_mem hu huv hv hy) fun y hy => by
      rw [add_comm s t]; exact hz y hy
  obtain ⟨b', b, k1, k2, -, k3, k4, k5, k6, k7⟩ :=
    push F.nest F.mrk (F.bdd 0) (F.bdd s) (imm0 T s) (hA 0) (hA s) F.mks F.side F.wds
      (F.cvs.bd s) (F.cvs.eq s) (i := i) (i' := i') d1
      (fun y hy =>
        ⟨cm_mem T (hz y (Ioo_subset_Icc_self hy)), fun hC =>
          by
          obtain ⟨j, hj⟩ := mem_iUnion.1 hC
          exact
            ho (u + y * (v - u)) ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩ j
              ((cm_isl T (hz y (Ioo_subset_Icc_self hy)) j).2 hj)⟩)
      ((cm_isl T (hz 0 h0) i).1 (by rw [e0]; exact hi))
      ((cm_isl T (hz 1 h1) i').1 (by rw [e1]; exact hi'))
      (by rw [e 0 h0]; exact l3 _ (aff_mem hu huv hv h0) i)
      (by rw [e 1 h1]; exact l3 _ (aff_mem hu huv hv h1) i')
  refine ⟨b', b, k1, k2, k3, k4, k5, ?_, k7.congr fun y hy => congrArg Θ (e y hy).symm⟩
  obtain ⟨κ, s', t', m1, m2, m3, m4⟩ := k6
  exact ⟨κ, s', t', m1, m2, fun y hy => (m3 y hy).trans (e y (Ioo_subset_Icc_self hy)), m4⟩

theorem piece_class {N : ℕ} {ϑ : ℝ≥0∞} {i i' : ZMod p} {l : ℝ → ℂ}
    (G : Good a U C fs is Θ h P B x q N ϑ i i' l) {t s : ℕ} (hN : t + s = N) {u v : ℝ}
    (hp : PcF (ft fs 0 t) (C 0) (fun y => ft is t s (l y)) u v) :
    ∃ b : SC (P 0) (h 0) x,
      b.Full ∧
        (b.Trv q ∨ ϑ < b.w) ∧
          Crs b (fun y => ft fs 0 t (ft is t s (l (u + y * (v - u))))) ∧
            InC r K a θ (fun y => Θ (ft fs 0 t (ft is t s (l (u + y * (v - u))))))
              (b.cl pt R g) :=
  by
  subst hN
  obtain ⟨b', b, k1, k2, k3, k4, k5, k6, k7⟩ :=
    piece_push F G.cont G.maps (G.cusp t s rfl) hp
  exact ⟨b, k2, (G.wide t s rfl u v hp b' k1 k5).imp k4 fun h => h.trans_le k3, k6, k7⟩

/-- **The finite set of the wide classes.** -/
theorem exists_wide {ϑ : ℝ≥0∞} (hϑ : 2 ≤ ϑ) {m : ℕ} {b : Fin m → SC (P 0) (h 0) x}
    (hb : ∀ b' : SC (P 0) (h 0) x, b'.Big q → ∃ i, (b i).Rel q b') {b' : SC (P 0) (h 0) x}
    (h1 : b'.Full) (h2 : ¬b'.Trv q) (h3 : ϑ < b'.w) :
    b'.cl pt R g ∈
      range fun i : Fin m × Bool =>
        if i.2 then (b i.1).cl pt R g else ((b i.1).cl pt R g).rev :=
  by
  obtain ⟨b₁, h4, h5⟩ := wide_mem (F.tow.holes 0) (F.cvs.cov 0) F.mks h1 h2 (hϑ.trans_lt h3)
  obtain ⟨i, h6⟩ := hb b₁ h4
  obtain ⟨V, V', L, h7 | h7⟩ := h6.trans h5
  · exact
      ⟨(i, true),
        ((F.wds.cl_rel (ac_of (F.tow.holes 0) (F.cvs.cov 0)) F.side F.mks).1 h7).symm⟩
  · exact
      ⟨(i, false),
        ((F.wds.cl_rel (ac_of (F.tow.holes 0) (F.cvs.cov 0)) F.side F.mks).2 L.m h7).symm⟩

/--
**The pieces of good leaves are aligned**, in terms of a finite family of classes with a disjoint
realization.
-/
theorem aligned_of (H : Pair c r K a θ (U 0) (U 1) (C 0) (C 1) Θ Θ' (fs 0) (is 0))
    (ht : ∀ b : SC (P 0) (h 0) x, (b.cl pt R g).Triv ↔ b.Trv q) {ϑ : ℝ≥0∞} {ι : Type}
    [Finite ι] {W : ι → ℝ} {Q : ι → ℂ → ℂ} {σ : ι → Cl p q} (hR : Nc.Real r K a θ ι W Q σ)
    (hσ : ∀ i, ¬(σ i).Triv)
    (hw : ∀ b : SC (P 0) (h 0) x, b.Full → ¬b.Trv q → ϑ < b.w → b.cl pt R g ∈ range σ)
    {N : ℕ} {i i' : ZMod p} {l : ℝ → ℂ} (G : Good a U C fs is Θ h P B x q N ϑ i i' l)
    {t s : ℕ} (hN : t + s = N) (hs : (range σ).ncard ≤ s) {u v : ℝ}
    (hp : PcF (ft fs 0 t) (C 0) (fun y => ft is t s (l y)) u v) {b : SC (P 0) (h 0) x}
    (b1 : b.Full) (b2 : b.Trv q ∨ ϑ < b.w)
    (b3 :
      InC r K a θ (fun y => Θ (ft fs 0 t (ft is t s (l (u + y * (v - u))))))
        (b.cl pt R g)) :
    Okay (b.cl pt R g) := by
  -- the classes of the pieces at time `t` are in `S_k` for `k ≤ N - t`
  have key :
    ∀ k t s,
      t + s = N →
        k ≤ s →
          ∀ u v,
            PcF (ft fs 0 t) (C 0) (fun y => ft is t s (l y)) u v →
              ∀ b : SC (P 0) (h 0) x,
                b.Full →
                  (b.Trv q ∨ ϑ < b.w) →
                    InC r K a θ (fun y => Θ (ft fs 0 t (ft is t s (l (u + y * (v - u))))))
                        (b.cl pt R g) →
                      b.cl pt R g ∈ prn c r K a θ (range σ) k ∨ (b.cl pt R g).Triv :=
    by
    intro k
    induction k with
    | zero =>
      intro t s _ _ u v _ b b1 b2 _
      by_cases h1 : b.Trv q
      · exact .inr ((ht b).2 h1)
      · exact .inl (hw b b1 h1 (b2.resolve_left h1))
    | succ k ih =>
      intro t s hN hk u v hp b b1 b2 b3
      obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      refine (ih t (s + 1) hN (by omega) u v hp b b1 b2 b3).imp_left fun h1 => ⟨h1, ?_⟩
      have hN' : t + 1 + s = N := by omega
      refine
        step F.nest.toNestP F.tow H G.cont (by rw [hN']; exact G.maps) (G.cusp _ _ hN') hp.1
          hp.2.1 hp.2.2.1 b3 fun u v hp => ?_
      obtain ⟨b', k1, k2, -, k3⟩ := piece_class F G hN' hp
      exact ⟨_, ih (t + 1) s hN' (by omega) u v hp b' k1 k2 k3, k3⟩
  obtain ⟨k, k1, k2⟩ :=
    prn_stop (c := c) (r := r) (K := K) (a := a) (θ := θ) (finite_range σ)
  rcases key k t s hN (k1.trans hs) u v hp b b1 b2 b3 with h1 | h1
  · refine Ga.align F.nest ι W Q σ hR (prn_sub _ k) (fun τ hτ => ?_) (fun τ hτ => ?_) _ h1
    · obtain ⟨i, rfl⟩ := prn_sub _ k hτ; exact hσ i
    · rw [← k2] at hτ; exact hτ.2
  · intro s' _
    refine ⟨0, 0, ?_⟩
    rw [h1.2]; simp
end

/-- the number of steps -/
def Lq (p q : ℕ) : ℕ := 2 * ((3 * (q + 1) ^ 2 + q ^ 2) * p)

/--
**Alignment of the good leaves.** For a nest, a tower with bounded disks, a marking of the levels
0 and 1 (`Pair`) and covers of level 0 there is one setting, such that for all `N`, all thresholds
`ϑ ≥ 2` and all good leaves the pieces at the times
`t ≤ N - L` have aligned classes. -/
theorem aligned {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ} {a : ZMod p → ℂ}
    {θ : Pt p q → ℝ} {Z : Set ℂ} {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ}
    {fs is : ℕ → ℂ → ℂ} {Θ Θ' : ℂ → ℂ} (hq : 2 ≤ q) (Ne : Nest c r p q K a θ Z)
    (T : Tower p U C fs is) (hb : ∀ k, Bornology.IsBounded (U k))
    (H : Pair c r K a θ (U 0) (U 1) (C 0) (C 1) Θ Θ' (fs 0) (is 0)) {h₀ : ZMod p → ℝ}
    {P₀ : ZMod p → ℂ → ℂ}
    (hA : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h₀ i) (P₀ i)) :
    ∃ h P J B x pt R g,
      h 0 = h₀ ∧
        P 0 = P₀ ∧
          Frm c r K a θ Z U C fs is Θ h P J B x pt R g ∧
            ∀ (N : ℕ) (ϑ : ℝ≥0∞),
              2 ≤ ϑ →
                ∀ i i' l,
                  Good a U C fs is Θ h P B x q N ϑ i i' l →
                    ∀ t s,
                      t + s = N →
                        Lq p q ≤ s →
                          ∀ u v,
                            PcF (ft fs 0 t) (C 0) (fun y => ft is t s (l y)) u v →
                              ∃ b : SC (P 0) (h 0) x,
                                b.Full ∧
                                  (b.Trv q ∨ ϑ < b.w) ∧
                                    Crs b
                                        (fun y =>
                                          ft fs 0 t (ft is t s (l (u + y * (v - u))))) ∧
                                      InC r K a θ
                                          (fun y =>
                                            Θ (ft fs 0 t (ft is t s (l (u + y * (v - u))))))
                                          (b.cl pt R g) ∧
                                        Okay (b.cl pt R g) :=
  by
  obtain ⟨h, P, J, B, rfl, rfl, X⟩ := exists_cvs T hb hA
  obtain ⟨x, pt, R, g, x1, x2, x3, x4, m, b, m1, m2, -, m3, W, Q, m4⟩ :=
    exists_flat hq Ne H.m (hb 0) (X.cov 0)
  have F : Frm c r K a θ Z U C fs is Θ h P J B x pt R g := ⟨Ne, T, H.m, hb, X, x1, x2, x3⟩
  refine ⟨h, P, J, B, x, pt, R, g, rfl, rfl, F, fun N ϑ hϑ i i' l G t s hN hs u v hp => ?_⟩
  obtain ⟨b', k1, k2, k3, k4⟩ := piece_class F G hN hp
  refine
    ⟨b', k1, k2, k3, k4,
      aligned_of F H x4 m4 (fun i => ?_) (fun b' h1 h2 h3 => exists_wide F hϑ m3 h1 h2 h3) G
        hN (le_trans ?_ hs) hp k1 k2 k4⟩
  · have h1 : ¬((b i.1).cl pt R g).Triv := fun e => (m2 i.1).1 ((x4 _).1 e)
    split_ifs
    · exact h1
    · exact fun e => h1 ⟨e.1.symm, inv_eq_one.1 e.2⟩
  · have h1 :=
      Set.ncard_image_le (s := (univ : Set (Fin m × Bool))) (f := fun i : Fin m × Bool =>
        if i.2 then (b i.1).cl pt R g else ((b i.1).cl pt R g).rev) finite_univ
    rw [image_univ, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool] at h1
    unfold Lq; omega

end MLC.Pn
