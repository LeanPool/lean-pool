/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CanonK
public import LeanPool.MandelbrotLocalConnectivity.PwA
public import LeanPool.MandelbrotLocalConnectivity.TwA

/-!
# The common statement (H1)-(H4′) of the two halves

`notes-review/AL-proof.md`, conclusion of (AL); `DL-bridge.md`, section 2. Producer: package B8
(the analytic half of (AL)). Consumer: Lemma 5 of `DL-depth.md`.

`Tw.Tower p U C fs is` is the tower, `h i`, `P i` are the annular covers of `U 0 ∖ ⋃ C 0 i` at `C
0 i`, `b : Arc P h` is the class of the rectangle, from `C 0 b.e` to `C 0 b.f`.

* `Rect b W Φ`: `Φ` maps the rectangle `(-1, W+1) × (0,1)` onto the strip of `b.e`, from the lower
  line to the ideal interval of `b`. The canonical rectangle of `b` is `P b.e ∘ Φ` on `(0,W) ×
  (0,1)`; the two
  1-buffers are the rest. `rect_of_listed`: the rectangles of `canonicalComplete` are of this kind.
* `Isl U C fs t i`: the component of `(𝐟^t)⁻¹(C)` that contains `C t i`; this is `C_i^{(t)}`.
* `Little U L fs is`: the little filled Julia sets `L k i ⊇ C k i` of level `n`, in each `U k`.
* `Near b Q A`: the class `b`, seen through the covering `Q` of the strip, has curves in every
  neighborhood of `A`. (Not: a curve in `A`. The little sets are not known to be path connected.)
* `NearS b Q A A'`: the class `b` has curves that are first close to `A` and then close to `A'`.
  `Near b Q (A ∪ A')` is weaker: a curve that goes around `A'`, comes back, goes around `A` and
  then to `A'` is also close to `A ∪ A'` (`notes-review/GapEx.md`, section 1).
* `Lifted t b Pt`: `Pt` is the lift of `P b.e` by `𝐟^t` that belongs to the PERIODIC lift of the
  rectangle: the one whose class has curves close to `L t b.e ∪ L t b.f`.
* `Good t b Pt c`: the leaf `c` has a full lift by `ι^t`, and this lift is `α # γ'' # α'` as in
  (H4′).
* `Wave`: (H1)-(H4′).

All classes are read in the one strip `S (h b.e)`: `𝐟^t` is a covering off the islands, so this
strip is also the universal cover upstairs.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Fl
open MLC.Funnel MLC.Surf MLC.CanonProof MLC.Pw MLC.Tw

variable {p : ℕ} {P : ZMod p → ℂ → ℂ} {h : ZMod p → ℝ}

/-- the quadrilateral of the class `b`, as a rectangle of width `W + 2` -/
structure Rect (b : Arc P h) (W : ℝ) (Φ : ℂ → ℂ) : Prop where
  pos : 0 < W
  wid : b.wid = W + 2
  hol : DifferentiableOn ℂ Φ (Qd W)
  bij : BijOn Φ (Qd W) (S (h b.e))
  inj : InjOn (fun w => P b.e (Φ w)) (Bx W)
  bot : ∀ x ∈ Ioo (-1) (W + 1), Tendsto (fun y : ℝ => (Φ (x + y * I)).im) (𝓝[>] 0) (𝓝 0)
  top : ∀ x ∈ Ioo (-1) (W + 1), Tendsto (fun y : ℝ => (b.T (Φ (x + y * I))).im) (𝓝[<] 1) (𝓝 0)

/-- `C_i^{(t)}`, the island of time `t` at `C_i` -/
noncomputable def Isl (U : ℕ → Set ℂ) (C : ℕ → ZMod p → Set ℂ) (fs : ℕ → ℂ → ℂ) (t : ℕ)
    (i : ZMod p) : Set ℂ :=
  ⋃ x ∈ C t i, connectedComponentIn (U t ∩ ft fs 0 t ⁻¹' ⋃ j, C 0 j) x

/-- the little filled Julia sets that contain the `C k i` -/
structure Little (U : ℕ → Set ℂ) (C L : ℕ → ZMod p → Set ℂ) (fs is : ℕ → ℂ → ℂ) : Prop where
  cpt : ∀ k i, IsCompact (L k i)
  conn : ∀ k i, IsConnected (L k i)
  full : ∀ k i, IsPreconnected (L k i)ᶜ
  sub : ∀ k i, C k i ⊆ L k i
  sub' : ∀ k i, L k i ⊆ U k
  meet : ∀ k i j, i ≠ j → (L k i ∩ L k j).Subsingleton
  off : ∀ k i j, i ≠ j → Disjoint (C k i) (L k j)
  imm : ∀ k, Imm (U (k + 1)) (L (k + 1)) (U k) (L k) (is k)
  cyc : ∀ k i, fs k '' L (k + 1) i = L k (i + 1)
  inj : ∀ k i, i ≠ 0 → InjOn (fs k) (L (k + 1) i)
  /-- the critical value has one preimage -/
  crit : ∀ k, ∃ c₀ ∈ C (k + 1) 0, ∀ z ∈ U (k + 1), fs k z = fs k c₀ → z = c₀
  /--
  `L (k+1) i` is isolated in the preimage of `L k (i+1)`: `𝐟` is injective near it for `i ≠ 0`,
  and `L (k+1) 0` is the whole preimage
  -/
  iso : ∀ k i, ∃ O, IsOpen O ∧ L (k + 1) i ⊆ O ∧ O ∩ fs k ⁻¹' L k (i + 1) ⊆ L (k + 1) i

/-- a curve of the strip, over `(u, v)`, from the lower line to the ideal interval of `b` -/
def Thr (b : Arc P h) (g : ℝ → ℂ) (u v : ℝ) : Prop :=
  ContinuousOn g (Ioo u v) ∧
    (∀ y ∈ Ioo u v, g y ∈ S (h b.e)) ∧
      Tendsto (fun y => (g y).im) (𝓝[>] u) (𝓝 0) ∧
        Tendsto (fun y => (b.T (g y)).im) (𝓝[<] v) (𝓝 0)

/-- a curve of the strip, over `(u, v)`, from the lower line to the lower line -/
def Ret (h : ℝ) (g : ℝ → ℂ) (u v : ℝ) : Prop :=
  ContinuousOn g (Ioo u v) ∧
    (∀ y ∈ Ioo u v, g y ∈ S h) ∧
      Tendsto (fun y => (g y).im) (𝓝[>] u) (𝓝 0) ∧
        Tendsto (fun y => (g y).im) (𝓝[<] v) (𝓝 0)

/-- the class `b` has curves close to `A` -/
def Near (b : Arc P h) (Q : ℂ → ℂ) (A : Set ℂ) : Prop :=
  ∀ O, IsOpen O → A ⊆ O → ∃ g, Thr b g 0 1 ∧ ∀ y ∈ Ioo (0 : ℝ) 1, Q (g y) ∈ O

/--
the class `b` has curves with the first half close to `A` and the second half close to `A'`
-/
def NearS (b : Arc P h) (Q : ℂ → ℂ) (A A' : Set ℂ) : Prop :=
  ∀ O O',
    IsOpen O →
      IsOpen O' →
        A ⊆ O →
          A' ⊆ O' →
            ∃ g,
              Thr b g 0 1 ∧
                (∀ y ∈ Ioc (0 : ℝ) (1 / 2), Q (g y) ∈ O) ∧
                  ∀ y ∈ Ico (1 / 2 : ℝ) 1, Q (g y) ∈ O'

lemma NearS.near {b : Arc P h} {Q : ℂ → ℂ} {A A' : Set ℂ} (H : NearS b Q A A') :
    Near b Q (A ∪ A') := fun O hO hs =>
  by
  obtain ⟨g, g1, g2, g3⟩ :=
    H O O hO hO (subset_union_left.trans hs) (subset_union_right.trans hs)
  exact
    ⟨g, g1, fun y hy => by
      rcases le_total y (1 / 2) with h | h
      · exact g2 y ⟨hy.1, h⟩
      · exact g3 y ⟨h, hy.2⟩⟩

section
variable (U : ℕ → Set ℂ) (C L : ℕ → ZMod p → Set ℂ) (fs is : ℕ → ℂ → ℂ)

/--
the covering of the periodic lift at time `t`; `low`, `far`: it starts at the island of `b.e` and
ends at the island of `b.f`
-/
structure Lifted (t : ℕ) (b : Arc P h) (Pt : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ Pt (S (h b.e))
  maps : MapsTo Pt (S (h b.e)) (U t \ ft fs 0 t ⁻¹' ⋃ j, C 0 j)
  comp : ∀ z ∈ S (h b.e), ft fs 0 t (Pt z) = P b.e z
  low : ∀ O, IsOpen O → Isl U C fs t b.e ⊆ O → ∃ ε > 0, ∀ z ∈ S (h b.e), z.im < ε → Pt z ∈ O
  far :
    ∀ O,
      IsOpen O → Isl U C fs t b.f ⊆ O → ∃ ε > 0, ∀ z ∈ S (h b.e), (b.T z).im < ε → Pt z ∈ O
  near : Near b Pt (L t b.e ∪ L t b.f)

/--
(H3), (H4′) for one leaf `c` at the time `t`. `g` is the lift by `ι^t`; `γ''` is `g` over `(u,
v)`. The last two fields: each component of `α ∖ C_a^{(t)}`, `α' ∖ C_{a'}^{(t)}` is trivial.
-/
structure Good (t : ℕ) (b : Arc P h) (Pt : ℂ → ℂ) (c g : Cv) (u v : ℝ) : Prop where
  img : Img (ft is 0 t) g c
  inU : In g (U t)
  start : Tendsto g.γ (𝓝[>] g.a) (𝓝ˢ (C t b.e))
  fin : Tendsto g.γ (𝓝[<] g.b) (𝓝ˢ (C t b.f))
  le_u : g.a ≤ u
  lt : u < v
  v_le : v ≤ g.b
  at_u : g.a < u → g.γ u ∈ Isl U C fs t b.e
  at_v : v < g.b → g.γ v ∈ Isl U C fs t b.f
  mid : ∃ w, Thr b w u v ∧ ∀ y ∈ Ioo u v, g.γ y = Pt (w y)
  left :
    ∀ y ∈ Ioo g.a u,
      g.γ y ∉ Isl U C fs t b.e →
        ∃ r r',
          y ∈ Ioo r r' ∧
            g.a ≤ r ∧
              r' ≤ u ∧
                (g.a < r → g.γ r ∈ Isl U C fs t b.e) ∧
                  g.γ r' ∈ Isl U C fs t b.e ∧
                    ∃ w, Ret (h b.e) w r r' ∧ ∀ y ∈ Ioo r r', g.γ y = Pt (w y)
  right :
    ∀ y ∈ Ioo v g.b,
      g.γ y ∉ Isl U C fs t b.f →
        ∃ r r',
          y ∈ Ioo r r' ∧
            v ≤ r ∧
              r' ≤ g.b ∧
                g.γ r ∈ Isl U C fs t b.f ∧
                  (r' < g.b → g.γ r' ∈ Isl U C fs t b.f) ∧
                    ∃ w, Ret (h b.f) w r r' ∧ ∀ y ∈ Ioo r r', g.γ y = Pt (b.T' (w y))

/--
**(H1)-(H4′).** `X` is the set of the good leaves (H2), one set for both times `s = 1`, `s = s₀`.
-/
structure Wave (b : Arc P h) (W δ : ℝ) (s₀ : ℕ) (Φ : ℂ → ℂ) (X : Set ℝ) : Prop where
  ne : b.e ≠ b.f
  meet : (L 0 b.e ∩ L 0 b.f).Nonempty
  rect : Rect b W Φ
  /-- the class: a short way from `L 0 b.e` to `L 0 b.f` through the common point -/
  near : NearS b (P b.e) (L 0 b.e) (L 0 b.f)
  sub : X ⊆ Ioo 0 W
  most : volume (Ioo 0 W \ X) ≤ ENNReal.ofReal (δ * W)
  good :
    ∀ s,
      s = 1 ∨ s = s₀ →
        ∃ Pt,
          Lifted U C L fs (s * p) b Pt ∧
            ∀ x ∈ X,
              ∀ c,
                Leaf (fun w => P b.e (Φ w)) x c →
                  ∃ g u v, Good U C fs is (s * p) b Pt c g u v
end

/-! ## The canonical rectangles are of this kind -/

theorem rect_of_listed [NeZero p] {U : Set ℂ} {K : ZMod p → Set ℂ} {lw : ZMod p → ℝ}
    {Ce : ℝ} {D : Canon U K lw Ce} {E : D.Quads h P} (HL : Listed E) (hX : ∀ a, 0 < D.XH a)
    (α : Fin D.m × Bool) :
    ∃ b : Arc P h, b.e = D.src α ∧ b.f = D.tgt α ∧ Is E b α ∧ Rect b (D.XH α.1) (E.Φ α) :=
  by
  obtain ⟨b, b1, b2, b3, b4, b5⟩ := HL α
  have hI : InjOn (fun w => P (D.src α) (E.Φ α w)) (Bx (D.XH α.1)) :=
    by
    rcases α with ⟨a, _ | _⟩
    · intro z hz w hw e
      have r : ∀ z ∈ Bx (D.XH a), rot (D.XH a) z ∈ Bx (D.XH a) := fun z hz =>
        by
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [rot] <;> linarith
      have k :
        ∀ z ∈ Bx (D.XH a),
          P (D.src (a, false)) (E.Φ (a, false) z) = D.qh a (rot (D.XH a) z) :=
        fun z hz => by
        rw [← E.base a _ (r z hz)]
        exact (E.turn (a, false) z (Bx_sub_Qd _ hz)).symm
      have e' : D.qh a (rot (D.XH a) z) = D.qh a (rot (D.XH a) w) := by
        rw [← k z hz, ← k w hw]; exact e
      have := D.rh.inj a (r z hz) (r w hw) e'
      simpa [rot] using this
    · intro z hz w hw e
      refine D.rh.inj a hz hw ?_
      rw [← E.base a z hz, ← E.base a w hw]; exact e
  refine
    ⟨b, b1, b2, ⟨b1.symm, b2.symm, by rw [b4]; ring, 0, by simpa using b3⟩, hX _, b4,
      E.hol α, by rw [b1]; exact E.bij α, by rw [b1]; exact hI, E.leaf_start α, fun x hx =>
      ?_⟩
  have hx' : D.XH α.1 - x ∈ Ioo (-1) (D.XH α.1 + 1) :=
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h1 : Tendsto (fun y : ℝ => 1 - y) (𝓝[<] 1) (𝓝[>] 0) :=
    by
    refine
      tendsto_nhdsWithin_iff.2
        ⟨((continuous_const.sub continuous_id).tendsto' 1 0 (sub_self _)).mono_left
            nhdsWithin_le_nhds,
          ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy using
      mem_Ioi.2 (sub_pos.2 (mem_Iio.1 hy))
  refine ((E.leaf_start (D.bar α) _ hx').comp h1).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy
  have hm : (x + y * I : ℂ) ∈ Qd (D.XH α.1) := ⟨by simpa using hx, by simpa using hy⟩
  rw [← b5 _ ((E.bij α).mapsTo hm)]
  change _ = (E.Φ (D.bar α) (rot (D.XH α.1) (E.Ψ α (E.Φ α _)))).im
  rw [E.Ψ_Φ α hm]
  simp only [comp_apply, rot]; push_cast; ring_nf

end MLC.Fl
