/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Wr5G
public import LeanPool.MandelbrotLocalConnectivity.Wr5H
public import LeanPool.MandelbrotLocalConnectivity.WzA
public import LeanPool.MandelbrotLocalConnectivity.WzC
public import LeanPool.MandelbrotLocalConnectivity.WvO
public import LeanPool.MandelbrotLocalConnectivity.WyL
public import LeanPool.MandelbrotLocalConnectivity.WvJ

/-!
# Waves, E5, part I: from the passage to the class `Ar`

* `dsk_ts`: the second cover `D` with the tree `Ts … T` is a `Wy.Dsk`;
* `ends_lift`: an arc of `D` over a part of an injective curve is an arc of `Wv.Ar`, in one of the
  two directions;
* **`to_ar`**: a curve `g`, lifted to `D`, that passes an obstacle, hits it or has a part in `Ar`.
-/

public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Wr5
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Delay MLC.FinOrb MLC.Rg MLC.PBw
  MLC.Fl MLC.Wd MLC.Wy MLC.Wv
open MLC.HC MLC.StarRot
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.Wz (part part_part)

section
variable {c : ℂ} {p s : ℕ} {pr : ℕ → ℂ → ℂ} {D : Set ℂ} {r Q : ℂ → ℂ} {h : ℝ} {A : Set ℂ}

/-- **An arc over an injective curve is in `Ar`.** -/
theorem ends_lift (C : Dsk c D (fun z => pr (s * p) (r z)) A Q h)
    (rd : DifferentiableOn ℂ r D) (ri : ∀ z ∈ D, deriv r z ≠ 0) (κ : Cv)
    (hg : InjOn κ.γ (Ioo κ.a κ.b)) {k : ℝ → ℂ} {x y : ℝ} {a b : ℂ}
    (K : Ark A Q h k κ.a κ.b x y a b) (hk : ∀ t ∈ Ioo κ.a κ.b, r (Q (k t)) = κ.γ t)
    {X : ℝ × ℝ} {u v : ℝ} (hu : Rm c (fun z => pr (s * p) (r z)) Q h X.2 u)
    (hv : Rm c (fun z => pr (s * p) (r z)) Q h X.1 v) (h3 : u < v) (h4 : v < u + 1)
    (h5 : min x y ≤ u) (h6 : v ≤ max x y) : Ar c p pr s r Q h X κ :=
  by
  have Qm : ∀ z ∈ S h, Q z ∈ D := fun z hz => (C.ac.maps hz).1
  have Ro : DifferentiableOn ℂ (fun z => r (Q z)) (S h) := rd.comp C.ac.diff Qm
  have Ri : ∀ z ∈ S h, deriv (fun z => r (Q z)) z ≠ 0 := fun z hz =>
    by
    have :=
      ((rd.differentiableAt (C.opn.mem_nhds (Qm z hz))).hasDerivAt.comp z
          (C.ac.diff.differentiableAt ((isOpen_S h).mem_nhds hz)).hasDerivAt).deriv
    rw [show (fun z => r (Q z)) = r ∘ Q from rfl, this];
    exact mul_ne_zero (ri _ (Qm z hz)) (C.ac.deriv_ne z hz)
  have le1 : |y - x| ≤ 1 :=
    arc_le' K.lt K.kc (fun t ht => (K.km t ht).1) K.kx K.ky fun t₁ h1 t₂ h2 e =>
      by
      have e1 : Q (k t₁) = Q (k t₂) := by rw [e]; exact C.ac.period _ (K.km t₂ h2)
      have e2 : t₁ = t₂ := hg h1 h2 (by rw [← hk _ h1, ← hk _ h2, e1])
      rw [e2] at e
      exact one_ne_zero (left_eq_add.1 e)
  rw [abs_le] at le1
  obtain ⟨G, ga, gb, gγ⟩ : ∃ G : Cv, G.a = κ.a ∧ G.b = κ.b ∧ G.γ = k :=
    ⟨κ.lift (isOpen_S h) Ro Ri (g := k) K.kc fun t ht => ⟨K.km t ht, hk t ht⟩, rfl, rfl,
      rfl⟩
  have Gs : In G (S h) := fun t ht => by rw [ga, gb] at ht; rw [gγ]; exact K.km t ht
  have Gk : ∀ t ∈ Ioo G.a G.b, κ.γ t = r (Q (G.γ t)) := fun t ht => by
    rw [ga, gb] at ht
    rw [gγ]; exact (hk t ht).symm
  have Gx : Tendsto G.γ (𝓝[>] G.a) (𝓝 (x : ℂ)) := by rw [ga, gγ]; exact K.kx
  have Gy : Tendsto G.γ (𝓝[<] G.b) (𝓝 (y : ℂ)) := by rw [gb, gγ]; exact K.ky
  rcases le_total x y with hxy | hxy
  · rw [min_eq_left hxy] at h5; rw [max_eq_right hxy] at h6
    exact
      ⟨u, v, hu, hv, h3, h4, G, Gs, ⟨x, y, h5, h6, by linarith, Gx, Gy⟩, .inl ⟨ga, gb, Gk⟩⟩
  · rw [min_eq_right hxy] at h5; rw [max_eq_left hxy] at h6
    have rm : ∀ t ∈ Ioo G.a G.b, G.a + G.b - t ∈ Ioo G.a G.b := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine
      ⟨u, v, hu, hv, h3, h4, Wv.rev G, fun t ht => Gs _ (rm t ht),
        ⟨y, x, h5, h6, by linarith, rev_start Gy, rev_end Gx⟩,
        .inr ⟨ga, gb, fun t ht => ?_⟩⟩
    have := Gk _ (rm t ht)
    rw [ga, gb] at this
    change κ.γ (κ.a + κ.b - t) = r (Q (G.γ (G.a + G.b - t)))
    rw [this, ga, gb]

/-- **A curve that passes an obstacle hits it or has an arc over a side.** -/
theorem to_ar (hc : c ∈ M) (C : Dsk c D (fun z => pr (s * p) (r z)) A Q h)
    (rd : DifferentiableOn ℂ r D) (ri : ∀ z ∈ D, deriv r z ≠ 0) {g : Cv}
    (hg : InjOn g.γ (Ioo g.a g.b)) {u : ℝ} (hu : u ≤ g.b) {β : ℝ → ℂ}
    (βc : ContinuousOn β (Icc g.a u)) (βD : MapsTo β (Icc g.a u) D)
    (hβ : ∀ t ∈ Ioo g.a u, r (β t) = g.γ t) {W T G₁ G₂ : Set ℂ}
    (hW : W ⊆ (fun z => pr (s * p) (r z)) '' A) (hT : (fun z => pr (s * p) (r z)) '' A ⊆ T)
    {X : Bool → ℝ × ℝ} {z z' : Bool → ℂ}
    (S : Sds c W T (fun i => (X i).1) (fun i => (X i).2) z z')
    (sep :
      ∀ D',
        IsPreconnected D' →
          Disjoint D'
              (W ∪ (ry (Rb c) (z false) (X false).1 ∪ ry (Rb c) (z true) (X true).1)) →
            (D' ∩ G₁).Nonempty → D' ⊆ G₂)
    {s' t' : ℝ} (hs : s' ∈ Icc g.a u) (ht : t' ∈ Icc g.a u) (As : β s' ∈ A) (At : β t' ∈ A)
    (h1 : pr (s * p) (r (β s')) ∈ G₁) (h2 : pr (s * p) (r (β t')) ∉ G₂) :
    (∃ τ ∈ Icc g.a u, pr (s * p) (r (β τ)) ∈ W) ∨
      ∃ κ : Cv, Part κ g ∧ κ.b ≤ u ∧ ∃ ε, Ar c p pr s r Q h (X ε) κ :=
  by
  by_cases hno : ∃ τ ∈ Icc g.a u, pr (s * p) (r (β τ)) ∈ W
  · exact .inl hno
  push Not at hno
  have sub : uIcc s' t' ⊆ Icc g.a u := uIcc_subset_Icc hs ht
  obtain ⟨q₀, q₁, a1, a2, k, x, y, K, Kq, i, m, m', b1, b2, b3, b4, b5, b6⟩ :=
    pass hc C hW hT S sep (βc.mono sub) (βD.mono_left sub) As At
      (fun τ hτ => hno τ (sub hτ)) h1 h2
  have c0 : g.a ≤ q₀ := (le_min hs.1 ht.1).trans a1
  have c1 : q₁ ≤ u := a2.trans (max_le hs.2 ht.2)
  exact
    .inr
      ⟨part g c0 K.lt (c1.trans hu), part_part g c0 K.lt (c1.trans hu), c1, i,
        ends_lift C rd ri (part g c0 K.lt (c1.trans hu))
          (hg.mono (Ioo_subset_Ioo c0 (c1.trans hu))) K
          (fun t ht => by rw [Kq t ht]; exact hβ t ⟨c0.trans_lt ht.1, ht.2.trans_le c1⟩) b1
          b2 b3 b4 b5 b6⟩
end

section
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ}
  {J l p a k M i₀ s : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ}
  {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ} {h₃ : ℝ} {P₃ : ℂ → ℂ} {D K' T : Set ℂ}
  {r E : ℂ → ℂ}

/-- **The second cover with a tree is a disk with a projection.** -/
theorem dsk_ts (H : Lvs b c n t t' ρ y) (Z : Stage c n J l p U C L Y pr fs is)
    (N : Nst c (l + 3) n t t' y y' K)
    (ha : Bsh c (n (l - 1)) (n l) a ⊆ Yk (f c)^[n (J - 1)] (Base c n J) 0 0)
    (hS : Snd c n l a (s * n l) (U (s * p)) (Y (s * p)) (pr (s * p)) h₃ P₃ D K' r E)
    (hT : IsT c n t t' y y' l a k M i₀ T) {h : ℝ} {Q : ℂ → ℂ}
    (A : AC (Ts c n l p pr s D K' r T) (D \ Ts c n l p pr s D K' r T) Q h) :
    Dsk c D (fun z => pr (s * p) (r z)) (Ts c n l p pr s D K' r T) Q h :=
  by
  obtain ⟨d1, d2, d3, d4, -⟩ := tsEx H Z N ha hS hT
  obtain ⟨-, -, -, -, t5, -⟩ := isT_facts H N Z.one_le hT
  obtain ⟨g, Pg, Eg, F⟩ := Z.proj.cover (s * p)
  obtain ⟨O, o1, o2, o3, o4⟩ := F.near
  obtain ⟨O', q1, q2, q3, q4⟩ := hS.near
  have hAK : Ts c n l p pr s D K' r T ⊆ K' := inter_subset_left
  have hAD := hAK.trans hS.sub
  have Hd : Unif.Hull D := fun Q hQ hQc x hxQ hx =>
    unif_hull hS.disk hQc hQ hx (mem_connectedComponentIn hxQ)
  refine
    ⟨hS.d_open, hS.d_conn, hS.bdd, Hd, F.holo.comp hS.holo hS.maps, fun z hz => ?_, ?_, d1,
      d2, d3, d4, ?_, A, Fl.ann hS.d_open hS.d_conn hS.bdd Hd hAD d1 d2 d3 d4 A⟩
  · have :=
      ((F.holo.differentiableAt (F.d_open.mem_nhds (hS.maps hz))).hasDerivAt.comp z
          (hS.holo.differentiableAt (hS.d_open.mem_nhds hz)).hasDerivAt).deriv
    rw [show (fun z => pr (s * p) (r z)) = pr (s * p) ∘ r from rfl, this];
    exact mul_ne_zero (F.imm _ (hS.maps hz)) (hS.imm z hz)
  · refine
      ⟨O' ∩ r ⁻¹' O, (hS.holo.continuousOn.mono q3).isOpen_inter_preimage q1 o1, fun z hz =>
        ⟨q2 (hAK hz), o2 (hS.img ▸ mem_image_of_mem r (hAK hz)).1⟩,
        inter_subset_left.trans q3, fun z hz w hw e => q4 hz.1 hw.1 (o4 hz.2 hw.2 e)⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h3 := bsh_sub_fill (N.lv l Z.one_le (by omega)) _ _ (t5 hz.2)
    rw [Tn.fill_eq] at h3 ⊢
    have h4 : Gr c ((f c)^[s * n l] (pr (s * p) (r z))) = 0 := h3
    rw [Fl.Gr_iter] at h4
    exact (mul_eq_zero.1 h4).resolve_left (by positivity)
end

end MLC.Wr5
