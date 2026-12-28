/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WxB
public import LeanPool.MandelbrotLocalConnectivity.WvI

/-!
# The second covers of a tower: existence, and the widths of the curves that leave them

`notes-review/WaveBd-blueprint.md`, section 3, packages D1, D2, D3.

*The picture:* `𝐟^{s p} : U (s p) → U 0` is a covering off the preimage of the bushes of level
`m`. Near a component `X` of this preimage it is as `f^{s n_l}` near `X`, so its degree is at most
`2` to the number of passages of `X` through `0`.
The annuli around `X` and around its image `B` are related by this degree, and the width around
`B` is known (`loc_le`).

* `stage_cover`: the filled cover at a component of `f^{-M}(Lit)` in `Y k`, `f^M = F^k`.
* `stage_le`: **`1 / h₁ ≤ 2^{M/q} (w + v)`.**
* `sndEx` (D1), `escW` (D2), `islW` (D3).
-/

@[expose] public section

open Set Filter Topology Metric Complex Function

namespace MLC.Wv
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Delay MLC.FinOrb MLC.Rg MLC.PBw MLC.Fl MLC.Wd

/-- the component of `f^{-M}(level l-1)` at the bush `a` -/
noncomputable def Cmp (c : ℂ) (n : ℕ → ℕ) (l a M : ℕ) : Set ℂ :=
  ⋃ x ∈ Bsh c (n (l - 1)) (n l) a, connectedComponentIn ((f c)^[M] ⁻¹' Lit c (n l)) x

/--
`D` = the annular cover of `U m ∖ (level l-1 at time M)` at the component of the bush `a`, filled in
-/
def Snd (c : ℂ) (n : ℕ → ℕ) (l a M : ℕ) (Um Ym : Set ℂ) (prm : ℂ → ℂ) (h₃ : ℝ) (P₃ : ℂ → ℂ)
    (D K' : Set ℂ) (r E : ℂ → ℂ) : Prop :=
  Filled Um (Ym ∩ prm ⁻¹' ((f c)^[M] ⁻¹' Lit c (n l))) (Ym ∩ prm ⁻¹' Cmp c n l a M) h₃ P₃ D
    K' r E

section stage
variable (b : ℕ) (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ) (J l p : ℕ) [NeZero p]
  (U : ℕ → Set ℂ) (C L : ℕ → ZMod p → Set ℂ) (Y : ℕ → Set ℂ) (pr fs is : ℕ → ℂ → ℂ)

/-- D1: the second covers exist -/
def SndEx : Prop :=
  Lvs b c n t t' ρ y →
    Stage c n J l p U C L Y pr fs is →
      ∀ a s,
        Bsh c (n (l - 1)) (n l) a ⊆ Yk (f c)^[n (J - 1)] (Base c n J) 0 0 →
          ∃ h₃ P₃ D K' r E,
            Snd c n l a (s * n l) (U (s * p)) (Y (s * p)) (pr (s * p)) h₃ P₃ D K' r E

/-- D2: the width of the curves that leave the second cover -/
def EscW : Prop :=
  Lvs b c n t t' ρ y →
    Stage c n J l p U C L Y pr fs is →
      ∀ a s h₃ P₃ D K' r E,
        Bsh c (n (l - 1)) (n l) a ⊆ Yk (f c)^[n (J - 1)] (Base c n J) 0 0 →
          Snd c n l a (s * n l) (U (s * p)) (Y (s * p)) (pr (s * p)) h₃ P₃ D K' r E →
            ∀ w v,
              Wat c n (l - 1) w →
                Out c n J U Y pr v → 1 / h₃ ≤ 2 ^ (s * n l / n (l - 1)) * (w + v)

/-- D3: the width around a component of level `l + 1` in a petal -/
def IslW : Prop :=
  Lvs b c n t t' ρ y →
    Stage c n J l p U C L Y pr fs is →
      ∀ s i z,
        z ∈ Yk (f c)^[n (J - 1)] (Base c n J) 0 (s * p) →
          z ∈ (f c)^[i] '' Tun.Kn c (n l) →
            (f c)^[i] '' Tun.Kn c (n l) ⊆ Yk (f c)^[n (J - 1)] (Base c n J) 0 0 →
              z ∈ (f c)^[s * n l] ⁻¹' Lit c (n (l + 2)) →
                ∀ h Q,
                  Height.AnnularCover (U (s * p))
                      (Y (s * p) ∩ pr (s * p) ⁻¹' ((f c)^[s * n l] ⁻¹' Lit c (n (l + 2))))
                      (Y (s * p) ∩
                        pr (s * p) ⁻¹'
                          connectedComponentIn ((f c)^[s * n l] ⁻¹' Lit c (n (l + 2))) z)
                      h Q →
                    ∀ w' v,
                      Wat c n (l + 1) w' → Out c n J U Y pr v → 1 / h ≤ 2 ^ s * (w' + v)
end stage

section
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} {J l p : ℕ} [NeZero p]
  {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ} {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ}

/-- the projections and the iterates -/
lemma pr_ft {F : ℂ → ℂ} {V 𝔅 : Set ℂ} {b₀ : ℂ} (T : Tw.Tower p U C fs is)
    (Q : Proj F V 𝔅 b₀ U Y pr fs is) (k : ℕ) :
    ∀ z ∈ U k, pr 0 (Tw.ft fs 0 k z) = F^[k] (pr k z) := by
  induction k with
  | zero => exact fun z _ => rfl
  | succ k ih =>
    intro z hz
    rw [Tw.ft_succ, Nat.zero_add, ih _ (T.f_maps k hz), Q.pf k z hz, iterate_succ_apply]

variable (H : Lvs b c n t t' ρ y) (Z : Stage c n J l p U C L Y pr fs is)
include H

/-- the preimages of level `m` lie in those of the base -/
lemma pre_base {m k M : ℕ} (hM : n (J - 1) * k = M) (hJ : J ≤ m + 1) :
    (f c)^[M] ⁻¹' Lit c (n (m + 1)) ⊆ Kk (f c)^[n (J - 1)] (Base c n J) k := by
  rw [Kk, ← iterate_mul, hM]; exact preimage_mono (lit_base H hJ)

/-- a component that starts in `Y_k` stays there -/
lemma comp_yk {m k M : ℕ} (hM : n (J - 1) * k = M) (hJ : J ≤ m + 1) {x : ℂ}
    (hx : x ∈ Yk (f c)^[n (J - 1)] (Base c n J) 0 k) :
    connectedComponentIn ((f c)^[M] ⁻¹' Lit c (n (m + 1))) x ⊆ Yk (f c)^[n (J - 1)] (Base c n J)
        0 k := by
  rw [Yk, connectedComponentIn_eq hx]; exact connectedComponentIn_mono _ (pre_base H hM hJ)

lemma pre_cpt (m M : ℕ) : IsCompact ((f c)^[M] ⁻¹' Lit c (n (m + 1))) :=
  (Pb.proper_iter c M).isCompact_preimage (Pt.lit_cpt (H.ch (m + 1) (by omega)))

include Z in
/-- the filled cover at a component of `f^{-M}(Lit)` in `Y k` -/
theorem stage_cover {m k M : ℕ} (hM : n (J - 1) * k = M) (hJ : J ≤ m + 1) {x : ℂ}
    (hx : x ∈ (f c)^[M] ⁻¹' Lit c (n (m + 1)))
    (hxY : x ∈ Yk (f c)^[n (J - 1)] (Base c n J) 0 k) :
    ∃ h₁ P₁,
      Height.AnnularCover (U k) (Y k ∩ pr k ⁻¹' ((f c)^[M] ⁻¹' Lit c (n (m + 1))))
          (Y k ∩ pr k ⁻¹' connectedComponentIn ((f c)^[M] ⁻¹' Lit c (n (m + 1))) x) h₁ P₁ ∧
        ∃ D₁ K₁ r E₁,
          Filled (U k) (Y k ∩ pr k ⁻¹' ((f c)^[M] ⁻¹' Lit c (n (m + 1))))
            (Y k ∩ pr k ⁻¹' connectedComponentIn ((f c)^[M] ⁻¹' Lit c (n (m + 1))) x) h₁ P₁
            D₁ K₁ r E₁ :=
  by
  have Ch := H.ch (m + 1) (by omega)
  have : NeZero (n (m + 1 - 1)) := ⟨(H.pos _).ne'⟩
  obtain ⟨D, G⟩ := cage_chain Ch
  have hL := lit_iUnion Ch
  obtain ⟨h, P, E, F⟩ := Z.proj.cover k
  refine
    filled_in F (pre_cpt H m M) (by rw [hL]; exact G.fin_s M)
      (fun u _ => by rw [hL]; exact comp_full (G.cpt_s M) (G.full_s M) u) (fun u hu => ?_)
      (fun u _ hu => comp_yk H hM hJ hu) hx hxY
  rw [hL] at hu ⊢
  obtain ⟨j, hj⟩ := G.comp_s M hu
  have h1 := G.nontriv j
  rw [← hj] at h1
  obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, h2⟩ := h1
  exact ⟨u, hu, v, hv, fun e => h2 (e ▸ rfl)⟩

include Z in
/-- **the width around a component `X` of `f^{-M}(Lit)` at time `s p`**, if `f^M` maps `X` to the
bush `e`: `1 / h₁ ≤ 2^{M/q} (w + v)` -/
theorem stage_le {m s q e : ℕ} (hJ : J ≤ m + 1) (hq0 : 0 < q) (hq : q ∣ n m) (hqM : q ∣ s * n l)
    {x : ℂ} (he : (f c)^[s * n l] x ∈ Bsh c (n m) (n (m + 1)) e)
    (heY : Bsh c (n m) (n (m + 1)) e ⊆ Yk (f c)^[n (J - 1)] (Base c n J) 0 0) {h₁ : ℝ}
        {P₁ : ℂ → ℂ} {D₁ K₁ : Set ℂ} {r₁ E₁ : ℂ → ℂ}
    (F₁ : Filled (U (s * p)) (Y (s * p) ∩ pr (s * p) ⁻¹' ((f c)^[s * n l] ⁻¹' Lit c (n (m + 1))))
        (Y (s * p) ∩ pr (s * p) ⁻¹' connectedComponentIn ((f c)^[s * n l] ⁻¹' Lit c (n (m + 1)))
        x) h₁ P₁ D₁ K₁ r₁ E₁)
    {w v : ℝ} (hw : Wat c n m w) (hv : Out c n J U Y pr v) : 1 / h₁ ≤ 2 ^ (s * n l / q) * (w + v)
        := by
  have Ch := H.ch (m + 1) (by omega)
  have hsub1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  set M := s * n l with hMd
  set τ := s * p with hτ
  have hM : n (J - 1) * τ = M := by rw [hτ, hMd, ← Z.per]; ring
  have hFM : ∀ u, ((f c)^[n (J - 1)])^[τ] u = (f c)^[M] u := fun u => by rw [← iterate_mul, hM]
  have he' : (f c)^[M] x ∈ Bsh c (n (m + 1 - 1)) (n (m + 1)) e := by rwa [hsub1]
  set X := connectedComponentIn ((f c)^[M] ⁻¹' Lit c (n (m + 1))) x with hX
  have hXi : (f c)^[M] '' X = Bsh c (n m) (n (m + 1)) e := by have := comp_img Ch he'; rwa [hsub1]
      at this
  -- the cover at time `0`
  have e0 : connectedComponentIn ((f c)^[0] ⁻¹' Lit c (n (m + 1))) ((f c)^[M] x) = Bsh c (n m)
      (n (m + 1)) e := by
    rw [iterate_zero, preimage_id, bsh_comp Ch he', hsub1]
  have hL0 : (f c)^[0] ⁻¹' Lit c (n (m + 1)) = Lit c (n (m + 1)) := by rw [iterate_zero,
      preimage_id]
  obtain ⟨h₀, P₀, A₀, D₀, K₀, r₀, E₀, F₀⟩ := stage_cover H Z (k := 0) (M := 0) (by simp) hJ (x :=
      (f c)^[M] x) (by rw [hL0]; exact Pt.bsh_lit Ch _ he') (heY he)
  rw [e0, hL0] at A₀ F₀
  have hloc := (loc_le H hJ hv hw heY A₀).2
  -- the map
  have T := Z.tower
  obtain ⟨g₀, Q₀, W₀, V₀⟩ := Z.proj.cover 0
  obtain ⟨g₁, Q₁, W₁, V₁⟩ := Z.proj.cover τ
  set Φ := Tw.ft fs 0 τ with hΦ
  have hUτ : U (0 + τ) = U τ := by rw [Nat.zero_add]
  have Gd : DifferentiableOn ℂ Φ (U τ) := hUτ ▸ T.ft_holo 0 τ
  have Gm : MapsTo Φ (U τ) (U 0) := hUτ ▸ T.ft_maps 0 τ
  have Gp : ∀ z ∈ U τ, pr 0 (Φ z) = (f c)^[M] (pr τ z) := fun z hz => by rw [hΦ, pr_ft T Z.proj τ
      z hz, hFM]
  have k0 : ∀ z ∈ U 0, pr 0 z ∈ Lit c (n (m + 1)) → z ∈ Y 0 := fun z hz h => V₀.mem_k hz (lit_base
      H hJ h)
  have k1 : ∀ z ∈ U τ, (f c)^[M] (pr τ z) ∈ Lit c (n (m + 1)) → z ∈ Y τ := fun z hz h => V₁.mem_k
      hz (pre_base H hM hJ h)
  set 𝒦₀ := Y 0 ∩ pr 0 ⁻¹' Lit c (n (m + 1)) with h𝒦₀
  set 𝒦₁ := Y τ ∩ pr τ ⁻¹' ((f c)^[M] ⁻¹' Lit c (n (m + 1))) with h𝒦₁
  have G1 : ∀ z ∈ U τ, Φ z ∈ 𝒦₀ ↔ z ∈ 𝒦₁ := fun z hz =>
    ⟨fun h => by have h2 : (f c)^[M] (pr τ z) ∈ Lit c (n (m + 1)) := Gp z hz ▸ h.2; exact ⟨k1 z hz
        h2, h2⟩,
      fun h => by have h2 : pr 0 (Φ z) ∈ Lit c (n (m + 1)) := (Gp z hz).symm ▸ h.2; exact ⟨k0 _
          (Gm hz) h2, h2⟩⟩
  have hc0 : IsCompact 𝒦₀ := V₀.cpt.of_isClosed_subset ((V₀.holo.continuousOn.mono
      V₀.sub).preimage_isClosed_of_isClosed V₀.cpt.isClosed (Pt.lit_cpt Ch).isClosed)
      inter_subset_left
  have hc1 : IsCompact 𝒦₁ := V₁.cpt.of_isClosed_subset ((V₁.holo.continuousOn.mono
      V₁.sub).preimage_isClosed_of_isClosed V₁.cpt.isClosed (pre_cpt H m M).isClosed)
      inter_subset_left
  have hz0 : (0 : ℂ) ∈ Lit c (n (m + 1)) := Pt.bsh_lit Ch 0 (Pt.zero_mem Ch)
  have Gn : ∀ z ∈ U τ \ 𝒦₁, deriv Φ z ≠ 0 := fun z hz h0 => by
    have hz1 := hz.1
    have d1 := (Gd.differentiableAt ((T.opn τ).mem_nhds hz1)).hasDerivAt
    have d2 := (V₀.holo.differentiableAt ((T.opn 0).mem_nhds (Gm hz1))).hasDerivAt
    have d3 := (V₁.holo.differentiableAt ((T.opn τ).mem_nhds hz1)).hasDerivAt
    have d4 := ((differentiable_f c).iterate M (pr τ z)).hasDerivAt
    have h1 : (fun u => pr 0 (Φ u)) =ᶠ[𝓝 z] fun u => (f c)^[M] (pr τ u) :=
        by filter_upwards [(T.opn τ).mem_nhds hz1] with u hu using Gp u hu
    have e1 : deriv (fun u => pr 0 (Φ u)) z = _ := (d2.comp z d1).deriv
    have e2 : deriv (fun u => (f c)^[M] (pr τ u)) z = _ := (d4.comp z d3).deriv
    rw [h1.deriv_eq, e2, h0, mul_zero] at e1
    have h2 := (mul_eq_zero.1 e1).resolve_right (V₁.imm z hz1)
    obtain ⟨i, hi, e3⟩ : ∃ i < M, (f c)^[i] (pr τ z) = 0 :=
      by by_contra! h3; exact Fl.iter_deriv_ne h3 h2
    have h4 : (f c)^[M] (pr τ z) ∈ Lit c (n (m + 1)) := by
      rw [show M = (M - i) + i by omega, iterate_add_apply, e3]; exact Pt.lit_inv Ch _ hz0
    exact hz.2 ⟨k1 z hz1 h4, h4⟩
  have o1 : IsOpen (U τ \ 𝒦₁) := (T.opn τ).sdiff hc1.isClosed
  have Gc := cov_of_proper o1 ((T.opn 0).sdiff hc0.isClosed) (Gd.mono sdiff_subset)
      (fun z hz => ⟨Gm hz.1, fun h => hz.2 ((G1 z hz.1).1 h)⟩) Gn fun A hA hAs => by
    have h1 := Fl.tw_proper_t T 0 τ hA (hAs.trans sdiff_subset)
    rw [hUτ] at h1
    convert h1 using 1
    ext z; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => (hAs h.2).2 ((G1 z h.1).2 h')⟩,
        h.2⟩⟩
  -- the lift
  obtain ⟨O, q1, q2, q3, q4⟩ := F₀.near
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := exists_inv q1 (F₀.holo.mono q3) q4
  have hr : ∀ z ∈ D₁, r₁ z ∈ U τ := fun z hz => F₁.maps hz
  have hG : DifferentiableOn ℂ (fun z => Φ (r₁ z)) D₁ := Gd.comp F₁.holo hr
  have hK : ∀ z ∈ K₁, Φ (r₁ z) ∈ Y 0 ∩ pr 0 ⁻¹' Bsh c (n m) (n (m + 1)) e := fun z hz => by
    have h1 : r₁ z ∈ Y τ ∩ pr τ ⁻¹' X := F₁.img ▸ mem_image_of_mem r₁ hz
    have hu := hr z (F₁.sub hz)
    have h2 : pr 0 (Φ (r₁ z)) ∈ Bsh c (n m) (n (m + 1)) e :=
      by rw [Gp _ hu, ← hXi]; exact mem_image_of_mem _ h1.2
    have h3 : pr τ (r₁ z) ∈ (f c)^[M] ⁻¹' Lit c (n (m + 1)) := connectedComponentIn_subset _ _
        (show pr τ (r₁ z) ∈ X from h1.2)
    exact ⟨((G1 _ hu).2 ⟨h1.1, h3⟩).1, h2⟩
  obtain ⟨g, g1, g2, g3, -, S, d, t1, t2, t3, t4⟩ := lift_filled (G := fun z => Φ (r₁ z)) (g₀ :=
      fun z => σ (Φ (r₁ z))) (N := D₁ ∩ (fun z => Φ (r₁ z)) ⁻¹' (r₀ '' O)) F₀ F₁ hG
    (fun z hz => ⟨Gm (hr z hz.1), fun h' => hz.2 (F₁.mem_k hz.1 ((G1 _ (hr z hz.1)).1 h'))⟩)
        (hG.continuousOn.isOpen_inter_preimage F₁.d_open s1)
    (fun z hz => ⟨F₁.sub hz, by obtain ⟨u, hu, e⟩ := F₀.sur_k (hK z hz); exact ⟨u, q2 hu, e⟩⟩)
        (s2.comp (hG.mono inter_subset_left) fun z hz => hz.2) (fun z hz => q3 (s3 hz.2))
        fun z hz => s4 _ hz.2
  have LC : LiftC (U 0) 𝒦₀ (Y 0 ∩ pr 0 ⁻¹' Bsh c (n m) (n (m + 1)) e) h₀ P₀ D₀ K₀ r₀ E₀ (U τ)
      𝒦₁ (Y τ ∩ pr τ ⁻¹' X) h₁ P₁ D₁ K₁ r₁ E₁ Φ g S d :=
    { F := F₀, F₁ := F₁, o₁ := o1, g_diff := Gd.mono sdiff_subset, g_ne := Gn, g_cov := Gc,
        cont := g1.continuousOn, maps := g2, lift := g3
      core := fun z hz => F₀.mem_k (g2 (F₁.sub hz)) (by rw [g3 z (F₁.sub hz)]; exact F₀.k_sub (hK
          z hz)), t_diff := t1, t_maps := t2, t_lift := t3, t_add := t4 }
  -- the degree
  obtain ⟨N, n1, n2, n3⟩ := near_deg Ch hq0 (by rwa [hsub1]) hqM he'
  obtain ⟨O₁, p1, p2, p3, p4⟩ := F₁.near
  obtain ⟨O₂, w1, w2, w3, w4⟩ := V₁.near
  have hd := LC.deg_le (N := (O₁ ∩ r₁ ⁻¹' O₂) ∩ (fun z => pr τ (r₁ z)) ⁻¹' N) (m := 2 ^ (M / q))
    (((V₁.holo.continuousOn.comp (F₁.holo.continuousOn.mono (inter_subset_left.trans p3))
        fun z hz => hr z (p3 hz.1))).isOpen_inter_preimage ((F₁.holo.continuousOn.mono
        p3).isOpen_inter_preimage p1 w1) n1)
    (fun z hz => by
      have h1 : r₁ z ∈ Y τ ∩ pr τ ⁻¹' X := F₁.img ▸ mem_image_of_mem r₁ hz
      exact ⟨⟨p2 hz, w2 h1.1⟩, n2 h1.2⟩) fun u => by
    have hi : InjOn (fun z => pr τ (r₁ z)) {z ∈ (O₁ ∩ r₁ ⁻¹' O₂) ∩ (fun z => pr τ (r₁ z))
        ⁻¹' N | g z = u} := fun z hz z' hz' e => p4 hz.1.1.1 hz'.1.1.1 (w4 hz.1.1.2 hz'.1.1.2 e)
    rw [← hi.encard_image]
    refine (encard_le_encard ?_).trans (n3 (pr 0 (r₀ u)))
    rintro _ ⟨z, ⟨hz, rfl⟩, rfl⟩
    exact ⟨hz.2, by rw [← Gp _ (hr z (p3 hz.1.1)), g3 z (p3 hz.1.1)]⟩
  have h5 : (0 : ℝ) < 1 / h₀ := one_div_pos.2 F₀.ac.h_pos
  calc 1 / h₁ ≤ |(d : ℝ)| * (1 / h₀) := LC.height_le
    _ ≤ 2 ^ (M / q) * (1 / h₀) := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) h5.le
    _ ≤ 2 ^ (M / q) * (w + v) := mul_le_mul_of_nonneg_left hloc (by positivity)

/-- the bush `a` and its component -/
lemma cmp_eq (hl : 1 ≤ l) {a M : ℕ} {x : ℂ} (hx : x ∈ Bsh c (n (l - 1)) (n l) a) :
    Cmp c n l a M = connectedComponentIn ((f c)^[M] ⁻¹' Lit c (n l)) x :=
  by
  have Ch := H.ch l hl
  have hs : Bsh c (n (l - 1)) (n l) a ⊆ (f c)^[M] ⁻¹' Lit c (n l) := fun z hz =>
    Pt.lit_inv Ch M (Pt.bsh_lit Ch a hz)
  have h1 := (bsh_cont Ch a).2.1.isPreconnected.subset_connectedComponentIn hx hs
  exact
    Subset.antisymm (iUnion₂_subset fun z hz => (connectedComponentIn_eq (h1 hz)).ge)
      (subset_iUnion₂_of_subset x hx Subset.rfl)
end

section stage
variable (b : ℕ) (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ) (J l p : ℕ) [NeZero p]
  (U : ℕ → Set ℂ) (C L : ℕ → ZMod p → Set ℂ) (Y : ℕ → Set ℂ) (pr fs is : ℕ → ℂ → ℂ)

/-- `Y_0 ⊆ Y_k` -/
lemma yk_le {F : ℂ → ℂ} {𝔅 : Set ℂ} {b₀ : ℂ} (B : MapsTo F 𝔅 𝔅) (k : ℕ) :
    Yk F 𝔅 b₀ 0 ⊆ Yk F 𝔅 b₀ k :=
  connectedComponentIn_mono _ fun _ hz => B.iterate k hz

/-- the base is invariant -/
lemma base_inv {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}
    (H : Lvs b c n t t' ρ y) (J k : ℕ) : MapsTo (f c)^[k] (Base c n J) (Base c n J) :=
  by
  intro z hz
  rw [Base] at hz ⊢
  split_ifs at hz ⊢ with h
  · rw [mem_ofPred_eq, Fl.Gr_iter, show Gr c z = 0 from hz, mul_zero]
  · exact Pt.lit_inv (H.ch J (by omega)) k hz

/-- **D1.** -/
theorem sndEx : SndEx b c n t t' ρ y J l p U C L Y pr fs is :=
  by
  intro H Z a s ha
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by have := Z.one_le; omega⟩
  have Ch := H.ch (m + 1) (by omega)
  obtain ⟨x, hx⟩ := (bsh_cont Ch a).2.1.nonempty
  obtain ⟨h₁, P₁, -, D₁, K₁, r, E₁, F⟩ :=
    stage_cover H Z (k := s * p) (M := s * n (m + 1)) (by rw [← Z.per]; ring) Z.le (x := x)
      (Pt.lit_inv Ch _ (Pt.bsh_lit Ch a hx)) (yk_le (base_inv H J _) _ (ha hx))
  exact ⟨h₁, P₁, D₁, K₁, r, E₁, by rw [Snd, cmp_eq H (by omega) hx]; exact F⟩

/-- **D2.** -/
theorem escW : EscW b c n t t' ρ y J l p U C L Y pr fs is := by
  intro H Z a s h₃ P₃ D K' r E ha hS w v hw hv
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by have := Z.one_le; omega⟩
  have Ch := H.ch (m + 1) (by omega)
  obtain ⟨x, hx⟩ := (bsh_cont Ch a).2.1.nonempty
  rw [Snd, cmp_eq H (by omega) hx] at hS
  have hd : n m ∣ s * n (m + 1) := (H.dvd (Nat.le_succ m)).mul_left s
  have he : (f c)^[s * n (m + 1)] x ∈ Bsh c (n (m + 1 - 1)) (n (m + 1)) a := by
    have h1 := bsh_iter Ch (s * n (m + 1)) a ▸ mem_image_of_mem _ hx
    obtain ⟨r, hr⟩ : n (m + 1 - 1) ∣ s * n (m + 1) := hd
    rwa [hr, ← bsh_mod, Nat.add_mul_mod_self_left, bsh_mod, ← hr] at h1
  exact stage_le H Z Z.le (H.pos m) dvd_rfl hd he ha hS hw hv

/-- **D3.** -/
theorem islW : IslW b c n t t' ρ y J l p U C L Y pr fs is := by
  intro H Z s i z hzY hzi hiY hz h Q A w' v hw hv
  have Ch := H.ch (l + 2) (by omega)
  have Cl := H.ch l Z.one_le
  have hJ : J ≤ l + 1 + 1 := by have := Z.le; omega
  have hM : n (J - 1) * (s * p) = s * n l := by rw [← Z.per]; ring
  obtain ⟨e, -, he⟩ := (Pt.lit_iff Ch).1 hz
  have he : (f c)^[s * n l] z ∈ Bsh c (n (l + 1)) (n (l + 1 + 1)) e := he
  -- the image of `z` lies in the petal, so the bush `e` lies in `Y_0`
  have h1 : (f c)^[s * n l] z ∈ (f c)^[i] '' Tun.Kn c (n l) := by
    obtain ⟨-, -, -, ⟨K, T⟩, -⟩ := lvl_facts Cl
    have h2 : (f c)^[s * n l] z ∈ (f c)^[s * n l] '' ((f c)^[i] '' Tun.Kn c (n l)) :=
        mem_image_of_mem _ hzi
    rwa [← image_comp, ← iterate_add, Rg.image_mod T.cyc, Nat.mul_add_mod_self_right,
        ← Rg.image_mod T.cyc] at h2
  have heY : Bsh c (n (l + 1)) (n (l + 1 + 1)) e ⊆ Yk (f c)^[n (J - 1)] (Base c n J) 0 0 := by
    have h3 : Bsh c (n (l + 1)) (n (l + 1 + 1)) e ⊆ (f c)^[0] ⁻¹' Lit c (n (l + 1 + 1)) :=
        fun u hu => Pt.bsh_lit Ch e hu
    exact ((bsh_cont Ch e).2.1.isPreconnected.subset_connectedComponentIn he h3).trans (comp_yk H
        (m := l + 1) (k := 0) (by simp) hJ (hiY h1))
  obtain ⟨h₁, P₁, A₁, D₁, K₁, r, E₁, F⟩ := stage_cover H Z (m := l + 1) hM hJ hz hzY
  have key := stage_le H Z (m := l + 1) (q := n l) hJ (H.pos l) (H.dvd (Nat.le_succ l))
      (dvd_mul_left _ _) he heY F hw hv
  rw [Nat.mul_div_cancel _ (H.pos l)] at key
  exact (one_div_le_one_div_of_le F.ac.h_pos (cover_uniq (inter_subset_inter_right _
      (preimage_mono (connectedComponentIn_subset _ _))) A₁ A)).trans key
end stage

end MLC.Wv
