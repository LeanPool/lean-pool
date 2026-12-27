/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WzN
public import LeanPool.MandelbrotLocalConnectivity.WzJ
public import LeanPool.MandelbrotLocalConnectivity.WzL
public import LeanPool.MandelbrotLocalConnectivity.WxK
public import LeanPool.MandelbrotLocalConnectivity.WuI
public import LeanPool.MandelbrotLocalConnectivity.WuJ
public import LeanPool.MandelbrotLocalConnectivity.WvW
public import LeanPool.MandelbrotLocalConnectivity.Wr5K

/-!
# Waves, E6, the assembly: `Case2`

`notes-review/WaveBd-blueprint.md`, section 5, Case 2. The leaf is read in the strip of the
obstacle `SS = f^i (P_0)`: `H` is its lift.
`index`: `H` starts on one side of the obstacle and is on the other side after the time `u`. For
`u = g.a` this is a contradiction. For `u > g.a` the first part of the leaf is lifted to the
second cover (`lift_or`); if the lift is not complete, a part leaves the second cover (`esc_nt`);
if it is complete, `arcs_case` gives the arc over the side `X₂`.
-/

public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Wz
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Delay MLC.FinOrb MLC.Rg MLC.PBw
  MLC.Fl MLC.Wd MLC.Wy MLC.Wv MLC.Wr5
open MLC.HC MLC.StarRot MLC.Tw
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.Surf (Qd)

/-- the two sides are disjoint -/
lemma sides_disj {c : ℂ} {SS : Set ℂ} {qS : ℂ → ℂ} {hS : ℝ} {ΛS : ℝ → ℝ → ℂ} {z z' : ℂ}
    {θ₁ θ₂ : ℝ} (LS : La c SS qS hS ΛS) (R : Rg2 c SS z z' θ₁ θ₂) (n : ℤ) :
    Disjoint (Rt hS ΛS (θ₁ + n)) (Lf hS ΛS (θ₂ + n)) :=
  by
  obtain ⟨s₁, S1⟩ := LS.exists_mk R.hz R.l
  obtain ⟨s₂, S2⟩ := LS.exists_mk R.hz' R.l'
  exact
    (LS.sides (LS.mark_add S1 n)).2.2.1.mono_right
      (LS.lf_anti (LS.mark_add S2 n) (by linarith [R.lt]))

/-- a point over the filled set is on one of the sides of a ray -/
lemma on_side {c : ℂ} {SS : Set ℂ} {qS : ℂ → ℂ} {hS : ℝ} {ΛS : ℝ → ℝ → ℂ}
    (LS : La c SS qS hS ΛS) {θ : ℝ} {z : ℂ} (hz : z ∈ SS) (l : Ld (Rb c) θ z) {w : ℂ}
    (hw : w ∈ S hS) (hf : qS w ∈ fill c) : w ∈ Rt hS ΛS θ ∨ w ∈ Lf hS ΛS θ :=
  by
  obtain ⟨m, hm⟩ := LS.exists_mk hz l
  have h1 : w ∈ Rt hS ΛS θ ∪ Lf hS ΛS θ :=
    by
    rw [(LS.sides hm).2.2.2.1]
    refine ⟨hw, ?_⟩
    rintro ⟨s, hs, e⟩
    have h2 := LS.eq θ s hs
    rw [e] at h2
    exact (dynM LS.hc).esc θ s hs.1 (h2 ▸ hf)
  exact h1

variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ}
  {x : ℕ → ℂ} {J l p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ}
  {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {a : Arc P h}
  {W δ : ℝ} {Φ : ℂ → ℂ} {X : Set ℝ} {i : ℕ}

/-- **E6.** -/
theorem case2 : Case2 b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i := by
  intro H h₃ P₃ D K' r E hS T₂ hT₂ h₄ Q₄ A₄ X₂ h1 h2 hOn hSd Pt HP a₀ G0 G1 x' hx' c₁ hc₁ g u v
      hlen G ξ₀ ξ hξ₀ ⟨k, k1, k2, k3, k4, k5⟩ hξ hfar
  have hl := H.stage.one_le
  have R₀ := H.wave.rect
  obtain ⟨ga, gb⟩ := leaf_par hc₁ G.img
  -- the obstacle and its two rays
  obtain ⟨lt, lt1, z, hz, z', hz', lz, lz', dj⟩ := hSd
  have R := ss_rg2 H.nst hl H.chn H.i_lt lt lt1 hz hz' lz lz'
  have hzz : z ≠ z' := by obtain ⟨e, he, d, ho⟩ := hOn; exact ends_ne (H.nst.lv (l + 1)
      (by omega) (by omega)) he ho lz lz'
  obtain ⟨qS, hS', ΛS, LS⟩ := la_ss R hzz
  obtain ⟨qF, hF, ΛF, LF⟩ := la_fl H
  obtain ⟨qI, hI, ΛI, LI⟩ := la_isl H
  obtain ⟨μ₀, β₀, P0⟩ := H.pl_zero LF
  obtain ⟨μ₁, β₁, k₁, hk₁, P1⟩ := H.pl_one LI HP (H.no_one₁ HP)
  -- the far island
  obtain ⟨ε, e1, e2⟩ := H.far_both h1 h2 R HP
  obtain ⟨n0, n0W, n1W⟩ := e2 ε le_rfl
  obtain ⟨g₀, a1, a2, a3, a4, a5⟩ := H.gap_zero h1 h2 R G0
  obtain ⟨g₁, b1, b2, b3, b4, b5⟩ := H.gap_one h1 h2 R G1
  -- the leaf in the strip at the time 0
  set kk : ℝ → ℂ := fun s => Φ (x' + s * I) with hkk
  have hxW := H.wave.sub hx'
  have pr0 := H.leaf_pr hc₁ G
  have mQ : ∀ s ∈ Ioo (0 : ℝ) 1, (x' + s * I : ℂ) ∈ Qd W := fun s hs => ⟨by simpa using ⟨by
      linarith [hxW.1], by linarith [hxW.2]⟩, by simpa using hs⟩
  have kkc : ContinuousOn kk (Ioo 0 1) := R₀.hol.continuousOn.comp (by fun_prop) mQ
  have kkm : MapsTo kk (Ioo 0 1) (S (h a.e)) := fun s hs => R₀.bij.mapsTo (mQ s hs)
  have kkN : ∀ᶠ s in 𝓝[<] (1 : ℝ), kk s ∈ {w | w ∈ S (h a.e) ∧ (a.T w).im < ε} := by
    filter_upwards [(R₀.top x' ⟨by linarith [hxW.1], by linarith [hxW.2]⟩).eventually (gt_mem_nhds
        e1), Ioo_mem_nhdsLT one_pos] with s hs hs' using ⟨kkm hs', hs⟩
  obtain ⟨f1, f2, f3, f4⟩ := H.far HP hc₁ G (kk := kk) pr0 h1 h2 R
  have u0 : 0 ≤ u := ga ▸ G.le_u
  have v1 : v ≤ 1 := gb ▸ G.v_le
  have sub : ∀ s ∈ Ioo u v, s ∈ Ioo (0 : ℝ) 1 := fun s hs => ⟨u0.trans_lt hs.1, hs.2.trans_le v1⟩
  obtain ⟨Hh, H1, H2, H3, m, Hn⟩ := index LS LF LI (ss_flower H.nst hl H.chn H.i_lt)
      (ss_isl H.nst hl H.chn H.i_lt) R P0 P1 hk₁ n0 (fun w hw => hw.1) n0W n0 (fun w hw => hw.1) n1W
    a1 a2 a3 a4 (a5 ε e1) b1 b2 b3 b4 (b5 ε e1) (st_one H.nst hl H.chn H.i_lt R G1 LI P1)
        kkc kkm hξ₀ kkN u0 G.lt v1 k1 k2 k5
    (by filter_upwards [k4.eventually (gt_mem_nhds e1), Ioo_mem_nhdsLT G.lt] with s hs hs' using
        ⟨k2 hs', hs⟩) (fun s hs => by rw [pr0 s (sub s hs), k3 s hs]) f1 f2 f3 (f4 ε e1)
        hξ (hfar.imp And.left And.left)
  have H3' : ∀ s ∈ Ioo (0 : ℝ) 1, qS (Hh s) = pr (1 * p) (g.γ s) := fun s hs => (H3 s hs).trans
      (pr0 s hs)
  have dd := sides_disj LS R m
  -- `γ''` does not start at the start of the leaf
  have up : 0 < u := by
    rcases u0.eq_or_lt with e | h'
    · exfalso
      rw [← e] at Hn
      rcases Hn with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> obtain ⟨s, s1, s2⟩ := (q1.and q2).exists
      exacts [disjoint_left.1 dd s1 s2, disjoint_left.1 dd s2 s1]
    · exact h'
  have ug : g.a < u := by rw [ga]; exact up
  have hub : u < g.b := G.lt.trans_le G.v_le
  have u1 : u ∈ Ioo (0 : ℝ) 1 := ⟨up, gb ▸ hub⟩
  -- the first part of the leaf
  obtain ⟨α, α1, αg, αU, αY, α0, αu, αe⟩ := first_part H hlen G ((g.cont.continuousAt
      (Ioo_mem_nhds ug hub)).tendsto.mono_left nhdsWithin_le_nhds)
  have d0 := case_d H.lvs H.nst hl H.chn H.i_lt 1 (n (l - 1)) i α0
  rw [← hT₂] at αe d0
  obtain ⟨w₀, hw₀, e₀⟩ := hS.sur_k (l := α g.a) ⟨αY, d0.1⟩
  have mga : g.a ∈ Icc g.a u := ⟨le_rfl, G.le_u⟩
  have mgu : u ∈ Icc g.a u := ⟨G.le_u, le_rfl⟩
  rcases lift_or hS G.le_u α1 hw₀ e₀.symm with ⟨β, βc, βD, βr, -⟩ | ⟨τ₁, τ₂, t1, t2, t3, q, qc,
      qm, q0, q1⟩
  swap
  · obtain ⟨κ', r1, r2⟩ := esc_nt hS g t1 t2 (t3.trans hub.le) qc (fun τ hτ => ⟨(qm τ hτ).1,
      by rw [(qm τ hτ).2, αg τ (t1.trans_lt hτ.1)]⟩) q0 q1
    exact ⟨_, part_part g t1 t2 (t3.trans hub.le), t3, .inl ⟨κ', r1, r2⟩⟩
  -- the place of `H` at the time `u`
  have cu : ∀ {O : Set ℂ}, IsOpen O → Hh u ∈ O → ∀ᶠ s in 𝓝[>] u, Hh s ∈ O := fun hO h' =>
      ((H1.continuousAt (isOpen_Ioo.mem_nhds u1)).eventually (hO.mem_nhds h')).filter_mono
      nhdsWithin_le_nhds
  have fu : qS (Hh u) ∈ fill c := by
    rw [H3' u u1, ← αg u ug]
    have C₂ := dsk_ts H.lvs H.stage H.nst (bsh_base H) hS (T := T₂) (k := l + 1) (M := n (l - 1))
        (i₀ := i) ⟨.inl ⟨rfl, rfl⟩, rfl, hT₂⟩ A₄
    refine C₂.fill ⟨β u, mem_ts H hS (βD mgu) (by rw [βr _ mgu]; exact αe), ?_⟩
    simp only [βr _ mgu]
  obtain ⟨s₁, S1⟩ := LS.exists_mk R.hz R.l
  obtain ⟨s₂, S2⟩ := LS.exists_mk R.hz' R.l'
  have D1 := LS.sides (LS.mark_add S1 m)
  have D2 := LS.sides (LS.mark_add S2 m)
  have ld : ∀ {θ : ℝ} {w : ℂ}, Ld (Rb c) θ w → Ld (Rb c) (θ + m) w := fun l => (dynM LS.hc).ld_add
      m l
  have Hn' : ((∀ᶠ s in 𝓝[>] g.a, Hh s ∈ Rt hS' ΛS (X₂.1 + m)) ∧ Hh u ∈ Lf hS' ΛS (X₂.2 + m))
      ∨ ((∀ᶠ s in 𝓝[>] g.a, Hh s ∈ Lf hS' ΛS (X₂.2 + m)) ∧ Hh u ∈ Rt hS' ΛS (X₂.1 + m)) := by
    rw [ga]
    refine Hn.imp (fun ⟨q1, q2⟩ => ⟨q1, ?_⟩) fun ⟨q1, q2⟩ => ⟨q1, ?_⟩
    · refine (on_side LS R.hz' (ld R.l') (H2 u1) fu).resolve_left fun h' => ?_
      obtain ⟨s, r1, r2⟩ := (q2.and (cu D2.1 h')).exists
      exact disjoint_left.1 D2.2.2.1 r2 r1
    · refine (on_side LS R.hz (ld R.l) (H2 u1) fu).resolve_right fun h' => ?_
      obtain ⟨s, r1, r2⟩ := (q2.and (cu D1.2.1 h')).exists
      exact disjoint_left.1 D1.2.2.1 r1 r2
  have s0 : ∀ s ∈ Ioc g.a u, s ∈ Ioo (0 : ℝ) 1 := fun s hs => ⟨ga ▸ hs.1, hs.2.trans_lt u1.2⟩
  have hST : (f c)^[i] '' Ob c l n t t' K x (l + 1)
    0 ⊆ Cmp c n l (i + 1) (1 * n l) ∩ (f c)^[1 * n l] ⁻¹' T₂ :=
    by rw [hT₂]; exact case_a H.lvs H.nst hl H.chn H.i_lt (Or.inl rfl) one_pos _ _
  obtain ⟨κ, r1, r2, r3⟩ := arcs_case H.lvs H.stage H.nst (bsh_base H) hS (T := T₂) (k := l + 1)
      (M := n (l - 1)) (i₀ := i) ⟨.inl ⟨rfl, rfl⟩, rfl, hT₂⟩ A₄ LS R hzz (img_ts H hS hST) dj
    ((leaf_inj H hx' hc₁ G).mono (Ioo_subset_Ioo_right hub.le)) le_rfl hub.le ug βc βD (fun s
        hs => by rw [βr s ⟨hs.1.le, hs.2.le⟩, αg s hs.1]) (mem_ts H hS (βD mga)
        (by rw [βr _ mga]; exact d0)) (mem_ts H hS (βD mgu) (by rw [βr _ mgu]; exact αe))
    (H1.mono s0) (fun s hs => H2 (s0 s hs)) (fun s hs => by rw [H3' s (s0 s hs), βr s ⟨hs.1.le,
        hs.2⟩, αg s hs.1]) Hn'
  exact ⟨κ, r1, r2, .inr r3⟩

end MLC.Wz
