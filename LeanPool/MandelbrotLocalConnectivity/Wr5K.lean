/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Wr5J
public import LeanPool.MandelbrotLocalConnectivity.WvU
public import LeanPool.MandelbrotLocalConnectivity.WuB
public import LeanPool.MandelbrotLocalConnectivity.WzD
public import LeanPool.MandelbrotLocalConnectivity.Wr5I

/-!
# Waves, E5, part K: `Case1`

`notes-review/WaveBd-blueprint.md`, section 5, Case 1. `α` is the first part of a good leaf. It is
lifted to the second cover `D` (`Wy.lift_or`); if the lift is not complete, a part of `α` leaves
the second cover (`esc_nt`).
If it is complete, it starts before the place 1 and ends behind the place `2 q + 2`. So it passes
the four fat obstacles at `q - 1`, `q + 1`, `2 q - 1`, `2 q + 1` (`stp`, for the fat tree): it has
an arc over a side, or it hits all four.
If it hits them, it passes the thin obstacles at `q` and `2 q` between the hits (`stp`, for the
thin tree): it has an arc over a side, or it hits both. Then it joins two islands (`isl_step`).
-/

public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Wr5
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Delay MLC.FinOrb MLC.Rg MLC.PBw
  MLC.Fl MLC.Wd MLC.Wy MLC.Wv
open MLC.HC MLC.StarRot MLC.Tw
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.Wz (part part_part)

variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ}
  {x : ℕ → ℂ} {J l p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ}
  {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {a : Arc P h}
  {W δ : ℝ} {Φ : ℂ → ℂ} {X : Set ℝ} {i : ℕ}

section
variable (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
include H

/-- the good leaves are injective -/
lemma leaf_inj {s : ℕ} {Pt : ℂ → ℂ} {x' : ℝ} (hx : x' ∈ X) {c₁ : Cv}
    (hc : Leaf (fun w => P a.e (Φ w)) x' c₁) {g : Cv} {u v : ℝ}
    (G : Good U C fs is (s * p) a Pt c₁ g u v) : InjOn g.γ (Ioo g.a g.b) :=
  by
  obtain ⟨c1, c2, c3⟩ := hc
  obtain ⟨g1, g2, g3⟩ := G.img
  intro t₁ h1 t₂ h2 e
  have k1 := g3 t₁ h1; have k2 := g3 t₂ h2
  rw [g1, g2, c1, c2] at h1 h2
  rw [c3 _ h1] at k1; rw [c3 _ h2, ← e, ← k1] at k2
  have m : ∀ τ ∈ Ioo (0 : ℝ) 1, ((x' : ℂ) + τ * I) ∈ Surf.Bx W := fun τ hτ =>
    by
    have h3 : x' ∈ Ioo 0 W := H.wave.sub hx
    exact mem_reProdIm.2 ⟨by simpa using h3, by simpa using hτ⟩
  have := H.wave.rect.inj (m _ h1) (m _ h2) k2.symm
  simpa using congrArg im this

/-- `n (J-1) · s p = s · n l` -/
lemma per_s (s : ℕ) : n (J - 1) * (s * p) = s * n l := by rw [← H.stage.per]; ring

/-- the component `Cmp` lies in the base -/
lemma cmp_yk (s : ℕ) :
    Cmp c n l (i + 1) (s * n l) ⊆ Yk (f c)^[n (J - 1)] (Base c n J) 0 (s * p) :=
  by
  have h1 := H.stage.one_le
  obtain ⟨z, hz⟩ := (bsh_cont (H.lvs.ch l h1) (i + 1)).2.1.nonempty
  have h2 :=
    comp_yk H.lvs (m := l - 1) (per_s H s) (by have := H.stage.le; omega)
      (yk_le (base_inv H.lvs J _) (s * p) (bsh_base H hz))
  rw [Nat.sub_add_cancel h1] at h2
  rw [cmp_eq H.lvs h1 hz]; exact h2

/-- the flower in the tower -/
lemma flower {k : ℕ} {z : ℂ} :
    z ∈ C k a.e ↔ z ∈ Y k ∧ pr k z ∈ Bsh c (n l) (n (l + 1)) (i + 1) := by
  rw [H.stage.fl, ← bsh_mod c (n l) (n (l + 1)) (i + 1), H.i_eq, bsh_mod]; rfl

/-- **The first part of a good leaf**, on a closed interval. It ends in the tree. -/
theorem first_part {s : ℕ} {Pq : ℂ → ℂ} {c₁ g : Cv} {u v : ℝ}
    (hlen : g.len (fun _ => 1) ≠ ⊤) (G : Good U C fs is (s * p) a Pq c₁ g u v) {ζ : ℂ}
    (hζ : Tendsto g.γ (𝓝[>] u) (𝓝 ζ)) :
    ∃ α : ℝ → ℂ,
      ContinuousOn α (Icc g.a u) ∧
        (∀ τ, g.a < τ → α τ = g.γ τ) ∧
          MapsTo α (Icc g.a u) (U (s * p)) ∧
            α g.a ∈ Y (s * p) ∧
              pr (s * p) (α g.a) ∈ Bsh c (n l) (n (l + 1)) (i + 1) ∧
                α u = ζ ∧
                  pr (s * p) (α u) ∈
                    Cmp c n l (i + 1) (s * n l) ∩
                      (f c)^[s * n l] ⁻¹'
                        Tre c (n (l + 1)) (t (l + 1)) (t' (l + 1)) (y (l + 1)) (y' (l + 1))
                          (n (l - 1)) i (Bsh c (n (l - 1)) (n l) (i + 1)) :=
  by
  have h1 := H.stage.one_le
  have Tw := H.stage.tower
  obtain ⟨⟨z₀, hz₀⟩, -⟩ := g.lands hlen
  have Cc : IsCompact (C (s * p) a.e) := (Tw.holes (s * p)).compact a.e
  have CU : C (s * p) a.e ⊆ U (s * p) := (Tw.holes (s * p)).sub a.e
  have z0C : z₀ ∈ C (s * p) a.e := by
    by_contra hcon
    obtain ⟨O, O', o1, o2, o3, o4, o5⟩ :=
      SeparatedNhds.of_isCompact_isCompact Cc isCompact_singleton
        (disjoint_singleton_right.2 hcon)
    obtain ⟨τ, h2, h3⟩ :=
      ((show ∀ᶠ τ in 𝓝[>] g.a, g.γ τ ∈ O from G.start (o1.mem_nhdsSet.2 o3)).and
          (show ∀ᶠ τ in 𝓝[>] g.a, g.γ τ ∈ O' from hz₀ (o2.mem_nhds (o4 rfl)))).exists
    exact disjoint_left.1 o5 h2 h3
  have hub : u < g.b := G.lt.trans_le G.v_le
  obtain ⟨α, α1, α2, α3⟩ := ext_ends hz₀ hub
  have αU : MapsTo α (Icc g.a u) (U (s * p)) := fun τ hτ =>
    by
    rcases hτ.1.eq_or_lt with e | h2
    · rw [← e, α2]; exact CU z0C
    · rw [α3 τ h2]; exact G.inU τ ⟨h2, hτ.2.trans_lt hub⟩
  have fl0 := (flower H).1 z0C
  have αu : α u = ζ := by
    rcases G.le_u.eq_or_lt with e | h2
    · rw [← e, α2]; rw [← e] at hζ; exact tendsto_nhds_unique hz₀ hζ
    · rw [α3 u h2]
      exact
        tendsto_nhds_unique
          ((g.cont.continuousAt (Ioo_mem_nhds h2 hub)).tendsto.mono_left nhdsWithin_le_nhds)
          hζ
  refine ⟨α, α1, α3, αU, by rw [α2]; exact fl0.1, by rw [α2]; exact fl0.2, αu, ?_⟩
  rcases G.le_u.eq_or_lt with e | h2
  · rw [← e, α2]; exact case_d H.lvs H.nst h1 H.chn H.i_lt s _ _ fl0.2
  · rw [α3 u h2]
    obtain ⟨w, hw⟩ := mem_iUnion.1 (G.at_u h2)
    obtain ⟨hwC, hw⟩ := mem_iUnion.1 hw
    obtain ⟨_, Pg, Eg, F⟩ := H.stage.proj.cover (s * p)
    set B := connectedComponentIn (U (s * p) ∩ ft fs 0 (s * p) ⁻¹' ⋃ j, C 0 j) w with hB
    have BU : B ⊆ U (s * p) ∩ ft fs 0 (s * p) ⁻¹' ⋃ j, C 0 j :=
      connectedComponentIn_subset _ _
    have wB : w ∈ B :=
      by
      refine mem_connectedComponentIn (by_contra fun h => ?_)
      rw [hB, connectedComponentIn_eq_empty h] at hw; exact hw
    refine
      (case_e H.lvs H.nst h1 H.chn H.i_lt s _ _ (E := pr (s * p) '' B)
            (isPreconnected_connectedComponentIn.image _
              (F.holo.continuousOn.mono fun z hz => (BU hz).1))
            ?_ ⟨_, mem_image_of_mem _ wB, ((flower H).1 hwC).2⟩).2
        (mem_image_of_mem _ hw)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (BU hz).2
    rw [H.stage.fl] at hj
    have h3 := Wv.pr_ft Tw H.stage.proj (s * p) z (BU hz).1
    rw [← iterate_mul, per_s H] at h3
    rw [mem_preimage, ← h3]
    exact Pt.bsh_lit (H.lvs.ch (l + 1) (by omega)) _ hj.2

variable {h₃ : ℝ} {P₃ : ℂ → ℂ} {D K' : Set ℂ} {r E : ℂ → ℂ} {s : ℕ}

/-- the points over the tree -/
lemma mem_ts
    (hS : Snd c n l (i + 1) (s * n l) (U (s * p)) (Y (s * p)) (pr (s * p)) h₃ P₃ D K' r E)
    {T : Set ℂ} {z : ℂ} (hz : z ∈ D)
    (h1 : pr (s * p) (r z) ∈ Cmp c n l (i + 1) (s * n l) ∩ (f c)^[s * n l] ⁻¹' T) :
    z ∈ Ts c n l p pr s D K' r T :=
  by
  obtain ⟨_, Pg, Eg, F⟩ := H.stage.proj.cover (s * p)
  refine
    ⟨hS.mem_k hz
        ⟨F.mem_k (hS.maps hz) (connectedComponentIn_subset _ _ (cmp_yk H s h1.1)), ?_⟩,
      h1.2⟩
  obtain ⟨w, hw⟩ := mem_iUnion.1 h1.1
  obtain ⟨-, hw⟩ := mem_iUnion.1 hw
  exact
    (connectedComponentIn_subset ((f c)^[s * n l] ⁻¹' Lit c (n l)) w hw :
      pr (s * p) (r z) ∈ _)

/-- the sets in the tree are images -/
lemma img_ts
    (hS : Snd c n l (i + 1) (s * n l) (U (s * p)) (Y (s * p)) (pr (s * p)) h₃ P₃ D K' r E)
    {T B : Set ℂ} (hB : B ⊆ Cmp c n l (i + 1) (s * n l) ∩ (f c)^[s * n l] ⁻¹' T) :
    B ⊆ (fun z => pr (s * p) (r z)) '' Ts c n l p pr s D K' r T := fun w hw =>
  by
  obtain ⟨_, Pg, Eg, F⟩ := H.stage.proj.cover (s * p)
  obtain ⟨z, hz, rfl⟩ := F.sur_k (cmp_yk H s (hB hw).1)
  obtain ⟨z', hz', rfl⟩ := hS.sur_k (l := z) ⟨hz, (hB hw).1⟩
  exact ⟨z', ⟨hz', (hB hw).2⟩, rfl⟩

/-- **One obstacle**: the curve hits it or has an arc over one of its sides. -/
theorem stp
    (hS : Snd c n l (i + 1) (s * n l) (U (s * p)) (Y (s * p)) (pr (s * p)) h₃ P₃ D K' r E)
    {k j : ℕ} (hk : k = l + 1 ∨ k = l + 2) {T : Set ℂ} {XX : Bool → ℝ × ℝ}
    (hX :
      ∀ ε : Bool,
        (if ε then
            2 ^ i * hh (t' l) (n l * (j + 1)) (t k) ≤ (XX ε).1 ∧
              (XX ε).2 ≤ 2 ^ i * hh (t' l) (n l * (j + 1)) (t' k)
          else
            2 ^ i * hh (t l) (n l * (j + 1)) (t k) ≤ (XX ε).1 ∧
              (XX ε).2 ≤ 2 ^ i * hh (t l) (n l * (j + 1)) (t' k)) ∧
          (∃ e < n k, ∃ d, Onto (s * n l) (XX ε) (sd (n k) (t k) (t' k) e d)) ∧
            Side c ((f c)^[i] '' Ob c l n t t' K x k j) ((f c)^[s * n l] ⁻¹' T) (XX ε).1
              (XX ε).2)
    {h' : ℝ} {Q : ℂ → ℂ}
    (C' : Dsk c D (fun z => pr (s * p) (r z)) (Ts c n l p pr s D K' r T) Q h')
    (hW :
      (f c)^[i] '' Ob c l n t t' K x k j ⊆
        Cmp c n l (i + 1) (s * n l) ∩ (f c)^[s * n l] ⁻¹' T)
    {g : Cv} (hg : InjOn g.γ (Ioo g.a g.b)) {u : ℝ} (hu : u ≤ g.b) {β : ℝ → ℂ}
    (βc : ContinuousOn β (Icc g.a u)) (βD : MapsTo β (Icc g.a u) D)
    (hβ : ∀ τ ∈ Ioo g.a u, r (β τ) = g.γ τ) {σ σ' : ℝ} (hσ : σ ∈ Icc g.a u)
    (hσ' : σ' ∈ Icc g.a u) (m1 : β σ ∈ Ts c n l p pr s D K' r T)
    (m2 : β σ' ∈ Ts c n l p pr s D K' r T) {j₁ j₂ : ℕ} (hj : j₁ ≤ j) (hj' : j + 1 ≤ j₂)
    (g1 : pr (s * p) (r (β σ)) ∈ closure (Gs c l n t t' x i j₁))
    (g2 : pr (s * p) (r (β σ')) ∉ Gs c l n t t' x i j₂) :
    (∃ τ ∈ Icc g.a u, pr (s * p) (r (β τ)) ∈ (f c)^[i] '' Ob c l n t t' K x k j) ∨
      ∃ κ : Cv, Part κ g ∧ κ.b ≤ u ∧ ∃ ε, Ar c p pr s r Q h' (XX ε) κ :=
  by
  have h1 := H.stage.one_le
  obtain ⟨z, hz, z', hz', la, lb, sep⟩ :=
    no_pass H.nst h1 H.chn hk H.i_lt (fun ε => (hX ε).1) fun ε => (hX ε).2.2
  choose w hw w' hw' lw lw' dj using fun ε => (hX ε).2.2.2.2
  have ea : z = w false := tendsto_nhds_unique la (lw false)
  have eb : z' = w true := tendsto_nhds_unique lb (lw true)
  subst ea eb
  have Lk : Lv c (n k) (t k) (t' k) (y k) (y' k) (K k) := H.nst.lv k (by omega) (by omega)
  have Wc :=
    (obst (nst_le H.nst (N := l + 2) (by omega) (by omega)) h1 H.chn i H.i_lt k hk j _
        rfl).1
  have Sd :
    Sds c ((f c)^[i] '' Ob c l n t t' K x k j) ((f c)^[s * n l] ⁻¹' T) (fun ε => (XX ε).1)
      (fun ε => (XX ε).2) w w' :=
    ⟨Wc.isClosed, fun ε => (hX ε).2.2.1, fun ε => (hX ε).2.2.2.1, hw, hw', lw, lw', fun ε =>
      by obtain ⟨e, he, d, ho⟩ := (hX ε).2.1; exact ends_ne Lk he ho (lw ε) (lw' ε), dj⟩
  exact
    to_ar H.lvs.mem C' hS.holo hS.imm hg hu βc βD hβ (img_ts H hS hW)
      (by rintro _ ⟨q, hq, rfl⟩; exact hq.2) Sd
      (fun D' d1 d2 d3 => sep D' d1 d2 j₁ hj j₂ hj' d3) hσ hσ' m1 m2 g1 g2

/-- the thin obstacles are over the level `l + 2` -/
lemma thin_lit {j : ℕ} (hj : j < s) :
    (f c)^[i] '' Ob c l n t t' K x (l + 2) j ⊆ (f c)^[s * n l] ⁻¹' Lit c (n (l + 2)) :=
  fun z hz =>
  by
  obtain ⟨-, w, hw, e⟩ := ob_pet H.nst H.stage.one_le H.chn H.i_lt (Or.inr rfl) hj hz
  rw [mem_preimage, e]
  exact
    Pt.bsh_lit (H.lvs.ch (l + 2) (by omega)) _
      (petal_bsh H.lvs H.nst (l := l + 2) (by omega) (by omega) (a :=
        i + (s - j - 1) * n l + 1) rfl (mem_image_of_mem _ hw))
end

/-- **E5.** -/
theorem case1 : Case1 b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i := by
  intro H s q hq hs h₃ P₃ D K' r E hS T₂ T₃ hT₂ hT₃ h₄ Q₄ h₅ Q₅ A₄ A₅ X₂ X₃ hX Pt hPt x' hx' c₁
      hc₁ g u v hlen G ⟨ζ, hζ, hζ'⟩
  have h1 := H.stage.one_le
  have hn := H.lvs.pos l
  have q2 : 2 ≤ q := by
    have h2 := q_mul H
    have h3 := H.lvs.mono (show l < l + 1 by omega)
    rw [← hq] at h2
    by_contra! h4
    have h5 : q * n l ≤ 1 * n l := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨pl, pl'⟩ := places q2
  rw [← hs] at pl pl'
  have qs : q ∣ s := hs ▸ dvd_s0 q
  have inj := leaf_inj H hx' hc₁ G
  have hub : u < g.b := G.lt.trans_le G.v_le
  obtain ⟨α, α1, αg, αU, αY, α0, αu, αe⟩ := first_part H hlen G hζ
  have d0 := case_d H.lvs H.nst h1 H.chn H.i_lt s (n (l - 1)) i α0
  rw [← hT₂] at αe d0
  have C₂ := dsk_ts H.lvs H.stage H.nst (bsh_base H) hS (T := T₂) (k := l + 1) (M := n (l - 1))
      (i₀ := i) ⟨.inl ⟨rfl, rfl⟩, rfl, hT₂⟩ A₄
  have C₃ := dsk_ts H.lvs H.stage H.nst (bsh_base H) hS (T := T₃) (k := l + 2) (M := n (l + 1))
      (i₀ := i + (q - 1) * n l) ⟨.inr ⟨rfl, rfl⟩, by
    obtain ⟨d, hd⟩ := H.lvs.dvd (Nat.sub_le l 1)
    rw [show i + (q - 1) * n l + 1 = i + 1 + n (l - 1) * ((q - 1) * d) by rw [hd]; ring,
        Nat.add_mul_mod_self_left], hT₃⟩ A₅
  obtain ⟨w₀, hw₀, e₀⟩ := hS.sur_k (l := α g.a) ⟨αY, d0.1⟩
  have ga : g.a ∈ Icc g.a u := ⟨le_rfl, G.le_u⟩
  have gu : u ∈ Icc g.a u := ⟨G.le_u, le_rfl⟩
  rcases lift_or hS G.le_u α1 hw₀ e₀.symm with ⟨β, βc, βD, βr, β0⟩ | ⟨τ₁, τ₂, a1, a2, a3, k, kc,
      km, k0, k1⟩
  swap
  · obtain ⟨κ', e1, e2⟩ := esc_nt hS g a1 a2 (a3.trans hub.le) kc (fun τ hτ => ⟨(km τ hτ).1,
      by rw [(km τ hτ).2, αg τ (a1.trans_lt hτ.1)]⟩) k0 k1
    exact ⟨_, part_part g a1 a2 (a3.trans hub.le), a3, .inl ⟨κ', e1, e2⟩⟩
  have hβ : ∀ τ ∈ Ioo g.a u, r (β τ) = g.γ τ := fun τ hτ => by rw [βr τ ⟨hτ.1.le, hτ.2.le⟩,
      αg τ hτ.1]
  have S₂ := nst_le H.nst (N := l + 2) (by omega) (by omega)
  by_contra hno
  -- the fat obstacles
  have W₂ : ∀ j < s, (f c)^[i] '' Ob c l n t t' K x (l + 1) j ⊆ Cmp c n l (i + 1) (s * n l)
      ∩ (f c)^[s * n l] ⁻¹' T₂ := fun j hj => by
    rw [hT₂]; exact case_a H.lvs H.nst h1 H.chn H.i_lt (Or.inl rfl) hj _ _
  have W₂' : ∀ j < s, ¬ q ∣ j → (f c)^[i] '' Ob c l n t t' K x (l + 1) j ⊆ Cmp c n l (i + 1)
      (s * n l) ∩ (f c)^[s * n l] ⁻¹' T₃ := fun j hj hd z hz => by
    refine ⟨(W₂ j hj hz).1, ?_⟩
    rw [hT₃]; exact case_b H.lvs H.nst h1 H.chn H.i_lt hq qs hj hd hz
  have W₃ : ∀ j < s, (f c)^[i] '' Ob c l n t t' K x (l + 2) j ⊆ Cmp c n l (i + 1) (s * n l)
      ∩ (f c)^[s * n l] ⁻¹' T₃ := fun j hj => by
    rw [hT₃]; exact case_a H.lvs H.nst h1 H.chn H.i_lt (Or.inr rfl) hj _ _
  have hit₂ : ∀ j ∈ ({q - 1, q + 1, 2 * q - 1, 2 * q + 1} : Set ℕ), ∃ τ ∈ Icc g.a u, pr (s * p)
      (r (β τ)) ∈ (f c)^[i] '' Ob c l n t t' K x (l + 1) j := fun j hj => by
    have hj' : 1 ≤ j ∧ j + 1 ≤ 2 * q + 2 := by rcases hj with rfl | rfl | rfl | rfl <;>
        constructor <;> omega
    refine (stp H hS (k := l + 1) (j := j) (.inl rfl) (XX := X₂ j) (fun ε => hX (l + 1)
        X₂ T₂ (.inl ⟨rfl, rfl, rfl⟩) j (pl j hj).1 ε fun h => by omega) C₂ (W₂ j (pl j hj).1)
        inj hub.le βc βD hβ ga gu
      (mem_ts H hS (βD ga) (by rw [βr _ ga]; exact d0)) (mem_ts H hS (βD gu) (by rw [βr _ gu]; exact
        αe)) hj'.1 hj'.2 (by rw [βr _ ga]; exact flower_clos H.nst h1 H.chn H.i_lt α0)
        (by rw [βr _ gu, αu]; exact hζ')).resolve_right ?_
    rintro ⟨κ, p1, p2, ε, A⟩
    exact hno ⟨κ, p1, p2, .inr (.inl ⟨j, hj, ε, A⟩)⟩
  -- the thin obstacles
  have hit₃ : ∀ j ∈ ({q, 2 * q} : Set ℕ), ∃ τ ∈ Icc g.a u, pr (s * p) (r (β τ)) ∈ (f c)^[i]
      '' Ob c l n t t' K x (l + 2) j := fun j hj => by
    have e1 : j - 1 ∈ ({q - 1, q + 1, 2 * q - 1, 2 * q + 1} : Set ℕ) := by rcases hj with rfl |
        rfl <;> simp
    have e2 : j + 1 ∈ ({q - 1, q + 1, 2 * q - 1, 2 * q + 1} : Set ℕ) := by rcases hj with rfl |
        rfl <;> simp
    have e3 : j - 1 + 1 = j := by rcases hj with rfl | rfl <;> omega
    obtain ⟨σ, s1, s2⟩ := hit₂ _ e1
    obtain ⟨σ', s1', s2'⟩ := hit₂ _ e2
    obtain ⟨-, -, -, -, -, -, -, o1, -⟩ := obst S₂ h1 H.chn i H.i_lt (l + 1) (Or.inl rfl) (j - 1)
        _ rfl
    obtain ⟨-, -, -, -, -, -, -, -, o2, -⟩ := obst S₂ h1 H.chn i H.i_lt (l + 1) (Or.inl rfl)
        (j + 1) _ rfl
    rw [e3] at o1
    refine (stp H hS (k := l + 2) (j := j) (.inr rfl) (XX := X₃ j) (fun ε => hX (l + 2)
        X₃ T₃ (.inr ⟨rfl, rfl, rfl⟩) j (pl' j hj).1 ε fun _ => (pl' j hj).2) C₃ (W₃ j (pl' j
        hj).1) inj hub.le βc βD hβ s1 s1'
      (mem_ts H hS (βD s1) (W₂' _ (pl _ e1).1 (pl _ e1).2 s2)) (mem_ts H hS (βD s1')
          (W₂' _ (pl _ e2).1 (pl _ e2).2 s2')) (le_refl j) (le_refl (j + 1)) (o1 s2)
          fun h => disjoint_left.1 o2 s2' h).resolve_right ?_
    rintro ⟨κ, p1, p2, ε, A⟩
    exact hno ⟨κ, p1, p2, .inr (.inr (.inl ⟨j, hj, ε, A⟩))⟩
  -- the islands
  have mq : q ∈ ({q, 2 * q} : Set ℕ) := .inl rfl
  have mq' : 2 * q ∈ ({q, 2 * q} : Set ℕ) := .inr rfl
  obtain ⟨τ, s1, s2⟩ := hit₃ q mq
  obtain ⟨τ', s1', s2'⟩ := hit₃ _ mq'
  have dis := isl_disj H.nst h1 H.chn (s := s) H.i_lt (show q + 1 < 2 * q by omega)
      (pl' _ mq').1 s2 s2'
  have inY : ∀ {j : ℕ}, j < s → ∀ {σ : ℝ}, σ ∈ Icc g.a u → pr (s * p) (r (β σ)) ∈ (f c)^[i]
      '' Ob c l n t t' K x (l + 2) j → α σ ∈ Y (s * p) := fun {j} hj {σ} hσ hm => by
    have h2 := hS.img ▸ mem_image_of_mem r (mem_ts H hS (βD hσ) (W₃ _ hj hm)).1
    rw [← βr σ hσ]; exact h2.1
  have lit₁ := thin_lit H (pl' _ mq).1 s2
  have lit₂ := thin_lit H (pl' _ mq').1 s2'
  have y₁ := inY (pl' _ mq).1 s1 s2
  have y₂ := inY (pl' _ mq').1 s1' s2'
  obtain ⟨cl₁, cl₂⟩ := comp_cl H.lvs H.stage (l + 1) (s * p) (s * n l) (pr (s * p) (r (β τ)))
  obtain ⟨κ, p1, p2, p3⟩ := isl_step (U := U (s * p)) (inter_subset_inter_right _ (preimage_mono
      (connectedComponentIn_subset _ _))) cl₁ cl₂ g hub.le α1 αU αg s1 s1' ⟨y₁, by
      rw [mem_preimage, ← βr τ s1]; exact mem_connectedComponentIn lit₁⟩ ⟨⟨y₂,
          by rw [mem_preimage, ← βr τ' s1']; exact lit₂⟩, fun h => by
      have h2 := h.2
      rw [mem_preimage, ← βr τ' s1'] at h2
      exact disjoint_left.1 dis h2 (mem_connectedComponentIn lit₂)⟩
  exact hno ⟨κ, p1, p2, .inr (.inr (.inr ⟨_, s2, p3⟩))⟩

end MLC.Wr5
