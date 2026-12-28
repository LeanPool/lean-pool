/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WuH
public import LeanPool.MandelbrotLocalConnectivity.WvV
public import LeanPool.MandelbrotLocalConnectivity.WzD
public import LeanPool.MandelbrotLocalConnectivity.WuG

/-!
# Waves, E6: the island of time 1 has no period 1, and the far side

* **`Stg.isl_ray`**: near its end, a ray that lands in the island `Il … i s` is the image under
  `pr (s p) ∘ Pt` of points close to the lower line.
* **`Stg.no_one`** (T3): two rays that land in the island and have one image under `f^{s n_l}`
  exclude the period 1 of `pr (s p) ∘ Pt`; **`Stg.no_one₁`**: so it does not have the period 1 at
  the time 1 (the two rays are `two_rays`). **`Stg.two_le`**: the hypothesis `2 ≤ k₁` of `index`,
  for every `Pl` of this map.
* `Stg.lifted_zero`: `P a.e` is the lift at the time 0.
* `far_conn`, **`Stg.far_out`**: the points of the strip that are close to the other end of the
  class are a connected set, and they are mapped into the region outside the two rays of the side
  `X₂` (`n0`, `n0W`, `n1`, `n1W` of `index`, `MLC/WzI.lean`).
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Wv
open MLC.CanonProof MLC.Funnel MLC.CoverFacts MLC.Surf MLC.Fl MLC.StarRot MLC.Prim MLC.Tw
  MLC.Btt MLC.Rg MLC.HC MLC.Wd MLC.PBw

section stage7
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ}
  {x : ℕ → ℂ} {J l p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ}
  {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {a : Arc P h}
  {W δ : ℝ} {Φ : ℂ → ℂ} {X : Set ℝ} {i : ℕ}

/-- the island of the plane is covered by the island of the tower -/
theorem Stg.il_isl (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    (s : ℕ) : Il c (n l) (n (l + 1)) (K l) i s ⊆ pr (s * p) '' Isl U C fs (s * p) a.e :=
  fun q hq => by
  have Z := H.stage
  have he := H.i_eq
  rw [Nat.mod_eq_of_lt (H.num a.e)] at he
  obtain ⟨_, _, _, V₁⟩ := Z.proj.cover (s * p)
  have hY : q ∈ Yk (f c)^[n (J - 1)] (Base c n J) 0 (s * p) :=
    yk_le (base_inv H.lvs J _) (s * p)
      (bsh_base H (petal_bsh H.lvs H.nst Z.one_le (by omega) rfl hq.1))
  obtain ⟨w, hw, rfl⟩ := V₁.img.symm ▸ hY
  have hU := V₁.sub hw
  refine ⟨w, ?_, rfl⟩
  rw [Fl.isl_eq' Z.tower Z.little (by simp)]
  refine
    ⟨by rw [Z.li, kn_img H.cx.L (H.num a.e) H.i_lt he]; exact ⟨hw, hq.1⟩, (H.fl ?_).2 ?_⟩
  · have h1 := Z.tower.ft_maps 0 (s * p) (x := w) (by rwa [zero_add]); exact h1
  · rw [← H.turn s hU]; exact hq.2

/-- **near its end, a ray of the island is the image of points close to the lower line** -/
theorem Stg.isl_ray (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    {s : ℕ} {Pt : ℂ → ℂ} (HP : Lifted U C L fs (s * p) a Pt) {α : ℝ} {q : ℂ}
    (hq : q ∈ Il c (n l) (n (l + 1)) (K l) i s) (lq : Ld (Rb c) α q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∃ z ∈ S (h a.e), z.im < ε ∧ pr (s * p) (Pt z) = Rb c α u :=
  by
  have Z := H.stage
  have D := dynM H.lvs.mem
  have A := Sd.ac_of (Z.tower.holes 0) H.cov a.e
  obtain ⟨_, _, _, V₁⟩ := Z.proj.cover (s * p)
  obtain ⟨w, hw, rfl⟩ := H.il_isl s hq
  obtain ⟨O, o1, o2, o3⟩ :=
    Fl.isl_onto Z.tower Z.little (t := s * p) (by simp) A HP.hol.continuousOn
      (fun z hz => (HP.maps hz).1) HP.comp HP.low hε
  have hU := Fl.isl_sub Z.tower Z.little _ _ hw
  have h1 : pr (s * p) '' (O ∩ U (s * p)) ∈ 𝓝 (pr (s * p) w) :=
    by
    rw [←
      ((V₁.holo.analyticAt ((Z.tower.opn _).mem_nhds hU)).hasStrictDerivAt).map_nhds_eq
        (V₁.imm _ hU)]
    exact image_mem_map (inter_mem (o1.mem_nhds (o2 hw)) ((Z.tower.opn _).mem_nhds hU))
  filter_upwards [lq.eventually h1, self_mem_nhdsWithin] with u ⟨v, hv, e⟩ hu
  have hu : 0 < u := hu
  obtain ⟨z, z1, z2, z3⟩ :=
    o3 v hv.1 fun h2 =>
      by
      have h3 :=
        (H.cx.isl_conn (Nat.mul_div_cancel' (H.nst.dvd l (by omega))).symm H.i_lt s)
      obtain ⟨k, hk, hk'⟩ := (H.isl_il s (mem_image_of_mem _ h2)).1
      have h4 := D.gK _ (hk' ▸ D.mem_iter (H.cx.L.I.sub hk) i)
      rw [e, D.gr _ _ hu] at h4
      exact hu.ne' h4
  exact ⟨z, z1, z2, by rw [z3, e]⟩

/-- **T3** -/
theorem Stg.no_one (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    {s : ℕ} {Pt : ℂ → ℂ} (HP : Lifted U C L fs (s * p) a Pt) {α₀ α₁ : ℝ} {p₀ p₁ : ℂ}
    (h0 : p₀ ∈ Il c (n l) (n (l + 1)) (K l) i s)
    (h1 : p₁ ∈ Il c (n l) (n (l + 1)) (K l) i s) (l0 : Ld (Rb c) α₀ p₀)
    (l1 : Ld (Rb c) α₁ p₁) (hne : ∀ k : ℤ, α₁ ≠ α₀ + k)
    (he : ∃ k : ℤ, 2 ^ (s * n l) * α₁ = 2 ^ (s * n l) * α₀ + k) :
    ¬∀ z ∈ S (h a.e), pr (s * p) (Pt (z + 1)) = pr (s * p) (Pt z) := fun hper =>
  by
  have hc := H.lvs.mem
  have D := dynM hc
  obtain ⟨_, _, _, V₀⟩ := H.stage.proj.cover 0
  have A := Sd.ac_of (H.stage.tower.holes 0) H.cov a.e
  obtain ⟨O, o1, o2, -, o4⟩ := V₀.near
  obtain ⟨ε, e1, e2⟩ := A.low O o1 fun w hw => o2 (by rw [H.stage.fl] at hw; exact hw.1)
  obtain ⟨ε', e3, e4⟩ := A.inj
  obtain ⟨k, hk⟩ := he
  obtain ⟨u, ⟨z₀, a1, a2, a3⟩, ⟨z₁, b1, b2, b3⟩, hu⟩ :=
    ((H.isl_ray HP h0 l0 (lt_min e1 e3)).and
        ((H.isl_ray HP h1 l1 (lt_min e1 e3)).and self_mem_nhdsWithin)).exists
  have hu : 0 < u := hu
  have key : P a.e z₀ = P a.e z₁ :=
    o4 (e2 _ a1 (a2.trans_le (min_le_left _ _))) (e2 _ b1 (b2.trans_le (min_le_left _ _)))
      (by
        rw [← H.pt_eq HP a1, ← H.pt_eq HP b1, a3, b3, D.step_iter _ _ _ hu,
          D.step_iter _ _ _ hu, hk];
        exact (D.inj _ _ _ _ (by positivity) (by positivity)).2 ⟨rfl, k, rfl⟩)
  obtain ⟨m, rfl⟩ :=
    e4 _ a1 _ b1 (a2.trans_le (min_le_right _ _)) (b2.trans_le (min_le_right _ _)) key
  rw [Pw.per_int (f := fun z => pr (s * p) (Pt z)) hper m _ a1] at b3
  obtain ⟨-, j, hj⟩ := (Btt.Rb_inj hc hu hu).1 (a3.symm.trans b3)
  exact hne j hj

/-- **T3 at the time 1** -/
theorem Stg.no_one₁ (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    {Pt : ℂ → ℂ} (HP : Lifted U C L fs (1 * p) a Pt) :
    ¬∀ z ∈ S (h a.e), pr (1 * p) (Pt (z + 1)) = pr (1 * p) (Pt z) :=
  by
  obtain ⟨α₀, α₁, p₀, p₁, h0, h1, l0, l1, h2, h3⟩ :=
    two_rays H.nst H.stage.one_le H.chn H.i_lt
  exact H.no_one HP h0 h1 l0 l1 h2 h3

/-! ## The other end of the class -/

/-- the time 0 -/
lemma Stg.lifted_zero
    (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i) :
    Lifted U C L fs (0 * p) a (P a.e) :=
  by
  have Z := H.stage
  have A := fun i => Sd.ac_of (Z.tower.holes 0) H.cov i
  rw [zero_mul]
  exact
    lifted_mk Z.tower Z.little (by simp) A H.wave.ne (A a.e).diff
      (fun z hz => ((A a.e).maps hz).1) (fun z _ => rfl) H.wave.near.near

omit [NeZero p] in
/-- the points that are close to the other end of the class are a connected set -/
lemma far_conn (a : Arc P h) (ε : ℝ) :
    IsPreconnected {z | z ∈ S (h a.e) ∧ (a.T z).im < ε} :=
  by
  have e : {z | z ∈ S (h a.e) ∧ (a.T z).im < ε} = a.T' '' (S (h a.f) ∩ {w | w.im < ε}) :=
    by
    ext z; constructor
    · exact fun hz => ⟨a.T z, ⟨a.L.m hz.1, hz.2⟩, a.L.l z hz.1⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨a.L.m' hw.1, by rw [a.L.r w hw.1]; exact hw.2⟩
  rw [e]
  exact
    ((convex_S _).inter (convex_halfSpace_im_lt ε)).isPreconnected.image _
      (a.L.d'.continuousOn.mono inter_subset_left)

/-- the outer side of the two rays at `x 1` is in the region outside the side `X₂` -/
theorem Stg.ws_out (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    {X₂ : ℝ × ℝ} (h1 : 2 ^ i * hh (t l) (n l) (t (l + 1)) ≤ X₂.1)
    (h2 : X₂.2 ≤ 2 ^ i * hh (t l) (n l) (t' (l + 1))) {z z' : ℂ}
    (R : Rg2 c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z z' X₂.1 X₂.2) :
    Ws c l n t t' x i 1 ⊆
      Rgn c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z' z (X₂.2 - 1) X₂.1 :=
  fun w hw => by
  have h3 := connectedComponentIn_subset _ _ hw
  have h4 : w ∉ ry (Rb c) ((f c)^[i] (x 1)) (e1 l n t t' i 1) := fun h =>
    h3
      (by
        rcases h with h | ⟨u, hu, e⟩
        · exact .inl (.inl h)
        · exact
            .inr
              (.inr
                ⟨u, hu,
                  e ▸
                    ((dynM H.lvs.mem).inj _ _ _ _ hu hu).2 ⟨rfl, -1, by push_cast; ring⟩⟩))
  exact
    outside H.nst H.stage.one_le H.chn H.i_lt h1 h2 R (H.no_gs 1 (.inl hw))
      (fun e => h4 (.inl e)) (.inr h4)

/--
**the other end of the class is mapped into the region outside the side `X₂`**, at all times
-/
theorem Stg.far_out (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    {X₂ : ℝ × ℝ} (h1 : 2 ^ i * hh (t l) (n l) (t (l + 1)) ≤ X₂.1)
    (h2 : X₂.2 ≤ 2 ^ i * hh (t l) (n l) (t' (l + 1))) {z z' : ℂ}
    (R : Rg2 c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z z' X₂.1 X₂.2) {s : ℕ}
    {Pt : ℂ → ℂ} (HP : Lifted U C L fs (s * p) a Pt) :
    ∃ ε₀ > 0,
      ∀ ε ≤ ε₀,
        MapsTo (fun w => pr (s * p) (Pt w)) {w | w ∈ S (h a.e) ∧ (a.T w).im < ε}
          (Rgn c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z' z (X₂.2 - 1) X₂.1) :=
  by
  have Z := H.stage
  obtain ⟨_, _, _, V₁⟩ := Z.proj.cover (s * p)
  obtain ⟨i', i1, i2, i3⟩ := H.nb
  obtain ⟨ε, e1, e2⟩ :=
    HP.far (U (s * p) ∩ pr (s * p) ⁻¹' Ws c l n t t' x i 1)
      (V₁.holo.continuousOn.isOpen_inter_preimage (Z.tower.opn _) (H.op_ws 1)) fun w hw =>
      ⟨Fl.isl_sub Z.tower Z.little _ _ hw, i3 1 (H.isl_pet s i1 i2 (mem_image_of_mem _ hw))⟩
  exact ⟨ε, e1, fun ε' he w hw => H.ws_out h1 h2 R (e2 w hw.1 (hw.2.trans_le he)).2⟩

/-- **`n0`, `n0W`, `n1`, `n1W` of `index`**: one bound for the times 0 and 1 -/
theorem Stg.far_both (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    {X₂ : ℝ × ℝ} (h1 : 2 ^ i * hh (t l) (n l) (t (l + 1)) ≤ X₂.1)
    (h2 : X₂.2 ≤ 2 ^ i * hh (t l) (n l) (t' (l + 1))) {z z' : ℂ}
    (R : Rg2 c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z z' X₂.1 X₂.2) {Pt : ℂ → ℂ}
    (HP : Lifted U C L fs (1 * p) a Pt) :
    ∃ ε₀ > 0,
      ∀ ε ≤ ε₀,
        IsPreconnected {w | w ∈ S (h a.e) ∧ (a.T w).im < ε} ∧
          MapsTo (fun w => pr 0 (P a.e w)) {w | w ∈ S (h a.e) ∧ (a.T w).im < ε}
              (Rgn c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z' z (X₂.2 - 1) X₂.1) ∧
            MapsTo (fun w => pr (1 * p) (Pt w)) {w | w ∈ S (h a.e) ∧ (a.T w).im < ε}
              (Rgn c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z' z (X₂.2 - 1) X₂.1) :=
  by
  obtain ⟨ε, e1, e2⟩ := H.far_out h1 h2 R H.lifted_zero
  obtain ⟨ε', e1', e2'⟩ := H.far_out h1 h2 R HP
  refine
    ⟨min ε ε', lt_min e1 e1', fun η hη =>
      ⟨far_conn a η, ?_, e2' η (hη.trans (min_le_right _ _))⟩⟩
  simpa only [zero_mul] using e2 η (hη.trans (min_le_left _ _))
end stage7
end MLC.Wv
