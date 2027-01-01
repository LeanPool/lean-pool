/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlR
public import LeanPool.MandelbrotLocalConnectivity.TnJA
public import LeanPool.MandelbrotLocalConnectivity.FlP

/-!
# The conjugacy for the marking, for every `Stage`

`notes-review/Bounds-blueprint.md`, package A6e, part 2. `S : Wd.Stage c n J l p U C L Y pr fs is`
is a tower over the base `J`, `P = n (J - 1)`, and `d` is the parameter of the renormalization of
period `P` of `f_c` (`lvs_shift`; for `J = 0` and `J = 1` it is `c`).

* `towerX_of`: the facts `TowerX` hold for every tower with `Proj` over a bush (not only for the
  one of `tower_exists`); `stage_towerX`: so for every `Stage`.
* `y1_sub`: `Y_1 ⊆ Kn c P`, so the conjugacy `ψ` of `Conj` is defined near `Y_1`.
* `Down`: **what the marking (T14) takes from the tower**, at the level `0`: a topological
  embedding `Θ₀ = ψ ∘ pr 0` of a neighborhood `V` of `Q = is 0 '' Y 1`, with `Θ₀ ∘ fs 0 = f_d ∘ Θ₀
  ∘ is 0` near `Y 1`, that maps the flowers and the little sets onto those of `d`.
* `stage_down`: **it exists for every `Stage`**.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function

noncomputable section
namespace MLC.Fl
open MLC.HC MLC.Lit MLC.FinOrb MLC.Rg MLC.Wd MLC.Tw
open MLC.Tun (Kn)
open MLC.Prim (fill)
open MLC.Delay (Om)

/-! ## 1. `TowerX` for an arbitrary tower -/

theorem towerX_of {F : ℂ → ℂ} {V 𝔅 : Set ℂ} {b₀ c₀ : ℂ} (B : Bush F V 𝔅 b₀ c₀) {p : ℕ}
    [NeZero p] {C : ZMod p → Set ℂ} {U Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ}
    (T : Tower p U (fun k i => Y k ∩ pr k ⁻¹' C i) fs is) (Q : Proj F V 𝔅 b₀ U Y pr fs is)
    (hC : ∀ i, C i ⊆ Yk F 𝔅 b₀ 0) (h0 : c₀ ∈ C 0) : TowerX F V 𝔅 b₀ c₀ p C U Y pr fs is :=
  by
  choose h P E hf using Q.cover
  have hUo : ∀ k, IsOpen (U k) := fun k => (hf k).d_open
  have hYU : ∀ k, Y k ⊆ U k := fun k => (hf k).sub
  have hpY : ∀ k, ∀ x ∈ Y k, pr k x ∈ Yk F 𝔅 b₀ k := fun k x hx =>
    (hf k).img ▸ mem_image_of_mem _ hx
  have hfY : ∀ k, ∀ x ∈ U (k + 1), pr (k + 1) x ∈ Yk F 𝔅 b₀ (k + 1) → fs k x ∈ Y k :=
    fun k x hx hx' =>
    (hf k).mem_k (T.f_maps k hx)
      (by rw [Q.pf k x hx]; exact Bush.y_sub k (B.img k ▸ mem_image_of_mem F hx'))
  refine
    { tower := T, proj := Q, bdd := fun k => (hf k).bdd, crit := fun k => ?_, y_sub := hYU,
      y_cpt := fun k => (hf k).cpt, y_conn := fun k => (hf k).conn,
      y_full := fun k => (hf k).full
      c_img := fun k i => ?_, f_img := fun k => ?_, i_img := fun k y hy => ?_,
      i_near := fun k => ?_ }
  · obtain ⟨x, hx, e⟩ := (hf (k + 1)).sur_k (B.y_le (k + 1) B.c_mem)
    have hxU := hYU _ hx
    obtain ⟨N, -, -, -, n4⟩ := B.deg k
    have h1 : deriv F c₀ = 0 := (n4 ▸ mem_singleton c₀ : c₀ ∈ {z ∈ N | deriv F z = 0}).2
    refine ⟨x, ⟨hx, by rw [mem_preimage, e]; exact h0⟩, e, ?_⟩
    have h2 : (fun z => pr k (fs k z)) =ᶠ[𝓝 x] fun z => F (pr (k + 1) z) := by
      filter_upwards [(hUo _).mem_nhds hxU] with z hz using Q.pf k z hz
    have d1 := ((T.f_holo k).differentiableAt ((hUo _).mem_nhds hxU)).hasDerivAt
    have d2 := ((hf k).holo.differentiableAt ((hUo _).mem_nhds (T.f_maps k hxU))).hasDerivAt
    have d3 := ((hf (k + 1)).holo.differentiableAt ((hUo _).mem_nhds hxU)).hasDerivAt
    have d4 := (B.entire (pr (k + 1) x)).hasDerivAt
    have e1 : deriv (fun z => pr k (fs k z)) x = _ := (d2.comp x d1).deriv
    have e2 : deriv (fun z => F (pr (k + 1) z)) x = _ := (d4.comp x d3).deriv
    have h3 := h2.deriv_eq
    rw [e1, e2, e, h1, zero_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_left ((hf k).imm _ (T.f_maps k hxU))
  · refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) fun u hu => ?_
    obtain ⟨x, hx, rfl⟩ := (hf k).sur_k (B.y_le k (hC i hu))
    exact ⟨x, ⟨hx, hu⟩, rfl⟩
  · refine
      Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hfY k x (hYU _ hx) (hpY _ x hx))
        fun y hy => ?_
    obtain ⟨u, hu, e⟩ : pr k y ∈ F '' Yk F 𝔅 b₀ (k + 1) := B.img k ▸ hpY k y hy
    obtain ⟨x, hx, rfl⟩ := (hf (k + 1)).sur_k hu
    exact ⟨x, hx, (hf k).inj_k (hfY k x (hYU _ hx) hu) hy (by rw [Q.pf k x (hYU _ hx), e])⟩
  · obtain ⟨x, hx, e⟩ := (hf (k + 1)).sur_k (B.y_mono k (hpY k y hy))
    exact
      ⟨x, hx,
        (hf k).inj_k
          ((hf k).mem_k ((T.i_imm k).maps (hYU _ hx))
            (by rw [Q.pi k x (hYU _ hx), e]; exact Bush.y_sub k (hpY k y hy)))
          hy (by rw [Q.pi k x (hYU _ hx), e])⟩
  · obtain ⟨O, o1, o2, o3, o4⟩ := (hf (k + 1)).near
    exact
      ⟨O, o1, o2, o3, fun x hx y hy e =>
        o4 hx hy (by rw [← Q.pi k x (o3 hx), ← Q.pi k y (o3 hy), e])⟩

/-! ## 2. The base of a stage -/

section
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (H : Lvs b c n t t' ρ y)
  {J l p : ℕ} [NeZero p]
include H

lemma kn_one : Kn c 1 = {z | Gr c z = 0} :=
  by
  have h1 : QL (f c)^[1] (ball 0 8) (ball c 64) :=
    by rw [iterate_one]; exact PrimCopy.f_ql (PrimCopy.norm_two H.mem)
  have h2 : Kf (f c)^[1] (ball 0 8) = fill c := by
    rw [iterate_one]
    exact PrimCopy.f_Kf (PrimCopy.norm_two H.mem)
  rw [Tn.kn_of one_pos h1 (by rw [h2]; exact H.mem) (by rw [h2]; exact Lg.fj_conn H.mem),
    h2, Tn.fill_eq]

/--
the base of a stage is a bush, in the little filled Julia set of the outer level, and contains the
petals of the inner levels
-/
theorem base_facts (hl : J ≤ l) (hp : p * n (J - 1) = n l) {d : ℂ} {n' : ℕ → ℕ} {N : Set ℂ}
    {ψ : ℂ → ℂ} (X : Conj c (n (J - 1)) d n' N ψ)
    (hn : ∀ k, n (J - 1) * n' k = n (J - 1 + k)) :
    Bush (f c)^[n (J - 1)] (Om c 0) (Base c n J) 0 0 ∧
      Yk (f c)^[n (J - 1)] (Base c n J) 0 0 ⊆ Kn c (n (J - 1)) ∧
        (∀ i : ZMod p,
            Bsh c (n l) (n (l + 1)) (n (J - 1) * i.val) ⊆
              Yk (f c)^[n (J - 1)] (Base c n J) 0 0) ∧
          ∀ i : ZMod p,
            (f c)^[n (J - 1) * i.val] '' Kn c (n l) ⊆
              Yk (f c)^[n (J - 1)] (Base c n J) 0 0 :=
  by
  -- all images of the inner petals are in the outer little set
  have hin : ∀ k, J - 1 ≤ k → ∀ a, (f c)^[n (J - 1) * a] '' Kn c (n k) ⊆ Kn c (n (J - 1)) :=
    fun k hk a => by
    rintro _ ⟨u, hu, rfl⟩
    rw [show n k = n (J - 1) * n' (k - (J - 1)) by rw [hn]; congr 1; omega] at hu
    exact (X.iter (X.lvl_sub _ hu) a).1
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · have h0 := Btt.Gr_M H.mem
    have e : n (0 - 1) = 1 := H.zero
    have hB : Base c n 0 = {z | Gr c z = 0} := by rw [Base, ite_eq_left rfl]
    rw [hB]
    have hY : Yk (f c)^[n (0 - 1)] {z | Gr c z = 0} 0 0 = {z | Gr c z = 0} := by
      rw [e, iterate_one]; exact Yk_poly h0 0
    have hk : Kn c (n (0 - 1)) = {z | Gr c z = 0} := by rw [e]; exact kn_one H
    rw [hY, hk]
    rw [hk] at hin
    refine
      ⟨by rw [e, iterate_one]; exact bush_poly h0, Subset.rfl, fun i u hu => ?_, fun i =>
        hin l (by omega) _⟩
    obtain ⟨a, -, hu⟩ := mem_bsh.1 hu
    exact hin (l + 1) (by omega) a (by rwa [e, one_mul])
  · have hB : Base c n J = PBw.Lit c (n J) := by rw [Base, ite_eq_right (by omega)]
    have C := H.ch (l + 1) (by omega)
    have CJ := H.ch J hJ
    rw [hB]
    refine
      ⟨bush_chain CJ, ?_, fun i => (flowers_chain C hJ (by omega) hp).sub i, fun i =>
        (petals_bush C hJ (by omega) hp).sub' i⟩
    rw [yk_chain CJ]
    intro z hz
    obtain ⟨a, ⟨-, h2⟩, hz⟩ := mem_bsh.1 hz
    obtain ⟨a', rfl⟩ : n (J - 1) ∣ a := Nat.dvd_of_mod_eq_zero (by rw [h2, Nat.zero_mod])
    exact hin J (by omega) a' hz

omit H in
/-- `Y_1` is in the little filled Julia set of the outer level -/
lemma y1_sub {P : ℕ} {𝔅 : Set ℂ} {d : ℂ} {n' : ℕ → ℕ} {N : Set ℂ} {ψ : ℂ → ℂ}
    (B : Bush (f c)^[P] (Om c 0) 𝔅 0 0) (X : Conj c P d n' N ψ)
    (h0 : Yk (f c)^[P] 𝔅 0 0 ⊆ Kn c P) : Yk (f c)^[P] 𝔅 0 1 ⊆ Kn c P :=
  by
  obtain ⟨U, V, hQ, hK⟩ := X.ql
  have hc : IsClosed (Kn c P) := by rw [← hK]; exact hQ.isCompact_Kf.isClosed
  have hUo : IsOpen U := (topQL hQ).1
  have hsub : Kn c P ⊆ U := by rw [← hK]; exact Kf_subset
  have key : ∀ z ∈ Yk (f c)^[P] 𝔅 0 1, z ∈ U → z ∈ Kn c P := fun z hz hzU =>
    by
    have h2 : (f c)^[P] z ∈ Kn c P := h0 (B.img 0 ▸ mem_image_of_mem _ hz)
    rw [← hK] at h2 ⊢
    intro k
    rcases k with _ | k
    · exact hzU
    · rw [iterate_succ_apply]; exact h2 k
  intro z hz
  by_contra hcon
  obtain ⟨w, -, hw, hw'⟩ :=
    isPreconnected_closed_iff.1 (B.y_conn 1).isPreconnected (Kn c P) Uᶜ hc
      hUo.isClosed_compl
      (fun w hw => by
        by_cases h : w ∈ U
        · exact .inl (key w hw h)
        · exact .inr h)
      ⟨0, B.y_mem 1, h0 (B.y_mem 0)⟩ ⟨z, hz, fun h => hcon (key z hz h)⟩
  exact hw' (hsub hw)

/-- **every `Stage` has the facts of `TowerX`** -/
theorem stage_towerX {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ} {Y : ℕ → Set ℂ}
    {pr fs is : ℕ → ℂ → ℂ} (S : Stage c n J l p U C L Y pr fs is) :
    TowerX (f c)^[n (J - 1)] (Om c 0) (Base c n J) 0 0 p
      (fun i => Bsh c (n l) (n (l + 1)) (n (J - 1) * i.val)) U Y pr fs is :=
  by
  obtain ⟨d, n', s, s', σ, v, H', hn, hd⟩ := lvs_shift H (J - 1)
  obtain ⟨N, ψ, X⟩ := lvs_conj H (J - 1) hd H'
  obtain ⟨B, -, h2, -⟩ := base_facts H S.le S.per X hn
  have hT := S.tower
  rw [show C = fun k i => Y k ∩ pr k ⁻¹' Bsh c (n l) (n (l + 1)) (n (J - 1) * i.val) from
      funext₂ S.fl] at hT
  exact towerX_of B hT S.proj h2 ((bsh_zero (H.ch (l + 1) (by omega)) _).2 (by simp))
end

/-! ## 3. The conjugacy -/

/--
**What the marking takes from a tower.** `d` = the renormalized parameter; `p` flowers with the
petals `Kn d m`.
-/
structure Down (d : ℂ) (p m : ℕ) (U : ℕ → Set ℂ) (C L : ℕ → ZMod p → Set ℂ) (Y : ℕ → Set ℂ)
    (fs is : ℕ → ℂ → ℂ) (V : Set ℂ) (Θ₀ : ℂ → ℂ) : Prop where
  opV : IsOpen V
  sub : is 0 '' Y 1 ⊆ V
  subU : V ⊆ U 0
  cont : ContinuousOn Θ₀ V
  inj : InjOn Θ₀ V
  opn : ∀ O ⊆ V, IsOpen O → IsOpen (Θ₀ '' O)
  fill : Θ₀ '' (is 0 '' Y 1) ⊆ fill d
  flower : ∀ i : ZMod p, Θ₀ '' C 0 i = Bsh d p m i.val
  petal : ∀ i : ZMod p, Θ₀ '' L 0 i = {z | Gr d z = 0} ∩ (f d)^[i.val] '' Kn d p
  semi :
    ∃ O,
      IsOpen O ∧
        Y 1 ⊆ O ∧
          O ⊆ U 1 ∧ ∀ z ∈ O, is 0 z ∈ V ∧ fs 0 z ∈ V ∧ Θ₀ (fs 0 z) = f d (Θ₀ (is 0 z))
  crit : ∃ x ∈ C 1 0, deriv (fs 0) x = 0 ∧ Θ₀ (is 0 x) = 0
  full : IsPreconnected (is 0 '' Y 1)ᶜ

/--
**A6e, part 2.** For every `Stage`: the levels of the renormalized parameter `d`, and the
conjugacy at the level `0` of the tower. `p` is the period of level `l - (J - 1)` of `d`.
-/
theorem stage_down {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}
    (H : Lvs b c n t t' ρ y) {J l p : ℕ} [NeZero p] {U : ℕ → Set ℂ}
    {C L : ℕ → ZMod p → Set ℂ} {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ}
    (S : Stage c n J l p U C L Y pr fs is) :
    ∃ (d : ℂ) (n' : ℕ → ℕ) (s s' : ℕ → ℝ) (σ v : ℕ → ℂ) (V : Set ℂ) (Θ₀ : ℂ → ℂ),
      Lvs b d n' s s' σ v ∧
        (∀ k, n (J - 1) * n' k = n (J - 1 + k)) ∧
          p = n' (l - (J - 1)) ∧ Down d p (n' (l - (J - 1) + 1)) U C L Y fs is V Θ₀ :=
  by
  obtain ⟨⟨d, hdM⟩, n', s, s', σ, v, H', hn, hd⟩ := lvs_shift H (J - 1)
  obtain ⟨N, ψ, X⟩ := lvs_conj H (J - 1) hd H'
  obtain ⟨B, b1', -, b3⟩ := base_facts H S.le S.per X hn
  have T := stage_towerX H S
  have hY1 := y1_sub B X b1'
  have hle := S.le
  have hP : 0 < n (J - 1) := H.pos _
  have e1 : n (J - 1) * n' (l - (J - 1)) = n l := by rw [hn]; congr 1; omega
  have e2 : n (J - 1) * n' (l - (J - 1) + 1) = n (l + 1) := by rw [hn]; congr 1; omega
  have hp' : p = n' (l - (J - 1)) :=
    Nat.eq_of_mul_eq_mul_left hP (by rw [e1, ← S.per, mul_comm])
  obtain ⟨h₀, P₀, E₀, F₀⟩ := S.proj.cover 0
  obtain ⟨h₁, P₁, E₁, F₁⟩ := S.proj.cover 1
  obtain ⟨O₁, a1, a2, a3, a4⟩ := T.i_near 0
  obtain ⟨O₂, b1, b2, b3', b4⟩ := F₁.near
  have hpi : ∀ z ∈ U 1, pr 0 (is 0 z) = pr 1 z := S.proj.pi 0
  have hpf : ∀ z ∈ U 1, pr 0 (fs 0 z) = (f c)^[n (J - 1)] (pr 1 z) := S.proj.pf 0
  have hK : ∀ z ∈ Y 1, pr 1 z ∈ Kn c (n (J - 1)) := fun z hz =>
    hY1
      (F₁.img ▸ mem_image_of_mem _ hz)
        -- the domain: the image of a neighborhood of `Y 1`
  set A := O₁ ∩ O₂ ∩ pr 1 ⁻¹' N with hA
  have hAo : IsOpen A :=
    (F₁.holo.continuousOn.mono (inter_subset_right.trans b3')).isOpen_inter_preimage
      (a1.inter b1) X.opN
  have hAU : A ⊆ U 1 := fun z hz => b3' hz.1.2
  have hYA : Y 1 ⊆ A := fun z hz => ⟨⟨a2 hz, b2 hz⟩, X.sub (hK z hz)⟩
  set V := is 0 '' A with hV
  have I := S.tower.i_imm 0
  have hVo : IsOpen V :=
    Short.isOpen_image hAo (I.holo.mono hAU) (a4.mono fun z hz => hz.1.1)
  have hVU : V ⊆ U 0 := by rintro _ ⟨z, hz, rfl⟩; exact I.maps (hAU hz)
  have hVN : MapsTo (pr 0) V N := by rintro _ ⟨z, hz, rfl⟩; rw [hpi z (hAU hz)]; exact hz.2
  have hpV : InjOn (pr 0) V :=
    by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    rw [hpi z (hAU hz), hpi w (hAU hw)] at e
    rw [b4 hz.1.2 hw.1.2 e]
  have hYV : Y 0 ⊆ V := (T.i_img 0).trans (image_mono hYA)
  refine
    ⟨d, n', s, s', σ, v, V, fun z => ψ (pr 0 z), H', hn, hp',
      { opV := hVo, sub := image_mono hYA, subU := hVU,
        cont := X.cont.comp (F₀.holo.continuousOn.mono hVU) hVN,
        inj := fun z hz w hw e => hpV hz hw (X.inj (hVN hz) (hVN hw) e)
        opn := fun O hO ho => ?_, fill := ?_, flower := fun i => ?_, petal := fun i => ?_,
        semi := ?_, crit := ?_,
        full :=
          Tn.borsuk _ _ (T.y_cpt 1) (T.y_full 1) (I.holo.continuousOn.mono (T.y_sub 1))
            (a4.mono a2) }⟩
  · rw [← image_image ψ (pr 0)]
    exact
      X.opn _ (by rintro _ ⟨z, hz, rfl⟩; exact hVN (hO hz))
        (Short.isOpen_image ho (F₀.holo.mono (hO.trans hVU)) (hpV.mono hO))
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    simp only; rw [hpi z (T.y_sub 1 hz), ← X.img]; exact mem_image_of_mem ψ (hK z hz)
  · rw [← image_image ψ (pr 0), S.fl 0 i, T.c_img 0 i, ← S.per, ← e2, mul_comm p]
    exact X.flower hP _ rfl _
  · have h1 :
      pr 0 '' (Y 0 ∩ pr 0 ⁻¹' ((f c)^[n (J - 1) * i.val] '' Kn c (n l))) =
        (f c)^[n (J - 1) * i.val] '' Kn c (n l) :=
      by
      refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) fun u hu => ?_
      obtain ⟨x, hx, rfl⟩ := F₀.sur_k (b3 i hu)
      exact ⟨x, ⟨hx, hu⟩, rfl⟩
    have h2 : ψ '' ((f c)^[n (J - 1) * i.val] '' Kn c (n l)) = (f d)^[i.val] '' Kn d p := by
      rw [← e1, X.petal, ← hp']
    rw [← image_image ψ (pr 0), S.li 0 i, h1, h2, eq_comm, inter_eq_right, ← h2, ←
      Tn.fill_eq, ← X.img]
    exact image_mono ((b3 i).trans b1')
  · have hfc : ContinuousOn (fs 0) A := (S.tower.f_holo 0).continuousOn.mono hAU
    refine
      ⟨A ∩ fs 0 ⁻¹' V, hfc.isOpen_inter_preimage hAo hVo, fun z hz =>
        ⟨hYA hz, hYV (T.f_img 0 ▸ mem_image_of_mem _ hz)⟩, fun z hz => hAU hz.1, fun z hz =>
        ⟨mem_image_of_mem _ hz.1, hz.2, ?_⟩⟩
    have h1 := hVN hz.2
    rw [hpf z (hAU hz.1)] at h1 ⊢
    rw [hpi z (hAU hz.1)]
    exact X.conj _ hz.1.2 h1
  · obtain ⟨x, hx, h1, h2⟩ := T.crit 0
    refine ⟨x, by rw [S.fl]; exact hx, h2, ?_⟩
    rw [hpi x (T.y_sub 1 hx.1), h1, X.zero]

end MLC.Fl
