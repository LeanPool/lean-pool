/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WyK
public import LeanPool.MandelbrotLocalConnectivity.WzC
public import LeanPool.MandelbrotLocalConnectivity.WyJ

/-!
# The Wave Lemma, part L: the data in the bounded tower

* `yk0`: `Y_0` is the bush `a`.
* `hcv_low`: the critical values of `𝐟^t` lie in the copy of a tree.
* `low_data`: **the big preimage, the small copy, their covers, and the map `χ`**, for a tree `T`
  in the bounded tower.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real ENNReal

namespace MLC.Wy
open MLC.Funnel MLC.Tw MLC.Fl MLC.CoverFacts MLC.CanonProof MLC.Delay MLC.FinOrb MLC.Rg
  MLC.PBw MLC.Wd MLC.Wv

section
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ}
  {l a k M i₀ : ℕ} {T : Set ℂ} {U Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ}

lemma yk0 (H : Lvs b c n t t' ρ y) (h1 : 1 ≤ l) {b₀ : ℂ}
    (hb : b₀ ∈ Bsh c (n (l - 1)) (n l) a) (F : ℂ → ℂ) :
    Yk F (Lit c (n l)) b₀ 0 = Bsh c (n (l - 1)) (n l) a :=
  by
  have := bsh_comp (H.ch l h1) hb
  rw [← this]; rfl

/-- the critical values lie in the tree -/
lemma hcv_low (H : Lvs b c n t t' ρ y) (h1 : 1 ≤ l) {b₀ c₀ : ℂ} {p : ℕ} [NeZero p]
    {C : ZMod p → Set ℂ} (hb : b₀ ∈ Bsh c (n (l - 1)) (n l) a)
    (X : TowerX (f c)^[n (l - 1)] (Om c 0) (Lit c (n l)) b₀ c₀ p C U Y pr fs is) (hcrit : ∀ j,
        (f c)^[j] c ∈ Bsh c (n (l - 1)) (n l) a → (f c)^[j] c ∈ T) :
    ∀ s, ∀ x ∈ U (s + 1), deriv (fs s) x = 0 → ft fs 0 (s + 1) x ∈ Tn Y pr T 0 := by
  intro s x hx h0
  have Tw := X.tower
  have hc := Tw.f_crit s ⟨hx, h0⟩
  have hU : ft fs 0 (s + 1) x ∈ U 0 := ft_map Tw (s + 1) hx
  have e1 := Wv.pr_ft Tw X.proj (s + 1) x hx
  -- the image lies in the bush
  have hC : ft fs 0 (s + 1) x ∈ Y 0 := by
    have h2 := Tw.ft_cyc 0 (s + 1) 0
    rw [zero_add] at h2
    have h3 : ft fs 0 (s + 1) x ∈ Y 0 ∩ pr 0 ⁻¹' C (0 + (s + 1 : ℕ)) := by
      rw [← h2]; exact mem_image_of_mem _ hc
    exact h3.1
  have hB : pr 0 (ft fs 0 (s + 1) x) ∈ Bsh c (n (l - 1)) (n l) a := by
    obtain ⟨_, P, E, W⟩ := X.proj.cover 0
    rw [← yk0 H h1 hb (f c)^[n (l - 1)], ← W.img]; exact mem_image_of_mem _ hC
  refine ⟨hC, ?_⟩
  -- the critical point
  obtain ⟨_, P₁, E₁, W₁⟩ := X.proj.cover (s + 1)
  obtain ⟨_, P₀, E₀, W₀⟩ := X.proj.cover s
  have d1 := ((Tw.f_holo s).differentiableAt ((Tw.opn (s + 1)).mem_nhds hx)).hasDerivAt
  have d2 := (W₀.holo.differentiableAt ((Tw.opn s).mem_nhds (Tw.f_maps s hx))).hasDerivAt
  have d3 := (W₁.holo.differentiableAt ((Tw.opn (s + 1)).mem_nhds hx)).hasDerivAt
  have d4 := ((differentiable_f c).iterate (n (l - 1)) (pr (s + 1) x)).hasDerivAt
  have h2 : (fun u => pr s (fs s u)) =ᶠ[𝓝 x] fun u => (f c)^[n (l - 1)] (pr (s + 1) u) :=
      by filter_upwards [(Tw.opn (s + 1)).mem_nhds hx] with u hu using X.proj.pf s u hu
  have e2 : deriv (fun u => pr s (fs s u)) x = _ := (d2.comp x d1).deriv
  have e3 : deriv (fun u => (f c)^[n (l - 1)] (pr (s + 1) u)) x = _ := (d4.comp x d3).deriv
  rw [h2.deriv_eq, e3, h0, mul_zero] at e2
  have h3 := (mul_eq_zero.1 e2).resolve_right (W₁.imm x hx)
  obtain ⟨i, hi, e4⟩ : ∃ i < n (l - 1), (f c)^[i] (pr (s + 1) x) = 0 :=
      by by_contra! h4; exact Fl.iter_deriv_ne h4 h3
  have h5 : n (l - 1) * (s + 1) = (n (l - 1) * (s + 1) - i - 1) + 1 + i := by
    have : n (l - 1) ≤ n (l - 1) * (s + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos s)
    omega
  have h6 : pr 0 (ft fs 0 (s + 1) x) = (f c)^[n (l - 1) * (s + 1) - i - 1] c := by
    rw [e1, ← iterate_mul, h5, iterate_add_apply, e4, iterate_succ_apply]
    simp [f]
  rw [mem_preimage, h6]
  exact hcrit _ (h6 ▸ hB)

/-- the tree is invariant -/
lemma isT_inv (H : Lvs b c n t t' ρ y) (S : Nst c (l + 3) n t t' y y' K) (h1 : 1 ≤ l)
    (hT : IsT c n t t' y y' l a k M i₀ T) : MapsTo (f c)^[2 * n k] T T :=
  by
  obtain ⟨hk, -, rfl⟩ := hT
  have L := S.lv k (by omega) (by omega)
  have hM : n (l - 1) ∣ M ∧ M ∣ n k :=
    by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨dvd_rfl, H.dvd (by omega)⟩
    · exact ⟨H.dvd (by omega), H.dvd (by omega)⟩
  intro z ⟨z1, z2⟩
  obtain ⟨q, hq⟩ := hM.2
  refine ⟨?_, fun j i hi hii => ?_⟩
  · have h2 := Pt.bsh_iter (H.ch l h1) a (2 * n k) ▸ mem_image_of_mem (f c)^[2 * n k] z1
    obtain ⟨r, hr⟩ : n (l - 1) ∣ 2 * n k := (hM.1.trans hM.2).mul_left 2
    rwa [hr, ← bsh_mod, Nat.add_mul_mod_self_left, bsh_mod, ← hr] at h2
  · rw [← iterate_add_apply, show j * M + 2 * n k = (j + 2 * q) * M by rw [hq]; ring]
    exact z2 _ i hi hii

/--
A disk `D` with a projection `r`, a full continuum `A` in `D`, and the cover `Q` of `D ∖ A`. `r`
is injective near `A`.
-/
structure Dsk (c : ℂ) (D : Set ℂ) (r : ℂ → ℂ) (A : Set ℂ) (Q : ℂ → ℂ) (h : ℝ) : Prop where
  opn : IsOpen D
  conn : IsConnected D
  bdd : Bornology.IsBounded D
  hull : Unif.Hull D
  holo : DifferentiableOn ℂ r D
  imm : ∀ z ∈ D, deriv r z ≠ 0
  near : ∃ O, IsOpen O ∧ A ⊆ O ∧ O ⊆ D ∧ InjOn r O
  cpt : IsCompact A
  aconn : IsConnected A
  full : IsPreconnected Aᶜ
  ntr : A.Nontrivial
  fill : r '' A ⊆ Prim.fill c
  ac : AC A (D \ A) Q h
  fib : ∀ z ∈ Funnel.S h, ∀ w ∈ Funnel.S h, Q z = Q w → ∃ i : ℤ, w = z + i

/-- **The data for the Wave Lemma.** -/
structure Big (c : ℂ) (n : ℕ → ℕ) (l k : ℕ) (T : Set ℂ) (U : ℕ → Set ℂ) (pr fs : ℕ → ℂ → ℂ)
    (Q : ℂ → ℂ) (h : ℝ) (N e : ℕ) (T' A' : Set ℂ) (E P χ : ℂ → ℂ) (h' : ℝ) (β : ℝ ≃o ℝ) :
    Prop where
  e0 : 0 < e
  le : e ≤ 2 ^ N
  big : Dsk c (U N) (pr N) T' E (h / e)
  small : Dsk c (U N) (pr N) A' P h'
  sub : A' ⊆ T'
  img : pr N '' A' = T
  bimg : ∀ z ∈ T', (f c)^[2 * n k] (pr N z) ∈ T
  lift : ∀ z ∈ Funnel.S (h / e), ft fs 0 N (E z) = Q (e * z)
  ft : ∀ z ∈ U N, pr 0 (ft fs 0 N z) = (f c)^[2 * n k] (pr N z)
  cm : Cm χ h' h β
  per : ∀ x, β (x + 1) = β x + 1
  comm : ∀ z ∈ Funnel.S h', pr 0 (Q (χ z)) = pr N (P z)

theorem low_data (H : Lvs b c n t t' ρ y) (h1 : 1 ≤ l) (S : Nst c (l + 3) n t t' y y' K)
    (hL : Low c n l a U Y pr fs is) (hT : IsT c n t t' y y' l a k M i₀ T) {h : ℝ}
    {Q : ℂ → ℂ} (hQ : AC (Tn Y pr T 0) (U 0 \ Tn Y pr T 0) Q h) :
    Dsk c (U 0) (pr 0) (Tn Y pr T 0) Q h ∧
      ∃ (e : ℕ) (E P χ : ℂ → ℂ) (h' : ℝ) (β : ℝ ≃o ℝ),
        Big c n l k T U pr fs Q h (2 * (n k / n (l - 1))) e
          (Pre U fs (Tn Y pr T 0) (2 * (n k / n (l - 1))))
          (Tn Y pr T (2 * (n k / n (l - 1)))) E P χ h' β :=
  by
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := isT_facts H S h1 hT
  obtain ⟨b₀, c₀, p, hp, C, hb, X⟩ := hL
  have Tw := X.tower
  have y0 := yk0 H h1 hb (f c)^[n (l - 1)]
  have Cl := H.ch l h1
  have hB : MapsTo (f c)^[n (l - 1)] (Lit c (n l)) (Lit c (n l)) := fun z hz =>
    Pt.lit_inv Cl _ hz
  have hTY : T ⊆ Yk (f c)^[n (l - 1)] (Lit c (n l)) b₀ 0 := y0 ▸ t5
  have hcv := hcv_low H h1 hb X t6
  have hcr : ∀ s, ∃ x ∈ U (s + 1), deriv (fs s) x = 0 := fun s => by
    obtain ⟨x, x1, -, x2⟩ := X.crit s; exact ⟨x, X.y_sub _ x1.1, x2⟩
  have cT := fun s => tn_copy X hB t1 t2 t3 t4 hTY s
  have A0U : Tn Y pr T 0 ⊆ U 0 := tn_sub X 0
  set N := 2 * (n k / n (l - 1)) with hN
  have hdv : n (l - 1) ∣ n k := H.dvd (by obtain ⟨h2, -⟩ := hT; omega)
  have hNk : n (l - 1) * N = 2 * n k := by rw [hN, mul_left_comm, Nat.mul_div_cancel' hdv]
  have hF : ∀ z ∈ U N, pr 0 (ft fs 0 N z) = (f c)^[2 * n k] (pr N z) := fun z hz => by
    rw [Wv.pr_ft Tw X.proj N z hz, ← iterate_mul, hNk]
  have hinv : MapsTo (f c)^[2 * n k] T T := isT_inv H S h1 hT
  have hfill : ∀ s, ∀ z ∈ Yk (f c)^[n (l - 1)] (Lit c (n l)) b₀ s, z ∈ Prim.fill c :=
    fun s z hz =>
    by
    have h0 : z ∈ Kk (f c)^[n (l - 1)] (Lit c (n l)) s := connectedComponentIn_subset _ _ hz
    have h2 : ((f c)^[n (l - 1)])^[s] z ∈ Lit c (n l) := h0
    have h3 := Pt.lit_gr Cl h2
    rw [← iterate_mul, Fl.Gr_iter] at h3
    rw [Tn.fill_eq]
    exact (mul_eq_zero.1 h3).resolve_left (by positivity)
  have mk :
    ∀ s A Q' h',
      A ⊆ Y s →
        IsCompact A →
          IsConnected A →
            IsPreconnected Aᶜ →
              A.Nontrivial → AC A (U s \ A) Q' h' → Dsk c (U s) (pr s) A Q' h' :=
    fun s A Q' h' a1 a2 a3 a4 a5 a6 =>
    by
    obtain ⟨_, P, E, W⟩ := X.proj.cover s
    obtain ⟨O, o1, o2, o3, o4⟩ := W.near
    have hU := (Tw.holes s).unif
    refine
      ⟨Tw.opn s, tw_conn Tw s, X.bdd s, fun Q hQ hQc x hxQ hx =>
        unif_hull hU hQc hQ hx (mem_connectedComponentIn hxQ), W.holo, W.imm,
        ⟨O, o1, a1.trans o2, o3, o4⟩, a2, a3, a4, a5, ?_, a6,
        (filled_of_ac hU (Tw.opn s) (tw_conn Tw s) (X.bdd s) (a1.trans (X.y_sub s)) a2 a3 a4
            a5 a6).e_inj⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hfill s _ (W.img ▸ mem_image_of_mem _ (a1 hz))
  have D0 := mk 0 _ Q h inter_subset_left (cT 0).1 (cT 0).2.1 (cT 0).2.2.1 (cT 0).2.2.2.1 hQ
  refine ⟨D0, ?_⟩
  obtain ⟨e, E, e1, e2, e3, e4⟩ :=
    big_cover Tw X.bdd (cT 0).1 (cT 0).2.1 (cT 0).2.2.1 (cT 0).2.2.2.1 A0U hcr hcv hQ N
  obtain ⟨h', P, hP⟩ :=
    exists_ac (Tw.opn N) (tw_conn Tw N) (X.bdd N) (tn_sub X N) (cT N).1 (cT N).2.1
      (cT N).2.2.1 (cT N).2.2.2.1
  have DP :=
    mk N _ P h' inter_subset_left (cT N).1 (cT N).2.1 (cT N).2.2.1 (cT N).2.2.2.1 hP
  obtain ⟨χ, β, c1, c2, c3⟩ :=
    incl (imm_tn X hB t1 t2 t3 t4 hTY N) hP hQ (Tw.opn N) DP.fib D0.fib
  have hsub : Tn Y pr T N ⊆ Pre U fs (Tn Y pr T 0) N := fun z hz =>
    by
    have hzU := tn_sub X N hz
    exact ⟨hzU, tn_mem X hB hTY 0 (ft_map Tw N hzU) (by rw [hF z hzU]; exact hinv hz.2)⟩
  have b1 := pre_cpt Tw (cT 0).1 A0U N
  have b2 : IsConnected (Pre U fs (Tn Y pr T 0) N) :=
    ⟨(pre_ntr Tw A0U (cT 0).2.2.2.1 N).nonempty,
      pre_conn Tw (cT 0).1 (cT 0).2.1.isPreconnected A0U hcr hcv N⟩
  have hPY : Pre U fs (Tn Y pr T 0) N ⊆ Y N := fun z hz =>
    by
    obtain ⟨_, P, E, W⟩ := X.proj.cover N
    refine W.mem_k hz.1 ?_
    have h2 := hz.2.2
    rw [mem_preimage, Wv.pr_ft Tw X.proj N z hz.1] at h2
    exact Pt.bsh_lit Cl _ (t5 h2)
  exact
    ⟨e, E, P, χ, h', β, e1, e2,
      mk N _ E _ hPY b1 b2 (pre_full Tw (cT 0).1 (cT 0).2.2.1 A0U N)
        (pre_ntr Tw A0U (cT 0).2.2.2.1 N) e3,
      DP, hsub, (cT N).2.2.2.2, fun z hz => by rw [← hF z hz.1]; exact hz.2.2, e4, hF, c1,
      c2, fun z hz => by rw [c3 z hz, pr_is X N _ (hP.maps hz).1]⟩
end

end MLC.Wy
