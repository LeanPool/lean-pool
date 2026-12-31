/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Defs
import LeanPool.FPPFluctuations.Gate.Curves
import LeanPool.FPPFluctuations.Strip.Contacts
import LeanPool.FPPFluctuations.Strip.Metric
import Mathlib.Tactic.Linarith

/-! # The surviving contact and the last-contact window -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Gate

open Strip

private theorem gate_scale_bounds {M B₂ ϑ ε h H ℓ γ K P : ℝ}
    (hϑ : 0 < ϑ) (hB₂ : 1 ≤ B₂) (hε : 0 < ε) (hε1 : ε ≤ 1) (hεϑ : ε ≤ ϑ / 4)
    (hεC : ε ≤ 1 / (3 + B₂ + |M| * (1 + ϑ))) (h1 : 1 ≤ h)
    (hhH : h ≤ ε * H) (hHℓ : H ≤ ε * ℓ) (hγ1 : γ ≤ 1)
    (hPpos : 0 < P) (hPbig : 8 * K ^ 2 / ϑ ≤ P) :
    let C := 3 + B₂ + |M| * (1 + ϑ)
    0 < H ∧ 0 < ℓ ∧ h ≤ ϑ * H / 4 ∧ 1 ≤ H ∧ H ≤ ℓ ∧ C * H ≤ ℓ ∧
      B₂ + 3 + M * ϑ ≤ C ∧ M * h ≤ ℓ ∧ γ * H ≤ ℓ ∧
      2 * K ^ 2 * H / P ≤ ϑ * H / 4 := by
  let C := 3 + B₂ + |M| * (1 + ϑ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hH : 0 < H := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (h1.trans hhH)) hε.le
  have hℓ : 0 < ℓ := pos_of_mul_pos_right (hH.trans_le hHℓ) hε.le
  have hh : h ≤ ϑ * H / 4 := by
    calc
      h ≤ ε * H := hhH
      _ ≤ (ϑ / 4) * H := mul_le_mul_of_nonneg_right hεϑ hH.le
      _ = ϑ * H / 4 := by ring
  have hhH' : h ≤ H := hhH.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hε1 hH.le)
  have hH1 : 1 ≤ H := h1.trans hhH'
  have hHle : H ≤ ℓ := hHℓ.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hε1 hℓ.le)
  have hCH : C * H ≤ ℓ := by
    have h := hHℓ.trans (mul_le_mul_of_nonneg_right hεC hℓ.le)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hC] at h
    simpa only [mul_comm C H] using h
  have hMC : M ≤ C := by
    have h := mul_nonneg (abs_nonneg M) hϑ.le
    dsimp [C]
    nlinarith only [le_abs_self M, h, hB₂]
  have hwinC : B₂ + 3 + M * ϑ ≤ C := by
    dsimp [C]
    nlinarith only [mul_le_mul_of_nonneg_right (le_abs_self M) hϑ.le, abs_nonneg M]
  have hMh : M * h ≤ ℓ :=
    (mul_le_mul_of_nonneg_right hMC (zero_lt_one.le.trans h1)).trans
      ((mul_le_mul_of_nonneg_left hhH' hC.le).trans hCH)
  have hγH : γ * H ≤ ℓ :=
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hγ1 hH.le : γ * H ≤ H).trans hHle
  have hsaveP : 2 * K ^ 2 * H / P ≤ ϑ * H / 4 := by
    rw [div_le_iff₀ hPpos]
    have h := (div_le_iff₀ hϑ).mp hPbig
    nlinarith only [mul_le_mul_of_nonneg_right h hH.le]
  exact ⟨hH, hℓ, hh, hH1, hHle, hCH, hwinC, hMh, hγH, hsaveP⟩

private theorem last_of_regular_of_subs_part1 (m M ϑ B₂ : ℝ) (hϑ : 0 < ϑ) (K P γ : ℝ)
    (hγϑ : γ ≤ ϑ / 4) (δ : ℝ) (hδϑ : δ ≤ ϑ / 4) (Fr : Frame m M) (h ℓ H c : ℝ) (p : ℤ × ℤ)
    (θ σ : ℝ) (h1 : 1 ≤ h) (hp : Fr.IsContact h c p) (Fr' : Frame m M) (hH : 0 < H)
    (hh : h ≤ ϑ * H / 4) (hH1 : 1 ≤ H) (hCH : (3 + B₂ + |M| * (1 + ϑ)) * H ≤ ℓ)
    (hwinC : B₂ + 3 + M * ϑ ≤ 3 + B₂ + |M| * (1 + ϑ)) (hMh : M * h ≤ ℓ)
    (hsaveP : 2 * K ^ 2 * H / P ≤ ϑ * H / 4)
    (hroute : ∀ (i : Bool) (γ : RectifiableCurve (Pt 1)),
          γ.toFun 0 = source Fr i →
            γ.toFun 1 ∈ terminal Fr.n →
              (∀ t ∈ Icc 0 1, γ.toFun t ∈ strip Fr.n) →
                startTime c i + curveCost Fr' γ ≤ Fr'.U c + (1 + 2 * M) * (ϑ * H) + 1 →
                  ∃ t ∈ Icc 0 1,
                    γ.toFun t ∈ offsetSeg (label p) θ σ K P ℓ H ∧
                      startTime c i + arcCost Fr' γ t ≤
                        Fr.D c (label p) + (P + 1) * ℓ + 2 + (B₂ + 1) * H)
    (hkeep : ∀ x ∈ strip Fr.n,
          Fr.D c x ≤ Fr.D c (label p) + (P - 1) * ℓ →
            Fr'.D c x = Fr.D c x ∧
              (Fr.IsTypeA c x → Fr'.IsTypeA c x) ∧ (Fr.IsTypeB c x → Fr'.IsTypeB c x))
    (hjoin : ∀ y ∈ offsetSeg (label p) θ σ K P ℓ H,
          Fr'.d (label p) y ≤ xi (label p) θ y + 2 * K ^ 2 * H / P + δ * H)
    (hPℓ : ℓ ≤ (P - 1) * ℓ) (hkP : Fr'.D c (label p) = Fr.D c (label p))
    (hstrip : ∀ (x : Pt 1), x ∈ strip Fr'.n ↔ x ∈ strip Fr.n)
    (hterminal : ∀ (x : Pt 1), x ∈ terminal Fr'.n ↔ x ∈ terminal Fr.n)
    (hsource : ∀ (i : Bool), source Fr' i = source Fr i)
    (hoffset : ∀ {y : Pt 1},
          y ∈ offsetSeg (label p) θ σ K P ℓ H →
            y ∈ strip Fr.n →
              Fr'.D c y = Fr.D c y ∧
                Fr.D c (label p) + xi (label p) θ y - γ * H ≤ Fr.D c y ∧ Fr'.IsTypeA c y) :
    Fr'.IsContact (ϑ * H) c p ∧
      ∀ (q : ℤ × ℤ),
        Fr'.IsContact (ϑ * H) c q → Fr'.D c (label q) ≤ Fr'.D c (label p) + (P + 2) * ℓ := by
  have hwitness {x : Pt 1} (hx : x ∈ strip Fr.n) (hxp : dist x (label p) ≤ h) :
      Fr.D c x ≤ Fr.D c (label p) + (P - 1) * ℓ := by
    have hpx : dist (label p) x ≤ h := by rwa [dist_comm]
    have hd : Fr.d (label p) x ≤ M * h :=
      (stripDist_le_mul_dist Fr.bounds hp.1 hx).trans
        (mul_le_mul_of_nonneg_left hpx Fr.bounds.upper_pos.le)
    linarith only [Fr.D_le_add c hx hp.1, hd, hMh, hPℓ]
  have hpp := (hstrip (label p)).mpr hp.1
  constructor
  · refine ⟨hpp, ?_, ?_, ?_⟩
    · -- Compare the new tail from p with the suffix of a 1-near-minimizing route.
      obtain ⟨i, α, hα0, hα1, hαS, hαcost⟩ := exists_route Fr' c zero_lt_one
      have hnear : startTime c i + curveCost Fr' α ≤ Fr'.U c + (1 + 2 * M) * (ϑ * H) + 1 := by
        have hslack : 0 ≤ (1 + 2 * M) * (ϑ * H) := by
          have := Fr.bounds.upper_pos
          positivity
        linarith only [hαcost, hslack]
      obtain ⟨t, ht, hy, _⟩ := hroute i α (hα0.trans (hsource i)) ((hterminal _).mp hα1)
        (fun s hs => (hstrip _).mp (hαS s hs)) hnear
      have hyS := hαS t ht
      obtain ⟨hDy, hDylo, _⟩ := hoffset hy ((hstrip _).mp hyS)
      have hd := hjoin (α.toFun t) hy
      have hV := toTerminal_le_add Fr'.bounds hpp hyS
      have htail := arcCost_add_V_le Fr' α hαS hα1 ht
      have hD := D_le_startTime_add_arcCost Fr' c i α hα0 hαS ht
      have hδH := mul_le_mul_of_nonneg_right hδϑ hH.le
      have hγH' := mul_le_mul_of_nonneg_right hγϑ hH.le
      change Fr'.V (label p) ≤ Fr'.d (label p) (α.toFun t) + Fr'.V (α.toFun t) at hV
      linarith only [hV, htail, hD, hDy, hDylo, hkP, hd, hαcost, hsaveP, hδH, hγH', hh, h1]
    · obtain ⟨x, hx, hxp, htype⟩ := hp.2.2.1
      exact ⟨x, (hstrip x).mpr hx, hxp.trans (by linarith only [hh, mul_pos hϑ hH]),
        (hkeep x hx (hwitness hx hxp)).2.1 htype⟩
    · obtain ⟨x, hx, hxp, htype⟩ := hp.2.2.2
      exact ⟨x, (hstrip x).mpr hx, hxp.trans (by linarith only [hh, mul_pos hϑ hH]),
        (hkeep x hx (hwitness hx hxp)).2.2 htype⟩
  · intro q hq
    obtain ⟨x, hx, hxq, htype⟩ := hq.2.2.2
    have hmargin : Fr'.B x + c < Fr'.A x := htype
    -- Reserve half a unit of total slack and stay below the strict-B margin.
    let τ := min (1 / 2) ((Fr'.A x - (Fr'.B x + c)) / 2)
    have hτ : 0 < τ := lt_min (by norm_num) (half_pos (sub_pos.mpr hmargin))
    have hτ1 : τ ≤ 1 / 2 := min_le_left _ _
    have hτmargin : Fr'.B x + c + τ < Fr'.A x := by
      have hτle : τ ≤ (Fr'.A x - (Fr'.B x + c)) / 2 := min_le_right _ _
      linarith only [hτle, hmargin]
    have hsourceS := pt_zero_mem_strip (zero_le_one.trans Fr'.one_le_n) Fr'.b
    obtain ⟨β, hβ0, hβ1, hβS, hβcost⟩ := exists_curve_le Fr' hsourceS hx hτ
    have hβtype := isTypeB_of_prefix Fr' c β hβ0 hβS
      (by rw [hβ1]; exact hβcost) (by rwa [hβ1])
    let : Nonempty (terminal Fr'.n) := ⟨⟨pt Fr'.n 0, rfl⟩⟩
    have hVlt : (⨅ z : terminal Fr'.n, Fr'.d x z) < Fr'.V x + 1 / 4 :=
      lt_add_of_pos_right _ (by norm_num)
    obtain ⟨z, hz⟩ := exists_lt_of_ciInf_lt hVlt
    have hzlon : Pt.lon z.val = Fr'.n := z.property
    have hzS : z.val ∈ strip Fr'.n := by
      exact ⟨hzlon.symm ▸ zero_le_one.trans Fr'.one_le_n, hzlon.le⟩
    obtain ⟨ζ, hζ0, hζ1, hζS, hζcost⟩ := exists_curve_le Fr' hx hzS (by norm_num : (0 : ℝ) < 1 / 4)
    obtain ⟨α, hα0, hα1, hleft, hright, hcost⟩ := exists_concat β ζ (hβ1.trans hζ0.symm)
    have hαsource : α.toFun 0 = source Fr' false := hα0.trans hβ0
    have hαend : α.toFun 1 ∈ terminal Fr'.n := (hα1.trans hζ1).symm ▸ z.property
    have hαS (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : α.toFun s ∈ strip Fr'.n := by
      rcases le_total s (1 / 2) with hle | hge
      · rw [hleft s ⟨hs.1, hle⟩]
        exact hβS _ ⟨by linarith only [hs.1], by linarith only [hle]⟩
      · rw [hright s ⟨hge, hs.2⟩]
        exact hζS _ ⟨by linarith only [hge], by linarith only [hs.2]⟩
    have hDx : Fr'.D c x = Fr'.B x + c := min_eq_right hmargin.le
    have hnear : startTime c false + curveCost Fr' α ≤ Fr'.U c + (1 + 2 * M) * (ϑ * H) + 1 := by
      rw [(hcost Fr').1]
      change c + (curveCost Fr' β + curveCost Fr' ζ) ≤ _
      change curveCost Fr' β ≤ Fr'.B x + τ at hβcost
      linarith only [D_add_V_le_of_isContact Fr' hq hx hxq, hDx, hβcost, hζcost, hz, hτ1]
    obtain ⟨t, ht, hy, hupper⟩ := hroute false α (hαsource.trans (hsource false)) ((hterminal _).mp
    hαend)
      (fun s hs => (hstrip _).mp (hαS s hs)) hnear
    have hA := (hoffset hy ((hstrip _).mp (hαS t ht))).2.2
    -- An offset hit cannot occur on the strict-B prefix, including its endpoint.
    have htHalf : 1 / 2 < t := by
      by_contra! hlt
      have heq := hleft t ⟨ht.1, hlt⟩
      have hB := hβtype (2 * t) ⟨by linarith only [ht.1], by linarith only [hlt]⟩
      rw [← heq] at hB
      exact (not_lt_of_gt hA) hB
    have hhalf : (1 / 2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
    have hαx : α.toFun (1 / 2) = x := by
      rw [hleft _ ⟨hhalf.1, le_rfl⟩, show (2 : ℝ) * (1 / 2) = 1 by norm_num, hβ1]
    have hprefix := D_le_startTime_add_arcCost Fr' c false α hαsource hαS hhalf
    rw [hαx] at hprefix
    have hmono : startTime c false + arcCost Fr' α (1 / 2) ≤ startTime c false + arcCost Fr' α t :=
      add_le_add_right (arcCost_mono Fr' α htHalf.le) (startTime c false)
    have htime := hmono.trans hupper
    have hqx : dist x (label q) ≤ ϑ * H := hxq
    have hd : Fr'.d x (label q) ≤ M * (ϑ * H) :=
      (stripDist_le_mul_dist Fr'.bounds hx hq.1).trans
        (mul_le_mul_of_nonneg_left hqx Fr'.bounds.upper_pos.le)
    have hwindow := (mul_le_mul_of_nonneg_right hwinC hH.le).trans hCH
    linarith only [Fr'.D_le_add c hq.1 hx, hprefix, htime, hkP, hd, hwindow, hH1]

/-- l.649–660, conditional on the sign property: for every change in `ℛ` satisfying `goodlow` and
`goodlower`, the label `p` is a new contact at `h' = ϑH`, and every new contact `q` at `h'` has
`D'(q) ≤ D'(p) + (P+2)ℓ` (eq. `last` with the explicit constant `C = P + 2`). -/
theorem last_of_regular_of_subs (m M : ℝ)
    (route : ∀ g ϑ B₂ : ℝ, 0 < g → 0 < ϑ →
        ϑ < g / (100 * (1 + 2 * M)) → 1 ≤ B₂ →
        ∃ K₀ : ℝ, ∀ K ≥ K₀, ∀ P : ℝ, 20 ≤ P →
        ∃ Λ₀ : ℝ, ∀ Λ ≥ Λ₀, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        ∀ (Fr : Frame m M) (h ℓ H c : ℝ) (p : ℤ × ℤ) (θ σ : ℝ),
          1 ≤ h → h ≤ ε * H → H ≤ ε * ℓ →
          ℓ ≤ ε * Pt.lon (label p) → ℓ ≤ ε * (Fr.n - Pt.lon (label p)) →
          Fr.IsContact h c p → Regular Fr (label p) Λ ℓ δ H → IsTailDir Fr (label p) Λ ℓ θ →
          σ ∈ ({-1, 1} : Finset ℝ) →
          ∀ Fr' : Frame m M, Fr'.n = Fr.n → Fr'.a = Fr.a → Fr'.b = Fr.b →
            (∀ x ∉ gateBox (label p) θ σ K P ℓ H, Fr'.σ x = Fr.σ x) →
            Fr'.d (gateLo (label p) θ σ K P ℓ H) (gateHi (label p) θ σ K P ℓ H) ≤ ℓ - g * H →
            (∀ x ∈ gateBox (label p) θ σ K P ℓ H, ∀ y ∈ gateBox (label p) θ σ K P ℓ H,
              dist x y - B₂ * H ≤ Fr'.d x y) →
            ∀ (i : Bool) (γ : RectifiableCurve (Pt 1)), γ.toFun 0 = source Fr i →
              γ.toFun 1 ∈ terminal Fr.n → (∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip Fr.n) →
              startTime c i + curveCost Fr' γ ≤ Fr'.U c + (1 + 2 * M) * (ϑ * H) + 1 →
              ∃ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ offsetSeg (label p) θ σ K P ℓ H ∧
                startTime c i + arcCost Fr' γ t ≤
                  Fr.D c (label p) + (P + 1) * ℓ + 2 + (B₂ + 1) * H)
    (affBox : ∀ K P γ : ℝ, 0 < K → 20 ≤ P → 0 < γ →
        ∃ Λ₀ : ℝ, ∀ Λ ≥ Λ₀, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        ∀ (Fr : Frame m M) (h ℓ H c : ℝ) (p : ℤ × ℤ) (θ : ℝ),
          1 ≤ h → h ≤ ε * H → H ≤ ε * ℓ →
          ℓ ≤ ε * Pt.lon (label p) → ℓ ≤ ε * (Fr.n - Pt.lon (label p)) →
          Fr.IsContact h c p → Regular Fr (label p) Λ ℓ δ H → IsTailDir Fr (label p) Λ ℓ θ →
          ∀ x : Pt 1, |xi (label p) θ x| ≤ (P + 10) * ℓ →
            |eta (label p) θ x| ≤ 2 * K * Real.sqrt (ℓ * H) →
            |Fr.A x - Fr.D c (label p) - xi (label p) θ x| ≤ γ * H ∧
            |Fr.B x + c - Fr.D c (label p) - xi (label p) θ x| ≤ γ * H ∧
            |Fr.D c x - Fr.D c (label p) - xi (label p) θ x| ≤ γ * H ∧
            |Fr.V x - Fr.V (label p) + xi (label p) θ x| ≤ γ * H)
    (keep : ∀ K P : ℝ, 2 ≤ K → 20 ≤ P →
        ∃ Λ₀ : ℝ, ∀ Λ ≥ Λ₀, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        ∀ (Fr : Frame m M) (h ℓ H c : ℝ) (p : ℤ × ℤ) (θ σ : ℝ),
          1 ≤ h → h ≤ ε * H → H ≤ ε * ℓ →
          ℓ ≤ ε * Pt.lon (label p) → ℓ ≤ ε * (Fr.n - Pt.lon (label p)) →
          Fr.IsContact h c p → Regular Fr (label p) Λ ℓ δ H → IsTailDir Fr (label p) Λ ℓ θ →
          σ ∈ ({-1, 1} : Finset ℝ) →
          ∀ Fr' : Frame m M, Fr'.n = Fr.n → Fr'.a = Fr.a → Fr'.b = Fr.b →
            (∀ x ∉ gateBox (label p) θ σ K P ℓ H, Fr'.σ x = Fr.σ x) →
            ∀ x ∈ strip Fr.n, Fr.D c x ≤ Fr.D c (label p) + (P - 1) * ℓ →
              Fr'.D c x = Fr.D c x ∧ (Fr.IsTypeA c x → Fr'.IsTypeA c x) ∧
                (Fr.IsTypeB c x → Fr'.IsTypeB c x))
    (join : ∀ K P : ℝ, 2 ≤ K → 20 ≤ P →
        ∃ Λ₀ : ℝ, ∀ Λ ≥ Λ₀, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        ∀ (Fr : Frame m M) (h ℓ H : ℝ) (p : ℤ × ℤ) (θ σ : ℝ),
          1 ≤ h → h ≤ ε * H → H ≤ ε * ℓ →
          ℓ ≤ ε * Pt.lon (label p) → ℓ ≤ ε * (Fr.n - Pt.lon (label p)) →
          Regular Fr (label p) Λ ℓ δ H → σ ∈ ({-1, 1} : Finset ℝ) →
          ∀ Fr' : Frame m M, Fr'.n = Fr.n →
            (∀ x ∉ gateBox (label p) θ σ K P ℓ H, Fr'.σ x = Fr.σ x) →
            ∀ y ∈ offsetSeg (label p) θ σ K P ℓ H,
              Fr'.d (label p) y ≤ xi (label p) θ y + 2 * K ^ 2 * H / P + δ * H)
    : ∀ g ϑ B₂ : ℝ, 0 < g → 0 < ϑ →
    ϑ < g / (100 * (1 + 2 * M)) → 1 ≤ B₂ →
    ∃ K₀ : ℝ, ∀ K ≥ K₀, ∃ P₀ : ℝ, ∀ P ≥ P₀, ∃ Λ₀ : ℝ, ∀ Λ ≥ Λ₀,
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
    ∀ (Fr : Frame m M) (h ℓ H c : ℝ) (p : ℤ × ℤ) (θ σ : ℝ),
      1 ≤ h → h ≤ ε * H → H ≤ ε * ℓ →
      ℓ ≤ ε * Pt.lon (label p) → ℓ ≤ ε * (Fr.n - Pt.lon (label p)) →
      Fr.IsContact h c p → Regular Fr (label p) Λ ℓ δ H → IsTailDir Fr (label p) Λ ℓ θ →
      σ ∈ ({-1, 1} : Finset ℝ) →
      (∀ y ∈ offsetSeg (label p) θ σ K P ℓ H, Fr.IsTypeA c y) →
      ∀ Fr' : Frame m M, Fr'.n = Fr.n → Fr'.a = Fr.a → Fr'.b = Fr.b →
        (∀ x ∉ gateBox (label p) θ σ K P ℓ H, Fr'.σ x = Fr.σ x) →
        Fr'.d (gateLo (label p) θ σ K P ℓ H) (gateHi (label p) θ σ K P ℓ H) ≤ ℓ - g * H →
        (∀ x ∈ gateBox (label p) θ σ K P ℓ H, ∀ y ∈ gateBox (label p) θ σ K P ℓ H,
          dist x y - B₂ * H ≤ Fr'.d x y) →
        Fr'.IsContact (ϑ * H) c p ∧
          ∀ q : ℤ × ℤ, Fr'.IsContact (ϑ * H) c q →
            Fr'.D c (label q) ≤ Fr'.D c (label p) + (P + 2) * ℓ := by
  intro g ϑ B₂ hg hϑ hϑg hB₂
  obtain ⟨Kr, hr⟩ := route g ϑ B₂ hg hϑ hϑg hB₂
  refine ⟨max Kr 2, fun K hK => ?_⟩
  have hK2 : 2 ≤ K := (le_max_right Kr (2 : ℝ)).trans hK
  have hKpos : 0 < K := by linarith only [hK2]
  refine ⟨max 20 (8 * K ^ 2 / ϑ), fun P hP => ?_⟩
  have hP20 : 20 ≤ P := (le_max_left (20 : ℝ) _).trans hP
  have hPpos : 0 < P := by linarith only [hP20]
  have hPbig : 8 * K ^ 2 / ϑ ≤ P := (le_max_right (20 : ℝ) _).trans hP
  -- Fix the affine tolerance after K and P, before choosing the common radius.
  let γ := min 1 (min (ϑ / 200) (min (K ^ 2 / (2000 * P)) (g / (2000 * (1 + |M|)))))
  have hγ : 0 < γ := lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by
  positivity)))
  have hγ1 : γ ≤ 1 := min_le_left _ _
  have hγϑ : γ ≤ ϑ / 4 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith only [hϑ])
  obtain ⟨Lr, hr⟩ := hr K ((le_max_left Kr (2 : ℝ)).trans hK) P hP20
  obtain ⟨La, haff⟩ := affBox K P γ hKpos hP20 hγ
  obtain ⟨Lk, hk⟩ := keep K P hK2 hP20
  obtain ⟨Lj, hj⟩ := join K P hK2 hP20
  refine ⟨max (max Lr La) (max Lk Lj), fun Λ hΛ => ?_⟩
  have hΛra : max Lr La ≤ Λ := (le_max_left _ _).trans hΛ
  have hΛkj : max Lk Lj ≤ Λ := (le_max_right _ _).trans hΛ
  obtain ⟨dr, hdr, hr⟩ := hr Λ ((le_max_left _ _).trans hΛra)
  obtain ⟨da, hda, haff⟩ := haff Λ ((le_max_right _ _).trans hΛra)
  obtain ⟨dk, hdk, hk⟩ := hk Λ ((le_max_left _ _).trans hΛkj)
  obtain ⟨dj, hdj, hj⟩ := hj Λ ((le_max_right _ _).trans hΛkj)
  refine ⟨min (min (min dr da) (min dk dj)) (ϑ / 4),
    lt_min (lt_min (lt_min hdr hda) (lt_min hdk hdj)) (by positivity), fun δ hδ => ?_⟩
  have hδr : δ ≤ min dr da := (hδ.2.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδk : δ ≤ min dk dj := (hδ.2.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδϑ : δ ≤ ϑ / 4 := hδ.2.trans (min_le_right _ _)
  obtain ⟨er, her, hr⟩ := hr δ ⟨hδ.1, hδr.trans (min_le_left _ _)⟩
  obtain ⟨ea, hea, haff⟩ := haff δ ⟨hδ.1, hδr.trans (min_le_right _ _)⟩
  obtain ⟨ek, hek, hk⟩ := hk δ ⟨hδ.1, hδk.trans (min_le_left _ _)⟩
  obtain ⟨ej, hej, hj⟩ := hj δ ⟨hδ.1, hδk.trans (min_le_right _ _)⟩
  let C := 3 + B₂ + |M| * (1 + ϑ)
  have hC : 0 < C := by positivity
  refine ⟨min (min (min er ea) (min ek ej)) (min 1 (min (ϑ / 4) (1 / C))),
    lt_min (lt_min (lt_min her hea) (lt_min hek hej))
      (lt_min zero_lt_one (lt_min (by positivity) (by positivity))), ?_⟩
  intro ε hε Fr h ℓ H c p θ σ h1 hhH hHℓ hℓp hℓn hp hreg hθ hσ hside Fr' hn ha hb hag hlow hlower
  have hεr : ε ≤ min er ea := (hε.2.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεk : ε ≤ min ek ej := (hε.2.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hε1 : ε ≤ 1 := (hε.2.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεsmall : ε ≤ min (ϑ / 4) (1 / C) :=
    (hε.2.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hεϑ : ε ≤ ϑ / 4 := hεsmall.trans (min_le_left _ _)
  have hεC : ε ≤ 1 / C := hεsmall.trans (min_le_right _ _)
  obtain ⟨hH, hℓ, hh, hH1, hHle, hCH, hwinC, hMh, hγH, hsaveP⟩ :=
    gate_scale_bounds hϑ hB₂ hε.1 hε1 hεϑ hεC h1 hhH hHℓ hγ1 hPpos hPbig
  have hroute := hr ε ⟨hε.1, hεr.trans (min_le_left _ _)⟩ Fr h ℓ H c p θ σ
    h1 hhH hHℓ hℓp hℓn hp hreg hθ hσ Fr' hn ha hb hag hlow hlower
  have haffBox := haff ε ⟨hε.1, hεr.trans (min_le_right _ _)⟩ Fr h ℓ H c p θ
    h1 hhH hHℓ hℓp hℓn hp hreg hθ
  have hkeep := hk ε ⟨hε.1, hεk.trans (min_le_left _ _)⟩ Fr h ℓ H c p θ σ
    h1 hhH hHℓ hℓp hℓn hp hreg hθ hσ Fr' hn ha hb hag
  have hjoin := hj ε ⟨hε.1, hεk.trans (min_le_right _ _)⟩ Fr h ℓ H p θ σ
    h1 hhH hHℓ hℓp hℓn hreg hσ Fr' hn hag
  have hPℓ : ℓ ≤ (P - 1) * ℓ := by
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ P - 1 by linarith only [hP20]) hℓ.le
    rwa [one_mul] at h
  have hkP := (hkeep (label p) hp.1 (by linarith only [hPℓ, hℓ])).1
  have hstrip (x : Pt 1) : x ∈ strip Fr'.n ↔ x ∈ strip Fr.n := by rw [hn]
  have hterminal (x : Pt 1) : x ∈ terminal Fr'.n ↔ x ∈ terminal Fr.n := by rw [hn]
  have hsource (i : Bool) : source Fr' i = source Fr i := by
    cases i
    · change pt 0 Fr'.b = pt 0 Fr.b
      rw [hb]
    · change pt 0 Fr'.a = pt 0 Fr.a
      rw [ha]
  -- On the offset segment, the old arrival lies below the locality cutoff.
  have hoffset {y : Pt 1} (hy : y ∈ offsetSeg (label p) θ σ K P ℓ H) (hyS : y ∈ strip Fr.n) :
      Fr'.D c y = Fr.D c y ∧
        Fr.D c (label p) + xi (label p) θ y - γ * H ≤ Fr.D c y ∧ Fr'.IsTypeA c y := by
    have hyxi : xi (label p) θ y = (P - 2) * ℓ := hy.1
    have hyη := hy.2
    have hxi : |xi (label p) θ y| ≤ (P + 10) * ℓ := by
      rw [hyxi, abs_of_nonneg (mul_nonneg (by linarith only [hP20]) hℓ.le)]
      linarith only [hℓ]
    have hη : |eta (label p) θ y| ≤ 2 * K * Real.sqrt (ℓ * H) := by
      have hKw : 0 ≤ K * Real.sqrt (ℓ * H) := by positivity
      have hσabs : |σ| = 1 := by
        rcases Finset.mem_insert.mp hσ with hneg | hpos
        · rw [hneg, abs_neg, abs_one]
        · rw [Finset.mem_singleton.mp hpos, abs_one]
      calc
        |eta (label p) θ y| ≤ |eta (label p) θ y - σ * K * Real.sqrt (ℓ * H)| +
            |σ * K * Real.sqrt (ℓ * H)| := by
          simpa only [sub_zero] using abs_sub_le (eta (label p) θ y) (σ * K * Real.sqrt (ℓ * H)) 0
        _ ≤ 2 * K * Real.sqrt (ℓ * H) := by
          rw [abs_mul, abs_mul, hσabs, one_mul, abs_of_nonneg hKpos.le,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          linarith only [hyη, hKw]
    have hD := abs_le.mp (haffBox y hxi hη).2.2.1
    have hyold : Fr.D c y ≤ Fr.D c (label p) + (P - 1) * ℓ := by
      linarith only [hD.2, hyxi, hγH]
    obtain ⟨hEq, htype, _⟩ := hkeep y hyS hyold
    exact ⟨hEq, by linarith only [hD.1], htype (hside y hy)⟩
  exact last_of_regular_of_subs_part1 m M ϑ B₂ hϑ K P γ hγϑ δ hδϑ Fr h ℓ H c p θ σ h1 hp Fr' hH hh
    hH1 hCH hwinC hMh hsaveP hroute hkeep hjoin hPℓ hkP hstrip hterminal hsource hoffset

end FPPFluctuations.Gate
