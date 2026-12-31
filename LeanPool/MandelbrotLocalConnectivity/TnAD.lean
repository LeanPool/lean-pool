/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnAC

/-! # The tuning data, package A, IV: the little set at the critical value, and the point `β`

Complements to `resOff`, for package G. Paper proof: `notes-review/TunPackages-proof.md`, A9.
* `kn_eq`: **`Kn c n = f_c^{n-1}(K')`** for every quadratic-like restriction of `f_c^n` with
  critical value `c` in its filled set `K'`, and `f_c^{n-1}` is injective on its domain;
* `exists_val`: over the copy the restriction of `LitRen.pull_of` is such a one;
* `resOff_beta`: `ResOff` with `β = f_c^{n-1}(y)`, `y` the landing point of the ray `t`;
* `beta_conj`: **every hybrid conjugacy to `f_{y₀}` sends `β` to the landing point of the ray `0`
  of `f_{y₀}`.** -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Tn
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot
open MLC.Tun (Po Co Kn)
open MLC.Pseudo (Lands)
open MLC.Prim (fill)

variable {n : ℕ} {t t' : ℝ} {r c : ℂ}

/-- `Kn` is the filled set of each restriction -/
lemma kn_of {W V : Set ℂ} (hn : 0 < n) (h : QL (f c)^[n] W V)
    (h0 : (0 : ℂ) ∈ Kf (f c)^[n] W) (h1 : IsConnected (Kf (f c)^[n] W)) :
    Kn c n = Kf (f c)^[n] W := by
  ext z; constructor
  · rintro ⟨U, V', a1, a2, a3, a4⟩; rwa [← McL.mcM71 n c U V' W V hn a1 h a2 a3 h0]
  · exact fun hz => ⟨W, V, h, h0, h1, hz⟩

/-- **The little set at `0` is the image of the one at the critical value.** -/
theorem kn_eq {U' U : Set ℂ} {e : ℂ} (hn : 0 < n) (h : QE (f c)^[n] U' U e)
    (he : (f c)^[n] e = c) (hc : c ∈ Kf (f c)^[n] U') :
    Kn c n = (f c)^[n - 1] '' Kf (f c)^[n] U' ∧
      IsOpen U' ∧ Kf (f c)^[n] U' ⊆ U' ∧ InjOn (f c)^[n - 1] U' :=
  by
  obtain ⟨h1, h2, hi, him⟩ := pull_zero hn h he (hc 0)
  have h0 : (0 : ℂ) ∈ Kf (f c)^[n] (f c ⁻¹' U') :=
    by rw [h2]; change f c 0 ∈ Kf (f c)^[n] U'; simpa [f] using hc
  have hs : ∀ z, f c ((f c)^[n - 1] z) = (f c)^[n] z := fun z => by
    rw [← Function.iterate_succ_apply' (f c), show (n - 1).succ = n by omega]
  refine ⟨?_, McL.QE.opU h, fun z hz => hz 0, hi⟩
  rw [kn_of hn h1 h0
      ⟨⟨0, h0⟩,
        McL.QE.conn h1 (Pseudo.f_iter_diff c n).continuous (Pseudo.isOpenMap_iter c n) h0⟩,
    h2]
  ext z; constructor
  · intro hz
    have hz' : f c z ∈ Kf (f c)^[n] U' := hz
    have h3 : z ∈ f c ⁻¹' U := McL.QE.sub h (hz' 0)
    rw [← him] at h3
    obtain ⟨x, hx, rfl⟩ := h3
    rw [hs] at hz'
    refine ⟨x, fun k => ?_, rfl⟩
    rcases k with _ | k
    · exact hx
    · rw [Function.iterate_succ_apply]; exact hz' k
  · rintro ⟨x, hx, rfl⟩
    change f c ((f c)^[n - 1] x) ∈ Kf (f c)^[n] U'
    rw [hs]; exact Kf_maps hx

/-- **`ResOff` with the point `β = f_c^{n-1}(y)`** -/
theorem resOff_beta (P : Po n t t' r) (hc : c ∈ Co n t t' r) (hr : c ≠ r) {y β : ℂ}
    (hy : Lands Btt.Rb c t y) (hβ : β = (f c)^[n - 1] y) :
    ∃ U V,
      QL (f c)^[n] U V ∧
        (0 : ℂ) ∈ Kf (f c)^[n] U ∧
          IsConnected (Kf (f c)^[n] U) ∧
            Kn c n = Kf (f c)^[n] U ∧
              β ∈ Kf (f c)^[n] U ∧
                (f c)^[n] β = β ∧
                  1 < ‖deriv (f c)^[n] β‖ ∧
                    IsConnected (Kf (f c)^[n] U \ { β }) ∧
                      (¬SameOrb t t' → Dis c n U) ∧ (SameOrb t t' → Bet c n U β) :=
  by
  obtain ⟨y₁, y', α, U', W, e, β₁, Z⟩ := exists_zero P hc hr
  obtain ⟨U, D⟩ := Z.D
  obtain ⟨V, hV⟩ := Z.ql
  obtain rfl : y₁ = y := tendsto_nhds_unique D.crit.land hy
  obtain rfl : β₁ = β := Z.β_eq.trans hβ.symm
  exact
    ⟨W, V, hV, Z.zero, Z.conn, kn_of Z.hn hV Z.zero Z.conn, Z.βmem, Z.βfix, Z.βrep, Z.βconn,
      Z.dis, Z.bet⟩

/--
a conjugacy near `K` to `f_{y₀}` takes a point of `K` where a ray fixed by `f_c^p` lands to the
landing point of the ray `0` (the last part of `Hyps.one_point`, for every conjugacy)
-/
lemma ray_conj {p : ℕ} {U V N : Set ℂ} {ψ : ℂ → ℂ} {y₀ : M} (hp : 0 < p) (h : TopQL c p U V)
    (h0 : (0 : ℂ) ∈ Kf (f c)^[p] U) (hN : IsOpen N) (hKN : Kf (f c)^[p] U ⊆ N)
    (hψ : ContinuousOn ψ N) (hψi : InjOn ψ N)
    (hconj : ∀ z ∈ N, (f c)^[p] z ∈ N → ψ ((f c)^[p] z) = f y₀ (ψ z))
    (himg : ψ '' Kf (f c)^[p] U = fill (y₀ : ℂ)) {θ : ℝ} {m : ℤ} (hm : 2 ^ p * θ = θ + m)
    {w : ℂ} (hw : w ∈ Kf (f c)^[p] U) (hl : Lands Btt.Rb c θ w) : Lands Btt.Rb y₀ 0 (ψ w) :=
  by
  have H := hyps
  have X := H.dyn (mem_M_of hp h h0)
  obtain ⟨b', b1, -⟩ := H.rays.land_per y₀ y₀.property 0 1 one_pos ⟨0, by simp⟩
  have hb' : Tendsto (Crossing.rayG (fun w => Btt.Yb w y₀) 0) (𝓝[>] 0) (𝓝 b') :=
    by
    refine Tendsto.congr' ?_ b1
    filter_upwards [self_mem_nhdsWithin] with t ht using H.eq y₀ y₀.property 0 t ht
  suffices ψ w = b' by rw [this]; exact b1
  obtain ⟨T, hT, hTN⟩ : ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Ioo 0 T, Btt.Rb c θ t ∈ N :=
    by
    obtain ⟨T, hT, h2⟩ :=
      mem_nhdsGT_iff_exists_Ioo_subset.1 (hl.eventually (hN.mem_nhds (hKN hw)))
    exact ⟨T, hT, fun t ht => h2 ht⟩
  have hq : (2 : ℝ) ≤ 2 ^ p := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hp
  refine
    arc_lands H.boe (Gr_fill (zero_fill y₀.property)) hb' (γ := fun t => ψ (Btt.Rb c θ t)) hT hq ?_
      (fun t ht => ?_) (fun t ht h1 => ?_) ?_
  · exact hψ.comp ((X.cray θ).mono fun t ht => ht.1) fun t ht => hTN t ht
  · refine Gr_pos fun h1 => ?_
    rw [← himg] at h1
    obtain ⟨k, hk, he⟩ := h1
    exact X.esc θ t ht.1 (hψi (hKN hk) (hTN t ht) he ▸ K_fill hp h hk)
  · have h2 : (f c)^[p] (Btt.Rb c θ t) = Btt.Rb c θ (2 ^ p * t) := by
      rw [X.step_iter p θ t ht, hm]; exact X.add _ _ (by positivity)
    have h4 :=
      hconj _ (hTN t ⟨ht, by nlinarith⟩) (by rw [h2]; exact hTN _ ⟨by positivity, h1⟩)
    rw [h2] at h4; exact h4.symm
  · exact (hψ.continuousAt (hN.mem_nhds (hKN hw))).tendsto.comp hl

/--
**The hybrid conjugacy at `β`.** For every restriction of class `y₀` and every hybrid conjugacy
`ψ` to `f_{y₀}`, the ray `0` of `f_{y₀}` lands at `ψ(β)`, `β = f_c^{n-1}(y)`; this point is fixed
and does not cut `K(f_{y₀})`.
-/
theorem beta_conj (P : Po n t t' r) (hc : c ∈ Co n t t' r) (hr : c ≠ r) {y : ℂ}
    (hy : Lands Btt.Rb c t y) {U V : Set ℂ} {y₀ : M} {ψ : ℂ → ℂ} (hQ : QL (f c)^[n] U V)
    (hC : Cls y₀ (f c)^[n] U) (hψ : HybVia ψ (f c)^[n] (Kf (f c)^[n] U) y₀) :
    Lands Btt.Rb y₀ 0 (ψ ((f c)^[n - 1] y)) ∧
      f y₀ (ψ ((f c)^[n - 1] y)) = ψ ((f c)^[n - 1] y) ∧
        IsConnected (fill (y₀ : ℂ) \ {ψ ((f c)^[n - 1] y)}) :=
  by
  have hn := npos P
  obtain ⟨W, V', h1, h2, h3, h4, h5, h6, -⟩ := resOff_beta P hc hr hy rfl
  have hβ : (f c)^[n - 1] y ∈ Kf (f c)^[n] U := by rwa [← kn_of hn hQ hC.1 hC.2.1, h4]
  obtain ⟨N, C, hN, hKN, hc1, hi, -, -, hcj, him, -⟩ := hψ
  obtain ⟨m, hm⟩ := P.per
  have hl : Lands Btt.Rb y₀ 0 (ψ ((f c)^[n - 1] y)) :=
    ray_conj hn (topQL hQ) hC.1 hN hKN hc1 hi hcj him (θ := 2 ^ (n - 1) * t) (m :=
      2 ^ (n - 1) * m) (by push_cast; linear_combination (2 : ℝ) ^ (n - 1) * hm) hβ
      ((hyps.dyn hc.1).ld_iter hy (n - 1))
  refine ⟨hl, ?_, hyps.mcm.beta y₀ y₀.property _ hl⟩
  have h7 := hcj _ (hKN hβ) (by rw [h6]; exact hKN hβ)
  rw [h6] at h7; exact h7.symm

end MLC.Tn
