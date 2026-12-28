/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WyI
public import LeanPool.MandelbrotLocalConnectivity.WxB

/-!
# The Wave Lemma, part J: the big preimage in the strips

* `ac_scale`: an annular cover, seen through a map of strips `R` with `R (z + e) = R z + 1`.
* `filled_of_ac`: `filled_self` for a given cover.
* `big_cover`: **the cover of `U N ∖ Pre N` on the strip `S (h / e)`, with `𝐟^N (E (z / e)) = Q
  z`, `e ≤ 2 ^ N`.**
-/

public section

open Set Filter Topology Metric Complex Function
open scoped Real ENNReal

namespace MLC.Wy
open MLC.Funnel MLC.Tw MLC.Fl MLC.CoverFacts MLC.CanonProof
open MLC.Unif (Hull)

lemma mul_mem {h : ℝ} {e : ℕ} (he : 0 < e) {z : ℂ} (hz : z ∈ S (h / e)) : (e : ℂ) * z ∈ S h := by
  have h0 : (0 : ℝ) < e := by exact_mod_cast he
  have h1 : ((e : ℂ) * z).im = e * z.im := by rw [← ofReal_natCast, im_ofReal_mul]
  refine ⟨by rw [h1]; exact mul_pos h0 hz.1, by rw [h1, mul_comm]; exact (lt_div_iff₀ h0).1 hz.2⟩

lemma div_mem {h : ℝ} {e : ℕ} (he : 0 < e) {z : ℂ} (hz : z ∈ S h) : z / e ∈ S (h / e) := by
  have h0 : (0 : ℝ) < e := by exact_mod_cast he
  have h1 : (z / (e : ℂ)).im = z.im / e := by rw [← ofReal_natCast, div_ofReal_im]
  exact ⟨by rw [h1]; exact div_pos hz.1 h0, by rw [h1]; exact div_lt_div_of_pos_right hz.2 h0⟩

/-- an annular cover through a map of strips -/
theorem ac_scale {K Y : Set ℂ} {P : ℂ → ℂ} {h h₁ : ℝ} {e : ℕ} {T R : ℂ → ℂ}
    (A : AC K Y P h₁) (hi : ∀ z ∈ S h₁, ∀ w ∈ S h₁, P z = P w → ∃ n : ℤ, w = z + n)
    (hh : 0 < h) (he : 0 < e) (t1 : DifferentiableOn ℂ T (S h₁))
    (t2 : MapsTo T (S h₁) (S h)) (t3 : ∀ z ∈ S h₁, T (z + 1) = T z + e)
    (r1 : MapsTo R (S h) (S h₁)) (r2 : ∀ w ∈ S h, T (R w) = w)
    (r3 : ∀ z ∈ S h₁, R (T z) = z)
    (tl : ∀ t > 0, ∃ δ > 0, ∀ z ∈ S h₁, z.im < δ → (T z).im < t)
    (rl : ∀ t > 0, ∃ δ > 0, ∀ z ∈ S h, z.im < δ → (R z).im < t) :
    AC K Y (fun z => P (R (e * z))) (h / e) :=
  by
  have h0 : (0 : ℝ) < e := by exact_mod_cast he
  have hc : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have ti : InjOn T (S h₁) := fun x hx y hy h => by rw [← r3 x hx, h, r3 y hy]
  have rd : DifferentiableOn ℂ R (S h) :=
    by
    obtain ⟨σ, s1, s2, s3, s4, s5⟩ := exists_inv (isOpen_S h₁) t1 ti
    have e1 : T '' S h₁ = S h :=
      Subset.antisymm (image_subset_iff.2 t2) fun w hw => ⟨R w, r1 hw, r2 w hw⟩
    rw [e1] at s2
    exact s2.congr fun w hw => by rw [← s5 (R w) (r1 hw), r2 w hw]
  have ri : InjOn R (S h) := fun x hx y hy h => by rw [← r2 x hx, h, r2 y hy]
  have hR : DifferentiableOn ℂ (fun z => R (e * z)) (S (h / e)) :=
    rd.comp (by fun_prop) fun z hz => mul_mem he hz
  have hRm : MapsTo (fun z => R (e * z)) (S (h / e)) (S h₁) := fun z hz =>
    r1 (mul_mem he hz)
  have hRi : InjOn (fun z => R (e * z)) (S (h / e)) := fun x hx y hy h =>
    mul_left_cancel₀ hc (ri (mul_mem he hx) (mul_mem he hy) h)
  have rp : ∀ w ∈ S h, R (w + e) = R w + 1 := fun w hw => by
    rw [← r3 (R w + 1) (CoverFacts.add_one_mem (r1 hw)), t3 _ (r1 hw), r2 w hw]
  have back : ∀ ζ ∈ S h₁, T ζ / e ∈ S (h / e) ∧ R (e * (T ζ / e)) = ζ := fun ζ hζ =>
    ⟨div_mem he (t2 hζ), by rw [mul_div_cancel₀ _ hc, r3 ζ hζ]⟩
  have imT : ∀ ζ : ℂ, (T ζ / (e : ℂ)).im = (T ζ).im / e := fun ζ => by
    rw [← ofReal_natCast, div_ofReal_im]
  have imM : ∀ z : ℂ, ((e : ℂ) * z).im = e * z.im := fun z => by
    rw [← ofReal_natCast, im_ofReal_mul]
  have tn : ∀ z ∈ S h₁, ∀ n : ℤ, T (z + n) = T z + n * e := fun z hz n => by
    exact_mod_cast per_int (f := T) (c := (e : ℂ)) t3 hz n
  refine
    ⟨by positivity, A.diff.comp hR hRm, fun z hz => A.maps (hRm hz), fun z hz => ?_,
      fun z hz => ?_, fun y hy => ?_, fun C hC g hg hgm y₀ hy₀ a ha h1 => ?_,
      fun O hO hKO => ?_, ?_, fun t ht => ?_⟩
  · have o := isOpen_S (h / e)
    have a1 := (hR.differentiableAt (o.mem_nhds hz)).hasDerivAt
    have a2 := (A.diff.differentiableAt ((isOpen_S h₁).mem_nhds (hRm hz))).hasDerivAt
    have a3 := (a2.comp z a1).deriv
    change deriv (P ∘ fun z => R (e * z)) z ≠ 0
    rw [a3];
    exact mul_ne_zero (A.deriv_ne _ (hRm hz)) (Koebe.deriv_ne_zero_of_injOn o hR hRi hz)
  · rw [mul_add, mul_one, rp _ (mul_mem he hz), A.period _ (hRm hz)]
  · obtain ⟨ζ, hζ, rfl⟩ := A.surj y hy
    exact ⟨_, (back ζ hζ).1, by rw [(back ζ hζ).2]⟩
  · obtain ⟨G, g1, g2, g3, g4⟩ := A.lift C hC g hg hgm y₀ hy₀ _ (hRm ha) h1
    refine
      ⟨fun y => T (G y) / e, (t1.continuousOn.comp g1 g2).div_const _, fun y hy =>
        (back _ (g2 hy)).1, fun y hy => by simp only; rw [(back _ (g2 hy)).2, g3 y hy], ?_⟩
    simp only; rw [g4, r2 _ (mul_mem he ha), mul_div_cancel_left₀ _ hc]
  · obtain ⟨ε, e1, e2⟩ := A.low O hO hKO
    obtain ⟨δ, d1, d2⟩ := rl ε e1
    refine ⟨δ / e, by positivity, fun z hz h1 => e2 _ (hRm hz) (d2 _ (mul_mem he hz) ?_)⟩
    rw [imM, mul_comm]; exact (lt_div_iff₀ h0).1 h1
  · refine ⟨1, one_pos, fun z hz w hw _ _ h1 => ?_⟩
    obtain ⟨n, hn⟩ := hi _ (hRm hz) _ (hRm hw) h1
    refine ⟨n, ?_⟩
    have h2 := congrArg T hn
    simp only at h2
    rw [r2 _ (mul_mem he hw), tn _ (hRm hz), r2 _ (mul_mem he hz)] at h2
    exact mul_left_cancel₀ hc (by rw [h2]; ring)
  · obtain ⟨δ, d1, d2⟩ := tl (t * e) (by positivity)
    obtain ⟨O, o1, o2, o3⟩ := A.onto δ d1
    refine ⟨O, o1, o2, fun u hu hu' => ?_⟩
    obtain ⟨ζ, hζ, h1, rfl⟩ := o3 u hu hu'
    exact
      ⟨_, (back ζ hζ).1, by rw [imT, div_lt_iff₀ h0]; exact d2 ζ hζ h1, by
        rw [(back ζ hζ).2]⟩

/-- a disk is the filled annular cover of itself, by a given cover -/
theorem filled_of_ac {U K : Set ℂ} {h : ℝ} {P : ℂ → ℂ} (hU : ∃ ψ a, Unif ψ U a)
    (hO : IsOpen U) (hc : IsConnected U) (hb : Bornology.IsBounded U) (hKU : K ⊆ U)
    (hK : IsCompact K) (hKc : IsConnected K) (hKf : IsPreconnected Kᶜ) (hKn : K.Nontrivial)
    (A : AC K (U \ K) P h) : Filled U K K h P U K id P :=
  { k_cpt := hK, k_conn := hKc, k_full := hKf, k_nt := hKn, k_sub := Subset.rfl, ac := A,
    disk := hU
    bdd := hb, sub := hKU, cpt := hK, conn := hKc, full := hKf, holo := differentiableOn_id,
    imm := fun z _ => by simp, maps := mapsTo_id _
    near := ⟨U, hO, hKU, Subset.rfl, injOn_id _⟩, img := image_id _,
    pre := inter_eq_right.2 hKU
    e_holo := A.diff, e_per := A.period,
    e_img := Subset.antisymm (image_subset_iff.2 A.maps) fun y hy => A.surj y hy
    e_inj :=
      ann hO hc hb
        (fun Q hQ hQc x hxQ hx => unif_hull hU hQc hQ hx (mem_connectedComponentIn hxQ)) hKU
        hK hKc hKf hKn A,
    e_lift := fun z _ => rfl, e_low := A.low }

section
variable {p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ}
  {A : Set ℂ} {h : ℝ} {Q : ℂ → ℂ}

/-- **The big cover.** -/
theorem big_cover (T : Tower p U C fs is) (hb : ∀ k, Bornology.IsBounded (U k))
    (hA : IsCompact A) (hAc : IsConnected A) (hAf : IsPreconnected Aᶜ) (hAn : A.Nontrivial)
    (hAU : A ⊆ U 0) (hcr : ∀ t, ∃ x ∈ U (t + 1), deriv (fs t) x = 0)
    (hcv : ∀ t, ∀ x ∈ U (t + 1), deriv (fs t) x = 0 → ft fs 0 (t + 1) x ∈ A)
    (hQ : AC A (U 0 \ A) Q h) (N : ℕ) :
    ∃ (e : ℕ) (E : ℂ → ℂ),
      0 < e ∧
        e ≤ 2 ^ N ∧
          AC (Pre U fs A N) (U N \ Pre U fs A N) E (h / e) ∧
            ∀ z ∈ S (h / e), ft fs 0 N (E z) = Q (e * z) :=
  by
  have F :=
    filled_of_ac (T.holes 0).unif (T.opn 0) (tw_conn T 0) (hb 0) hAU hA hAc hAf hAn hQ
  have b1 := pre_cpt T hA hAU N
  have b2 : IsConnected (Pre U fs A N) :=
    ⟨(pre_ntr T hAU hAn N).nonempty, pre_conn T hA hAc.isPreconnected hAU hcr hcv N⟩
  obtain ⟨h₁, P₁, F₁⟩ :=
    filled_self (T.opn N) (tw_conn T N) (hb N)
      (fun Q hQ hQc x hxQ hx =>
        unif_hull (T.holes N).unif hQc hQ hx (mem_connectedComponentIn hxQ))
      inter_subset_left b1 b2 (pre_full T hA hAf hAU N) (pre_ntr T hAU hAn N)
  obtain ⟨Gl, g1, g2, g3, -, S₁, d, t1, t2, t3, t4⟩ :=
    lift_filled (G := ft fs 0 N) (g₀ := ft fs 0 N) (N := U N) F F₁ (ft_diff T N)
      (fun z hz => ⟨ft_map T N hz.1, fun h => hz.2 ⟨hz.1, h⟩⟩) (T.opn N) inter_subset_left
      (ft_diff T N) (ft_map T N) fun z _ => rfl
  have LC :
    LiftC (U 0) A A h Q (U 0) A id Q (U N) (Pre U fs A N) (Pre U fs A N) h₁ P₁ (U N)
      (Pre U fs A N) id P₁ (ft fs 0 N) Gl S₁ d :=
    { F := F, F₁ := F₁, o₁ := (T.opn N).sdiff b1.isClosed,
      g_diff := (ft_diff T N).mono sdiff_subset, g_ne := ft_deriv T hcv N,
      g_cov := pre_cov T hA hAU hcv N, cont := g1.continuousOn, maps := g2, lift := g3
      core := fun z hz => by
        have := g3 z hz.1; simp only [id] at this; rw [this]
        exact hz.2
      t_diff := t1, t_maps := t2, t_lift := t3, t_add := t4 }
  obtain ⟨R, r1, r2, r3, r4⟩ := LC.strip_inv
  have hd := LC.d_ne r2 r3 r4
  have hh := hQ.h_pos
  have hh₁ := F₁.ac.h_pos
  have key : ∀ z ∈ S h₁, Q (S₁ z) = ft fs 0 N (P₁ z) := fun z hz => by
    rw [← t3 z hz]
    exact
      g3 _
        (F₁.ac.maps hz).1
          -- the map is low
  have tl : ∀ t > 0, ∃ δ > 0, ∀ z ∈ S h₁, z.im < δ → (S₁ z).im < t := fun t ht =>
    by
    obtain ⟨O, o1, o2, o3⟩ := hQ.onto t ht
    obtain ⟨δ, d1, d2⟩ :=
      F₁.ac.low (U N ∩ ft fs 0 N ⁻¹' O)
        ((ft_diff T N).continuousOn.isOpen_inter_preimage (T.opn N) o1) fun z hz =>
        ⟨hz.1, o2 hz.2⟩
    refine ⟨δ, d1, fun z hz h1 => ?_⟩
    obtain ⟨w, hw, h2, h3⟩ :=
      o3 (Q (S₁ z)) (by rw [key z hz]; exact (d2 z hz h1).2) (hQ.maps (t2 hz)).2
    obtain ⟨n, hn⟩ := F.e_inj w hw _ (t2 hz) h3
    rw [hn]; simpa using h2
  have hdpos : 0 < d := by
    rcases lt_trichotomy d 0 with h1 | h1 | h1
    · exfalso
      have hd' : (0 : ℝ) < -d :=
        by
        have : (d : ℝ) < 0 := by exact_mod_cast h1
        linarith
      have hdc : ((-d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
      have im1 : ∀ z, (S₁ z / ((-d : ℝ) : ℂ)).im = (S₁ z).im / (-d : ℝ) := fun z =>
        div_ofReal_im _ _
      refine
        no_reverse (J := fun z => S₁ z / ((-d : ℝ) : ℂ)) hh₁ (t1.div_const _)
          (fun z hz => by rw [im1]; exact div_pos (t2 hz).1 hd') (fun z hz => ?_)
          fun η hη => ?_
      · rw [t4 z hz, add_div]
        have : (d : ℂ) / ((-d : ℝ) : ℂ) = -1 := by rw [div_eq_iff hdc]; push_cast; ring
        rw [this]; ring
      · obtain ⟨δ, d1, d2⟩ := tl (η * -d) (by positivity)
        exact ⟨δ, d1, fun z hz h2 => by rw [im1, div_le_iff₀ hd']; exact (d2 z hz h2).le⟩
    · exact absurd h1 hd
    · exact h1
  obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le hdpos.le
  have he : 0 < e := by exact_mod_cast hdpos
  have hdeg :=
    LC.deg_le (N := U N) (m := 2 ^ N) (T.opn N) inter_subset_left fun w =>
      by
      refine
        (encard_le_encard
              (show {z ∈ U N | Gl z = w} ⊆ {z ∈ U N | ft fs 0 N z = w} from ?_)).trans
          (ft_two T N w)
      rintro z ⟨hz, rfl⟩; exact ⟨hz, (g3 z hz).symm⟩
  have hdeg' : e ≤ 2 ^ N :=
    by
    have : ((e : ℕ) : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := by simpa using hdeg
    exact_mod_cast this
  have rl : ∀ t > 0, ∃ δ > 0, ∀ z ∈ S h, z.im < δ → (R z).im < t := fun t ht =>
    by
    obtain ⟨m, m1, m2⟩ :=
      LC.inv_low r1 r3 r4 (e := min t (h₁ / 2)) (lt_min ht (by linarith))
        ((min_le_right _ _).trans_lt (by linarith))
    exact ⟨m, m1, fun z hz h1 => (m2 z hz h1).trans_le (min_le_left _ _)⟩
  refine
    ⟨e, fun z => P₁ (R (e * z)), he, hdeg',
      ac_scale F₁.ac F₁.e_inj hh he t1 t2 (fun z hz => by simpa using t4 z hz) r2 r3 r4 tl
        rl,
      fun z hz => ?_⟩
  simp only; rw [← key _ (r2 (mul_mem he hz)), r3 _ (mul_mem he hz)]

end

end MLC.Wy
