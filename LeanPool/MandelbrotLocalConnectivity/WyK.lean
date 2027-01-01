/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WxC
public import LeanPool.MandelbrotLocalConnectivity.WyG

/-!
# The Wave Lemma, part K: the inclusion in the strips

`T` is a full continuum in the bush, `Tn k` its copy in `U k`. `ι^N : U N → U 0` maps `Tn N` to
`Tn 0`, and is injective near it.

* `tn_copy`: `Tn k` is a full continuum.
* `incl`: **the cover `P` of `U N ∖ Tn N`, and the map of strips `χ` with `Q ∘ χ = ι^N ∘ P`**, as
  in part G.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real ENNReal

namespace MLC.Wy
open MLC.Funnel MLC.Tw MLC.Fl MLC.CoverFacts MLC.CanonProof

/-- the copy of `T` in `U k` -/
def Tn (Y : ℕ → Set ℂ) (pr : ℕ → ℂ → ℂ) (T : Set ℂ) (k : ℕ) : Set ℂ := Y k ∩ pr k ⁻¹' T

section
variable {F : ℂ → ℂ} {V 𝔅 : Set ℂ} {b₀ c₀ : ℂ} {p : ℕ} [NeZero p] {C : ZMod p → Set ℂ}
  {U Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ} {T : Set ℂ}

lemma tn_copy (X : TowerX F V 𝔅 b₀ c₀ p C U Y pr fs is) (hB : MapsTo F 𝔅 𝔅)
    (hT : IsCompact T) (hTc : IsConnected T) (hTf : IsPreconnected Tᶜ) (hTn : T.Nontrivial)
    (hTY : T ⊆ Yk F 𝔅 b₀ 0) (k : ℕ) :
    IsCompact (Tn Y pr T k) ∧
      IsConnected (Tn Y pr T k) ∧
        IsPreconnected (Tn Y pr T k)ᶜ ∧
          (Tn Y pr T k).Nontrivial ∧ pr k '' (Tn Y pr T k) = T :=
  by
  obtain ⟨h, P, E, W⟩ := X.proj.cover k
  exact W.copy (hTY.trans (Wv.yk_le hB k)) hT hTc hTf hTn

lemma tn_sub (X : TowerX F V 𝔅 b₀ c₀ p C U Y pr fs is) (k : ℕ) : Tn Y pr T k ⊆ U k :=
  inter_subset_left.trans (X.y_sub k)

lemma pr_is (X : TowerX F V 𝔅 b₀ c₀ p C U Y pr fs is) (k : ℕ) :
    ∀ z ∈ U k, pr 0 (ft is 0 k z) = pr k z := by
  induction k with
  | zero => exact fun z _ => rfl
  | succ k ih =>
    intro z hz
    rw [ft_succ, zero_add, ih _ ((X.tower.i_imm k).maps hz), X.proj.pi k z hz]

/-- a point of `U k` over `T` is in the copy -/
lemma tn_mem (X : TowerX F V 𝔅 b₀ c₀ p C U Y pr fs is) (hB : MapsTo F 𝔅 𝔅)
    (hTY : T ⊆ Yk F 𝔅 b₀ 0) (k : ℕ) {z : ℂ} (hz : z ∈ U k) (h : pr k z ∈ T) :
    z ∈ Tn Y pr T k := by
  obtain ⟨_, P, E, W⟩ := X.proj.cover k
  exact ⟨W.mem_k hz (W.k_sub (Wv.yk_le hB k (hTY h))), h⟩

theorem imm_tn (X : TowerX F V 𝔅 b₀ c₀ p C U Y pr fs is) (hB : MapsTo F 𝔅 𝔅)
    (hT : IsCompact T) (hTc : IsConnected T) (hTf : IsPreconnected Tᶜ) (hTn : T.Nontrivial)
    (hTY : T ⊆ Yk F 𝔅 b₀ 0) (N : ℕ) :
    Imm (U N) (fun _ : Unit => Tn Y pr T N) (U 0) (fun _ => Tn Y pr T 0) (ft is 0 N) :=
  by
  have I := X.tower.imm 0 N
  rw [zero_add] at I
  have pre : ∀ z ∈ U N, ft is 0 N z ∈ Tn Y pr T 0 ↔ z ∈ Tn Y pr T N := fun z hz =>
    ⟨fun h => tn_mem X hB hTY N hz (by rw [← pr_is X N z hz]; exact h.2), fun h =>
      tn_mem X hB hTY 0 (I.maps hz) (by rw [pr_is X N z hz]; exact h.2)⟩
  refine
    ⟨I.holo, I.maps, I.imm, fun _ =>
      Subset.antisymm (fun z hz => (pre z hz.1).1 hz.2) fun z hz =>
        ⟨tn_sub X N hz, (pre z (tn_sub X N hz)).2 hz⟩,
      fun _ => Subset.antisymm ?_ fun w hw => ?_, fun _ => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact (pre z (tn_sub X N hz)).2 hz
  · obtain ⟨-, -, -, -, h5⟩ := tn_copy X hB hT hTc hTf hTn hTY N
    have h6 : pr 0 w ∈ pr N '' Tn Y pr T N := h5.symm ▸ hw.2
    obtain ⟨z, hz, e⟩ := h6
    obtain ⟨_, P, E, W⟩ := X.proj.cover 0
    have hzU := tn_sub X N hz
    exact ⟨z, hz, W.inj_k ((pre z hzU).2 hz).1 hw.1 (by rw [pr_is X N z hzU, e])⟩
  · obtain ⟨_, P, E, W⟩ := X.proj.cover N
    obtain ⟨O, o1, o2, o3, o4⟩ := W.near
    exact
      ⟨O, o1, inter_subset_left.trans o2, o3, fun x hx y hy e =>
        o4 hx hy (by rw [← pr_is X N x (o3 hx), ← pr_is X N y (o3 hy), e])⟩

/-- **The inclusion in the strips.** -/
theorem incl {U' K' U K : Set ℂ} {g : ℂ → ℂ} {P Q : ℂ → ℂ} {h h' : ℝ}
    (I : Imm U' (fun _ : Unit => K') U (fun _ => K) g) (hP : AC K' (U' \ K') P h')
    (hQ : AC K (U \ K) Q h) (hU : IsOpen U')
    (iP : ∀ z ∈ S h', ∀ w ∈ S h', P z = P w → ∃ n : ℤ, w = z + n)
    (iQ : ∀ z ∈ S h, ∀ w ∈ S h, Q z = Q w → ∃ n : ℤ, w = z + n) :
    ∃ χ β, Cm χ h' h β ∧ (∀ x, β (x + 1) = β x + 1) ∧ ∀ z ∈ S h', Q (χ z) = g (P z) :=
  by
  obtain ⟨χ, β, H, e⟩ :=
    I.exists_lift (i := ()) (P := Q) (P' := P) (h := h) (h' := h')
      (by rw [iUnion_const]; exact hP) (by rw [iUnion_const]; exact hQ)
  have hh := hP.h_pos
  have hint : ∀ z ∈ S h', ∀ n : ℤ, χ (z + n) = χ z + n := fun z hz n => by
    simpa using per_int (f := χ) (c := 1) H.hol.period hz n
  obtain ⟨O, o1, o2, o3, o4⟩ := I.near ()
  obtain ⟨ε, e1, e2⟩ := hP.low O o1 o2
  set ε' := min ε (h' / 2) with hε'
  have hε0 : 0 < ε' := lt_min e1 (by linarith)
  obtain ⟨W, w1, w2, w3⟩ := hP.onto ε' hε0
  have hgo : IsOpen (g '' (O ∩ W)) :=
    Chains.open_image (I.holo.mono o3) o4 (o1.inter w1) inter_subset_left
  obtain ⟨δ, d1, d2⟩ :=
    hQ.low _ hgo (by have := I.img (); rw [← this]; exact image_mono (subset_inter o2 w2))
  refine
    ⟨χ, β,
      ⟨⟨hh, hQ.h_pos, H.hol.diff, H.hol.maps, H.lim⟩, fun z hz h0 => ?_, H.hol.period, ε',
        hε0, δ, d1, (min_le_right _ _).trans_lt (by linarith), fun z hz w hw h1 => ?_,
        fun w hw h1 => ?_⟩,
      H.per, e⟩
  · have a1 := (H.hol.diff.differentiableAt ((isOpen_S h').mem_nhds hz)).hasDerivAt
    have a2 :=
      (hQ.diff.differentiableAt ((isOpen_S h).mem_nhds (H.hol.maps _ hz))).hasDerivAt
    have a3 := (hP.diff.differentiableAt ((isOpen_S h').mem_nhds hz)).hasDerivAt
    have a4 := (I.holo.differentiableAt (hU.mem_nhds (hP.maps hz).1)).hasDerivAt
    have a5 : (fun z => Q (χ z)) =ᶠ[𝓝 z] fun z => g (P z) := by
      filter_upwards [(isOpen_S h').mem_nhds hz] with x hx using e x hx
    have a6 := a5.deriv_eq
    have a7 : deriv (fun z => Q (χ z)) z = _ := (a2.comp z a1).deriv
    have a8 : deriv (fun z => g (P z)) z = _ := (a4.comp z a3).deriv
    rw [a7, a8, h0, mul_zero] at a6
    exact mul_ne_zero (I.imm _ (hP.maps hz).1) (hP.deriv_ne z hz) a6.symm
  · have b1 : P z = P w :=
      o4 (e2 z hz.1 (hz.2.trans_le (min_le_left _ _)))
        (e2 w hw.1 (hw.2.trans_le (min_le_left _ _))) (by rw [← e z hz.1, ← e w hw.1, h1])
    obtain ⟨n, hn⟩ := iP z hz.1 w hw.1 b1
    rw [hn, hint z hz.1] at h1
    have : (n : ℂ) = 0 := by linear_combination -h1
    rw [hn, this, add_zero]
  · obtain ⟨u, ⟨hu, hu'⟩, h2⟩ := d2 w hw h1
    obtain ⟨z, hz, h3, rfl⟩ :=
      w3 u hu' fun h =>
        (hQ.maps hw).2
          (by rw [← h2]; have := I.img (); rw [← this]; exact mem_image_of_mem _ h)
    rw [← e z hz] at h2
    obtain ⟨n, hn⟩ := iQ _ (H.hol.maps _ hz) w hw h2
    exact ⟨z + n, CanonProof.add_mem hz n, by simpa using h3, by rw [hint z hz, hn]⟩

end

end MLC.Wy
