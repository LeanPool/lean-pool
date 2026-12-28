/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LitRenA
public import LeanPool.MandelbrotLocalConnectivity.RayLG

/-! # Pulling back a disk by a quadratic polynomial

First part of the proof of `LitRen.Mil00bS.pull` ([Mil00b, Lemma 8.1 and after]); see
notes-review/Pull-proof.md.

`Mod g W U φ ψ`: `ψ`, `φ` are Riemann maps of `W`, `U`, and `g(ψ t) = φ(t²)`.
* `Mod.closed`, `Mod.conn`, `Mod.three`, `Mod.onto`, `Mod.pre_conn`: the topology of `g : W → U`,
  a proper map of degree two;
* `Mod.first`: `f_c : f_c⁻¹(U) → U`, for `c ∈ U`;
* `Mod.step`: from `g : W → U` to `g ∘ f_c : W' → U`, `W'` a component of `f_c⁻¹(W)`, if `c ∉ W`. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.LitRen
open MLC.HC

/-- `g : W → U` in Riemann maps -/
structure Mod (g : ℂ → ℂ) (W U : Set ℂ) (φ ψ : ℂ → ℂ) : Prop where
  src : Unif ψ W (ψ 0)
  tgt : Unif φ U (φ 0)
  eq : ∀ t ∈ ball (0 : ℂ) 1, g (ψ t) = φ (t ^ 2)

namespace Mod
variable {g φ ψ : ℂ → ℂ} {W U : Set ℂ} {c : ℂ}

lemma sq_ball {t : ℂ} (h : t ∈ ball (0 : ℂ) 1) : t ^ 2 ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at h ⊢; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h two_ne_zero

lemma mem (h : Mod g W U φ ψ) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) : ψ t ∈ W :=
  h.src.image ▸ mem_image_of_mem _ ht

lemma ex (h : Mod g W U φ ψ) {z : ℂ} (hz : z ∈ W) : ∃ t ∈ ball (0 : ℂ) 1, ψ t = z := by
  rw [← h.src.image] at hz; exact hz

lemma maps (h : Mod g W U φ ψ) : MapsTo g W U := fun z hz => by
  obtain ⟨t, ht, rfl⟩ := h.ex hz
  rw [h.eq t ht, ← h.tgt.image]; exact mem_image_of_mem _ (sq_ball ht)

lemma isOpen (h : Mod g W U φ ψ) : IsOpen W := isOpen_unif h.src

/-- at most two preimages -/
lemma three (h : Mod g W U φ ψ) {a b d : ℂ} (ha : a ∈ W) (hb : b ∈ W) (hd : d ∈ W)
    (hab : a ≠ b) (e : g a = g b) (e' : g d = g a) : d = a ∨ d = b :=
  by
  obtain ⟨s, hs, rfl⟩ := h.ex ha; obtain ⟨u, hu, rfl⟩ := h.ex hb;
  obtain ⟨v, hv, rfl⟩ := h.ex hd
  rw [h.eq s hs, h.eq u hu] at e; rw [h.eq v hv, h.eq s hs] at e'
  have e1 := h.tgt.inj (sq_ball hs) (sq_ball hu) e
  have e2 := h.tgt.inj (sq_ball hv) (sq_ball hs) e'
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e1 with e1 | e1
  · exact absurd (by rw [e1]) hab
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with e2 | e2
    · exact Or.inl (by rw [e2])
    · exact Or.inr (by rw [e2, e1, neg_neg])

/-- the critical value has one preimage -/
lemma one (h : Mod g W U φ ψ) {z : ℂ} (hz : z ∈ W) (e : g z = φ 0) : z = ψ 0 := by
  obtain ⟨s, hs, rfl⟩ := h.ex hz
  rw [h.eq s hs] at e
  have := h.tgt.inj (sq_ball hs) (mem_ball_self one_pos) e
  rw [pow_eq_zero_iff two_ne_zero] at this; rw [this]

lemma closed (h : Mod g W U φ ψ) (hg : Continuous g) {z : ℂ} (hz : z ∈ closure W)
    (hz' : g z ∈ U) : z ∈ W :=
  by
  obtain ⟨χ, hχ, hm, hl, hr⟩ := h.src.exists_inv
  obtain ⟨χ', hχ', hm', hl', hr'⟩ := h.tgt.exists_inv
  have key : ∀ z ∈ W, χ z ^ 2 = χ' (g z) := fun z hz =>
    by
    have := h.eq _ (hm hz); rw [hr z hz] at this
    rw [this, hl' _ (sq_ball (hm hz))]
  obtain ⟨ρ, hρ, hρ1⟩ := exists_between (mem_ball_zero_iff.1 (hm' hz'))
  have hρ0 : 0 < ρ := (norm_nonneg _).trans_lt hρ
  have hO : IsOpen (U ∩ χ' ⁻¹' ball 0 ρ) :=
    hχ'.continuousOn.isOpen_inter_preimage (isOpen_unif h.tgt) isOpen_ball
  have hzO : z ∈ g ⁻¹' (U ∩ χ' ⁻¹' ball 0 ρ) := ⟨hz', mem_ball_zero_iff.2 hρ⟩
  have h4 : z ∈ closure (W ∩ g ⁻¹' (U ∩ χ' ⁻¹' ball 0 ρ)) :=
    by
    rw [mem_closure_iff_nhds] at hz ⊢
    intro N hN
    obtain ⟨x, ⟨h5, h6⟩, h7⟩ := hz _ (inter_mem hN ((hO.preimage hg).mem_nhds hzO))
    exact ⟨x, h5, h7, h6⟩
  have hs : closedBall (0 : ℂ) √ρ ⊆ ball 0 1 :=
    closedBall_subset_ball (by rw [Real.sqrt_lt' one_pos]; simpa using hρ1)
  have h5 : IsCompact (ψ '' closedBall 0 √ρ) :=
    (isCompact_closedBall _ _).image_of_continuousOn (h.src.diff.continuousOn.mono hs)
  have h6 : W ∩ g ⁻¹' (U ∩ χ' ⁻¹' ball 0 ρ) ⊆ ψ '' closedBall 0 √ρ :=
    by
    rintro x ⟨hx, -, hx'⟩
    refine ⟨χ x, mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le ?_), hr x hx⟩
    rw [← norm_pow, key x hx]; exact (mem_ball_zero_iff.1 hx').le
  obtain ⟨t, ht, rfl⟩ := closure_minimal h6 h5.isClosed h4
  exact h.mem (hs ht)

/-- a connected set that `g` maps into `U` and that meets `W` lies in `W` -/
lemma conn (h : Mod g W U φ ψ) (hg : Continuous g) {A : Set ℂ} (hA : IsPreconnected A)
    (hAU : MapsTo g A U) (hne : (A ∩ W).Nonempty) : A ⊆ W :=
  hA.subset_of_closure_inter_subset h.isOpen hne fun _ hw => h.closed hg hw.1 (hAU hw.2)

/-- **Each component of the preimage of a connected open set `D` maps onto `D`.** -/
theorem onto (h : Mod g W U φ ψ) {D : Set ℂ} (hD : IsOpen D) (hDc : IsPreconnected D)
    (hDU : D ⊆ U) {z b : ℂ} (hz : z ∈ W) (hzD : g z ∈ D) (hb : b ∈ D) :
    ∃ C : Set ℂ, IsPreconnected C ∧ C ⊆ W ∧ MapsTo g C D ∧ z ∈ C ∧ ∃ x ∈ C, g x = b := by
  obtain ⟨χ', hχ', hm', hl', hr'⟩ := h.tgt.exists_inv
  set E : Set ℂ := χ' '' D with hE
  have hEb : E ⊆ ball 0 1 := by rintro _ ⟨x, hx, rfl⟩; exact hm' (hDU hx)
  have hEe : E = ball 0 1 ∩ φ ⁻¹' D := by
    ext s; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨hm' (hDU hx), by rw [mem_preimage, hr' x (hDU hx)]; exact hx⟩
    · rintro ⟨h1, h2⟩; exact ⟨φ s, h2, hl' s h1⟩
  have hEo : IsOpen E := by rw [hEe]; exact
      h.tgt.diff.continuousOn.isOpen_inter_preimage isOpen_ball hD
  have hEc : IsPreconnected E := hDc.image _ (hχ'.continuousOn.mono hDU)
  set N : Set ℂ := (fun t : ℂ => t ^ 2) ⁻¹' E with hN
  have hNo : IsOpen N := hEo.preimage (by fun_prop)
  have hNb : N ⊆ ball 0 1 := fun t ht => by
    have h1 := mem_ball_zero_iff.1 (hEb ht)
    rw [norm_pow] at h1
    rw [mem_ball_zero_iff]; exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rwa [one_pow])
  obtain ⟨t₀, ht₀, rfl⟩ := h.ex hz
  have ht₀N : t₀ ∈ N := by
    change t₀ ^ 2 ∈ E
    rw [hEe]; exact ⟨sq_ball ht₀, by rw [mem_preimage, ← h.eq _ ht₀]; exact hzD⟩
  set C := connectedComponentIn N t₀ with hC
  have hCo : IsOpen C := hNo.connectedComponentIn
  have hCN : C ⊆ N := connectedComponentIn_subset _ _
  have hsq : IsOpenMap fun t : ℂ => t ^ 2 := by
    have h1 := RayL.f_open 0
    have h2 : f 0 = fun t : ℂ => t ^ 2 := funext fun t => by simp [f]
    rwa [h2] at h1
  -- the image of the component
  have hall : E ⊆ (fun t : ℂ => t ^ 2) '' C := by
    refine hEc.subset_of_closure_inter_subset (hsq C hCo) ⟨_, ht₀N, _, mem_connectedComponentIn
        ht₀N, rfl⟩ ?_
    rintro s ⟨hs, hsE⟩
    have hcomp : IsCompact (closure C) := (isBounded_ball.subset (hCN.trans hNb)).isCompact_closure
    have h1 : (fun t : ℂ => t ^ 2) '' C ⊆ (fun t : ℂ => t ^ 2) '' closure C := image_mono
        subset_closure
    obtain ⟨v, hv, rfl⟩ := closure_minimal h1 (hcomp.image (by fun_prop)).isClosed hs
    have hvN : v ∈ N := hsE
    refine ⟨v, ?_, rfl⟩
    have h2 : IsPreconnected (insert v C) := isPreconnected_connectedComponentIn.subset_closure
        (subset_insert _ _) (insert_subset hv subset_closure)
    exact h2.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn ht₀N))
        (insert_subset hvN hCN) (mem_insert _ _)
  have hCb : C ⊆ ball 0 1 := hCN.trans hNb
  refine ⟨ψ '' C, isPreconnected_connectedComponentIn.image _ (h.src.diff.continuousOn.mono hCb),
      ?_, ?_, ⟨t₀, mem_connectedComponentIn ht₀N, rfl⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩; exact h.mem (hCb ht)
  · rintro _ ⟨t, ht, rfl⟩
    have h1 : t ^ 2 ∈ E := hCN ht
    rw [hEe] at h1
    rw [h.eq _ (hCb ht)]; exact h1.2
  · obtain ⟨t, ht, h1⟩ := hall (mem_image_of_mem χ' hb)
    refine ⟨ψ t, ⟨t, ht, rfl⟩, ?_⟩
    simp only at h1
    rw [h.eq _ (hCb ht), h1, hr' b (hDU hb)]

/-- **The preimage of a connected open set that contains the critical value is connected.**
-/
theorem pre_conn (h : Mod g W U φ ψ) {D : Set ℂ} (hD : IsOpen D) (hDc : IsPreconnected D)
    (hDU : D ⊆ U) (h0 : φ 0 ∈ D) : IsPreconnected (W ∩ g ⁻¹' D) :=
  by
  refine isPreconnected_of_forall (ψ 0) fun z hz => ?_
  obtain ⟨C, c1, c2, c3, c4, x, hx, hx'⟩ := h.onto hD hDc hDU hz.1 hz.2 h0
  exact ⟨C, fun w hw => ⟨c2 hw, c3 hw⟩, by rw [← h.one (c2 hx) hx']; exact hx, c4, c1⟩

/-! ## The chain -/

lemma simply_b : IsSimplyConnected (ball (0 : ℂ) 1) :=
  by
  have : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  exact (inferInstance : SimplyConnectedSpace (ball (0 : ℂ) 1))

/-- a holomorphic square root on the unit disk -/
lemma sqrt_ball {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (h0 : ∀ t ∈ ball (0 : ℂ) 1, h t ≠ 0) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball 0 1) ∧ ∀ t ∈ ball (0 : ℂ) 1, s t ^ 2 = h t :=
  by
  obtain ⟨s, hs, hs2⟩ :=
    Complex.exists_continuousOn_pow_eq simply_b isOpen_ball hh.continuousOn
      (by rintro ⟨z, hz, h1⟩; exact h0 z hz h1) two_ne_zero
  exact ⟨s, root_diff isOpen_ball hs hh (fun z _ => hs2 z) h0, fun t _ => hs2 t⟩

/-- `f_c` over a disk that contains `c` -/
theorem first (hφ : Unif φ U c) : ∃ ψ, Mod (f c) (f c ⁻¹' U) U φ ψ :=
  by
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set q : ℂ → ℂ := fun s => φ s - c with hq
  have hqd : DifferentiableOn ℂ q (ball 0 1) := hφ.diff.sub_const c
  have hq0 : q 0 = 0 := by simp [hq, hφ.zero]
  have hsd : DifferentiableOn ℂ (dslope q 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds b0)).2 hqd
  have hse : ∀ s, s * dslope q 0 s = φ s - c := fun s => by
    have := sub_smul_dslope q 0 s; rw [sub_zero, hq0, sub_zero, smul_eq_mul] at this; exact this
  have hs0 : ∀ s ∈ ball (0 : ℂ) 1, dslope q 0 s ≠ 0 := fun s hs h1 =>
    by
    have h2 := hse s; rw [h1, mul_zero] at h2
    have h3 : s = 0 := hφ.inj hs b0 (by rw [hφ.zero]; linear_combination -h2)
    rw [h3, dslope_same] at h1
    have h4 : deriv q 0 = deriv φ 0 := by simp [hq]
    exact Koebe.deriv_ne_zero_of_injOn isOpen_ball hφ.diff hφ.inj b0 (h4 ▸ h1)
  obtain ⟨τ, hτ, hτ2⟩ := sqrt_ball hsd hs0
  set ψ : ℂ → ℂ := fun t => t * τ (t ^ 2) with hψ
  have h2 : ∀ t ∈ ball (0 : ℂ) 1, ψ t ^ 2 = φ (t ^ 2) - c := fun t ht => by
    rw [hψ, mul_pow, hτ2 _ (sq_ball ht), hse]
  have hneg : ∀ t, ψ (-t) = -ψ t := fun t => by simp only [hψ, neg_sq]; ring
  have hz : ∀ t ∈ ball (0 : ℂ) 1, ψ t = 0 → t = 0 := fun t ht h3 =>
    by
    have h4 := h2 t ht
    rw [h3, zero_pow two_ne_zero] at h4
    have := hφ.inj (sq_ball ht) b0 (by rw [hφ.zero]; linear_combination -h4)
    exact (pow_eq_zero_iff two_ne_zero).1 this
  refine
    ⟨ψ,
      ⟨differentiableOn_id.mul (hτ.comp (by fun_prop) fun t ht => sq_ball ht),
        fun a ha b hb e => ?_, ?_, rfl⟩,
      by rw [hφ.zero]; exact hφ, fun t ht => ?_⟩
  · have h3 := h2 a ha; rw [e, h2 b hb] at h3
    have h4 := hφ.inj (sq_ball hb) (sq_ball ha) (by linear_combination h3)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h5 | h5
    · exact h5.symm
    · rw [h5, hneg] at e
      have h6 := hz a ha (self_eq_neg.1 e)
      rw [h5, h6, neg_zero]
  · ext z; constructor
    · rintro ⟨t, ht, rfl⟩
      change ψ t ^ 2 + c ∈ U
      rw [h2 t ht, sub_add_cancel, ← hφ.image]; exact mem_image_of_mem _ (sq_ball ht)
    · intro hzU
      have hzU : z ^ 2 + c ∈ U := hzU
      rw [← hφ.image] at hzU
      obtain ⟨s, hs, hs'⟩ := hzU
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq s (n := 2) two_pos
      have htb : t ∈ ball (0 : ℂ) 1 :=
        by
        rw [← ht, mem_ball_zero_iff, norm_pow] at hs
        rw [mem_ball_zero_iff];
        exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rwa [one_pow])
      have h3 : ψ t ^ 2 = z ^ 2 := by rw [h2 t htb, ht, hs']; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
      · exact ⟨t, htb, h4⟩
      · exact ⟨-t, by simpa using htb, by rw [hneg, h4, neg_neg]⟩
  · change ψ t ^ 2 + c = _
    rw [h2 t ht, sub_add_cancel]

/-- one more step back, along `x ↦ f_c(x) ∈ W` -/
theorem step (h : Mod g W U φ ψ) (hc : c ∉ W) {x : ℂ} (hx : f c x ∈ W) :
    ∃ W' ψ', Mod (g ∘ f c) W' U φ ψ' ∧ x ∈ W' ∧ MapsTo (f c) W' W :=
  by
  obtain ⟨s, hs, hs2⟩ :=
    sqrt_ball (h := fun t => ψ t - c) (h.src.diff.sub_const c) fun t ht h1 =>
      hc
        (by rw [← sub_eq_zero.1 h1]; exact h.mem ht)
          -- for each sign
  have key :
    ∀ σ : ℂ,
      σ ^ 2 = 1 →
        Mod (g ∘ f c) ((fun t => σ * s t) '' ball 0 1) U φ (fun t => σ * s t) ∧
          MapsTo (f c) ((fun t => σ * s t) '' ball 0 1) W :=
    fun σ hσ =>
    by
    have h1 : ∀ t ∈ ball (0 : ℂ) 1, f c (σ * s t) = ψ t := fun t ht =>
      by
      change (σ * s t) ^ 2 + c = ψ t
      rw [mul_pow, hσ, one_mul, hs2 t ht, sub_add_cancel]
    refine
      ⟨⟨⟨hs.const_mul σ, fun a ha b hb e => h.src.inj ha hb ?_, rfl, rfl⟩, h.tgt,
          fun t ht => ?_⟩,
        ?_⟩
    · rw [← h1 a ha, ← h1 b hb]; exact congrArg _ e
    · change g (f c (σ * s t)) = _
      rw [h1 t ht, h.eq t ht]
    · rintro _ ⟨t, ht, rfl⟩; simp only; rw [h1 t ht]; exact h.mem ht
  obtain ⟨t, ht, e⟩ := h.ex hx
  have h1 : x ^ 2 = s t ^ 2 := by rw [hs2 t ht, e]; simp only [f]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
  · exact
      ⟨_, _, (key 1 (one_pow 2)).1, ⟨t, ht, by simp only; rw [one_mul, h2]⟩,
        (key 1 (one_pow 2)).2⟩
  · exact
      ⟨_, _, (key (-1) (by norm_num)).1, ⟨t, ht, by simp only; rw [h2]; ring⟩,
        (key (-1) (by norm_num)).2⟩

end Mod
end MLC.LitRen
