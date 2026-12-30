/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuS
public import LeanPool.MandelbrotLocalConnectivity.ReI
public import LeanPool.MandelbrotLocalConnectivity.PtZR

/-! # The pieces of `Re.Side`: open, connected, and the last part of the paths `σ`

For the paths `τ`, `σ` of `Re.Side` (`notes-review/PartB-blueprint.md`, section 8).
* `Side₀.tau_set`, `Side₀.sig_set`: **the sets of `τ_bdd`, `σ_bdd` are open, preconnected, and
  their complements have more than one point** (what `Bus.bdd_of` needs);
* `Side₀.low_iff`, `Side₀.high`: these sets in the exterior coordinates `Θ`;
* `Jn O L a b`: `a`, `b` are joined in `O` by a path of bounded class (`Bus.Bp`); `jn_seg`: images
  of segments;
* `jn_ring`: a univalent disk less a small round disk around the center: two points that are not
  close to the boundary are joined with a bound that depends on the size only;
* `Fam.hole_path`: **from the exterior curve of a bush to the round hole around `f^κ(0)`, with one
  bound for all bushes**. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.ArmLoop hiding cat
open MLC.Funnel MLC.Cusp MLC.Rd MLC.PBw MLC.Re MLC.Bus
open MLC.Annul (Ext)
open MLC.CoverFacts (AC)

noncomputable section
namespace MLC.Pt

/-! ## 1. The sets of the pieces -/

/-- an open connected set less finitely many full continua -/
theorem holes {O : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O) {I : Set ℕ}
    (hI : I.Finite) (hne : I.Nonempty) {T : ℕ → Set ℂ}
    (h1 :
      ∀ i ∈ I,
        IsCompact (T i) ∧ IsConnected (T i) ∧ IsPreconnected (T i)ᶜ ∧ (T i).Nontrivial)
    (hs : ∀ i ∈ I, T i ⊆ O) (h2 : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (T i) (T j)) :
    IsOpen {z | z ∈ O ∧ ∀ i ∈ I, z ∉ T i} ∧
      IsPreconnected {z | z ∈ O ∧ ∀ i ∈ I, z ∉ T i} ∧
        {z | z ∈ O ∧ ∀ i ∈ I, z ∉ T i}ᶜ.Nontrivial :=
  by
  have := hI.to_subtype
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  have eq : {z | z ∈ O ∧ ∀ i ∈ I, z ∉ T i} = O \ ⋃ j : Fin k, T (e.symm j) :=
    by
    ext z
    simp only [mem_ofPred_eq, Set.mem_sdiff, mem_iUnion, not_exists]
    exact
      and_congr_right fun _ =>
        ⟨fun h j => h _ (e.symm j).property, fun h i hi => by simpa using h (e ⟨i, hi⟩)⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [eq];
    exact hO.sdiff (isClosed_iUnion_of_finite fun j => (h1 _ (e.symm j).property).1.isClosed)
  · rw [eq]
    refine
      conn_sdiffs hO hc (fun j => ?_) fun i j hij =>
        h2 _ (e.symm i).property _ (e.symm j).property fun h => hij (e.symm.injective
            (Subtype.ext h))
    obtain ⟨a1, a2, a3, a4⟩ := h1 _ (e.symm j).property
    exact ⟨a1, a2, a3, a4, hs _ (e.symm j).property⟩
  · obtain ⟨i, hi⟩ := hne
    exact (h1 i hi).2.2.2.mono fun z hz h => h.2 i hi hz

/-- a round disk -/
lemma round_facts (a : ℂ) {s : ℝ} (hs : 0 < s) :
    IsCompact (closedBall a s) ∧
      IsConnected (closedBall a s) ∧
        IsPreconnected (closedBall a s)ᶜ ∧ (closedBall a s).Nontrivial :=
  by
  refine
    ⟨isCompact_closedBall _ _, isConnected_closedBall hs.le,
      (Sides.compl_closedBall a s).isPreconnected,
      nontrivial_of_mem_mem_ne (x := a) (y := a + s) (mem_closedBall_self hs.le)
        (by simp [abs_of_pos hs]) fun h => ?_⟩
  have : (s : ℂ) = 0 := by simpa using h
  exact hs.ne' (by exact_mod_cast this)

namespace Side₀
variable {c : ℂ} {n : ℕ → ℕ} {l : ℕ} {s r Λ R δ₀ : ℝ} {φ : ℕ → ℕ → ℂ → ℂ}
  (Q : Side₀ c n l s r Λ R δ₀ φ)
include Q

lemma big_set (hΛ : 0 < Λ) (j i : ℕ) :
    IsOpen {z | Λ * ‖Q.χ j i z‖ < r} ∧ IsPreconnected {z | Λ * ‖Q.χ j i z‖ < r} :=
  by
  refine ⟨isOpen_lt (continuous_const.mul (Q.χ j i).continuous.norm) continuous_const, ?_⟩
  have e : {z | Λ * ‖Q.χ j i z‖ < r} = (Q.χ j i).symm '' ball 0 (r / Λ) := by
    rw [(Q.χ j i).image_symm]; ext z; simp [lt_div_iff₀ hΛ, mul_comm]
  rw [e];
  exact
    (convex_ball (0 : ℂ) _).isPreconnected.image _ (Q.χ j i).symm.continuous.continuousOn

/-- **the set of `τ_bdd`** -/
theorem tau_set (F : ∀ k, n k ∣ n (k + 1) ∧ 0 < n k) (hr : 1 < r) (hΛ : 1 ≤ Λ) {j i : ℕ}
    (hi : i < n (l * j)) {O : Set ℂ}
    (hO :
      O =
        {z |
          Λ * ‖Q.χ j i z‖ < r ∧
            ∀ i' < n (l * (j + 1)), i' % n (l * j) = i → 1 / r < ‖Q.χ (j + 1) i' z‖}) :
    IsOpen O ∧ IsPreconnected O ∧ Oᶜ.Nontrivial :=
  by
  have r0 : 0 < 1 / r := by positivity
  have r1 : 1 / r < 1 := (div_lt_one (by linarith)).2 hr
  have hd : ∀ k, n (l * j) ≤ n (l * j + k) := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (Nat.le_of_dvd (F _).2 (F _).1)
  obtain ⟨b1, b2⟩ := Q.big_set (by linarith) j i
  have H :=
    holes b1 b2 (I := {i' | i' < n (l * (j + 1)) ∧ i' % n (l * j) = i})
      ((finite_Iio (n (l * (j + 1)))).subset fun _ h => h.1)
      ⟨i, hi.trans_le (hd l), Nat.mod_eq_of_lt hi⟩ (T := fun i' =>
      {z | ‖Q.χ (j + 1) i' z‖ ≤ 1 / r}) (fun i' _ => cball_facts _ r0) (fun i' h z hz => ?_)
      fun i' h i'' h' hne => disjoint_left.2 fun z hz hz' => ?_
  · have e :
      O =
        {z |
          z ∈ {z | Λ * ‖Q.χ j i z‖ < r} ∧
            ∀ i' ∈ {i' | i' < n (l * (j + 1)) ∧ i' % n (l * j) = i},
              z ∉ {z | ‖Q.χ (j + 1) i' z‖ ≤ 1 / r}} :=
      by rw [hO]; ext z; simp [not_le]
    rw [e]; exact H
  · have := Q.nest j i' h.1 z (lt_of_le_of_lt hz (r1.trans hr))
    rw [h.2] at this; exact this.trans_lt (r1.trans hr)
  · have h3 := Q.sib (j + 1) i' h.1 i'' h'.1 hne z (lt_of_le_of_lt hz (r1.trans hr))
    have h4 : ‖Q.χ (j + 1) i'' z‖ ≤ 1 / r := hz'
    linarith

/-- **the set of `σ_bdd`** -/
theorem sig_set (F : ∀ k, n k ∣ n (k + 1) ∧ 0 < n k) (hr : 1 < r) (hΛ : 1 ≤ Λ) {j i : ℕ}
    (hi : i < n (l * j)) {O : Set ℂ}
    (hO :
      O =
        {z |
          Λ * ‖Q.χ j i z‖ < r ∧
            ∀ κ ∈ Icc 1 (n (l * j + 1)), κ % n (l * j) = i → Q.ρ j κ / r < ‖z - pt c κ‖}) :
    IsOpen O ∧ IsPreconnected O ∧ Oᶜ.Nontrivial :=
  by
  have r0 : 0 < r := by linarith
  have r1 : 1 / r < 1 := (div_lt_one (by linarith)).2 hr
  have dv : ∀ {x : ℝ}, 0 < x → x / r < r * x := fun {x} hx => by
    rw [div_lt_iff₀ r0]
    nlinarith [mul_pos hx r0]
  obtain ⟨b1, b2⟩ := Q.big_set (by linarith) j i
  have ne : {κ | κ ∈ Icc 1 (n (l * j + 1)) ∧ κ % n (l * j) = i}.Nonempty :=
    by
    have h0 := Nat.le_of_dvd (F (l * j + 1)).2 (F (l * j)).1
    rcases Nat.eq_zero_or_pos i with h | h
    · exact ⟨n (l * j), ⟨(F _).2, h0⟩, by rw [h, Nat.mod_self]⟩
    · exact ⟨i, ⟨h, hi.le.trans h0⟩, Nat.mod_eq_of_lt hi⟩
  have H :=
    holes b1 b2 (I := {κ | κ ∈ Icc 1 (n (l * j + 1)) ∧ κ % n (l * j) = i})
      ((finite_Icc 1 (n (l * j + 1))).subset fun _ h => h.1) ne (T := fun κ =>
      closedBall (pt c κ) (Q.ρ j κ / r))
      (fun κ h => round_facts _ (div_pos (Q.ρ_pos j κ h.1) r0)) (fun κ h z hz => ?_)
      fun κ h κ' h' hne => disjoint_left.2 fun z hz hz' => ?_
  · have e :
      O =
        {z |
          z ∈ {z | Λ * ‖Q.χ j i z‖ < r} ∧
            ∀ κ ∈ {κ | κ ∈ Icc 1 (n (l * j + 1)) ∧ κ % n (l * j) = i},
              z ∉ closedBall (pt c κ) (Q.ρ j κ / r)} :=
      by rw [hO]; ext z; simp [not_le, dist_eq_norm]
    rw [e]; exact H
  · rw [mem_closedBall, dist_eq_norm] at hz
    have := Q.ρ_nest j κ h.1 z (hz.trans_lt (dv (Q.ρ_pos j κ h.1)))
    rw [h.2] at this; exact this.trans_lt (r1.trans hr)
  · rw [mem_closedBall, dist_eq_norm] at hz hz'
    have h3 := Q.ρ_sib j κ h.1 κ' h'.1 hne z (hz.trans_lt (dv (Q.ρ_pos j κ h.1)))
    have h4 := dv (Q.ρ_pos j κ' h'.1)
    linarith

/-! ## 2. The sets in the exterior coordinates -/

variable {K : ℝ} {Θ : ℂ → ℂ} {X : Set ℂ} {j i : ℕ} (hi : i < n (l * j))
  (E : Ext X (φ (l * j) i) Θ) (s0 : 0 < s)
include hi E s0

/-- the coordinate, where `|Θ|` is not small -/
lemma chi_eq {z : ℂ} (hz : z ∉ X) (h : (1 + s) / r ≤ ‖Θ z‖) :
    ‖Q.χ j i z‖ = ‖Θ z‖ / (1 + 2 * s) :=
  by
  have h1 := Q.ext j i hi _ h
  rw [E.φ_Θ z hz] at h1
  rw [h1, norm_div, norm_real, Real.norm_of_nonneg (by linarith)]

/-- **outside the inner curve** -/
theorem high (hr : 1 < r) {z : ℂ} (hz : z ∉ X) (h : (1 + 2 * s) / r < ‖Θ z‖) :
    1 / r < ‖Q.χ j i z‖ := by
  have r0 : 0 < r := by linarith
  have h1 : (1 + s) / r ≤ ‖Θ z‖ :=
    (div_le_div_of_nonneg_right (by linarith) r0.le).trans h.le
  rw [Q.chi_eq hi E s0 hz h1, lt_div_iff₀ (by linarith), div_mul_eq_mul_div, one_mul];
  exact h

/-- **inside the outer curve** -/
theorem low_iff (hr : 1 < r) (hrs : r < 1 + s) {z : ℂ} :
    (1 + 2 * s) / (1 + s) * ‖Q.χ j i z‖ < r ↔ (z ∉ X → ‖Θ z‖ < (1 + s) * r) :=
  by
  have r0 : 0 < r := by linarith
  have t0 : 0 < 1 + s := by linarith
  have M0 : 0 < 1 + 2 * s := by linarith
  have e : ∀ x : ℝ, (1 + 2 * s) / (1 + s) * x < r ↔ (1 + 2 * s) * x < (1 + s) * r :=
    fun x => by rw [div_mul_eq_mul_div, div_lt_iff₀ t0, mul_comm r]
  rw [e]
  have h0 : (1 + s) / r ≤ (1 + s) * r := by
    rw [div_le_iff₀ r0]
    nlinarith [mul_pos t0 r0, mul_pos r0 r0, mul_nonneg t0.le (show 0 ≤ r * r - 1 by nlinarith)]
  constructor
  · intro h hz
    by_contra! h1
    rw [Q.chi_eq hi E s0 hz (h0.trans h1), mul_div_cancel₀ _ M0.ne'] at h; linarith
  · intro h
    by_contra! h1
    have nw : ‖((1 + 2 * s : ℝ) : ℂ) * Q.χ j i z‖ = (1 + 2 * s) * ‖Q.χ j i z‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg M0.le]
    have h2 :=
      Q.ext j i hi (((1 + 2 * s : ℝ) : ℂ) * Q.χ j i z) (by rw [nw]; exact h0.trans h1)
    rw [mul_div_cancel_left₀ _ (ofReal_ne_zero.2 M0.ne')] at h2
    have h3 := (Q.χ j i).injective h2
    have h4 : 1 < ‖((1 + 2 * s : ℝ) : ℂ) * Q.χ j i z‖ := by rw [nw]; nlinarith
    have h5 := h (h3 ▸ E.φ_notMem _ h4)
    rw [← h3, E.Θ_φ _ h4, nw] at h5; linarith

end Side₀

/-! ## 3. Paths of bounded class -/

/-- `a`, `b` are joined in `O` by a path of bounded class -/
def Jn (O : Set ℂ) (L : ℝ) (a b : ℂ) : Prop := ∃ g, Pth O a b g ∧ Bp O L g

section
variable {O U : Set ℂ} {L L' : ℝ} {a b d : ℂ} {F : ℂ → ℂ}

lemma Jn.le (h : Jn O L a b) (hL : L ≤ L') : Jn O L' a b := by
  obtain ⟨g, h1, h2⟩ := h; exact ⟨g, h1, h2.le hL⟩
lemma Jn.trans (h : Jn O L a b) (h' : Jn O L' b d) : Jn O (L + L') a d :=
  by
  obtain ⟨g, ⟨h1, h2, h3, h4⟩, h5⟩ := h; obtain ⟨g', ⟨h1', h2', h3', h4'⟩, h5'⟩ := h'
  exact
    ⟨cat g g',
      ⟨Re.catOn h1 h1' (h4.trans h3'.symm), cat_maps h2 h2', by rw [Bus.cat_zero, h3], by
        rw [Bus.cat_one, h4']⟩,
      h5.cat h5' (h4.trans h3'.symm)⟩
lemma jn_refl (ha : a ∈ O) : Jn O 0 a a :=
  by
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  exact
    ⟨fun _ => a, ⟨continuousOn_const, fun _ _ => ha, rfl, rfl⟩,
      bp_map (L := 0) (G := fun _ => a) (g := fun _ => (0 : ℂ)) (differentiableOn_const _)
        (fun _ _ => ha) continuousOn_const (fun _ _ => b0) (by rw [dd_self])⟩

/-- a short step -/
lemma jn_step (hF : DifferentiableOn ℂ F U) (hm : MapsTo F U O) {ε : ℝ} (hε : 0 < ε)
    {u w : ℂ} (hw : ball w ε ⊆ U) (h : ‖u - w‖ ≤ ε / 2) : Jn O (Real.log 3) (F w) (F u) :=
  by
  have ec : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε.ne'
  have mp : MapsTo (fun z : ℂ => w + ε * z) (ball 0 1) U := fun z hz =>
    hw
      (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
          Real.norm_of_nonneg hε.le]
        have := mem_ball1.1 hz; nlinarith)
  have nx : ‖(u - w) / ε‖ ≤ 1 / 2 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hε.le, div_le_iff₀ hε]; linarith
  have ng : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * ((u - w) / ε) ∈ ball (0 : ℂ) 1 := fun t ht =>
    by
    rw [mem_ball1, norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    nlinarith [ht.1, ht.2, norm_nonneg ((u - w) / ε)]
  have hG : DifferentiableOn ℂ (fun z : ℂ => F (w + ε * z)) (ball 0 1) :=
    hF.comp (by fun_prop) mp
  have hb :=
    bp_map (L := Real.log 3) (O := O) (G := fun z => F (w + ε * z)) (g := fun t : ℝ =>
      (t : ℂ) * ((u - w) / ε)) hG (fun z hz => hm (mp hz)) (by fun_prop) ng
      (by
        have h1 : ‖(u - w) / ε‖ < 1 := by linarith
        rw [ofReal_zero, zero_mul, ofReal_one, one_mul, ← Real.exp_le_exp, exp_dd_zero h1,
          Pick.E, Real.exp_log (by norm_num), div_le_iff₀ (by linarith)];
        linarith)
  refine ⟨_, ⟨hb.1, hb.2.1, ?_, ?_⟩, hb⟩
  · simp
  · simp only [Function.comp, ofReal_one, one_mul];
    rw [mul_div_cancel₀ _ ec, add_sub_cancel]

/-- **images of segments** -/
theorem jn_seg (hF : DifferentiableOn ℂ F U) (hm : MapsTo F U O) {ε : ℝ} (hε : 0 < ε)
    {W : Set ℂ} (hW : Convex ℝ W) (hU : ∀ w ∈ W, ball w ε ⊆ U) {u : ℂ} (hu : u ∈ W)
    (k : ℕ) : ∀ v ∈ W, ‖v - u‖ ≤ k * (ε / 2) → Jn O (k * Real.log 3) (F u) (F v) := by
  induction k with
  | zero =>
    intro v hv h
    rw [Nat.cast_zero, zero_mul] at h
    rw [show v = u from sub_eq_zero.1 (norm_le_zero_iff.1 h), Nat.cast_zero, zero_mul]
    exact jn_refl (hm (hU u hu (mem_ball_self hε)))
  | succ k ih =>
    intro v hv h
    have k0 : (0 : ℝ) < k + 1 := by positivity
    push_cast at h
    set x : ℂ := u + ((k / (k + 1) : ℝ) : ℂ) * (v - u) with hx
    have q0 : (0 : ℝ) ≤ k / (k + 1) := by positivity
    have q1 : (k : ℝ) / (k + 1) ≤ 1 := (div_le_one k0).2 (by linarith)
    have xW : x ∈ W := by
      have := hW hu hv (sub_nonneg.2 q1) q0 (by ring)
      convert this using 1
      simp only [hx, Complex.real_smul]; push_cast; ring
    have e1 : ‖x - u‖ ≤ k * (ε / 2) :=
      by
      rw [hx, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg q0,
        div_mul_eq_mul_div, div_le_iff₀ k0]
      calc
        (k : ℝ) * ‖v - u‖ ≤ k * ((k + 1) * (ε / 2)) := by gcongr
        _ = _ := by ring
    have e2 : ‖v - x‖ ≤ ε / 2 :=
      by
      have e : v - x = ((1 / (k + 1) : ℝ) : ℂ) * (v - u) :=
        by
        have : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k0.ne'
        rw [hx]; push_cast; field_simp; ring
      rw [e, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), one_div,
        inv_mul_le_iff₀ k0];
      exact h
    exact ((ih x xW e1).trans (jn_step hF hm hε (hU x xW) e2)).le (by push_cast; linarith)

end

/-! ## 4. A univalent disk less a small round disk -/

section
variable {ψ : ℂ → ℂ} (h1 : DifferentiableOn ℂ ψ (ball 0 1)) (h2 : InjOn ψ (ball 0 1))
include h1 h2

/-- near the center `|ψ(w) - ψ(0)|` is `|ψ'(0)| |w|` up to a factor -/
lemma near0 {w : ℂ} (hw : ‖w‖ < 1 / 2) :
    ‖deriv ψ 0‖ * ‖w‖ * (1 - 10 * ‖w‖) ≤ ‖ψ w - ψ 0‖ ∧
      ‖ψ w - ψ 0‖ ≤ ‖deriv ψ 0‖ * ‖w‖ * (1 + 10 * ‖w‖) :=
  by
  have h := koebe_second h1 h2 hw
  have e : ‖deriv ψ 0 * w‖ = ‖deriv ψ 0‖ * ‖w‖ := norm_mul _ _
  have a1 := norm_sub_norm_le (deriv ψ 0 * w) (deriv ψ 0 * w - (ψ w - ψ 0))
  have a2 := norm_sub_norm_le (ψ w - ψ 0) (deriv ψ 0 * w)
  rw [sub_sub_cancel, norm_sub_rev (deriv ψ 0 * w), e] at a1
  rw [e] at a2
  constructor <;> nlinarith

/-- far from the center -/
lemma far0 {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1) {w : ℂ} (hw : ‖w‖ < 1) (hx : x ≤ ‖w‖) :
    x * ‖deriv ψ 0‖ / 4 ≤ ‖ψ w - ψ 0‖ :=
  by
  by_contra! h
  have hs : ball (0 : ℂ) x ⊆ ball 0 1 := ball_subset_ball x1
  obtain ⟨v, hv, e⟩ :=
    MLC.Chart.Koebe.quarter MLC.koebe x0 (h1.mono hs) (h2.mono hs)
      (show ψ w ∈ ball (ψ 0) _ by rw [mem_ball, dist_eq_norm]; exact h)
  rw [h2 (hs hv) (mem_ball1.2 hw) e, mem_ball_zero_iff] at hv; linarith

end

/-- **the ring.** `δ = ρ / |ψ'(0)|`; the points `w₀`, `w₁` are at distance `≥ ρ` from the center
and not close to the boundary; the hole has the radius `ρ / r` -/
theorem jn_ring {r R₁ : ℝ} (hr : 1 < r) (h0 : 0 < R₁) (hR : R₁ < 1) : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀,
    0 < δ₀ → ∃ L : ℝ, ∀ (ψ : ℂ → ℂ) (O : Set ℂ) (ρ : ℝ), DifferentiableOn ℂ ψ (ball 0 1)
    → InjOn ψ (ball 0 1) → δ₀ * ‖deriv ψ 0‖ ≤ ρ → ρ ≤ δ₁ * ‖deriv ψ 0‖ →
    (∀ w, ‖w‖ < 1 → ρ / r < ‖ψ w - ψ 0‖ → ψ w ∈ O) → ∀ w₀ w₁, ‖w₀‖ ≤ R₁ → ‖w₁‖ ≤ R₁ → ρ ≤ ‖ψ w₀ -
        ψ 0‖ → ρ ≤ ‖ψ w₁ - ψ 0‖ → Jn O L (ψ w₀) (ψ w₁) := by
  -- `r = θ ^ 4`
  obtain ⟨θ, θ1, hθ⟩ : ∃ θ : ℝ, 1 < θ ∧ θ ^ 4 = r := ⟨r ^ (1 / 4 : ℝ), Real.one_lt_rpow hr (by
      norm_num), by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num⟩
  have θ0 : 0 < θ := by linarith
  have it : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ θ1
  have it0 : 0 < θ⁻¹ := inv_pos.2 θ0
  have i1 : θ⁻¹ * θ = 1 := inv_mul_cancel₀ θ0.ne'
  obtain ⟨x, hx⟩ : ∃ x, x = (1 - θ⁻¹) / 10 := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; linarith
  have x1 : x ≤ 1 / 10 := by rw [hx]; linarith
  have xt : 10 * x = 1 - θ⁻¹ := by rw [hx]; ring
  refine ⟨x / 5, by positivity, fun δ₀ d0 => ?_⟩
  have lθ : 0 < Real.log θ := Real.log_pos θ1
  have lR : 0 < -Real.log R₁ := by have := Real.log_neg h0 hR; linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (Real.log θ) (-Real.log R₁) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; exact lt_min lθ lR
  have e1 : ε ≤ Real.log θ := hε ▸ min_le_left _ _
  have e2 : ε ≤ -Real.log R₁ := hε ▸ min_le_right _ _
  obtain ⟨k, hk⟩ := exists_nat_ge ((3 * Real.log θ - Real.log δ₀ + 2 * π) / (ε / 2))
  rw [div_le_iff₀ (by positivity)] at hk
  refine ⟨k * Real.log 3, fun ψ O ρ h1 h2 hρ hρ' hO w₀ w₁ n0 n1 f0 f1 => ?_⟩
  have q0 : 0 < ‖deriv ψ 0‖ := MLC.Chart.Koebe.deriv_pos MLC.koebe h1 h2
  obtain ⟨q, hq⟩ : ∃ q, q = ‖deriv ψ 0‖ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ρ / q := ⟨_, rfl⟩
  have near := @near0 ψ h1 h2; have far := @far0 ψ h1 h2 x x0 (by linarith)
  rw [← hq] at q0 hρ hρ' near far
  have eρ : ρ = q * δ := by rw [hδ]; field_simp
  have δ1 : δ₀ ≤ δ := by rw [eρ, mul_comm q] at hρ; exact le_of_mul_le_mul_right hρ q0
  have δ2 : δ ≤ x / 5 := by rw [eρ, mul_comm q] at hρ'; exact le_of_mul_le_mul_right hρ' q0
  have δ0 : 0 < δ := d0.trans_le δ1
  -- points at distance `≥ ρ`
  have big : ∀ w, ‖w‖ < 1 → ρ ≤ ‖ψ w - ψ 0‖ → δ / θ ≤ ‖w‖ := fun w hw h => by
    have d1 : δ / θ ≤ δ := div_le_self δ0.le θ1.le
    by_contra! hc
    have wx : ‖w‖ < x := by linarith
    have a1 := (near (by linarith : ‖w‖ < 1 / 2)).2
    have a2 : 1 + 10 * ‖w‖ ≤ θ := by nlinarith [sq_nonneg (θ - 1)]
    have a3 : q * ‖w‖ * (1 + 10 * ‖w‖) ≤ q * ‖w‖ * θ := mul_le_mul_of_nonneg_left a2 (mul_nonneg
        q0.le (norm_nonneg _))
    rw [lt_div_iff₀ θ0] at hc
    have a4 : q * (‖w‖ * θ) < q * δ := mul_lt_mul_of_pos_left hc q0
    linarith
  -- the points of the ring are outside of the hole
  have out : ∀ w, ‖w‖ < 1 → δ / θ ^ 3 < ‖w‖ → ρ / r < ‖ψ w - ψ 0‖ := fun w hw h => by
    have e : ρ / r = q * (δ / θ ^ 3) * θ⁻¹ := by rw [eρ, ← hθ]; field_simp
    have d3 : δ / θ ^ 3 ≤ δ := div_le_self δ0.le (one_le_pow₀ θ1.le)
    have d30 : 0 < δ / θ ^ 3 := by positivity
    rcases lt_or_ge ‖w‖ x with wx | wx
    · refine lt_of_lt_of_le ?_ (near (by linarith : ‖w‖ < 1 / 2)).1
      rw [e]
      have a2 : θ⁻¹ ≤ 1 - 10 * ‖w‖ := by linarith
      calc _ < q * ‖w‖ * θ⁻¹ := by gcongr
        _ ≤ _ := by gcongr
    · refine lt_of_lt_of_le ?_ (far hw wx)
      rw [e]
      calc q * (δ / θ ^ 3) * θ⁻¹ ≤ q * (x / 5) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left
          (d3.trans δ2) q0.le) it.le it0.le (by positivity)
        _ < _ := by nlinarith [mul_pos q0 x0]
  -- the strip
  set α := Real.log (δ / θ ^ 3) with hα
  have hF : DifferentiableOn ℂ (fun u => ψ (exp u)) (re ⁻¹' Ioo α 0) := h1.comp (by fun_prop)
      fun u hu => by
    rw [mem_ball1, norm_exp, Real.exp_lt_one_iff]; exact hu.2
  have hm : MapsTo (fun u => ψ (exp u)) (re ⁻¹' Ioo α 0) O := fun u hu => by
    have a1 : ‖exp u‖ < 1 := by rw [norm_exp, Real.exp_lt_one_iff]; exact hu.2
    refine hO _ a1 (out _ a1 ?_)
    rw [norm_exp, ← Real.log_lt_iff_lt_exp (by positivity)]; exact hu.1
  have hW : Convex ℝ (re ⁻¹' Icc (α + ε) (-ε)) := (convex_Icc _ _).is_linear_preimage reLm.isLinear
  have hU : ∀ w ∈ re ⁻¹' Icc (α + ε) (-ε), ball w ε ⊆ re ⁻¹' Ioo α 0 := fun w hw u hu => by
    rw [mem_ball, dist_eq_norm] at hu
    have a1 := (abs_re_le_norm (u - w)).trans_lt hu
    rw [sub_re, abs_lt] at a1
    have := hw.1; have := hw.2
    exact ⟨by linarith, by linarith⟩
  have αe : α = Real.log δ - 3 * Real.log θ := by rw [hα,
    Real.log_div δ0.ne' (by positivity), Real.log_pow]; norm_num
  have lg : ∀ w, ‖w‖ ≤ R₁ → ρ ≤ ‖ψ w - ψ 0‖ → Complex.log w ∈ re ⁻¹' Icc (α + ε) (-ε)
      ∧ exp (Complex.log w) = w := fun w hw h => by
    have b1 := big w (by linarith) h
    have w0 : 0 < ‖w‖ := (by positivity : 0 < δ / θ).trans_le b1
    refine ⟨⟨?_, ?_⟩, exp_log (norm_pos_iff.1 w0)⟩
    · have := Real.log_le_log (by positivity) b1
      rw [Real.log_div δ0.ne' θ0.ne'] at this
      rw [log_re, αe]; linarith
    · have := Real.log_le_log w0 hw
      rw [log_re]; linarith
  obtain ⟨a0, b0⟩ := lg w₀ n0 f0
  obtain ⟨a1, b1⟩ := lg w₁ n1 f1
  have key := jn_seg hF hm ε0 hW hU a0 k _ a1 (by
    refine le_trans ?_ hk
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have c1 : |(Complex.log w₁ - Complex.log w₀).re| ≤ 3 * Real.log θ - Real.log δ₀ := by
      have := Real.log_le_log d0 δ1
      have := a0.1; have := a0.2; have := a1.1; have := a1.2
      rw [sub_re, abs_le]; constructor <;> linarith
    have c2 : |(Complex.log w₁ - Complex.log w₀).im| ≤ 2 * π := by
      rw [sub_im, log_im, log_im, abs_le]
      have := neg_pi_lt_arg w₀; have := arg_le_pi w₀; have := neg_pi_lt_arg w₁; have := arg_le_pi w₁
      constructor <;> linarith
    linarith)
  beta_reduce at key
  rwa [b0, b1] at key

/-! ## 5. From the exterior curve of a bush to the round hole -/

namespace Fam
variable {K : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (F : Fam K b c n t t' ρ y)
include F

/-- **the last part of `σ`**: `φ(w)`, `|w| ≥ e^η`, in the collar of height `s₁`, is joined with
the point `f^κ(0) + c₁ diam X` of the round curve, in the collar of height `s₀` less the round
hole -/
theorem hole_path {s₁ s₀ η r : ℝ} (s10 : 0 < s₁) (s1 : s₁ < s₀) (hs : s₀ < 1 / (2 * K))
    (hη : 0 < η) (hr : 1 < r) : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ c₁, 0 < c₁ → c₁ ≤ c₂ → ∃ L : ℝ,
    ∀ (φ Θ : ℕ → ℕ → ℂ → ℂ), (∀ N i, Ext (Bs c n N i) (φ N i) (Θ N i)) →
    ∀ N κ PX, IsRing c n N κ PX → ∀ w : ℂ, Real.exp η ≤ ‖w‖ → φ N κ w ∈ D (Bs c n N κ) PX s₁ →
      Jn {z | z ∈ D (Bs c n N κ) PX s₀ ∧ c₁ * diam (Bs c n N κ) / r < ‖z - pt c κ‖} L (φ N κ w)
          (pt c κ + (c₁ * diam (Bs c n N κ) : ℝ)) := by
  have u0 : 0 < s₀ - s₁ := by linarith
  obtain ⟨R₁, hR₁⟩ : ∃ R₁, R₁ = rad (s₀ - s₁) := ⟨_, rfl⟩
  have R0 : 0 < R₁ := by rw [hR₁, rad]; positivity
  have R1 : R₁ < 1 := by rw [hR₁]; exact (rad_mem _).2
  obtain ⟨δ₁, d1, hJ⟩ := jn_ring hr R0 R1
  obtain ⟨c₀, c0, hc₀⟩ := F.ball_sub s10 (s1.trans hs)
  obtain ⟨M, M1, hM⟩ := F.sub_ball (s10.trans s1) hs
  have M0 : 0 < M := by linarith
  have eη : 1 < Real.exp η := Real.one_lt_exp_iff.2 hη
  -- the bound of `ext_grow`
  obtain ⟨m, hm⟩ : ∃ m, m = (Real.exp η - 1) ^ 2 / (16 * Real.exp η ^ 2) := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; have : 0 < Real.exp η - 1 := by linarith
                        positivity
  have R2 : 0 < (1 - R₁) ^ 2 := by have : 0 < 1 - R₁ := by linarith
                                   positivity
  refine ⟨min (c₀ / 2) (min m (δ₁ * ((1 - R₁) ^ 2 / 2))), lt_min (by positivity) (lt_min m0 (by
      positivity)), fun c₁ c10 hc => ?_⟩
  have k1 : c₁ < c₀ := (hc.trans (min_le_left _ _)).trans_lt (by linarith)
  have k2 : c₁ ≤ m := (hc.trans (min_le_right _ _)).trans (min_le_left _ _)
  have k3 : c₁ ≤ δ₁ * ((1 - R₁) ^ 2 / 2) := (hc.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨L, hL⟩ := hJ (c₁ / (4 * M)) (by positivity)
  refine ⟨L, fun φ Θ X N κ PX hA w hw hwD => ?_⟩
  obtain ⟨h, A⟩ := id hA
  have cX := F.cont N κ
  have hh := F.ring_h A
  have h3 : s₀ < h / 2 := hs.trans_le (by rw [show 1 / (2 * K) = 1 / K / 2 by field_simp]; linarith)
  have dX := F.diam_pos N κ
  have ha : pt c κ ∈ Bs c n N κ := F.orb N κ
  obtain ⟨a, haa⟩ : ∃ a, a = pt c κ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = diam (Bs c n N κ) := ⟨_, rfl⟩
  have hin := hc₀ N κ PX hA _ ha
  have hout := hM N κ PX hA _ ha
  rw [← haa, ← hd] at hin hout; rw [← haa] at ha ⊢; rw [← hd] at dX ⊢
  -- the chart
  have C := A.collar cX.cpt cX.conn (bsh_off (F.chain (N + 1) (by omega)) κ)
  obtain ⟨C₂, hC₂⟩ := collar_shift C s10 (s1.trans h3)
  have hDe : D (Dc (Bs c n N κ) PX s₁) (fun z => PX (z + s₁ * I)) (s₀ - s₁) = D (Bs c n N κ)
      PX s₀ := by rw [hC₂ _ u0 (by linarith), add_sub_cancel]
  have hd₂ : DifferentiableOn ℂ (fun z => PX (z + s₁ * I)) (S (h / 2 - s₁)) := A.diff.comp (by
      fun_prop) fun z hz => ⟨by simp; linarith [show 0 < z.im from hz.1], by simp; linarith [show
      z.im < h / 2 - s₁ from hz.2, A.h_pos]⟩
  obtain ⟨ψ, χ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := chart_D C₂ hd₂ u0 (by linarith)
      (show a ∈ Dc (Bs c n N κ) PX s₁ from .inl ha)
  rw [hDe] at h3 h4 h5 h7
  rw [← hR₁] at h10
  have q0 : 0 < ‖deriv ψ 0‖ := MLC.Chart.Koebe.deriv_pos MLC.koebe h1 h2
  -- the size of the chart
  have g1 : ‖deriv ψ 0‖ ≤ 4 * M * d := by
    by_contra! hc
    have b1 := MLC.Chart.Koebe.quarter MLC.koebe one_pos h1 h2
    rw [h8, one_mul] at b1
    have b2 : a + ((M * d + ‖deriv ψ 0‖ / 4) / 2 : ℝ) ∈ ball a (‖deriv ψ 0‖ / 4) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by
          positivity)]; linarith
    obtain ⟨v, hv, e⟩ := b1 b2
    have b3 := hout _ (h3 hv)
    rw [e, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by positivity)] at b3; linarith
  have g2 : d ≤ ‖deriv ψ 0‖ * (2 / (1 - R₁) ^ 2) := by
    have b1 : ∀ x ∈ Bs c n N κ, ‖x - a‖ ≤ ‖deriv ψ 0‖ / (1 - R₁) ^ 2 := fun x hx => by
      have b2 := h10 x (.inl hx)
      have b3 := MLC.Koebe.growth h1 h2 (z := χ x) (b2.trans_lt R1)
      rw [h7 x (.inl hx), h8] at b3
      refine b3.trans (div_le_div₀ q0.le (by nlinarith) R2 ?_)
      have : 0 ≤ 1 - R₁ := by linarith
      gcongr
    rw [hd]
    refine diam_le_of_forall_dist_le (by positivity) fun u hu v hv => ?_
    have b4 := dist_triangle_right u v a
    have := b1 u hu; have := b1 v hv
    rw [dist_eq_norm u a, dist_eq_norm v a] at b4
    calc _ ≤ _ := b4
      _ ≤ ‖deriv ψ 0‖ / (1 - R₁) ^ 2 + ‖deriv ψ 0‖ / (1 - R₁) ^ 2 := by linarith
      _ = _ := by ring
  -- the two points
  have p0 := h7 _ (D_mono s1.le hwD)
  have n1 : ‖a + ((c₁ * d : ℝ) : ℂ) - a‖ = c₁ * d := by rw [add_sub_cancel_left, norm_real,
      Real.norm_of_nonneg (by positivity)]
  have m1 : a + ((c₁ * d : ℝ) : ℂ) ∈ D (Bs c n N κ) PX s₁ :=
    hin (by rw [mem_ball, dist_eq_norm, n1]; exact mul_lt_mul_of_pos_right k1 dX)
  have p1 := h7 _ (D_mono s1.le m1)
  have f0 : c₁ * d ≤ ‖φ N κ w - a‖ := by
    obtain ⟨v, hv, hvd⟩ : ∃ v ∈ Bs c n N κ, d / 4 ≤ ‖v - a‖ := by
      by_contra! hc
      have : d ≤ 2 * (d / 4) := by
        conv_lhs => rw [hd]
        refine diam_le_of_forall_dist_le (by positivity) fun u hu v hv => ?_
        have b4 := dist_triangle_right u v a
        have := hc u hu; have := hc v hv
        rw [dist_eq_norm u a, dist_eq_norm v a] at b4; linarith
      linarith
    have w1 : 1 < ‖w‖ := eη.trans_le hw
    have b1 := ext_grow (X N κ) ha hv w1
    have b2 : m * (16 * ‖w‖) ≤ (‖w‖ - 1) ^ 2 := by
      have e1 : 0 < Real.exp η := Real.exp_pos _
      have b3 : (Real.exp η - 1) / Real.exp η ≤ (‖w‖ - 1) / ‖w‖ :=
          by rw [div_le_div_iff₀ e1 (by linarith)]; nlinarith
      have b4 : ((Real.exp η - 1) / Real.exp η) ^ 2 ≤ ((‖w‖ - 1) / ‖w‖) ^ 2 := pow_le_pow_left₀
          (div_nonneg (by linarith) e1.le) b3 2
      rw [div_pow, div_pow, le_div_iff₀ (by positivity)] at b4
      have b5 : m * 16 = (Real.exp η - 1) ^ 2 / Real.exp η ^ 2 := by rw [hm]; field_simp
      have b6 : m * 16 * ‖w‖ ≤ m * 16 * ‖w‖ ^ 2 := by gcongr; nlinarith
      rw [← b5] at b4; linarith
    have b7 : d / 4 * (m * (16 * ‖w‖)) ≤ 4 * ‖w‖ * ‖φ N κ w - a‖ := by
      refine le_trans ?_ b1
      gcongr
    have b8 : m * d ≤ ‖φ N κ w - a‖ := le_of_mul_le_mul_left (by linarith : 4 * ‖w‖ * (m * d)
        ≤ 4 * ‖w‖ * _) (by linarith)
    exact (mul_le_mul_of_nonneg_right k2 dX.le).trans b8
  have key := hL ψ {z | z ∈ D (Bs c n N κ) PX s₀ ∧ c₁ * d / r < ‖z - a‖} (c₁ * d)
      h1 h2 ?_ ?_ (fun v hv hv' => ⟨h3 (mem_ball1.2 hv), by rw [h8] at hv'; exact hv'⟩)
      (χ (φ N κ w)) (χ (a + ((c₁ * d : ℝ) : ℂ))) (h10 _ (D_subset_Dc hwD)) (h10 _ (D_subset_Dc
      m1)) (by rw [p0, h8]; exact f0) (by rw [p1, h8, n1])
  · rwa [p0, p1] at key
  · calc c₁ / (4 * M) * ‖deriv ψ 0‖ ≤ c₁ / (4 * M) * (4 * M * d) := by gcongr
      _ = _ := by field_simp
  · calc c₁ * d ≤ δ₁ * ((1 - R₁) ^ 2 / 2) * (‖deriv ψ 0‖ * (2 / (1 - R₁) ^ 2)) := by gcongr
      _ = _ := by field_simp

end Fam
end MLC.Pt
