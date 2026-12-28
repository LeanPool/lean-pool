/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PnH
public import LeanPool.MandelbrotLocalConnectivity.PnG

/-!
# The sheets of a star

`notes-review/AL-blueprint-A.md`, package B7; `AL-proof.md`, 7 (S3) and 8.1.

`b` is the arc of a canonical rectangle, `R` its rectangle `(0, W+2) × (0,1)` in the strip, `χ` a
lift of the strip to the level `t`. Then `shQ R.Φ χ` is a sheet in `U t`, of width `W = b.wid -
2`.

* `sheet_of`: it is a `Sheet`, if `3 ≤ b.wid`.
* `shQ_rel`, `shQ_pt`: the middle parts of two sheets that meet, have the same arc and the same
  lift.
* `at_lift`: a piece in the star `y` with the arc `b` or its reverse has a lift to the sheet that
  belongs to `(y, b)`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real ENNReal

namespace MLC.Pn
open MLC.CanonProof MLC.Funnel MLC.Surf MLC.Nc MLC.Fl MLC.StarRot MLC.Prim MLC.Tw MLC.Pw

/-- the lift `χ` of the strip, in the coordinate of the rectangle -/
def shQ (Φ χ : ℂ → ℂ) (w : ℂ) : ℂ := χ (Φ (w + 1))

section
variable {p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ}
  (T : Tower p U C fs is) {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  (hA : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i)) {t : ℕ}
include T

lemma ftH (t : ℕ) : DifferentiableOn ℂ (ft fs 0 t) (U t) := by
  have := T.ft_holo 0 t; rwa [zero_add] at this
lemma ftD {t : ℕ} {z : ℂ} (hz : z ∈ U t) (h : ft fs 0 t z ∉ ⋃ i, C 0 i) :
    deriv (ft fs 0 t) z ≠ 0 :=
  T.f_deriv 0 t (by rwa [zero_add]) h

include hA

lemma lf_hol {i : ZMod p} {χ : ℂ → ℂ} (L : Lf (ft fs 0 t) (P i) (U t) (h i) χ) :
    DifferentiableOn ℂ χ (S (h i)) ∧ ∀ z ∈ S (h i), deriv χ z ≠ 0 :=
  by
  have A := hA i
  have hd : ∀ z ∈ S (h i), deriv (P i) z ≠ 0 := cover_deriv (isOpen_S _) A.holo A.cover
  have h1 : DifferentiableOn ℂ χ (S (h i)) :=
    Surf.holo_of_comp (isOpen_S _) (T.opn t) L.1 L.2.1 (ftH T t) A.holo hd L.2.2
  refine ⟨h1, fun z hz h0 => hd z hz ?_⟩
  have h2 :=
    ((ftH T t).differentiableAt ((T.opn t).mem_nhds (L.2.1 hz))).hasDerivAt.comp z
      (h1.differentiableAt ((isOpen_S _).mem_nhds hz)).hasDerivAt
  rw [h0, mul_zero] at h2
  refine (h2.congr_of_eventuallyEq ?_).deriv
  filter_upwards [(isOpen_S (h i)).mem_nhds hz] with w hw using (L.2.2 w hw).symm

lemma lf_exists {i : ZMod p} {x y : ℂ} (hx : x ∈ S (h i)) (hy : y ∈ U t)
    (he : ft fs 0 t y = P i x) : ∃ χ, Lf (ft fs 0 t) (P i) (U t) (h i) χ ∧ χ x = y :=
  by
  obtain ⟨χ, c1, c2, c3, c4⟩ :=
    T.f_lift 0 t (CoverFacts.convex_S (h i)) (hA i).holo.continuousOn (hA i).cover.1 hx
      (a := y) (by rwa [zero_add]) he
  exact ⟨χ, ⟨c1, fun z hz => by have := c2 hz; rwa [zero_add] at this, c3⟩, c4⟩

lemma lf_uniq {i : ZMod p} {χ χ' : ℂ → ℂ} (L : Lf (ft fs 0 t) (P i) (U t) (h i) χ)
    (L' : Lf (ft fs 0 t) (P i) (U t) (h i) χ') {x : ℂ} (hx : x ∈ S (h i)) (e : χ x = χ' x) :
    EqOn χ χ' (S (h i)) :=
  liftUnique (Y := U 0 \ ⋃ i, C 0 i) (T.opn t) (ftH T t) (fun _ hz h => ftD T hz h.2)
    (hA i).cover.1 L L' hx e

variable {h₀ : ℝ} {P₀ : ℂ → ℂ}
  (Sy : Sys (U 0 \ ⋃ i, C 0 i) (allF (U 0) (C 0)) (allP P P₀) (allh h h₀))
include Sy

omit T hA Sy [NeZero p] in
lemma rec_wid {b : Arc P h} (R : Rec (CanonProof.up P₀ h₀ b)) : b.wid = R.W := R.wid

omit Sy in
/-- the sheet is immersed -/
theorem shQ_d {b : Arc P h} (R : Rec (CanonProof.up P₀ h₀ b)) {χ : ℂ → ℂ}
    (L : Lf (ft fs 0 t) (P b.e) (U t) (h b.e) χ) :
    DifferentiableOn ℂ (shQ R.Φ χ) (Qd (b.wid - 2)) ∧
      ∀ w ∈ Qd (b.wid - 2), deriv (shQ R.Φ χ) w ≠ 0 :=
  by
  obtain ⟨c1, c2⟩ := lf_hol T hA L
  have hm : ∀ w ∈ Qd (b.wid - 2), w + 1 ∈ Bx R.W := fun w hw' => rec_wid R ▸ bx_shift.1 hw'
  have hΦ : ∀ w ∈ Bx R.W, R.Φ w ∈ S (h b.e) := fun w hw => R.q.m hw
  have hi : InjOn R.Φ (Bx R.W) := fun x hx y hy e => by rw [← R.q.l x hx, e, R.q.l y hy]
  have hd :
    ∀ w ∈ Qd (b.wid - 2),
      HasDerivAt (shQ R.Φ χ) (deriv χ (R.Φ (w + 1)) * deriv R.Φ (w + 1)) w :=
    fun w hw' =>
    by
    have h1 :=
      (R.q.d.differentiableAt
            ((Surf.isOpen_Bx _).mem_nhds (hm w hw'))).hasDerivAt.comp_add_const
        w 1
    exact
      (c1.differentiableAt ((isOpen_S _).mem_nhds (hΦ _ (hm w hw')))).hasDerivAt.comp w h1
  refine ⟨fun w hw' => (hd w hw').differentiableAt.differentiableWithinAt, fun w hw' => ?_⟩
  rw [(hd w hw').deriv]
  exact
    mul_ne_zero (c2 _ (hΦ _ (hm w hw')))
      (MLC.Koebe.deriv_ne_zero_of_injOn (Surf.isOpen_Bx _) R.q.d hi (hm w hw'))

theorem sheet_of {b : Arc P h} (R : Rec (CanonProof.up P₀ h₀ b)) (hW : 3 ≤ b.wid)
    {χ : ℂ → ℂ} (L : Lf (ft fs 0 t) (P b.e) (U t) (h b.e) χ) :
    Sheet (U t) (b.wid - 2) (shQ R.Φ χ) :=
  by
  obtain ⟨d1, d2⟩ := shQ_d T hA R L
  have hw := rec_wid R
  have hΦ : ∀ w ∈ Bx R.W, R.Φ w ∈ S (h b.e) := fun w hw => R.q.m hw
  refine
    ⟨by linarith, d1, fun w hw' => L.2.1 (hΦ _ (hw ▸ bx_shift.1 hw')), d2,
      fun x hx y hy e => ?_⟩
  rw [hw] at hx hy
  obtain ⟨x1, x2⟩ := shift_mid hx
  obtain ⟨y1, y2⟩ := shift_mid hy
  refine add_right_cancel (meet_self Sy R x1 y1 x2 y2 ?_)
  change P b.e (R.Φ (x + 1)) = P b.e (R.Φ (y + 1))
  rw [← L.2.2 _ (hΦ _ x1), ← L.2.2 _ (hΦ _ y1)]
  exact congrArg _ e

omit T hA [NeZero p] in
/-- sheets that meet have the same arc -/
theorem shQ_rel (hp : ∀ j, 0 < h j) {b b' : Arc P h} (R : Rec (CanonProof.up P₀ h₀ b))
    (R' : Rec (CanonProof.up P₀ h₀ b')) {χ χ' : ℂ → ℂ}
    (L : Lf (ft fs 0 t) (P b.e) (U t) (h b.e) χ)
    (L' : Lf (ft fs 0 t) (P b'.e) (U t) (h b'.e) χ') {z z' : ℂ} (hz : z ∈ Bx (b.wid - 2))
    (hz' : z' ∈ Bx (b'.wid - 2)) (e : shQ R.Φ χ z = shQ R'.Φ χ' z') : b.Rel hp b' :=
  by
  rw [rec_wid R] at hz; rw [rec_wid R'] at hz'
  obtain ⟨x1, x2⟩ := shift_mid hz
  obtain ⟨y1, y2⟩ := shift_mid hz'
  have h1 : P b.e (R.Φ (z + 1)) = P b'.e (R'.Φ (z' + 1)) := by
    rw [← L.2.2 _ (R.q.m x1), ← L'.2.2 _ (R'.q.m y1)]; exact congrArg _ e
  rcases meet_rel Sy R R' x1 y1 x2 y2 h1 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · exact .inl ⟨Option.some.inj e1, Option.some.inj e2, e3⟩
  · exact .inr ⟨Option.some.inj e1, Option.some.inj e2, e3⟩

/-- sheets with the same arc that meet have the same lift -/
theorem shQ_pt {b : Arc P h} (R : Rec (CanonProof.up P₀ h₀ b)) {χ χ' : ℂ → ℂ}
    (L : Lf (ft fs 0 t) (P b.e) (U t) (h b.e) χ)
    (L' : Lf (ft fs 0 t) (P b.e) (U t) (h b.e) χ') {z z' : ℂ} (hz : z ∈ Bx (b.wid - 2))
    (hz' : z' ∈ Bx (b.wid - 2)) (e : shQ R.Φ χ z = shQ R.Φ χ' z') : EqOn χ χ' (S (h b.e)) :=
  by
  rw [rec_wid R] at hz hz'
  obtain ⟨x1, x2⟩ := shift_mid hz
  obtain ⟨y1, y2⟩ := shift_mid hz'
  have h1 : z + 1 = z' + 1 := meet_self Sy R x1 y1 x2 y2 (by
        change P b.e (R.Φ (z + 1)) = P b.e (R.Φ (z' + 1))
        rw [← L.2.2 _ (R.q.m x1), ← L'.2.2 _ (R.q.m y1)]; exact congrArg _ e)
  refine lf_uniq T hA L L' (R.q.m x1) ?_
  have := e; simp only [shQ] at this; rwa [← h1] at this
end

/-! ## Pieces -/
section
variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ} {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ}
  {fs is : ℕ → ℂ → ℂ} {Θ : ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {h₀ : ℝ}
  {P₀ : ℂ → ℂ}

/-- **The lift of a piece to the sheet of its star and its arc.** -/
theorem at_lift (N : Nest c r p q K a θ Z) (M : Mrk K (U 0) (C 0) Θ) (T : Tower p U C fs is)
    (hA : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i)) (Sy : Sys (U 0 \ ⋃ i,
    C 0 i) (allF (U 0) (C 0)) (allP P P₀) (allh h h₀))
    (hp : ∀ j, 0 < h j) {t : ℕ} {b : Arc P h} (R : Rec (CanonProof.up P₀ h₀ b)) (hbf : b.e ≠ b.f)
        {y : ℂ} (hy : Θ (ft fs 0 t y) ∈ Z) {κ : ℝ → ℂ} (X : StarPath r Z Θ b (Θ (ft fs 0 t y)) κ)
        {χ : ℂ → ℂ} (L : Lf (ft fs 0 t) (P b.e) (U t) (h b.e) χ)
    (hχ : χ (κ (1 / 2)) = y) {γ : ℝ → ℂ} {u v : ℝ} (huv : u < v) {e : Arc P h} (H : AtStar r Z (U
        t) Θ (ft fs 0 t) γ u v e y) (E : e.Rel hp b) :
    ∃ ω : ℝ → ℂ, ContinuousOn ω (Ioo u v) ∧ (∀ s ∈ Ioo u v, ω s ∈ Qd (b.wid - 2) ∧ shQ R.Φ χ (ω s)
        = γ s) ∧ Ovr ω u v := by
  have hd : 0 < v - u := sub_pos.2 huv
  -- one orientation
  have key : ∀ {γ : ℝ → ℂ} {e : Arc P h}, AtStar r Z (U t) Θ (ft fs 0 t) γ u v e y → e.Eqv b → ∃ ω
      : ℝ → ℂ, ContinuousOn ω (Ioo u v) ∧ (∀ s ∈ Ioo u v, ω s ∈ Qd (b.wid - 2) ∧ shQ R.Φ χ (ω s) =
      γ s) ∧
      Tendsto (fun y => (ω y).im) (𝓝[>] u) (𝓝 0) ∧ Tendsto (fun y => (ω y).im) (𝓝[<] v) (𝓝 1) :=
          fun {γ e} H E => by
    obtain ⟨g, κ', χ', g1, g2, g3, g4, X', L', x1, x2⟩ := AtStar.eqv hA E H
    have e1 : κ' (1 / 2) = κ (1 / 2) := starMid N M hA hy X' X hbf
    have e2 : EqOn χ' χ (S (h b.e)) := lf_uniq T hA L' L (X.maps half_mem)
        (by rw [hχ, ← e1]; exact x2)
    set φ : ℝ → ℝ := fun s => (s - u) / (v - u) with hφ
    have p1 : MapsTo φ (Ioo u v) (Ioo 0 1) := fun s hs => ⟨div_pos (by linarith [hs.1]) hd,
        (div_lt_one hd).2 (by linarith [hs.2])⟩
    have p2 : Continuous φ := by fun_prop
    have p3 : ∀ s, u + φ s * (v - u) = s := fun s => by
      rw [hφ]
      dsimp only
      rw [div_mul_cancel₀ _ hd.ne']
      ring
    have p4 : Tendsto φ (𝓝[>] u) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
        ⟨(p2.tendsto' _ _ (by simp [hφ])).mono_left nhdsWithin_le_nhds,
        by filter_upwards [Ioo_mem_nhdsGT huv] with s hs using (p1 hs).1⟩
    have p5 : Tendsto φ (𝓝[<] v) (𝓝[<] 1) := tendsto_nhdsWithin_iff.2 ⟨(p2.tendsto' _ _
        (by rw [hφ]; exact div_self hd.ne')).mono_left nhdsWithin_le_nhds,
        by filter_upwards [Ioo_mem_nhdsLT huv] with s hs using (p1 hs).2⟩
    obtain ⟨_, _, _, _, Q⟩ := Sy.cf (CanonProof.up P₀ h₀ b).L (CanonProof.up P₀ h₀ b).N
    have Hh := qu_height R.q (Sy.pos _) Q (CanonProof.up P₀ h₀ b).L R.J_eq
    have hg : ∀ s ∈ Ioo u v, g (φ s) ∈ S (h b.e) := fun s hs => g2 (p1 hs)
    refine ⟨fun s => R.Ψ (g (φ s)) - 1, (R.q.d'.continuousOn.comp (g1.comp p2.continuousOn p1)
        hg).sub continuousOn_const, fun s hs => ⟨?_, ?_⟩, ?_, ?_⟩
    · refine bx_shift.2 ?_
      rw [sub_add_cancel, rec_wid R]; exact R.q.m' (hg s hs)
    · rw [shQ, sub_add_cancel, R.q.r _ (hg s hs), ← e2 (hg s hs), x1 _ (p1 hs), p3]
    · have := (Hh.bot _ rfl).comp (tendsto_low.2 ⟨g3.comp p4,
        by filter_upwards [Ioo_mem_nhdsGT huv] with s hs using hg s hs⟩)
      simpa [comp_def] using this
    · have := (Hh.top _ rfl).comp (tendsto_far.2 ⟨g4.comp p5,
        by filter_upwards [Ioo_mem_nhdsLT huv] with s hs using hg s hs⟩)
      simpa [comp_def] using this
  rcases E with E | E
  · obtain ⟨ω, w1, w2, w3⟩ := key H E
    exact ⟨ω, w1, w2, .inl w3⟩
  · obtain ⟨ω, w1, w2, w3, w4⟩ := key (AtStar.rev hp H) (E.rev hp)
    have hr : ∀ s ∈ Ioo u v, u + v - s ∈ Ioo u v := fun s hs => ⟨by linarith [hs.2],
        by linarith [hs.1]⟩
    have r1 : Tendsto (fun s => u + v - s) (𝓝[>] u) (𝓝[<] v) := tendsto_nhdsWithin_iff.2 ⟨((by
        fun_prop : Continuous fun s : ℝ => u + v - s).tendsto' _ _ (by ring)).mono_left
        nhdsWithin_le_nhds, by
      filter_upwards [Ioo_mem_nhdsGT huv] with s hs using (hr s hs).2⟩
    have r2 : Tendsto (fun s => u + v - s) (𝓝[<] v) (𝓝[>] u) := tendsto_nhdsWithin_iff.2 ⟨((by
        fun_prop : Continuous fun s : ℝ => u + v - s).tendsto' _ _ (by ring)).mono_left
        nhdsWithin_le_nhds, by
      filter_upwards [Ioo_mem_nhdsLT huv] with s hs using (hr s hs).1⟩
    refine ⟨fun s => ω (u + v - s), w1.comp (by fun_prop) hr, fun s hs => ⟨(w2 _ (hr s hs)).1,
        ?_⟩, .inr ⟨w4.comp r1, w3.comp r2⟩⟩
    rw [(w2 _ (hr s hs)).2]; congr 1; ring
end
end MLC.Pn
