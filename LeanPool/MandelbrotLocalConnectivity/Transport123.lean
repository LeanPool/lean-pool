/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Transport122
public import LeanPool.MandelbrotLocalConnectivity.Contain
public import LeanPool.MandelbrotLocalConnectivity.Centers

/-! # The marked motion [Jas26b, Section 12.3], for an abstract `Obj`

The correspondence with [Jas26b, Section 12.3, pp. 60–61] is:
* `step_motion`, `Bdry`, and `Carry` lift `Γ₀` under `F^l` and move its preimage, `W`,
  and the marks.
* `near_center`, `init_close`, and `exists_near` establish `h⁻¹(z_i) ∈ Δ_i` at the center.
* `State.next`, `State.steps`, and `exists_marked` compose the steps
  with dilatation `3^{C(1 + log N)}`.
* `Boett.bdry` and `Tails.bdry` move `Γ₀` holomorphically while avoiding `W` and the marks.
* `tail`, `tail_cont`, `tail_tails`, and `tail_agree` continue the tails
  through the last open half disk.
* `landing` and `tail_land` show that the tails land at the vertex.
* `section_12_3` gives the result used by `Curve0.marked` in Section 12.4.

Remarks. The first step of the motion runs over the whole unit disk of multipliers, with the
identity `φ(s) = s`, and is stopped at `ρ₃ ζ`; Schottky's theorem and the Koebe estimate give
`h⁻¹(z_i) ∈ Δ_i`.
The tails are proved to be holomorphic in the parameter, although Lemma 12.4 gives `g` at each
parameter separately: they are roots of `F^i(y) = x`, continued from the known arcs.

Hypotheses that are ACCEPTED: `Near.Schottky`, `Slodkowski`; `MotionQc` [BR86, Theorem 1];
`QcComp` (dilatations multiply); the structure `Boett` (Böttcher coordinates). NEW: `Basic` (see
`MLC/Transport.lean`), and
in `section_12_3` the conclusion of Lemma 12.4 and (7.1). All of them are supplied for the actual
components in `MLC/Transport124.lean`. -/

@[expose] public section

section PartA

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate ENNReal

namespace MLC.Transport

/-! ## 1. One step -/

/--
**PROVED** (`BersR.motionQc`) [BR86, Theorem 1], with [MSS83]: a holomorphic motion of the plane
over the unit disk has dilatation at most `(1 + |s|)/(1 - |s|)` at the time `s`; here for `|s| ≤
1/2`.
-/
def MotionQc : Prop :=
  ∀ M : Motion, ∀ s : ℂ, ‖s‖ ≤ 1 / 2 → Centers.Qc 3 (M.H s)

/--
**PROVED** (`QcCompo.qcComp`; textbook, [Lehto-Virtanen, Section I.3.2]): dilatations multiply
under composition.
-/
def QcComp : Prop :=
  ∀ (κ κ' : ℝ) (h h' : ℂ ≃ₜ ℂ),
    1 ≤ κ → 1 ≤ κ' → Centers.Qc κ h → Centers.Qc κ' h' → Centers.Qc (κ * κ') (h.trans h')

/--
A labelled set `γ a`, `a ∈ ι`, that moves holomorphically over `S`, without collisions, and avoids
`W` and the marks `z_1, …, z_M`. For `Γ_0` this is the first paragraph of Section 12.3.
-/
structure Bdry (O : Obj) (S : Set ℂ) (M : ℕ) {ι : Type*} (γ : ι → ℂ → ℂ) : Prop where
  diff : ∀ a, DifferentiableOn ℂ (γ a) S
  inj : ∀ a b, ∀ μ ∈ S, γ a μ = γ b μ → ∀ μ' ∈ S, γ a μ' = γ b μ'
  ne_w : ∀ a, ∀ μ ∈ S, ∀ i, γ a μ ≠ O.w i μ
  ne_z : ∀ a, ∀ μ ∈ S, ∀ j, 1 ≤ j → j ≤ M → γ a μ ≠ O.z j μ

/-- `h` carries `F_μ^{-l}(Γ)` to `F_μ'^{-l}(Γ')` with the labels, and `W` to `W`. -/
structure Carry (O : Obj) (l : ℕ) {ι : Type*} (γ γ' : ι → ℂ → ℂ) (μ μ' : ℂ) (h : ℂ ≃ₜ ℂ) :
    Prop where
  lift : ∀ a x, (f (O.ψ μ))^[l * O.n] x = γ a μ → (f (O.ψ μ'))^[l * O.n] (h x) = γ' a μ'
  w : ∀ i, h (O.w i μ) = O.w i μ'

lemma Carry.trans {O : Obj} {l : ℕ} {ι : Type*} {γ γ' γ'' : ι → ℂ → ℂ} {μ μ' μ'' : ℂ}
    {h h' : ℂ ≃ₜ ℂ} (H : Carry O l γ γ' μ μ' h) (H' : Carry O l γ' γ'' μ' μ'' h') :
    Carry O l γ γ'' μ μ'' (h.trans h') :=
  ⟨fun a x hx => H'.lift a _ (H.lift a x hx), fun i => by
    rw [Homeomorph.trans_apply, H.w, H'.w]⟩

/--
**[Jas26b, Section 12.3], one step**: "we lift `Γ_0` under `F^l` and move its whole preimage by
simple continuation; we add `W` and the marks `z_1, …, z_m`. There is no collision, by invariance
and the
avoidance up to `(l+1)n`." The marks are carried only off the center (`m = 0` on the initial step).
-/
theorem step_motion {O : Obj} {Dm : Set ℂ} {N : ℕ} (B : Basic O Dm N) (hS : Slodkowski)
    {l m : ℕ} (hm : m ≤ O.n) (hN : (l + 1) * O.n + O.n ≤ 4 * N * O.n) {S : Set ℂ}
    (hSD : S ⊆ Dm) {ι : Type*} {γ : ι → ℂ → ℂ} (Γ : Bdry O S ((l + 1) * O.n) γ) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hφm : ∀ s ∈ ball (0 : ℂ) 1, φ s ∈ S)
    (h0 : m = 0 ∨ ∀ s ∈ ball (0 : ℂ) 1, φ s ≠ 0) :
    ∃ H : Motion,
      ∀ s ∈ ball (0 : ℂ) 1,
        Carry O l γ γ (φ 0) (φ s) (H.H s) ∧
          ∀ j, 1 ≤ j → j ≤ m → H.H s (O.z j (φ 0)) = O.z j (φ s) :=
  by
  have hDm : ∀ s ∈ ball (0 : ℂ) 1, φ s ∈ Dm := fun s hs => hSD (hφm s hs)
  have hψ : DifferentiableOn ℂ (fun s => O.ψ (φ s)) (ball 0 1) := B.ψ_diff.comp hφ hDm
  have hcv : Convex ℝ (ball (0 : ℂ) 1) :=
    convex_ball _
      _
        -- the critical values of `F^l` are avoided
  have hav :
    ∀ a,
      ∀ s ∈ ball (0 : ℂ) 1, ∀ j, 1 ≤ j → j ≤ l * O.n → γ a (φ s) ≠ (f (O.ψ (φ s)))^[j] 0 :=
    fun a s hs j h1 h2 =>
    Γ.ne_z a _ (hφm s hs) j h1 (h2.trans (Nat.mul_le_mul_right _ (Nat.le_succ l)))
  have hsec :
    ∀ p : { p : ι × ℂ // (f (O.ψ (φ 0)))^[l * O.n] p.2 = γ p.1 (φ 0) },
      ∃ G : ℂ → ℂ,
        DifferentiableOn ℂ G (ball 0 1) ∧
          G 0 = p.val.2 ∧
            ∀ s ∈ ball (0 : ℂ) 1, (f (O.ψ (φ s)))^[l * O.n] (G s) = γ p.val.1 (φ s) :=
    fun p =>
    root_section isOpen_ball hcv hψ (l * O.n) ((Γ.diff p.val.1).comp hφ hφm) (hav p.val.1)
      zero_D p.property
  choose G g1 g2 g3 using hsec
  have hw :
    ∀ i, ∀ s ∈ ball (0 : ℂ) 1, (f (O.ψ (φ s)))^[l * O.n] (O.w i (φ s)) = O.w i (φ s) :=
    fun i s hs => by
    rw [B.w_iter i _ (hDm s hs)]
    have : ∀ l : ℕ, O.w (i + (l * O.n : ℕ)) = O.w i := fun l => by
      induction l with
      | zero => simp
      | succ l ih => rw [← ih, ← B.w_per (i + (l * O.n : ℕ))]; congr 1; push_cast; ring
    rw [this]
  have hz : ∀ j s, (f (O.ψ (φ s)))^[l * O.n] (O.z j (φ s)) = O.z (l * O.n + j) (φ s) :=
    fun j s => by
      unfold Obj.z
      rw [Function.iterate_add_apply]
      -- collisions
  have cGw : ∀ p i, ∀ s ∈ ball (0 : ℂ) 1, G p s ≠ O.w i (φ s) := fun p i s hs h =>
    Γ.ne_w p.val.1 _ (hφm s hs) i (by rw [← g3 p s hs, h, hw i s hs])
  have cGz : ∀ p (j : Fin m), ∀ s ∈ ball (0 : ℂ) 1, G p s ≠ O.z (j + 1) (φ s) :=
    fun p j s hs h =>
    Γ.ne_z p.val.1 _ (hφm s hs) (l * O.n + (j + 1)) (by omega)
      (by have := j.isLt; rw [Nat.succ_mul]; omega) (by rw [← g3 p s hs, h, hz])
  have cwz : ∀ i (j : Fin m), ∀ s ∈ ball (0 : ℂ) 1, O.z (j + 1) (φ s) ≠ O.w i (φ s) :=
    fun i j s hs => by
    rcases h0 with h0 | h0
    · exact absurd j.isLt (by omega)
    · refine B.z_ne_w (hDm s hs) (h0 s hs) ?_ i
      have := j.isLt; rw [Nat.succ_mul] at hN; omega
  have czz :
    ∀ i j : Fin m, ∀ s ∈ ball (0 : ℂ) 1, O.z (i + 1) (φ s) = O.z (j + 1) (φ s) → i = j :=
    fun i j s hs h => by
    rcases h0 with h0 | h0
    · exact absurd j.isLt (by omega)
    · have hb : ∀ i : Fin m, (i : ℕ) + 1 ∈ Iic (4 * N * O.n) :=
      fun i => by have := i.isLt; rw [Nat.succ_mul] at hN; simp only [mem_Iic]; omega
      have := B.orbit_inj _ (hDm s hs) (h0 s hs) (hb i) (hb j) h
      exact Fin.ext (by omega)
  obtain ⟨H, hH⟩ :=
    labelled_motion hS (ι :=
      { p : ι × ℂ // (f (O.ψ (φ 0)))^[l * O.n] p.2 = γ p.1 (φ 0) } ⊕ (ℤ ⊕ Fin m))
      (Sum.elim G (Sum.elim (fun i s => O.w i (φ s)) (fun j s => O.z (j + 1) (φ s))))
      (by
        rintro (p | i | j)
        · exact g1 p
        · exact (B.w_diff i).comp hφ hDm
        · exact (B.z_diff _).comp hφ hDm)
      (by
        rintro (p | i | i) (q | j | j) s hs h t ht
        · simp only [Sum.elim_inl] at h ⊢
          have e : ∀ t ∈ ball (0 : ℂ) 1, γ p.val.1 (φ t) = γ q.val.1 (φ t) := fun t ht =>
            Γ.inj _ _ _ (hφm s hs) (by rw [← g3 p s hs, ← g3 q s hs, h]) _ (hφm t ht)
          exact
            root_uniq hcv.isPreconnected hψ.continuousOn (l * O.n) (g1 p).continuousOn
              (g1 q).continuousOn (fun t ht => by rw [g3 p t ht, g3 q t ht, e t ht])
              (fun t ht j h1 h2 => by rw [g3 p t ht]; exact hav _ t ht j h1 h2) hs h ht
        · exact absurd h (cGw p j s hs)
        · exact absurd h (cGz p j s hs)
        · exact absurd h.symm (cGw q i s hs)
        · exact B.w_inj i j _ (hDm s hs) h _ (hDm t ht)
        · exact absurd h.symm (cwz i j s hs)
        · exact absurd h.symm (cGz q i s hs)
        · exact absurd h (cwz j i s hs)
        · rw [czz i j s hs h])
  refine
    ⟨H, fun s hs =>
      ⟨⟨fun a x hx => ?_, fun i => hH (Sum.inr (Sum.inl i)) s hs⟩, fun j h1 h2 => ?_⟩⟩
  · have h := hH (Sum.inl ⟨(a, x), hx⟩) s hs
    simp only [Sum.elim_inl, g2] at h
    rw [h]; exact g3 ⟨(a, x), hx⟩ s hs
  · have h := hH (Sum.inr (Sum.inr ⟨j - 1, by omega⟩)) s hs
    simp only [Sum.elim_inr, show j - 1 + 1 = j by omega] at h
    exact h

/-! ## 2. The initial step -/

/--
`|z_i - w_i| ≤ 4|μ|/(1 - |μ|)² |e - w_i|` for every point `e` outside the basin of `w_i`, by Lemma
5.1(a) and Koebe.
-/
lemma near_center {c μ : ℂ} {n : ℕ} {Φ : ℕ → ℂ → ℂ} (C : AMap.Coords c n μ Φ) (hn : 0 < n)
    (hμ : ‖μ‖ < 1) (j : ℕ) {e : ℂ} (he : ∀ b ∈ ball (0 : ℂ) 1, Φ (j % n) b ≠ e) :
    ‖(f c)^[j] 0 - Φ (j % n) 0‖ ≤ 4 * ‖μ‖ / (1 - ‖μ‖) ^ 2 * ‖e - Φ (j % n) 0‖ :=
  by
  obtain ⟨b, h1, h2, h3⟩ := mark_mem C hn hμ j
  have hi := Nat.mod_lt j hn
  have h4 := MLC.Koebe.growth (C.diff _ hi) (C.inj _ hi) (mem_ball_zero_iff.1 h1)
  have h5 := omit_deriv (C.diff _ hi) (C.inj _ hi) he (mem_ball_self one_pos)
  have h0 : Φ (j % n) 0 - e ≠ 0 := sub_ne_zero.2 (he 0 (mem_ball_self one_pos))
  rw [deriv_sub_const, norm_div, norm_zero, sub_zero, div_one,
    div_le_iff₀ (norm_pos_iff.2 h0), norm_sub_rev (Φ (j % n) 0)] at h5
  have hd : 0 < 1 - ‖μ‖ := by linarith
  rw [h3]
  calc
    _ ≤ ‖deriv (Φ (j % n)) 0‖ * ‖b‖ / (1 - ‖b‖) ^ 2 := h4
    _ ≤ (4 * ‖e - Φ (j % n) 0‖) * ‖μ‖ / (1 - ‖μ‖) ^ 2 := by gcongr
    _ = _ := by ring

/--
**The initial step** ("the argument for the initial step in the proof of Lemma 7.2, with `ε_Δ` in
place of `ε₂`"): a point that is close to `w(s)`, relative to `|w'(s) - w(s)|`, comes from a point
of the disk about `w(0)` of radius `|w'(0) - w(0)|/C`, if `|s| ≤ ρ`; `ρ` depends only on `C`.
-/
theorem init_close (hSch : MLC.Near.Schottky) (C : ℝ) (hC : 1 ≤ C) :
    ∃ ρ : ℝ,
      0 < ρ ∧
        ρ ≤ 1 / 2 ∧
          ∀ (H : Motion) (w w' : ℂ → ℂ),
            DifferentiableOn ℂ w (ball 0 1) →
              DifferentiableOn ℂ w' (ball 0 1) →
                (∀ s ∈ ball (0 : ℂ) 1, H.H s (w 0) = w s) →
                  (∀ s ∈ ball (0 : ℂ) 1, H.H s (w' 0) = w' s) →
                    w 0 ≠ w' 0 →
                      ∀ s z : ℂ,
                        ‖s‖ ≤ ρ →
                          z ≠ w s →
                            z ≠ w' s →
                              ‖z - w s‖ ≤ 4 * ‖s‖ / (1 - ‖s‖) ^ 2 * ‖w' s - w s‖ →
                                ‖(H.H s).symm z - w 0‖ < ‖w' 0 - w 0‖ / C :=
  by
  obtain ⟨A, hA⟩ := hSch C
  have hA0 : 0 < |A| + 1 := by positivity
  refine
    ⟨min (1 / 2) (1 / (32 * (|A| + 1))), by positivity, min_le_left _ _,
      fun H w w' hw hw' h1 h2 hne s z hs hz hz' hle => ?_⟩
  have hs2 : ‖s‖ ≤ 1 / 2 := hs.trans (min_le_left _ _)
  have hs3 : ‖s‖ ≤ 1 / (32 * (|A| + 1)) := hs.trans (min_le_right _ _)
  have hsb : s ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
  set x := (H.H s).symm z with hx
  have hxz : H.H s x = z := by rw [hx, Homeomorph.apply_symm_apply]
  have hxw : x ≠ w 0 := fun h => hz (by rw [← hxz, h, h1 s hsb])
  have hxw' : x ≠ w' 0 := fun h => hz' (by rw [← hxz, h, h2 s hsb])
  by_contra! hc
  have hd0 : ∀ t ∈ ball (0 : ℂ) 1, H.H t x - w t ≠ 0 := fun t ht h =>
    hxw ((H.H t).injective (by rw [h1 t ht]; exact sub_eq_zero.1 h))
  have hd1 : ∀ t ∈ ball (0 : ℂ) 1, w' t - w t ≠ 0 := fun t ht h =>
    hne ((H.H t).injective (by rw [h1 t ht, h2 t ht]; exact (sub_eq_zero.1 h).symm))
  have h3 :=
    hA (fun t => (w' t - w t) / (H.H t x - w t)) ((hw'.sub hw).div ((H.hol x).sub hw) hd0)
      (fun t ht =>
        ⟨div_ne_zero (hd1 t ht) (hd0 t ht), fun h =>
          by
          rw [div_eq_one_iff_eq (hd0 t ht), sub_left_inj] at h
          exact hxw' ((H.H t).injective (by rw [h2 t ht, h]))⟩)
      (by
        simp only [H.start]
        rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hxw))]
        rw [div_le_iff₀ (by linarith)] at hc; linarith)
      s hs2
  simp only [hxz] at h3
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hz))] at h3
  have h4 : 0 < ‖w' s - w s‖ := norm_pos_iff.2 (hd1 s hsb)
  have h5 : 4 * ‖s‖ / (1 - ‖s‖) ^ 2 ≤ 16 * ‖s‖ :=
    by
    rw [div_le_iff₀ (by nlinarith [norm_nonneg s])]
    have : (1 / 2 : ℝ) ^ 2 ≤ (1 - ‖s‖) ^ 2 := by gcongr; linarith
    nlinarith [norm_nonneg s]
  have h6 : (|A| + 1) * (16 * ‖s‖) ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hs3; nlinarith
  have h7 : A * ‖z - w s‖ ≤ (|A| + 1) * (16 * ‖s‖ * ‖w' s - w s‖) :=
    mul_le_mul ((le_abs_self A).trans (by linarith)) (hle.trans (by gcongr)) (norm_nonneg _)
      hA0.le
  nlinarith

/-! ## 3. The composition -/

/--
The state after some steps: the map `h` from the center to the parameter `μ`, and the points `p_i`
of the center that it takes to the marks `z_i(μ)`, `1 ≤ i ≤ n`.
-/
structure State (O : Obj) (l : ℕ) {ι : Type*} (γ₀ γ : ι → ℂ → ℂ) (μ₀ μ : ℂ) (p : ℕ → ℂ)
    (κ : ℝ) (h : ℂ ≃ₜ ℂ) : Prop where
  qc : Centers.Qc κ h
  carry : Carry O l γ₀ γ μ₀ μ h
  marks : ∀ i, 1 ≤ i → i ≤ O.n → h (p i) = O.z i μ

/--
one more step, off the center; the labelled set may be described by another family `γ'` that
agrees with `γ` at the start of the step
-/
theorem State.next {O : Obj} {Dm : Set ℂ} {N : ℕ} (B : Basic O Dm N) (hS : Slodkowski)
    (hBR : MotionQc) (hQC : QcComp) {l : ℕ} (hN : (l + 1) * O.n + O.n ≤ 4 * N * O.n)
    {ι : Type*} {γ₀ γ γ' : ι → ℂ → ℂ} {μ₀ : ℂ} {p : ℕ → ℂ} {κ : ℝ} (hκ : 1 ≤ κ) {h : ℂ ≃ₜ ℂ}
    {φ : ℂ → ℂ} (H : State O l γ₀ γ μ₀ (φ 0) p κ h) {S : Set ℂ} (hSD : S ⊆ Dm)
    (Γ : Bdry O S ((l + 1) * O.n) γ') (e : ∀ a, γ a (φ 0) = γ' a (φ 0))
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hφm : ∀ s ∈ ball (0 : ℂ) 1, φ s ∈ S)
    (h0 : ∀ s ∈ ball (0 : ℂ) 1, φ s ≠ 0) {s : ℂ} (hs : ‖s‖ ≤ 1 / 2) :
    ∃ h', State O l γ₀ γ' μ₀ (φ s) p (κ * 3) h' :=
  by
  obtain ⟨M, hM⟩ := step_motion B hS le_rfl hN hSD Γ hφ hφm (Or.inr h0)
  obtain ⟨h1, h2⟩ := hM s (mem_ball_zero_iff.2 (by linarith))
  refine
    ⟨h.trans (M.H s), hQC κ 3 _ _ hκ (by norm_num) H.qc (hBR M s hs),
      ⟨fun a x hx => h1.lift a _ ((H.carry.lift a x hx).trans (e a)), fun i => ?_⟩,
      fun i hi1 hi2 => ?_⟩
  · rw [Homeomorph.trans_apply, H.carry.w, h1.w]
  · rw [Homeomorph.trans_apply, H.marks i hi1 hi2, h2 i hi1 hi2]

/-- several steps inside one parameter set -/
theorem State.steps {O : Obj} {Dm : Set ℂ} {N : ℕ} (B : Basic O Dm N) (hS : Slodkowski)
    (hBR : MotionQc) (hQC : QcComp) {l : ℕ} (hN : (l + 1) * O.n + O.n ≤ 4 * N * O.n)
    {ι : Type*} {γ₀ γ : ι → ℂ → ℂ} {μ₀ : ℂ} {p : ℕ → ℂ} {κ : ℝ} (hκ : 1 ≤ κ) {S : Set ℂ}
    (hSD : S ⊆ Dm) (Γ : Bdry O S ((l + 1) * O.n) γ) {φ : ℕ → ℂ → ℂ} {sq : ℕ → ℂ} {K : ℕ}
    (hφ : ∀ i < K, DifferentiableOn ℂ (φ i) (ball 0 1))
    (hφm : ∀ i < K, ∀ s ∈ ball (0 : ℂ) 1, φ i s ∈ S)
    (h0 : ∀ i < K, ∀ s ∈ ball (0 : ℂ) 1, φ i s ≠ 0) (hsq : ∀ i < K, ‖sq i‖ ≤ 1 / 2)
    (hl : ∀ i < K, φ (i + 1) 0 = φ i (sq i)) (H : ∃ h, State O l γ₀ γ μ₀ (φ 0 0) p κ h) :
    ∃ h, State O l γ₀ γ μ₀ (φ K 0) p (κ * 3 ^ K) h := by
  induction K with
  | zero => simpa using H
  | succ K
    ih =>
    obtain ⟨h, hh⟩ :=
      ih (fun i hi => hφ i (by omega)) (fun i hi => hφm i (by omega))
        (fun i hi => h0 i (by omega)) (fun i hi => hsq i (by omega)) fun i hi =>
        hl i (by omega)
    have h3 : (1 : ℝ) ≤ 3 ^ K := one_le_pow₀ (by norm_num)
    obtain ⟨h', hh'⟩ :=
      hh.next B hS hBR hQC hN (one_le_mul_of_one_le_of_one_le hκ h3) hSD Γ (fun a => rfl)
        (hφ K (by omega)) (hφm K (by omega)) (h0 K (by omega)) (hsq K (by omega))
    exact ⟨h', by rw [hl K (by omega), pow_succ, ← mul_assoc]; exact hh'⟩

/-- the interior steps stay in the unit disk, off the center -/
lemma radStep_mem {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ₃ r : ℝ} (h0 : 0 < ρ₃) (h1 : ρ₃ ≤ 1)
    (hr1 : ρ₃ ≤ r) (hr2 : r < 1) {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1) :
    radStep ζ ρ₃ r s ∈ ball (0 : ℂ) 1 ∧ radStep ζ ρ₃ r s ≠ 0 :=
  by
  rw [mem_ball_zero_iff] at hs
  have h3 := norm_real_mul (by linarith : 0 ≤ r) hζ
  have h4 : ‖((ρ₃ * (1 - r) / 2 : ℝ) : ℂ) * s‖ ≤ ρ₃ * (1 - r) / 2 :=
    by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
    exact mul_le_of_le_one_right (by nlinarith) hs.le
  constructor
  · rw [mem_ball_zero_iff, radStep]
    calc
      _ ≤ ‖(r : ℂ) * ζ‖ + ‖((ρ₃ * (1 - r) / 2 : ℝ) : ℂ) * s‖ := norm_add_le _ _
      _ < 1 := by rw [h3]; nlinarith
  · intro h
    rw [radStep] at h
    have h5 : ‖(r : ℂ) * ζ‖ = ‖((ρ₃ * (1 - r) / 2 : ℝ) : ℂ) * s‖ := by
      rw [eq_neg_of_add_eq_zero_left h, norm_neg]
    rw [h3] at h5; nlinarith

lemma w_mod {O : Obj} {Dm : Set ℂ} {N : ℕ} (B : Basic O Dm N) (i : ℤ) :
    (i % O.n).toNat < O.n ∧ O.w ((i % O.n).toNat : ℕ) = O.w i :=
  by
  have hn : (0 : ℤ) < O.n := by exact_mod_cast B.n_pos
  have h2 := Int.emod_lt_of_pos i hn
  have h3 := Int.emod_nonneg i hn.ne'
  refine ⟨by omega, ?_⟩
  rw [Int.toNat_of_nonneg h3]
  have h1 : ∀ m : ℤ, O.w (i % O.n + m * O.n) = O.w (i % O.n) := fun m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [← ih, ← B.w_per (i % O.n + m * O.n)]; congr 1; ring
    | pred m ih => rw [← ih, ← B.w_per (i % O.n + (-m - 1) * O.n)]; congr 1; ring
  rw [← h1 (i / O.n), mul_comm, Int.emod_add_mul_ediv]

/-- the nearest other point of `W` -/
lemma exists_near {O : Obj} {Dm : Set ℂ} {N : ℕ} (B : Basic O Dm N) (_h0 : (0 : ℂ) ∈ Dm)
    (hW : ∀ i : ℤ, ∃ j, O.w j 0 ≠ O.w i 0) (i : ℤ) :
    ∃ j, O.w j 0 ≠ O.w i 0 ∧ ‖O.w j 0 - O.w i 0‖ = MLC.Cusp.spacing (O.W 0) (O.w i 0) :=
  by
  have hfin : (O.W 0).Finite :=
    by
    refine ((Finset.range O.n).finite_toSet.image fun j : ℕ => O.w j 0).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨(i % O.n).toNat, by simpa using (w_mod B i).1, by simp only [(w_mod B i).2]⟩
  obtain ⟨j, hj⟩ := hW i
  obtain ⟨y, ⟨⟨j', rfl⟩, hy2⟩, hy3⟩ :=
    (hfin.subset (sdiff_subset (t := {O.w i 0}))).isClosed.exists_infDist_eq_dist
      ⟨_, ⟨j, rfl⟩, hj⟩ (O.w i 0)
  exact ⟨j', hy2, by rw [MLC.Cusp.spacing, hy3, dist_eq_norm, norm_sub_rev]⟩

/-- **The marked motion of Section 12.3.** `C` is the constant of the disks `Δ_i = D(w_i, σ_i/C)`;
`ρ₃ ≤ ρ_Δ(C)` is the end of the initial step. `γ` is the moving labelled boundary `Γ_0` over the
unit
disk, `γ'` over the half disk of the last step, and they agree at `μ_*`. The points `p_i =
h⁻¹(z_i)` lie in `Δ_i`, and for every parameter of the quarter disk of the last step there is a
homeomorphism `h` of
the plane with dilatation at most `3^{m+2}`, `m ≤ 1 + (8/ρ₃) log⁺(16/εₛ)`, that carries
`F^{-l}(Γ_0)` with its labels, `W`, and `p_i` to `z_i`. -/
theorem exists_marked (hSch : MLC.Near.Schottky) (hS : Slodkowski) (hBR : MotionQc) (hQC : QcComp)
    (C : ℝ) (hC : 1 ≤ C) : ∃ ρΔ : ℝ, 0 < ρΔ ∧ ρΔ ≤ 1 / 2 ∧
    ∀ (O : Obj) (Dm : Set ℂ) (N : ℕ), Basic O Dm N → ∀ l : ℕ, (l + 1) * O.n + O.n ≤ 4 * N * O.n →
        ∀ (ζ : ℂ) (εₛ ρ₃ : ℝ), ‖ζ‖ = 1 → 0 < εₛ → εₛ ≤ 1 → ball (0 : ℂ) 1 ∪ ball ζ εₛ ⊆ Dm →
      0 < ρ₃ → ρ₃ ≤ ρΔ → ∀ Φ : ℕ → ℂ → ℂ, AMap.Coords (O.ψ (ρ₃ * ζ)) O.n (ρ₃ * ζ) Φ → (∀ j : ℕ,
          Φ (j % O.n) 0 = O.w j (ρ₃ * ζ)) →
      ∀ {ι : Type*} (γ γ' : ι → ℂ → ℂ), Bdry O (ball 0 1) ((l + 1) * O.n) γ → Bdry O (lastStep ζ
          εₛ '' ball 0 (1 / 2)) ((l + 1) * O.n) γ' →
        (∀ a, γ a (lastStep ζ εₛ 0) = γ' a (lastStep ζ εₛ 0)) →
      ∃ m : ℕ, (m : ℝ) ≤ 1 + 8 / ρ₃ * max 0 (Real.log (16 / εₛ)) ∧ ∃ p : ℕ → ℂ, (∀ i : ℕ,
          i ≤ O.n → p i ∈ ball (O.w i 0) (MLC.Cusp.spacing (O.W 0) (O.w i 0) / C)) ∧
        ∀ s : ℂ, ‖s‖ ≤ 1 / 4 → ∃ h, State O l γ γ' 0 (lastStep ζ εₛ s) p (3 ^ (m + 2)) h := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := init_close hSch C hC
  refine ⟨ρ, hρ0, hρ1, fun O Dm N B l hN ζ εₛ ρ₃ hζ hεₛ hεₛ1 hDm h30 h3ρ Φ hΦ hΦw ι γ γ' Γ Γ' e =>
      ?_⟩
  have hn := B.n_pos
  have hD : ball (0 : ℂ) 1 ⊆ Dm := subset_union_left.trans hDm
  have hn2 : 2 ≤ O.n := B.two_le.trans (Nat.le_mul_of_pos_right _ B.nm_pos)
  have hμn : ‖(ρ₃ : ℂ) * ζ‖ = ρ₃ := norm_real_mul h30.le hζ
  have hμb : (ρ₃ : ℂ) * ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by rw [hμn]; linarith)
  have hμ0 : (ρ₃ : ℂ) * ζ ≠ 0 := norm_pos_iff.1 (by rw [hμn]; exact h30)
  -- `W` has two points
  have hW : ∀ i : ℤ, ∃ j, O.w j 0 ≠ O.w i 0 := fun i => by
    by_contra! hc
    have h1 := (hc ((0 : ℕ) : ℤ)).trans (hc ((1 : ℕ) : ℤ)).symm
    have h2 := B.w_inj _ _ 0 (hD zero_D) h1 _ (hD hμb)
    rw [← hΦw, ← hΦw, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : 1 < O.n)] at h2
    exact disjoint_left.1 (hΦ.disj 0 hn 1 (by omega) (by norm_num)) ⟨0, zero_D, rfl⟩ ⟨0, zero_D,
        h2.symm⟩
  -- the initial step
  obtain ⟨M, hM⟩ := step_motion B hS (m := 0) (Nat.zero_le _) hN hD Γ (φ := fun s => s)
      differentiableOn_id (fun s hs => hs) (Or.inl rfl)
  obtain ⟨h1, -⟩ := hM _ hμb
  set p : ℕ → ℂ := fun i => (M.H ((ρ₃ : ℂ) * ζ)).symm (O.z i ((ρ₃ : ℂ) * ζ)) with hp
  have hzN : ∀ i : ℕ, i ≤ O.n → i + O.n ≤ 4 * N * O.n :=
    fun i hi => by rw [Nat.succ_mul] at hN; omega
  have hp1 : ∀ i : ℕ, i ≤ O.n → p i ∈ ball (O.w i 0) (MLC.Cusp.spacing (O.W 0) (O.w i 0) / C) :=
      fun i hi => by
    obtain ⟨j, hj1, hj2⟩ := exists_near B (hD zero_D) hW i
    rw [mem_ball_iff_norm, ← hj2]
    have hw : ∀ (i : ℤ), ∀ s ∈ ball (0 : ℂ) 1, M.H s (O.w i 0) = O.w i s := fun i s hs => (hM s
        hs).1.w i
    have hne : O.w j ((ρ₃ : ℂ) * ζ) ≠ O.w i ((ρ₃ : ℂ) * ζ) := fun h => hj1 (B.w_inj _ _ _ (hD hμb)
        h _ (hD zero_D))
    refine hρ M (O.w i) (O.w j) ((B.w_diff i).mono hD) ((B.w_diff j).mono hD) (hw i) (hw j)
        hj1.symm _ _ (by rw [hμn]; exact h3ρ) ?_ ?_ ?_
    · exact B.z_ne_w (hD hμb) hμ0 (hzN i hi) _
    · exact B.z_ne_w (hD hμb) hμ0 (hzN i hi) _
    · have h2 := near_center hΦ hn (by rw [hμn]; linarith) i (e := O.w j ((ρ₃ : ℂ) * ζ))
        fun b hb h => ?_
      · rw [hΦw] at h2; exact h2
      · obtain ⟨h3, h4⟩ := w_mod B j
        rw [← h4, ← hΦw, Nat.mod_eq_of_lt h3] at h
        by_cases h5 : (j % O.n).toNat = i % O.n
        · exact hne (by rw [← h4, h5, ← hΦw, Nat.mod_mod, hΦw])
        · exact disjoint_left.1 (hΦ.disj _ h3 _ (Nat.mod_lt i hn) h5) ⟨0, zero_D, rfl⟩ ⟨b, hb, h⟩
  have st0 : State O l γ γ 0 ((ρ₃ : ℂ) * ζ) p 3 (M.H ((ρ₃ : ℂ) * ζ)) :=
    ⟨hBR M _ (by rw [hμn]; linarith), h1,
      fun i _ _ => by rw [hp]; exact Homeomorph.apply_symm_apply _ _⟩
  -- the interior steps
  obtain ⟨m, hm1, hm2⟩ := MLC.LoopLength.radial_steps h30 (by linarith : ρ₃ ≤ 1) hεₛ
  have hρε : ρ₃ ≤ 1 - εₛ / 16 := by linarith
  have hB := rr_bounds h30 hρε hεₛ
  have hrrm : rr ρ₃ εₛ m = 1 - εₛ / 16 := by
    refine le_antisymm (hB m).2.1 ?_
    have := (hB m).2.2
    have : max ((1 - ρ₃ / 8) ^ m * (1 - ρ₃)) (εₛ / 16) ≤ εₛ / 16 := max_le hm1 le_rfl
    linarith
  have hrlt : ∀ i, rr ρ₃ εₛ i < 1 := fun i => by linarith [(hB i).2.1]
  set sq : ℕ → ℂ := fun i => (((rr ρ₃ εₛ (i + 1) - rr ρ₃ εₛ i) / (ρ₃ * (1 - rr ρ₃ εₛ i) / 2) : ℝ)
      : ℂ) * ζ with hsq
  have hden : ∀ j : ℕ, 0 < ρ₃ * (1 - rr ρ₃ εₛ j) / 2 := fun j => by
    have h1 : 0 < 1 - rr ρ₃ εₛ j := by linarith [hrlt j]
    positivity
  obtain ⟨h, hh⟩ := State.steps B hS hBR hQC hN (by norm_num : (1 : ℝ) ≤ 3) hD Γ (φ :=
      fun i => radStep ζ ρ₃ (rr ρ₃ εₛ i)) (sq := sq) (K := m)
    (fun i _ => by unfold radStep; fun_prop) (fun i _ s hs => (radStep_mem hζ h30 (by linarith)
        (hB i).1 (hrlt i) hs).1)
    (fun i _ s hs => (radStep_mem hζ h30 (by linarith) (hB i).1 (hrlt i) hs).2) (fun i _ => by
      have h2 := rr_succ_le (ρ₃ := ρ₃) (εₛ := εₛ) i
      have h3 := rr_le_succ h30 hρε hεₛ i
      rw [hsq]
      simp only
      rw [norm_real_mul (div_nonneg (by linarith) (hden i).le) hζ, div_le_iff₀ (hden i)]
      linarith [hden i]) (fun i _ => by
      simp only [radStep, hsq, mul_zero, add_zero]
      rw [← mul_assoc, ← ofReal_mul, mul_div_cancel₀ _ (hden i).ne', ← add_mul, ← ofReal_add];
          congr 2; ring)
    ⟨_, by simpa [radStep, rr] using st0⟩
  have e0 : radStep ζ ρ₃ (rr ρ₃ εₛ m) 0 = lastStep ζ εₛ 0 := by simp [radStep, lastStep, hrrm]
  simp only [e0] at hh
  refine ⟨m, hm2, p, hp1, fun s hs => ?_⟩
  -- the last step
  have hh' : State O l γ γ 0 (lastStep ζ εₛ ((1 / 2 : ℂ) * 0)) p (3 * 3 ^ m) h :=
      by rw [mul_zero]; exact hh
  have hhalf : ∀ s ∈ ball (0 : ℂ) 1, (1 / 2 : ℂ) * s ∈ ball (0 : ℂ) (1 / 2) := fun s hs => by
    rw [mem_ball_zero_iff] at hs ⊢; rw [norm_mul]; norm_num; linarith
  have hlast : ∀ s ∈ ball (0 : ℂ) (1 / 2), ‖lastStep ζ εₛ s - ζ‖ < εₛ / 2 := fun s hs => by
    rw [mem_ball_zero_iff] at hs
    have h1 := (MLC.LoopLength.last_step hζ hεₛ).1
    have : lastStep ζ εₛ s - ζ = ((((1 - εₛ / 16 : ℝ) : ℂ)) * ζ - ζ) + ((εₛ / 2 : ℝ) : ℂ) * s :=
        by rw [lastStep]; ring
    rw [this]
    refine (norm_add_le _ _).trans_lt ?_
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; nlinarith
  have h3m : (1 : ℝ) ≤ 3 * 3 ^ m := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by
      norm_num))
  obtain ⟨h', hh''⟩ := State.next B hS hBR hQC hN h3m (φ := fun s => lastStep ζ εₛ ((1 / 2 : ℂ)
      * s)) hh' (S := lastStep ζ εₛ '' ball 0 (1 / 2)) (by
      rintro _ ⟨s, hs, rfl⟩
      exact hDm (Or.inr (mem_ball_iff_norm.2 (by linarith [hlast s hs])))) Γ' (fun a => by
          simp only [mul_zero]; exact e a)
    (by unfold lastStep; fun_prop) (fun s hs => ⟨_, hhalf s hs, rfl⟩) (fun s hs h0 => by
      have := hlast _ (hhalf s hs)
      rw [h0, zero_sub, norm_neg, hζ] at this; linarith) (s := 2 * s)
          (by rw [norm_mul]; norm_num; linarith)
  refine ⟨h', ?_⟩
  have e1 : lastStep ζ εₛ ((1 / 2 : ℂ) * (2 * s)) = lastStep ζ εₛ s := by congr 1; ring
  have e2 : (3 : ℝ) ^ (m + 2) = 3 * 3 ^ m * 3 := by ring
  simp only [e1] at hh''
  rw [e2]; exact hh''

end MLC.Transport

end PartA

section PartB

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate ENNReal
open MLC.FinOrb

namespace MLC.Transport

/-! ## 4. The labelled boundary `Γ_0` -/

/--
**PROVED where used** (`Transport.obj_boett`; Böttcher coordinates [DH85], [Mil06, Theorems 9.1,
9.3 and 18.10]). `β_c`, the inverse Böttcher map, is holomorphic in `(c, w)` above the height of
the critical point, and on the
whole exterior if `K_c` is connected. `κ t`, `0 ≤ t ≤ 1`, is the point `β_c(e^{1 + 2πi(ϑ_- + t(ϑ_+
- ϑ_-))})` of the cap at height `1` (in the normalization of `Basic.y_Gr`), and `Y σ d`, `d ≥ 0`,
the
point of depth `d` of the ray `σ`; for parameters in the unit disk the whole rays exist, and `Y`
extends `O.y`.
-/
structure Boett (O : Obj) (Dm : Set ℂ) (N : ℕ) (κ : ℝ → ℂ → ℂ) (Y : Bool → ℝ → ℂ → ℂ) :
    Prop where
  κ_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (κ t) Dm
  κ_cont : ∀ μ ∈ Dm, ContinuousOn (fun t => κ t μ) (Icc 0 1)
  κ_Gr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ μ ∈ Dm, Gr (O.ψ μ) (κ t μ) = 1
  κ_inj : ∀ μ ∈ Dm, InjOn (fun t => κ t μ) (Icc 0 1)
  κ_zero : ∀ μ ∈ Dm, κ 0 μ = O.y false 0 μ
  κ_one : ∀ μ ∈ Dm, κ 1 μ = O.y true 0 μ
  y_joint :
    ∀ σ,
      ContinuousOn (fun q : ℂ × ℝ => O.y σ q.2 q.1) (Dm ×ˢ Icc (0 : ℝ) ((N + 2) * O.n : ℕ))
  Y_eq :
    ∀ σ, ∀ μ ∈ ball (0 : ℂ) 1, ∀ d ∈ Icc (0 : ℝ) ((N + 2) * O.n : ℕ), Y σ d μ = O.y σ d μ
  Y_diff : ∀ σ, ∀ d, 0 ≤ d → DifferentiableOn ℂ (Y σ d) (ball 0 1)
  Y_cont : ∀ σ, ∀ μ ∈ ball (0 : ℂ) 1, ContinuousOn (fun d => Y σ d μ) (Ici 0)
  Y_back : ∀ σ, ∀ μ ∈ ball (0 : ℂ) 1, ∀ d, 0 ≤ d → O.F μ (Y σ (d + O.n) μ) = Y σ d μ

/-- the labels of `Γ_0`: the cap, the open tails, and the vertex -/
inductive Lab0
  | cap (t : Icc (0 : ℝ) 1)
  | y (σ : Bool) (d : Ioi (0 : ℝ))
  | vertex

/-- the labelled points of `Γ_0` -/
noncomputable def Lab0.val (O : Obj) (κ : ℝ → ℂ → ℂ) (Y : Bool → ℝ → ℂ → ℂ) : Lab0 → ℂ → ℂ
  | .cap t => κ t
  | .y σ d => Y σ d
  | .vertex => O.α

/-- depth `d` as `d₀ + i n`, `0 < d₀ ≤ n` -/
lemma depth_split {n : ℕ} (hn : 0 < n) {d : ℝ} (hd : 0 < d) :
    ∃ (i : ℕ) (d₀ : ℝ), 0 < d₀ ∧ d₀ ≤ n ∧ d = d₀ + i * n :=
  by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 1 ≤ ⌈d / n⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
  have h2 := Nat.le_ceil (d / n)
  have h3 := Nat.ceil_lt_add_one (show 0 ≤ d / n by positivity)
  rw [div_le_iff₀ hn'] at h2
  refine ⟨⌈d / n⌉₊ - 1, d - (⌈d / n⌉₊ - 1 : ℕ) * n, ?_, ?_, by ring⟩ <;>
      rw [Nat.cast_sub h1] <;>
    push_cast
  · have : (⌈d / n⌉₊ : ℝ) - 1 < d / n := by linarith
    rw [lt_div_iff₀ hn'] at this; linarith
  · linarith

section bdry
variable {O : Obj} {Dm : Set ℂ} {N : ℕ} {κ : ℝ → ℂ → ℂ} {Y : Bool → ℝ → ℂ → ℂ}

/--
the tails over a parameter set `S`: they agree with the known arcs, and `F` lowers the depth by `n`
-/
structure Tails (O : Obj) (S : Set ℂ) (N : ℕ) (T : Bool → ℝ → ℂ → ℂ) : Prop where
  known : ∀ σ, ∀ μ ∈ S, ∀ d : ℝ, 0 < d → d ≤ ((N + 2) * O.n : ℕ) → T σ d μ = O.y σ d μ
  back : ∀ σ, ∀ μ ∈ S, ∀ d : ℝ, 0 < d → O.F μ (T σ (d + O.n) μ) = T σ d μ
  diff : ∀ σ, ∀ d : ℝ, 0 < d → DifferentiableOn ℂ (T σ d) S

lemma Tails.back_iter {S : Set ℂ} {T : Bool → ℝ → ℂ → ℂ} (h : Tails O S N T) (σ : Bool)
    {μ : ℂ} (hμ : μ ∈ S) {d : ℝ} (hd : 0 < d) (i : ℕ) :
    (f (O.ψ μ))^[i * O.n] (T σ (d + i * O.n) μ) = T σ d μ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := h.back σ μ hμ (d + i * O.n) (by positivity)
    rw [Nat.succ_mul, Function.iterate_add_apply,
      show d + ((i + 1 : ℕ) : ℝ) * O.n = d + i * O.n + O.n by push_cast; ring]
    unfold Obj.F at h1
    rw [h1, ih]

/-- heights and separation of the tails -/
lemma Tails.Gr_eq (B : Basic O Dm N) {S : Set ℂ} (hS : S ⊆ Dm) {T : Bool → ℝ → ℂ → ℂ}
    (h : Tails O S N T) (σ : Bool) {μ : ℂ} (hμ : μ ∈ S) {d : ℝ} (hd : 0 < d) :
    Gr (O.ψ μ) (T σ d μ) = (2 : ℝ) ^ (-d) :=
  by
  obtain ⟨i, d₀, h0, h1, rfl⟩ := depth_split B.n_pos hd
  have h2 := h.back_iter σ hμ h0 i
  have h3 : d₀ ≤ ((N + 2) * O.n : ℕ) :=
    h1.trans (by exact_mod_cast Nat.le_mul_of_pos_left _ (by omega))
  have h4 := congrArg (Gr (O.ψ μ)) h2
  rw [Gr_iter, h.known σ μ hμ d₀ h0 h3, B.y_Gr σ d₀ ⟨h0.le, h3⟩ μ (hS hμ)] at h4
  have h5 : (2 : ℝ) ^ (-(d₀ + i * O.n)) = (2 : ℝ) ^ (-d₀) / 2 ^ (i * O.n) := by
    rw [neg_add, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num) (i * O.n : ℝ), ←
      Nat.cast_mul, Real.rpow_natCast, div_eq_mul_inv]
  rw [h5, ← h4]; field_simp

lemma Tails.inj (B : Basic O Dm N) {S : Set ℂ} (hS : S ⊆ Dm) {T : Bool → ℝ → ℂ → ℂ}
    (h : Tails O S N T) {σ σ' : Bool} {μ : ℂ} (hμ : μ ∈ S) {d d' : ℝ} (hd : 0 < d)
    (hd' : 0 < d') (e : T σ d μ = T σ' d' μ) : σ = σ' ∧ d = d' :=
  by
  have h1 := congrArg (Gr (O.ψ μ)) e
  rw [h.Gr_eq B hS σ hμ hd, h.Gr_eq B hS σ' hμ hd'] at h1
  have h2 : d = d' := by
    have := congrArg (Real.logb 2) h1
    rwa [Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_rpow (by norm_num) (by norm_num), neg_inj] at this
  subst h2
  refine ⟨?_, rfl⟩
  obtain ⟨i, d₀, h0, h5, rfl⟩ := depth_split B.n_pos hd
  have h3 : d₀ ≤ ((N + 2) * O.n : ℕ) :=
    h5.trans (by exact_mod_cast Nat.le_mul_of_pos_left _ (by omega))
  have h4 := h.back_iter σ hμ h0 i
  rw [e, h.back_iter σ' hμ h0 i, h.known σ' μ hμ d₀ h0 h3, h.known σ μ hμ d₀ h0 h3] at h4
  exact B.y_inj σ σ' d₀ μ (hS hμ) h4.symm

/--
**`Γ_0` as a moving labelled set** over `S`: only the avoidance of the marks by the deep parts of
the tails, and by the vertex, remains to be checked.
-/
theorem Tails.bdry (B : Basic O Dm N) (K : Boett O Dm N κ Y) {S : Set ℂ} (hS : S ⊆ Dm)
    {T : Bool → ℝ → ℂ → ℂ} (h : Tails O S N T) {M : ℕ}
    (hM : M + (N + 2) * O.n ≤ 4 * N * O.n)
    (hT :
      ∀ σ,
        ∀ μ ∈ S, ∀ d : ℝ, ((N + 2) * O.n : ℕ) < d → ∀ j, 1 ≤ j → j ≤ M → T σ d μ ≠ O.z j μ)
    (hα : ∀ μ ∈ S, ∀ j, 1 ≤ j → j ≤ M → O.α μ ≠ O.z j μ) : Bdry O S M (Lab0.val O κ T) :=
  by
  have hGα : ∀ μ ∈ S, Gr (O.ψ μ) (O.α μ) = 0 := fun μ hμ => B.Gr_v 0 (hS hμ)
  have hGT : ∀ σ, ∀ μ ∈ S, ∀ d : Ioi (0 : ℝ), Gr (O.ψ μ) (T σ d μ) = (2 : ℝ) ^ (-(d : ℝ)) :=
    fun σ μ hμ d => h.Gr_eq B hS σ hμ d.property
  have hlt : ∀ d : Ioi (0 : ℝ), (2 : ℝ) ^ (-(d : ℝ)) < 1 := fun d =>
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.2 d.property)
  have hpos : ∀ d : ℝ, 0 < (2 : ℝ) ^ (-d) := fun d => by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (t | ⟨σ, d⟩ | _)
    · exact (K.κ_diff t t.property).mono hS
    · exact h.diff σ d d.property
    · exact (B.v_diff 0).mono hS
  · rintro (t | ⟨σ, d⟩ | _) (t' | ⟨σ', d'⟩ | _) μ hμ e
    · rw [Subtype.ext (K.κ_inj μ (hS hμ) t.property t'.property e)]; exact fun _ _ => rfl
    · have := congrArg (Gr (O.ψ μ)) e
      simp only [Lab0.val] at this
      rw [K.κ_Gr t t.property μ (hS hμ), hGT σ' μ hμ d'] at this
      exact absurd this (hlt d').ne'
    · have := congrArg (Gr (O.ψ μ)) e
      simp only [Lab0.val] at this
      rw [K.κ_Gr t t.property μ (hS hμ), hGα μ hμ] at this
      exact absurd this one_ne_zero
    · have := congrArg (Gr (O.ψ μ)) e
      simp only [Lab0.val] at this
      rw [K.κ_Gr t' t'.property μ (hS hμ), hGT σ μ hμ d] at this
      exact absurd this (hlt d).ne
    · obtain ⟨h1, h2⟩ := h.inj B hS hμ d.property d'.property e
      rw [h1, Subtype.ext h2]; exact fun _ _ => rfl
    · have := congrArg (Gr (O.ψ μ)) e
      simp only [Lab0.val] at this
      rw [hGT σ μ hμ d, hGα μ hμ] at this
      exact absurd this (hpos d).ne'
    · have := congrArg (Gr (O.ψ μ)) e
      simp only [Lab0.val] at this
      rw [K.κ_Gr t' t'.property μ (hS hμ), hGα μ hμ] at this
      exact absurd this.symm one_ne_zero
    · have := congrArg (Gr (O.ψ μ)) e
      simp only [Lab0.val] at this
      rw [hGT σ' μ hμ d', hGα μ hμ] at this
      exact absurd this.symm (hpos d').ne'
    · exact fun _ _ => rfl
  · rintro (t | ⟨σ, d⟩ | _) μ hμ i e
    · have := congrArg (Gr (O.ψ μ)) e
      simp only [Lab0.val] at this
      rw [K.κ_Gr t t.property μ (hS hμ), B.Gr_w i (hS hμ)] at this
      exact one_ne_zero this
    · have := congrArg (Gr (O.ψ μ)) e
      simp only [Lab0.val] at this
      rw [hGT σ μ hμ d, B.Gr_w i (hS hμ)] at this
      exact (hpos d).ne' this
    · exact B.wv i 0 μ (hS hμ) e.symm
  · rintro (t | ⟨σ, d⟩ | _) μ hμ j h1 h2 e
    · have h3 := B.z_Gr_lt (j := j) (by omega) (d := 0) ⟨le_rfl, by positivity⟩ (hS hμ)
      have := congrArg (Gr (O.ψ μ)) e
      simp only [Lab0.val] at this
      rw [K.κ_Gr t t.property μ (hS hμ)] at this
      rw [← this, neg_zero, Real.rpow_zero] at h3
      exact lt_irrefl _ h3
    · simp only [Lab0.val] at e
      rcases le_or_gt (d : ℝ) ((N + 2) * O.n : ℕ) with h3 | h3
      · rw [h.known σ μ hμ d d.property h3] at e
        exact B.y_ne_z ⟨le_of_lt d.property, h3⟩ (hS hμ) (by omega) e
      · exact hT σ μ hμ d h3 j h1 h2 e
    · exact hα μ hμ j h1 h2 e

/-- the tails over the unit disk -/
lemma Boett.tails (_B : Basic O Dm N) (K : Boett O Dm N κ Y) : Tails O (ball 0 1) N Y :=
  ⟨fun σ μ hμ d h0 h1 => K.Y_eq σ μ hμ d ⟨h0.le, h1⟩, fun σ μ hμ d h0 =>
    K.Y_back σ μ hμ d h0.le, fun σ d h0 => K.Y_diff σ d h0.le⟩

/--
**`Γ_0` over the unit disk**: "in the interior this avoidance holds because the points `z_j` lie
in the basins". `hin`: `K_c` is connected; `h0`: at the center `z_1` is a point of `W`.
-/
theorem Boett.bdry (B : Basic O Dm N) (K : Boett O Dm N κ Y) (hD : ball (0 : ℂ) 1 ⊆ Dm)
    (hin : ∀ μ ∈ ball (0 : ℂ) 1, Gr (O.ψ μ) 0 = 0) (h0 : ∃ i, O.z 1 0 = O.w i 0) {M : ℕ}
    (hM : M + (N + 2) * O.n ≤ 4 * N * O.n) : Bdry O (ball 0 1) M (Lab0.val O κ Y) :=
  by
  refine (K.tails B).bdry B K hD hM (fun σ μ hμ d hd j _ _ e => ?_) fun μ hμ j h1 h2 e => ?_
  · have hd0 : 0 < d := lt_of_le_of_lt (Nat.cast_nonneg _) hd
    have := congrArg (Gr (O.ψ μ)) e
    rw [(K.tails B).Gr_eq B hD σ hμ hd0] at this
    unfold Obj.z at this
    rw [Gr_iter, hin μ hμ, mul_zero] at this
    exact (by positivity : (0 : ℝ) < 2 ^ (-d)).ne' this
  · by_cases hμ0 : μ = 0
    · subst hμ0
      obtain ⟨i, hi⟩ := h0
      have h3 : O.z j 0 = O.w (i + (j - 1 : ℕ)) 0 :=
        by
        rw [← B.w_iter i (j - 1) (hD hμ), ← hi]
        unfold Obj.z
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel h1]
      exact B.wv _ 0 0 (hD hμ) (h3 ▸ e.symm)
    · exact
        B.z_ne_v (hD hμ) hμ0 (by
          have := B.n_pos
          have : O.n ≤ (N + 2) * O.n := Nat.le_mul_of_pos_left _ (by omega)
          omega)
          0 e.symm

end bdry

end MLC.Transport

end PartB

section PartC

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate ENNReal
open MLC.FinOrb

namespace MLC.Transport

/-! ## 5. The tails on the last disk -/

/--
"On the last open half disk we continue the tails by `g`": the known arc down to the turn `j + 2`,
then the iterates of `g`.
-/
noncomputable def tail (O : Obj) (g : ℂ → ℂ → ℂ) (j : ℕ) (σ : Bool) (d : ℝ) (μ : ℂ) : ℂ :=
  if d ≤ ((j + 2) * O.n : ℕ) then O.y σ d μ
  else
    (g μ)^[⌈(d - ((j + 2) * O.n : ℕ)) / O.n⌉₊]
      (O.y σ (d - ⌈(d - ((j + 2) * O.n : ℕ)) / O.n⌉₊ * O.n) μ)

section tail
variable {O : Obj} {Dm S : Set ℂ} {N M j : ℕ} {U : ℂ → Set ℂ} {g : ℂ → ℂ → ℂ}

/-- the turns below the known arc: `d = d₀ + i n`, `(j+1)n < d₀ ≤ (j+2)n` -/
lemma tail_ceil (B : Basic O Dm N) {d : ℝ} (hd : ((j + 2) * O.n : ℕ) < d) :
    1 ≤ ⌈(d - ((j + 2) * O.n : ℕ)) / O.n⌉₊ ∧
      ((j + 1 : ℕ) : ℝ) * O.n < d - ⌈(d - ((j + 2) * O.n : ℕ)) / O.n⌉₊ * O.n ∧
        d - ⌈(d - ((j + 2) * O.n : ℕ)) / O.n⌉₊ * O.n ≤ ((j + 2 : ℕ) : ℝ) * O.n :=
  by
  have hn : (0 : ℝ) < O.n := by exact_mod_cast B.n_pos
  have h0 : 0 < (d - ((j + 2) * O.n : ℕ)) / O.n := div_pos (by linarith) hn
  have h2 := Nat.le_ceil ((d - ((j + 2) * O.n : ℕ)) / O.n)
  have h3 := Nat.ceil_lt_add_one h0.le
  refine ⟨Nat.one_le_ceil_iff.2 h0, ?_, ?_⟩
  · have h4 :
      (⌈(d - ((j + 2) * O.n : ℕ)) / O.n⌉₊ : ℝ) - 1 < (d - ((j + 2) * O.n : ℕ)) / O.n := by
      linarith
    rw [lt_div_iff₀ hn] at h4; push_cast at h4 ⊢; linarith
  · rw [div_le_iff₀ hn] at h2; push_cast at h2 ⊢; linarith

variable (B : Basic O Dm N) (hN : 1 ≤ N) (hSD : S ⊆ Dm) (hjN : j ≤ N)
  (hcap : ∀ μ ∈ S, Captures (O.F μ) O.n (O.α μ) (fun σ d => O.y σ d μ) (U μ) j (g μ))
include B hcap

/-- the equation for `g` on the whole tail -/
lemma tail_succ (σ : Bool) {μ : ℂ} (hμ : μ ∈ S) {d : ℝ} (hd : ((j * O.n : ℕ) : ℝ) ≤ d) :
    tail O g j σ (d + O.n) μ = g μ (tail O g j σ d μ) :=
  by
  have hn : (0 : ℝ) < O.n := by exact_mod_cast B.n_pos
  have C := hcap μ hμ
  rcases le_or_gt (d + O.n) ((j + 2) * O.n : ℕ) with h1 | h1
  · have h2 : d ≤ ((j + 2) * O.n : ℕ) := by linarith
    rw [tail, ite_eq_left h1, tail, ite_eq_left h2]
    exact (C.eqn σ d ⟨hd, by push_cast at h1 ⊢; linarith⟩).symm
  · rcases le_or_gt d ((j + 2) * O.n : ℕ) with h2 | h2
    · have h3 : ⌈(d + O.n - ((j + 2) * O.n : ℕ)) / O.n⌉₊ = 1 :=
        by
        rw [Nat.ceil_eq_iff one_ne_zero, div_le_iff₀ hn, lt_div_iff₀ hn]
        push_cast at h1 h2 ⊢; constructor <;> linarith
      rw [tail, ite_eq_right (not_le.2 h1), h3, tail, ite_eq_left h2, Function.iterate_one]
      congr 2; push_cast; ring
    · have h3 :
        (d + O.n - ((j + 2) * O.n : ℕ)) / O.n = (d - ((j + 2) * O.n : ℕ)) / O.n + 1 := by
        field_simp; ring
      have h4 : 0 ≤ (d - ((j + 2) * O.n : ℕ)) / O.n := div_nonneg (by linarith) hn.le
      rw [tail, ite_eq_right (not_le.2 h1), h3, Nat.ceil_add_one h4,
        Function.iterate_succ_apply', tail, ite_eq_right (not_le.2 h2)]
      congr 3; push_cast; ring

/-- the tails lie in the capturing domains -/
lemma tail_mem (σ : Bool) {μ : ℂ} (hμ : μ ∈ S) {d : ℝ} (hd : ((j * O.n : ℕ) : ℝ) ≤ d) :
    tail O g j σ d μ ∈ U μ :=
  by
  have hn : (0 : ℝ) < O.n := by exact_mod_cast B.n_pos
  have C := hcap μ hμ
  rcases le_or_gt d ((j + 2) * O.n : ℕ) with h1 | h1
  · rw [tail, ite_eq_left h1]; exact C.arcs σ d ⟨hd, h1⟩
  · obtain ⟨-, h2, h3⟩ := tail_ceil B h1
    rw [tail, ite_eq_right (not_le.2 h1)]
    refine C.maps.iterate _ (C.arcs σ _ ⟨?_, by push_cast at h3 ⊢; exact h3⟩)
    push_cast at h2 ⊢; linarith

include hSD hjN hN in
/-- the new tails agree with the arcs that are already known -/
lemma tail_known (σ : Bool) {μ : ℂ} (hμ : μ ∈ S) {d : ℝ} (hd : d ≤ ((N + 2) * O.n : ℕ)) :
    tail O g j σ d μ = O.y σ d μ :=
  by
  have hn : (0 : ℝ) < O.n := by exact_mod_cast B.n_pos
  rcases le_or_gt d ((j + 2) * O.n : ℕ) with h1 | h1
  · rw [tail, ite_eq_left h1]
  · obtain ⟨-, h2, h3⟩ := tail_ceil B h1
    rw [tail, ite_eq_right (not_le.2 h1)]
    set i := ⌈(d - ((j + 2) * O.n : ℕ)) / O.n⌉₊ with hi
    have h4 : i ≤ N - j := by
      rw [hi, Nat.ceil_le, div_le_iff₀ hn, Nat.cast_sub hjN]; push_cast at hd ⊢; linarith
    have h5 :=
      (hcap μ hμ).shift (B.raysAt (hSD hμ) hN) le_rfl σ i (by omega) (d - i * O.n)
        ⟨by push_cast at h2 ⊢; linarith, by push_cast at h3 ⊢; exact h3⟩
    simp only [sub_add_cancel] at h5
    exact h5.symm

include hSD hjN hN in
lemma tail_back (σ : Bool) {μ : ℂ} (hμ : μ ∈ S) {d : ℝ} (hd : 0 < d) :
    O.F μ (tail O g j σ (d + O.n) μ) = tail O g j σ d μ :=
  by
  rcases le_or_gt ((j * O.n : ℕ) : ℝ) d with h1 | h1
  · rw [tail_succ B hcap σ hμ h1]; exact (hcap μ hμ).inv _ (tail_mem B hcap σ hμ h1)
  · have h2 : d + O.n ≤ ((N + 2) * O.n : ℕ) :=
      by
      have : ((j * O.n : ℕ) : ℝ) + O.n ≤ ((N + 2) * O.n : ℕ) := by
        exact_mod_cast (by nlinarith : j * O.n + O.n ≤ (N + 2) * O.n)
      linarith
    rw [tail_known B hN hSD hjN hcap σ hμ h2,
      tail_known B hN hSD hjN hcap σ hμ
        (by linarith [(Nat.cast_nonneg O.n : (0 : ℝ) ≤ O.n)])]
    exact B.y_back σ d μ (hSD hμ) hd.le h2

variable (hM : M + (N + 2) * O.n ≤ 4 * N * O.n) (hU : ∀ μ ∈ S, ∀ i : Fin M, O.z (i + 1) μ ∉ U μ)
include hSD hjN hN hM hU

/-- the tails avoid the marks -/
lemma tail_ne_z (σ : Bool) {μ : ℂ} (hμ : μ ∈ S) {d : ℝ} (hd : 0 < d) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ M) : tail O g j σ d μ ≠ O.z i μ := fun e =>
  by
  rcases le_or_gt d ((N + 2) * O.n : ℕ) with h3 | h3
  · rw [tail_known B hN hSD hjN hcap σ hμ h3] at e
    exact B.y_ne_z ⟨hd.le, h3⟩ (hSD hμ) (by omega) e
  · refine hU μ hμ ⟨i - 1, by omega⟩ ?_
    simp only [Nat.sub_add_cancel h1]
    rw [← e]
    refine tail_mem B hcap σ hμ (le_trans ?_ h3.le)
    exact_mod_cast Nat.mul_le_mul_right _ (by omega)

variable (hSo : IsOpen S) (hSc : Convex ℝ S) (hnM : O.n ≤ M)
  (hy :
    ∀ σ,
      ContinuousOn (fun q : ℂ × ℝ => O.y σ q.2 q.1) (Dm ×ˢ Icc (0 : ℝ) ((N + 2) * O.n : ℕ)))
include hSo hSc hnM hy

omit hy in
/-- one turn more: if the tail is jointly continuous down to depth `D`, it is so down to `D + n`,
"by simple inversion along the arcs" -/
lemma tail_cont_step (σ : Bool) {D : ℝ} (hD : ((j + 2) * O.n : ℕ) ≤ D) (h : ContinuousOn (fun q :
    ℂ × ℝ => tail O g j σ q.2 q.1) (S ×ˢ Ioo 0 D)) :
    ContinuousOn (fun q : ℂ × ℝ => tail O g j σ q.2 q.1) (S ×ˢ Ioo 0 (D + O.n)) := by
  rcases S.eq_empty_or_nonempty with hS0 | ⟨a, ha⟩
  · rw [hS0, empty_prod]; exact continuousOn_empty _
  have hn : (0 : ℝ) < O.n := by exact_mod_cast B.n_pos
  have hjn : (0 : ℝ) ≤ j * O.n := by positivity
  have hD' : ((j : ℝ) + 2) * O.n ≤ D := by push_cast at hD; exact hD
  have hV : IsOpen (S ×ˢ Ioo (0 : ℝ) D) := hSo.prod isOpen_Ioo
  have hψ : ContinuousOn O.ψ S := (B.ψ_diff.mono hSD).continuousOn
  have hav : ∀ q ∈ S ×ˢ Ioo (0 : ℝ) D, ∀ l, 1 ≤ l → l ≤ O.n → tail O g j σ q.2 q.1 ≠ (f (O.ψ
      q.1))^[l] 0 := fun q hq l h1 h2 =>
    tail_ne_z B hN hSD hjN hcap hM hU σ hq.1 hq.2.1 h1 (h2.trans hnM)
  set d₁ : ℝ := j * O.n + O.n / 2 with hd₁
  have hd₁0 : 0 < d₁ := by positivity
  have hd₁D : d₁ < D := by nlinarith
  obtain ⟨G, g1, g2, g3⟩ := root_cont hV (hSc.prod (convex_Ioo _ _)) (c := fun q => O.ψ q.1)
      (hψ.comp continuousOn_fst fun q hq => hq.1) O.n h hav
    (a := (a, d₁)) ⟨ha, hd₁0, hd₁D⟩ (b := tail O g j σ (d₁ + O.n) a) (tail_back B hN hSD hjN hcap
        σ ha hd₁0)
  have hNn : ((j : ℝ) + 2) * O.n ≤ ((N + 2) * O.n : ℕ) := by
    push_cast; have : (j : ℝ) ≤ N := by exact_mod_cast hjN
    gcongr
  -- at depth `d₁`, along the parameters
  have k1 : ∀ μ ∈ S, G (μ, d₁) = tail O g j σ (d₁ + O.n) μ := by
    have hkn : ∀ μ ∈ S, tail O g j σ (d₁ + O.n) μ = O.y σ (d₁ + O.n) μ := fun μ hμ => tail_known B
        hN hSD hjN hcap σ hμ (le_trans (by rw [hd₁]; nlinarith) hNn)
    have h1 : ContinuousOn (fun μ => tail O g j σ (d₁ + O.n) μ) S :=
      ((B.y_diff σ (d₁ + O.n) ⟨by positivity, le_trans (by rw [hd₁]; nlinarith) hNn⟩).mono
          hSD).continuousOn.congr hkn
    exact root_uniq hSc.isPreconnected hψ O.n (g1.comp (by fun_prop) fun μ hμ => ⟨hμ, hd₁0, hd₁D⟩)
        h1
      (fun μ hμ => by rw [g3 (μ, d₁) ⟨hμ, hd₁0, hd₁D⟩]; exact (tail_back B hN hSD hjN hcap σ hμ
          hd₁0).symm)
      (fun μ hμ l h1 h2 => by
        rw [g3 (μ, d₁) ⟨hμ, hd₁0, hd₁D⟩]
        exact hav (μ, d₁) ⟨hμ, hd₁0, hd₁D⟩ l h1 h2) ha g2
  -- along the depth
  have k2 : ∀ μ ∈ S, ∀ d ∈ Ioo 0 D, G (μ, d) = tail O g j σ (d + O.n) μ := fun μ hμ d hd => by
    have hGc : ContinuousOn (fun d => G (μ, d)) (Ioo 0 D) := g1.comp (by fun_prop)
        fun d hd => ⟨hμ, hd⟩
    have hTc : ContinuousOn (fun d => tail O g j σ d μ) (Ioo 0 D) := h.comp (f := fun d => (μ, d))
        (by fun_prop) fun d hd => ⟨hμ, hd⟩
    have huse : ∀ A ⊆ Ioo 0 D, IsPreconnected A → d₁ ∈ A → d ∈ A → ContinuousOn (fun d => tail O g
        j σ (d + O.n) μ) A → G (μ, d) = tail O g j σ (d + O.n) μ := fun A hA hAc h1 h2 hc =>
      root_uniq hAc (c := fun _ => O.ψ μ) continuousOn_const O.n (hGc.mono hA) hc (fun x hx => by
          rw [g3 (μ, x) ⟨hμ, hA hx⟩]; exact (tail_back B hN hSD hjN hcap σ hμ (hA hx).1).symm)
        (fun x hx l h1 h2 => by rw [g3 (μ, x) ⟨hμ, hA hx⟩]; exact hav (μ, x) ⟨hμ, hA hx⟩ l h1 h2)
            h1 (k1 μ hμ) h2
    rcases le_total d d₁ with h1 | h1
    · have hb : ∀ x ∈ Ioc 0 d₁, x + O.n ≤ ((N + 2) * O.n : ℕ) := fun x hx => le_trans (by
        have := hx.2; rw [hd₁] at this; nlinarith) hNn
      refine huse (Ioc 0 d₁) (fun x hx => ⟨hx.1, hx.2.trans_lt hd₁D⟩) isPreconnected_Ioc ⟨hd₁0,
          le_rfl⟩ ⟨hd.1, h1⟩ ?_
      exact ((B.y_cont σ μ (hSD hμ)).comp (by fun_prop) fun x hx => ⟨by linarith [hx.1],
          hb x hx⟩).congr fun x hx => tail_known B hN hSD hjN hcap σ hμ (hb x hx)
    · have hj1 : ∀ x ∈ Ico d₁ D, ((j * O.n : ℕ) : ℝ) ≤ x := fun x hx => by
        have := hx.1; rw [hd₁] at this; push_cast; linarith
      refine huse (Ico d₁ D) (fun x hx => ⟨hd₁0.trans_le hx.1, hx.2⟩) isPreconnected_Ico ⟨le_rfl,
          hd₁D⟩ ⟨h1, hd.2⟩ ?_
      exact ((hcap μ hμ).cont.comp (hTc.mono fun x (hx : x ∈ Ico d₁ D) => ⟨hd₁0.trans_le hx.1,
          hx.2⟩) fun x hx => tail_mem B hcap σ hμ (hj1 x hx)).congr
        fun x hx => tail_succ B hcap σ hμ (hj1 x hx)
  -- glue
  have k3 : ContinuousOn (fun q : ℂ × ℝ => tail O g j σ q.2 q.1) (S ×ˢ Ioo (O.n : ℝ) (D + O.n)) :=
      by
    refine (g1.comp (f := fun q : ℂ × ℝ => (q.1, q.2 - O.n)) (by fun_prop) fun q (hq : q ∈ S ×ˢ
        Ioo (O.n : ℝ) (D + O.n)) => ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩).congr fun
        q hq => ?_
    simp only [Function.comp]
    rw [k2 q.1 hq.1 _ ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩, sub_add_cancel]
  have k4 := h.union_of_isOpen k3 hV (hSo.prod isOpen_Ioo)
  refine k4.mono ?_
  rintro ⟨μ, d⟩ ⟨h1, h2⟩
  rcases lt_or_ge d D with h3 | h3
  · exact Or.inl ⟨h1, h2.1, h3⟩
  · exact Or.inr ⟨h1, by nlinarith [h2.1], h2.2⟩

/-- the tails are jointly continuous in the parameter and the depth -/
theorem tail_cont (σ : Bool) :
    ContinuousOn (fun q : ℂ × ℝ => tail O g j σ q.2 q.1) (S ×ˢ Ioi 0) :=
  by
  have hn : (0 : ℝ) < O.n := by exact_mod_cast B.n_pos
  have key :
    ∀ i : ℕ,
      ContinuousOn (fun q : ℂ × ℝ => tail O g j σ q.2 q.1)
        (S ×ˢ Ioo (0 : ℝ) (((j + 2) * O.n : ℕ) + i * O.n)) :=
    fun i => by
    induction i with
    |
      zero =>
      have h1 :
        ∀ q ∈ S ×ˢ Ioo (0 : ℝ) (((j + 2) * O.n : ℕ) + (0 : ℕ) * O.n),
          q.2 ≤ ((N + 2) * O.n : ℕ) :=
        fun q hq => by
        have h2 := hq.2.2
        have h3 : (((j + 2) * O.n : ℕ) : ℝ) ≤ ((N + 2) * O.n : ℕ) := by
          exact_mod_cast Nat.mul_le_mul_right _ (by omega)
        simp only [Nat.cast_zero, zero_mul, add_zero] at h2; linarith
      exact
        ((hy σ).mono
              fun q (hq : q ∈ S ×ˢ Ioo (0 : ℝ) (((j + 2) * O.n : ℕ) + (0 : ℕ) * O.n)) =>
              ⟨hSD hq.1, hq.2.1.le, h1 q hq⟩).congr
          fun q hq => tail_known B hN hSD hjN hcap σ hq.1 (h1 q hq)
    | succ i
      ih =>
      have :=
        tail_cont_step B hN hSD hjN hcap hM hU hSo hSc hnM σ
          (le_add_of_nonneg_right (by positivity)) ih
      rwa [show
          (((j + 2) * O.n : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ) * O.n =
            ((j + 2) * O.n : ℕ) + i * O.n + O.n
          by push_cast; ring]
  rintro ⟨μ, d⟩ ⟨h1, h2⟩
  obtain ⟨i, hi⟩ := exists_nat_gt (d / O.n)
  rw [div_lt_iff₀ hn] at hi
  have h3 : d < ((j + 2) * O.n : ℕ) + i * O.n := by
    have : (0 : ℝ) ≤ ((j + 2) * O.n : ℕ) := Nat.cast_nonneg _; linarith
  exact
    ((key i).continuousAt ((hSo.prod isOpen_Ioo).mem_nhds ⟨h1, h2, h3⟩)).continuousWithinAt

/-- **the tails over the last half disk** [Jas26b, Section 12.3] -/
theorem tail_tails : Tails O S N (tail O g j) :=
  by
  refine
    ⟨fun σ μ hμ d _ hd => tail_known B hN hSD hjN hcap σ hμ hd, fun σ μ hμ d hd =>
      tail_back B hN hSD hjN hcap σ hμ hd, fun σ d hd => ?_⟩
  obtain ⟨i, d₀, h0, h5, rfl⟩ := depth_split B.n_pos hd
  clear hd
  have hc : ∀ d : ℝ, 0 < d → ContinuousOn (tail O g j σ d) S := fun d hd =>
    (tail_cont B hN hSD hjN hcap hM hU hSo hSc hnM hy σ).comp (f := fun μ => (μ, d))
      (by fun_prop) fun μ hμ => ⟨hμ, hd⟩
  induction i with
  |
    zero =>
    have h3 : d₀ ≤ ((N + 2) * O.n : ℕ) :=
      h5.trans (by exact_mod_cast Nat.le_mul_of_pos_left _ (by omega))
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact
      ((B.y_diff σ d₀ ⟨h0.le, h3⟩).mono hSD).congr fun μ hμ =>
        tail_known B hN hSD hjN hcap σ hμ h3
  | succ i ih =>
    have h6 : 0 < d₀ + i * O.n := by positivity
    rw [show d₀ + ((i + 1 : ℕ) : ℝ) * O.n = d₀ + i * O.n + O.n by push_cast; ring]
    exact
      root_hol hSo (B.ψ_diff.mono hSD) O.n (hc _ (by positivity)) ih
        (fun μ hμ => tail_back B hN hSD hjN hcap σ hμ h6) fun μ hμ l h1 h2 =>
        tail_ne_z B hN hSD hjN hcap hM hU σ hμ h6 h1 (h2.trans hnM)

end tail

end MLC.Transport

end PartC

section PartD

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate ENNReal
open MLC.FinOrb

namespace MLC.Transport

/-! ## 6. Landing of the tails -/

/--
An inverse branch at a repelling fixed point contracts near it, and so the tail that it generates
lands there.
-/
theorem landing {F g : ℂ → ℂ} {U : Set ℂ} {α a : ℂ} {n : ℕ} {a₀ : ℝ} {T : ℝ → ℂ}
    (hn : 0 < n) (hαU : α ∈ U) (hg : ContinuousOn g U) (hm : MapsTo g U U)
    (hi : ∀ z ∈ U, F (g z) = z) (hgα : g α = α)
    (hc : ∀ z ∈ U, Tendsto (fun m => g^[m] z) atTop (𝓝 α)) (hF : HasDerivAt F a α)
    (hFα : F α = α) (ha : 1 < ‖a‖) (hT : ContinuousOn T (Icc a₀ (a₀ + n)))
    (hTU : ∀ d ≥ a₀, T d ∈ U) (hTs : ∀ d ≥ a₀, T (d + n) = g (T d)) :
    Tendsto T atTop (𝓝 α) :=
  by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set lam : ℝ := (‖a‖ + 1) / 2 with hlam
  have hl1 : 1 < lam := by rw [hlam]; linarith
      -- expansion near `α`
  obtain ⟨r, hr, h1⟩ : ∃ r > 0, ∀ z, ‖z - α‖ < r → lam * ‖z - α‖ ≤ ‖F z - α‖ :=
    by
    have h2 := hF.isLittleO.def (show 0 < (‖a‖ - 1) / 2 by linarith)
    obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨r, hr, fun z hz => ?_⟩
    have h4 := h3 (by rwa [dist_eq_norm] : dist z α < r)
    rw [hFα] at h4
    have h5 : ‖(z - α) • a‖ ≤ ‖F z - α‖ + ‖F z - α - (z - α) • a‖ := by
      calc
        _ = ‖(F z - α) - (F z - α - (z - α) • a)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    rw [norm_smul] at h5
    rw [hlam];
    nlinarith [norm_nonneg (z - α)]
      -- contraction of `g`
  obtain ⟨r', hr', h2⟩ : ∃ r' > 0, ∀ z ∈ U, ‖z - α‖ < r' → ‖g z - α‖ ≤ lam⁻¹ * ‖z - α‖ :=
    by
    obtain ⟨r', hr', h3⟩ := Metric.continuousWithinAt_iff.1 (hg α hαU) r hr
    refine ⟨r', hr', fun z hz hzr => ?_⟩
    have h4 := h3 hz (by rwa [dist_eq_norm])
    rw [hgα, dist_eq_norm] at h4
    have h5 := h1 _ h4
    rw [hi z hz] at h5
    rwa [← div_eq_inv_mul, le_div_iff₀ (by linarith), mul_comm]
  have hq0 : 0 ≤ lam⁻¹ := by positivity
  have hq1 : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl1
  have h3 : ∀ z ∈ U, ‖z - α‖ < r' → ∀ m : ℕ, ‖g^[m] z - α‖ ≤ lam⁻¹ ^ m * r' :=
    fun z hz hzr m =>
    by
    have h4 : ‖g^[m] z - α‖ ≤ lam⁻¹ ^ m * ‖z - α‖ := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        have h5 : lam⁻¹ ^ m * ‖z - α‖ ≤ 1 * ‖z - α‖ := by
          gcongr
          exact pow_le_one₀ hq0 hq1.le
        refine (h2 _ (hm.iterate m hz) (by linarith)).trans ?_
        rw [pow_succ', mul_assoc]; gcongr
    exact h4.trans (by gcongr)
  have hgm : ∀ m : ℕ, ContinuousOn g^[m] U := fun m => by
    induction m with
    | zero => exact continuousOn_id
    | succ m ih =>
      rw [Function.iterate_succ']
      exact
        hg.comp ih
          (hm.iterate m)
            -- uniformly on the fundamental arc
  obtain ⟨M, hM⟩ :
    ∃ M : ℕ, ∀ d ∈ Icc a₀ (a₀ + n), ∀ m : ℕ, ‖g^[M + m] (T d) - α‖ ≤ lam⁻¹ ^ m * r' :=
    by
    have key : ∃ M : ℕ, ∀ d ∈ Icc a₀ (a₀ + n), ∀ m ≥ M, ‖g^[m] (T d) - α‖ < r' :=
      by
      refine
        isCompact_Icc.induction_on (p := fun s =>
            ∃ M : ℕ, ∀ d ∈ s, ∀ m ≥ M, d ∈ Icc a₀ (a₀ + n) → ‖g^[m] (T d) - α‖ < r')
            ⟨0, by simp⟩ ?_ ?_ ?_ |>.imp
          fun M h d hd m hm' => h d hd m hm' hd
      · rintro s t hst ⟨M, h⟩; exact ⟨M, fun d hd => h d (hst hd)⟩
      · rintro s t ⟨M, h⟩ ⟨M', h'⟩
        refine ⟨max M M', fun d hd m hm' => ?_⟩
        rcases hd with hd | hd
        · exact h d hd m (le_trans (le_max_left _ _) hm')
        · exact h' d hd m (le_trans (le_max_right _ _) hm')
      · intro d hd
        obtain ⟨m₀, h4⟩ :=
          (Metric.tendsto_atTop.1 (hc _ (hTU d hd.1)) r' hr').imp fun m h => h m le_rfl
        have h5 : ContinuousWithinAt (fun d => g^[m₀] (T d)) (Icc a₀ (a₀ + n)) d :=
          ((hgm m₀).comp hT fun d hd => hTU d hd.1) d hd
        refine
          ⟨_,
            inter_mem
              (h5
                (Metric.ball_mem_nhds _ (show 0 < r' - dist (g^[m₀] (T d)) α by linarith)))
              self_mem_nhdsWithin,
            m₀, fun x hx m hm' hx' => ?_⟩
        have h6 : ‖g^[m₀] (T x) - α‖ < r' :=
          by
          have h7 : dist (g^[m₀] (T x)) (g^[m₀] (T d)) < r' - dist (g^[m₀] (T d)) α := hx.1
          rw [← dist_eq_norm]; linarith [dist_triangle (g^[m₀] (T x)) (g^[m₀] (T d)) α]
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hm'
        rw [Function.iterate_add_apply]
        have h8 := h3 _ (hm.iterate m₀ (hTU x hx'.1)) h6
        cases i with
        | zero => simpa using h6
        | succ i =>
          have h9 := pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero i)
          exact
            (h8 (i + 1)).trans_lt
              (by
                calc
                  _ < 1 * r' := mul_lt_mul_of_pos_right h9 hr'
                  _ = r' := one_mul _)
    obtain ⟨M, hM⟩ := key
    refine ⟨M, fun d hd m => ?_⟩
    rw [add_comm, Function.iterate_add_apply]
    exact h3 _ (hm.iterate M (hTU d hd.1)) (hM d hd M le_rfl) m
  have hTi : ∀ d ≥ a₀, ∀ i : ℕ, T (d + i * n) = g^[i] (T d) := fun d hd i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← ih, ←
        hTs _ (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])];
      congr 1; push_cast; ring
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨m₁, hm₁⟩ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const r').eventually_lt_const
        (show 0 * r' < e by simpa using he) |>.exists_forall_of_atTop
  refine ⟨a₀ + (M + m₁ : ℕ) * n, fun d hd => ?_⟩
  set i := ⌊(d - a₀) / n⌋₊ with hi'
  have hd0 : (0 : ℝ) ≤ (M + m₁ : ℕ) * n := by positivity
  have hd1 : a₀ + (M + m₁ : ℕ) * n ≤ d := hd
  have hda : 0 ≤ (d - a₀) / n := div_nonneg (by linarith) hn'.le
  have h5 := Nat.floor_le hda
  have h6 := Nat.lt_floor_add_one ((d - a₀) / n)
  rw [le_div_iff₀ hn'] at h5
  rw [div_lt_iff₀ hn'] at h6
  have h7 : M + m₁ ≤ i := by rw [hi', Nat.le_floor_iff hda, le_div_iff₀ hn']; linarith
  obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_le h7
  have h8 := hM (d - i * n) ⟨by linarith, by linarith⟩ (m₁ + m)
  rw [show d = d - i * n + i * n by ring, hTi _ (by linarith), dist_eq_norm]
  rw [← add_assoc, ← hm'] at h8
  exact h8.trans_lt (hm₁ _ (Nat.le_add_right _ _))

/-! ## 7. The transported curve is marked -/

/--
the curve `J` over the center, for an abstract `Obj`: `F₀^l` maps it into `Γ_0`, and the points `J
t`, `t ∈ T`, to the vertex
-/
structure Curve0 (O : Obj) (κ : ℝ → ℂ → ℂ) (Y : Bool → ℝ → ℂ → ℂ) (l : ℕ) (J : ℝ → ℂ)
    (T : Set ℝ) : Prop where
  cont : ContinuousOn J (Icc 0 1)
  closed : J 0 = J 1
  fin : T.Finite
  base : T ⊆ Ioo 0 1
  off :
    ∀ t ∈ Icc (0 : ℝ) 1,
      t ∉ T →
        (∃ s ∈ Icc (0 : ℝ) 1, (f (O.ψ 0))^[l * O.n] (J t) = κ s 0) ∨
          ∃ σ, ∃ d > 0, (f (O.ψ 0))^[l * O.n] (J t) = Y σ d 0
  on : ∀ t ∈ T, (f (O.ψ 0))^[l * O.n] (J t) = O.α 0
  left : ∀ t ∈ T, ∃ σ, ∀ᶠ s in 𝓝[<] t, ∃ d > 0, (f (O.ψ 0))^[l * O.n] (J s) = Y σ d 0
  right : ∀ t ∈ T, ∃ σ, ∀ᶠ s in 𝓝[>] t, ∃ d > 0, (f (O.ψ 0))^[l * O.n] (J s) = Y σ d 0

/-- the tails at one parameter: rays with the right heights, invariant, landing at the vertex -/
structure Land (O : Obj) (T : Bool → ℝ → ℂ → ℂ) (μ : ℂ) : Prop where
  cont : ∀ σ, ContinuousOn (fun d => T σ d μ) (Ioi 0)
  Gr_eq : ∀ σ, ∀ d : ℝ, 0 < d → Gr (O.ψ μ) (T σ d μ) = (2 : ℝ) ^ (-d)
  back : ∀ σ, ∀ d : ℝ, 0 < d → O.F μ (T σ (d + O.n) μ) = T σ d μ
  land : ∀ σ, Tendsto (fun d => T σ d μ) atTop (𝓝 (O.α μ))

/-- **The output of [Jas26b, Section 12.3] in the form that Section 12.4 uses.** -/
theorem Curve0.marked {O : Obj} {κ : ℝ → ℂ → ℂ} {Y Y' : Bool → ℝ → ℂ → ℂ} {l : ℕ}
    {J : ℝ → ℂ} {T : Set ℝ} (C : Curve0 O κ Y l J T) (hn : 0 < O.n) {μ : ℂ} {p : ℕ → ℂ}
    {Q : ℝ} {h : ℂ ≃ₜ ℂ} (H : State O l (Lab0.val O κ Y) (Lab0.val O κ Y') 0 μ p Q h)
    (L : Land O Y' μ) (hκ : ∀ s ∈ Icc (0 : ℝ) 1, Gr (O.ψ μ) (κ s μ) = 1)
    (hα : Gr (O.ψ μ) (O.α μ) = 0) (hz : ∀ j, 1 ≤ j → j ≤ l * O.n → O.α μ ≠ O.z j μ)
    {K : Set ℂ} (hK : ∀ z ∈ K, Gr (O.ψ μ) z = 0) (hKF : MapsTo (O.F μ) K K)
    (hm : ∃ t ∈ Icc (0 : ℝ) 1, h (J t) ∈ K) :
    Contain.Marked (O.F μ) K (O.α μ) (fun b t => Y' b (O.n * (t + 1)) μ) l
      (fun t => h (J t)) T := by
  have hn' : (0 : ℝ) < O.n := by exact_mod_cast hn
  have hF : (O.F μ)^[l] = (f (O.ψ μ))^[l * O.n] := by
    unfold Obj.F
    rw [← Function.iterate_mul, mul_comm]
  have hoff :
    ∀ t ∈ Icc (0 : ℝ) 1, t ∉ T →
      0 < Gr (O.ψ μ) ((f (O.ψ μ))^[l * O.n] (h (J t))) :=
    fun t ht hT => by
    rcases C.off t ht hT with ⟨s, hs, e⟩ | ⟨σ, d, hd, e⟩
    · rw [H.carry.lift (.cap ⟨s, hs⟩) _ e]; simp only [Lab0.val]; rw [hκ s hs];
      exact one_pos
    · rw [H.carry.lift (.y σ ⟨d, hd⟩) _ e]; simp only [Lab0.val]; rw [L.Gr_eq σ d hd];
      positivity
  have hon : ∀ t ∈ T, (f (O.ψ μ))^[l * O.n] (h (J t)) = O.α μ := fun t ht =>
    H.carry.lift .vertex _ (C.on t ht)
  have hKl : ∀ z ∈ K, (f (O.ψ μ))^[l * O.n] z ∈ K := fun z hz => by
    rw [← hF]
    exact hKF.iterate l hz
  have hmeet : ∀ t ∈ Icc (0 : ℝ) 1, h (J t) ∈ K → t ∈ T := fun t ht hk =>
    by
    by_contra hT
    exact (hoff t ht hT).ne' (hK _ (hKl _ hk))
  have hdeep : ∀ d : ℝ, 0 < d → (2 : ℝ) ^ (-d) < (2 : ℝ) ^ (-(O.n : ℝ)) → (O.n : ℝ) < d :=
    fun d _ h1 => by
      have := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h1
      linarith
  have hside :
    ∀ t ∈ T,
      ∀ F' : Filter ℝ,
        F' ≤ 𝓝 t →
          (∃ σ, ∀ᶠ s in F', ∃ d > 0, (f (O.ψ 0))^[l * O.n] (J s) = Y σ d 0) →
            ∃ b,
              ∀ᶠ s in F',
                (O.F μ)^[l] (h (J s)) ∈ (fun t => Y' b (O.n * (t + 1)) μ) '' Ici 0 :=
    fun t ht F' hF' ⟨σ, hσ⟩ =>
    by
    have h1 : ContinuousAt (fun s => Gr (O.ψ μ) ((f (O.ψ μ))^[l * O.n] (h (J s)))) t :=
      by
      have h2 : ContinuousAt J t :=
        C.cont.continuousAt (Icc_mem_nhds (C.base ht).1 (C.base ht).2)
      have h3 : Continuous (f (O.ψ μ))^[l * O.n] :=
        Continuous.iterate ((continuous_id.pow 2).add continuous_const) _
      exact ((MLC.Delay.Gr_continuous _).comp (h3.comp h.continuous)).continuousAt.comp h2
    have h4 :=
      h1.eventually_lt_const (u := (2 : ℝ) ^ (-(O.n : ℝ)))
        (by
          change Gr (O.ψ μ) ((f (O.ψ μ))^[l * O.n] (h (J t))) < _
          rw [hon t ht, hα]
          positivity)
    refine ⟨σ, ?_⟩
    filter_upwards [hσ, hF' h4] with s ⟨d, hd, e⟩ h5
    have h6 := H.carry.lift (.y σ ⟨d, hd⟩) _ e
    simp only [Lab0.val] at h6
    rw [h6, L.Gr_eq σ d hd] at h5
    have h7 := hdeep d hd h5
    refine ⟨d / O.n - 1, by rw [mem_Ici, sub_nonneg, le_div_iff₀ hn']; linarith, ?_⟩
    rw [hF, h6]; simp only; congr 1; field_simp; ring
  have hpos : ∀ t : ℝ, 0 ≤ t → 0 < (O.n : ℝ) * (t + 1) := fun t ht => by positivity
  refine
    ⟨?_, fun b => ?_, fun b t ht hk => ?_, fun b t ht => ?_, fun b => ?_,
      h.continuous.comp_continuousOn C.cont, by rw [C.closed], C.fin, C.base, hmeet,
      fun t ht _ => by rw [hF]; exact hon t ht, fun t ht _ => ?_, fun t ht _ =>
      hside t ht _ nhdsWithin_le_nhds (C.left t ht), fun t ht _ =>
      hside t ht _ nhdsWithin_le_nhds (C.right t ht)⟩
  · obtain ⟨t, ht, hk⟩ := hm
    rw [← hon t (hmeet t ht hk)]; exact hKl _ hk
  · exact (L.cont b).comp (by fun_prop) fun t ht => hpos t ht
  · have := hK _ hk
    rw [L.Gr_eq b _ (hpos t ht)] at this
    exact (by positivity : (0 : ℝ) < 2 ^ (-((O.n : ℝ) * (t + 1)))).ne' this
  · rw [← L.back b _ (hpos t ht)]; congr 2; ring
  · exact
      (L.land b).comp ((tendsto_atTop_add_const_right _ 1 tendsto_id).const_mul_atTop hn')
  · rw [hF]
    obtain ⟨a, ha, h1⟩ :=
      iter_ne (c := O.ψ μ) (y := h (J t)) (n := l * O.n) fun j h1 h2 => by
        rw [hon t ht]
        exact hz j h1 h2
    rw [h1.deriv]; exact ha

/-! ## 8. Section 12.3 for an abstract `Obj` -/

section last
variable {O : Obj} {Dm S : Set ℂ} {N M j : ℕ} {U : ℂ → Set ℂ} {g : ℂ → ℂ → ℂ}
  (B : Basic O Dm N) (hN : 1 ≤ N) (hSD : S ⊆ Dm) (hjN : j ≤ N)
  (hcap : ∀ μ ∈ S, Captures (O.F μ) O.n (O.α μ) (fun σ d => O.y σ d μ) (U μ) j (g μ))
  (hM : M + (N + 2) * O.n ≤ 4 * N * O.n) (hU : ∀ μ ∈ S, ∀ i : Fin M, O.z (i + 1) μ ∉ U μ)
  (hSo : IsOpen S) (hSc : Convex ℝ S) (hnM : O.n ≤ M)
  (hy :
    ∀ σ,
      ContinuousOn (fun q : ℂ × ℝ => O.y σ q.2 q.1) (Dm ×ˢ Icc (0 : ℝ) ((N + 2) * O.n : ℕ)))
include B hN hSD hjN hcap hM hU hSo hSc hnM hy

lemma tail_depth (σ : Bool) {μ : ℂ} (hμ : μ ∈ S) :
    ContinuousOn (fun d => tail O g j σ d μ) (Ioi 0) :=
  (tail_cont B hN hSD hjN hcap hM hU hSo hSc hnM hy σ).comp (f := fun d => (μ, d))
    (by fun_prop) fun d hd => ⟨hμ, hd⟩

/-- the tails over the last half disk land at the vertex -/
theorem tail_land {μ : ℂ} (hμ : μ ∈ S) (h71 : ‖deriv (O.F μ) (O.α μ)‖⁻¹ < 1)
    (hα : ∀ i, 1 ≤ i → i ≤ O.n → O.α μ ≠ O.z i μ) : Land O (tail O g j) μ :=
  by
  have hT := tail_tails B hN hSD hjN hcap hM hU hSo hSc hnM hy
  have C := hcap μ hμ
  have hn' : (0 : ℝ) < O.n := by exact_mod_cast B.n_pos
  have hc := fun σ => tail_depth B hN hSD hjN hcap hM hU hSo hSc hnM hy σ hμ
  refine
    ⟨hc, fun σ d hd => hT.Gr_eq B hSD σ hμ hd, fun σ d hd => hT.back σ μ hμ d hd, fun σ =>
      ?_⟩
  have hFα : O.F μ (O.α μ) = O.α μ := B.F_α (hSD hμ)
  obtain ⟨a, ha, h1⟩ :=
    iter_ne (c := O.ψ μ) (y := O.α μ) (n := O.n) fun i h1 h2 =>
      by
      have : (f (O.ψ μ))^[O.n] (O.α μ) = O.α μ := hFα
      rw [this]; exact hα i h1 h2
  have h2 : HasDerivAt (O.F μ) a (O.α μ) := h1
  rw [h2.deriv] at h71
  have ha1 : 1 < ‖a‖ := by
    by_contra! h
    exact absurd h71 (not_lt.2 (one_le_inv₀ (norm_pos_iff.2 ha) |>.2 h))
  refine
    landing (a₀ := ((j + 1) * O.n : ℕ)) B.n_pos C.mem C.cont C.maps C.inv C.fix C.contr h2
      hFα ha1 ((hc σ).mono fun d hd => ?_)
      (fun d hd => tail_mem B hcap σ hμ (le_trans ?_ hd)) fun d hd =>
      tail_succ B hcap σ hμ (le_trans ?_ hd)
  · have : (0 : ℝ) < ((j + 1) * O.n : ℕ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos _) B.n_pos
    exact this.trans_le hd.1
  all_goals exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_succ j)

/-- over the unit disk the new tails are the old ones: both are lifts of the same arcs -/
theorem tail_agree {κ : ℝ → ℂ → ℂ} {Y : Bool → ℝ → ℂ → ℂ} (K : Boett O Dm N κ Y) {μ : ℂ}
    (hμ : μ ∈ S) (hμ1 : μ ∈ ball (0 : ℂ) 1) (σ : Bool) {d : ℝ} (hd : 0 < d) :
    Y σ d μ = tail O g j σ d μ :=
  by
  have hn' : (0 : ℝ) < O.n := by exact_mod_cast B.n_pos
  have hc := tail_depth B hN hSD hjN hcap hM hU hSo hSc hnM hy σ hμ
  have hT := tail_tails B hN hSD hjN hcap hM hU hSo hSc hnM hy
  have h0 : ∀ d : ℝ, 0 < d → d ≤ ((N + 2) * O.n : ℕ) → Y σ d μ = tail O g j σ d μ :=
    fun d h1 h2 => by rw [K.Y_eq σ μ hμ1 d ⟨h1.le, h2⟩, hT.known σ μ hμ d h1 h2]
  have hn1 : (O.n : ℝ) + O.n ≤ ((N + 2) * O.n : ℕ) := by push_cast; nlinarith [(Nat.cast_nonneg N
      : (0 : ℝ) ≤ N)]
  have key : ∀ i : ℕ, ∀ d : ℝ, 0 < d → d ≤ (i + 1 : ℕ) * O.n → Y σ d μ = tail O g j σ d μ :=
    fun i => by
    induction i with
    | zero => exact fun d h1 h2 => h0 d h1 (by push_cast at h2; linarith)
    | succ i ih =>
      intro d h1 h2
      rcases le_or_gt d O.n with h3 | h3
      · exact h0 d h1 (by linarith)
      have hi : (O.n : ℝ) ≤ (i + 1 : ℕ) * O.n := by
        exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.succ_pos i)
      have h4 :=
        root_uniq (S := Ioc (0 : ℝ) ((i + 1 : ℕ) * O.n)) isPreconnected_Ioc (c := fun _ =>
          O.ψ μ) continuousOn_const O.n (G₁ := fun d => Y σ (d + O.n) μ) (G₂ := fun d =>
          tail O g j σ (d + O.n) μ)
          ((K.Y_cont σ μ hμ1).comp (by fun_prop) fun x (hx : x ∈ Ioc (0 : ℝ) _) => by
            rw [mem_Ici]; linarith [hx.1])
          (hc.comp (by fun_prop) fun x (hx : x ∈ Ioc (0 : ℝ) _) => by
            rw [mem_Ioi]
            linarith [hx.1])
          (fun x hx =>
            (K.Y_back σ μ hμ1 x hx.1.le).trans
              ((ih x hx.1 hx.2).trans (hT.back σ μ hμ x hx.1).symm))
          (fun x hx l hl1 hl2 =>
            by
            have := (K.Y_back σ μ hμ1 x hx.1.le).trans (ih x hx.1 hx.2)
            unfold Obj.F at this
            simp only [this]
            exact tail_ne_z B hN hSD hjN hcap hM hU σ hμ hx.1 hl1 (hl2.trans hnM))
          (a := O.n) ⟨hn', hi⟩ (h0 _ (by linarith) hn1)
      have h5 :=
        h4
          (show d - O.n ∈ Ioc (0 : ℝ) ((i + 1 : ℕ) * O.n) from
            ⟨by linarith, by push_cast at h2 ⊢; linarith⟩)
      simpa using h5
  obtain ⟨i, hi⟩ := exists_nat_gt (d / O.n)
  rw [div_lt_iff₀ hn'] at hi
  exact key i d hd (by push_cast; linarith)

end last

/-- **[Jas26b, Section 12.3], for an abstract `Obj`.** `hcap` is the conclusion of Lemma 12.4. -/
theorem section_12_3 (hSch : MLC.Near.Schottky) (hS : Slodkowski) (hBR : MotionQc) (hQC : QcComp)
    (C : ℝ) (hC : 1 ≤ C) : ∃ ρΔ : ℝ, 0 < ρΔ ∧ ρΔ ≤ 1 / 2 ∧
    ∀ (O : Obj) (Dm : Set ℂ) (N : ℕ), Basic O Dm N → 1 ≤ N → ∀ (κ : ℝ → ℂ → ℂ) (Y : Bool → ℝ → ℂ →
        ℂ), Boett O Dm N κ Y →
      ∀ l : ℕ, (l + 1) * O.n + (N + 2) * O.n ≤ 4 * N * O.n → ∀ (ζ : ℂ) (εₛ ρ₃ : ℝ), ‖ζ‖ =
          1 → 0 < εₛ → εₛ ≤ 1 → ball (0 : ℂ) 1 ∪ ball ζ εₛ ⊆ Dm →
      (∀ μ ∈ ball (0 : ℂ) 1, Gr (O.ψ μ) 0 = 0) → (∃ i, O.z 1 0 = O.w i 0) →
      0 < ρ₃ → ρ₃ ≤ ρΔ → ∀ Φ : ℕ → ℂ → ℂ, AMap.Coords (O.ψ (ρ₃ * ζ)) O.n (ρ₃ * ζ) Φ → (∀ j : ℕ,
          Φ (j % O.n) 0 = O.w j (ρ₃ * ζ)) →
      (∀ s ∈ ball (0 : ℂ) (1 / 2), ‖deriv (O.F (lastStep ζ εₛ s)) (O.α (lastStep ζ εₛ s))‖⁻¹ < 1) →
      ∀ (M j : ℕ), (l + 1) * O.n ≤ M → M + (N + 2) * O.n ≤ 4 * N * O.n → j ≤ N →
      (∀ s ∈ ball (0 : ℂ) (1 / 2), ∃ (U : Set ℂ) (g : ℂ → ℂ), (∀ i : Fin M, O.z (i + 1)
          (lastStep ζ εₛ s) ∉ U) ∧
        Captures (O.F (lastStep ζ εₛ s)) O.n (O.α (lastStep ζ εₛ s)) (fun σ d => O.y σ d (lastStep
            ζ εₛ s)) U j g) →
      ∃ m : ℕ, (m : ℝ) ≤ 1 + 8 / ρ₃ * max 0 (Real.log (16 / εₛ)) ∧ ∃ p : ℕ → ℂ, (∀ i : ℕ,
          i ≤ O.n → p i ∈ ball (O.w i 0) (MLC.Cusp.spacing (O.W 0) (O.w i 0) / C)) ∧
        ∃ Y' : Bool → ℝ → ℂ → ℂ, ∀ s : ℂ, ‖s‖ ≤ 1 / 4 → Land O Y' (lastStep ζ εₛ s) ∧ (∀ i,
            1 ≤ i → i ≤ l * O.n → O.α (lastStep ζ εₛ s) ≠ O.z i (lastStep ζ εₛ s)) ∧
          ∃ h, State O l (Lab0.val O κ Y) (Lab0.val O κ Y') 0 (lastStep ζ εₛ s) p (3 ^ (m + 2))
              h := by
  classical
  obtain ⟨ρΔ, h1, h2, H⟩ := exists_marked hSch hS hBR hQC C hC
  refine ⟨ρΔ, h1, h2, fun O Dm N B hN κ Y K l hl ζ εₛ ρ₃ hζ hεₛ hεₛ1 hDm hin h0 hρ hρΔ Φ hΦ hΦ0
      h71 M j hlM hM hj hcap => ?_⟩
  set S := lastStep ζ εₛ '' ball 0 (1 / 2) with hS'
  have hεₛc : ((εₛ / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : εₛ / 2 ≠ 0)
  have hSb : S = ball (((1 - εₛ / 16 : ℝ) : ℂ) * ζ) (εₛ / 4) := by
    ext z
    rw [hS', mem_image, mem_ball_iff_norm]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [mem_ball_zero_iff] at hs
      rw [lastStep, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
          positivity)]; nlinarith
    · intro hz
      refine ⟨(z - ((1 - εₛ / 16 : ℝ) : ℂ) * ζ) / ((εₛ / 2 : ℝ) : ℂ), ?_,
          by rw [lastStep, mul_div_cancel₀ _ hεₛc]; ring⟩
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          div_lt_iff₀ (by positivity)]; linarith
  have hμζ : ‖((1 - εₛ / 16 : ℝ) : ℂ) * ζ - ζ‖ = εₛ / 16 := by
    rw [show ((1 - εₛ / 16 : ℝ) : ℂ) * ζ - ζ = -(((εₛ / 16 : ℝ) : ℂ) * ζ) by push_cast; ring,
        norm_neg, norm_mul, hζ, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_one]
  have hSζ : S ⊆ ball ζ εₛ := by
    rw [hSb]; intro z hz
    rw [mem_ball_iff_norm] at hz ⊢
    calc ‖z - ζ‖ = ‖(z - ((1 - εₛ / 16 : ℝ) : ℂ) * ζ) + (((1 - εₛ / 16 : ℝ) : ℂ) * ζ - ζ)‖ :=
        by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ < εₛ := by rw [hμζ]; linarith
  have hSD : S ⊆ Dm := fun z hz => hDm (Or.inr (hSζ hz))
  have hS0 : ∀ μ ∈ S, μ ≠ 0 := by
    rintro μ hμ rfl
    have := hSζ hμ
    rw [mem_ball_iff_norm, zero_sub, norm_neg, hζ] at this; linarith
  have hSo : IsOpen S := by rw [hSb]; exact isOpen_ball
  have hSc : Convex ℝ S := by rw [hSb]; exact convex_ball _ _
  have hc' : ∀ μ, ∃ (U : Set ℂ) (g : ℂ → ℂ), μ ∈ S → (∀ i : Fin M, O.z (i + 1) μ ∉ U)
      ∧ Captures (O.F μ) O.n (O.α μ) (fun σ d => O.y σ d μ) U j g := fun μ => by
    by_cases hμ : μ ∈ S
    · obtain ⟨s, hs, rfl⟩ := hμ
      obtain ⟨U, g, h⟩ := hcap s hs
      exact ⟨U, g, fun _ => h⟩
    · exact ⟨∅, id, fun h => absurd h hμ⟩
  choose U g hUg using hc'
  have hU := fun μ hμ => (hUg μ hμ).1
  have hC' := fun μ hμ => (hUg μ hμ).2
  have hnM : O.n ≤ M := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos l)) hlM
  have hα : ∀ μ ∈ S, ∀ i, 1 ≤ i → i ≤ (l + 1) * O.n → O.α μ ≠ O.z i μ := fun μ hμ i _ hi e =>
    B.z_ne_v (hSD hμ) (hS0 μ hμ) (j := i) (by nlinarith [B.n_pos]) 0 e.symm
  have hT := tail_tails B hN hSD hj hC' hM hU hSo hSc hnM K.y_joint
  have Γ' : Bdry O S ((l + 1) * O.n) (Lab0.val O κ (tail O g j)) := hT.bdry B K hSD hl
    (fun σ μ hμ d hd i h1 h2 => tail_ne_z B hN hSD hj hC' hM hU σ hμ (lt_of_le_of_lt
        (Nat.cast_nonneg _) hd) h1 (h2.trans hlM)) hα
  have Γ : Bdry O (ball 0 1) ((l + 1) * O.n) (Lab0.val O κ Y) := K.bdry B (fun z hz => hDm (Or.inl
      hz)) hin h0 hl
  have h00 : lastStep ζ εₛ 0 ∈ S := ⟨0, by simp, rfl⟩
  have h01 : lastStep ζ εₛ 0 ∈ ball (0 : ℂ) 1 := by
    rw [lastStep_zero, mem_ball_zero_iff, norm_mul, hζ, Complex.norm_real, Real.norm_of_nonneg (by
        linarith)]; linarith
  obtain ⟨m, hm, p, hp, hh⟩ := H O Dm N B l (by nlinarith [B.n_pos]) ζ εₛ ρ₃ hζ hεₛ hεₛ1 hDm hρ
      hρΔ Φ hΦ hΦ0 _ _ Γ Γ' (by
    rintro (t | ⟨σ, d⟩ | _)
    · rfl
    · exact tail_agree B hN hSD hj hC' hM hU hSo hSc hnM K.y_joint K h00 h01 σ d.property
    · rfl)
  refine ⟨m, hm, p, hp, tail O g j, fun s hs => ?_⟩
  have hs' : s ∈ ball (0 : ℂ) (1 / 2) := by rw [mem_ball_zero_iff]; linarith
  have hsS : lastStep ζ εₛ s ∈ S := ⟨s, hs', rfl⟩
  exact ⟨tail_land B hN hSD hj hC' hM hU hSo hSc hnM K.y_joint hsS (h71 s hs') fun i h1 h2 => hα _
      hsS i h1 (h2.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos l))),
    fun i h1 h2 => hα _ hsS i h1 (h2.trans (Nat.mul_le_mul_right _ (Nat.le_succ l))), hh s hs⟩

end MLC.Transport

end PartD
