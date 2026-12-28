/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlK
public import LeanPool.MandelbrotLocalConnectivity.FlA
public import LeanPool.MandelbrotLocalConnectivity.NcK

/-!
# The arcs of the canonical rectangles, and the pieces of a star

`notes-review/AL-blueprint-A.md`, package B7; `AL-proof.md`, 7 (S3).

* `eqv_of_joins`: two arcs that are joined by the same path are equivalent. `is_eqv`, `is_of_eqv`,
  `is_bar`, `rel_of_wide`, `rel_inj`: with `Complete`, the arcs `A a` of the rectangles are
  pairwise different, and each
  arc with `2 < wid` is one of them, up to orientation.
* `AtStar.rev`: the reversed piece is in the same star, with the reversed arc. `mid_uniq`: an arc
  has at most one center.
-/

public section

open Set Filter Topology Complex Metric Function
open scoped Real ENNReal

namespace MLC.Pn
open MLC.CanonProof MLC.Funnel MLC.Surf MLC.Nc MLC.Fl MLC.StarRot MLC.Prim

/-! ## 1. Arcs and canonical rectangles -/
section
variable {p : ℕ} [NeZero p] {U : Set ℂ} {C : ZMod p → Set ℂ} {h : ZMod p → ℝ}
  {P : ZMod p → ℂ → ℂ} (H : Holes U C)
  (hA : ∀ i, Height.AnnularCover U (⋃ j, C j) (C i) (h i) (P i))
include H hA

theorem eqv_of_joins {b b' : Arc P h} {γ : ℝ → ℂ} (j : b.Joins γ) (j' : b'.Joins γ) :
    b.Eqv b' := by
  have h1 := Unif.riemannMapping Uz.planeUnif schoenflies
  obtain ⟨h₀, P₀, O⟩ := outerCoverExists Uz.planeUnif h1 U p C H
  have k :=
    joins_opath H (extRiemann h1) hA O (a := up P₀ h₀ b) j (by simp [CanonProof.up])
      (by simp [CanonProof.up])
  obtain ⟨e1, e2, e3⟩ :=
    joins_eqv H (extRiemann h1) hA O (a := up P₀ h₀ b) (b := up P₀ h₀ b') j j'
      (AlignM.OHomV.refl k.1 k.2)
  exact ⟨Option.some.inj e1, Option.some.inj e2, e3⟩

omit [NeZero p] H hA in
lemma up_eqv {P₀ : ℂ → ℂ} {h₀ : ℝ} {b b' : Arc P h} (E : b.Eqv b') :
    (up P₀ h₀ b).Eqv (up P₀ h₀ b') :=
  ⟨congrArg some E.1, congrArg some E.2.1, E.2.2⟩

theorem wid_eqv {b b' : Arc P h} (E : b.Eqv b') : b.wid = b'.wid := by
  obtain ⟨h₀, P₀, Sy⟩ := exists_sys H hA
  exact Arc.Rel.wid (a := up P₀ h₀ b) (b := up P₀ h₀ b') Sy QuadMap.quadMap (.inl (up_eqv E))

theorem wid_rev (hp : ∀ j, 0 < h j) (b : Arc P h) : (b.rev hp).wid = b.wid :=
  by
  obtain ⟨h₀, P₀, Sy⟩ := exists_sys H hA
  exact
    Arc.Rel.wid (a := up P₀ h₀ (b.rev hp)) (b := up P₀ h₀ b) Sy QuadMap.quadMap
      (.inr (Arc.Eqv.refl _))

theorem wid_rel (hp : ∀ j, 0 < h j) {b b' : Arc P h} (E : b.Rel hp b') : b.wid = b'.wid := by
  rcases E with E | E
  · exact wid_eqv H hA E
  · rw [wid_eqv H hA E, wid_rev H hA]

variable {lw : ZMod p → ℝ} {Ce : ℝ} {D : Canon U C lw Ce} {E : D.Quads h P}

theorem is_eqv {b b' : Arc P h} {α : Fin D.m × Bool} (I : Is E b α) (I' : Is E b' α) :
    b.Eqv b' := by
  obtain ⟨a1, a2, a3, n, a4⟩ := I
  obtain ⟨b1, b2, b3, n', b4⟩ := I'
  obtain ⟨h₀, P₀, Sy⟩ := exists_sys H hA
  obtain ⟨lo, hi, hlt, hJ⟩ := Sy.Jv_Ioo (e := some b.e) (f := some b.f) b.L b.N
  have hJ' : b.J = Ioo lo hi := hJ
  obtain ⟨x, hx⟩ : b.J.Nonempty := by rw [hJ']; exact nonempty_Ioo.2 hlt
  have hx' : x + ((n' - n : ℤ) : ℝ) ∈ b'.J := by
    rw [a4] at hx; rw [b4]; push_cast; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨e1, e2, e3⟩ :=
    Arc.eqv_of_meet Sy (a := up P₀ h₀ b) (b := up P₀ h₀ b')
      (congrArg some (a1.symm.trans b1)) hx hx'
  exact ⟨a1.symm.trans b1, a2.symm.trans b2, e3⟩

theorem is_of_eqv {b b' : Arc P h} {α : Fin D.m × Bool} (I : Is E b α) (Q : b.Eqv b') :
    Is E b' α := by
  have hw := wid_eqv H hA Q
  obtain ⟨a1, a2, a3, n, a4⟩ := I
  obtain ⟨e, f, T, T', L, N⟩ := b
  obtain ⟨e', f', V, V', L', N'⟩ := b'
  obtain ⟨h1, h2, k, m, h3⟩ := Q
  obtain rfl : e = e' := h1
  obtain rfl : f = f' := h2
  refine ⟨a1, a2, by rw [a3, hw], n + k, ?_⟩
  change Jv (h e) (h f) T = _ at a4
  change Jv (h e) (h f) V = _
  have h4 : ∀ x : ℝ, x + k ∈ Jv (h e) (h f) V ↔ x ∈ Jv (h e) (h f) T := fun x => by
    rw [← Jv_shift k, Jv_congr (T := T) (n := m) h3]
  ext x
  have h5 := h4 (x - k)
  rw [sub_add_cancel] at h5
  rw [h5, a4]
  push_cast
  constructor <;> rintro ⟨k1, k2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- the reversed arc belongs to the reversed rectangle -/
theorem is_bar (HL : Listed E) (hX : ∀ a, 0 < D.XH a) (hp : ∀ j, 0 < h j) {b : Arc P h}
    {α : Fin D.m × Bool} (B : Is E b α) : Is E (b.rev hp) (D.bar α) :=
  by
  obtain ⟨b₀, k1, k2, k3, R⟩ := rect_of_listed HL hX α
  obtain ⟨b₁, l1, l2, l3, R'⟩ := rect_of_listed HL hX (D.bar α)
  have R' : Rect b₁ (D.XH α.1) (E.Φ (D.bar α)) := R'
  have hx : D.XH α.1 / 2 ∈ Ioo (-1) (D.XH α.1 + 1) :=
    ⟨by linarith [hX α.1], by linarith [hX α.1]⟩
  have hin : ∀ y ∈ Ioo (0 : ℝ) 1, ((D.XH α.1 / 2 : ℝ) + y * I : ℂ) ∈ Qd (D.XH α.1) :=
    fun y hy => ⟨by simpa using hx, by simpa using hy⟩
  have key :
    ∀ {b : Arc P h} {Φ : ℂ → ℂ},
      Rect b (D.XH α.1) Φ → b.Joins fun y => P b.e (Φ ((D.XH α.1 / 2 : ℝ) + y * I)) :=
    fun {b Φ} R =>
    ⟨fun y => Φ ((D.XH α.1 / 2 : ℝ) + y * I), R.hol.continuousOn.comp (by fun_prop) hin,
      fun y hy => ⟨R.bij.mapsTo (hin y hy), rfl⟩, R.bot _ hx, R.top _ hx⟩
  obtain ⟨h₀, P₀, Sy⟩ := exists_sys H hA
  have j1 :
    (b₀.rev hp).Joins fun y =>
      P b₀.e (E.Φ α ((D.XH α.1 / 2 : ℝ) + ((1 - y : ℝ) : ℂ) * I)) :=
    (key R).rev (a := up P₀ h₀ b₀) Sy
  have j2 :=
    (key R').congr (γ' := fun y =>
      P b₀.e (E.Φ α ((D.XH α.1 / 2 : ℝ) + ((1 - y : ℝ) : ℂ) * I))) fun y hy =>
      by
      have := E.turn α _ (hin _ (one_sub_mem hy))
      rw [k1, ← this, l1, D.src_bar]
      congr 2
      simp only [Surf.rot]; push_cast; ring
  have e1 := eqv_of_joins H hA j2 j1
  exact is_of_eqv H hA (is_of_eqv H hA l3 e1) ((is_eqv H hA k3 B).rev hp)

/-- an arc with width `> 2` belongs to a rectangle, up to orientation -/
theorem rel_of_wide (HL : Listed E) (HC : Complete E) (hX : ∀ a, 0 < D.XH a)
    (hp : ∀ j, 0 < h j) {A : Fin D.m → Arc P h} (hAr : ∀ a, Is E (A a) (a, true))
    {e : Arc P h} (he : 2 < e.wid) : ∃ a, e.Rel hp (A a) :=
  by
  obtain ⟨⟨a, s⟩, I, -⟩ := HC e he
  refine ⟨a, ?_⟩
  cases s with
  | true => exact .inl (is_eqv H hA I (hAr a))
  | false => exact .inr (is_eqv H hA I (is_bar H hA HL hX hp (hAr a)))

/-- different rectangles have different arcs -/
theorem rel_inj (HL : Listed E) (HC : Complete E) (hX : ∀ a, 0 < D.XH a) (hp : ∀ j, 0 < h j)
    {A : Fin D.m → Arc P h} (hAr : ∀ a, Is E (A a) (a, true)) {a a' : Fin D.m}
    (R : (A a).Rel hp (A a')) : a = a' :=
  by
  have hw : 2 < (A a).wid := by have := (hAr a).2.2.1; have := hX a; simp only at *; linarith
  obtain ⟨α, -, hu⟩ := HC _ hw
  have h1 := hu _ (hAr a)
  rcases R with R | R
  · have h2 := hu _ (is_of_eqv H hA (hAr a') R.symm)
    exact congrArg Prod.fst (h1.trans h2.symm)
  · have h2 := hu _ (is_of_eqv H hA (is_bar H hA HL hX hp (hAr a')) R.symm)
    exact congrArg Prod.fst (h1.trans h2.symm)
end

/-! ## 2. Pieces of a star -/
section
variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ} {U U' : Set ℂ} {C : ZMod p → Set ℂ}
  {Θ F : ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}

omit [NeZero p] in
/-- **the reversed piece** -/
theorem AtStar.rev (hp : ∀ j, 0 < h j) {γ : ℝ → ℂ} {s u : ℝ} {e : Arc P h} {y : ℂ}
    (H : AtStar r Z U' Θ F γ s u e y) :
    AtStar r Z U' Θ F (fun v => γ (s + u - v)) s u (e.rev hp) y :=
  by
  obtain ⟨g, κ, χ, g1, g2, g3, g4, X, ⟨c1, c2, c3⟩, x1, x2⟩ := H
  refine
    ⟨fun v => e.T (g (1 - v)), fun v => e.T (κ (1 - v)), fun w => χ (e.T' w),
      e.L.d.continuousOn.comp (g1.comp (by fun_prop) fun _ hv => one_sub_mem hv) fun _ hv =>
        g2 (one_sub_mem hv),
      fun _ hv => e.L.m (g2 (one_sub_mem hv)), g4.comp tends_sub, ?_, X.rev hp,
      ⟨c1.comp e.L.d'.continuousOn e.L.m', fun w hw => c2 (e.L.m' hw), fun w hw => ?_⟩,
      fun v hv => ?_, ?_⟩
  · refine (g3.comp tends_sub').congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with v hv
    exact congrArg im (e.L.l _ (g2 (one_sub_mem hv))).symm
  · change F (χ (e.T' w)) = P e.f w
    rw [c3 _ (e.L.m' hw)]; exact e.L.symm.c w hw
  · change χ (e.T' (e.T (g (1 - v)))) = _
    rw [e.L.l _ (g2 (one_sub_mem hv)), x1 _ (one_sub_mem hv)]
    congr 1; ring
  · change χ (e.T' (e.T (κ (1 - 1 / 2)))) = _
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, e.L.l _ (X.maps half_mem), x2]

/-- **an arc between two flowers has at most one center** -/
theorem mid_uniq (N : Nest c r p q K a θ Z) (M : Mrk K U C Θ)
    (hA : ∀ j, Height.AnnularCover U (⋃ i, C i) (C j) (h j) (P j)) {e : Arc P h}
    (hef : e.e ≠ e.f) {z z' : ℂ} {κ κ' : ℝ → ℂ} (hz : z ∈ Z) (hz' : z' ∈ Z)
    (X : StarPath r Z Θ e z κ) (X' : StarPath r Z Θ e z' κ') : z = z' :=
  by
  obtain ⟨h1, h2⟩ := adj_of_star N M hA hz X hef
  obtain ⟨h1', h2'⟩ := adj_of_star N M hA hz' X' hef
  obtain ⟨σ, s1, s2, ho, γ, hσ, -⟩ := Gr.starArc N hz h1 h2
  obtain ⟨w, -, -, -, -, h3⟩ := Gr.coStar' N hσ ho (by rw [s1, s2]; exact hef)
  rw [s1, s2] at h3
  rw [h3 z hz h1 h2, h3 z' hz' h1' h2']

end
end MLC.Pn
