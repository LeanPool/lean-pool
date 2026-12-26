/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Defs
public import LeanPool.VertexGuards.Plane.Holes
public import LeanPool.VertexGuards.Plane.Pieces

/-! # A triangulated region as a complex

Lemma 3.2. The sides of the triangles are the directed sides of the
triangulation, and the vertices are the corners themselves. Every piece of the triangulation is a
complex (`piece_ok`); the boundary curve of a corner is given by the number of its polygon. -/

@[expose] public section

open Real

namespace VertexGuards

variable {V : Type} [Fintype V] [DecidableEq V]

namespace Tiling

variable {O : Loops V} {I : Finset V}

/-- the triangles of `B` glued along common sides, without demands; the angle unit is 180 degrees -/
noncomputable def reg (T : Tiling O.p (O.W I)) (B : Finset (V × V)) : Reg (V × V) V where
  A := B
  nx := T.rho
  lk := Prod.swap
  org := Prod.fst
  ang d := T.ang d / π
  dm _ := 0
  am _ := 0

variable {T : Tiling O.p (O.W I)} {B : Finset (V × V)}

omit [Fintype V] in
theorem swap_ne {d : V × V} (hd : d ∈ T.D) : d.swap ≠ d := by
  classical
  intro e
  exact (ne_of_ccw (T.pos d hd).ne').1 (by rw [show d.2 = d.1 from (Prod.ext_iff.1 e).1])

omit [Fintype V] in
theorem reg_link [Finite V] (hB : T.Part B) {d : V × V} : (T.reg B).Link d ↔ d ∈ B ∧ d.swap ∈ B :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, swap_ne (hB.sub h.1)⟩⟩

theorem reg_wall (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (hB : T.Part B) {d : V × V} :
    (T.reg B).Wall d ↔ d ∈ O.W (crn B) := by
  rw [← hB.W_eq hI hr, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    have h1 : d ∈ B := h1
    refine ⟨(link_or_wall (hB.sub h1)).resolve_left fun h => h2 ((reg_link hB).2 ⟨h1, hB.lk d h1
      h⟩), h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun h => (wall_mem (T := T) hr.asym h1).2 (hB.sub ((reg_link hB).1 h).2)⟩

omit [Fintype V] in
theorem reg_glued [Finite V] (hB : T.Part B) : (T.reg B).Glued where
  nxA := hB.rho
  nx3 _ hx := rho3 (hB.sub hx)
  nx1 _ hx := (rho_ne (hB.sub hx)).1
  lk2 x _ := Prod.swap_swap x
  ends _ _ := rfl
  dmW _ _ h := (lt_irrefl _ h).elim
  amW _ _ h := (lt_irrefl _ h).elim

omit [Fintype V] in
theorem reg_conn [Finite V] (h : B ∈ T.pieces) : (T.reg B).Conn := by
  classical
  have hB := piece_part h
  refine ⟨piece_ne h, fun C hC hne => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hC
  have h1 : C ⊆ B := h1
  obtain ⟨d, hd⟩ := hne
  refine Finset.Subset.antisymm h1 ?_
  change B ⊆ C
  rw [← piece_eq h (h1 hd)]
  refine comp_ind (q := (· ∈ C)) hd (fun e _ he => h2 e he) fun e _ hs he => ?_
  exact h3 e he ((reg_link hB).2 ⟨h1 he, hB.lk e (h1 he) hs⟩)

omit [Fintype V] in
theorem reg_sum1 [Finite V] (hB : T.Part B) {d : V × V} (hd : d ∈ B) :
    (T.reg B).ang d + (T.reg B).ang ((T.reg B).nx d) + (T.reg B).ang ((T.reg B).pv d) = 1 := by
  classical
  have hd := hB.sub hd
  change T.ang d / π + T.ang (T.rho d) / π + T.ang (T.rho (T.rho d)) / π = 1
  have e1 : T.th (T.rho d) = d.1 := th_rho hd
  have e2 : T.th (T.rho (T.rho d)) = d.2 := th_rho (rho_mem hd)
  have : T.ang d + T.ang (T.rho d) + T.ang (T.rho (T.rho d)) = π := by
    rw [ang, ang, ang, e1, e2, rho2 hd]; exact angl_sum (T.pos d hd)
  rw [← add_div, ← add_div, this, div_self pi_ne_zero]

omit [Fintype V] in
theorem reg_tot (T : Tiling O.p (O.W I)) (B : Finset (V × V)) (v : V) :
    (T.reg B).tot v = T.totB B v / π := by
  classical
  rw [Reg.tot_eq, totB, div_eq_mul_inv, Finset.sum_mul]; rfl

theorem reg_W (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (hB : T.Part B) :
    (T.reg B).W = O.W (crn B) := by
  ext d; rw [Reg.mem_W, reg_wall hI hr hB]

/-- the weight of a piece with `n` corners and `L` polygons is `n + L - 1`, because `val6` is 6
times the weight minus 1 -/
theorem reg_val6 (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (ln : V → ℕ)
    (hf : ∀ v, ln (O.σ v) = ln v) (hf' : O.Same fun u v => ln u = ln v) (h : B ∈ T.pieces) :
    (T.reg B).val6 + 12 = 6 * (crn B).card + 6 * ((crn B).image ln).card := by
  have hB := piece_part h
  obtain ⟨d0, hd0⟩ := piece_ne h
  have hcount := count (hB.crn_inv hI hr) (hB.rim hI hr) (hB.tiling hI hr) (piece_conn hI hr h)
    ⟨d0.1, mem_crn.2 ⟨d0, hd0, rfl⟩⟩ ln hf hf'
  have e : (T.reg B).val6 = B.card + 3 * (O.W (crn B)).card + 6 * (∑ x ∈ B, 0) + 12 * (∑ x ∈ B, 0)
    := by
    rw [← reg_W hI hr hB]; rfl
  have hcount : B.card + 12 = _ := hcount
  rw [e, card_W, Finset.sum_const_zero]; omega

/-- **Every piece of a triangulated region is a complex.** This is
Lemma 3.2 without the statement on flips. -/
theorem piece_ok (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (ln : V → ℕ)
    (hf : ∀ v, ln (O.σ v) = ln v) (hf' : O.Same fun u v => ln u = ln v) (h : B ∈ T.pieces) :
    ∃ o, (T.reg B).Piece ln o := by
  have hB := piece_part h
  have hJ := hB.crn_inv hI hr
  have hrB := hB.rim hI hr
  obtain ⟨d0, hd0⟩ := piece_ne h
  have hne : (crn B).Nonempty := ⟨d0.1, mem_crn.2 ⟨d0, hd0, rfl⟩⟩
  have hc := piece_conn hI hr h
  have hcount := count hJ hrB (hB.tiling hI hr) hc hne ln hf hf'
  obtain ⟨o, _, _, hho⟩ := one_outer hJ hrB (hB.tiling hI hr) hc hne ln hf hf'
  have hlab : (T.reg B).labels ln = (crn B).image ln := by
    ext i; simp only [Reg.mem_labels, Finset.mem_image, mem_crn]
    constructor
    · rintro ⟨x, hx, e⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, e⟩
    · rintro ⟨v, ⟨x, hx, rfl⟩, e⟩; exact ⟨x, hx, e⟩
  have hW := reg_W hI hr hB
  refine ⟨o, ⟨reg_glued hB, reg_conn h, ?_, ?_, ?_, fun x hx => reg_sum1 hB hx, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨_, h2⟩ := O.mem_W.1 ((reg_wall hI hr hB).1 hx)
    change ln x.2 = ln x.1
    rw [h2, hf]
  · rw [hlab, hW, card_W]; exact hcount.le
  · intro x hx
    exact div_pos (ang_pos (hB.sub hx)) pi_pos
  · intro v
    rw [reg_tot, div_lt_iff₀ pi_pos]
    by_cases hv : v ∈ crn B
    · rw [hB.totB_tot hI hr hv]; exact tot_lt hI hr T (hB.crn_sub hr hv)
    · rw [totB, Finset.sum_eq_zero]
      · linarith [pi_pos]
      · intro d hd
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hd
        exact (hv (mem_crn.2 ⟨d, h1, h2⟩)).elim
  · intro i hi hio
    rw [hlab] at hi
    let J := (crn B).filter fun v => ln v = i
    have hJJ : ∀ v, O.σ v ∈ J ↔ v ∈ J := fun v => by simp only [J, Finset.mem_filter, hJ, hf]
    have hJn : J.Nonempty := by
      obtain ⟨v, hv, e⟩ := Finset.mem_image.1 hi
      exact ⟨v, Finset.mem_filter.2 ⟨hv, e⟩⟩
    have hs := hole_sum hJ hrB (hB.tiling hI hr) hJJ (Finset.filter_subset _ _) hJn
      (fun g hg u v huv => hf' g hg u v
        ((Finset.mem_filter.1 huv.1).2.trans (Finset.mem_filter.1 huv.2).2.symm)) (hho i hi hio)
    have e1 : ∑ x ∈ B with ln x.1 = i, T.ang x = ∑ v ∈ J, (hB.tiling hI hr).tot v := by
      have k := Finset.sum_fiberwise_of_maps_to (s := B.filter fun x => ln x.1 = i) (t := J)
        (g := Prod.fst) (fun x hx => by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨mem_crn.2 ⟨x, h1, rfl⟩, h2⟩) T.ang
      rw [← k]
      refine Finset.sum_congr rfl fun v hv => Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact (Finset.mem_filter.1 hv).2⟩, h2⟩
    have e2 : ∑ x ∈ B with ln x.1 = i, (if (T.reg B).Link x then (0 : ℝ) else 1) = J.card := by
      have k : ∀ x, (if (T.reg B).Link x then (0 : ℝ) else 1) = if ¬ (T.reg B).Link x then 1 else
        0 := by
        intro x; split_ifs <;> rfl
      simp only [k]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← card_W O J]
      congr 2
      ext x
      rw [Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        obtain ⟨h4, h5⟩ := O.mem_W.1 ((reg_wall hI hr hB).1 ⟨h1, h3⟩)
        exact O.mem_W.2 ⟨Finset.mem_filter.2 ⟨h4, h2⟩, h5⟩
      · intro h1
        obtain ⟨h4, h5⟩ := O.mem_W.1 h1
        obtain ⟨h6, h7⟩ := Finset.mem_filter.1 h4
        have h8 := (reg_wall hI hr hB).2 (O.mem_W.2 ⟨h6, h5⟩)
        exact ⟨⟨h8.1, h7⟩, h8.2⟩
    have e3 : (T.reg B).exc ln i = (∑ x ∈ B with ln x.1 = i, T.ang x) / π -
        ∑ x ∈ B with ln x.1 = i, (if (T.reg B).Link x then (0 : ℝ) else 1) := by
      rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]; rfl
    rw [e3, e1, e2, hs, mul_div_cancel_left₀ _ pi_ne_zero]
    linarith

end Tiling

end VertexGuards
