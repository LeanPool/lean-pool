/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Planar
public import LeanPool.VertexGuards.Plane.Part

/-! # The number of triangles of a connected region is `n + 2 L - 4`

Here `n` is the number of corners and `L` the number of polygons. For the lower bound we write down
weights on the sides: differences of values at the corners, and differences between the values on
the triangles at a side and along the polygons. These weights are independent up to a constant, and
the bound follows by comparing dimensions. -/

@[expose] public section

open Filter Topology

namespace VertexGuards

/-- a function on `J`, extended by 0 -/
def ext0 {α : Type*} [DecidableEq α] (J : Finset α) : (J → ℚ) →ₗ[ℚ] (α → ℚ) where
  toFun g a := if h : a ∈ J then g ⟨a, h⟩ else 0
  map_add' g g' := by ext a; by_cases h : a ∈ J <;> simp [h]
  map_smul' t g := by ext a; by_cases h : a ∈ J <;> simp [h]

theorem ext0_mem {α : Type*} [DecidableEq α] {J : Finset α} (g : J → ℚ) (a : J) : ext0 J g a = g a
  :=
  dite_eq_left a.property

theorem ext0_not {α : Type*} [DecidableEq α] {J : Finset α} (g : J → ℚ) {a : α} (h : a ∉ J) :
    ext0 J g a = 0 := dite_eq_right h

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Tiling

variable {O : Loops V} {I : Finset V} {T : Tiling O.p (O.W I)}

instance (T : Tiling O.p (O.W I)) (d e : V × V) : Decidable (T.Sib d e) :=
  inferInstanceAs (Decidable (e = d ∨ e = T.rho d ∨ e = T.rho (T.rho d)))

omit [Fintype V] in
theorem Sib.rho_iff {r d : V × V} (hr : r ∈ T.D) (hd : d ∈ T.D) :
    T.Sib r (T.rho d) ↔ T.Sib r d := by
  have key : ∀ d ∈ T.D, T.Sib r d → T.Sib r (T.rho d) := by
    rintro d hd (rfl | rfl | rfl)
    exacts [.inr (.inl rfl), .inr (.inr rfl), .inl (rho3 hr)]
  refine ⟨fun h => ?_, key d hd⟩
  have := key _ (rho_mem (rho_mem hd)) (key _ (rho_mem hd) h)
  rwa [rho3 hd] at this

/-- a value for every triangle, read at its sides -/
def onTri (T : Tiling O.p (O.W I)) (R : Finset (V × V)) : (R → ℚ) →ₗ[ℚ] (V × V → ℚ) where
  toFun x d := ∑ r : R, if T.Sib r.val d then x r else 0
  map_add' x x' := by
    ext d; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  map_smul' t x := by
    ext d; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp

omit [Fintype V] in
theorem onTri_rho {R : Finset (V × V)} (hR : R ⊆ T.D) (x : R → ℚ)
    {d : V × V} (hd : d ∈ T.D) :
    T.onTri R x (T.rho d) = T.onTri R x d :=
  Finset.sum_congr rfl fun r _ => by simp only [Sib.rho_iff (hR r.property) hd]

/-- If values `l` at the corners, `X` on the triangles, and `Y` on the polygons have the same
differences at every side, these differences are 0. -/
theorem no_diff (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) {ι : Type*} {f : V → ι}
    (hf : ∀ v, f (O.σ v) = f v) {l : V → ℚ} {X : V × V → ℚ} {Y : ι → ℚ}
    (hX : ∀ d ∈ T.D, X (T.rho d) = X d) (h1 : ∀ d ∈ T.D, d.swap ∈ T.D → l d.1 - l d.2 = X d.swap -
      X d)
    (h2 : ∀ d ∈ O.W I, l d.1 - l d.2 = Y (f d.1) - X d) : ∀ d ∈ T.D, l d.1 = l d.2 := by
  let u : V × V → ℚ := fun d => l d.1 - l d.2
  have e1 : ∑ d ∈ T.D, u d * X d = 0 := by
    have := sum_rho (T := T) fun d => l d.1 * X d
    simp only [u, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    rw [← this]
    exact Finset.sum_congr rfl fun d hd => by rw [hX d hd]; rfl
  let A := T.D.filter fun d => d.swap ∈ T.D
  have hA : T.D.filter (fun d => ¬ d.swap ∈ T.D) = O.W I := by
    ext d
    rw [Finset.mem_filter]
    exact ⟨fun h => (link_or_wall h.1).resolve_left h.2, fun h => wall_mem hr.asym h⟩
  have e2 : ∑ d ∈ A, u d * X d = ∑ d ∈ A, u d.swap * X d.swap := by
    have k : ∀ d ∈ A, d.swap ∈ A := fun d hd => by
      have := Finset.mem_filter.1 hd
      exact Finset.mem_filter.2 ⟨this.2, by rw [Prod.swap_swap]; exact this.1⟩
    exact Finset.sum_nbij' Prod.swap Prod.swap k k (fun _ _ => Prod.swap_swap _)
      (fun _ _ => Prod.swap_swap _) fun d _ => by rw [Prod.swap_swap]
  have e3 : ∑ d ∈ A, u d * X d + ∑ d ∈ A, u d * X d = - ∑ d ∈ A, u d ^ 2 := by
    conv_lhs => rw [e2]
    nth_rw 1 [← e2]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have := Finset.mem_filter.1 hd
    have h3 := h1 d this.1 this.2
    have h4 : u d.swap = - u d := by simp only [u, Prod.fst_swap, Prod.snd_swap]; ring
    have h5 : X d.swap = X d + u d := by simp only [u]; linarith
    rw [h4, h5]; ring
  have e4 : ∑ d ∈ O.W I, u d * X d = - ∑ d ∈ O.W I, u d ^ 2 := by
    have h3 : ∑ d ∈ O.W I, u d * Y (f d.1) = 0 := by
      rw [Loops.W, Finset.sum_image fun _ _ _ _ e => (Prod.mk.inj e).1]
      simp only [u, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      symm
      refine Finset.sum_nbij' O.σ O.σ.symm (fun v hv => (hI v).2 hv) (fun v hv => ?_) (by simp)
        (by simp)
        fun v _ => by rw [hf]
      rw [← hI, Equiv.apply_symm_apply]; exact hv
    have h4 : ∀ d ∈ O.W I, u d * X d = u d * Y (f d.1) - u d ^ 2 := fun d hd => by
      have h5 : X d = Y (f d.1) - u d := by linarith [h2 d hd]
      rw [h5]; ring
    rw [Finset.sum_congr rfl h4, Finset.sum_sub_distrib, h3, zero_sub]
  have e5 : ∑ d ∈ A, u d ^ 2 + 2 * ∑ d ∈ O.W I, u d ^ 2 = 0 := by
    have := Finset.sum_filter_add_sum_filter_not T.D (fun d => d.swap ∈ T.D) fun d => u d * X d
    rw [hA, e1, e4] at this
    linarith
  have p1 : ∀ d ∈ A, 0 ≤ u d ^ 2 := fun _ _ => sq_nonneg _
  have p2 : ∀ d ∈ O.W I, 0 ≤ u d ^ 2 := fun _ _ => sq_nonneg _
  have q1 := Finset.sum_nonneg p1
  have q2 := Finset.sum_nonneg p2
  have r1 := (Finset.sum_eq_zero_iff_of_nonneg p1).1 (by linarith)
  have r2 := (Finset.sum_eq_zero_iff_of_nonneg p2).1 (by linarith)
  intro d hd
  have : u d = 0 := by
    by_cases h : d.swap ∈ T.D
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 (r1 d (Finset.mem_filter.2 ⟨hd, h⟩))
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 (r2 d ((link_or_wall hd).resolve_left h))
  exact sub_eq_zero.1 this

/-- the triangles are connected over links -/
def Conn (T : Tiling O.p (O.W I)) : Prop := ∀ d ∈ T.D, T.comp d = T.D

/-- values at the corners, on the triangles, and on the polygons give weights on the sides in `S` -/
noncomputable def spread (T : Tiling O.p (O.W I)) (S R : Finset (V × V)) (J : Finset V) {ι : Type*}
    [DecidableEq ι] (f : V → ι) (Λ : Finset ι) : ((J → ℚ) × (R → ℚ) × (Λ → ℚ)) →ₗ[ℚ] (S → ℚ) where
  toFun w e := ext0 J w.1 e.val.1 - ext0 J w.1 e.val.2 + (T.onTri R w.2.1 e.val -
    if e.val.swap ∈ T.D then T.onTri R w.2.1 e.val.swap else ext0 Λ w.2.2 (f e.val.1))
  map_add' w w' := by
    ext e; simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' t w := by
    ext e; simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    split_ifs <;> ring

/-- **A connected triangulation has at least `n + 2 L - 4` triangles.** -/
theorem at_least (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (T : Tiling O.p (O.W I))
    (hT : T.Conn) (hne : I.Nonempty) {ι : Type*} [DecidableEq ι] (f : V → ι)
    (hf : ∀ v, f (O.σ v) = f v) : 6 * (I.image f).card + 3 * I.card ≤ T.D.card + 12 := by
  obtain ⟨v0, hv0⟩ := hne
  obtain ⟨S, hS, hSc, hS1, hS2⟩ := exists_dirs (T := T) hr.asym
  obtain ⟨R, hR, hRc, hR1, hR2⟩ := exists_reps (T := T) T.D subset_rfl fun d hd => rho_mem hd
  let J := I.erase v0
  let Λ := (I.image f).erase (f v0)
  have inj : Function.Injective (T.spread S R J f Λ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨lam, x, y⟩ h0
    let l := ext0 J lam
    let X := T.onTri R x
    let Y := ext0 Λ y
    have h1 : ∀ e ∈ S, l e.1 - l e.2 + (X e - if e.swap ∈ T.D then X e.swap else Y (f e.1)) = 0 :=
      fun e he => congr_fun h0 ⟨e, he⟩
    have k1 : ∀ d ∈ T.D, d.swap ∈ T.D → l d.1 - l d.2 = X d.swap - X d := by
      intro d hd hs
      rcases hS1 d hd with h | h
      · have := h1 d h; rw [ite_eq_left hs] at this; linarith
      · have := h1 _ h; rw [Prod.swap_swap, ite_eq_left hd] at this
        simp only [Prod.fst_swap, Prod.snd_swap] at this; linarith
    have k2 : ∀ d ∈ O.W I, l d.1 - l d.2 = Y (f d.1) - X d := by
      intro d hd
      obtain ⟨hdD, hs⟩ := wall_mem (T := T) hr.asym hd
      have := h1 d ((hS1 d hdD).resolve_right fun h => hs (hS h))
      rw [ite_eq_right hs] at this; linarith
    have k3 := no_diff hI hr hf (fun d hd => onTri_rho hR x hd) k1 k2
    -- everything is constant, and 0 at `v0`
    have hw0 := wall_D T hr hv0
    have k4 : X (v0, O.σ v0) = 0 := by
      have h2 := k2 _ (mem_wall.2 hv0)
      have h3 := k3 _ hw0
      have h4 : Y (f v0) = 0 := ext0_not _ (Finset.notMem_erase _ _)
      simp only at h2 h3
      rw [h3, h4] at h2; linarith
    have k5 : ∀ e ∈ T.comp (v0, O.σ v0), l e.1 = 0 ∧ X e = 0 := by
      refine comp_ind ⟨ext0_not _ (Finset.notMem_erase _ _), k4⟩ (fun e he h => ?_) fun e he hs h
        => ?_
      · have he := (mem_comp.1 he).1
        exact ⟨(k3 e he).symm.trans h.1, (onTri_rho hR x he).trans h.2⟩
      · have he := (mem_comp.1 he).1
        have h2 := k1 e he hs
        have h3 := k3 e he
        refine ⟨h3.symm.trans h.1, ?_⟩
        rw [h3, h.2] at h2; linarith
    rw [hT _ hw0] at k5
    refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun r => ?_) (funext fun b => ?_))
    · have h2 := (k5 _ (wall_D T hr (Finset.mem_of_mem_erase a.property))).1
      exact (ext0_mem lam a).symm.trans h2
    · have h2 := (k5 _ (hR r.property)).2
      have h3 : X r.val = x r := by
        change (∑ r' : R, if T.Sib r'.val r.val then x r' else 0) = x r
        rw [Finset.sum_eq_single r, ite_eq_left (.inl rfl)]
        · intro r' _ hne
          exact ite_eq_right fun h => hne (Subtype.ext (hR2 _ r'.property _ r.property h))
        · exact fun h => (h (Finset.mem_univ _)).elim
      exact h3.symm.trans h2
    · obtain ⟨v, hv, hvb⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase b.property)
      have hw := wall_D T hr hv
      have h2 := k2 _ (mem_wall.2 hv)
      have h3 := k3 _ hw
      have h4 := (k5 _ hw).2
      simp only at h2 h3
      rw [h3, h4, hvb] at h2
      have h5 : Y b.val = y b := ext0_mem y b
      have h6 : Y b.val = 0 := by linarith
      exact h5.symm.trans h6
  have h1 := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod, Module.finrank_prod] at h1
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  rw [Finset.card_erase_of_mem hv0, Finset.card_erase_of_mem (Finset.mem_image_of_mem f hv0)] at h1
  rw [card_W] at hSc
  omega

/-- **A connected region with `n` corners and `L` polygons has `n + 2 L - 4` triangles**; `T.D.card`
is 3 times their number. -/
theorem count (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (T : Tiling O.p (O.W I))
    (hT : T.Conn) (hne : I.Nonempty) {ι : Type*} [DecidableEq ι] (f : V → ι)
    (hf : ∀ v, f (O.σ v) = f v) (hf' : O.Same fun u v => f u = f v) :
    T.D.card + 12 = 6 * (I.image f).card + 3 * I.card :=
  le_antisymm (planar hI hr T hne f hf') (at_least hI hr T hT hne f hf)

end Tiling

end VertexGuards
