/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.PatchTorsion

/-! From the constant-power project, Develop.lean. -/

@[expose] public noncomputable section
namespace BGT.Local.Paths.Regular.Layer
open Multiplicative SemidirectProduct
variable {G : Type} {L : Local G} {A : Finset G} {K : Local.Budget} {R : Regular L A K}
  {a b c t δ B s q : ℝ} {x y : G} {P T : Set G}
  (D : R.Layer P T δ c B)
  {H J : Type} [Group H] [Group J] {f : G → H} {σ : MulAut H}

open Classical in
theorem intertwine (w : H →* J) (z : J) (e : ∀ x, w (σ x) = z * w x * z⁻¹)
    (n : Multiplicative ℤ) :
    w.comp ((zpowersHom _ σ) n).toMonoidHom =
      (MulAut.conj (zpowersHom _ z n)).toMonoidHom.comp w := by
  let τ := MulAut.conj z
  have act (i : ℤ) (x : H) : w ((σ ^ i) x) = (τ ^ i) (w x) := by
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [add_comm, zpow_add, zpow_add, zpow_one, zpow_one, MulAut.mul_apply, MulAut.mul_apply,
        e, ih]
      rfl
    | pred i ih =>
      rw [sub_eq_neg_add, zpow_add, zpow_add, zpow_neg _ 1, zpow_neg _ 1, zpow_one, zpow_one,
        MulAut.mul_apply, MulAut.mul_apply]
      apply τ.injective
      rw [MulAut.apply_inv_self, ← ih]
      change MulAut.conj z _ = _
      rw [MulAut.conj_apply, ← e, MulAut.apply_inv_self]
  ext x
  rw [zpowersHom_apply, zpowersHom_apply, map_zpow]
  exact act _ x

open Classical in
/-- Map an element to its residual group value and cyclic coordinate in the semidirect product. -/
def embed (f : G → H) (σ : MulAut H) (x : G) : H ⋊[zpowersHom _ σ] Multiplicative ℤ :=
  ⟨f (D.rest x), ofAdd (D.χ x)⟩

include D

open Classical in
theorem on_tail (hx : x ∈ R.part T δ) : D.embed f σ x = inl (f x) := by
  have eq := ((D.ker (R.mono (by linarith [D.room, D.positive] : δ ≤ c) hx.1)).mp hx.2).2
  rw [embed, rest, eq, neg_zero, p_zero, L.total_eq (L.right _)]
  rfl

open Classical in
theorem on_gen (M : R.Develops T δ a b f) :
    D.embed f σ D.u = inr (ofAdd 1) := by
  rw [embed, rest, D.cp, p_neg_one, L.total_eq (L.rightInv _), M.hom.1]
  rfl

open Classical in
theorem relation (M : R.Develops T δ a b f) (V : G → J) (hv : Respects L (R.part P t) V)
    (w : H →* J) (hw : ∀ x ∈ R.part T (t / b), w (f x) = V x)
    (lift : ∀ x ∈ R.part T δ, σ (f x) = f (D.act 1 x))
    (td : 16 * δ ≤ t / b) (tc : t ≤ c) (bc : 1 ≤ b) :
    ∀ x, w (σ x) = V D.u * w x * (V D.u)⁻¹ := by
  suffices w.comp σ.toMonoidHom = (MulAut.conj (V D.u)).toMonoidHom.comp w from
    fun x => DFunLike.congr_fun this x
  have dp := D.positive
  have tb : t / b ≤ t := div_le_self (by
    have := (le_div_iff₀ (by linarith : 0 < b)).mp td; nlinarith) bc
  have mc : D.m ≤ t := by linarith [D.le]
  apply M.unique
  intro x hx
  have cx := R.mono (by linarith : δ ≤ c) hx.1
  have px : x ∈ R.part P t := ⟨R.mono (by linarith : δ ≤ t) hx.1, ((D.ker cx).mp hx.2).1⟩
  have u := widen mc D.gen
  have v : L.inv D.u ∈ R.part P t := ⟨R.inverse D.h u.1, D.neg⟩
  have i : D.cost 1 ≤ δ := by rw [cost_one]; exact D.le
  have m := D.act_mem i hx (by linarith)
  have w1 := widen (td.trans tb) m
  have z : D.act 1 x ∈ R.part P t :=
    ⟨w1.1, ((D.ker (R.mono tc w1.1)).mp w1.2).1⟩
  have b1 := D.first i hx.1 (by linarith)
  rw [p_one] at b1
  have y : L.total D.u x ∈ R.part P t :=
    ⟨R.mono (by linarith : 6 * δ ≤ t) b1,
      (D.add (widen tc u) (widen tc px) (R.mono (by linarith) b1)).1⟩
  have neg : V (L.inv D.u) = (V D.u)⁻¹ := by
    have e := L.total_eq (L.leftInv D.u)
    apply mul_eq_one_iff_eq_inv.mp
    rw [← hv.2 v u (by rw [e]; exact ⟨R.unit D.h (by linarith), D.unit⟩), e, hv.1]
  change w (σ (f x)) = V D.u * w (f x) * (V D.u)⁻¹
  rw [lift _ hx, hw _ (widen td m), hw _ (widen (by linarith) hx)]
  rw [act, p_one, p_neg_one] at z ⊢
  rw [hv.2 y v z, hv.2 u px y, neg]

open Classical in
/-- Adjoin one infinite cyclic factor, retaining a uniform determining set
and extending local maps into arbitrary groups on a smaller ball. -/
theorem develop (tail : R.ModelAt T δ a b)
    (bc : 1 ≤ b) (ac : a ≤ c) (sq : q * δ ≤ s) (sa : q * s ≤ a)
    (qb : 10000 * B * b ≤ q) : R.ModelAt P δ s q := by
  obtain ⟨H, gr, f, M⟩ := tail
  have dp := D.positive
  have bp : 0 < b := by linarith
  have bb := D.big
  have bq : b ≤ q := by nlinarith
  have qp : 0 < q := by linarith
  have ds : δ ≤ s := (le_mul_of_one_le_left dp.le (bc.trans bq)).trans sq
  have sp := dp.trans_le ds
  have sc := (le_mul_of_one_le_left sp.le (bc.trans bq)).trans (sa.trans ac)
  have fit : 16 * (8 * (B * s)) ≤ a / 16 / b := by
    rw [le_div_iff₀ bp]
    nlinarith [mul_le_mul_of_nonneg_right qb sp.le]
  have ap := (mul_pos qp sp).trans_le sa
  have atail : a / 16 / b ≤ a := (div_le_self (by linarith) bc).trans (by linarith)
  have bs := le_mul_of_one_le_left sp.le bb
  have room : 16 * δ ≤ a / 16 / b := by linarith
  obtain ⟨σ, lift⟩ := D.automorphism M bc ac room
  have r {x} (hx : x ∈ R.part P s) : D.rest x ∈ R.part T (8 * (B * s)) :=
    D.rest_mem hx (by linarith)
  have ra {x} (hx : x ∈ R.part P s) : D.rest x ∈ R.part T a :=
    widen (by linarith : 8 * (B * s) ≤ a) (r hx)
  refine ⟨_, inferInstance, D.embed f σ,?_, ⟨?_,?_⟩,?_,?_,?_⟩
  · intro x hx y hy e
    have restEq := M.inj (ra hx) (ra hy) (congrArg SemidirectProduct.left e)
    have coord : D.χ x = D.χ y := ofAdd.injective (congrArg SemidirectProduct.right e)
    have v := D.recover hx (by linarith)
    rw [restEq, coord, D.recover hy (by linarith)] at v
    exact v.symm
  · rw [embed, rest, D.zero, neg_zero, p_zero, L.total_eq (L.right _), M.hom.1]
    rfl
  · intro x y hx hy hz
    have add := (D.add (widen sc hx) (widen sc hy) (R.mono sc hz.1)).2
    have hi : D.cost (D.χ x) ≤ 8 * (B * s) := (D.bound sc hx).trans (by linarith)
    have mem := widen (fit.trans atail) (D.act_mem hi (r hy) (by linarith))
    have z := ra hz
    have eq := D.rest_mul hx hy hz (by linarith)
    rw [eq] at z
    apply SemidirectProduct.ext
    · change f (D.rest (L.total x y)) = f (D.rest x) * (σ ^ D.χ x) (f (D.rest y))
      rw [D.iterate lift fit (by linarith) hi (r hy), eq, M.hom.2 (ra hx) mem z]
    change ofAdd (D.χ (L.total x y)) = ofAdd (D.χ x) * ofAdd (D.χ y)
    rw [add]
    rfl
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := finite_tail z hz
    obtain ⟨x, hx, xt, rfl⟩ := M.torsion y hy
    exact ⟨x, hx, ((D.ker (R.mono D.cp0 hx)).mp xt).1, D.on_tail ⟨R.mono dp.le hx, xt⟩⟩
  · intro J gj v w e
    apply SemidirectProduct.hom_ext
    · apply M.unique
      intro x hx
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← D.on_tail hx]
      exact e _ ⟨hx.1, ((D.ker (R.mono (ds.trans sc) hx.1)).mp hx.2).1⟩
    apply MonoidHom.ext_mint
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← D.on_gen M]
    exact e _ (widen D.le D.gen)
  intro J gj t lo hi V hv
  have tc := hi.trans sc
  have td : 16 * δ ≤ t / b := by
    rw [le_div_iff₀ bp]
    nlinarith [mul_le_mul_of_nonneg_right (show 16 * b ≤ q by nlinarith) dp.le]
  have tt := (le_div_iff₀ bp).mp td
  have sub {x} (hx : x ∈ R.part T t) : x ∈ R.part P t :=
    ⟨hx.1, ((D.ker (R.mono tc hx.1)).mp hx.2).1⟩
  obtain ⟨w, hw⟩ := M.extend ((mul_le_mul_of_nonneg_right bq dp.le).trans lo)
    (hi.trans (by linarith)) V ⟨hv.1, fun u v z => hv.2 (sub u) (sub v) (sub z)⟩
  have rel := D.relation M V hv w hw (σ := σ) (fun x hx => by
    simpa using lift 1 (.inl rfl) x (widen (by linarith) hx)) td tc bc
  refine ⟨SemidirectProduct.lift w (zpowersHom _ (V D.u)) (intertwine w _ rel),?_⟩
  intro x hx
  have tp : 0 < t := (mul_pos qp dp).trans_le lo
  have te : t / q ≤ t := div_le_self tp.le (bc.trans bq)
  have tz : t / b ≤ t := div_le_self tp.le bc
  have tr : 8 * (B * (t / q)) ≤ t / b := by
    rw [le_div_iff₀ bp]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (show 8 * B * b ≤ q by nlinarith) tp.le]
  have m := D.rest_mem hx (tr.trans (tz.trans tc))
  have cx : D.cost (D.χ x) ≤ B * (t / q) := D.bound (te.trans tc) hx
  have ct : 2 * D.cost (D.χ x) ≤ t := by linarith [D.nn (D.χ x)]
  have pow : D.p (D.χ x) ∈ R.part P t :=
    ⟨R.mono ct (D.power_small (ct.trans tc)), (D.power_data (ct.trans tc)).1.2⟩
  have back := D.recover hx (tr.trans (tz.trans tc))
  change w (f (D.rest x)) * V D.u ^ D.χ x = V x
  rw [hw _ (widen tr m), ← D.map_power hv (by nlinarith [D.le]) tc ct,
    ← hv.2 (sub (widen (tr.trans tz) m)) pow (by rw [back]; exact widen te hx), back]

end BGT.Local.Paths.Regular.Layer
