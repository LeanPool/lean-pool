/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RgF
public import LeanPool.MandelbrotLocalConnectivity.RgI
public import LeanPool.MandelbrotLocalConnectivity.GrE
public import LeanPool.MandelbrotLocalConnectivity.NcM

/-!
# The hypotheses of `star_lift` and `wave_star` in the plane

`notes-review/AL-blueprint-A.md`, package B9. `C` is a chain with last level `N ≥ 2`, `p = n (N -
1)`; the nest is the one of `nestEx`; the little sets are `lvl c m j = {G = 0} ∩ f^j (K_m)`, `m =
n (N - 1)`, as in `little_chain`, `Down.petal`.

* `flws_bsh`: the flowers of the nest are the flowers `Bsh` of the tower. `lvl_fill`, `lvl_maps`:
  the hypotheses `hL`, `hΛ`.
* `adj_lvl`: an inner center is a point of the little set of each flower that it faces.
* `poly_lvl`: for `J = 0` all hypotheses on the tower hold together.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function

namespace MLC.Pn
open MLC.CanonProof MLC.Funnel MLC.Nc MLC.Delay MLC.FinOrb MLC.StarRot MLC.Rg MLC.Tun
open MLC.Prim (fill)

/-- the little set `j` of the level of period `m` -/
def lvl (c : ℂ) (m j : ℕ) : Set ℂ := {z | Gr c z = 0} ∩ (f c)^[j] '' Kn c m

section
variable {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

lemma gr_fill {z : ℂ} : Gr c z = 0 ↔ z ∈ fill c := by rw [Tn.fill_eq]; exact Iff.rfl

lemma lvl_fill (m j : ℕ) : lvl c m j ⊆ fill c := fun _ hz => gr_fill.1 hz.1

/-- the flowers of the nest `nestEx` -/
lemma flws_bsh {p q m : ℕ} [NeZero p] [NeZero q] (hq : q * p = m) :
    (fun i : ZMod p => Bsh c p m i.val) =
      Flws (fun i : Pt p q => (f c)^[i.val] '' Kn c (q * p)) :=
  by
  subst hq
  have fv : ∀ (i : Pt p q) (j : ZMod p), fl i = j ↔ i.val % p = j.val % p := fun i j => by
    rw [fl_val, ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val]
  funext j; ext z
  simp only [Bsh, Flws, mem_iUnion, mem_ofPred_eq, exists_prop, fv]
  constructor
  · rintro ⟨k, ⟨k1, k2⟩, hz⟩
    exact
      ⟨(k : Pt p q), by rwa [ZMod.val_natCast_of_lt k1], by rwa [ZMod.val_natCast_of_lt k1]⟩
  · rintro ⟨i, i1, hz⟩
    exact ⟨i.val, ⟨i.val_lt, i1⟩, hz⟩

/-- `f` maps the little sets into each other -/
theorem lvl_maps (C : Chain c N n t t' ρ y) (hN : 2 ≤ N) (X : ∀ z ∈ fill c, f c z ∈ fill c)
    [NeZero (n (N - 1))] (i : ZMod (n (N - 1))) :
    MapsTo (f c) (lvl c (n (N - 1)) i.val) (lvl c (n (N - 1)) (i + 1).val) :=
  by
  obtain ⟨-, -, -, ⟨K', Pe⟩, -⟩ := lvl_facts (chain_pred C hN)
  have h5 : ∀ m : ℕ, (f c)^[n (N - 1) * m] '' Kn c (n (N - 1)) = Kn c (n (N - 1)) :=
    fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, Function.iterate_add, image_comp, Pe.cyc, ih]
  have key :
    ∀ j, (f c)^[j] '' Kn c (n (N - 1)) = (f c)^[j % n (N - 1)] '' Kn c (n (N - 1)) :=
    fun j => by
    conv_lhs => rw [← Nat.mod_add_div j (n (N - 1)), Function.iterate_add, image_comp, h5]
  rintro z ⟨hz, u, hu, rfl⟩
  refine ⟨gr_fill.2 (X _ (gr_fill.1 hz)), ?_⟩
  have h6 : (i + 1).val % n (N - 1) = (i.val + 1) % n (N - 1) := by
    rw [← ZMod.natCast_eq_natCast_iff']; push_cast; simp
  rw [key, h6, ← key]
  exact ⟨u, hu, by rw [Function.iterate_succ_apply']⟩

/-- **An inner center is a point of the little set of each flower that it faces.** -/
theorem adj_lvl (C : Chain c N n t t' ρ y) (hN : 2 ≤ N) {p q : ℕ} [NeZero p] [NeZero q]
    (hp : p = n (N - 1)) (hq : q * p = n N) {θ : Pt p q → ℝ}
    (Ne :
      Nest c (Btt.Rb c) p q (fun i => (f c)^[i.val] '' Kn c (q * p))
        (fun j => (f c)^[(j - 1).val] (y N)) θ (Cen c N y))
    (hsub : ∀ i : ZMod p, Bsh c p (n N) i.val ⊆ lvl c p i.val) {i : ℕ} {j : ZMod p}
    (hj :
      Gr.Adj (Btt.Rb c) (fun j : ZMod p => (f c)^[(j - 1).val] (y N)) θ (Cen c N y)
        ((f c)^[i] (y (N - 1))) j) :
    (f c)^[i] (y (N - 1)) ∈ lvl c p j.val :=
  by
  subst hp
  obtain ⟨-, -, -, ⟨K', Pe⟩, -⟩ := lvl_facts (chain_pred C hN)
  obtain ⟨x, l, hx, rfl, m, hm⟩ := hj
  obtain ⟨g, X⟩ := Ne.dyn
  obtain ⟨y', K₂, Q⟩ := exists_nst C
  obtain ⟨l', hl', z1, z2⟩ :=
    Gr.inner_petal C hN (i := i) (e := (fl l - 1).val)
      ⟨x, _, hx, X.ld_add m (Ne.land l), fun s ⟨e, he⟩ =>
        hm s
          (Or.inl
            ⟨(e : ZMod (n (N - 1))) + 1,
              by
              obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
              have h1 :
                (f c)^[((e : ZMod (n (M + 1 - 1))) + 1 - 1).val] (y (M + 1)) =
                  (f c)^[e] (y (M + 1)) :=
                by rw [Q.cast_iff rfl, ZMod.natCast_zmod_val]; ring
              beta_reduce; rw [h1]; exact he⟩)⟩
        -- the cusp is in one little set only
  have k1 := Ne.mem l
  have k2 : (f c)^[(fl l - 1).val] (y N) ∈ (f c)^[(fl l).val] '' Kn c (n (N - 1)) :=
    (hsub (fl l)
        (by rw [congrFun (flws_bsh hq) (fl l)]; exact mem_iUnion₂.2 ⟨l, rfl, k1⟩)).2
  have hcen :
    ∀ i, (f c)^[(fl l - 1).val] (y N) ≠ (f c)^[i] ((f c)^[n (N - 1) - 1] (y (N - 1))) :=
    fun i h =>
    Ne.z_off _
      ⟨N - 1, by omega, by omega, i + (n (N - 1) - 1), by
        rw [h, Function.iterate_add_apply]⟩
      l k1
  have hl2 : l' = (fl l).val :=
    by
    rcases lt_trichotomy l' (fl l).val with h | h | h
    · exact absurd (Pe.meet _ _ h (ZMod.val_lt _) _ z2 k2).1 (hcen _)
    · exact h
    · exact absurd (Pe.meet _ _ h hl' _ k2 z2).1 (hcen _)
  exact ⟨gr_fill.2 (X.mem_iter (Ne.z_sub ⟨N - 1, by omega, by omega, 0, rfl⟩) i), hl2 ▸ z1⟩

end
end MLC.Pn
