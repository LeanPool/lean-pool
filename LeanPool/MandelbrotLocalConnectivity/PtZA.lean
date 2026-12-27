/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZ
public import LeanPool.MandelbrotLocalConnectivity.PtK
public import LeanPool.MandelbrotLocalConnectivity.PtV

/-! # Bushes in the normal form: pairs from a bush to the next one, and the case of the main theorem

Package B6 of `notes-review/PartB-blueprint.md`.

* `bush_one`, `bush_two` (M4): `f` takes the bush `i` to the bush `i + 1`; between the normal
  forms this is a pair `(id, ι)`, `1 ≤ i < p`, or `(gg v, ι)`, `i = p` (the bush of `0`), and `ι`
  lifts to `G` with `G 0 = 0` between the universal
  coverings, which does not increase distances from `0` (`pair_one`, `pair_two`);
* `exists_bush_ren`: the normal form for all levels of a parameter with infinitely many satellite
  renormalizations of bounded type and bounded widths. -/

public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.Fl MLC.CanonProof
open MLC.Delay (Om)
open MLC.Rg (Bsh)
open MLC.Tun (Kn)
open MLC.Nc (Chain)
open MLC.PBw (Lit WidLe BddW)

noncomputable section
namespace MLC.Pt

variable {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

section one
variable (C : Chain c N n t t' ρ y)
include C

/-- one step, the critical point is not in the bush -/
theorem pl₁_step {i : ℕ} (hi : i % n (N - 1) ≠ 0) :
    Pl₁ c (Om c 0) (Lit c (n N)) (Bsh c (n (N - 1)) (n N) i)
      (Bsh c (n (N - 1)) (n N) (i + 1)) 1
    where
  bdd := Om_bdd c 0
  pull := om_pull _
  inv := fun z hz => lit_inv C _ hz
  pre := fun z hz h => bsh_pre C rfl hz h
  maps := fun z hz => bsh_iter C i 1 ▸ mem_image_of_mem _ hz
  surj := (bsh_iter C i 1).ge
  orb := fun j _ => bsh_lit C _ (orb_mem C j)
  off := fun j hj h => by
    have h2 := (bsh_mem C (orb_mem C j)).1 h
    obtain rfl : j = 0 := by omega
    have h3 : 0 ≡ i [MOD n (N - 1)] := Nat.ModEq.add_right_cancel' 1 h2
    exact hi (Eq.trans (show i % n (N - 1) = 0 % n (N - 1) from h3.symm) (Nat.zero_mod _))

/-- one step, from the bush of `0` -/
theorem pl_step :
    Pl c (Om c 0) (Lit c (n N)) (Bsh c (n (N - 1)) (n N) (n (N - 1)))
      (Bsh c (n (N - 1)) (n N) 1) 1 0
    where
  bdd := Om_bdd c 0
  pull := om_pull _
  inv := fun z hz => lit_inv C _ hz
  pre := fun z hz h => bsh_pre C (Nat.add_mod_left _ _) hz h
  maps := fun z hz => by
    have := mem_image_of_mem (f c)^[1] hz
    rwa [bsh_iter C, bsh_congr (Nat.add_mod_left _ _)] at this
  orb := fun j _ => bsh_lit C _ (orb_mem C j)
  lt := one_pos
  crit := orb_mem C 0
  only := fun j hj _ => by omega
  mem := by
    rw [bsh_iter C,
      bsh_congr
        (show (n (N - 1) + (1 - 0)) % n (N - 1) = 1 % n (N - 1) from Nat.add_mod_left _ _)];
    exact orb_mem C 0
end one

section two
variable (C : Chain c (N + 2) n t t' ρ y) {q : ℕ} [NeZero q] (hq : n (N + 1) = n N * q)
include C

omit [NeZero q] in
lemma yp_one (i : ℕ) (j : ZMod q) :
    (f c)^[1] '' Yp c (n N) (n (N + 1)) (n (N + 2)) i j =
      Yp c (n N) (n (N + 1)) (n (N + 2)) (i + 1) j :=
  by
  have h : kap (n N) (i + 1) j = kap (n N) i j + 1 := by unfold kap; ring
  rw [Yp, Yp, h]; exact bsh_iter C _ 1

include hq in
lemma yp_two (j : ZMod q) :
    (f c)^[1] '' Yp c (n N) (n (N + 1)) (n (N + 2)) (n N) j =
      Yp c (n N) (n (N + 1)) (n (N + 2)) 1 (j + 1) :=
  by
  have h1 :
    (f c)^[1] '' Bsh c (n (N + 1)) (n (N + 2)) (kap (n N) (n N) j) =
      Bsh c (n (N + 1)) (n (N + 2)) (kap (n N) (n N) j + 1) :=
    bsh_iter C _ 1
  refine h1.trans (bsh_congr ?_)
  have h2 := kap_succ (p := n N) (i := 1) j
  rw [← hq] at h2
  have h3 : kap (n N) (n N) j + 1 = kap (n N) 1 j + n N := by unfold kap; ring
  rw [h3]; exact h2.symm

variable {K₁ K₂ : ℝ} {i : ℕ} {X₁ X₂ : Set ℂ} {σ₁ E₁ σ₂ E₂ : ℂ → ℂ} {hX₁ hX₂ : ℝ}
  {PX₁ PX₂ : ℂ → ℂ} {h₁ h₂ : ZMod q → ℝ} {P₁ P₂ : ZMod q → ℂ → ℂ} {g₁ g₂ : ℝ}
  {R₁ R₂ u₁ u₂ : ℂ → ℂ} {v₁ v₂ a₁ a₂ : ℂ} {ι₁ e₁ ι₂ e₂ : ℂ → ℂ}

/-- **M4, degree 1**: the pair from the bush `i ≠ 0` to the bush `i + 1` -/
theorem bush_one (hi : i % n N ≠ 0)
    (B₁ :
      Bush K₁ c (n N) (n (N + 1)) (n (N + 2)) i (cu c (n (N + 1)) (y (N + 1)) i) q X₁ σ₁ E₁
        hX₁ PX₁ h₁ P₁ g₁ R₁ u₁ v₁ a₁ ι₁ e₁)
    (B₂ :
      Bush K₂ c (n N) (n (N + 1)) (n (N + 2)) (i + 1) (cu c (n (N + 1)) (y (N + 1)) (i + 1))
        q X₂ σ₂ E₂ hX₂ PX₂ h₂ P₂ g₂ R₂ u₂ v₂ a₂ ι₂ e₂) :
    ∃ ι G : ℂ → ℂ,
      Self ι ∧
        ι 0 = 0 ∧
          (∀ x, ‖x‖ < 1 → f c (σ₁ (ι x)) = σ₂ x) ∧
            (∀ (j : ZMod q) x,
                ‖x‖ < 1 →
                  ι x ∈ Ytr c (n N) (n (N + 1)) (n (N + 2)) i X₁ σ₁ j →
                    x ∈ Ytr c (n N) (n (N + 1)) (n (N + 2)) (i + 1) X₂ σ₂ j) ∧
              InjOn ι (X₂ ∪ E₂ '' S (hX₂ / 2)) ∧
                Self G ∧
                  G 0 = 0 ∧
                    (∀ u, ‖u‖ < 1 → u₁ (G u) = ι (u₂ u)) ∧
                      ∀ u, ‖u‖ < 1 → dd 0 (G u) ≤ dd 0 u :=
  by
  have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  obtain ⟨ι, T, hinj⟩ :=
    pair_single (pl₁_step C' hi) B₁.fill B₂.fill B₁.wd.zero
      (by rw [B₁.cusp, B₂.cusp]; exact cu_iter _ _ _ _)
  have hY :
    ∀ (j : ZMod q) x,
      ‖x‖ < 1 →
        ι x ∈ Ytr c (n N) (n (N + 1)) (n (N + 2)) i X₁ σ₁ j →
          x ∈ Ytr c (n N) (n (N + 1)) (n (N + 2)) (i + 1) X₂ σ₂ j :=
    fun j x hx h =>
    ⟨(T.mem x hx).1 h.1, by rw [mem_preimage, ← T.comm x hx, ← yp_one C]; exact
            mem_image_of_mem _ h.2⟩
  obtain ⟨G, g1, g2, g3, g4⟩ :=
    pair_one B₁.wd.bd.univ B₂.wd.bd.univ sdiff_subset B₁.wd.base B₂.wd.base T.self.1
      (fun x hx =>
        ⟨T.self.2 hx.1, fun h =>
          hx.2
            (by
              obtain ⟨j, hj⟩ := mem_iUnion.1 h
              exact mem_iUnion.2 ⟨j, hY j x (mem_ball1.1 hx.1) hj⟩)⟩)
      T.zero
  exact ⟨ι, G, T.self, T.zero, T.comm, hY, hinj, g1, g2, g3, g4⟩

include hq in
/--
**M4, degree 2**: the pair from the bush of `0` to the bush `1`; the hole `j` goes to the hole `j
+ 1`
-/
theorem bush_two
    (B₁ :
      Bush K₁ c (n N) (n (N + 1)) (n (N + 2)) (n N) (cu c (n (N + 1)) (y (N + 1)) (n N)) q
        X₁ σ₁ E₁ hX₁ PX₁ h₁ P₁ g₁ R₁ u₁ v₁ a₁ ι₁ e₁)
    (B₂ :
      Bush K₂ c (n N) (n (N + 1)) (n (N + 2)) 1 (cu c (n (N + 1)) (y (N + 1)) 1) q X₂ σ₂ E₂
        hX₂ PX₂ h₂ P₂ g₂ R₂ u₂ v₂ a₂ ι₂ e₂) :
    ∃ (a : ℂ) (ι G pr : ℂ → ℂ),
      Self ι ∧
        a ^ 2 = -v₂ ∧
          ι a = 0 ∧
            (∀ x, ‖x‖ < 1 → f c (σ₁ (ι x)) = σ₂ (gg v₂ x)) ∧
              (∀ (j : ZMod q) x,
                  ‖x‖ < 1 →
                    ι x ∈ Ytr c (n N) (n (N + 1)) (n (N + 2)) (n N) X₁ σ₁ j →
                      gg v₂ x ∈ Ytr c (n N) (n (N + 1)) (n (N + 2)) 1 X₂ σ₂ (j + 1)) ∧
                Self G ∧
                  G 0 = 0 ∧
                    Self pr ∧
                      pr 0 = a ∧
                        (∀ u, ‖u‖ < 1 → gg v₂ (pr u) = u₂ u ∧ u₁ (G u) = ι (pr u)) ∧
                          ∀ u, ‖u‖ < 1 → dd 0 (G u) ≤ dd 0 u :=
  by
  have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  have hne : σ₂ 0 ≠ (f c)^[0] c := fun e =>
    cu_off C (by omega) 1 (by rw [← B₂.cusp, e]; exact bsh_lit C _ (orb_mem C 0))
  obtain ⟨v, a, ι, e, b1, T, -⟩ := pair_double (pl_step C') B₁.fill B₂.fill B₁.wd.zero (by
    rw [B₁.cusp, B₂.cusp];
        exact (cu_iter _ _ _ _).trans (cu_eq C' (Nat.add_mod_left _ _)))
      hne
  obtain rfl : v = v₂ := T.inj₂ T.v_mem (B₂.wd.holes _ B₂.wd.crit) (b1.trans B₂.value.symm)
  have hY :
    ∀ (j : ZMod q) x,
      ‖x‖ < 1 →
        ι x ∈ Ytr c (n N) (n (N + 1)) (n (N + 2)) (n N) X₁ σ₁ j →
          gg v x ∈ Ytr c (n N) (n (N + 1)) (n (N + 2)) 1 X₂ σ₂ (j + 1) :=
    fun j x hx h =>
    ⟨T.maps x hx h.1, by rw [mem_preimage, ← T.comm x hx, ← yp_two C hq]; exact
          mem_image_of_mem _ h.2⟩
  obtain ⟨G, pr, g1, g2, g3, g4, g5, g6⟩ :=
    pair_two B₁.wd.bd.univ B₂.wd.bd.univ sdiff_subset B₁.wd.base B₂.wd.base T.self.1 T.v_lt
      (fun h => h.2 (mem_iUnion.2 ⟨_, B₂.wd.crit⟩))
      (fun x hx h =>
        ⟨T.self.2 (mem_ball1.2 hx), fun h' =>
          h.2 (by obtain ⟨j, hj⟩ := mem_iUnion.1 h'; exact mem_iUnion.2 ⟨_, hY j x hx hj⟩)⟩)
      T.a_sq T.a_zero
  exact ⟨a, ι, G, pr, T.self, T.a_sq, T.a_zero, T.comm, hY, g1, g2, g3, g4, g5, g6⟩
end two

end MLC.Pt
