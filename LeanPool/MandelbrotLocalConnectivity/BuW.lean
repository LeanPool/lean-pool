/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZH
public import LeanPool.MandelbrotLocalConnectivity.PtZK
public import LeanPool.MandelbrotLocalConnectivity.PtZQ
public import LeanPool.MandelbrotLocalConnectivity.RzC

/-! # True arcs, XIII: one choice of the disks for all bushes, with the maps of the accesses

* `acc_uq`: the numbers `τ`, `e`, `x` of an access are determined by its angle;
* `Nf`: `X'`, `σ`, `E`, `u`, … are the data of a normal form (`Pt.Bush`) of the bush `i` of the
  level `N`;
* `Tw`: a normal form for every bush of every level; for each bush `κ` of the level `N + 1` its
  exterior ring in the disk of the bush of the level `N` that contains it (`T`); for each access
  `lam` of the level `N + 1` the map `G` from the disk of the level `N` to the disk of the level
  `N + 1`, with the class of `Rz.dd'`;
* `exists_tw`: **it exists, with one constant**. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.ArmLoop hiding cat
open MLC.Funnel MLC.Cusp MLC.CoverFacts MLC.Pt MLC.Rd MLC.PBw MLC.Re MLC.Fl
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.Delay (Om)
open MLC.Rg (Bsh Sp)
open MLC.Nc (Chain)
open MLC.Btt (Rb)
open MLC.StarRot (Sec')

noncomputable section
namespace MLC.Bus

/-! ## 1. Accesses -/

lemma kap_ptl {p q κ : ℕ} (hκ : κ ∈ Icc 1 (p * q)) :
    kap p (Rz.ptl p κ) (((κ - 1) / p : ℕ) : ZMod q) = κ :=
  by
  have hp : 0 < p :=
    Nat.pos_of_ne_zero fun h => by have := hκ.1; have := hκ.2; subst h; omega
  have hl : (κ - 1) / p < q := by
    rw [Nat.div_lt_iff_lt_mul hp, mul_comm]
    have := hκ.1
    have := hκ.2
    omega
  rw [kap, ZMod.val_natCast, Nat.mod_eq_of_lt hl, Rz.ptl]
  have := Nat.mod_add_div (κ - 1) p; have := hκ.1; omega

section
variable {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {Kf : ℕ → Set ℂ}
  {pr : ℕ → ℕ → ℕ} {τ e x a : ℕ → ℕ → ℝ} (L : Lvs c n t t' ρ y y' Kf)
  (A : Rz.Acc n t t' pr τ e x a)
include L A

/-- the ray of an access and its position are determined by the angle -/
theorem acc_uq {N lam : ℕ} (h : lam ∈ Icc 1 (n (N + 2))) {τ₁ e₁ x₁ : ℝ} {z : ℤ}
    (d : Dir (t (N + 1)) (t' (N + 1)) τ₁ e₁) (x0 : 0 < x₁) (x1 : x₁ < w₁ n N t t')
    (hz :
      2 ^ (lam - 1) * t (N + 2) + z = 2 ^ (Rz.ptl (n (N + 1)) lam - 1) * (τ₁ + e₁ * x₁)) :
    τ₁ = τ N lam ∧ e₁ = e N lam ∧ x₁ = x N lam :=
  by
  have L₁ := L.lv (N + 1) (by omega)
  have hn : 1 ≤ n (N + 1) := L₁.hn
  have hw : t (N + 1) < t' (N + 1) ∧ t' (N + 1) - t (N + 1) < 1 :=
    ⟨L₁.A.C.lt, by linarith [L₁.A.C.pos, L₁.A.C.lt_one]⟩
  obtain ⟨z₂, h2⟩ := A.base N lam h
  obtain ⟨z₃, h3⟩ := A.eq (N + 1) lam h
  have h4 := A.next N lam h
  obtain ⟨y0, y1⟩ := A.dist N lam h
  have d' := A.dir N lam h
  set k := Rz.ptl (n (N + 1)) lam with hk
  have hkm : k ∈ Icc 1 (n (N + 1)) := Rz.ptl_mem (by omega) lam
  rw [show N + 1 + 1 = N + 2 from rfl] at h3
  generalize τ N lam = τ₂ at *
  generalize e N lam = e₂ at *
  generalize x N lam = x₂ at *
  have hh : (0 : ℝ) < 1 := one_pos
  have key :
    2 ^ (k - 1) * (τ₁ + e₁ * x₁) = 2 ^ (k - 1) * (τ₂ + e₂ * x₂) + ((z + z₂ - z₃ : ℤ) : ℝ) :=
    by push_cast; linear_combination -hz + h2 + h4 - h3
  have sec :
    ∀ {τ e x : ℝ},
      Dir (t (N + 1)) (t' (N + 1)) τ e →
        0 < x →
          x < w₁ n N t t' →
            Rb c (τ + e * x) 1 ∈
              Sec' (Rb c) (n (N + 1)) (y (N + 1)) (y' (N + 1)) (t (N + 1)) (t' (N + 1)) :=
    fun {τ e x} d x0 x1 => by
    rcases d with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := L₁.near (i := 0) x0 (by rw [pow_zero, one_mul]; exact x1) hh
      simpa [Sp] using this
    · have := L₁.near' (i := 0) x0 (by rw [pow_zero, one_mul]; exact x1) hh
      simpa [Sp, sub_eq_add_neg] using this
  obtain ⟨Φ, b, ε, Nn, Z⟩ := L₁.X
  have h6 :=
    Z.inj_i (i := k - 1) (by have := hkm.1; have := hkm.2; omega)
      (subset_closure (sec d x0 x1)) (subset_closure (sec d' y0 y1))
      (by
        rw [L₁.dyn.step_iter _ _ _ hh, L₁.dyn.step_iter _ _ _ hh, key,
          L₁.dyn.add _ _ (by positivity)])
  obtain ⟨-, w, hw'⟩ := (L₁.dyn.inj _ _ _ _ hh hh).1 h6
  have h7 : w₁ n N t t' ≤ (t' (N + 1) - t (N + 1)) / 2 :=
    by
    refine div_le_div_of_nonneg_left (by linarith) two_pos ?_
    calc
      (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ _ := pow_le_pow_right₀ one_le_two hn
  have fin : ∀ {w : ℤ}, (-1 : ℝ) < w → (w : ℝ) < 1 → w = 0 := fun {w} b1 b2 =>
    by
    have c1 : (-1 : ℤ) < w := by exact_mod_cast b1
    have c2 : w < (1 : ℤ) := by exact_mod_cast b2
    omega
  rcases d with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases d' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl := fin (w := w) (by linarith) (by linarith)
    exact ⟨rfl, rfl, by push_cast at hw'; linarith⟩
  · obtain rfl := fin (w := w) (by linarith) (by linarith)
    push_cast at hw'; exfalso; linarith
  · obtain rfl := fin (w := w) (by linarith) (by linarith)
    push_cast at hw'; exfalso; linarith
  · obtain rfl := fin (w := w) (by linarith) (by linarith)
    exact ⟨rfl, rfl, by push_cast at hw'; linarith⟩
end

/-! ## 2. The disks -/

/-- the data of a normal form of the bush `i` of the level `N` -/
def Nf (K : ℝ) (c : ℂ) (n : ℕ → ℕ) (y : ℕ → ℂ) (N i : ℕ) (X : Set ℂ) (σ E : ℂ → ℂ) (hX : ℝ)
    (PX u : ℂ → ℂ) : Prop :=
  ∃ (q : ℕ) (_ : NeZero q) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ) (h₀ : ℝ) (P₀ : ℂ → ℂ) (v a
    : ℂ) (ι e : ℂ → ℂ),
    n (N + 1) = n N * q ∧
      Bush K c (n N) (n (N + 1)) (n (N + 2)) i (cu c (n (N + 1)) (y (N + 1)) i) q X σ E hX
        PX h P h₀ P₀ u v a ι e

/--
**the disks of all bushes, with the maps between them.** `σ N i ∘ u N i` = the covering map from
the disk of the bush `i` of the level `N` to the plane
-/
structure Tw (K θ C : ℝ) (c : ℂ) (n : ℕ → ℕ) (y : ℕ → ℂ) (pr : ℕ → ℕ → ℕ) (a : ℕ → ℕ → ℝ)
    (φ : ℕ → ℕ → ℂ → ℂ) where
  /-- The compact bushes in the filled cover coordinates. -/
  X : ℕ → ℕ → Set ℂ
  /-- The filled covering map for each bush. -/
  σ : ℕ → ℕ → ℂ → ℂ
  /-- The strip parametrization of the outer ring in the filled cover. -/
  E : ℕ → ℕ → ℂ → ℂ
  /-- The heights of the covering strips about the bushes. -/
  hX : ℕ → ℕ → ℝ
  /-- The projection from the exterior strip to the planar bush annulus. -/
  PX : ℕ → ℕ → ℂ → ℂ
  /-- The covering maps of the based disks into the filled covers. -/
  u : ℕ → ℕ → ℂ → ℂ
  nf :
    ∀ N, ∀ i ∈ Icc 1 (n N), Nf K c n y N i (X N i) (σ N i) (E N i) (hX N i) (PX N i) (u N i)
  /-- the exterior ring of the bush `κ` of the level `N + 1`, in the disk of the level `N`
  -/
  T : ℕ → ℕ → ℂ → ℂ
  T_diff :
    ∀ N,
      ∀ κ ∈ Icc 1 (n (N + 1)),
        DifferentiableOn ℂ (T N κ) (S θ) ∧ MapsTo (T N κ) (S θ) (ball 0 1)
  T_eq :
    ∀ N,
      ∀ κ ∈ Icc 1 (n (N + 1)),
        ∀ z ∈ S θ,
          σ N (Rz.ptl (n N) κ) (u N (Rz.ptl (n N) κ) (T N κ z)) = Px (φ (N + 1) κ) z
  T_near : ∀ N, ∀ κ ∈ Icc 1 (n (N + 1)), dd 0 (T N κ ((θ / 2 : ℝ) * I)) ≤ C
  /-- the map of the access `lam` of the level `N + 1` -/
  G : ℕ → ℕ → ℂ → ℂ
  G_self : ∀ N, ∀ lam ∈ Icc 1 (n (N + 2)), Self (G N lam)
  G_eq :
    ∀ N,
      ∀ lam ∈ Icc 1 (n (N + 2)),
        ∀ z,
          ‖z‖ < 1 →
            σ (N + 1) (Rz.ptl (n (N + 1)) lam)
                (u (N + 1) (Rz.ptl (n (N + 1)) lam) (G N lam z)) =
              σ N (Rz.ptl (n N) lam) (u N (Rz.ptl (n N) lam) z)
  G_near : ∀ N, ∀ lam ∈ Icc 1 (n (N + 2)), dd 0 (G N lam 0) ≤ C
  G_cls :
    ∀ N,
      ∀ lam ∈ Icc 1 (n (N + 2)),
        ∀ (z : ℂ) (γ γ' : ℝ → ℂ),
          Pth (ball 0 1) 0 z γ →
            Pth (ball 0 1) 0 (G N lam z) γ' →
              Lnd (Orb c)ᶜ
                ((fun z => σ N (Rz.ptl (n N) lam) (u N (Rz.ptl (n N) lam) z)) ∘ γ)
                (cat (Rz.dd' c n y pr a N lam)
                  ((fun z =>
                      σ (N + 1) (Rz.ptl (n (N + 1)) lam)
                        (u (N + 1) (Rz.ptl (n (N + 1)) lam) z)) ∘
                    γ'))

section
variable {K : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ}
  {Kf : ℕ → Set ℂ} {pr : ℕ → ℕ → ℕ} {τ e x a : ℕ → ℕ → ℝ} (F : Fam K b c n t t' ρ y)
include F

lemma _root_.MLC.Pt.Fam.orb_lit (N : ℕ) : Orb c ⊆ Lit c (n (N + 1)) := by
  rintro _ ⟨κ, -, rfl⟩; exact F.lit N κ (F.orb N κ)

/-- the covering maps to the plane -/
lemma Nf.maps {K₉ : ℝ} {N i : ℕ} {X : Set ℂ} {σ E : ℂ → ℂ} {hX : ℝ} {PX u : ℂ → ℂ}
    (H : Nf K₉ c n y N i X σ E hX PX u) :
    DifferentiableOn ℂ (fun z => σ (u z)) (ball 0 1) ∧
      MapsTo (fun z => σ (u z)) (ball 0 1) (Orb c)ᶜ :=
  by
  obtain ⟨q, _, h, P, h₀, P₀, v, a, ι, e, -, B⟩ := H
  have ub := B.wd.bd.univ.maps
  exact
    ⟨B.fill.holo.comp B.wd.bd.univ.diff fun z hz => (ub hz).1, fun z hz h =>
      (B.off (ub hz)).2 (F.orb_lit (N + 1) h)⟩

lemma _root_.MLC.Pt.Fam.ptl_ptl {N lam : ℕ} (hl : 1 ≤ lam) :
    Rz.ptl (n N) (Rz.ptl (n (N + 1)) lam) = Rz.ptl (n N) lam :=
  by
  have h1 := Rz.ptl_mod (m := n (N + 1)) hl
  have h2 := congrArg (· % n N) h1
  simp only [Nat.mod_mod_of_dvd _ (F.dvd N)] at h2
  have h3 := Rz.ptl_mem (F.pos (N + 1)) lam
  have h4 : Rz.ptl (n (N + 1)) lam - 1 ≡ lam - 1 [MOD n N] :=
    Nat.ModEq.add_right_cancel' 1
      (by rw [Nat.sub_add_cancel h3.1, Nat.sub_add_cancel hl]; exact h2)
  exact congrArg (· + 1) h4

end

end MLC.Bus
