/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZQ
public import LeanPool.MandelbrotLocalConnectivity.PtZR
public import LeanPool.MandelbrotLocalConnectivity.ReC
public import LeanPool.MandelbrotLocalConnectivity.PtZM

/-! # `Re.Deliver`, I: the assembly

`Re.Deliver` from `Pt.fam_two`, `Pt.side₀_two_rad`, `Pt.cmp_of` and one hypothesis on the paths
(`Paths`), which speaks of one parameter only.
* `At c a z`: `z` is the point with the angle `a.1` and the potential `a.2`, or, if `a.2 = 0`, the
  landing point of the ray `a.1`;
* `Ang`: all choices in angles: `Cmb`, the loops `w`, the first parts of the paths `E j 1`. It
  depends on the periods, the angles, `l` and `δ₀`, so it is the same for both parameters;
* `Pths`: the paths of `Re.Side` with their fields, for given coordinates `Pt.Side₀`;
* `Paths`: **the order of the constants: `s`, `l`, `c₁` (the round holes), `R`, `δ₀`, then the
  exterior maps (their rotation = the marks), the coordinates, and `C`**;
* `deliver_of`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb
open MLC.StarRot hiding St
open MLC.Btt (Rb)
open MLC.Annul (Ext)
open MLC.PBw (Lnd Pth cat rad)
open MLC.Re (pt Orb Pts mk rev far rg Cmb Bdd Side Cmp Deliver)
open MLC.Pt (Side₀ Fam Lvs Gd Same Bs)

noncomputable section
namespace MLC.Rz

/-- the point with the angle `a.1` and the potential `a.2`; for `a.2 = 0` the landing point
-/
def At (c : ℂ) (a : ℝ × ℝ) (z : ℂ) : Prop :=
  (0 < a.2 ∧ z = Rb c a.1 a.2) ∨ (a.2 = 0 ∧ Ld (Rb c) a.1 z)

/--
all choices in angles and potentials: `Q` for `Re.Side`; `W j κ κ'` = the loop `w j κ κ'`; `e j`
on `[0, s₀ j]` = the first part of `E j 1`
-/
structure Ang where
  /-- The combinatorial data shared by the two parameters. -/
  Q : Cmb
  /-- The loops of paired accesses expressed in angle and potential. -/
  W : ℕ → ℕ → ℕ → ℝ → ℝ × ℝ
  /-- The angle and potential of the initial part of the marked path at each depth. -/
  e : ℕ → ℝ → ℝ × ℝ
  /-- The terminal parameter of the initial part of the marked path. -/
  s₀ : ℕ → ℝ

/--
the points of the loops and of the first parts of `E` have potential `≥ δ₀` or are on good rays of
the level `l * j + 1`
-/
structure Ang.Ok (A : Ang) (n : ℕ → ℕ) (l b : ℕ) (δ₀ : ℝ) (t t' : ℕ → ℝ) : Prop where
  q : A.Q.Ok n l b δ₀
  W :
    ∀ j,
      ∀ κ ∈ Icc 1 (n (l * j + 1)),
        ∀ κ' ∈ Icc 1 (n (l * j + 1)),
          κ % n (l * j) = κ' % n (l * j) →
            ∀ s ∈ Icc (0 : ℝ) 1,
              δ₀ ≤ (A.W j κ κ' s).2 ∨ Gd (t (l * j + 1)) (t' (l * j + 1)) (A.W j κ κ' s).1
  s₀ : ∀ j, 0 ≤ A.s₀ j ∧ A.s₀ j < 1
  e :
    ∀ j,
      ∀ s ∈ Icc 0 (A.s₀ j),
        δ₀ ≤ (A.e j s).2 ∨ Gd (t (l * j + 1)) (t' (l * j + 1)) (A.e j s).1

/-- **the paths of `Re.Side`** for given coordinates; the fields are those of `Re.Side` -/
structure Pths {c : ℂ} {n : ℕ → ℕ} {l : ℕ} {s r Λ R δ₀ : ℝ} {φ : ℕ → ℕ → ℂ → ℂ}
    (S : Side₀ c n l s r Λ R δ₀ φ) (Q : Cmb) (C : ℝ) where
  /-- The exterior paths from the access starts to the marked hole boundaries. -/
  ω : ℕ → ℕ → ℝ → ℂ
  /-- The paths across the region between two successive depths. -/
  τ : ℕ → ℕ → ℝ → ℂ
  /-- The paths to the round holes at a fixed depth. -/
  σ : ℕ → ℕ → ℝ → ℂ
  /-- The marked paths from the exterior to the holes. -/
  E : ℕ → ℕ → ℝ → ℂ
  /-- The loops comparing two accesses of the same bush. -/
  w : ℕ → ℕ → ℕ → ℝ → ℂ
  ω_pth :
    ∀ j,
      ∀ κ ∈ Icc 1 (n (l * j + 1)),
        Pth ({z | 1 ≤ ‖S.χ j (κ % n (l * j)) z‖} \ Orb c) (far c (Q.st j κ))
          ((S.χ j (κ % n (l * j))).symm 1) (ω j κ)
  τ_pth :
    ∀ j,
      ∀ κ ∈ Icc 1 (n (l * (j + 1) + 1)),
        Pth
          {z |
            Λ * ‖S.χ j (κ % n (l * j)) z‖ < r ∧
              ∀ i < n (l * (j + 1)),
                i % n (l * j) = κ % n (l * j) → 1 / r < ‖S.χ (j + 1) i z‖}
          ((S.χ j (κ % n (l * j))).symm (1 / Λ))
          ((S.χ (j + 1) (κ % n (l * (j + 1)))).symm 1) (τ j κ)
  σ_pth :
    ∀ j,
      ∀ κ ∈ Icc 1 (n (l * j + 1)),
        Pth
          {z |
            Λ * ‖S.χ j (κ % n (l * j)) z‖ < r ∧
              ∀ κ' ∈ Icc 1 (n (l * j + 1)),
                κ' % n (l * j) = κ % n (l * j) → S.ρ j κ' / r < ‖z - pt c κ'‖}
          ((S.χ j (κ % n (l * j))).symm (1 / Λ)) (pt c κ + S.ρ j κ) (σ j κ)
  τ_bdd :
    ∀ j,
      ∀ i < n (l * j),
        Bdd
          {z |
            Λ * ‖S.χ j i z‖ < r ∧
              ∀ i' < n (l * (j + 1)), i' % n (l * j) = i → 1 / r < ‖S.χ (j + 1) i' z‖}
          ((S.χ j i).symm (1 / Λ)) C
          {κ | κ ∈ Icc 1 (n (l * (j + 1) + 1)) ∧ κ % n (l * j) = i} (τ j)
  σ_bdd :
    ∀ j,
      ∀ i < n (l * j),
        Bdd
          {z |
            Λ * ‖S.χ j i z‖ < r ∧
              ∀ κ ∈ Icc 1 (n (l * j + 1)), κ % n (l * j) = i → S.ρ j κ / r < ‖z - pt c κ‖}
          ((S.χ j i).symm (1 / Λ)) C {κ | κ ∈ Icc 1 (n (l * j + 1)) ∧ κ % n (l * j) = i}
          (σ j)
  E_step :
    ∀ j, ∀ κ, 1 ≤ κ → κ < n (l * j + 1) → ∀ t ∈ Icc (0 : ℝ) 1, E j (κ + 1) t = f c (E j κ t)
  E_pth :
    ∀ j,
      ∀ κ ∈ Icc 1 (n (l * j + 1)),
        ContinuousOn (E j κ) (Icc 0 1) ∧
          E j κ 0 = far c (Q.st j κ) ∧
            E j κ 1 = pt c κ ∧ ∀ t ∈ Ico (0 : ℝ) 1, E j κ t ∉ Pts c (n (l * j + 1))
  step :
    ∀ j,
      ∀ κ ∈ Icc 1 (n (l * (j + 1) + 1)),
        Lnd (Orb c)ᶜ (ω (j + 1) κ)
          (cat (fun t => far c (Q.g j κ t))
            (cat (ω j (Q.par j κ)) (cat (rg Λ (S.χ j (κ % n (l * j)))) (τ j κ))))
  loop :
    ∀ j,
      ∀ κ ∈ Icc 1 (n (l * j + 1)),
        ∀ κ' ∈ Icc 1 (n (l * j + 1)),
          κ % n (l * j) = κ' % n (l * j) →
            Lnd (Orb c)ᶜ (cat (ω j κ) (rev (ω j κ'))) (w j κ κ')
  tail :
    ∀ j,
      ∀ i < n (l * j),
        Lnd ((fun i => pt c (mk (n (l * j)) i)) '' Iio (n (l * j)))ᶜ
          (cat (ω j (mk (n (l * j)) i)) (rad (S.χ j i))) (E j (mk (n (l * j)) i))
  last :
    ∀ j,
      ∀ κ ∈ Icc 1 (n (l * j + 1)),
        Lnd (Pts c (n (l * j + 1)))ᶜ
          (cat (ω j κ)
            (cat (rg Λ (S.χ j (κ % n (l * j))))
              (cat (σ j κ) fun t => pt c κ + (1 - t : ℝ) * S.ρ j κ)))
          (E j κ)

/-- `Re.Side` from its two parts -/
def side {c : ℂ} {n : ℕ → ℕ} {l : ℕ} {s r Λ R δ₀ C C' : ℝ} {φ : ℕ → ℕ → ℂ → ℂ}
    (S : Side₀ c n l s r Λ R δ₀ φ) {Q : Cmb} (P : Pths S Q C) (hC : C ≤ C') :
    Side c n l Q r Λ R C' δ₀ where
  χ := S.χ
  ρ := S.ρ
  ω := P.ω
  τ := P.τ
  σ := P.σ
  E := P.E
  w := P.w
  qc := S.qc
  hol := S.hol
  zero := S.zero
  sib := S.sib
  nest := S.nest
  orb := S.orb
  root := S.root
  ρ_pos := S.ρ_pos
  ρ_sib := S.ρ_sib
  ρ_nest := S.ρ_nest
  size := S.size
  ω_pth := P.ω_pth
  τ_pth := P.τ_pth
  σ_pth := P.σ_pth
  τ_bdd := fun j i hi => (P.τ_bdd j i hi).mono hC Subset.rfl
  σ_bdd := fun j i hi => (P.σ_bdd j i hi).mono hC Subset.rfl
  E_step := P.E_step
  E_pth := P.E_pth
  step := P.step
  loop := P.loop
  tail := P.tail
  last := P.last

/--
the paths are the choices `A`; the last part of `E j 1` is in the open sector of the level `l * j
+ 1`
-/
structure Rlz (A : Ang) (c : ℂ) (n : ℕ → ℕ) (l : ℕ) (t t' : ℕ → ℝ) (y y' : ℕ → ℂ)
    (E : ℕ → ℕ → ℝ → ℂ) (w : ℕ → ℕ → ℕ → ℝ → ℂ) : Prop where
  w :
    ∀ j,
      ∀ κ ∈ Icc 1 (n (l * j + 1)),
        ∀ κ' ∈ Icc 1 (n (l * j + 1)),
          κ % n (l * j) = κ' % n (l * j) →
            ∀ s ∈ Icc (0 : ℝ) 1, At c (A.W j κ κ' s) (w j κ κ' s)
  e : ∀ j, ∀ s ∈ Icc 0 (A.s₀ j), At c (A.e j s) (E j 1 s)
  sec :
    ∀ j,
      ∀ s ∈ Icc (A.s₀ j) 1,
        E j 1 s ∈
          Sec' (Rb c) (n (l * j + 1)) (y (l * j + 1)) (y' (l * j + 1)) (t (l * j + 1))
            (t' (l * j + 1))

/-- **What is left, for one parameter.** `y'` = the second points of the strips (`Pt.Lvs`)
-/
def Paths (A : ℕ → ℝ → Ang) (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (y y' : ℕ → ℂ) : Prop :=
  ∃ s₁ : ℝ,
    0 < s₁ ∧
      ∀ s,
        0 < s →
          s ≤ s₁ →
            ∃ l₁ : ℕ,
              ∀ l ≥ l₁,
                1 ≤ l →
                  ∃ c₂ : ℝ,
                    0 < c₂ ∧
                      ∀ c₁,
                        0 < c₁ →
                          c₁ ≤ c₂ →
                            ∃ R₁ : ℝ,
                              ∀ R ≥ R₁,
                                ∃ δ₁ : ℝ,
                                  ∀ δ₀ ≥ δ₁,
                                    0 < δ₀ →
                                      ∃ φ Θ : ℕ → ℕ → ℂ → ℂ,
                                        (∀ N i, Ext (Bs c n N i) (φ N i) (Θ N i)) ∧
                                          ∀ S :
                                            Side₀ c n l s (1 + s / 2)
                                              ((1 + 2 * s) / (1 + s)) R δ₀ φ,
                                            (∀ j κ,
                                                S.ρ j κ =
                                                  c₁ * diam (Bs c n (l * j + 1) κ)) →
                                              ∃ (C : ℝ) (P : Pths S (A l δ₀).Q C),
                                                Rlz (A l δ₀) c n l t t' y y' P.E P.w

lemma same_of {c c' z z' : ℂ} {δ₀ t t' : ℝ} {a : ℝ × ℝ} (hδ : 0 < δ₀)
    (h : δ₀ ≤ a.2 ∨ Gd t t' a.1) (h1 : At c a z) (h2 : At c' a z') :
    Same c c' δ₀ t t' z z' :=
  by
  rcases h1 with ⟨p, rfl⟩ | ⟨p, q⟩
  · rcases h2 with ⟨-, rfl⟩ | ⟨p', -⟩
    · exact Or.inl ⟨a.1, a.2, p, h, rfl, rfl⟩
    · linarith
  · rcases h2 with ⟨p', -⟩ | ⟨-, q'⟩
    · linarith
    · exact Or.inr ⟨a.1, h.resolve_left (by linarith), q, q'⟩

/--
**The assembly.** The choices in angles `A` are made from `b`, the periods and the angles, before
the parameter
-/
theorem deliver_of
    (h :
      ∀ (b : ℕ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ : ℕ → ℂ),
        ∃ A : ℕ → ℝ → Ang,
          ∀ (K : ℝ) (c : ℂ) (y y' : ℕ → ℂ) (Kf : ℕ → Set ℂ),
            StrictMono n →
              Fam K b c n t t' ρ y →
                Lvs c n t t' ρ y y' Kf →
                  (∀ l ≥ 1, ∀ δ₀ > 0, (A l δ₀).Ok n l b δ₀ t t') ∧ Paths A c n t t' y y') :
    Deliver := by
  intro b c c' hc hc' hs hF hS hW hW'
  obtain ⟨n, t, t', ρ, y, v, K, K', -, hn, -, -, -, F, F'⟩ := Pt.fam_two hs hF hS hW hW'
  obtain ⟨y', Kf, L⟩ := Pt.exists_lvs F.chain
  obtain ⟨v', Kf', L'⟩ := Pt.exists_lvs F'.chain
  obtain ⟨A, hA⟩ := h b n t t' ρ
  obtain ⟨hOk, s₁, a0, a1⟩ := hA K c y y' Kf hn F L
  obtain ⟨-, s₂, b0, b1⟩ := hA K' c' v v' Kf' hn F' L'
  obtain ⟨s₀, d0, -, d1⟩ := Pt.side₀_two_rad F F'
  have s0 : 0 < min s₀ (min s₁ s₂) := lt_min d0 (lt_min a0 b0)
  generalize e : min s₀ (min s₁ s₂) = s at s0
  have e0 : s ≤ s₀ := e ▸ min_le_left _ _
  have e1 : s ≤ s₁ := e ▸ (min_le_right _ _).trans (min_le_left _ _)
  have e2 : s ≤ s₂ := e ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r1, r2, l₀, l0, d2⟩ := d1 s s0 e0
  obtain ⟨l₁, a2⟩ := a1 s s0 e1
  obtain ⟨l₂, b2⟩ := b1 s s0 e2
  obtain ⟨l, h0, h1, h2⟩ : ∃ l, l₀ ≤ l ∧ l₁ ≤ l ∧ l₂ ≤ l :=
    ⟨max l₀ (max l₁ l₂), by omega, by omega, by omega⟩
  obtain ⟨m₀, p0, d3⟩ := d2 l h0
  obtain ⟨m₁, p1, a3⟩ := a2 l h1 (l0.trans h0)
  obtain ⟨m₂, p2, b3⟩ := b2 l h2 (l0.trans h0)
  obtain ⟨c₁, q, q0, q1, q2⟩ : ∃ c₁, 0 < c₁ ∧ c₁ ≤ m₀ ∧ c₁ ≤ m₁ ∧ c₁ ≤ m₂ :=
    ⟨min m₀ (min m₁ m₂), lt_min p0 (lt_min p1 p2), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨R₀, -, d4⟩ := d3 c₁ q q0
  obtain ⟨R₁, a4⟩ := a3 c₁ q q1
  obtain ⟨R₂, b4⟩ := b3 c₁ q q2
  obtain ⟨R, u0, u1, u2⟩ : ∃ R, R₀ ≤ R ∧ R₁ ≤ R ∧ R₂ ≤ R :=
    ⟨max R₀ (max R₁ R₂), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨δ, w, d5⟩ := d4 R u0
  obtain ⟨δ₁, a5⟩ := a4 R u1
  obtain ⟨δ₂, b5⟩ := b4 R u2
  obtain ⟨δ₀, w0, w1, w2⟩ : ∃ R, δ ≤ R ∧ δ₁ ≤ R ∧ δ₂ ≤ R :=
    ⟨max δ (max δ₁ δ₂), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hδ : 0 < δ₀ := w.trans_le w0
  obtain ⟨φ, Θ, X, a6⟩ := a5 δ₀ w1 hδ
  obtain ⟨φ', Θ', X', b6⟩ := b5 δ₀ w2 hδ
  obtain ⟨S, hρ⟩ := (d5 δ₀ w0).1 φ Θ X
  obtain ⟨S', hρ'⟩ := (d5 δ₀ w0).2 φ' Θ' X'
  obtain ⟨C, P, T⟩ := a6 S hρ
  obtain ⟨C', P', T'⟩ := b6 S' hρ'
  have ok := hOk l (l0.trans h0) δ₀ hδ
  refine
    ⟨n, l, (A l δ₀).Q, _, _, R, max C C', δ₀, r1, r2, ok.q, side S P (le_max_left _ _),
      side S' P' (le_max_right _ _),
      Pt.cmp_of L L' hδ _ _
        (fun j κ hκ κ' hκ' hm s hs =>
          same_of hδ (ok.W j κ hκ κ' hκ' hm s hs) (T.w j κ hκ κ' hκ' hm s hs)
            (T'.w j κ hκ κ' hκ' hm s hs))
        fun j => ?_⟩
  exact
    ⟨(A l δ₀).s₀ j, (ok.s₀ j).1, (ok.s₀ j).2, fun s hs =>
      same_of hδ (ok.e j s hs) (T.e j s hs) (T'.e j s hs), fun s hs =>
      ⟨T.sec j s hs, T'.sec j s hs⟩⟩

end MLC.Rz
