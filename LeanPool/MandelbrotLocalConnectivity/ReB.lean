/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ReA
public import LeanPool.MandelbrotLocalConnectivity.BuA
public import LeanPool.MandelbrotLocalConnectivity.BoettR

/-! # The end of Part B, II: what the packages B6-B10 and the rest of B12 have to deliver

Statements only. They replace the tree, the types and `Htp` (B13) of
`notes-review/PartB-blueprint.md`. See `Side` for one parameter, `Cmp` for the comparison map,
`Deliver` for the target of the packages.

*Levels.* `n 0 = 1 < n 1 < …` are the periods. The construction uses the levels `l * j`; `j` is
the *depth*. A bush of depth `j` is `Bsh c (n (l*j)) (n (l*j+1)) i`, `i < n (l*j)`. Its petals and
its accesses have the numbers `κ ∈ [1, n (l*j+1)]` with `κ ≡ i`
modulo `n (l*j)`: the petal `κ` is `f^κ (Kn c (n (l*j+1)))` and contains `pt c κ = f^κ (0)`; the
access `κ` is the ray `2^(κ-1) t`, `t` the first angle of the level `l*j+1`.
The numbers are taken from `[1, m]` and not from `[0, m)`, since `f^κ (E 1) = E (κ+1)` is used for
the path `E κ` from far away along the ray `κ` into the petal `κ` to `pt c κ`.

*No embedded tree is needed, and no generators of `π₁`.* The end of the proof lifts the paths `E
κ` only. In exchange, **the classes of the paths have to be bounded for all accesses of a bush**,
not only for one: a ray that reaches a bush from the other side differs by a loop around other
bushes.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open MLC.Cusp MLC.PBw
open MLC.ArmLoop (dd)

noncomputable section
namespace MLC.Re
open MLC.HC MLC.FinOrb
open MLC.Btt (Rb)

/-- the points of the critical orbit; `pt c 1 = c` -/
def pt (c : ℂ) (κ : ℕ) : ℂ := (f c)^[κ] 0
/-- the critical orbit from the critical value on -/
def Orb (c : ℂ) : Set ℂ := pt c '' Ici 1
/-- the first `m` points -/
def Pts (c : ℂ) (m : ℕ) : Set ℂ := pt c '' Icc 1 m
/--
the marked access (and petal) of the bush `i` among `m` bushes: the representative of `i` in `[1,
m]`
-/
def mk (m i : ℕ) : ℕ :=
  if i = 0 then m else i
/-- the path backwards -/
def rev (γ : ℝ → ℂ) (t : ℝ) : ℂ := γ (1 - t)
/-- a point given by angle and potential -/
def far (c : ℂ) (q : ℝ × ℝ) : ℂ := Rb c q.1 q.2
/-- from the hole curve `χ = 1` to the outer curve `χ = 1 / Λ` of the next piece -/
def rg (Λ : ℝ) (χ : ℂ ≃ₜ ℂ) (t : ℝ) : ℂ := χ.symm ((1 - t * (1 - 1 / Λ) : ℝ) : ℂ)

/--
**Combinatorial data**, the same for both parameters. `par j κ` = the access of the bush of depth
`j` through which the access `κ` of depth `j + 1` comes; `st j κ` = angle and potential of the
point where the access `κ` starts;
`g j κ` = a path from `st (j+1) κ` to `st j (par j κ)` in the region of large potential. -/
structure Cmb where
  /-- The parent access at the preceding depth for each access. -/
  par : ℕ → ℕ → ℕ
  /-- The angle and potential of the initial point of each access. -/
  st : ℕ → ℕ → ℝ × ℝ
  /-- The path in angle and potential joining the access start to the parent start. -/
  g : ℕ → ℕ → ℝ → ℝ × ℝ

/-- the conditions on the combinatorial data -/
structure Cmb.Ok (Q : Cmb) (n : ℕ → ℕ) (l b : ℕ) (δ₀ : ℝ) : Prop where
  l_pos : 1 ≤ l
  zero : n 0 = 1
  mono : StrictMono n
  dvd : ∀ k, n k ∣ n (k + 1)
  bdd : ∀ k, n (k + 1) ≤ b * n k
  δ_pos : 0 < δ₀
  par :
    ∀ j,
      ∀ κ ∈ Icc 1 (n (l * (j + 1) + 1)),
        Q.par j κ ∈ Icc 1 (n (l * j + 1)) ∧ Q.par j κ % n (l * j) = κ % n (l * j)
  st : ∀ j, ∀ κ ∈ Icc 1 (n (l * j + 1)), δ₀ ≤ (Q.st j κ).2
  g :
    ∀ j,
      ∀ κ ∈ Icc 1 (n (l * (j + 1) + 1)),
        ContinuousOn (Q.g j κ) (Icc 0 1) ∧
          Q.g j κ 0 = Q.st (j + 1) κ ∧
            Q.g j κ 1 = Q.st j (Q.par j κ) ∧ ∀ t ∈ Icc (0 : ℝ) 1, δ₀ ≤ (Q.g j κ t).2

/--
the end of the lift of `τ` to the universal cover of `O`, from the point `0` over `a`, is within
`C` of `0`, for all `τ` of a family
-/
def Bdd {ι : Type*} (O : Set ℂ) (a : ℂ) (C : ℝ) (I : Set ι) (τ : ι → ℝ → ℂ) : Prop :=
  ∃ p : ℂ → ℂ,
    Univ O p ∧
      p 0 = a ∧
        ∀ κ ∈ I,
          ∃ τl : ℝ → ℂ,
            Pth (ball 0 1) 0 (τl 1) τl ∧
              (∀ t ∈ Icc (0 : ℝ) 1, p (τl t) = τ κ t) ∧ dd 0 (τl 1) ≤ C

/-- **What B6-B10 deliver for one parameter.** `r` = radius of the collars, `Λ = (1 + 2s) / (1 +
s) ≥ r`, `R` = normalization, `C` = bound for the paths, `δ₀` = the potential above which nothing
happens.

`χ j i` = `R_X / (1 + 2s)`, continued into the bush `X` number `i` of depth `j` (`Chart`). The
hole curve in the piece above is `‖χ‖ = 1`; the outer curve of the piece of `X` is `Λ * ‖χ‖ = 1`;
between them is a ring. -/
structure Side (c : ℂ) (n : ℕ → ℕ) (l : ℕ) (Q : Cmb) (r Λ R C δ₀ : ℝ) where
  /-- the coordinates of the bushes -/
  χ : ℕ → ℕ → ℂ ≃ₜ ℂ
  /-- the radii of the round holes in the last pieces, around the points `pt c κ`, `κ ∈ [1, n
  (l*j+1)]` -/
  ρ : ℕ → ℕ → ℝ
  /-- from far away through the access `κ` to the mark `χ = 1` of its bush -/
  ω : ℕ → ℕ → ℝ → ℂ
  /-- in a piece of depth `j`, for the access `κ` of depth `j + 1`: from the mark of the outer
  curve to the mark of the bush of `κ` -/
  τ : ℕ → ℕ → ℝ → ℂ
  /-- in a last piece of depth `j`: from the mark of the outer curve to the round hole at `pt c κ`
  -/
  σ : ℕ → ℕ → ℝ → ℂ
  /-- from far away through the access `κ` into the petal `κ` to `pt c κ` -/
  E : ℕ → ℕ → ℝ → ℂ
  /-- a loop made of rays: in through the access `κ`, around some petals, out through the access
  `κ'` of the same bush -/
  w : ℕ → ℕ → ℕ → ℝ → ℂ
  -- the coordinates
  qc : ∀ j, ∀ i < n (l * j), QcH (χ j i)
  hol : ∀ j, ∀ i < n (l * j), DifferentiableOn ℂ (χ j i) {z | 1 / r < Λ * ‖χ j i z‖ ∧ ‖χ j i z‖ < r}
  zero : ∀ j, ∀ i < n (l * j), χ j i (pt c (mk (n (l * j)) i)) = 0
  sib : ∀ j, ∀ i < n (l * j), ∀ i' < n (l * j), i ≠ i' → ∀ z, ‖χ j i z‖ < r → r ≤ ‖χ j i' z‖
  nest : ∀ j, ∀ i < n (l * (j + 1)), ∀ z, ‖χ (j + 1) i z‖ < r → Λ * ‖χ j (i % n (l * j)) z‖ ≤ 1 / r
  orb : ∀ j, ∀ κ, 1 ≤ κ → Λ * ‖χ j (κ % n (l * j)) (pt c κ)‖ ≤ 1 / r
  root : ∀ z, ‖χ 0 0 z‖ < r → Gr c z < δ₀
  -- the round holes of the last pieces
  ρ_pos : ∀ j, ∀ κ ∈ Icc 1 (n (l * j + 1)), 0 < ρ j κ
  ρ_sib : ∀ j, ∀ κ ∈ Icc 1 (n (l * j + 1)), ∀ κ' ∈ Icc 1 (n (l * j + 1)), κ ≠ κ' → ∀ z,
      ‖z - pt c κ‖ < r * ρ j κ → r * ρ j κ' ≤ ‖z - pt c κ'‖
  ρ_nest : ∀ j, ∀ κ ∈ Icc 1 (n (l * j + 1)), ∀ z, ‖z - pt c κ‖ < r * ρ j κ → Λ * ‖χ j (κ % n (l *
      j)) z‖ ≤ 1 / r
  -- sizes, relative to the bush
  size : ∀ j, ∀ i < n (l * j), ∃ (x : ℂ) (d : ℝ), 0 < d ∧ (∀ z, Λ * ‖χ j i z‖ < r → ‖z - x‖ < R *
      d) ∧ d / R ≤ diam {z | Λ * ‖χ j i z‖ = 1} ∧
    (∀ i' < n (l * (j + 1)), i' % n (l * j) = i → d / R ≤ diam {z | ‖χ (j + 1) i' z‖ = 1})
        ∧ ∀ κ ∈ Icc 1 (n (l * j + 1)), κ % n (l * j) = i → d / R ≤ ρ j κ
  -- the paths
  ω_pth : ∀ j, ∀ κ ∈ Icc 1 (n (l * j + 1)), Pth ({z | 1 ≤ ‖χ j (κ % n (l * j)) z‖} \ Orb c)
      (far c (Q.st j κ)) ((χ j (κ % n (l * j))).symm 1) (ω j κ)
  τ_pth : ∀ j, ∀ κ ∈ Icc 1 (n (l * (j + 1) + 1)), Pth {z | Λ * ‖χ j (κ % n (l * j))
      z‖ < r ∧ ∀ i < n (l * (j + 1)), i % n (l * j) = κ % n (l * j) → 1 / r < ‖χ (j + 1) i z‖}
    ((χ j (κ % n (l * j))).symm (1 / Λ)) ((χ (j + 1) (κ % n (l * (j + 1)))).symm 1) (τ j κ)
  σ_pth : ∀ j, ∀ κ ∈ Icc 1 (n (l * j + 1)), Pth {z | Λ * ‖χ j (κ % n (l * j)) z‖ < r ∧ ∀ κ' ∈ Icc
      1 (n (l * j + 1)), κ' % n (l * j) = κ % n (l * j) → ρ j κ' / r < ‖z - pt c κ'‖}
    ((χ j (κ % n (l * j))).symm (1 / Λ)) (pt c κ + ρ j κ) (σ j κ)
  -- **the bounds (B8, B10)**
  τ_bdd : ∀ j, ∀ i < n (l * j), Bdd {z | Λ * ‖χ j i z‖ < r ∧ ∀ i' < n (l * (j + 1)),
      i' % n (l * j) = i → 1 / r < ‖χ (j + 1) i' z‖} ((χ j i).symm (1 / Λ)) C {κ | κ ∈ Icc 1 (n (l
      * (j + 1) + 1)) ∧ κ % n (l * j) = i} (τ j)
  σ_bdd : ∀ j, ∀ i < n (l * j), Bdd {z | Λ * ‖χ j i z‖ < r ∧ ∀ κ ∈ Icc 1 (n (l * j + 1)),
      κ % n (l * j) = i → ρ j κ / r < ‖z - pt c κ‖} ((χ j i).symm (1 / Λ)) C {κ | κ ∈ Icc 1 (n (l
      * j + 1)) ∧ κ % n (l * j) = i} (σ j)
  -- the paths `E`
  E_step : ∀ j, ∀ κ, 1 ≤ κ → κ < n (l * j + 1) → ∀ t ∈ Icc (0 : ℝ) 1, E j (κ + 1) t = f c (E j κ t)
  E_pth : ∀ j, ∀ κ ∈ Icc 1 (n (l * j + 1)), ContinuousOn (E j κ) (Icc 0 1) ∧ E j κ 0 =
      far c (Q.st j κ) ∧ E j κ 1 = pt c κ ∧ ∀ t ∈ Ico (0 : ℝ) 1, E j κ t ∉ Pts c (n (l * j + 1))
  -- **the classes (B7)**
  /-- the access `κ` of depth `j + 1` comes through the access `par j κ` of depth `j` -/
  step : ∀ j, ∀ κ ∈ Icc 1 (n (l * (j + 1) + 1)), Lnd (Orb c)ᶜ (ω (j + 1) κ) (cat (fun t => far c
      (Q.g j κ t)) (cat (ω j (Q.par j κ)) (cat (rg Λ (χ j (κ % n (l * j)))) (τ j κ))))
  /-- two accesses of one bush differ by a loop made of rays -/
  loop : ∀ j, ∀ κ ∈ Icc 1 (n (l * j + 1)), ∀ κ' ∈ Icc 1 (n (l * j + 1)), κ % n (l * j) =
      κ' % n (l * j) → Lnd (Orb c)ᶜ (cat (ω j κ) (rev (ω j κ'))) (w j κ κ')
  /-- the marked access and the marked point of a bush; the homotopy avoids the marked points only
  -/
  tail : ∀ j, ∀ i < n (l * j), Lnd ((fun i => pt c (mk (n (l * j)) i)) '' Iio (n (l * j)))ᶜ (cat
      (ω j (mk (n (l * j)) i)) (rad (χ j i))) (E j (mk (n (l * j)) i))
  /-- in the last pieces all accesses are used -/
  last : ∀ j, ∀ κ ∈ Icc 1 (n (l * j + 1)), Lnd (Pts c (n (l * j + 1)))ᶜ (cat (ω j κ)
      (cat (rg Λ (χ j (κ % n (l * j)))) (cat (σ j κ) fun t => pt c κ + (1 - t : ℝ) * ρ j κ)))
      (E j κ)

/--
**The comparison map (rest of B12).** For each depth `J` one qc homeomorphism that is the Böttcher
conjugacy for potential `≥ δ₀`, maps the first points of one critical orbit to those of the other,
and respects the paths `E` and the loops `w` up to depth `J`.
(On rays of the levels up to `l * J + 1` it can be the Böttcher conjugacy itself; then `w` is
mapped to `w'` exactly.)
-/
def Cmp {c c' : ℂ} {n : ℕ → ℕ} {l : ℕ} {Q : Cmb} {r Λ R C δ₀ : ℝ}
    (S : Side c n l Q r Λ R C δ₀) (S' : Side c' n l Q r Λ R C δ₀) : Prop :=
  ∀ J,
    ∃ F : ℂ ≃ₜ ℂ,
      QcH F ∧
        (∀ θ u, δ₀ ≤ u → F (Rb c θ u) = Rb c' θ u) ∧
          (∀ κ ∈ Icc 1 (n (l * J + 1)), F (pt c κ) = pt c' κ) ∧
            ∀ j ≤ J,
              ∀ κ ∈ Icc 1 (n (l * j + 1)),
                Lnd (Pts c' (n (l * j + 1)))ᶜ (F ∘ S.E j κ) (S'.E j κ) ∧
                  ∀ κ' ∈ Icc 1 (n (l * j + 1)),
                    κ % n (l * j) = κ' % n (l * j) →
                      Lnd (Pts c' (n (l * J + 1)))ᶜ (F ∘ S.w j κ κ') (S'.w j κ κ')

/-- **B14 with B13**: this structure for two parameters of `∂M` implies that they are equal
-/
def End : Prop :=
  ∀ (c c' : M) (n : ℕ → ℕ) (l b : ℕ) (Q : Cmb) (r Λ R C δ₀ : ℝ),
    (c : ℂ) ∈ frontier M →
      (c' : ℂ) ∈ frontier M →
        (renPeriods c).Infinite →
          1 < r →
            r ≤ Λ →
              Q.Ok n l b δ₀ →
                ∀ (S : Side c n l Q r Λ R C δ₀) (S' : Side c' n l Q r Λ R C δ₀),
                  Cmp S S' → c' = c

/-- **the target of the packages B6-B10, B12** -/
def Deliver : Prop :=
  ∀ (b : ℕ) (c c' : M),
    (c : ℂ) ∈ frontier M →
      (c' : ℂ) ∈ frontier M →
        Wr.SatFrom 0 c →
          TuningData.FeigType (renPeriods c) b →
            Wr.SameCopies c c' →
              BddW c →
                BddW c' →
                  ∃ (n : ℕ → ℕ) (l : ℕ) (Q : Cmb) (r Λ R C δ₀ : ℝ),
                    1 < r ∧
                      r ≤ Λ ∧
                        Q.Ok n l b δ₀ ∧
                          ∃ (S : Side c n l Q r Λ R C δ₀) (S' : Side c' n l Q r Λ R C δ₀),
                            Cmp S S'

theorem partB'_of (h : End) (hD : Deliver) : PartB' := fun b c c' h1 h2 h3 h4 h5 h6 h7 => by
  obtain ⟨n, l, Q, r, Λ, R, C, δ₀, h8, h9, h10, S, S', h11⟩ := hD b c c' h1 h2 h3 h4 h5 h6 h7
  exact h c c' n l b Q r Λ R C δ₀ h1 h2 (Ck.infinite_of h4) h8 h9 h10 S S' h11

end MLC.Re
