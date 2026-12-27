/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WxC
public import LeanPool.MandelbrotLocalConnectivity.WxF
public import LeanPool.MandelbrotLocalConnectivity.WxG

/-!
# Waves: the statements on the first part of a good leaf

`notes-review/WaveBd-blueprint.md`, sections D and E: the statements that the packages D4, E2, E4,
E5, E6 prove and that F2 (`MLC/WzC.lean`) puts together. Definitions only.
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

noncomputable section
namespace MLC.Wv
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Surf MLC.Delay MLC.FinOrb MLC.Rg
  MLC.PBw MLC.Fl MLC.Wd
open MLC.Btt (Rb)
open MLC.HC MLC.StarRot

section stage
variable (b : ℕ) (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ) (J l p : ℕ) [NeZero p]
  (U : ℕ → Set ℂ) (C L : ℕ → ZMod p → Set ℂ) (Y : ℕ → Set ℂ) (pr fs is : ℕ → ℂ → ℂ)

/--
D4 = Corollary 6 with the transfer: the arcs over a side `X` of an obstacle in `D ∖ T*`, `T* = K'
∩ f^{-M}(T)`, in the strip of `D ∖ T*` (one turn = 1)
-/
def OverW : Prop :=
  Lvs b c n t t' ρ y →
    Stage c n J l p U C L Y pr fs is →
      ∀ y' K,
        Nst c (l + 3) n t t' y y' K →
          ∀ a s h₃ P₃ D K' r E,
            Bsh c (n (l - 1)) (n l) a ⊆ Yk (f c)^[n (J - 1)] (Base c n J) 0 0 →
              Snd c n l a (s * n l) (U (s * p)) (Y (s * p)) (pr (s * p)) h₃ P₃ D K' r E →
                ∀ k M i₀ T,
                  IsT c n t t' y y' l a k M i₀ T →
                    ∀ h Q,
                      AC (K' ∩ (fun z => pr (s * p) (r z)) ⁻¹' ((f c)^[s * n l] ⁻¹' T))
                          (D \
                            (K' ∩ (fun z => pr (s * p) (r z)) ⁻¹' ((f c)^[s * n l] ⁻¹' T)))
                          Q h →
                        ∀ (X : ℝ × ℝ) i d,
                          i < n k →
                            i % M = i₀ % M →
                              Onto (s * n l) X (sd (n k) (t k) (t' k) i d) →
                                ∀ u v,
                                  Rm c (fun z => pr (s * p) (r z)) Q h X.2 u →
                                    Rm c (fun z => pr (s * p) (r z)) Q h X.1 v →
                                      u < v →
                                        v < u + 1 →
                                          ∀ w,
                                            Wat c n (l - 1) w →
                                              pw
                                                  {g |
                                                    In g (S h) ∧
                                                      ∃ x y : ℝ,
                                                        x ≤ u ∧
                                                          v ≤ y ∧
                                                            y ≤ x + 1 ∧
                                                              Tendsto g.γ (𝓝[>] g.a)
                                                                  (𝓝 (x : ℂ)) ∧
                                                                Tendsto g.γ (𝓝[<] g.b)
                                                                  (𝓝 (y : ℂ))} ≤
                                                ENNReal.ofReal
                                                  (2 ^ (2 * (n k / n (l - 1)) + 1) * w +
                                                        24 * (2 * (n k / n (l - 1)) : ℕ) +
                                                      52 +
                                                    6 * (s * n l / n (l - 1) : ℕ))

end stage

section posi
variable {p : ℕ} [NeZero p] (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (x : ℕ → ℂ) (l i : ℕ)
  {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} (a : Arc P h)

/--
**the mark 0**: `a₀` is the end in the strip of the lift of the ray `e1` at `f^i (x 1)`, and the
class `a` has a curve from `a₀` that is on the rays `e1`, `e2` or on their other side: it does not
meet the open sector `Gs` between them, which is the
sector of the flower. (Without the sector the start is arbitrary: a curve can slide along the
flower.) `j = 1`: time 0, `Q = P e`. `j = s + 1`: time `s`, `Q = Pt`, the rays at `x (s+1)`. See
`notes-review/GapEx.md`, section 1.
-/
def Gap (r Q : ℂ → ℂ) (j : ℕ) (a₀ : ℝ) : Prop :=
  Rm c r Q (h a.e) (e1 l n t t' i j) a₀ ∧
    ∃ g,
      Thr a g 0 1 ∧
        (∀ y ∈ Ioo (0 : ℝ) 1, r (Q (g y)) ∉ Gs c l n t t' x i j) ∧
          Tendsto g (𝓝[>] 0) (𝓝 (a₀ : ℂ))
end posi

section stage2
variable (b : ℕ) (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y y' : ℕ → ℂ) (K : ℕ → Set ℂ)
  (x : ℕ → ℂ) (J l p : ℕ) [NeZero p] (U : ℕ → Set ℂ) (C L : ℕ → ZMod p → Set ℂ)
  (Y : ℕ → Set ℂ) (pr fs is : ℕ → ℂ → ℂ) (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ) (a : Arc P h)
  (W δ : ℝ) (Φ : ℂ → ℂ) (X : Set ℝ) (i : ℕ)

/-- E2: one mark serves for all times (the periodic lift is normalized by `Lifted.near`) -/
def GapEx : Prop :=
  Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i →
    ∃ a₀,
      Gap c n t t' x l i a (pr 0) (P a.e) 1 a₀ ∧
        ∀ s ≥ 1,
          ∀ Pt,
            Lifted U C L fs (s * p) a Pt → Gap c n t t' x l i a (pr (s * p)) Pt (s + 1) a₀

/--
E4 = (6.2), (6.3), the end point in Case 1 (`s = s₀`): it is not before the place `2q + 2`. The
limit is used because `g.γ u` has no meaning for `u = g.a`
-/
def EndPos : Prop :=
  Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i →
    ∀ Pt,
      Lifted U C L fs (s0 (n (l + 1) / n l) * p) a Pt →
        ∀ a₀,
          Gap c n t t' x l i a (pr (s0 (n (l + 1) / n l) * p)) Pt (s0 (n (l + 1) / n l) + 1)
              a₀ →
            ∀ (g : Cv) (u v : ℝ) (k : ℝ → ℂ),
              g.a ≤ u →
                u < v →
                  v ≤ g.b →
                    ContinuousOn k (Ioo u v) →
                      MapsTo k (Ioo u v) (S (h a.e)) →
                        (∀ y ∈ Ioo u v, g.γ y = Pt (k y)) →
                          ∀ ξ ∈ Icc (a₀ - 6) (a₀ + 6),
                            Tendsto k (𝓝[>] u) (𝓝 (ξ : ℂ)) →
                              ∀ z,
                                Tendsto g.γ (𝓝[>] u) (𝓝 z) →
                                  pr (s0 (n (l + 1) / n l) * p) z ∉
                                    Gs c l n t t' x i (2 * (n (l + 1) / n l) + 2)

/-- `T*` in the second cover -/
def Ts (s : ℕ) (_D K' : Set ℂ) (r : ℂ → ℂ) (T : Set ℂ) : Set ℂ :=
  K' ∩ (fun z => pr (s * p) (r z)) ⁻¹' ((f c)^[s * n l] ⁻¹' T)

/--
`κ` is an arc over the side `X`, in `U m`, in one of the two directions (the two sides `ε` of an
obstacle are passed in opposite directions)
-/
def Ar (s : ℕ) (r Q : ℂ → ℂ) (h' : ℝ) (X : ℝ × ℝ) (κ : Cv) : Prop :=
  ∃ u v,
    Rm c (fun z => pr (s * p) (r z)) Q h' X.2 u ∧
      Rm c (fun z => pr (s * p) (r z)) Q h' X.1 v ∧
        u < v ∧
          v < u + 1 ∧
            ∃ g,
              In g (S h') ∧
                (∃ x y : ℝ,
                    x ≤ u ∧
                      v ≤ y ∧
                        y ≤ x + 1 ∧
                          Tendsto g.γ (𝓝[>] g.a) (𝓝 (x : ℂ)) ∧
                            Tendsto g.γ (𝓝[<] g.b) (𝓝 (y : ℂ))) ∧
                  (Img (fun z => r (Q z)) g κ ∨ Img (fun z => r (Q z)) g (rev κ))

/--
E5: **the first part `α` of a good leaf, Case 1**: it leaves the second cover, or has an arc over
one of the sides `X₂ j ε` (fat, `j = q-1, q+1, 2q-1, 2q+1`), `X₃ j ε` (thin, `j = q, 2q`), or a
nontrivial curve
between the islands of level `l + 1`. The class of the thin tree is that of the petal in `P_q` at
the time `s₀` (it needs `q ∣ s₀`).
-/
def Case1 : Prop :=
  Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i →
    ∀ s q,
      q = n (l + 1) / n l →
        s = s0 q →
          ∀ h₃ P₃ D K' r E,
            Snd c n l (i + 1) (s * n l) (U (s * p)) (Y (s * p)) (pr (s * p)) h₃ P₃ D K' r
                E →
              ∀ T₂ T₃,
                T₂ =
                    Tre c (n (l + 1)) (t (l + 1)) (t' (l + 1)) (y (l + 1)) (y' (l + 1))
                      (n (l - 1)) i (Bsh c (n (l - 1)) (n l) (i + 1)) →
                  T₃ =
                      Tre c (n (l + 2)) (t (l + 2)) (t' (l + 2)) (y (l + 2)) (y' (l + 2))
                        (n (l + 1)) (i + (q - 1) * n l) (Bsh c (n (l - 1)) (n l) (i + 1)) →
                    ∀ h₄ Q₄ h₅ Q₅,
                      AC (Ts c n l p pr s D K' r T₂) (D \ Ts c n l p pr s D K' r T₂) Q₄ h₄ →
                        AC (Ts c n l p pr s D K' r T₃) (D \ Ts c n l p pr s D K' r T₃) Q₅
                            h₅ →
                          ∀ X₂ X₃ : ℕ → Bool → ℝ × ℝ,
                            (∀ k XX T,
                                (k = l + 1 ∧ XX = X₂ ∧ T = T₂) ∨
                                    (k = l + 2 ∧ XX = X₃ ∧ T = T₃) →
                                  ∀ j < s,
                                    ∀ ε,
                                      (k = l + 2 → q ∣ j) →
                                        (if ε then
                                            2 ^ i * hh (t' l) (n l * (j + 1)) (t k) ≤
                                                (XX j ε).1 ∧
                                              (XX j ε).2 ≤
                                                2 ^ i * hh (t' l) (n l * (j + 1)) (t' k)
                                          else
                                            2 ^ i * hh (t l) (n l * (j + 1)) (t k) ≤
                                                (XX j ε).1 ∧
                                              (XX j ε).2 ≤
                                                2 ^ i * hh (t l) (n l * (j + 1)) (t' k)) ∧
                                          (∃ e < n k,
                                              ∃ d,
                                                Onto (s * n l) (XX j ε)
                                                  (sd (n k) (t k) (t' k) e d)) ∧
                                            Side c ((f c)^[i] '' Ob c l n t t' K x k j)
                                              ((f c)^[s * n l] ⁻¹' T) (XX j ε).1
                                              (XX j ε).2) →
                              ∀ Pt,
                                Lifted U C L fs (s * p) a Pt →
                                  ∀ x' ∈ X,
                                    ∀ c₁,
                                      Leaf (fun w => P a.e (Φ w)) x' c₁ →
                                        ∀ g u v,
                                          g.len (fun _ => 1) ≠ ⊤ →
                                            Good U C fs is (s * p) a Pt c₁ g u v →
                                              (∃ z,
                                                  Tendsto g.γ (𝓝[>] u) (𝓝 z) ∧
                                                    pr (s * p) z ∉
                                                      Gs c l n t t' x i (2 * q + 2)) →
                                                ∃ κ : Cv,
                                                  Part κ g ∧
                                                    κ.b ≤ u ∧
                                                      ((∃ κ',
                                                          Img r κ' κ ∧ Nontriv E h₃ κ') ∨
                                                        (∃
                                                            j ∈
                                                              ({q - 1, q + 1, 2 * q - 1,
                                                                  2 * q + 1} :
                                                                Set ℕ),
                                                            ∃ ε,
                                                              Ar c p pr s r Q₄ h₄ (X₂ j ε)
                                                                κ) ∨
                                                          (∃ j ∈ ({q, 2 * q} : Set ℕ),
                                                              ∃ ε,
                                                                Ar c p pr s r Q₅ h₅ (X₃ j ε)
                                                                  κ) ∨
                                                            ∃
                                                              z ∈
                                                                (f c)^[i] ''
                                                                  Ob c l n t t' K x (l + 2)
                                                                    q,
                                                              ∀ h₆ Q₆,
                                                                Height.AnnularCover
                                                                    (U (s * p))
                                                                    (Y (s * p) ∩
                                                                      pr (s * p) ⁻¹'
                                                                        ((f c)^[s * n l] ⁻¹'
                                                                          Lit c
                                                                            (n (l + 2))))
                                                                    (Y (s * p) ∩
                                                                      pr (s * p) ⁻¹'
                                                                        connectedComponentIn
                                                                          ((f
                                                                                c)^[s *
                                                                                n l] ⁻¹'
                                                                            Lit c
                                                                              (n (l + 2)))
                                                                          z)
                                                                    h₆ Q₆ →
                                                                  ∃ κ' : Cv,
                                                                    Nontriv Q₆ h₆ κ' ∧
                                                                      (κ' = κ ∨
                                                                        (∀ y ∈ Ioo κ.a κ.b,
                                                                            κ'.γ
                                                                                (κ.a + κ.b -
                                                                                  y) =
                                                                              κ.γ y) ∧
                                                                          κ'.a = κ.a ∧
                                                                            κ'.b = κ.b))

/--
E6: **Case 2**, `s = 1`: all leaves start at least 5 turns away from the mark 0, on one side. Then
`α` leaves the second cover, or has an arc over the side `X₂` of the petal `f^i (P_0)`, which is
in the flower itself.
-/
def Case2 : Prop :=
  Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i →
    ∀ h₃ P₃ D K' r E,
      Snd c n l (i + 1) (1 * n l) (U (1 * p)) (Y (1 * p)) (pr (1 * p)) h₃ P₃ D K' r E →
        ∀ T₂,
          T₂ =
              Tre c (n (l + 1)) (t (l + 1)) (t' (l + 1)) (y (l + 1)) (y' (l + 1))
                (n (l - 1)) i (Bsh c (n (l - 1)) (n l) (i + 1)) →
            ∀ h₄ Q₄,
              AC (Ts c n l p pr 1 D K' r T₂) (D \ Ts c n l p pr 1 D K' r T₂) Q₄ h₄ →
                ∀ X₂ : ℝ × ℝ,
                  2 ^ i * hh (t l) (n l) (t (l + 1)) ≤ X₂.1 →
                    X₂.2 ≤ 2 ^ i * hh (t l) (n l) (t' (l + 1)) →
                      (∃ e < n (l + 1),
                          ∃ d,
                            Onto (1 * n l) X₂
                              (sd (n (l + 1)) (t (l + 1)) (t' (l + 1)) e d)) →
                        Side c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0)
                            ((f c)^[1 * n l] ⁻¹' T₂) X₂.1 X₂.2 →
                          ∀ Pt,
                            Lifted U C L fs (1 * p) a Pt →
                              ∀ a₀,
                                Gap c n t t' x l i a (pr 0) (P a.e) 1 a₀ →
                                  Gap c n t t' x l i a (pr (1 * p)) Pt 2 a₀ →
                                    ∀ x' ∈ X,
                                      ∀ c₁,
                                        Leaf (fun w => P a.e (Φ w)) x' c₁ →
                                          ∀ g u v,
                                            g.len (fun _ => 1) ≠ ⊤ →
                                              Good U C fs is (1 * p) a Pt c₁ g u v →
                                                ∀ ξ₀ ξ : ℝ,
                                                  Tendsto (fun y : ℝ => Φ (x' + y * I))
                                                      (𝓝[>] 0) (𝓝 (ξ₀ : ℂ)) →
                                                    (∃ k : ℝ → ℂ,
                                                        ContinuousOn k (Ioo u v) ∧
                                                          MapsTo k (Ioo u v) (S (h a.e)) ∧
                                                            (∀ y ∈ Ioo u v,
                                                                g.γ y = Pt (k y)) ∧
                                                              Tendsto
                                                                  (fun y => (a.T (k y)).im)
                                                                  (𝓝[<] v) (𝓝 0) ∧
                                                                Tendsto k (𝓝[>] u)
                                                                  (𝓝 (ξ : ℂ))) →
                                                      |ξ - ξ₀| ≤ 1 →
                                                        (a₀ + 5 ≤ ξ₀ ∧ a₀ + 5 ≤ ξ ∨
                                                            ξ₀ ≤ a₀ - 5 ∧ ξ ≤ a₀ - 5) →
                                                          ∃ κ : Cv,
                                                            Part κ g ∧
                                                              κ.b ≤ u ∧
                                                                ((∃ κ',
                                                                    Img r κ' κ ∧
                                                                      Nontriv E h₃ κ') ∨
                                                                  Ar c p pr 1 r Q₄ h₄ X₂ κ)
end stage2

end MLC.Wv
