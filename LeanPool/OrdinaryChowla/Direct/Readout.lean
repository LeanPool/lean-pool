/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Track

/-! # Transporting a lift comparison to products of tracks

Only comparison of the observations is used. Parameterizations of
the two trajectory groups may differ and no coordinates need be
selected in the quotient.
-/

@[expose] public section
noncomputable section
open Real (exp exp_add exp_pos exp_le_exp)
open Finset
open scoped BigOperators

namespace Chowla.Direct

open Minimax (Track)
open LocalLift

/-- Every trajectory on one side reads as a trajectory on the other
side, and conversely. -/
structure Readout (D A : Track) (p : ℝ) where
  /-- Map reading the target point from a point on the source track. -/
  view : D.X → A.X
  lip : ∀ x y, A.d (view x) (view y) ≤ exp p * D.d x y
  lift : ∀ a : A.G, ∃ g : D.G, ∀ n, view (D.read g n) = A.read a n
  down : ∀ g : D.G, ∃ a : A.G, ∀ n, view (D.read g n) = A.read a n

namespace Readout

variable {D E A : Track} {p r : ℝ}

/-- Retain a readout while increasing its Lipschitz budget. -/
def mono (R : Readout D A p) (h : p ≤ r) : Readout D A r :=
  { R with lip := fun x y =>
    (R.lip x y).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) (D.nonneg _ _)) }

/-- Composite readout with the sum of the two logarithmic Lipschitz bounds. -/
def comp (R : Readout D A p) (S : Readout E D r) : Readout E A (p + r) where
  view := R.view ∘ S.view
  lip x y := by
    rw [exp_add, mul_assoc]
    exact (R.lip _ _).trans (mul_le_mul_of_nonneg_left (S.lip _ _) (exp_pos _).le)
  lift a := by
    obtain ⟨g, hg⟩ := R.lift a
    obtain ⟨j, hj⟩ := S.lift g
    exact ⟨j, fun n => (congrArg _ (hj n)).trans (hg n)⟩
  down j := by
    obtain ⟨g, hg⟩ := S.down j
    obtain ⟨a, ha⟩ := R.down g
    exact ⟨a, fun n => (congrArg _ (hg n)).trans (ha n)⟩

end Readout

/-- The readout for a genuine two-factor product, with the first
projection marked. It supplies exactly the two directions needed to
compare the fibers. -/
structure ProductReadout (J D E : Track) (π : J.G →* D.G) (p : ℝ) where
  /-- Map reading both factor coordinates from a joint point. -/
  view : J.X → D.X × E.X
  lip : ∀ x y, (D.product E).d (view x) (view y) ≤ exp p * J.d x y
  lift : ∀ g h, ∃ j, π j = g ∧ ∀ n, view (J.read j n) = (D.read g n, E.read h n)
  down : ∀ j, ∃ h, ∀ n, view (J.read j n) = (D.read (π j) n, E.read h n)

/-- Orbit of the target group on the joint track through the homomorphism `π`. -/
def trackOrbit (J D : Track) (π : J.G →* D.G) : Orbit D.G J.G J.X where
  π := π
  read := J.read
  d := J.d
  nonneg := J.nonneg

namespace ProductReadout

variable {J D E A B : Track} {π : J.G →* D.G} {p r : ℝ}

theorem surjective (V : ProductReadout J D E π p) : Function.Surjective π := by
  intro g
  obtain ⟨j, hj, _⟩ := V.lift g 1
  exact ⟨j, hj⟩

/-- Apply a separate readout to each component of a product readout. -/
def observe (V : ProductReadout J D E π p) (R : Readout D A r) (S : Readout E B r)
    (x : J.X) : A.X × B.X :=
  (R.view (V.view x).1, S.view (V.view x).2)

theorem observe_lip (V : ProductReadout J D E π p) (R : Readout D A r) (S : Readout E B r)
    (x y : J.X) :
    (A.product B).d (V.observe R S x) (V.observe R S y) ≤ exp (r + p) * J.d x y := by
  rw [exp_add, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (V.lip x y) (exp_pos r).le)
  exact max_le ((R.lip _ _).trans (mul_le_mul_of_nonneg_left
      (le_max_left _ _) (exp_pos r).le))
    ((S.lip _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (exp_pos r).le))

/-- The enlarged comparison must hold only over the image of the
projection. A global lift supplies that membership automatically. -/
theorem transfer (V : ProductReadout J D E π p) (R : Readout D A r) (S : Readout E B r)
    {N Q K : ℕ} {P : Finset ℕ} {ε δ : ℝ}
    (hK : Q * (⌈exp (r + p)⌉₊ + 1) ≤ K)
    (h : ∀ g ∈ π.range, ((trackOrbit J D π).problem D.L g N K).Holds P N ε δ)
    (a : A.G) : ((A.product B).problem A.L a N Q).Holds P N ε δ := by
  obtain ⟨g, hg⟩ := R.lift a
  obtain ⟨j, hj⟩ := V.surjective g
  obtain ⟨X, hX, hgood⟩ := h g ⟨j, hj⟩
  refine ⟨X, hX, ?_⟩
  rintro ℓ b hb F hF - ⟨⟨a', b'⟩, ha', rfl⟩ U hU
  change a' = A.L ℓ.val b a at ha'
  subst a'
  obtain ⟨y, hy⟩ := S.lift b'
  obtain ⟨j', hπj, hj'⟩ := V.lift (D.L ℓ.val b g) y
  let φ := V.observe R S
  have hd : Distortion N 1 ⌈exp (r + p)⌉₊ (A.product B).d J.d (fun _ => φ) := by
    intro n _ m _ _ x y
    exact (V.observe_lip R S x y).trans
      (mul_le_mul (Nat.le_ceil _) (le_add_of_nonneg_left (abs_nonneg _))
        (J.nonneg _ _) (Nat.cast_nonneg _))
  have hQ : Q * 1 ≤ K := (Nat.mul_le_mul_left Q (Nat.le_add_left _ _)).trans hK
  have hF' := pullback hF (fun _ => φ) (by decide : 0 < 1) J.nonneg hd hQ hK
  have hh : ∀ i, φ (J.read j' i) = (A.read (A.L ℓ.val b a) i, B.read b' i) := by
    intro i
    change (R.view (V.view _).1, S.view (V.view _).2) = _
    rw [hj']
    simp only [D.sample, A.sample, hg, hy]
  have he : ∀ t ∈ ((trackOrbit J D π).problem D.L g N K).globalLifts,
      (𝔼 n ∈ range N, (F n (φ (t n))).re) ≤ U := by
    rintro _ ⟨z, hz, rfl⟩
    change π z = g at hz
    obtain ⟨w, hw⟩ := V.down z
    obtain ⟨l, hl⟩ := S.down w
    refine le_trans (le_of_eq ?_) (hU _ ⟨(a, l), rfl, rfl⟩)
    refine expect_congr rfl (fun i _ => ?_)
    change (F i (φ (J.read z i))).re = (F i (A.read a i, B.read l i)).re
    unfold φ observe
    rw [hw, hz]
    simp only [hg, hl]
  refine le_trans (le_of_eq ?_)
    (hgood ℓ b hb _ hF' _ ⟨j', hπj, rfl⟩ U he)
  apply expect_congr rfl
  intro i _
  change _ = (F _ (φ (J.read j' i))).re
  rw [hh]
  rfl

end ProductReadout
end Chowla.Direct
