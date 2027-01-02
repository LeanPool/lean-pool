/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Search.Rent
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Search.Payoff
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Search.Decode
import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Money
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Canonical

/-! Fixed-stage parameters for the search. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Real
open scoped BigOperators

variable {g : ℕ}

/-- Parameters of one search stage: atlas, map, targets, input data and window bounds `a ≤ t ≤ b`.
-/
structure Stage (L R : Type 1) [RankLat L] [RankLat R] (n k : ℕ) (j : Scale g) where
  /-- The underlying atlas. -/
  A : Atlas g n L
  /-- The map from left flags to right flags. -/
  G : F L → F R
  /-- The threshold parameter. -/
  z : ℝ
  /-- The price. -/
  price : ℝ
  /-- The element of the right lattice. -/
  P : R
  /-- The target family. -/
  f : Target g n L
  /-- The input data linking atlas, map and targets. -/
  input : Input j A G z price P f
  /-- The first flag. -/
  f₁ : F L
  /-- The second flag. -/
  f₂ : F L
  /-- The lower bound of the range. -/
  a : ℝ
  /-- The splitting point of the range. -/
  t : ℝ
  /-- The upper bound of the range. -/
  b : ℝ
  at_le : a ≤ t
  tb : t ≤ b
  cap₁ : InCap a b f₁
  cap₂ : InCap a b f₂
  env : EnvJ n k j
  z_le : |z| ≤ log k
  lo : -log k ≤ a
  hi : b ≤ log k

/-- Labels together with a bin and an offset. -/
abbrev All (g n : ℕ) := Labs g n × Fin n × Fin (grids g n)

namespace Stage

variable {L R : Type 1} [RankLat L] [RankLat R] {n k : ℕ} {j : Scale g}
  (S : Stage L R n k j)

/-- A chosen Gaussian tape of size `sizeExp g n` for the input. -/
def tape : Tape L R (Factor g n) := (S.input.gauss.tapes (sizeExp g n)).choose

/-- The target flag at labels, bin and offset `d`. -/
def target (d : All g n) : F L := S.f d.1 d.2.1 d.2.2

/-- The constant key family equal to the target of `d`. -/
def aim (d : All g n) : Keys L (Factor g n) := fun _ => S.target d

/-- The saving functional for the join of `f₁` and `f₂` with parameter `b`. -/
def rent : L → ℝ := saving (S.f₁ ⊔ S.f₂) S.b

/-- The weight `weight n j price` of the stage. -/
def W : ℝ := weight n j S.price

/-- The integrated gap between `P` and the images of `f₁` and `f₂` over the range. -/
def value : ℝ := integrated S.G (lam n j) S.P S.f₁ S.f₂ S.a S.t S.b

/-- The increment of the rent over the full step. -/
def root : ℝ := Step.full.diff S.rent

include S

lemma diag (f : F L) : S.tape.lift (fun _ => f) = S.G f :=
  (S.input.gauss.tapes _).choose_spec _

lemma pos : 0 < n := S.env.pos

lemma grid_pos : 0 < grids g n := grids_pos g S.pos

lemma one : total L = 1 := S.input.gauss.one

lemma ab : S.a ≤ S.b := S.at_le.trans S.tb

lemma cap : InCap S.a S.b (S.f₁ ⊔ S.f₂) := S.cap₁.sup S.cap₂

lemma pays : Rent S.rent (S.b - S.a) :=
  saving_rent S.ab S.cap

lemma width : S.b - S.a ≤ 2 * log k := by
  linarith only [S.hi, S.lo]

lemma root_nonneg : 0 ≤ S.root := S.pays.diff_nonneg Step.full_valid

lemma root_le : S.root ≤ S.b - S.a := by
  apply (S.pays.cap Step.full_valid).trans
  rw [Step.full_rank, S.one, mul_one]

lemma root_eq : S.root = S.b - len (S.f₁ ⊔ S.f₂) := full_saving S.one _ _

lemma price_nonneg : 0 ≤ S.price :=
  le_trans (by positivity) S.input.lower

lemma price_le : S.price ≤ S.W := by
  unfold W weight
  apply le_trans (le_mul_of_one_le_left S.price_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast (S.pos :
    1 ≤ n)))
  apply le_mul_of_one_le_right (mul_nonneg (by positivity) S.price_nonneg)
  exact Finset.one_le_prod₀ (fun i _ => by money only [S.env.K_lo i, S.env.T_huge])

lemma W_nonneg : 0 ≤ S.W := S.price_nonneg.trans S.price_le

lemma intent :
    Intent S.tape.lift S.P S.aim (high n j S.z) (T g n / sd n j)
      (sd n j) (mass n j) (lam n j) where
  one := S.input.gauss.two
  sub d := by unfold aim; rw [S.diag]; exact S.input.high_le _ _ _
  sigma d := by
    unfold aim; rw [S.diag, S.input.gauss.map_size]
    exact S.input.norm _ _ _
  nonneg := div_nonneg (T_pos ..).le (sd_pos S.pos _).le
  scale := by rw [lam]; ring
  pos := lam_pos S.pos j

lemma var {f : F L} (cap : InCap S.a S.b f) :
    size (S.tape.lift (fun _ => f)) ^ 2 ≤ log k ^ 2 := by
  rw [S.diag, S.input.gauss.map_size]
  have p := pair_mono_diff ((anchor_mono S.lo).trans cap.1) (cap.2.trans (anchor_mono S.hi))
  have one : rate (F L) = 1 := by rw [← total_obj]; exact S.one
  rw [pair_self, pair_anchor_left, pair_anchor, pair_anchor_left, len_anchor, one] at p
  linarith

lemma all_bound :
    (Fintype.card (All g n) : ℝ) ≤ Real.exp (T g n ^ (0.2 : ℝ)) := by
  have count : (Fintype.card (Labs g n) : ℝ) ≤ (T g n ^ 3) ^ (g + 1) := by
    unfold Labs Lab
    rw [Fintype.card_pi, Nat.cast_prod]
    simp only [Fintype.card_fin]
    simpa [OAI.NumberTheory.BSD.RADCOM.Find.Axis] using
      (Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun i (_ : i ∈ Finset.univ) => S.env.cnt_hi i))
  unfold All
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  money only [count, S.env.bank, S.env.grids_hi]

lemma exception_cost :
    (S.b - S.a) *
      (err (high n j S.z) (T g n / sd n j) (sd n j) (lam n j) (log k ^ 2) (η k) *
        Fintype.card (All g n)) ≤ η k * S.W := by
  have expid :
      ((T g n / sd n j) ^ 2 * sd n j ^ 2 + log k ^ 2) / 2 -
        T g n / sd n j * high n j S.z - lam n j * η k =
      -(T g n ^ 2) / 2 + (log k ^ 2 / 2 - S.z - lam n j * η k) := by
    rw [high, tz]
    have := sd_pos S.pos j
    have := T_pos g n
    field_simp
    ring
  rw [err, expid, exp_add]
  have saving : exp (log k ^ 2 / 2 - S.z - lam n j * η k) * Fintype.card (All g n) ≤
      T g n ^ (-4 : ℝ) := by
    money only [S.z_le, S.env.lam_lo, S.env.rich, S.all_bound]
  rw [mul_assoc (exp _) (exp _)]
  refine (mul_le_mul S.width (mul_le_mul_of_nonneg_left saving (exp_pos _).le)
    (by positivity) (by money only [S.env.big])).trans ?_
  money only [S.env.rich, S.input.lower.trans S.price_le]

end Stage
end OAI.NumberTheory.BSD.RADCOM.Find.Search
