/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Defect

/-! # Regular in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

open Classical in
/-- The uniform factor used to rescale a spectral test ball. -/
def stretch (K : Budget) : ℝ := 1000000 * (1 + slope K + defect K)

open Classical in
theorem stretch_spec (K : Budget) :
    0 < stretch K ∧ 1000 * slope K ≤ stretch K ∧ 1000000 * defect K ≤ stretch K := by
  have a := slope_pos K
  have b : 0 ≤ defect K := sq_nonneg _
  unfold stretch
  constructor
  · positivity
  constructor <;> linarith

open Classical in
/-- Coefficient lengths normalized so that words of cost at most 200
remain in the unit ball of the first power tests. -/
structure Regular (L : Local G) (A : Finset G) (K : Budget) extends Tests L A K where
  /-- The index set for the regular chart coordinates. -/
  I : Type
  /-- The regular chart vector. -/
  v : G → I → ℝ
  /-- The regularized displacement cost. -/
  t : G → ℝ
  nn : ∀ {g}, g ∈ L.power A 12 → 0 ≤ t g
  sym : ∀ {g}, g ∈ L.power A 12 → t (L.inv g) = t g
  lower : ∀ {g}, g ∈ toTests.ball 4 → 1000 * q g ≤ t g
  upper : ∀ {g}, g ∈ L.power A 12 → t g ≤ (stretch K * scale K) * q g
  coord : ∀ {g}, g ∈ L.power A 12 → ∀ i, |v g i| ≤ t g
  sup : ∀ {g c}, 0 ≤ c → (∀ i, |v g i| ≤ c) → t g ≤ c
  error : ∀ {g y z}, g ∈ toTests.ball 4 → y ∈ toTests.ball 4 → L.mul g y z →
    ∀ i, |v z i - v g i - v y i| ≤ t g * t y / 1000000
  normal : ∀ {g y}, g ∈ toTests.ball 4 → y ∈ toTests.ball 4 → t g = 0 →
    q (conjugate L y g) = 0

open Classical in
/-- Construct the regular model by rescaling the displacement costs of a spectral model. -/
def Model.regular [Fintype (Window L A)] (h : L.Covered K A) (M : Model L A K) :
    Regular L A K := by
  have hp := (stretch_spec K).1
  have sl := (stretch_spec K).2.1
  have df := (stretch_spec K).2.2
  refine ⟨M.toTests, Bool × M.Index, fun g i => stretch K * M.vector h g i,
    fun g => stretch K * M.length h g,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun hg => mul_nonneg hp.le (M.length_nn h hg)
  · intro g hg
    rw [M.length_inv h hg]
  · intro g hg
    have a := M.linear_bound h hg
    have b := M.length_nn h (pad h hg.1 (by decide) (by decide))
    linarith only [a, mul_le_mul_of_nonneg_right sl b]
  · intro g hg
    exact (mul_le_mul_of_nonneg_left (M.length_bound h hg) hp.le).trans_eq (by ring)
  · intro g hg i
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (M.coord_le h hg i) hp.le
  · intro g c hc bd
    rw [mul_comm, ← le_div_iff₀ hp]
    apply M.length_le h (by positivity)
    intro i
    rw [le_div_iff₀ hp, mul_comm, ← abs_of_pos hp, ← abs_mul]
    exact bd i
  · intro g y z hg hy m i
    have a := M.length_nn h (pad h hg.1 (by decide) (by decide))
    have b := M.length_nn h (pad h hy.1 (by decide) (by decide))
    rw [← mul_sub, ← mul_sub, abs_mul, abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_left (M.vector_defect h hg hy m i) hp.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_right df
      (show 0 ≤ stretch K * M.length h g * M.length h y by positivity)]
  · intro g y hg hy z
    have eq := (mul_eq_zero.mp z).resolve_left hp.ne'
    have a := M.conjugate_bound h hg hy
    rw [eq, mul_zero] at a
    exact le_antisymm a (M.nonneg _)

open Classical in
theorem regular_exists (hK : 1 ≤ K.base) (h : L.Covered K A) : Nonempty (Regular L A K) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  obtain ⟨M⟩ := model_exists hK h
  exact ⟨M.regular h⟩

namespace Regular
variable (h : L.Covered K A) (R : Regular L A K)

open Classical in
/-- The elements of the unit test ball whose regular cost is at most `a`. -/
def inner (a : ℝ) : Set G := {g | g ∈ R.toTests.ball 1 ∧ R.t g ≤ a}

open Classical in
theorem mono {a b : ℝ} (le : a ≤ b) : R.inner a ⊆ R.inner b :=
  fun _ e => ⟨e.1, e.2.trans le⟩

include h

open Classical in
theorem near {x : G} {a : ℝ} (hx : x ∈ R.inner a) : x ∈ L.power A 12 :=
  pad h hx.1.1 (by decide) (by decide)

open Classical in
theorem zero_t : R.t L.e = 0 := by
  have u := identity_mem h 12 (by decide) (by decide)
  exact le_antisymm ((R.upper u).trans_eq (by rw [R.zero, mul_zero])) (R.nn u)

open Classical in
theorem zero_v (i : R.I) : R.v L.e i = 0 := by
  have a := R.coord (identity_mem h 12 (by decide) (by decide)) i
  rw [R.zero_t h] at a
  exact abs_nonpos_iff.mp a

open Classical in
theorem unit {a : ℝ} (ha : 0 ≤ a) : L.e ∈ R.inner a :=
  ⟨R.toTests.unit h zero_le_one, (R.zero_t h).le.trans ha⟩

open Classical in
theorem inverse {a : ℝ} {x : G} (hx : x ∈ R.inner a) : L.inv x ∈ R.inner a :=
  ⟨R.toTests.inverse h hx.1, (R.sym (R.near h hx)).le.trans hx.2⟩

open Classical in
theorem symm {a : ℝ} (ha : 0 ≤ a) : L.Symmetric (R.inner a) :=
  ⟨R.unit h ha, fun _ e => R.inverse h e⟩

open Classical in
theorem length_mul {x y z : G} (hx : x ∈ R.toTests.ball 4) (hy : y ∈ R.toTests.ball 4)
    (m : L.mul x y z) :
    R.t z ≤ R.t x + R.t y + R.t x * R.t y / 1000000 := by
  have a := pad h hx.1 (n := 12) (by decide) (by decide)
  have b := pad h hy.1 (n := 12) (by decide) (by decide)
  have ng := R.nn a
  have ny := R.nn b
  apply R.sup (by positivity)
  intro i
  obtain ⟨p, q⟩ := abs_le.mp (R.error hx hy m i)
  obtain ⟨e, f⟩ := abs_le.mp (R.coord a i)
  obtain ⟨u, v⟩ := abs_le.mp (R.coord b i)
  exact abs_le.mpr ⟨by linarith only [p, e, u], by linarith only [q, f, v]⟩

open Classical in
omit h in
theorem four {x : G} {a : ℝ} (hx : x ∈ R.inner a) : x ∈ R.toTests.ball 4 :=
  R.toTests.ball_mono (by norm_num : (1 : ℝ) ≤ 4) hx.1

open Classical in
theorem combine {x y z : G} {a b c : ℝ} (hx : x ∈ R.inner a) (hy : y ∈ R.inner b)
    (m : L.mul x y z) (le : a + b + a * b / 1000000 ≤ c) (small : c ≤ 1000) :
    z ∈ R.inner c := by
  have p := R.toTests.binary h hx.1 hy.1 (by norm_num)
  rw [L.total_eq m] at p
  have q := R.toTests.ball_mono (by norm_num : (1 : ℝ) + 1 ≤ 4) p
  have nx := R.nn (R.near h hx)
  have ny := R.nn (R.near h hy)
  have ax := hx.2
  have ay := hy.2
  have na := nx.trans ax
  have t := (R.length_mul h (R.four hx) (R.four hy) m).trans
    (le_trans (by gcongr : R.t x + R.t y + R.t x * R.t y / 1000000 ≤ a + b + a * b / 1000000) le)
  exact ⟨⟨p.1, by linarith only [R.lower q, t, small]⟩, t⟩

end Regular
end BGT.Local.Paths
