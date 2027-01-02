/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Detect.Readout
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Transfer
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.EnergySpec
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Returns
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.Jet

/-!
# Optics at a fixed width

Design of the lens and its numerical parameters, and interpolation task.

`Optics`: Given sensitivity-test width `f` and packet half-depth `h₀` from the
geometric stage, complete to fixed parameters ahead of choosing the
large-scale stage parameter P:

* rays indexed by `Arm` (`2*n` rays of depths `h`), summing to zero as
  integers
* probe packet used for interference suppression, of depth `r` on the
  multiple-by-`m` row; `m` clears ray differences
* ambient width `b` for the interference register
* output width `ω` for actual returns

Use two axes `v`, `y` apart from any of the posts for the sensitivity
test and the interference register, respectively, yielding the lens.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Detect
open Mix Sheet

/-- Return precision, rational. -/
def ρ : ℚ := 1 / 10 ^ 300

theorem cast_ρ : (ρ : ℝ) = returnPrecision := by
  simp only [ρ, returnPrecision, Rat.cast_div, Rat.cast_one,
    Rat.cast_pow, Rat.cast_ofNat]

theorem ρ_pos : 0 < ρ := by unfold ρ; positivity
theorem ρ_lt : ρ < 1 := (div_lt_one (by positivity)).2 (one_lt_pow₀ (by norm_num) (by decide))

/-- Readout error constant. -/
def δ : ℝ := returnPrecision / 2

theorem δ_pos : 0 < δ := half_pos returnPrecision_pos

/-- Numerical data of the lens: widths `f`, `h₀`, `b`, `ω`, and an arm count `n` with `10 ≤ n`. -/
structure Optics where
  /-- The sensitivity-test width, a natural number. -/
  f : ℕ
  /-- The packet half-depth, a rational number. -/
  h₀ : ℚ
  /-- The arm count, at least ten. -/
  n : ℕ
  /-- The rational width `ω` of the lens. -/
  ω : ℚ
  /-- The rational width `b` of the lens. -/
  b : ℚ
  many : 10 ≤ n

namespace Optics

variable (o : Optics)

theorem n_pos : 0 < o.n := lt_of_lt_of_le (by decide) o.many

instance : NeZero o.n := ⟨o.n_pos.ne'⟩

/-- The arms: pairs of an index below `o.n` and a sign. -/
abbrev Arm := Fin o.n × Bool

/-- The integer ray of an arm: `i + 1` for the positive sign and `-(i + 1)` for the negative. -/
def ray (i : o.Arm) : ℤ :=
  if i.2 then (i.1.val : ℤ) + 1 else -((i.1.val : ℤ) + 1)

/-- The depth `o.f / (2 * o.n)`. -/
def h : ℚ := o.f / (2 * (o.n : ℚ))

/-- The radius `4 * o.f`. -/
def r : ℚ := 4 * (o.f : ℚ)

/-- The integer `(2 * o.n)!`. -/
def m : ℤ := (2 * o.n).factorial

/-- The quantity `o.m ^ 2 * o.r`. -/
def g : ℚ := (o.m : ℚ)^2 * o.r

/-- The sum over arms of `(o.ray i) ^ 2 * o.h`. -/
def crowd : ℚ := ∑ i : o.Arm, (o.ray i : ℚ)^2 * o.h

/-- The ratio `o.h / o.b`. -/
def fraction : ℝ := (o.h : ℝ) / o.b

/-- Numerical constraints on the optics: positivity of `h₀` and `ω`, `2 * h₀ < f`, `h ≤ h₀`, and the
room and margin inequalities. -/
structure Valid : Prop where
  h₀_pos : 0 < o.h₀
  width : 2 * o.h₀ < o.f
  h_le : o.h ≤ o.h₀
  ω_pos : 0 < o.ω
  ω_le : o.r + 2 ≤ ρ * o.ω
  room : o.crowd + o.g + o.h * 2 < o.b
  margin : 8 * o.ω * (o.m : ℚ)^2 ≤ o.b

theorem card_arm : Fintype.card o.Arm = 2 * o.n := by simp [Arm, mul_comm]

theorem ray_injective : Function.Injective o.ray := by
  rintro ⟨i, _|_⟩ ⟨j, _|_⟩ h <;> simp [ray] at h ⊢ <;> omega

theorem ray_le (i : o.Arm) : |o.ray i| ≤ o.n := by
  rw [abs_le, ray]
  split <;> omega

theorem sum_ray : ∑ i, o.ray i = 0 := by
  rw [Fintype.sum_prod_type]
  simp [ray]

theorem card_mul_h : Fintype.card o.Arm * o.h = (o.f : ℚ) := by
  rw [card_arm, h, Nat.cast_mul, Nat.cast_ofNat]
  have := o.n_pos
  exact mul_div_cancel₀ _ (by positivity)

theorem m_pos : 0 < o.m := Int.natCast_pos.mpr (Nat.factorial_pos _)

theorem dvd_m {i j : o.Arm} (hne : j ≠ i) : o.ray j - o.ray i ∣ o.m := by
  rw [m, ← Int.natAbs_dvd, Int.natCast_dvd_natCast]
  refine Nat.dvd_factorial (Int.natAbs_pos.mpr (sub_ne_zero.mpr (o.ray_injective.ne hne))) ?_
  have := abs_le.mp (o.ray_le i)
  have := abs_le.mp (o.ray_le j)
  omega

namespace Valid

variable {o} (ok : o.Valid)
include ok

theorem f_pos : 0 < (o.f : ℚ) := by linarith [ok.width, ok.h₀_pos]

theorem h_pos : 0 < o.h := div_pos ok.f_pos (by have := o.n_pos; positivity)
theorem r_pos : 0 < o.r := mul_pos (by norm_num) ok.f_pos
theorem g_pos : 0 < o.g :=
  mul_pos (pow_pos (by exact_mod_cast o.m_pos) _) ok.r_pos

theorem crowd_nonneg : 0 ≤ o.crowd :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) ok.h_pos.le

theorem h_lt_b : o.h < o.b := by
  linarith [ok.room, ok.crowd_nonneg, ok.g_pos, ok.h_pos]

theorem b_pos : 0 < o.b := ok.h_pos.trans ok.h_lt_b

theorem fraction_pos : 0 < o.fraction :=
  div_pos (by exact_mod_cast ok.h_pos) (by exact_mod_cast ok.b_pos)

end Valid

theorem exists_valid (f : ℕ) (h₀ : ℚ) (fpos : 0 < f) (range : h₀ ∈ Set.Ioo 0 0.01) :
    ∃ o : Optics, o.f = f ∧ o.h₀ = h₀ ∧ o.Valid := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 10 (f / (2 * h₀)))
  obtain ⟨many,nlarge⟩ := max_lt_iff.mp hn
  let ω : ℚ := (4 * f + 2) / ρ
  let o : Optics := ⟨f,h₀,n,ω,0, by exact_mod_cast many.le⟩
  obtain ⟨b,hb⟩ := exists_gt (max (o.crowd + o.g + o.h * 2) (8 * ω * (o.m : ℚ)^2))
  obtain ⟨room,margin⟩ := max_lt_iff.mp hb
  refine ⟨{o with b}, rfl, rfl, range.1, ?_, ?_, ?_, ?_, room, margin.le⟩
  · have : (1 : ℚ) ≤ f := by exact_mod_cast fpos
    change 2 * h₀ < (f : ℚ)
    linarith [range.2]
  · change f / (2 * (n : ℚ)) ≤ h₀
    rw [div_le_iff₀ (by linarith)]
    rw [div_lt_iff₀ (by linarith [range.1])] at nlarge
    linarith
  · exact div_pos (by positivity) ρ_pos
  · exact (mul_div_cancel₀ _ ρ_pos.ne').ge

end Optics

variable {a : ℕ}

/-- Measurement axis. -/
def vIx : ℕ := 4
/-- Interference axis. -/
def yIx : ℕ := 6

theorem v_color : color vIx = .E := by decide
theorem y_color : color yIx = .E := by decide
theorem v_ne : vIx ≠ yIx := by decide

/-- The frame with marker set `{k}` and no auxiliary variables. -/
def pureFrame (k : ℕ) : Frame a := ⟨{k}, ∅⟩

/-- The matrix `r • (unitRow k)²`. -/
def pureQ (k : ℕ) (r : ℚ) : HMat ℕ := r • (QMat.unitRow k).sq

/-- The pure frame at the index `vIx`. -/
abbrev vFrame : Frame a := pureFrame vIx
/-- The pure frame at the index `yIx`. -/
abbrev yFrame : Frame a := pureFrame yIx

namespace Optics

variable (o : Optics)

/-- The matrix `pureQ vIx o.f`. -/
abbrev head := pureQ vIx o.f
/-- The matrix `pureQ yIx o.b`. -/
abbrev foot := pureQ yIx o.b

/-- Row of the pocket wall. -/
def row : QRow ℕ := o.m • QMat.unitRow yIx

section

variable {T : Tower} {W : Coh}
variable (M : Mix T W a)

/-- The object of `M` at the frame `vFrame` and the head matrix. -/
abbrev V := M.obj vFrame o.head
/-- The object of `M` at the frame `yFrame` and the foot matrix. -/
abbrev Y := M.obj yFrame o.foot

/-- The packet of `M` on the `v` frame at the head, index `vIx`, point `g` and depth `2 * o.h₀`. -/
abbrev patch (g : T.E.dyadic) :=
  M.bpacket vFrame o.head vIx g ((2 * o.h₀ : ℚ) : ℝ)

/-- The packet of `M` on the `y` frame at the foot, index `yIx`, point `g` and depth `o.h`. -/
abbrev jet (g : T.E.dyadic) :=
  M.bpacket yFrame o.foot yIx g o.h

/-- The dual packet of `M` on the `y` frame at the foot along `o.row` at the point `-(o.m • t)` with
depth `o.r`. -/
abbrev pocket (t : T.E.dyadic) :=
  M.dualPacket yFrame o.foot o.row (-(o.m • t)) o.r

/-- Literal lens on the labels. -/
def lens {G : Type} (site : G → T.E.dyadic) : Lens W G where
  V := o.V M
  Y := o.Y M
  patch g := o.patch M (site g)
  jet g := o.jet M (site g)
  pocket t := o.pocket M (site t)

/-- Needed properties, uniform across dyadic sites. -/
structure Ready [W.Coords] : Prop where
  header : o.V M = W.unary vIx o.f
  patch_eq (g) : o.patch M g = (W.η.ob (W.unary vIx o.f)).perp
    (W.jet T.E vIx o.f g.val (2 * (o.h₀ : ℝ)))
  cost (g) : W.cost (o.Y M) (o.jet M g) = W.cost (o.Y M) (o.jet M 0)
  good {G : Type} [AddCommGroup G] (site : G →+ T.E.dyadic) :
    (o.lens M site).Good o.ray o.fraction

end

end Optics

/-- Proposition class: every valid optics is ready for every mixed system with core, energy and
transfer data. -/
class Interference : Prop where
  ready {T : Tower} [T.Laws] [T.Levels] [T.Bridge] {W : Coh} [W.Coords]
    {a : ℕ} (M : Mix T W a) [M.Core] [M.Energy] [M.Transfer]
    {o : Optics} (ok : o.Valid) : o.Ready M

end OAI.NumberTheory.BSD.RADCOM.C14.Detect
