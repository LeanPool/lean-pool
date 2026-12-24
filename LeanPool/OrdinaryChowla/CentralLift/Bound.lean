/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.CentralLift.Geometry
public import LeanPool.OrdinaryChowla.PrimeTwist.Bracket

/-! # Quantitative two-step composition on polynomially growing windows

Horizontal errors have weight one and central errors weight two. Thus
composition increases only the bound and keeps the growth exponent fixed.
-/

@[expose] public section
noncomputable section

/-! ## Two-step multiplication in the comparison coordinates -/

section

open Finset Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift
variable {ι : Type*}

/-- Horizontal lattice vector viewed in real coordinates. -/
def vec (c : Hor ι) : ι → ℝ := fun i => c i

@[simp] lemma vec_add (a b : Hor ι) : vec (a + b) = vec a + vec b := by
  funext i
  simp [vec]

@[simp] lemma vec_sub (a b : Hor ι) : vec (a - b) = vec a - vec b := by
  funext i
  simp [vec]

@[simp] lemma vec_neg (a : Hor ι) : vec (-a) = -vec a := by
  funext i
  simp [vec]

variable [Fintype ι]
variable {B : Bracket ι} {a b c : Hor ι} {x y z e f : ι → ℝ} {u v w A D g j : ℝ}

/-- Integer pairing given by the bracket matrix. -/
def lattice (B : Bracket ι) (a b : Hor ι) : ℤ := ∑ j, (∑ i, B.M i j * a i) * b j

lemma lattice_real (B : Bracket ι) (a b : Hor ι) :
    (lattice B a b : ℝ) = B.apply (vec a) (vec b) := by
  simp [lattice, vec, Bracket.apply]

lemma negL (B : Bracket ι) (x y : ι → ℝ) : B.apply (-x) y = - B.apply x y := by
  simpa using B.smul_left (-1) x y

lemma negR (B : Bracket ι) (x y : ι → ℝ) : B.apply x (-y) = - B.apply x y := by
  simpa using B.smul_right (-1) x y

lemma subL (B : Bracket ι) (x y z : ι → ℝ) :
    B.apply (x - y) z = B.apply x z - B.apply y z := by
  simp only [sub_eq_add_neg, B.add_left, negL]

lemma subR (B : Bracket ι) (x y z : ι → ℝ) :
    B.apply x (y - z) = B.apply x y - B.apply x z := by
  simp only [sub_eq_add_neg, B.add_right, negR]

/-- The equality (x,u) = (e,g)(y,v)(a,A) pointwise. -/
structure Match (B : Bracket ι) (x y : ι → ℝ) (u v : ℝ) (a : Hor ι) (A : ℝ)
    (e : ι → ℝ) (g : ℝ) : Prop where
  horiz : x = e + y + vec a
  central : u - v = A + g + B.apply e y + B.apply (e + y) (vec a)

namespace Match

lemma reverse (h : Match B x y u v a A e g) : Match B y x v u (-a) (-A) (-e) (-g) := by
  constructor
  · rw [h.horiz, vec_neg]
    abel
  rw [h.horiz, vec_neg]
  simp only [B.add_left, B.add_right, negL, negR, B.self]
  have hh := h.central
  rw [B.add_left] at hh
  linarith

lemma chain (h : Match B x y u v a A e g) (k : Match B y z v w b D f j) :
    Match B x z u w (a + b) (A + D + lattice B b a) (e + f) (g + j + B.apply e f) := by
  constructor
  · rw [h.horiz, k.horiz, vec_add]
    abel
  have hh := h.central
  have hk := k.central
  rw [k.horiz] at hh
  simp only [lattice_real, vec_add, B.add_left, B.add_right] at hh hk ⊢
  linarith

lemma same (h : Match B x y u v a A e g) (k : Match B x y u v a D f j) :
    e = f ∧ A - D = j - g := by
  have he := add_right_cancel (add_right_cancel (h.horiz.symm.trans k.horiz))
  subst f
  exact ⟨rfl, by linarith [h.central, k.central]⟩

/-- The horizontal discrepancy enters through the commutator evaluated
at the source. Its remaining terms have bounded size or are integral. -/
lemma difference (h : Match B x y u v a A e g) (k : Match B x y u v b D f j) :
    2 * B.apply x (vec (a - b)) + (A - D + lattice B a b) = j - g + B.apply e f := by
  have hf : f = e + vec a - vec b := by
    have hxy := h.horiz.symm.trans k.horiz
    calc
      f = (f + y + vec b) - y - vec b := by abel
      _ = _ := by rw [← hxy]; abel
  have hh := h.central
  have hk := k.central
  rw [hf] at hk
  rw [h.horiz, hf]
  simp only [lattice_real, vec_sub, B.add_left, B.add_right, subL, subR, B.self] at hh hk ⊢
  rw [B.flip (vec a) y, B.flip (vec b) y] at hk
  linarith

end Match
end Chowla.CentralLift

end

open Finset Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

/-- Error bound for composing two local comparisons, including the bracket term. -/
def blend (K C : ℝ) := 2 * C + K * C ^ 2

/-- Composition bound after allowing a cubic loss in the input error. -/
def bump (K C : ℝ) := blend K (C ^ 3)

variable {K C M R S T : ℝ}

lemma blend_ge (hk : 0 ≤ K) (_hc : 0 ≤ C) : 2 * C ≤ blend K C :=
  le_add_of_nonneg_right (by positivity)

lemma blend_mono (hk : 0 ≤ K) (hc : 0 ≤ C) (hle : C ≤ M) : blend K C ≤ blend K M := by
  unfold blend
  gcongr

lemma bump_ge (hk : 0 ≤ K) (hc : 1 ≤ C) : C ≤ bump K C := by
  have hc' := zero_le_one.trans hc
  have hh : C ≤ C ^ 3 := by simpa using pow_le_pow_right₀ hc (by decide : 1 ≤ 3)
  exact hh.trans ((by linarith : C ^ 3 ≤ 2 * C ^ 3).trans (blend_ge hk (by positivity)))

lemma bump_mono (hk : 0 ≤ K) (hc : 0 ≤ C) (hle : C ≤ M) : bump K C ≤ bump K M :=
  blend_mono hk (by positivity) (pow_le_pow_left₀ hc hle 3)

variable {ι : Type*}

/-- Bounds of order `R` horizontally and `R²` in the center. -/
structure Local (C R : ℝ) (e : ι → ℝ) (g : ℝ) : Prop where
  horiz : ∀ i, |e i| ≤ C * R
  central : |g| ≤ C * R ^ 2

variable {e f : ι → ℝ} {g j : ℝ}

lemma Local.reverse (h : Local C R e g) : Local C R (-e) (-g) :=
  ⟨fun i => by simpa using h.horiz i, by simpa using h.central⟩

lemma Local.mono (h : Local C R e g) (hr : 0 ≤ R) (hle : C ≤ M) : Local M R e g :=
  ⟨fun i => (h.horiz i).trans (by gcongr), h.central.trans (by gcongr)⟩

lemma Local.resize (h : Local C S e g) (hc : 1 ≤ C)
    (hs : 0 ≤ S) (hr : 0 ≤ R) (hle : S ≤ C * R) : Local (C ^ 3) R e g := by
  have hc' := zero_le_one.trans hc
  constructor
  · intro i
    exact (h.horiz i).trans ((mul_le_mul_of_nonneg_left hle hc').trans
      (by rw [← mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc
        (by decide :
        2 ≤ 3)) hr))
  exact h.central.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hle 2) hc').trans
    (le_of_eq (by ring)))

variable [Fintype ι] {B : Bracket ι} {D : ℝ}

/-- Bound for the bilinear form in the sup norm from an entrywise estimate. -/
def cost (ι : Type*) [Fintype ι] (D : ℝ) := (Fintype.card ι : ℝ) ^ 2 * D

lemma cost_nonneg (hD : 0 ≤ D) : 0 ≤ cost ι D := by unfold cost; positivity

lemma Local.chain (hB : B.Bounded D) (hc : 0 ≤ C) (hr : 0 ≤ R)
    (h : Local C R e g) (k : Local C R f j) :
    Local (blend (cost ι D) C) R (e + f) (g + j + B.apply e f) := by
  have hh := hB.eval (mul_nonneg hc hr) h.horiz k.horiz
  constructor
  · intro i
    rw [Pi.add_apply]
    refine (abs_add_le _ _).trans ((add_le_add (h.horiz i) (k.horiz i)).trans ?_)
    rw [← two_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (blend_ge (cost_nonneg hB.nonneg) hc) hr
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add h.central k.central)) hh).trans
  unfold blend cost
  exact le_of_eq (by ring)

/-- A match with comparable scales and errors controlled at both endpoints. -/
structure Controlled (B : Bracket ι) (C R S : ℝ) (x y : ι → ℝ) (u v : ℝ)
    (a : Hor ι) (A : ℝ) : Prop where
  base : 1 ≤ C
  left : 1 ≤ R
  right : 1 ≤ S
  lr : S ≤ C * R
  rl : R ≤ C * S
  rep : ∃ e g, Match B x y u v a A e g ∧ Local C R e g ∧ Local C S e g

namespace Controlled
variable {x y z : ι → ℝ} {u v w A L : ℝ} {a b : Hor ι}

lemma mono (h : Controlled B C R S x y u v a A) (hle : C ≤ M) :
    Controlled B M R S x y u v a A := by
  have hr := zero_le_one.trans h.left
  have hs := zero_le_one.trans h.right
  obtain ⟨e, g, ha, hb, hc⟩ := h.rep
  exact ⟨h.base.trans hle, h.left, h.right, h.lr.trans (by gcongr), h.rl.trans (by gcongr),
    e, g, ha, hb.mono hr hle, hc.mono hs hle⟩

lemma reverse (h : Controlled B C R S x y u v a A) :
    Controlled B C S R y x v u (-a) (-A) := by
  obtain ⟨e, g, ha, hb, hc⟩ := h.rep
  exact ⟨h.base, h.right, h.left, h.rl, h.lr, -e, -g, ha.reverse, hc.reverse, hb.reverse⟩

lemma chain (hB : B.Bounded D) (h : Controlled B C R S x y u v a A)
    (k : Controlled B C S T y z v w b L) :
    Controlled B (bump (cost ι D) C) R T x z u w (a + b) (A + L + lattice B b a) := by
  have hc := zero_le_one.trans h.base
  have hr := zero_le_one.trans h.left
  have hs := zero_le_one.trans h.right
  have ht := zero_le_one.trans k.right
  have hk : 0 ≤ cost ι D := cost_nonneg hB.nonneg
  have hpow : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ h.base (by decide)
  have hle : C ^ 2 ≤ bump (cost ι D) C := hpow.trans
    ((by linarith [pow_nonneg hc 3] : C ^ 3 ≤ 2 * C ^ 3).trans (blend_ge hk (by positivity)))
  have h₁ : C ≤ C ^ 3 := by simpa using pow_le_pow_right₀ h.base (by decide : 1 ≤ 3)
  obtain ⟨e, g, he, her, hes⟩ := h.rep
  obtain ⟨f, j, hf, hfs, hft⟩ := k.rep
  refine ⟨h.base.trans (bump_ge hk h.base), h.left, k.right, ?_, ?_,
    _, _, he.chain hf, Local.chain hB (by positivity) hr (her.mono hr h₁)
      (hfs.resize h.base hs hr h.lr),
    Local.chain hB (by positivity) ht (hes.resize h.base hs ht k.rl) (hft.mono ht h₁)⟩
  · apply k.lr.trans
    apply (mul_le_mul_of_nonneg_left h.lr hc).trans
    rw [← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right hle hr
  apply h.rl.trans
  apply (mul_le_mul_of_nonneg_left k.rl hc).trans
  rw [← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right hle ht

lemma same (h : Controlled B C R S x y u v a A)
    (k : Controlled B C R S x y u v a L) :
    |A - L| ≤ 2 * C * R ^ 2 := by
  obtain ⟨e, g, he, her, _⟩ := h.rep
  obtain ⟨f, j, hf, hfr, _⟩ := k.rep
  rw [(he.same hf).2, mul_assoc, two_mul]
  exact (abs_sub _ _).trans (add_le_add hfr.central her.central)

lemma difference (hB : B.Bounded D) (h : Controlled B C R S x y u v a A)
    (k : Controlled B C R S x y u v b L) {Z : ℝ} (hle : R ≤ Z) :
    (∀ i, |vec (a - b) i| ≤ 2 * C * Z) ∧
    |2 * B.apply x (vec (a - b)) + (A - L + lattice B a b)| ≤ blend (cost ι D) C * Z ^ 2 := by
  have hc := zero_le_one.trans h.base
  have hr := zero_le_one.trans h.left
  obtain ⟨e, g, he, her, _⟩ := h.rep
  obtain ⟨f, j, hf, hfr, _⟩ := k.rep
  constructor
  · have hv : vec (a - b) = f - e := by
      rw [vec_sub]
      have heq := he.horiz.symm.trans hf.horiz
      calc
        _ = ((e + y + vec a) - y - e) - vec b := by abel
        _ = _ := by rw [heq]; abel
    intro i
    rw [hv, Pi.sub_apply]
    refine (abs_sub _ _).trans ((add_le_add (hfr.horiz i) (her.horiz i)).trans ?_)
    rw [← two_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  rw [he.difference hf]
  apply (abs_add_le _ _).trans
  exact (add_le_add ((abs_sub _ _).trans (add_le_add hfr.central her.central))
    (hB.eval (mul_nonneg hc hr) her.horiz hfr.horiz)).trans
    ((le_of_eq (by unfold blend cost; ring :
      C * R ^ 2 + C * R ^ 2 + (Fintype.card ι : ℝ) ^ 2 * D * (C * R) ^ 2 =
        blend (cost ι D) C * R ^ 2)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hle 2)
        ((by positivity : 0 ≤ 2 * C).trans (blend_ge (cost_nonneg hB.nonneg) hc))))

end Controlled
end Chowla.CentralLift
