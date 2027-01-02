/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.UniformEval
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Recipe
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Numbers
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Prism.Teeth
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Prism.Stripe

/-! # Jitter and lanes of the game -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism
open Assembly Pas NSA ScaleSeq Growth
open Igneous (pencilWidth pencilWidthN shearBase)

/-- The object `HFin pencilWidthN ×ᵢ fixed Bool`. -/
abbrev lane : Obj := HFin pencilWidthN ×ᵢ fixed Bool
/-- The hyper-natural `QN 400000`. -/
abbrev comb : ℕˢ := QN 400000

instance : Nonempty lane := by
  have h := QN_pos 1000000000
  standardize with h; exact ⟨⟨⟨0,h⟩,false⟩⟩

/-- The sign `1` in rank mode, and `q.σ` times the sign of `b` otherwise. -/
def eSig (d : Recipe) (q : Strip) (b : Bool) : ℝ :=
  if d.rank then 1 else q.σ * (if b then -1 else 1)

/-- The paint `jitter r i.1` over the lane, with `r` equal to `comb`. -/
@[internal] def jitterU : Paint lane :=
  ★[r := comb](fun i => jitter r i.1)

/-- eSig: ±1 joint strip and bit. -/
@[internal] def color (d : Recipe) (q : Strip) : Paint lane :=
  ★(fun i => eSig d q i.2)

lemma teethP : ★[n := pencilWidthN, r := comb](Teeth n r) := by
  have h := (TwoSize.qn 400000).dvd (TwoSize.qn 1000000000) (by trop)
  have p := QN_pos 1000000000
  standardize with h p
  exact ⟨p,h⟩

lemma eSig_sign (d : Recipe) (q : Strip) (b) :
    eSig d q b = 1 ∨ eSig d q b = -1 := by
  unfold eSig; cases d.rank <;> cases b <;> rcases q.sign with h|h <;> simp [h]

lemma u_abs (i) : |jitterU i| ≤ 1 := by
  have t := teethP
  standardize with t; exact t.jitter_abs _

variable (d : Recipe) (q : Strip)

lemma color_eq (i) : color d q i = if d.rank then 1 else
    std q.σ * (if isnd i = std true then -1 else 1) := by
  cases hr : d.rank <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_ite, mul_neg, mul_one] <;>
      standardize <;> simp [eSig,hr]

lemma color_sign (i) : color d q i = 1 ∨ color d q i = -1 := by
  standardize
  exact eSig_sign d q _

private lemma ofFinite_rw {ι : Type} [g : Fintype ι] (f : Fintype ι) :
    @Finset.univ ι f = @Finset.univ _ g := by congr!

lemma u_mean_zero :
    hexpect (HDist.unif lane) (fun i => jitterU i) = 0 := by
  have t := teethP
  standardize with t
  rw [FProb.eval_uniform_exists, ofFinite_rw]
  rw [Fintype.sum_prod_type_right]
  simp [t.jitter_sum]

lemma u_color_zero :
    hexpect (HDist.unif lane) (fun i => jitterU i * color d q i) = 0 := by
  have t := teethP
  standardize with t
  rw [FProb.eval_uniform_exists, ofFinite_rw]
  rw [Fintype.sum_prod_type_right]
  simp [← Finset.sum_mul, t.jitter_sum]

lemma u_mean_sq :
    hexpect (HDist.unif lane) (fun i => jitterU i ^ 2) = (1 - (1/(comb : ℝˢ))^2)/3 := by
  have t := teethP
  standardize with t
  rw [FProb.eval_uniform_exists, ofFinite_rw]
  rw [Fintype.sum_prod_type_right]
  have p := t.1
  simp only [t.jitter_sq, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [div_eq_iff (by positivity)]
  ring

/-- The step `1 / (d.N * √q.s)`. -/
def δ : ℝ := 1 / ((d.N : ℝ)*√q.s)
/-- The amount `δ d q * (2*j*q.C/d.N)`. -/
def rampAmt (j : ℕ) : ℝ := δ d q * (2*j*q.C/d.N)

lemma δ_pos : 0 < δ d q := by cash [d.casts, q.s_pos] unfold [δ]

lemma rampAmt_nn (j : ℕ) : 0 ≤ rampAmt d q j := by
  cash [q.clip, δ_pos d q] unfold [rampAmt]

lemma rampAmt_le {j : ℕ} (hj : j ≤ d.N) :
    rampAmt d q j ≤ δ d q * (2*q.C) := by
  have : (j:ℝ) ≤ d.N := by exact_mod_cast hj
  cash [d.casts, q.clip, δ_pos d q] unfold [rampAmt]

private lemma colors {S : Type} [Fintype S] {n r} (t : Teeth n r) (f : S → ℝ)
    (p : S → Fin n × Bool)
    (h : ∀ i j, jitter r (p i).1 = jitter r (p j).1 → (p i).2 = (p j).2 → f i = f j) :
    (Finset.univ.image f).card ≤ r*2 := by
  let g (i) : Fin r × Bool :=
    (⟨tooth n r (p i).1, t.tooth_lt (p i).1.isLt⟩,(p i).2)
  have : Function.FactorsThrough f g := by
    intro i j he
    refine h i j ?_ (congrArg Prod.snd he : (g i).2 = (g j).2)
    unfold jitter center
    have : tooth n r (p i).1 = tooth n r (p j).1 :=
      congrArg (fun v : Fin r × Bool => v.1.val) he
    rw [this]
  rw [← this.extend_comp (0 : Fin r × Bool → ℝ), ← Finset.image_image]
  exact Finset.card_image_le.trans (Finset.card_le_univ _ |>.trans (by simp))

lemma tones_le {S : Obj} [HIdx S] (f : Paint S) (p : S ⟶ᵢ lane)
    (h : ∀ i j, jitterU (p i) = jitterU (p j) → isnd (p i) = isnd (p j) → f i = f j) :
    tones f ≤ comb * 2 := by
  have t := teethP
  standardize with h t
  exact_mod_cast colors t f p h

end OAI.NumberTheory.RankCircuits.Prism
