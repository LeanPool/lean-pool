/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Market.Vat.Jar

/-!
# Rendering scored tensors

A burner has an embedding of the coefficient field and knows how to
fund a unit of score as a unit of ledger coin (possibly by exponentiation).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

open OAI.NumberTheory.Transcendence.Tensor Bose OAI.NumberTheory.ExtendedRiemannHypothesis
  ScoreSector

variable {U S X Y α β : Type} [Field U]

variable (U S) in
/-- A market over a field `L` with an embedding of `U`, an amplification of scores and its
calibration. -/
structure Burner where
  /-- The coefficient type over which the market is defined. -/
  L : Type
  [field : Field L]
  /-- The market over the field `L`. -/
  P : Market S L
  /-- The embedding of `U` into `L`. -/
  ρ : U →+* L
  /-- The amplification turning real scores multiplicatively into elements of `L`. -/
  amp : ℝ → L
  /-- The real calibration constant of the amplification. -/
  residue : ℝ
  zero : amp 0 = 1
  add : ∀ a c, amp (a + c) = amp a * amp c
  calibrate : ∀ c, P.q.val (Layout.subsingle S Unit) (fun _ => amp c) = ↑(c - residue*c)

attribute [instance] Burner.field

namespace Burner

variable (b : Burner U S)

/-- The ledger minted from the layout with amplified scores as coefficients and residual weights. -/
def burn (N : Layout S X) {w : X → ℝ} (hw : N.IsScore w)
    (a : X → α → U) : Ledger b.P α :=
  mint b.P
    { X := X
      loc := N
      val := fun x i => b.amp (w x) * b.ρ (a x i)
      w := fun x => b.residue * w x
      isScore := hw.const_mul _ }

variable {N N' : Layout S X} {w w' : X → ℝ} {a a' : X → α → U}

lemma congr {hw : N.IsScore w} {hw' : N'.IsScore w'}
    (h : N = N') (g : w = w') (f : a = a') :
    b.burn N hw a = b.burn N' hw' a' := by subst_vars; rfl

variable (N) (hw : N.IsScore w) (a)

lemma unscored :
    b.burn N (.const _ 0) a = post b.P N (fun x i => b.ρ (a x i)) := by
  exact mint_eq (.refl _) (fun _ _ _ h => h) (by simp [b.zero]) (by simp)

lemma pre_burn (f : β → α) :
    pre f (b.burn N hw a) = b.burn N hw (fun x i => a x (f i)) :=
  pre_mint ..

lemma hide_burn [Fintype β] (c : X → α × β → U) :
    hide (b.burn N hw c) = b.burn N hw (fun x i => ∑ j, c x (i,j)) := by
  unfold burn
  rw [hide_mint]
  refine mint_eq (.refl _) (fun _ _ _ h => h) ?_ (fun _ => rfl)
  intro x
  ext
  simp [blind_eq_sum, Finset.mul_sum]

lemma tensor {z : Y → ℝ} (M : Layout S Y) (hz : M.IsScore z) (c : Y → α → U) :
    b.burn (N.prod M) (hw.prod hz) (fun x i => a x.1 i * c x.2 i) =
      b.burn N hw a + b.burn M hz c := by
  unfold burn
  rw [← mint_prod]
  refine mint_eq (.refl _) (fun _ _ _ h => h) ?_ (by simp [mul_add])
  intro x
  ext
  simp only [b.add, map_mul, baseDev_X, Equiv.refl_apply, Pi.mul_apply]
  exact mul_mul_mul_comm ..

lemma bonus (c : ℝ) :
    b.burn N (hw.add (.const _ c)) a = b.burn N hw a + coin c := by
  symm
  conv => lhs; rw [show c = (c-b.residue*c)+b.residue*c by ring]
  rw [map_add, ← post_eq_coin _ (b.calibrate c)]
  unfold burn post
  rw [← mint_bonus, ← mint_prod]
  refine mint_eq (.prodPUnit _) (fun _ _ _ h => h.1) ?_ (by simp [mul_add])
  intro x
  ext
  simp [b.add]
  ring

lemma constantValue (c : ℝ) :
    b.burn N (.const _ c) a = post b.P N (fun x i => b.ρ (a x i)) + coin c := by
  rw [← unscored, ← bonus]
  exact b.congr rfl (by simp) rfl

variable {L : Type} [Field L]

/-- The burner of a market with trivial amplification and residue `1`. -/
def na (m : Market S L) (σ : U →+* L) : Burner U S where
  L := L
  P := m
  ρ := σ
  amp := fun _ => 1
  residue := 1
  zero := rfl
  add := by simp
  calibrate := by intro; rw [m.q.val_one]; simp

lemma na_burn (m : Market S L) (σ : U →+* L) :
    (na m σ).burn N hw a =
    mint m { X := X, loc := N, w := w, isScore := hw, val := fun x i => σ (a x i) } :=
  mint_eq (.refl _) (fun _ _ _ h => h) (fun _ => funext fun _ => one_mul _) (by simp [na])

/-- The quantum price for the complex absolute value with parameter `1/t`. -/
abbrev ArchPrice (S : Type) (t : ℕ+) :=
  QPrice S (NormedField.toAbsoluteValue ℂ) false (1/(t : ℝ))

variable {t : ℕ+}

/-- The archimedean burner amplifying a score `c` by `exp (t c)`. -/
def arch (p : ArchPrice S t) (σ : U →+* ℂ) : Burner U S where
  L := ℂ
  P := plain p
  ρ := σ
  amp := fun c => Real.exp (t*c)
  residue := 0
  zero := by simp
  add := by intros; simp [mul_add, Real.exp_add]
  calibrate c := by
    change p.val _ _ = _
    rw [show (fun _ : Unit => _) = (Real.exp (t*c) : ℂ) • (fun _ => (1:ℂ)) by ext; simp,
      p.val_smul, p.val_one]
    have h : (NormedField.toAbsoluteValue ℂ) (Real.exp (t*c)) = Real.exp (t*c) :=
      Complex.norm_of_nonneg (Real.exp_pos _).le
    rw [h]
    simp [-WithBot.coe_mul, scaleBot_coe]

lemma arch_burn (p : ArchPrice S t) (σ : U →+* ℂ) :
    (arch p σ).burn N hw a =
    post (plain p) N (fun x i => (Real.exp (t * w x) : ℂ) * σ (a x i)) :=
  mint_eq (.refl _) (fun _ _ _ h => h) (fun _ => rfl) (by simp [arch])

end Burner

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
