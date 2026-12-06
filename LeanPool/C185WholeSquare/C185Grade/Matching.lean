/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Grade.Error

/-!
# Matching in grade
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
namespace C185Grade
variable {I : Type*} [Fintype I]

/-- Domain includes every positive width up to both exact tail radii. -/
def Fourth (r t : ℝ) (f : ℝ → ℝ) := ∃ C : ℝ, 0 ≤ C ∧
  ∀ s : ℝ, 0<s → s≤1 → s≤r → s≤t → |f s|≤C*s^4

/-- The two materials have equal coefficients on all profiles of total depth below four. -/
def Matched (R : I → I → Prop) (μ ν : Measure ℝ) (c b : ℝ) :=
  ∀ d : I → ℕ, Profile R d → (∑ i, d i)<4 → coeff R d μ c = coeff R d ν b

/-- The hypothesis is an equality of width-independent order-polytope moments; no TV,
sample probabilities, Taylor remainders, or bounds on finite-width cylinders are inputs. -/
theorem matched_arrows (R : I → I → Prop) {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] {c b r t : ℝ}
    (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν b t)
    (M : Matched R μ ν c b) : Fourth r t (fun s => raw R μ s - raw R ν s) := by
  classical
  by_cases hp : ∃ d, Profile R d
  · obtain ⟨d,D⟩ := hp
    let a := amplitude d c
    let z := amplitude d b
    let U := a * Fintype.card I * max c 1
    let V := z * Fintype.card I * max b 1
    have pos (v : ℝ) (hv : 0≤v) : 0≤amplitude d v :=
      Finset.prod_nonneg fun _ _ => by unfold weight; split <;> linarith
    have ha : 0≤a := pos c H.slope.le
    have hz : 0≤z := pos b K.slope.le
    have hu : 0≤U := by dsimp [U]; positivity
    have hv : 0≤V := by dsimp [V]; positivity
    refine ⟨U+V+a+z,by positivity,?_⟩
    intro s hs h1 hr ht
    let e := ∑ i, d i
    obtain ⟨p,q,exactP,coarseP⟩ := physical_expansion D H hs h1 hr
    obtain ⟨f,g,exactQ,coarseQ⟩ := physical_expansion D K hs h1 ht
    change raw R μ s ≤ a*s^e at coarseP
    change raw R ν s ≤ z*s^e at coarseQ
    have pow := pow_nonneg hs.le 4
    by_cases he : e<4
    · have eq := M d D he
      rw [eq] at p q exactP
      change _ ≤ U*s^(e+1) at q
      change _ ≤ V*s^(e+1) at g
      by_cases lo : e<3
      · have h := exactP lo; have h' := exactQ lo
        have : raw R μ s - raw R ν s=0 := by linarith
        dsimp only; rw [this,abs_zero]; positivity
      · have e4 : e+1=4 := by omega
        rw [e4] at q g
        apply abs_le.mpr; constructor <;> dsimp only <;> nlinarith [mul_nonneg ha pow,
          mul_nonneg hz pow,
          mul_nonneg hu pow,mul_nonneg hv pow]
    · have p4 : s^e ≤ s^4 := pow_le_pow_of_le_one hs.le h1 (by omega)
      have p' := coarseP.trans (mul_le_mul_of_nonneg_left p4 ha)
      have q' := coarseQ.trans (mul_le_mul_of_nonneg_left p4 hz)
      have f' : 0≤raw R μ s := measureReal_nonneg
      have g' : 0≤raw R ν s := measureReal_nonneg
      apply abs_le.mpr; constructor <;> dsimp only <;> nlinarith [mul_nonneg ha pow,
        mul_nonneg hz pow,
        mul_nonneg hu pow,mul_nonneg hv pow]
  · have zero {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {v a : ℝ} (L : C185Physical.LinearTail ρ v a)
        (s : ℝ) (h1 : s≤1) : raw R ρ s=0 := by
      have hb : ∀ᵐ x ∂(C185Collar.iid ρ I), ∀ i, x i ∈ Ioc (0:ℝ) 1 := ae_all_iff.mpr fun i =>
        (measurePreserving_eval (fun _ : I => ρ) i).quasiMeasurePreserving.ae L.supported
      have eq : cone R s =ᵐ[C185Collar.iid ρ I] (∅ : Set (I → ℝ)) := by
        filter_upwards [hb] with x hx
        constructor
        · intro h
          exact hp (profile_of_order fun i j hij => (h i j hij).trans_le
            (mul_le_of_le_one_left (hx j).1.le h1))
        · simp
      exact (measureReal_congr eq).trans measureReal_empty
    exact ⟨0,le_rfl,fun s _ h1 _ _ => by simp [zero H s h1,zero K s h1]⟩
end C185Grade
