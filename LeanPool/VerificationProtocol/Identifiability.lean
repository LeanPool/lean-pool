/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.VerificationProtocol.Basic

/-!
# Identifiability and the anti-fitting fence

Candidate model only. Claims only what Lean proves.

A parameter is identifiable from an observation when equal
observations force equal parameters. When it is not, hitting
a target by choosing the parameter afterwards is fitting,
not derivation: the verification paper's FIT status. This
module proves the exact boundary in the model forms the
declared gates use. A single product observation identifies
neither factor, and its level set is exactly a rescaling
orbit. One affine observation identifies neither slope nor
intercept; two observations at distinct inputs identify
both, with explicit inverse formulas, and distinctness of
the inputs is also necessary. A squared observation
identifies a quantity only up to sign. Strictly monotone
readouts do identify. Fixing one factor of a product, by an
independent derivation, is exactly what restores
identifiability of the other.

No claim is made that any declared theory quantity is
identified in nature; these are statements about what a
given observation form can and cannot decide.
-/

namespace LeanPool.VerificationProtocol

public section

/-- A readout identifies its parameter when equal readouts
force equal parameters. -/
@[expose] def Identifies {α β : Type} (f : α → β) : Prop :=
  ∀ a b : α, f a = f b → a = b

theorem identifies_id {α : Type} : Identifies (fun a : α => a) :=
  fun _ _ h => h

/-- Identifiability composes: a chain of identifying
readouts identifies. The converse direction is the fence:
if a composite identifies, the first readout already did,
so no later processing can create identification that the
first observation did not contain. -/
theorem identifies_comp {α β γ : Type} {f : α → β} {g : β → γ}
    (hf : Identifies f) (hg : Identifies g) :
    Identifies (fun a => g (f a)) :=
  fun a b h => hf a b (hg (f a) (f b) h)

theorem identifies_of_comp {α β γ : Type} {f : α → β}
    {g : β → γ} (h : Identifies (fun a => g (f a))) :
    Identifies f :=
  fun a b hab => h a b (by show g (f a) = g (f b); rw [hab])

/-- A strictly monotone rational readout identifies its
input. -/
theorem identifies_of_strictMono {f : Rat → Rat}
    (h : ∀ a b : Rat, a < b → f a < f b) : Identifies f := by
  intro a b hab
  by_cases he : a = b
  · exact he
  · rcases (Rat.le_total (a := a) (b := b)) with hle | hle
    · have hlt : a < b := by grind
      have := h a b hlt; grind
    · have hlt : b < a := by grind
      have := h b a hlt; grind

/-- An affine readout with nonzero slope identifies; with
zero slope it identifies nothing. The slope being derived
nonzero is the whole content. -/
theorem affine_readout_identifies_iff {a b : Rat} :
    Identifies (fun x : Rat => a * x + b) ↔ a ≠ 0 := by
  constructor
  · intro h ha
    have h1 := h 0 1 (by rw [ha]; grind)
    grind
  · intro ha x y hxy
    have h1 : a * x = a * y := by grind
    have h2 := congrArg (fun t => t / a) h1
    have e1 : a * x / a = x := by grind
    have e2 : a * y / a = y := by grind
    grind

/-! ## The product model: one observation, two factors -/

/-- Product readout: the observation sees only `a * b`. This
is the shape of every coupling-times-amplitude gate. -/
@[expose] def productObs (a b : Rat) : Rat := a * b

/-- Anti-fitting fence: any target is hit exactly by
choosing either factor after the fact, whenever the other
factor is nonzero. Matching a target this way carries no
evidence; it is the FIT status of the verification paper,
proved rather than asserted. -/
theorem any_target_reachable_by_fitting
    (target a b : Rat) (ha : a ≠ 0) (hb : b ≠ 0) :
    productObs a (target / a) = target
      ∧ productObs (target / b) b = target := by
  unfold productObs
  constructor <;> grind

/-- The product observation does not identify the pair:
distinct parameter pairs give the same observation, at
every nonzero observation value. -/
theorem product_not_identifiable {y : Rat} (hy : y ≠ 0) :
    ∃ a₁ b₁ a₂ b₂ : Rat,
      productObs a₁ b₁ = y ∧ productObs a₂ b₂ = y
        ∧ (a₁ ≠ a₂ ∧ b₁ ≠ b₂) := by
  refine ⟨1, y, 2, y / 2, ?_, ?_, by grind, ?_⟩
  · unfold productObs; grind
  · unfold productObs; grind
  · intro h
    have : y = 0 := by grind
    exact hy this

/-- Rescaling one factor up and the other down leaves the
product observation unchanged: the scale degeneracy. -/
theorem product_rescale_invariant (a b c : Rat) (hc : c ≠ 0) :
    productObs (c * a) (b / c) = productObs a b := by
  unfold productObs; grind

/-- The level set of a nonzero product observation is
exactly one rescaling orbit: any two pairs with the same
nonzero product differ by a single rescaling. So the
degeneracy is completely described, not merely exhibited;
one independent fixing of either factor, and nothing
weaker, breaks it. -/
theorem product_level_set_is_rescaling_orbit
    (a₁ b₁ a₂ b₂ : Rat)
    (h : productObs a₁ b₁ = productObs a₂ b₂)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    ∃ c : Rat, c ≠ 0 ∧ a₂ = c * a₁ ∧ b₂ = b₁ / c := by
  refine ⟨a₂ / a₁, by grind, by grind, ?_⟩
  unfold productObs at h
  have e : b₁ / (a₂ / a₁) = b₁ * a₁ / a₂ := by grind
  rw [e]
  have h2 : b₁ * a₁ = a₂ * b₂ := by grind
  have h3 := congrArg (fun t => t / a₂) h2
  have e1 : a₂ * b₂ / a₂ = b₂ := by grind
  grind

/-- Fixing one factor by an independent input identifies
the other exactly: with `a` known nonzero, the observation
determines `b = y / a`, and every `b` is attained. This is
what a derivation of one factor would buy, stated as the
exact conditional it is. -/
theorem product_identifies_second_given_first
    {a : Rat} (ha : a ≠ 0) :
    Identifies (fun b : Rat => productObs a b)
      ∧ ∀ y : Rat, productObs a (y / a) = y := by
  constructor
  · intro x y hxy
    unfold productObs at hxy
    have h2 := congrArg (fun t => t / a) hxy
    have e1 : a * x / a = x := by grind
    have e2 : a * y / a = y := by grind
    grind
  · intro y; unfold productObs; grind

theorem product_identifies_first_given_second
    {b : Rat} (hb : b ≠ 0) :
    Identifies (fun a : Rat => productObs a b)
      ∧ ∀ y : Rat, productObs (y / b) b = y := by
  constructor
  · intro x y hxy
    unfold productObs at hxy
    have h2 := congrArg (fun t => t / b) hxy
    have e1 : x * b / b = x := by grind
    have e2 : y * b / b = y := by grind
    grind
  · intro y; unfold productObs; grind

/-- A zero product observation identifies even less: it is
consistent with either factor vanishing and the other being
arbitrary, so a null result bounds the product and neither
factor alone. -/
theorem product_zero_ambiguity :
    (∀ b : Rat, productObs 0 b = 0)
      ∧ (∀ a : Rat, productObs a 0 = 0)
      ∧ ¬ Identifies (fun b : Rat => productObs 0 b) := by
  refine ⟨fun b => by unfold productObs; grind,
    fun a => by unfold productObs; grind, ?_⟩
  intro h
  have h1 := h 0 1 (by unfold productObs; grind)
  grind

/-! ## The affine model: one observation versus two -/

/-- Affine readout at input `x`: slope and intercept enter
one observation only through `a * x + b`. -/
@[expose] def affineObs (a b x : Rat) : Rat := a * x + b

/-- One affine observation does not identify slope and
intercept: for every input, distinct pairs give the same
observation. A single gate of affine form therefore cannot
separate a coupling from an offset. -/
theorem affine_one_observation_not_identifiable (x y : Rat) :
    ∃ a₁ b₁ a₂ b₂ : Rat,
      affineObs a₁ b₁ x = y ∧ affineObs a₂ b₂ x = y
        ∧ a₁ ≠ a₂ := by
  refine ⟨0, y, 1, y - x, ?_, ?_, by grind⟩
  · unfold affineObs; grind
  · unfold affineObs; grind

/-- Slope recovered from two affine observations. -/
@[expose] def slopeOf (x₁ y₁ x₂ y₂ : Rat) : Rat :=
  (y₂ - y₁) / (x₂ - x₁)

/-- Intercept recovered from two affine observations. -/
@[expose] def interceptOf (x₁ y₁ x₂ y₂ : Rat) : Rat :=
  y₁ - slopeOf x₁ y₁ x₂ y₂ * x₁

/-- Two affine observations at distinct inputs identify
slope and intercept, with explicit inverse formulas, and
distinctness is necessary: at equal inputs the two
observations are one observation repeated. This is the
exact design requirement for separating a coupling from an
offset: vary the input, or the gate cannot decide. -/
theorem two_observations_identify_affine
    (x₁ x₂ : Rat) :
    (∀ a b : Rat, x₁ ≠ x₂ →
      slopeOf x₁ (affineObs a b x₁) x₂ (affineObs a b x₂) = a
        ∧ interceptOf x₁ (affineObs a b x₁) x₂
            (affineObs a b x₂) = b)
      ∧ (x₁ = x₂ → ∃ a₁ b₁ a₂ b₂ : Rat, a₁ ≠ a₂
          ∧ affineObs a₁ b₁ x₁ = affineObs a₂ b₂ x₁
          ∧ affineObs a₁ b₁ x₂ = affineObs a₂ b₂ x₂) := by
  constructor
  · intro a b hx
    unfold slopeOf interceptOf affineObs
    have hd : x₂ - x₁ ≠ 0 := by grind
    constructor
    · have e : (a * x₂ + b - (a * x₁ + b)) = a * (x₂ - x₁) := by
        grind
      rw [e]; grind
    · unfold slopeOf
      have e : (a * x₂ + b - (a * x₁ + b)) = a * (x₂ - x₁) := by
        grind
      rw [e]
      have e2 : a * (x₂ - x₁) / (x₂ - x₁) = a := by grind
      rw [e2]; grind
  · intro hx
    refine ⟨0, 0, 1, -x₁, by grind, ?_, ?_⟩
    · unfold affineObs; grind
    · unfold affineObs; rw [← hx]; grind

/-- The difference channel of two affine observations sees
only the slope times the input gap: a constant offset is
invisible to differences, however many bins are taken at
the same input. -/
theorem affine_difference_invisible_offset
    (a b x₁ x₂ : Rat) :
    affineObs a b x₂ - affineObs a b x₁ = a * (x₂ - x₁) := by
  unfold affineObs; grind

theorem affine_difference_zero_of_equal_inputs
    (a b x : Rat) :
    affineObs a b x - affineObs a b x = 0 := by grind

/-- Sum and difference channels together identify a pair;
either channel alone does not. Two independent readouts
are the minimum design for two unknowns of this form. -/
theorem sum_difference_identifies (u v : Rat) :
    ∃ p q : Rat, p + q = u ∧ p - q = v
      ∧ ∀ p' q' : Rat, p' + q' = u → p' - q' = v
          → p' = p ∧ q' = q := by
  refine ⟨(u + v) / 2, (u - v) / 2, by grind, by grind, ?_⟩
  intro p' q' h1 h2
  constructor <;> grind

theorem sum_alone_not_identifiable (u : Rat) :
    ∃ p₁ q₁ p₂ q₂ : Rat, p₁ + q₁ = u ∧ p₂ + q₂ = u
      ∧ p₁ ≠ p₂ :=
  ⟨0, u, 1, u - 1, by grind, by grind, by grind⟩

/-! ## Sign ambiguity and even readouts -/

/-- A squared observation identifies its input only up to
sign, exactly: equal squares iff equal or opposite. Any
gate reading only a squared quantity has a two-fold sign
degeneracy that no precision improvement removes. -/
theorem square_identifies_up_to_sign {x y : Rat} :
    x * x = y * y ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have h1 : (x - y) * (x + y) = 0 := by grind
    rcases Rat.mul_eq_zero.mp h1 with h2 | h2
    · left; grind
    · right; grind
  · intro h
    rcases h with rfl | rfl <;> grind

theorem square_not_identifiable :
    ¬ Identifies (fun x : Rat => x * x) := by
  intro h
  have h1 := h 1 (-1) (by grind)
  grind

/-- Absolute-value readout has the same sign degeneracy. -/
theorem absRat_identifies_up_to_sign {x y : Rat} :
    absRat x = absRat y ↔ x = y ∨ x = -y := by
  unfold absRat
  split <;> split <;> grind

/-! ## Fitting versus derivation, as a decision statement -/

/-- If a model form can hit every target by choice of a
parameter, then the observation "the model hits the target"
is true for every target and therefore distinguishes
nothing: the same statement holds for a target and for any
other value. Evidence requires a form that can fail. -/
theorem reachable_everything_distinguishes_nothing
    {model : Rat → Rat}
    (h : ∀ target : Rat, ∃ θ : Rat, model θ = target)
    (t₁ t₂ : Rat) :
    (∃ θ : Rat, model θ = t₁) ∧ (∃ θ : Rat, model θ = t₂) :=
  ⟨h t₁, h t₂⟩

/-- A locked prediction is the opposite design: with the
parameter fixed before the comparison, the pass set is a
proper interval around the prediction, and observations
outside it fail. The width of the pass set is exactly
`2 * k * sigma`, so the gate's power to fail is quantified
by the declared precision, not by rhetoric. -/
theorem locked_prediction_pass_set
    {pred sigma k : Rat} (hs : 0 < sigma) (hk : 0 ≤ k) :
    (∀ obs : Rat, Passes pred obs sigma k
      ↔ InInterval (pred - k * sigma) (pred + k * sigma) obs)
      ∧ intervalWidth (pred - k * sigma) (pred + k * sigma)
          = 2 * (k * sigma)
      ∧ Fails pred (pred + k * sigma + sigma) sigma k := by
  refine ⟨fun obs => ?_, by unfold intervalWidth; grind, ?_⟩
  · unfold Passes discrepancy InInterval
    rw [absRat_le_iff]
    constructor <;> intro h <;> grind
  · unfold Fails discrepancy
    have e : pred + k * sigma + sigma - pred
        = (k + 1) * sigma := by grind
    rw [e, absRat_of_nonneg (by
      apply Rat.mul_nonneg _ (Rat.le_of_lt hs); grind)]
    have h1 : k * sigma < (k + 1) * sigma := by
      have h2 : (k + 1) * sigma = k * sigma + sigma := by grind
      grind
    exact h1

end

end LeanPool.VerificationProtocol
