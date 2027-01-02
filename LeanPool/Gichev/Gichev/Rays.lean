/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Mode

/-!
# The rays of the leading angular mode
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division
open Real Angular.Cartesian
open Angular (Coeff mode wave radialPart harmonic q signed_path along base_endpoint)
variable {n : ℕ} {f : Form} {A : Fin n → Coeff} {j : Fin n}

/-- Encode the cosine and sine coefficients as a single complex number. -/
def coefficient (a : Coeff) : ℂ := ⟨a.a, a.b⟩
theorem coefficient_ne {a : Coeff} (ha : active a) : coefficient a ≠ 0 := by
  intro he
  rcases ha with h|h
  · exact h (congrArg Complex.re he)
  · exact h (congrArg Complex.im he)

theorem mode_phase (a : Coeff) (k : ℕ) (t : ℝ) :
    mode a k t = ‖coefficient a‖ * cos (k * t - (coefficient a).arg) := by
  rw [cos_sub, mul_add, mul_left_comm, mul_left_comm ‖coefficient a‖ (sin _),
    Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  simp [mode, coefficient, mul_comm]

/-- One angle per unoriented tangent line. -/
theorem ray_set {a : Coeff} (ha : active a) {k : ℕ} (hk : 0 < k) :
    ∃ B : Finset ℝ, B.card = k ∧ ∀ t, t ∈ B ↔ t ∈ Set.Ico (0 : ℝ) π ∧ mode a k t = 0 := by
  classical
  let c := (coefficient a).arg
  let b := -c / π - 1 / 2
  let θ (m : ℤ) := (c + (m + 1 / 2) * π) / (k : ℝ)
  let J := Finset.Ico ⌈b⌉ (⌈b⌉ + (k : ℤ))
  have hk' : 0 < (k : ℝ) := by positivity
  have hj (m : ℤ) : m ∈ J ↔ θ m ∈ Set.Ico (0 : ℝ) π := by
    rw [show J = Finset.Ico ⌈b⌉ (⌈b + (k : ℝ)⌉) by rw [Int.ceil_add_natCast],
      mem_Ico, Int.ceil_le, ← not_le, Int.ceil_le, not_le, Set.mem_Ico]
    unfold θ b
    rw [le_div_iff₀ hk', div_lt_iff₀ hk', sub_le_iff_le_add, div_le_iff₀ pi_pos,
      ← sub_lt_iff_lt_add, lt_sub_iff_add_lt, lt_div_iff₀ pi_pos]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith
  have hinj : Function.Injective θ := by
    intro m n he
    unfold θ at he
    have hh := (div_left_inj₀ hk'.ne').mp he
    have := mul_right_cancel₀ pi_pos.ne' (add_left_cancel hh)
    exact_mod_cast add_right_cancel this
  refine ⟨J.image θ, ?_, fun t => ?_⟩
  · rw [card_image_of_injective _ hinj, Int.card_Ico]
    omega
  · rw [mem_image, mode_phase, mul_eq_zero, or_iff_right (norm_ne_zero_iff.mpr (coefficient_ne ha)),
      cos_eq_zero_iff]
    constructor
    · rintro ⟨m, hm, rfl⟩
      refine ⟨(hj m).mp hm, m, ?_⟩
      change k * θ m - c = _
      unfold θ; rw [mul_div_cancel₀ _ hk'.ne']; ring
    · rintro ⟨ht, m, hm⟩
      have he : θ m = t := by
        apply (div_eq_iff hk'.ne').mpr
        unfold c; linarith
      exact ⟨m, (hj m).mpr (by rwa [he]), he⟩

end ForgetDB.Harmonics.Signed.Gichev
