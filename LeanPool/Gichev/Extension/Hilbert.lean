/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.TopFactor

/-!
# A dimension bound for multiples of two coprime forms
-/

@[expose] public section

noncomputable section
namespace Conic
open Finset MvPolynomial Module ForgetDB.Harmonics.Signed
open ForgetDB.Harmonics.Signed.Slice
variable {n d : ℕ} {f g : Form}

/-- Send a degree-`d` form `q` to the relation `(g * q, -(f * q))`. -/
def relationMap (d : ℕ) (f g : Form) :=
  (show slice d →ₗ[ℝ] Form × Form from {
    toFun := fun q => (g * q.val, -(f * q.val))
    map_add' := by intro x y; simp [mul_add, add_comm]
    map_smul' := by intro c x; simp
  })

theorem relations_bound (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hg' : g ≠ 0) (hfg : IsRelPrime f g) (hd : 2 * n ≤ d) :
    finrank ℝ (LinearMap.ker (mult d hf hg)) ≤ finrank ℝ (slice (d - 2 * n)) := by
  let L := relationMap (d - 2 * n) f g
  let S := LinearMap.ker (mult d hf hg)
  let A : S →ₗ[ℝ] Form × Form := {
    toFun := fun a => (a.val.1.val, a.val.2.val)
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl
  }
  have inj : Function.Injective A := by
    intro x y h
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)))
  have inc : ∀ a, A a ∈ LinearMap.range L := by
    rintro ⟨⟨a, b⟩, hab⟩
    have he : a.val * f + b.val * g = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hab)
    have hdiv : g ∣ a.val * f := ⟨-b.val, by linear_combination he⟩
    have hdiv' := hfg.symm.dvd_of_dvd_mul_right hdiv
    have ex : ∃ q : slice (d - 2 * n), a.val = g * q.val := by
      by_cases hz : a.val = 0
      · exact ⟨0, by simp [hz]⟩
      have ha := ((low_degree a.property).resolve_right hz).2
      obtain ⟨_, q, hq, _, heq⟩ := top_factor ha hz hdiv'
      rw [hg.totalDegree hg', homogeneousComponent_eq_self hg] at heq
      rw [hg.totalDegree hg', show d - n - n = d - 2 * n by omega] at hq
      exact ⟨⟨q, hq⟩, heq⟩
    obtain ⟨q, hq⟩ := ex
    refine ⟨q, Prod.ext hq.symm ?_⟩
    change -(f * q.val) = b.val
    apply mul_right_cancel₀ hg'
    rw [hq] at he
    linear_combination -he
  have hh : Function.Injective (A.codRestrict _ inc) := fun x y h => inj (congrArg Subtype.val h)
  exact (LinearMap.finrank_le_finrank_of_injective hh).trans (LinearMap.finrank_range_le L)

theorem hilbert_bound (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hg' : g ≠ 0) (hfg : IsRelPrime f g) (hd : 2 * n ≤ d) :
    finrank ℝ (slice d) ≤ finrank ℝ (LinearMap.range (mult d hf hg)) + n * n := by
  have h₁ := relations_bound hf hg hg' hfg hd
  have h₂ := (mult d hf hg).finrank_range_add_finrank_ker
  have hd' : n ≤ d := by omega
  rw [finrank_prod,
    show finrank ℝ (low n d) = finrank ℝ (slice (d - n)) by rw [low, ite_eq_left hd']] at h₂
  have d0 := slice_dimension d
  have d1 := slice_dimension (d - n)
  have d2 := slice_dimension (d - 2 * n)
  have eq : (d + 1) * (d + 2) + (d - 2 * n + 1) * (d - 2 * n + 2) =
      2 * ((d - n + 1) * (d - n + 2)) + 2 * (n * n) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [show 2 * n + r - n = n + r by omega, show 2 * n + r - 2 * n = r by omega]
    ring
  omega
end Conic
end
