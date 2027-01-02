/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Separation

/-!
# Counting zeros on a latitude circle
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division
open Real Angular.Cartesian
open Angular (Coeff mode wave radialPart harmonic q signed_path along base_endpoint)
variable {n : ℕ} {f : Form} {A : Fin n → Coeff} {j : Fin n}

variable {z : Sphere}

theorem north_coord (z w : Sphere) :
    coords (axesRotation frames z w.val) 2 = inner ℝ z.val w.val := by
  let B := frameBasis _ (frames.ortho z)
  have he := B.repr_apply_apply w.val 2
  rw [show ⇑B = frames.axis z from frameBasis_eq _ _, frames.north] at he
  exact he

theorem ray_height (z : Sphere) (s t : ℝ) :
    inner ℝ z.val (ray z s t).val = cos s := by
  rw [← north_coord, ray_coords]; rfl

theorem height_ray {s : ℝ} (hs : 0 < sin s) {w : Sphere}
    (h : inner ℝ z.val w.val = cos s) :
    ∃ t ∈ Set.Icc (-π) π, w = ray z s t := by
  let v := move (axesRotation frames z) w
  have he : v.val 2 = cos s := (north_coord z w).trans h
  let c : ℂ := ⟨v.val 0, v.val 1⟩
  have hv := unit_coordinates v
  rw [he] at hv
  have hc : ‖c‖ = sin s := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change √(v.val 0 * v.val 0 + v.val 1 * v.val 1) = sin s
    rw [show v.val 0 * v.val 0 + v.val 1 * v.val 1 = sin s ^ 2 by nlinarith [sin_sq_add_cos_sq s],
      sqrt_sq hs.le]
  refine ⟨c.arg, ⟨(Complex.neg_pi_lt_arg c).le, Complex.arg_le_pi c⟩, ?_⟩
  apply Subtype.ext
  apply (axesRotation frames z).injective
  apply coords.injective
  rw [ray_coords]
  funext i
  fin_cases i
  · exact (Complex.norm_mul_cos_arg c).symm.trans (by rw [hc]; rfl)
  · exact (Complex.norm_mul_sin_arg c).symm.trans (by rw [hc]; rfl)
  · exact he

/-- Nodal points at the latitude cut out by the inner product with the pole `z`. -/
def circleZeros (f : Form) (z : Sphere) (s : ℝ) : Set Sphere :=
  {w | value f w = 0 ∧ inner ℝ z.val w.val = cos s}

theorem halfArc_mem [Finite (Directions f z)] (φ : Directions f z → ℝ → ℝ)
    (hg : ∀ i, Graph (alongRay f z) i.val (φ i)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, s ≠ 0 → halfArc φ s i ∈ circleZeros f z s := by
  apply eventually_all.mpr
  rintro ⟨i, b⟩
  have hc : Tendsto (side b) (𝓝 0) (𝓝 0) := by
    cases b
    · change Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0)
      simpa using (continuous_neg.tendsto (0 : ℝ))
    · exact tendsto_id
  filter_upwards [hc.eventually (graph_solution (hg i))] with s h hs
  refine ⟨h (by cases b <;> simp [side, hs]), ?_⟩
  unfold halfArc
  rw [ray_height]
  cases b <;> simp [side]

/-- At every small positive geodesic distance the complete zero set on the
circle is parametrized bijectively by one point per side per nodal line. -/
theorem full_cover (hf : Harmonic n f) (hn : f ≠ 0) (hz : value f z = 0) :
    ∃ φ : Directions f z → ℝ → ℝ,
      (∀ i, Graph (alongRay f z) i.val (φ i)) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), Function.Injective (halfArc φ s) ∧
        Set.range (halfArc φ s) = circleZeros f z s := by
  let : Finite (Directions f z) := (branches_order hf hn hz).1
  choose φ hg using fun i : Directions f z => i.property.2
  obtain ⟨A, hA⟩ := represents_of_zero (frame_harmonic frames z hf) (by rwa [frame_value])
  obtain ⟨j, hj⟩ := first_exists (frame_harmonic frames z hf) (frame_ne _ _ hn) hA
  refine ⟨φ, hg, ?_⟩
  filter_upwards [(separation φ hg).filter_mono nhdsWithin_le_nhds,
    (halfArc_mem φ hg).filter_mono nhdsWithin_le_nhds,
    (ray_cover hA hj φ hg).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds pi_pos).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with s hi hm he hπ hpos
  have h : 0 < s := hpos
  refine ⟨hi h.ne', Set.Subset.antisymm (by rintro _ ⟨i, rfl⟩; exact hm i h.ne') ?_⟩
  rintro w ⟨hw, hh⟩
  obtain ⟨t, ht, rfl⟩ := height_ray (sin_pos_of_pos_of_lt_pi h hπ) hh
  obtain ⟨i, hi|hi⟩ := he t ht h.ne' hw
  · exact ⟨(i, true), hi.symm⟩
  · exact ⟨(i, false), hi.symm⟩

theorem circle_card (hf : Harmonic n f) (hn : f ≠ 0) (hz : value f z = 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), (circleZeros f z s).Finite ∧
      Nat.card (circleZeros f z s) = 2 * localOrder f z := by
  obtain ⟨hfin, he⟩ := branches_order hf hn hz
  let : Finite (Directions f z) := hfin
  obtain ⟨φ, _, hh⟩ := full_cover hf hn hz
  filter_upwards [hh] with s hs
  rw [← hs.2, ← Nat.card_congr (Equiv.ofInjective _ hs.1), Nat.card_prod,
    ← he, branches, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]
  exact ⟨Set.finite_range _, rfl⟩

end ForgetDB.Harmonics.Signed.Gichev
