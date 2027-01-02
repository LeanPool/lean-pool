/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Implicit

/-!
# Polar branch directions and vanishing orders
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division
open Real Angular.Cartesian
open Angular (Coeff mode wave radialPart harmonic q signed_path along base_endpoint)
variable {n : ℕ} {f : Form} {A : Fin n → Coeff} {j : Fin n}

/-- The unit vector of colatitude `s` and longitude `t` in the standard frame. -/
def poleRay (s t : ℝ) : Sphere :=
  ⟨coords.symm (polarPoint s t), by
    rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (sin s * cos t) ^ 2 + (sin s * sin t) ^ 2 + cos s ^ 2 = 1 ^ 2
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sin_sq_add_cos_sq, one_pow]⟩

/-- The spherical polar parametrization with pole `z` and angle measured in its tangent frame. -/
def ray (z : Sphere) (s t : ℝ) : Sphere :=
  move (axesRotation frames z).symm (poleRay s t)

theorem ray_zero (z : Sphere) (t : ℝ) : ray z 0 t = z := by
  apply Subtype.ext
  apply coords.injective
  change axesMap frames z (polarPoint 0 t) = _
  rw [show polarPoint 0 t = affine 0 by simp [polarPoint, affine], axes_pole]

/-- Value of a form in spherical polar coordinates centered at `z`. -/
def alongRay (f : Form) (z : Sphere) (s t : ℝ) := value f (ray z s t)
theorem ray_eval (f : Form) (z : Sphere) (s t : ℝ) :
    alongRay f z s t = eval (polarPoint s t) (Law.inFrame frames z f) := by
  rw [← axes_eval]; rfl

theorem sin_ne : ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 → sin s ≠ 0 := by
  filter_upwards [eventually_lt_nhds pi_pos, eventually_gt_nhds (neg_neg_of_pos pi_pos)]
    with s h₁ h₂ hs
  rcases hs.lt_or_gt with h|h
  · have hh := sin_pos_of_pos_of_lt_pi (neg_pos.mpr h) (by linarith)
    rw [sin_neg] at hh
    exact (neg_pos.mp hh).ne
  · exact (sin_pos_of_pos_of_lt_pi h h₁).ne'

variable {z : Sphere} {t : ℝ} {φ : ℝ → ℝ}

theorem graph_profile (h : Represents n (Law.inFrame frames z f) A) (hj : First A j) :
    Graph (alongRay f z) t φ ↔ Graph (profile A j) t φ := by
  have he : ∀ᶠ w in 𝓝 ((0 : ℝ), t), w.1 ≠ 0 →
      (alongRay f z w.1 w.2 = 0 ↔ profile A j w.1 w.2 = 0) := by
    filter_upwards [continuous_fst.continuousAt.eventually sin_ne] with w hw h₁
    rw [ray_eval, profile_eq h hj, mul_eq_zero, or_iff_right (pow_ne_zero _ (hw h₁))]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, (he.and h₃).mono fun _ hw hs =>
    (hw.1 hs).symm.trans (hw.2 hs)⟩, fun ⟨h₁, h₂, h₃⟩ =>
    ⟨h₁, h₂, (he.and h₃).mono fun _ hw hs => (hw.1 hs).trans (hw.2 hs)⟩⟩

theorem graph_tendsto {H : ℝ → ℝ → ℝ} (h : Graph H t φ) :
    Tendsto (fun s => (s, φ s)) (𝓝 0) (𝓝 (0, t)) := by
  apply Tendsto.prodMk_nhds tendsto_id
  rw [← h.1]
  exact h.2.1.continuousAt

theorem graph_solution {H : ℝ → ℝ → ℝ} (h : Graph H t φ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 → H s (φ s) = 0 :=
  ((graph_tendsto h).eventually h.2.2).mono fun _ hs hn => (hs hn).mpr rfl

theorem graph_unique {H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} (h : Graph H t φ) (k : Graph H t ψ) :
    φ =ᶠ[𝓝 0] ψ := by
  filter_upwards [(graph_tendsto k).eventually h.2.2, graph_solution k] with s hs hk
  by_cases hn : s = 0
  · rw [hn, h.1, k.1]
  exact (hs hn).mp (hk hn)

theorem graph_mode (h : Represents n (Law.inFrame frames z f) A) (hj : First A j) :
    (∃ φ, Graph (alongRay f z) t φ) ↔ mode (A j) (j.val + 1) t = 0 := by
  constructor
  · rintro ⟨φ, hφ⟩
    have hg := (graph_profile h hj).mp hφ
    have he : profile A j 0 t = 0 := by
      by_contra hn
      have hh := (graph_tendsto hg).eventually
        ((profile_cont A j).continuousAt.eventually_ne
          (show Function.uncurry (profile A j) (0, t) ≠ 0 from hn))
      obtain ⟨s, ⟨hs, hz⟩, hpos⟩ := (((hh.and (graph_solution hg)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
      exact hs (hz (show 0 < s from hpos).ne')
    rw [profile_zero hj] at he
    exact (mul_eq_zero.mp he).resolve_left (base_endpoint _ _)
  · intro ht
    obtain ⟨φ, hφ⟩ := graph_implicit hj ht
    exact ⟨φ, (graph_profile h hj).mpr hφ⟩

/-- Unoriented directions with a unique two-sided local graph of the nodal set.
The definition uses only solutions on the real sphere. -/
def Directions (f : Form) (z : Sphere) : Set ℝ :=
  {t | t ∈ Set.Ico (0 : ℝ) π ∧ ∃ φ, Graph (alongRay f z) t φ}

/-- Number of branch directions modulo a half turn at `z`, using `Nat.card`. -/
def branches (f : Form) (z : Sphere) := Nat.card (Directions f z)

theorem direction_set (hf : Harmonic n f) (hn : f ≠ 0) (hz : value f z = 0) :
    ∃ B : Finset ℝ, B.card = localOrder f z ∧ ∀ t, t ∈ B ↔ t ∈ Directions f z := by
  have hF := frame_harmonic frames z hf
  have hfn := frame_ne frames z hn
  obtain ⟨A, hA⟩ := represents_of_zero hF (by rwa [frame_value])
  obtain ⟨j, hj⟩ := first_exists hF hfn hA
  obtain ⟨B, hB, he⟩ := ray_set hj.1 (Nat.succ_pos j.val)
  refine ⟨B, hB.trans (order_first hF hfn hA hj).symm, fun t => ?_⟩
  rw [he, ← graph_mode hA hj]; rfl

theorem branches_order (hf : Harmonic n f) (hn : f ≠ 0) (hz : value f z = 0) :
    (Directions f z).Finite ∧ branches f z = localOrder f z := by
  obtain ⟨B, hB, he⟩ := direction_set hf hn hz
  have hh : Directions f z = (B : Set ℝ) := Set.ext fun t => (he t).symm
  unfold branches
  rw [hh, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact ⟨finite_toSet B, hB⟩

/-- Count each pair of real branches through a common zero once. -/
theorem gichev {g : Form} (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (SphereZero f g)] :
    2 * n ≤ ∑ᶠ z : SphereZero f g, branches f z.val * branches g z.val := by
  obtain ⟨hfn, hgn, _⟩ := harmonic_coprime hf hg hn
  have he (z : SphereZero f g) : branches f z.val * branches g z.val =
      localOrder f z.val * localOrder g z.val := by
    rw [(branches_order hf hfn z.property.1).2, (branches_order hg hgn z.property.2).2]
  simp only [he]
  exact sphere_order hn hf hg

end ForgetDB.Harmonics.Signed.Gichev
