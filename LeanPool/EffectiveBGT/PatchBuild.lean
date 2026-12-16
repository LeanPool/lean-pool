/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.PatchNil
public import LeanPool.EffectiveBGT.PatchGauge

/-! Resolution of a faithful chart model with a nilpotent quotient.
The dyadic radius estimates adapt the cyclic extension construction
in Embedding and LABuild of the constant-power reference. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset Local Local.Paths Local.Chart Local.Paths.Regular

variable {G : Type} {L : Local G} {A : Finset G} {K : Local.Budget} {D E : ℕ}

open Classical in
/-- The number of halvings allotted to construct the finite patch. -/
def depth (D : ℕ) := 128 * (D + 1) + 128 * (D + 1) * (D + 1) * (D + 1) + 34 * D + 24
open Classical in
/-- The starting regular radius divided by the allotted number of halvings. -/
def radius (D : ℕ) := ((1 : ℝ) / 1000) / 2 ^ depth D

open Classical in
theorem radius_pos (D : ℕ) : 0 < radius D := by unfold radius; positivity
open Classical in
theorem radius_small (D : ℕ) : radius D ≤ 1 / 1000 :=
  div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

open Classical in
theorem room (D : ℕ) : 2000 * Chart.growth D * radius D ≤ cutAt D := by
  rw [cutAt, spanAt, linearRadius, buffer, factorAt, ← pow_mul, ← pow_mul, div_div]
  rw [radius, depth, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have g : 2000 * Chart.growth D * (1 / 1000) ≤ 2 ^ 24 * 2 ^ (34 * D) := by
    linarith only [growth_le_pow D, growth_pos D]
  rw [← mul_div_right_comm, div_le_iff₀ (by positivity), one_mul]
  apply (mul_le_mul_of_nonneg_right g (by positivity)).trans
  simp only [← pow_add]
  exact two_pow_mono (by ring_nf; omega)

open Classical in
theorem build_full (h : L.Covered K A) (R : Regular L A K)
    (pack : (R.chart h).HalfPacking (2 ^ E)) :
    ∃ (H : Type) (_ : Group H) (P : Patch R (radius (2 * E)) H),
      Subgroup.upperCentralSeries P.W (2 * E) = ⊤ ∧ (∀ z : H, IsOfFinOrder z → z ∈ P.img 0) ∧
      ∀ {J : Type} [Group J] (v : G → J), Respects L Set.univ v →
        ∃ ψ : H →* J, ∀ x ∈ R.inner (20 * radius (2 * E)), ψ (P.f x) = v x := by
  let d := 2 * E
  have half := (R.chart h).dyadic_of_le_pow pack le_rfl
  obtain ⟨r, le, g, m, S, tower⟩ := Tower.construct_at (cut_small d) le_rfl half
  obtain ⟨H, gr, f, M⟩ := R.stage_model h tower le r 0 (zero_add _)
  have pd := radius_pos d
  have cheap : Chart.growth r * (10 * (20 * radius d)) ≤ cutAt d := by
    have e := mul_le_mul_of_nonneg_right (growth_mono le) pd.le
    linarith only [room d, e, mul_pos (growth_pos d) pd]
  have low := (le_mul_of_one_le_left (cut_pos d).le
    (one_le_pow₀ (by linarith [large_factor d] : 1 ≤ factorAt d) (n := r))).trans (threshold le)
  have small := (cut_small d).trans (linearRadius_small _)
  have lim : 20 * radius d ≤ cutAt d := by
    linarith only [mul_le_mul_of_nonneg_right (growth_one r) pd.le, cheap, pd]
  have part0 {x} (u : x ∈ R.inner (20 * radius d)) :
      x ∈ R.part (R.stage h S 0) (spanAt d r) := by
    refine ⟨R.mono (lim.trans low) u,?_⟩
    apply tower.tiny small
    change Chart.growth r * R.size _ ≤ _
    rw [R.size_pi h (R.mono (lim.trans (small.trans (by norm_num))) u)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u.2 (by norm_num))
      (growth_pos _).le).trans cheap
  let P : Patch R (radius d) H :=
    ⟨h, pd, radius_small d, f, M.hom.1,
      fun _ hx _ hy e => M.inj (part0 hx) (part0 hy) e, by
        intro x y z hx hy hz eq
        rw [← L.total_eq eq] at hz ⊢
        exact M.hom.2 (part0 hx) (part0 hy) (part0 hz)⟩
  have b := radius_budget le (cut_pos d) (cut_small d)
  have ok : Chart.growth r * (10 * (1 * radius d)) ≤ cutAt d :=
    (mul_le_mul_of_nonneg_left (by linarith : 10 * (1 * radius d) ≤ 10 * (20 * radius d))
      (growth_pos _).le).trans cheap
  have top := P.nil tower b.small ok
  refine ⟨H, gr, P, top_unique (top.ge.trans (Subgroup.upperCentralSeries_mono _ le)),?_,?_⟩
  · intro z hz
    obtain ⟨x, hx, _, e⟩ := M.torsion z hz
    exact P.mem.mpr ⟨x, by rwa [zero_mul], e⟩
  intro J gj v hv
  obtain ⟨ψ, eq⟩ := M.extend (threshold le) le_rfl v
    ⟨hv.1, fun _ _ _ => hv.2 trivial trivial trivial⟩
  have pos : 0 < factorAt d ^ r := pow_pos (by linarith [large_factor d]) _
  have fit : 20 * radius d ≤ spanAt d r / (factorAt d ^ r) := by
    apply lim.trans
    rw [le_div_iff₀ pos, mul_comm]
    exact threshold le
  exact ⟨ψ, fun x hx => eq _ ⟨R.mono fit hx, (part0 hx).2⟩⟩

open Classical in
theorem build (h : L.Covered K A) (R : Regular L A K)
    (pack : (R.chart h).HalfPacking (2 ^ E)) :
    ∃ (H : Type) (_ : Group H) (P : Patch R (radius (2 * E)) H),
      Subgroup.upperCentralSeries P.W (2 * E) = ⊤ := by
  obtain ⟨H, gr, P, top, _⟩ := build_full h R pack
  exact ⟨H, gr, P, top⟩

end BGT.Layers
