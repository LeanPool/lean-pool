/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMetricDerivation. -/
module

public import LeanPool.LatticeDiracDerivation.Metric.OpticalBridge

/-! Two local material samples on the specified rotating orbit. -/

@[expose] public section

namespace LeanMetric.LocalTensor
open LeanDirac LeanGauge Filter Topology
noncomputable section

/-- Uses the material amplitude and its one-step phase ratio. The sampling
interval is a known calibration in native units. -/
def readClock (h : ℝ) (x y : ℂ) :=
  Real.sqrt (2 * (1 - (y/x).re) / h^2 - Complex.normSq x) / 19

theorem recover_radius {r p h : ℝ} (hp : p ≠ 0) (hh : h ≠ 0)
    {c : ℂ} (hc : unit c) :
    readClock h (c * p) (rotor h (massB r p) * (c * p)) = |r| / 19 := by
  have cn : c ≠ 0 := by intro e; simp [unit,e] at hc
  have norm : Complex.normSq c = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self,Complex.ofReal_one]
    exact hc
  have x : c*(p:ℂ) ≠ 0 := mul_ne_zero cn (by exact_mod_cast hp)
  rw [readClock,mul_div_cancel_right₀ _ x,map_mul,norm,one_mul]
  have mass : massB r p = r^2 + p^2 := by
    simp [massB,loadP,Complex.normSq_ofReal,pow_two]
  have eq : 2 * (1 - (rotor h (massB r p)).re) / h^2 - Complex.normSq p = r^2 := by
    rw [mass,rotor,Complex.normSq_ofReal]
    dsimp
    field_simp
    ring
  rw [eq,Real.sqrt_sq_eq_abs]

/-- Every location and every interval of the same exact orbit. -/
theorem clock_on_orbit {S : Type} [Fintype S] (G : C19Lattice S)
    {r p h : ℝ} (hp : p ≠ 0) (hh : h ≠ 0)
    (ha : admissible h (massA r p)) (hb : admissible h (massB r p)) (n : ℕ) (i : S) :
    let q := orbit (rotor h (massA r p)) (fun _ => rotor h (massB r p))
      (fun _ : S => r) (fun _ => p)
    q (n+2) = advance h (c19Bond G) (q n) (q (n+1)) ∧
    readClock h ((q n).psi i 2) ((q (n+1)).psi i 2) = |r| / 19 := by
  intro q
  refine ⟨uniform_orbit G r p h ha hb n, ?_⟩
  let b := rotor h (massB r p)
  have ub : unit b := (rotor_laws _ _ hb).1
  have hn : unit (b^n) := by
    unfold unit at *
    rw [star_pow,← mul_pow,ub,one_pow]
  change readClock h (b^n*p) (b^(n+1)*p) = _
  rw [pow_succ',mul_assoc]
  exact recover_radius hp hh hn

/-- At linear order the same longitudinal channel removes the carrier
rotation from the transverse material component of a single mode. -/
def readPhase (x y v w : ℂ) := (w * x) / (v * y)

theorem visible_row {r p h L w : ℝ} (hp : p ≠ 0) (rows : Rows r p h L w) :
    let b := rotor h (massB r p)
    ∃ U V : ℂ, U ≠ 0 ∧ V ≠ 0 ∧
      b * (circle w * V) = 2*V - star b * (star (circle w)*V) +
        (h:ℂ)^2 * (-(massB r p:ℂ)*V - L*((m22 r:ℂ)*V - mix r p*U)) ∧
      ∀ c : ℂ, c ≠ 0 →
        readPhase (c*p) (c*b*p) (c*V) (c*b*(circle w*V)) = circle w := by
  intro b
  obtain ⟨_,ub,U,V,hu,hv,_,eq⟩ := rows
  have bn : b ≠ 0 := by
    change unit b at ub
    intro e
    simp [unit,e] at ub
  refine ⟨U,V,hu,hv,eq,?_⟩
  intro c hc
  have pr : (p:ℂ) ≠ 0 := by exact_mod_cast hp
  unfold readPhase
  field_simp

end
end LeanMetric.LocalTensor
