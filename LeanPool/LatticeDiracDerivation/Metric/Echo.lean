/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMetricDerivation. -/
module

public import LeanPool.LatticeDiracDerivation.Metric.MaterialClock

/-! A local C19 return on the same trajectory as the material clock. -/

@[expose] public section

namespace LeanMetric.Echo
open LeanGauge LeanDirac LocalTensor
noncomputable section
variable {S : Type} [DecidableEq S] (G : C19Lattice S) (x : S)

/-- Twice the incoming bond weight from the launch site, excluding self-links. -/
def link (i : S) : ℝ :=
  if i = x then 0 else
    2 * ∑ n, if G.neighbor i n = x then c19Weight n else 0

/-- Weighted two-step return coefficient at the launch site. -/
def gain : ℝ :=
  2 * ∑ n, c19Weight n * link G x (G.neighbor x n)

theorem reached (d : C19Neighbor) (h : G.neighbor x d ≠ x) :
    0 < link G x (G.neighbor x d) := by
  rw [link,ite_eq_right h]
  apply mul_pos (by norm_num)
  apply Finset.sum_pos'
  · intro n _
    split
    · exact (c19_weight_positive n).le
    · exact le_rfl
  exact ⟨c19Reverse d,Finset.mem_univ _,by
    rw [ite_eq_left (G.neighbor_reverse x d)];exact c19_weight_positive _⟩

theorem gain_pos (d : C19Neighbor) (h : G.neighbor x d ≠ x) : 0 < gain G x := by
  apply mul_pos (by norm_num : (0:ℝ) < 2)
  apply Finset.sum_pos'
  · intro n _
    by_cases e : G.neighbor x n = x
    · simp [e,link]
    exact (mul_pos (c19_weight_positive n) (reached G x n e)).le
  exact ⟨d,Finset.mem_univ _,mul_pos (c19_weight_positive d) (reached G x d h)⟩

/-- Complex profile supported at a single site. -/
def spot (z : ℂ) (i : S) := if i = x then z else 0

theorem outward (z : ℂ) {i : S} (hi : i ≠ x) :
    lap G (spot x z) i = link G x i * z := by
  rw [lap,link,ite_eq_right hi]
  push_cast
  rw [mul_assoc,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  by_cases b : G.neighbor i n = x <;> simp [spot,hi,b]

theorem inward (z : ℂ) :
    lap G (fun i => (link G x i : ℂ) * z) x = (gain G x : ℂ) * z := by
  rw [lap,gain]
  push_cast
  rw [mul_assoc,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  simp [show link G x x = 0 by simp [link],mul_assoc]

variable [Fintype S]

omit [DecidableEq S] in
theorem reverse (h : ℝ) (a b : State S) :
    advance h (c19Bond G) (advance h (c19Bond G) b a) a = b := by
  cases b
  dsimp only [advance]
  congr 1 <;> funext i j <;> ring

variable (r p h : ℝ) (z : ℂ)

/-- Rotated first amplitude of the unperturbed background. -/
def phaseR := rotor h (massA r p) * (r : ℂ)

/-- Rotated second amplitude of the unperturbed background. -/
def phaseP := rotor h (massB r p) * (p : ℂ)

/-- Uniform reference orbit with the two material phases. -/
def base (n : ℕ) : State S :=
  orbit (rotor h (massA r p)) (fun _ => rotor h (massB r p))
    (fun _ => r) (fun _ => p) n

/-- Background with a common localized perturbation of the two amplitudes. -/
def launch : State S :=
  fields (fun _ => r) (fun _ => p) (spot x (r*z)) (spot x (p*z))

/-- Amplitude carried from the launch site to a neighboring site. -/
def outgoing (i : S) := (link G x i : ℂ) * ((h : ℂ) ^ 2 * r * z)

/-- Next field layer containing the outward response. -/
def front : State S :=
  fields (fun _ => phaseR r p h) (fun _ => phaseP r p h) (outgoing G x r h z) 0

/-- Initial velocity by reversal, with support verified below. -/
def prior := advance h (c19Bond G) (front G x r p h z) (launch x r p z)

/-- Field layer reached by advancing the launch and its outgoing response. -/
def back := advance h (c19Bond G) (launch x r p z) (front G x r p h z)

theorem launched :
    advance h (c19Bond G) (prior G x r p h z) (launch x r p z) = front G x r p h z :=
  reverse G h _ _

/-- Both input layers equal the unperturbed rotating history off the launch site. -/
theorem localOnly {i : S} (hi : i ≠ x) :
    let old := advance h (c19Bond G) (base (S := S) r p h 1) (base r p h 0)
    (prior G x r p h z).psi i = old.psi i ∧ (prior G x r p h z).chi i = old.chi i ∧
    (launch x r p z).psi i = (base r p h 0).psi i ∧
    (launch x r p z).chi i = (base r p h 0).chi i := by
  have az : area (fun _ : S => (r:ℂ)) (fun _ => (p:ℂ)) (spot x (r*z)) (spot x (p*z)) = 0 := by
    funext y
    by_cases e : y = x <;> simp [area,spot,e]; ring
  have lap0 : lap G 0 i = 0 := by simp [lap]
  have eq : area (fun _ : S => (r:ℂ)) (fun _ => (p:ℂ)) 0 0 = 0 := by funext; simp [area]
  have off (a : ℂ) : spot x a i = 0 := ite_eq_right hi
  dsimp only [prior,base,orbit,launch,front,advance]
  simp only [pow_zero,one_mul,pow_one,native,push,az,eq]
  refine ⟨?_,?_,?_,?_⟩ <;> funext j <;> fin_cases j <;>
    simp [fields,off,phaseR,phaseP,outgoing,lap0,outward G x _ hi]
  ring

theorem reflected :
    (back G x r p h z).chi x 0 + (launch x r p z).chi x 0 =
    (h : ℂ) ^ 4 * gain G x * r * z *
      (1 + phaseP r p h * star (phaseP r p h) / 361) := by
  have ax : area (fun _ : S => phaseR r p h) (fun _ => phaseP r p h)
      (outgoing G x r h z) 0 =
      fun i => (link G x i : ℂ) * ((h:ℂ)^2 * r * z * phaseP r p h) := by
    funext y
    simp [area,outgoing,mul_assoc]
  have zero : outgoing G x r h z x = 0 := by simp [outgoing,link]
  have l : lap G (outgoing G x r h z) x =
      (gain G x : ℂ) * ((h:ℂ)^2 * r * z) := inward G x _
  unfold back advance front
  rw [native]
  simp only [push,ax]
  simp [fields,zero,inward,l]
  ring

theorem clock_return (hp : p ≠ 0) (hh : h ≠ 0)
    (ha : admissible h (massA r p)) (hb : admissible h (massB r p)) :
    let a := launch x r p z
    let b := front G x r p h z
    let c := back G x r p h z
    (∀ i, readClock h (a.psi i 2) (b.psi i 2) = |r|/19) ∧
    readClock h (b.psi x 2) (c.psi x 2) = |r|/19 := by
  have q0 (i : S) : (launch x r p z).psi i 2 = (base r p h 0).psi i 2 := by
    simp [launch,base,orbit,fields]
  have q1 (i : S) : (front G x r p h z).psi i 2 = (base r p h 1).psi i 2 := by
    simp [front,base,orbit,fields,phaseP]
  have q2 : (back G x r p h z).psi x 2 = (base r p h 2).psi x 2 := by
    have b : base (S := S) r p h 2 = advance h (c19Bond G) (base r p h 0) (base r p h 1) :=
      uniform_orbit G r p h ha hb 0
    have zero : outgoing G x r h z x = 0 := by simp [outgoing,link]
    rw [b]
    dsimp only [back,base,orbit,front,advance]
    simp only [native,push]
    simp [fields,launch,zero,phaseP,phaseR]
  dsimp only
  simp only [q0,q1,q2]
  exact ⟨fun i => (clock_on_orbit G hp hh ha hb 0 i).2,(clock_on_orbit G hp hh ha hb 1 x).2⟩

/-- An adjacent material receiver sees a nonzero transverse arrival. The
emitter's next sample, with its known two-layer memory removed, has a
nonzero contribution from the return paths. Both clock readings use Psi. -/
theorem twoLegs (d : C19Neighbor) (hd : G.neighbor x d ≠ x)
    (hr : r ≠ 0) (hp : p ≠ 0) (hh : h ≠ 0) (hz : z ≠ 0)
    (ha : admissible h (massA r p)) (hb : admissible h (massB r p)) :
    let a := launch x r p z
    let b := front G x r p h z
    let c := back G x r p h z
    let y := G.neighbor x d
    advance h (c19Bond G) (prior G x r p h z) a = b ∧
    advance h (c19Bond G) a b = c ∧
    a.chi y 0 = 0 ∧ b.chi y 0 ≠ 0 ∧ b.chi x 0 = 0 ∧
    c.chi x 0 + a.chi x 0 ≠ 0 ∧
    readClock h (a.psi y 2) (b.psi y 2) = |r|/19 ∧
    readClock h (b.psi x 2) (c.psi x 2) = |r|/19 := by
  have times := clock_return G x r p h z hp hh ha hb
  refine ⟨launched G x r p h z,rfl,?_,?_,?_,?_,times.1 _,times.2⟩
  · simp [launch,fields,spot,hd]
  · simp [front,fields,outgoing,(reached G x d hd).ne',hh,hr,hz]
  · simp [front,fields,outgoing,link]
  · rw [reflected]
    have nz (w : ℂ) : 1 + w * star w / 361 ≠ 0 := by
      intro e
      have a := congrArg Complex.re e
      simp [Complex.mul_re,Complex.div_ofNat_re] at a
      nlinarith [sq_nonneg w.re, sq_nonneg w.im]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 4 (by exact_mod_cast hh)) (by exact_mod_cast (gain_pos G x d hd).ne'))
      (by exact_mod_cast hr)) hz) (nz _)

theorem allowed : admissible (1 / 19) (massA 19 1) ∧ admissible (1 / 19) (massB 19 1) := by
  norm_num [admissible,massA,massB,loadR,loadP,radial,Complex.normSq_apply]

end
end LeanMetric.Echo
