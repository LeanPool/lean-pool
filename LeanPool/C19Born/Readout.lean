/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Born.Dynamics
public import LeanPool.C19Born.Spin

/-! # Charge conservation and a face intensity analyzer -/

@[expose] public section

noncomputable section
namespace C19Pauli.Receiver
open LeanEinstein.V37Substrate
open LeanDirac (UniformCell2)

/-- Axial reference field. -/
def axial : C3 := fun j => if j = 2 then 19 else 0

/-- Two transverse components. -/
def transverse (p : C3) : UniformCell2 := fun j => p (Fin.castAdd 1 j)

end C19Pauli.Receiver

namespace C19Born.Live
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open C19Pauli C19Born.Angles
open LeanDirac (UniformCell2 uniformCell2Density)
open scoped ComplexConjugate

/-- Common transverse direction, arbitrary complex amplitude and live χ. -/
def flat (v : UniformCell2) (a : ℂ) (c : C3) : Field :=
  ⟨fun _ => Action.lift2 (fun j => a * v j), fun _ => c⟩

private theorem constant_lap (c : C3) (x : CubicSite) :
    lap (fun _ => c) x = 0 := by
  funext j
  simp [lap, scalarC19Laplacian]

theorem closes (h : ℝ) (v : UniformCell2) (a b : ℂ) (c d : C3) :
    ∃ (k : ℝ) (e : C3), next h (flat v a c) (flat v b d) = flat v (k * b - a) e := by
  let k := 2 - h ^ 2 * (density d + density ((flat v b d).psi 0))
  have ha (x) : areaLap (flat v b d) x = 0 := constant_lap _ _
  have hc (x) : lap (flat v b d).chi x = 0 := constant_lap _ _
  refine ⟨k, (next h (flat v a c) (flat v b d)).chi 0, ?_⟩
  apply (State.mk.injEq ..).mpr
  constructor
  · funext x j
    simp only [gradP, ha]
    fin_cases j <;> simp [advance, k, flat, adj,
      LeanDirac.c3Add, c3ScaleReal, LeanDirac.c3ScaleReal, Action.lift2] <;> ring
  · funext x
    change advance h _ _ (gradC (flat v b d) x) =
      advance h c d (gradC (flat v b d) 0)
    simp only [gradC, ha, hc]
    rfl

/-- Signed area of two consecutive complex amplitudes. -/
def turn (a b : ℂ) : ℝ := -(b * conj a).im

theorem preserves (k : ℝ) (a b : ℂ) : turn b (k * b - a) = turn a b := by
  simp [turn, Complex.mul_re, Complex.mul_im]
  ring

theorem orbit (h : ℝ) (v : UniformCell2) (a b : ℂ) (c d : C3) (n : ℕ) :
    let f := run h (flat v a c) (flat v b d)
    ∃ (s t : ℂ) (e g : C3), f n = flat v s e ∧ f (n + 1) = flat v t g ∧
      turn s t = turn a b := by
  intro f
  induction n with
  | zero => exact ⟨a, b, c, d, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨s, t, e, g, hp, hq, ht⟩ := ih
    obtain ⟨k, w, hw⟩ := closes h v s t e g
    refine ⟨t, k * t - s, g, w, hq, ?_, (preserves k s t).trans ht⟩
    change next h (f n) (f (n + 1)) = _
    rw [hp, hq, hw]

/-- Discrete phase pairing on two consecutive layers. -/
def charge (h : ℝ) (p q : UniformCell2) : ℝ :=
  (-(∑ j, (q j * conj (p j)).im)) / h

theorem kinetic (h : ℝ) (p q : UniformCell2) :
    charge h p q = (density (Action.phaseVelocity p q 1) -
      density (Action.phaseVelocity p q (-1))) / (4 * h) := by
  rw [Action.phase_odd, charge]
  ring

theorem scaled (h : ℝ) (v : UniformCell2) (a b : ℂ) :
    charge h (fun j => a * v j) (fun j => b * v j) =
      turn a b / h * uniformCell2Density v := by
  simp [charge, turn, uniformCell2Density, Fin.sum_univ_succ,
    Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- Local transverse reading at the origin. -/
def read (f : Field) := Receiver.transverse (f.psi 0)

theorem read_flat (v : UniformCell2) (a : ℂ) (c : C3) :
    read (flat v a c) = fun j => a * v j := by
  funext j
  fin_cases j <;> rfl

/-- Both channels are evaluated on the same two layers. -/
def fraction (h : ℝ) (p q : Field) (u : Direction) (r : ℝ) :=
  charge h (filter2 u r (read p)) (filter2 u r (read q)) / charge h (read p) (read q)

theorem all_steps {h : ℝ} (hh : 0 < h) {v : UniformCell2} (hv : v ≠ 0)
    {a b : ℂ} (ht : 0 < turn a b) (c d : C3) :
    let f := run h (flat v a c) (flat v b d)
    FreelyEvolves h f ∧ ∀ n : ℕ,
      charge h (read (f n)) (read (f (n + 1))) = turn a b / h * uniformCell2Density v ∧
      0 < charge h (read (f n)) (read (f (n + 1))) ∧
      ∀ u : Direction, u.dot u = 1 →
        fraction h (f n) (f (n + 1)) u 1 = Real.cos (angle (axis v) u / 2) ^ 2 ∧
        fraction h (f n) (f (n + 1)) u (-1) = Real.sin (angle (axis v) u / 2) ^ 2 := by
  intro f
  refine ⟨free _ _ _, ?_⟩
  intro n
  obtain ⟨s, t, e, g, hp, hq, he⟩ := orbit h v a b c d n
  have hd := size_pos hv
  have hw := div_pos ht hh
  dsimp only [f]
  rw [hp, hq, read_flat, read_flat, scaled, he]
  refine ⟨rfl, mul_pos hw hd, ?_⟩
  intro u hu
  have eq (r : ℝ) : fraction h (flat v s e) (flat v t g) u r = share (rest 1 v) u r := by
    rw [fraction, read_flat, read_flat, filter_scale, filter_scale, scaled, scaled, he,
      mul_div_mul_left _ _ hw.ne']
    exact (agreement 1 hv u r false).2
  rw [eq, eq]
  exact half_angle 1 v hv u hu

end C19Born.Live
end

noncomputable section
namespace C19Born.Optics
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open C19Pauli C19Born.Angles
open LeanDirac (UniformCell2 uniformCell2Density)
open scoped ComplexConjugate
open Complex (I)

/-- Site on the specified C19 bond from the origin. -/
def tip (n : C19Neighbor) : CubicSite := fun j => c19Coord j n

/-- Reference orientation shifted by a quarter of a turn. -/
def quarter (v : UniformCell2) : UniformCell2 := fun j => I * v j

/-- Prepare references before the signal. The fifth face is blank. -/
def refs (s t : UniformCell2) : Field :=
  ⟨fun x => if x = tip 0 then Action.lift2 s else
    if x = tip 1 then Action.lift2 (quarter s) else
    if x = tip 2 then Action.lift2 t else
    if x = tip 3 then Action.lift2 (quarter t) else 0, fun _ => Receiver.axial⟩

/-- Second layer of the Cauchy data. -/
def pulse (v : UniformCell2) : Field :=
  ⟨fun x => if x = 0 then Action.lift2 v else 0, fun _ => Receiver.axial⟩

private theorem near : ∀ n : C19Neighbor, n.val < 6 →
    ∀ k : C19Neighbor, infiniteGeometry.neighbor (tip n) k = 0 ↔ k = c19Reverse n := by
  intro n
  fin_cases n <;> decide

private theorem faces : ∀ n : C19Neighbor, n.val < 6 →
    tip n ≠ 0 ∧ (c19Reverse n).val < 6 := by decide

private theorem lap_face (v : UniformCell2) (n : C19Neighbor) (hn : n.val < 6) (j : Fin 3) :
    areaLap (pulse v) (tip n) j = -2 * wedge Receiver.axial (Action.lift2 v) j := by
  have he := faces n hn
  unfold areaLap lap scalarC19Laplacian
  rw [Finset.sum_eq_single (c19Reverse n)]
  · dsimp only
    rw [(near n hn _).mpr rfl]
    fin_cases j <;> norm_num [pulse, he.1, c19Weight, LeanDirac.c19Weight, he.2, wedge] <;> ring
  · intro k _ hk
    simp [InfiniteDynamics.W, pulse, he.1, mt (near n hn k).mp hk]
  · simp

theorem response (h : ℝ) (p : Field) (v : UniformCell2) (n : C19Neighbor) (hn : n.val < 6) :
    Receiver.transverse ((run h p (pulse v) 2).psi (tip n)) =
      fun j => ((4 * h ^ 2 : ℝ) : ℂ) * v j - Receiver.transverse (p.psi (tip n)) j := by
  funext j
  change Receiver.transverse ((next h p (pulse v)).psi (tip n)) j = _
  have he := (faces n hn).1
  fin_cases j <;>
    simp only [Receiver.transverse, next, advance, gradP,
      LeanDirac.c3Add, c3ScaleReal, LeanDirac.c3ScaleReal, adj,
      lap_face v n hn] <;>
    norm_num [pulse, he, Receiver.axial, wedge, Action.lift2, map_ofNat] <;> ring

/-- Only transverse intensities are read. -/
def power (p : Field) (n : C19Neighbor) := uniformCell2Density (Receiver.transverse (p.psi (tip n)))

/-- Recover the in-phase or quadrature interference term. -/
def signal (p f : Field) (n : C19Neighbor) := (power f 4 + power p n - power f n) / 2

/-- Normalize by the recorded reference and blank intensities. -/
def meter (p f : Field) (n m : C19Neighbor) :=
  (signal p f n ^ 2 + signal p f m ^ 2) / (power p n * power f 4)

theorem readings (s t : UniformCell2) :
    let r := fun n => Receiver.transverse ((refs s t).psi (tip n))
    r 0 = s ∧ r 1 = quarter s ∧ r 2 = t ∧ r 3 = quarter t ∧ r 4 = 0 := by
  intro r
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;>
    norm_num [r, refs, Receiver.transverse, Action.lift2, show tip 1 ≠ tip 0 by decide,
      show tip 2 ≠ tip 0 by decide, show tip 2 ≠ tip 1 by decide,
      show tip 3 ≠ tip 0 by decide, show tip 3 ≠ tip 1 by decide, show tip 3 ≠ tip 2 by decide,
      show tip 4 ≠ tip 0 by decide, show tip 4 ≠ tip 1 by decide, show tip 4 ≠ tip 2 by decide,
      show tip 4 ≠ tip 3 by decide]

end C19Born.Optics
end

noncomputable section
namespace C19Born.Optics
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open C19Pauli C19Born.Angles
open LeanDirac (UniformCell2 uniformCell2Density)
open scoped ComplexConjugate
open Complex (I)

/-- Complex overlap of the two transverse amplitudes. -/
def overlap (s v : UniformCell2) := conj (s 0) * v 0 + conj (s 1) * v 1

theorem overlap_angle {s v : UniformCell2} (hs : s ≠ 0) (hv : v ≠ 0) :
    Complex.normSq (overlap s v) / (uniformCell2Density s * uniformCell2Density v) =
      (1 + (axis v).dot (axis s)) / 2 := by
  have a := (size_pos hs).ne'
  have b := (size_pos hv).ne'
  unfold Direction.dot axis
  field_simp
  simp [uniformCell2Density, Fin.sum_univ_two, overlap, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  ring

private theorem in_phase (r w : UniformCell2) :
    (uniformCell2Density w + uniformCell2Density r -
      uniformCell2Density (fun j => w j - r j)) / 2 = (overlap r w).re := by
  simp [uniformCell2Density, Fin.sum_univ_two, overlap, Complex.normSq_apply, Complex.mul_re]
  ring

private theorem shifted (r w : UniformCell2) :
    (overlap (quarter r) w).re = (overlap r w).im := by
  simp [quarter, overlap, Complex.mul_re, Complex.mul_im]
  ring

private theorem normalized {k : ℝ} (hk : k ≠ 0) (s v : UniformCell2) :
    let w := fun j => (k : ℂ) * v j
    Complex.normSq (overlap s w) / (uniformCell2Density s * uniformCell2Density w) =
      Complex.normSq (overlap s v) / (uniformCell2Density s * uniformCell2Density v) := by
  intro w
  have he : overlap s w = k * overlap s v := by unfold overlap w; ring
  have hw : uniformCell2Density w = k ^ 2 * uniformCell2Density v := scaled_two_density k v
  rw [he, hw, Complex.normSq_mul, Complex.normSq_ofReal]
  rw [show uniformCell2Density s * (k ^ 2 * uniformCell2Density v) =
    (k * k) * (uniformCell2Density s * uniformCell2Density v) by ring]
  exact mul_div_mul_left _ _ (mul_ne_zero hk hk)

theorem meter_angle {h : ℝ} (hh : 0 < h) (p : Field) {v s : UniformCell2}
    (hv : v ≠ 0) (hs : s ≠ 0) {n m : C19Neighbor} (hn : n.val < 6) (hm : m.val < 6)
    (en : Receiver.transverse (p.psi (tip n)) = s)
    (em : Receiver.transverse (p.psi (tip m)) = quarter s)
    (eb : Receiver.transverse (p.psi (tip 4)) = 0) :
    meter p (run h p (pulse v) 2) n m = (1 + (axis v).dot (axis s)) / 2 := by
  let f := run h p (pulse v) 2
  let w : UniformCell2 := fun j => ((4 * h ^ 2 : ℝ) : ℂ) * v j
  have blank : power f 4 = uniformCell2Density w := by
    unfold power f
    rw [response h p v 4 (by decide), eb]
    simp [w]
  have diff (i : C19Neighbor) (hi : i.val < 6) :
      signal p f i = (overlap (Receiver.transverse (p.psi (tip i))) w).re := by
    rw [signal, blank]
    unfold power f
    rw [response h p v i hi]
    exact in_phase _ _
  change meter p f n m = _
  rw [meter, diff n hn, diff m hm, blank, power, en, em, shifted]
  rw [← overlap_angle hs hv, ← normalized (k := 4 * h ^ 2) (by positivity) s v]
  simp only [Complex.normSq_apply, pow_two, w]

end C19Born.Optics
end

noncomputable section
namespace C19Born.Optics
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open C19Pauli C19Born.Angles
open LeanDirac (UniformCell2 uniformCell2Density)
open scoped ComplexConjugate

/-- The two fractions read from transverse intensities in one history. -/
def pair (h : ℝ) (p : Field) (v : UniformCell2) : ℝ × ℝ :=
  let f := run h p (pulse v)
  (meter p (f 2) 0 1, meter p (f 2) 2 3)

/-- No input or timestep enters the choice of references. -/
theorem analyzer_exists (u : Direction) (hu : u.dot u = 1) :
    ∃ p : Field, ∀ {h : ℝ}, 0 < h → ∀ {v : UniformCell2}, v ≠ 0 →
      FreelyEvolves h (run h p (pulse v)) ∧
      0 < power p 0 ∧ 0 < power p 2 ∧ 0 < power (run h p (pulse v) 2) 4 ∧
      pair h p v = (share (rest 1 v) u 1, share (rest 1 v) u (-1)) := by
  let d : Direction := ⟨-u.x, -u.y, -u.z⟩
  have hd : d.dot d = 1 := by simpa [d, Direction.dot] using hu
  obtain ⟨s, hs, es⟩ := realize u hu
  obtain ⟨t, ht, et⟩ := realize d hd
  refine ⟨refs s t, ?_⟩
  intro h hh v hv
  obtain ⟨a, b, c, e, z⟩ := readings s t
  dsimp only at a b c e z
  refine ⟨free _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [power, a]
    exact size_pos hs
  · rw [power, c]
    exact size_pos ht
  · rw [power, response h _ v 4 (by decide), z]
    apply size_pos
    intro bad
    apply hv
    funext j
    have he := congrFun bad j
    simp only [Pi.zero_apply, sub_zero] at he
    exact (mul_eq_zero.mp he).resolve_left
      (by exact_mod_cast (show (4 * h ^ 2 : ℝ) ≠ 0 by positivity))
  · dsimp only [pair]
    rw [meter_angle hh _ hv hs (by decide) (by decide) a b z,
      meter_angle hh _ hv ht (by decide) (by decide) c e z,
      ← unique_axis hu hs es, ← unique_axis hd ht et,
      aligned_share 1 hv (axis_unit_of_input hv) (axis_aligned hv) u hu 1 (by norm_num),
      aligned_share 1 hv (axis_unit_of_input hv) (axis_aligned hv) u hu (-1) (by norm_num)]
    simp [d, Direction.dot]
    ring

/-- Agreement of three independent ways of evaluating the same polarization. -/
theorem combined (L : ℕ) [NeZero L] (u : Direction) (hu : u.dot u = 1) :
    ∃ p : Field, ∀ {h : ℝ}, 0 < h → ∀ {v : UniformCell2}, v ≠ 0 →
      ∀ {a b : ℂ}, 0 < Live.turn a b → ∀ c d : C3,
      let f := run h (Live.flat v a c) (Live.flat v b d)
      let θ := angle (axis v) u
      let Q := actionCharge (rest L v)
      FreelyEvolves h f ∧ FreelyEvolves h (run h p (pulse v)) ∧
      pair h p v = (Real.cos (θ / 2) ^ 2, Real.sin (θ / 2) ^ 2) ∧
      pair h p v = (componentCharge L v u 1 / Q, componentCharge L v u (-1) / Q) ∧
      ∀ n : ℕ, pair h p v = (Live.fraction h (f n) (f (n + 1)) u 1,
        Live.fraction h (f n) (f (n + 1)) u (-1)) := by
  obtain ⟨p, hp⟩ := analyzer_exists u hu
  refine ⟨p, ?_⟩
  intro h hh v hv a b ht c d f θ Q
  obtain ⟨hf, live⟩ := Live.all_steps hh hv ht c d
  obtain ⟨hg, _, _, _, eq⟩ := hp hh hv
  obtain ⟨_, _, ep, em, _⟩ := weights_from_action L v hv u hu
  obtain ⟨sp, sm⟩ := half_angle 1 v hv u hu
  rw [sp, sm] at eq
  refine ⟨hf, hg, eq, eq.trans (Prod.ext ep.symm em.symm), ?_⟩
  intro n
  obtain ⟨lp, lm⟩ := (live n).2.2 u hu
  exact eq.trans (Prod.ext lp.symm lm.symm)

/-- The charge is the odd kinetic response using the actual forward difference. -/
theorem discrete_charge (h : ℝ) (p q : UniformCell2) :
    let v := fun j => (q j - p j) / (h : ℂ)
    Live.charge h p q =
      (density (Action.phaseVelocity p v 1) - density (Action.phaseVelocity p v (-1))) / 4 := by
  intro v
  have e := Live.kinetic 1 p v
  rw [mul_one] at e
  rw [← e]
  simp [Live.charge, v, Fin.sum_univ_succ, Complex.mul_im]
  ring

/-- Any solution with these first two layers has the same positive charge
and the same angular fractions. The canonical quarter turn witnesses existence. -/
theorem arbitrary_solution {h : ℝ} (hh : 0 < h) {v : UniformCell2} (hv : v ≠ 0)
    {a b : ℂ} (ht : 0 < Live.turn a b) {c d : C3}
    {f : ℕ → Field} (hf : FreelyEvolves h f)
    (hp : f 0 = Live.flat v a c) (hq : f 1 = Live.flat v b d)
    (u : Direction) (hu : u.dot u = 1) (n : ℕ) :
    0 < Live.charge h (Live.read (f n)) (Live.read (f (n + 1))) ∧
    Live.fraction h (f n) (f (n + 1)) u 1 = Real.cos (angle (axis v) u / 2) ^ 2 ∧
    Live.fraction h (f n) (f (n + 1)) u (-1) = Real.sin (angle (axis v) u / 2) ^ 2 := by
  rw [unique_run hf, hp, hq]
  obtain ⟨_, pos, eq⟩ := (Live.all_steps hh hv ht c d).2 n
  exact ⟨pos, eq u hu⟩

theorem positive_example : Live.turn 1 (-Complex.I) = 1 := by
  simp [Live.turn]

end C19Born.Optics
end
