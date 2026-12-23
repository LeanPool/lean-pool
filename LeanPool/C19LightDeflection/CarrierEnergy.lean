/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19LightDeflection.FlightReturn

/-! # CarrierEnergy -/

@[expose] public section

noncomputable section
namespace LightDeflection.Dynamic.Flyby.Carrier
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- The first regulator component at one site and layer. -/
abbrev amp (q : History) (n : ℕ) (i : CubicSite) := (q n).chi i 0

/-- Everything driving chi₀ beyond the free Maxwell carrier stencil. -/
def forcing (x : Q) (i : CubicSite) :=
  onC x i 0 + ((2/361:ℝ):ℂ) * adj (x.psi i) (lap (W x) i) 0

/-- The local exchange work beyond the free carrier stencil. -/
def exchange (q : History) (n : ℕ) (i : CubicSite) :=
  dotR (forcing (q (n + 1)) i) (dc q n i 0) / 2

theorem vacuum (x : Q) (i : CubicSite) (p : x.psi i = c3Zero)
    (c : density (x.chi i) = 361) : forcing x i = 0 := by
  unfold forcing onC
  rw [c,p]
  simp [adj_formula,density,c3Zero,LeanDirac.c3Zero]

theorem freeCarrier {k : Wave.V} (m : Wave.Mode k) (e : ℝ) (n : ℕ) (i : CubicSite) :
    exchange (Wave.history m e) n i = 0 := by
  have z := vacuum (Wave.history m e (n + 1)) i rfl (Wave.carrier_density m _)
  simp [exchange,z,dotR]

theorem kickSplit (x : Q) (i : CubicSite) :
    kickC (x.psi i) (x.chi i) (lap (W x) i) (lap x.chi i) 0 =
    forcing x i + 2*bonds i (fun j => x.chi j 0) := by
  simp only [kickC_formula,c3Add,c3ScaleReal,forcing,onC,bonds,lap,
    Stage1.InfiniteDynamics.lap,scalarC19Laplacian,nb,LeanDirac.c3Add,LeanDirac.c3ScaleReal]
  push_cast
  rw [show (∑ d : C19Neighbor, (c19Weight d:ℂ) *
        (x.chi i 0 - x.chi (infiniteGeometry.neighbor i d) 0)) =
      -∑ d : C19Neighbor, (c19Weight d:ℂ) *
        (x.chi (infiniteGeometry.neighbor i d) 0 - x.chi i 0) by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring]
  ring

/-- The nonnegative energy contribution of a link across two consecutive layers. -/
def linkEnergy (u v a b : ℂ) :=
  (Complex.normSq (a-v) + Complex.normSq (b-u))/4

/-- The signed energy transfer between the two endpoints over three layers. -/
def flux (u v w a b c : ℂ) :=
  (dotR b (w-u) - dotR v (c-a))/2 +
    (Complex.normSq c - Complex.normSq a - Complex.normSq w + Complex.normSq u)/4

theorem law (u v w a b c : ℂ) :
    dotR b (w-u) - dotR v (w-u) +
    linkEnergy v w b c - linkEnergy u v a b -
    (Complex.normSq (w-v) - Complex.normSq (v-u))/2 = flux u v w a b c := by
  simp [dotR,linkEnergy,flux,Complex.normSq_apply,Complex.mul_re]
  ring

theorem total : ∑ d : C19Neighbor, c19Weight d = 24 := by
  norm_num [C19Neighbor,c19Weight,LeanDirac.c19Weight,Fin.sum_univ_succ]

/-- The nonnegative two-layer carrier energy at one site. -/
def energy (q : History) (n : ℕ) (i : CubicSite) :=
  337/2 * Complex.normSq (amp q (n + 1) i - amp q n i) +
    ∑ d : C19Neighbor, c19Weight d *
      linkEnergy (amp q n i) (amp q (n + 1) i) (amp q n (nb i d)) (amp q (n + 1) (nb i d))

/-- The weighted signed carrier flux on one directed C19 bond. -/
def flow (q : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :=
  c19Weight d * flux (amp q n i) (amp q (n + 1) i) (amp q (n + 2) i)
    (amp q n (nb i d)) (amp q (n + 1) (nb i d)) (amp q (n + 2) (nb i d))

theorem positive (q : History) (n : ℕ) (i : CubicSite) : 0 ≤ energy q n i := by
  unfold energy
  apply add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
  exact Finset.sum_nonneg fun d _ => mul_nonneg (LeanDirac.c19_weight_positive d).le
    (div_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (by norm_num))

theorem reverse (q : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    flow q n (nb i d) (c19Reverse d) = -flow q n i d := by
  rw [flow,weightBack,reverseSite,flow]
  unfold flux
  ring

set_option maxHeartbeats 1000000 in
-- Expanding the finite sums and native update requires additional elaboration steps.
theorem balance {q : History} (hq : Stage1.FreelyEvolves Wave.tick q)
    (n : ℕ) (i : CubicSite) :
    energy q (n + 1) i - energy q n i = exchange q n i + ∑ d, flow q n i d := by
  have step : kinetic (amp q (n + 1) i) (amp q (n + 2) i) - kinetic (amp q n i) (amp q (n + 1) i) =
      dotR (kickC ((q (n + 1)).psi i) ((q (n + 1)).chi i) (lap (W (q (n + 1))) i)
        (lap (q (n + 1)).chi i) 0) (dc q n i 0)/2 := by
    unfold amp dc
    rw [forced hq n,advance_formula]
    simp only [advanceRow_formula]
    exact tickWork _ _ (kickC ((q (n + 1)).psi i) ((q (n + 1)).chi i)
      (lap (W (q (n + 1))) i) (lap (q (n + 1)).chi i) 0)
  rw [kickSplit,resolveWork] at step
  let u := amp q n i
  let v := amp q (n + 1) i
  let w := amp q (n + 2) i
  have eq := congrArg (fun z : ℝ => z * ((Complex.normSq (w-v)-Complex.normSq (v-u))/2)) total
  rw [Finset.sum_mul] at eq
  have links := Finset.sum_congr (s₁:=Finset.univ) rfl
    (fun d (_ : d ∈ (Finset.univ : Finset C19Neighbor)) =>
    congrArg (fun z => c19Weight d * z)
      (law u v w (amp q n (nb i d)) (amp q (n + 1) (nb i d)) (amp q (n + 2) (nb i d))))
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at links
  simp only [mul_sub,Finset.sum_sub_distrib] at step
  unfold kinetic at step
  unfold energy exchange flow
  dsimp only [u,v,w,dc,amp] at *
  linear_combination step + links + eq

theorem vacuumBalance {k : Wave.V} (m : Wave.Mode k) (e : ℝ) (n : ℕ) (i : CubicSite) :
    energy (Wave.history m e) (n + 1) i - energy (Wave.history m e) n i =
      ∑ d, flow (Wave.history m e) n i d := by
  rw [balance (Wave.native_wave m e),freeCarrier,zero_add]

end LightDeflection.Dynamic.Flyby.Carrier
