/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.BondGraphs.Junctions
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Energy balance of a bond graph

A bond graph connects elements through a power-conserving junction structure. Every bond `i`
of a finite set `ι` carries a flow `f i t` and an effort `e i t` at time `t`, oriented towards its
element, and the junction structure gives `∑ i, f i t * e i t = 0` (for instance because the
configuration lies in a Dirac structure, `IsDirac.sum_mul_eq_zero`). Each bond ends at an
element of one of three kinds (`ElementKind`):

* a *storage* element with state `q i` and energy `H i (q i)`, which changes at the rate
  `f i * e i` of the power entering it: for a capacitive element (`C`) the state rate is the
  flow and the energy gradient the effort (`hasDerivAt_capacitive`), for an inertial element
  (`I`) the other way round (`hasDerivAt_inertial`);
* a *resistive* element (`R`), which dissipates when `f i * e i ≥ 0`;
* a *source* (`Se` or `Sf`), through which power `-(f i * e i)` enters the system.

The stored energy is `∑ H i (q i)` over the storage bonds (`storedEnergy`). At any time when the
junction conserves power and each storage element satisfies its power law, we prove:

* `energy_balance`: the stored energy derivative is minus the power into the resistive elements
  minus the power absorbed by the sources;
* `energy_balance_of_isDirac`: the same when the configuration belongs to a Dirac structure,
  which supplies power conservation;
* `deriv_storedEnergy_le`: the differential dissipation inequality bounds the stored energy
  derivative by the power supplied by the sources when the resistive elements dissipate;
* `energy_balance_lossless`: with no resistive element, the derivative equals the supplied power.

When junction power conservation and the storage laws hold at every time, a graph made only
of storage elements has constant energy (`storedEnergy_eq_of_isolated`). With no sources and
resistive elements that dissipate at every time, the energy is nonincreasing
(`antitone_storedEnergy`).

For the energy balance and differential dissipation inequality, see van der Schaft–Jeltsema,
*Port-Hamiltonian Systems Theory: An Introductory Overview* (2014), §2.5, equation (2.27), and
Chapter 7, equation (7.5). Their passivity conclusion also requires a nonnegative storage
function.
-/

@[expose] public section

noncomputable section

namespace LeanPool.BondGraphs

/-- The kind of element at the end of a bond. -/
inductive ElementKind where
  /-- An energy-storing element (capacitor `C` or inertia `I`). -/
  | storage
  /-- A resistive element `R`. -/
  | resistor
  /-- A source of effort or flow (`Se`, `Sf`). -/
  | source
  deriving DecidableEq

variable {ι : Type*} [Fintype ι] (kind : ι → ElementKind)

/-- The bonds whose element has kind `k`. -/
def bondsOf (k : ElementKind) : Finset ι :=
  Finset.univ.filter fun i => kind i = k

theorem mem_bondsOf {k : ElementKind} {i : ι} : i ∈ bondsOf kind k ↔ kind i = k := by
  rw [bondsOf, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ i)

/-- The storage, resistive and source bonds partition the bonds. -/
theorem sum_bondsOf (g : ι → ℝ) :
    ∑ i ∈ bondsOf kind .storage, g i + ∑ i ∈ bondsOf kind .resistor, g i +
        ∑ i ∈ bondsOf kind .source, g i = ∑ i, g i := by
  simp only [bondsOf, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases kind i <;> simp

/-- A capacitive storage element (`C`): its state changes at the rate of the flow and its
energy has derivative the effort, so its energy changes at the rate `f * e`. -/
theorem hasDerivAt_capacitive {q H : ℝ → ℝ} {f e t : ℝ} (hq : HasDerivAt q f t)
    (hH : HasDerivAt H e (q t)) : HasDerivAt (fun s => H (q s)) (f * e) t :=
  (hH.comp t hq).congr_deriv (mul_comm _ _)

/-- An inertial storage element (`I`): its state changes at the rate of the effort and its
energy has derivative the flow, so its energy changes at the rate `f * e`. -/
theorem hasDerivAt_inertial {p H : ℝ → ℝ} {f e t : ℝ} (hp : HasDerivAt p e t)
    (hH : HasDerivAt H f (p t)) : HasDerivAt (fun s => H (p s)) (f * e) t :=
  hH.comp t hp

/-- The energy stored in the storage elements, with energy functions `H i` and states `q i`. -/
def storedEnergy (H q : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ bondsOf kind .storage, H i (q i t)

/-- If each storage element's energy derivative equals the power on its bond, the stored
energy changes at the rate of the total power entering the storage elements. -/
theorem hasDerivAt_storedEnergy {f e q H : ι → ℝ → ℝ} {t : ℝ}
    (hS : ∀ i ∈ bondsOf kind .storage, HasDerivAt (fun s => H i (q i s)) (f i t * e i t) t) :
    HasDerivAt (storedEnergy kind H q) (∑ i ∈ bondsOf kind .storage, f i t * e i t) t := by
  exact HasDerivAt.fun_sum hS

/-- **Energy balance.** At a time when the junction conserves power and each storage
element's energy derivative equals the power on its bond, the stored energy derivative is
`-(power into R) - (power absorbed by the sources)`. -/
theorem energy_balance {f e q H : ι → ℝ → ℝ} {t : ℝ}
    (hpow : ∑ i, f i t * e i t = 0)
    (hS : ∀ i ∈ bondsOf kind .storage, HasDerivAt (fun s => H i (q i s)) (f i t * e i t) t) :
    HasDerivAt (storedEnergy kind H q)
      (-(∑ i ∈ bondsOf kind .resistor, f i t * e i t) -
        ∑ i ∈ bondsOf kind .source, f i t * e i t) t := by
  refine (hasDerivAt_storedEnergy kind hS).congr_deriv ?_
  linarith [sum_bondsOf kind fun i => f i t * e i t]

/-- **Energy balance in a Dirac structure.** At a time when the flow-effort pair belongs to
the Dirac structure and each storage element's energy derivative equals the power on its bond,
the stored energy derivative is `-(power into R) - (power absorbed by the sources)`. -/
theorem energy_balance_of_isDirac
    {D : Submodule ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hD : IsDirac D)
    {x : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} {q H : ι → ℝ → ℝ} {t : ℝ}
    (hx : x t ∈ D)
    (hS : ∀ i ∈ bondsOf kind .storage,
      HasDerivAt (fun s => H i (q i s)) ((x t).1.ofLp i * (x t).2.ofLp i) t) :
    HasDerivAt (storedEnergy kind H q)
      (-(∑ i ∈ bondsOf kind .resistor, (x t).1.ofLp i * (x t).2.ofLp i) -
        ∑ i ∈ bondsOf kind .source, (x t).1.ofLp i * (x t).2.ofLp i) t :=
  energy_balance kind (f := fun i s => (x s).1.ofLp i) (e := fun i s => (x s).2.ofLp i)
    (hD.sum_mul_eq_zero hx) hS

/-- **Differential dissipation inequality.** At a time when the junction conserves power,
the storage elements satisfy their power laws, and the resistive elements dissipate, the stored
energy derivative is at most the power supplied by the sources. -/
theorem deriv_storedEnergy_le {f e q H : ι → ℝ → ℝ} {t : ℝ}
    (hpow : ∑ i, f i t * e i t = 0)
    (hS : ∀ i ∈ bondsOf kind .storage, HasDerivAt (fun s => H i (q i s)) (f i t * e i t) t)
    (hR : ∀ i ∈ bondsOf kind .resistor, 0 ≤ f i t * e i t) :
    deriv (storedEnergy kind H q) t ≤ -∑ i ∈ bondsOf kind .source, f i t * e i t := by
  rw [(energy_balance kind hpow hS).deriv]
  linarith [Finset.sum_nonneg hR]

/-- **Lossless bond graphs.** Without resistive elements, at a time when the junction
conserves power and the storage elements satisfy their power laws, the stored energy derivative
equals the supplied power. -/
theorem energy_balance_lossless {f e q H : ι → ℝ → ℝ} {t : ℝ}
    (hpow : ∑ i, f i t * e i t = 0)
    (hS : ∀ i ∈ bondsOf kind .storage, HasDerivAt (fun s => H i (q i s)) (f i t * e i t) t)
    (hnoR : ∀ i, kind i ≠ .resistor) :
    HasDerivAt (storedEnergy kind H q) (-∑ i ∈ bondsOf kind .source, f i t * e i t) t := by
  have h0 : ∑ i ∈ bondsOf kind .resistor, f i t * e i t = 0 :=
    Finset.sum_eq_zero fun i hi => absurd ((mem_bondsOf kind).1 hi) (hnoR i)
  refine (energy_balance kind hpow hS).congr_deriv ?_
  linarith

/-- **Conservation of energy.** A graph of storage bonds has constant stored energy if the
junction conserves power and the storage elements satisfy their power laws at every time. -/
theorem storedEnergy_eq_of_isolated {f e q H : ι → ℝ → ℝ}
    (hpow : ∀ t, ∑ i, f i t * e i t = 0)
    (hS : ∀ t, ∀ i ∈ bondsOf kind .storage,
      HasDerivAt (fun s => H i (q i s)) (f i t * e i t) t)
    (hstorage : ∀ i, kind i = .storage) (s t : ℝ) :
    storedEnergy kind H q s = storedEnergy kind H q t := by
  have hzero : ∀ (k : ElementKind) (t : ℝ), k ≠ .storage →
      ∑ i ∈ bondsOf kind k, f i t * e i t = 0 := fun k t hk =>
    Finset.sum_eq_zero fun i hi => absurd (((mem_bondsOf kind).1 hi).symm.trans (hstorage i)) hk
  have hd : ∀ t, HasDerivAt (storedEnergy kind H q) 0 t := fun t => by
    refine (energy_balance kind (hpow t) (hS t)).congr_deriv ?_
    rw [hzero .resistor t (by decide), hzero .source t (by decide)]
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s t

/-- **Dissipation.** A bond graph without sources has nonincreasing stored energy if the
junction conserves power, the storage elements satisfy their power laws, and the resistive
elements dissipate at every time. -/
theorem antitone_storedEnergy {f e q H : ι → ℝ → ℝ}
    (hpow : ∀ t, ∑ i, f i t * e i t = 0)
    (hS : ∀ t, ∀ i ∈ bondsOf kind .storage,
      HasDerivAt (fun s => H i (q i s)) (f i t * e i t) t)
    (hR : ∀ t, ∀ i ∈ bondsOf kind .resistor, 0 ≤ f i t * e i t)
    (hnoS : ∀ i, kind i ≠ .source) :
    Antitone (storedEnergy kind H q) := by
  refine antitone_of_deriv_nonpos
    (fun t => (energy_balance kind (hpow t) (hS t)).differentiableAt) fun t => ?_
  have hsrc : ∑ i ∈ bondsOf kind .source, f i t * e i t = 0 :=
    Finset.sum_eq_zero fun i hi => absurd ((mem_bondsOf kind).1 hi) (hnoS i)
  rw [(energy_balance kind (hpow t) (hS t)).deriv]
  linarith [Finset.sum_nonneg (hR t)]

end LeanPool.BondGraphs
