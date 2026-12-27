/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LatticeTransport.Propagation

/-! # Energy of a finite segment and its flux

Candidate model only. Claims only what Lean proves.

For a segment of `N` sites the leapfrog energy is kinetic energy of the
signed velocity plus a cross-time bond term. It is not conserved on a finite
segment in general: it changes by exactly two boundary flux terms, one at
the mirror origin and one at the right edge. That identity, its zero-flux
conservation corollaries, and positivity of the energy exactly in the stable
coupling range are proved here. No infinite sum is used anywhere.

Distinct from BounceInterface lattice flux at an interface and from
StringModes mode energy: this is segment energy balance for the transport
update. Credit fences are in `Basic`. -/

namespace LeanPool.LatticeTransport

public section

/-- Sum over sites `x < N`, by recursion. -/ @[expose] def sumTo (f : Nat → Rat)
: Nat → Rat | 0 => 0 | N + 1 => sumTo f N + f N

/-- Internal bond sum over bonds `x < N - 1`: signed bond differences of `u`
against `v`. -/
@[expose] def bondSum (u v : Nat → Rat) (N : Nat) :
    Rat :=
  sumTo (fun x => (u (x + 1) - u x) * (v (x + 1) - v x))
    (N - 1)

/-- Kinetic energy of segment `N` between times `t` and `t + 1`. -/
@[expose] def kinetic (u : Nat → Nat → Rat)
    (t N : Nat) : Rat :=
  (1 / 2) * sumTo
    (fun x => (u (t + 1) x - u t x)
      * (u (t + 1) x - u t x)) N

/-- Cross-time bond potential, coupling `c`. -/ @[expose] def potential (c :
Rat) (u : Nat → Nat → Rat) (t N : Nat) : Rat := (c / 2) * bondSum (u (t +
1)) (u t) N

/-- Leapfrog segment energy. -/
@[expose] def energy (c : Rat)
    (u : Nat → Nat → Rat) (t N : Nat) : Rat :=
  kinetic u t N + potential c u t N

/-- Boundary flux into the segment in one step: mirror-origin term plus
right-edge term. Signed. -/
@[expose] def flux (c : Rat)
    (u : Nat → Nat → Rat) (t N : Nat) : Rat :=
  (c / 2) * ((u (t + 2) 0 - u t 0)
      * (u (t + 1) 1 - u (t + 1) 0)
    + (u (t + 2) (N - 1) - u t (N - 1))
      * (u (t + 1) N - u (t + 1) (N - 1)))

/-! ## Sum and bond algebra -/
theorem sumTo_zero (f : Nat → Rat) : sumTo f 0 = 0 := rfl

theorem sumTo_succ (f : Nat → Rat) (N : Nat) :
    sumTo f (N + 1) = sumTo f N + f N := rfl

theorem sumTo_congr {f g : Nat → Rat} {N : Nat}
    (h : ∀ x, x < N → f x = g x) :
    sumTo f N = sumTo g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [sumTo_succ, sumTo_succ,
      ih (fun x hx => h x (by omega)), h N (by omega)]

theorem sumTo_add (f g : Nat → Rat) (N : Nat) :
    sumTo (fun x => f x + g x) N
      = sumTo f N + sumTo g N := by
  induction N with
  | zero => grind [sumTo]
  | succ N ih =>
    rw [sumTo_succ, sumTo_succ, sumTo_succ, ih]; grind

theorem sumTo_sub (f g : Nat → Rat) (N : Nat) :
    sumTo (fun x => f x - g x) N
      = sumTo f N - sumTo g N := by
  induction N with
  | zero => grind [sumTo]
  | succ N ih =>
    rw [sumTo_succ, sumTo_succ, sumTo_succ, ih]; grind

theorem sumTo_mul_const (k : Rat) (f : Nat → Rat)
    (N : Nat) :
    sumTo (fun x => k * f x) N = k * sumTo f N := by
  induction N with
  | zero => grind [sumTo]
  | succ N ih =>
    rw [sumTo_succ, sumTo_succ, ih]; grind

theorem sumTo_nonneg {f : Nat → Rat} {N : Nat}
    (h : ∀ x, x < N → 0 ≤ f x) : 0 ≤ sumTo f N := by
  induction N with
  | zero => grind [sumTo]
  | succ N ih =>
    rw [sumTo_succ]
    have h1 := ih (fun x hx => h x (by omega))
    have h2 := h N (by omega)
    grind

theorem sumTo_zero_of_forall {f : Nat → Rat} {N : Nat}
    (h : ∀ x, x < N → f x = 0) : sumTo f N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [sumTo_succ, ih (fun x hx => h x (by omega)),
      h N (by omega)]; grind

theorem bondSum_symm (u v : Nat → Rat) (N : Nat) :
    bondSum u v N = bondSum v u N := by
  unfold bondSum
  apply sumTo_congr
  intro x _; grind

theorem bondSum_self_nonneg (u : Nat → Rat) (N : Nat) :
    0 ≤ bondSum u u N := by
  unfold bondSum
  apply sumTo_nonneg
  intro x _; exact sq_nonneg _

theorem bondSum_sub_left (u v w : Nat → Rat) (N : Nat) :
    bondSum (fun x => u x - v x) w N
      = bondSum u w N - bondSum v w N := by
  unfold bondSum
  rw [← sumTo_sub]
  apply sumTo_congr
  intro x _; grind

theorem bondSum_add_left (u v w : Nat → Rat) (N : Nat) :
    bondSum (fun x => u x + v x) w N
      = bondSum u w N + bondSum v w N := by
  unfold bondSum
  rw [← sumTo_add]
  apply sumTo_congr
  intro x _; grind

theorem bondSum_smul_left (k : Rat) (u v : Nat → Rat)
    (N : Nat) :
    bondSum (fun x => k * u x) v N
      = k * bondSum u v N := by
  unfold bondSum
  rw [← sumTo_mul_const]
  apply sumTo_congr
  intro x _; grind

theorem bondSum_one (u v : Nat → Rat) : bondSum u v 1 = 0 := rfl

theorem bondSum_succ_succ (u v : Nat → Rat) (N : Nat) :
    bondSum u v (N + 2)
      = bondSum u v (N + 1)
        + (u (N + 1) - u N) * (v (N + 1) - v N) := by
  unfold bondSum
  have h1 : N + 2 - 1 = N + 1 := by omega
  have h2 : N + 1 - 1 = N := by omega
  rw [h1, h2, sumTo_succ]

/-! ## Summation by parts -/
/-- Summation by parts on the segment: the Laplacian pairing is minus the bond
pairing plus the two boundary terms. The mirror origin contributes `v 0 * (b
1 - b 0)`, not zero. -/
theorem summation_by_parts (v b : Nat → Rat) :
    ∀ N, 1 ≤ N →
      sumTo (fun x => v x * lap b x) N
        = -bondSum b v N
          + v 0 * (b 1 - b 0)
          + v (N - 1) * (b N - b (N - 1)) := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ N ih =>
    intro _
    cases N with
    | zero =>
      show sumTo (fun x => v x * lap b x) 1
          = -bondSum b v 1 + v 0 * (b 1 - b 0)
            + v 0 * (b 1 - b 0)
      rw [sumTo_succ, sumTo_zero, bondSum_one,
        lap_zero_site]
      grind
    | succ N =>
      have ih' := ih (by omega)
      have hsum : sumTo (fun x => v x * lap b x)
            (N + 2)
          = sumTo (fun x => v x * lap b x) (N + 1)
            + v (N + 1) * lap b (N + 1) := rfl
      rw [hsum, ih', bondSum_succ_succ,
        lap_succ_site]
      have h1 : N + 2 - 1 = N + 1 := by omega
      have h2 : N + 1 - 1 = N := by omega
      rw [h1, h2]
      grind

/-! ## Flux identity and conservation -/
/-- Main: exact energy balance. One step changes segment energy by exactly
the boundary flux, for every coupling and every solution. Energy is neither
created nor destroyed inside the segment; it crosses the two edges, signed. -/
theorem energy_flux_identity {c : Rat}
    {u : Nat → Nat → Rat} (hu : Sol c u)
    (t N : Nat) (hN : 1 ≤ N) :
    energy c u (t + 1) N - energy c u t N
      = flux c u t N := by
  have hkin : kinetic u (t + 1) N - kinetic u t N
      = (c / 2) * sumTo
          (fun x => (u (t + 2) x - u t x)
            * lap (u (t + 1)) x) N := by
    have hsum : sumTo (fun x =>
          (u (t + 2) x - u (t + 1) x)
            * (u (t + 2) x - u (t + 1) x)
          - (u (t + 1) x - u t x)
            * (u (t + 1) x - u t x)) N
        = sumTo (fun x => c
            * ((u (t + 2) x - u t x)
              * lap (u (t + 1)) x)) N := by
      apply sumTo_congr
      intro x _
      have h := hu t x
      unfold stepField at h
      grind
    have hsub := sumTo_sub
      (fun x => (u (t + 2) x - u (t + 1) x)
        * (u (t + 2) x - u (t + 1) x))
      (fun x => (u (t + 1) x - u t x)
        * (u (t + 1) x - u t x)) N
    have hmul := sumTo_mul_const c
      (fun x => (u (t + 2) x - u t x)
        * lap (u (t + 1)) x) N
    unfold kinetic
    have h2 : t + 1 + 1 = t + 2 := by omega
    rw [h2]
    grind
  have hpot : potential c u (t + 1) N
        - potential c u t N
      = (c / 2) * bondSum
          (fun x => u (t + 2) x - u t x)
          (u (t + 1)) N := by
    unfold potential
    have h2 : t + 1 + 1 = t + 2 := by omega
    rw [h2, bondSum_sub_left,
      bondSum_symm (u (t + 1)) (u t) N]
    grind
  have hparts := summation_by_parts
    (fun x => u (t + 2) x - u t x) (u (t + 1)) N hN
  have hsymm := bondSum_symm
    (fun x => u (t + 2) x - u t x) (u (t + 1)) N
  unfold energy flux
  grind

theorem flux_zero_of_coupling_zero (u : Nat → Nat → Rat)
    (t N : Nat) : flux 0 u t N = 0 := by unfold flux; grind

theorem flux_zero_of_flat_edges {c : Rat}
    {u : Nat → Nat → Rat} {t N : Nat}
    (hleft : u (t + 1) 1 = u (t + 1) 0)
    (hright : u (t + 1) N = u (t + 1) (N - 1)) :
    flux c u t N = 0 := by
  unfold flux
  rw [hleft, hright]
  grind

theorem flux_zero_of_still_edges {c : Rat}
    {u : Nat → Nat → Rat} {t N : Nat}
    (hleft : u (t + 2) 0 = u t 0)
    (hright : u (t + 2) (N - 1) = u t (N - 1)) :
    flux c u t N = 0 := by
  unfold flux
  rw [hleft, hright]
  grind

/-- Main: conservation under zero flux, with the usable sufficient conditions.
Flat edges, still edges, zero coupling, or support strictly inside the
segment (away from both edges, by finite speed) each give exact conservation
for the step. Without such a condition conservation is false in general; the
flux term is the obstruction. -/
theorem energy_conserved_zero_flux {c : Rat}
    {u : Nat → Nat → Rat} (hu : Sol c u)
    (t N : Nat) (hN : 1 ≤ N) :
    (flux c u t N = 0 →
        energy c u (t + 1) N = energy c u t N)
      ∧ (u (t + 1) 1 = u (t + 1) 0 →
          u (t + 1) N = u (t + 1) (N - 1) →
          energy c u (t + 1) N = energy c u t N)
      ∧ (∀ {a b : Nat},
          SupportedRight (u 0) b →
          SupportedRight (u 1) b →
          SupportedLeft (u 0) a →
          SupportedLeft (u 1) a →
          t + 2 < a → b + t + 3 < N →
          energy c u (t + 1) N = energy c u t N) := by
  have hid := energy_flux_identity hu t N hN
  refine ⟨fun hf => by rw [hf] at hid; grind,
    fun hl hr => by
      rw [flux_zero_of_flat_edges hl hr] at hid
      grind, ?_⟩
  intro a b h0r h1r h0l h1l ha hb
  have hleft : u (t + 2) 0 = u t 0 := by
    rw [finite_speed_left hu h0l h1l (t + 2) 0
        (by omega),
      finite_speed_left hu h0l h1l t 0 (by omega)]
  have hright : u (t + 2) (N - 1) = u t (N - 1) := by
    rw [finite_speed_right hu h0r h1r (t + 2) (N - 1)
        (by omega),
      finite_speed_right hu h0r h1r t (N - 1)
        (by omega)]
  rw [flux_zero_of_still_edges hleft hright] at hid
  grind

theorem kinetic_nonneg (u : Nat → Nat → Rat)
    (t N : Nat) : 0 ≤ kinetic u t N := by
  unfold kinetic
  have h := sumTo_nonneg (N := N)
    (f := fun x => (u (t + 1) x - u t x)
      * (u (t + 1) x - u t x))
    (fun x _ => sq_nonneg _)
  grind

theorem energy_zero_coupling (u : Nat → Nat → Rat)
    (t N : Nat) : energy 0 u t N = kinetic u t N := by
  unfold energy potential; grind

theorem energy_smul {c k : Rat}
    {u : Nat → Nat → Rat} (t N : Nat) :
    energy c (fun s x => k * u s x) t N
      = (k * k) * energy c u t N := by
  have hkin : kinetic (fun s x => k * u s x) t N
      = (k * k) * kinetic u t N := by
    unfold kinetic
    have hsum : sumTo (fun x =>
          ((fun s x => k * u s x) (t + 1) x
            - (fun s x => k * u s x) t x)
          * ((fun s x => k * u s x) (t + 1) x
            - (fun s x => k * u s x) t x)) N
        = sumTo (fun x => (k * k)
            * ((u (t + 1) x - u t x)
              * (u (t + 1) x - u t x))) N := by
      apply sumTo_congr
      intro x _
      show (k * u (t + 1) x - k * u t x)
          * (k * u (t + 1) x - k * u t x) = _
      grind
    rw [hsum, sumTo_mul_const]
    grind
  have hpot : potential c (fun s x => k * u s x) t N
      = (k * k) * potential c u t N := by
    unfold potential
    have hb : bondSum ((fun s x => k * u s x) (t + 1))
          ((fun s x => k * u s x) t) N
        = (k * k) * bondSum (u (t + 1)) (u t) N := by
      show bondSum (fun x => k * u (t + 1) x)
          (fun x => k * u t x) N = _
      rw [bondSum_smul_left,
        bondSum_symm (u (t + 1)) (fun x => k * u t x) N,
        bondSum_smul_left,
        bondSum_symm (u t) (u (t + 1)) N]
      grind
    rw [hb]
    grind
  unfold energy
  rw [hkin, hpot]
  grind

/-! ## Positivity in the stable range -/
/-- Per-bond square decomposition. With `q = p - (w - v)` the allocated bond
energy is a sum of squares exactly when `0 ≤ c ≤ 1`; the `(1 - c)`
coefficient is the stability margin. -/
theorem bond_energy_decomposition
    (c v w p : Rat) :
    (1 / 4) * (v * v) + (1 / 4) * (w * w)
        + (c / 2) * (p * (p - (w - v)))
      = (c / 2) * ((p - (w - v) / 2)
            * (p - (w - v) / 2))
        + (c / 8) * ((v + w) * (v + w))
        + ((1 - c) / 4) * (v * v + w * w) := by
  grind

theorem bond_energy_nonneg {c v w p : Rat}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ (1 / 4) * (v * v) + (1 / 4) * (w * w)
      + (c / 2) * (p * (p - (w - v))) := by
  rw [bond_energy_decomposition]
  have h1 := sq_nonneg (p - (w - v) / 2)
  have h2 := sq_nonneg (v + w)
  have h3 := sq_nonneg v
  have h4 := sq_nonneg w
  have m1 := Rat.mul_nonneg (show (0:Rat) ≤ c / 2 by grind) h1
  have m2 := Rat.mul_nonneg (show (0:Rat) ≤ c / 8 by grind) h2
  have m3 := Rat.mul_nonneg
    (show (0:Rat) ≤ (1 - c) / 4 by grind)
    (show (0:Rat) ≤ v * v + w * w by grind)
  grind

theorem energy_ge_endpoints {c : Rat}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (u : Nat → Nat → Rat) (t : Nat) :
    ∀ k, (1 / 4) * ((u (t + 1) 0 - u t 0)
          * (u (t + 1) 0 - u t 0)
        + (u (t + 1) k - u t k)
          * (u (t + 1) k - u t k))
      ≤ energy c u t (k + 1) := by
  intro k
  induction k with
  | zero =>
    unfold energy kinetic potential bondSum
    rw [sumTo_succ, sumTo_zero, sumTo_zero]
    grind
  | succ k ih =>
    have hstep : energy c u t (k + 2)
        = energy c u t (k + 1)
          + (1 / 2) * ((u (t + 1) (k + 1) - u t (k + 1))
              * (u (t + 1) (k + 1) - u t (k + 1)))
          + (c / 2) * ((u (t + 1) (k + 1)
                - u (t + 1) k)
              * (u t (k + 1) - u t k)) := by
      unfold energy kinetic potential
      rw [bondSum_succ_succ]
      have hsum : sumTo (fun x =>
            (u (t + 1) x - u t x)
              * (u (t + 1) x - u t x)) (k + 2)
          = sumTo (fun x =>
              (u (t + 1) x - u t x)
                * (u (t + 1) x - u t x)) (k + 1)
            + (u (t + 1) (k + 1) - u t (k + 1))
              * (u (t + 1) (k + 1) - u t (k + 1)) :=
        rfl
      rw [hsum]
      grind
    have hb := bond_energy_nonneg (c := c)
      (v := u (t + 1) k - u t k)
      (w := u (t + 1) (k + 1) - u t (k + 1))
      (p := u (t + 1) (k + 1) - u (t + 1) k)
      hc0 hc1
    have hgoal : k + 1 + 1 = k + 2 := by omega
    rw [hgoal, hstep]
    grind

/-- Main: segment energy is nonnegative in the stable range `0 ≤ c ≤ 1`, and in
fact bounds the endpoint signed velocities. Outside that range positivity
fails; `Dispersion` proves the matching growth. The energy is a genuine
Lyapunov quantity exactly where the update is stable. -/
theorem energy_nonneg_stable {c : Rat}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (u : Nat → Nat → Rat) (t N : Nat) (hN : 1 ≤ N) :
    0 ≤ energy c u t N
      ∧ (1 / 4) * ((u (t + 1) 0 - u t 0)
            * (u (t + 1) 0 - u t 0)
          + (u (t + 1) (N - 1) - u t (N - 1))
            * (u (t + 1) (N - 1) - u t (N - 1)))
        ≤ energy c u t N := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 :=
    ⟨N - 1, by omega⟩
  have h := energy_ge_endpoints hc0 hc1 u t k
  have h1 : k + 1 - 1 = k := by omega
  rw [h1]
  constructor
  · have h2 := sq_nonneg (u (t + 1) 0 - u t 0)
    have h3 := sq_nonneg (u (t + 1) k - u t k)
    grind
  · exact h
end

end LeanPool.LatticeTransport
