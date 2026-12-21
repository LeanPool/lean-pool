/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZLRegisterStationary

/-! A single joint certificate of time occupation, infinitesimal stationarity,
and the incoming marked Palm flux. No postulated stationary phase distribution,
same-clock-rate premise, or assumed unit physical occupation. -/

@[expose] public section
noncomputable section
namespace A62U12.Palm
variable {W M L : Type*} [Fintype W] [Fintype M] [Fintype L] [DecidableEq M]
  {X : M → L → Type*} [∀ m l, Fintype (X m l)]
  {Z : Type*} [Fintype Z]

theorem stationary_palm_certificate (A : Machine W M L X) (F : Clock Z)
    (pr : (m : M) → (l : L) → Z → X m l)
    (ha : ∀ m l (v : X m l → ℝ), (∑ z, F.a z * v (pr m l z)) = ∑ i, (A.D m l).a i * v i)
    (hg : ∀ m l (v : X m l → ℝ) z, F.res (v ∘ pr m l) z = (A.D m l).toClock.res v (pr m l z))
    (part : ∀ z, ∑ m, ∑ l, (A.D m l).b (pr m l z) = 1) :
    ((∑ u, ∑ l, ∑ i, A.π u l i) = 1 ∧ ∀ u l i, 0 ≤ A.π u l i) ∧
    (∀ v, (∑ u, ∑ l, ∑ i, A.π u l i * A.gen v u l i) = 0) ∧
    ((∑ u, ∑ l, ∑ i, A.π u l i * (A.D (A.mark u) l).exit i) = 1) ∧
    (∀ w k j, (∑ u, ∑ l, ∑ i, A.π u l i *
      ((A.D (A.mark u) l).exit i * A.reg u w * A.entry w k j)) = A.ν w * A.entry w k j) := by
  refine ⟨⟨?_,A.pi_nonneg⟩,A.stationary,A.cross_intensity,A.arrival_flux⟩
  rw [A.pi_mass]
  have h := partition_occupation (B:=M × L) (Y:=fun s => X s.1 s.2)
    F (fun s => A.D s.1 s.2) (fun s => pr s.1 s.2) (fun s => ha s.1 s.2)
    (fun s => hg s.1 s.2) (fun z => by simpa only [Fintype.sum_prod_type] using part z)
  simpa only [Fintype.sum_prod_type] using h

/-- For an alternating (including refreshed) register, each color supplies half
the unit entrance flux. This is a stationary *intensity*, not a statement
about deterministic numbers of visits. -/
theorem alternating_half (A : Machine W M L X) (col : W → Bool)
    (alt : ∀ u w, col u = col w → A.reg u w = 0) :
    (∑ u, if col u then A.ν u else 0) = 1/2 ∧
    (∑ u, if col u then 0 else A.ν u) = 1/2 := by
  let c (u : W) : ℝ := if col u then 1 else 0
  have row (u : W) : (∑ w, A.reg u w * c w) = 1 - c u := by
    have point (w : W) : A.reg u w * c w = A.reg u w * (1-c u) := by
      by_cases he : col u = col w
      · simp [alt u w he]
      · cases h : col u <;> cases k : col w <;> simp_all [c]
    simp only [point,← Finset.sum_mul,A.row1,one_mul]
  have eq : (∑ w, A.ν w * c w) = ∑ u, A.ν u*(1-c u) := by
    calc
      _ = ∑ w, ∑ u, (A.ν u * A.reg u w) * c w := by simp only [← Finset.sum_mul,A.inv]
      _ = _ := by rw [Finset.sum_comm]; simp only [mul_assoc,← Finset.mul_sum,row]
  have diff : (∑ u, A.ν u*(1-c u)) = 1-∑ u, A.ν u*c u := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,A.nu1]
  have e₁ (u : W) : (if col u then A.ν u else 0) = A.ν u*c u := by cases h : col u <;> simp [c,h]
  have e₂ (u : W) : (if col u then 0 else A.ν u) = A.ν u*(1-c
    u) := by cases h : col u <;> simp [c,h]
  simp only [e₁,e₂]; constructor <;> linarith

/-- No per-internal-jump charge for a gradient: its stationary internal rate
is the difference of the exit/entry integrals, even for a phase-dependent
potential. This is the signed Doob correction used with v=2 log h. -/
theorem gradient_flux (A : Machine W M L X) (v : (u : W) → (l : L) → X (A.mark u) l → ℝ) :
    (∑ u, ∑ l, ∑ i, A.π u l i * (A.D (A.mark u) l).motion (v u l) i) =
    (∑ u, ∑ l, ∑ i, (A.π u l i*(A.D (A.mark u) l).exit i)*v u l i) -
      (∑ u, A.ν u*A.restart v u) := by
  have hp (u : W) (l : L) (i : X (A.mark u) l) :
      A.π u l i * A.gen v u l i =
      (A.π u l i * (A.D (A.mark u) l).motion (v u l) i) +
      (A.π u l i*(A.D (A.mark u) l).exit i) * A.next v u -
      (A.π u l i*(A.D (A.mark u) l).exit i) * v u l i := by unfold Machine.gen; ring
  have h := A.stationary v
  simp only [hp,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,A.exit_flux] at h
  have hn : (∑ u, A.ν u * A.next v u) = ∑ w, A.ν w * A.restart v w := by
    simp only [Machine.next,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]; simp only [← Finset.sum_mul,A.inv]
  rw [hn] at h; linarith
end A62U12.Palm
