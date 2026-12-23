/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19LightDeflection.Persistence

/-! # Flight -/

@[expose] public section

/-! All-component transport across the half-integer plane t−1/2.
The control has the identical splice, gravity strength and zero launch. -/
noncomputable section
namespace LightDeflection.Dynamic.Flyby
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- A prepared launch with amplitude parameters, a finite patch and a depth cutoff. -/
structure Run where
  /-- The prepared wave launch. -/
  a : Launch
  /-- The launch phase parameter. -/
  e : ℝ
  /-- The finite launch patch. -/
  A : Patch
  /-- The splice depth coordinate. -/
  c : ℤ

/-- The two-site diagonal launch centered on the given tip. -/
def pair (a : Launch) (e : ℝ) (j : CubicSite) : Run := ⟨a,e,tandem j,depth j⟩

variable (r : Run)

/-- The history initialized with the prepared finite launch. -/
def lit (s : ℝ) := packet r.a r.e r.A r.c s
/-- The matching empty-launch control history. -/
def blank (s : ℝ) := packet r.a r.e ∅ r.c s
/-- A scalar readout on each directed native bond. -/
abbrev Bond := CubicSite → C19Neighbor → ℝ

/-- The time-integrated all-component current after subtraction of the blank history. -/
def transfer (s : ℝ) (N : ℕ) : Bond := fun i d =>
  ∑ n ∈ Finset.range N, ∑ k, (current (lit r s) n k i d - current (blank r s) n k i d)

theorem antisymm (s : ℝ) (N : ℕ) (i : CubicSite) (d : C19Neighbor) :
    transfer r s N (nb i d) (c19Reverse d) = -transfer r s N i d := by
  simp only [transfer,reverseCurrent,← Finset.sum_neg_distrib,neg_sub_neg,neg_sub]

private theorem feedEq {q u : History} {n : ℕ} {i j : CubicSite}
    (x : ∀ l, l = i ∨ l = j → same (q n) (u n) l ∧ same (q (n + 1)) (u (n + 1)) l ∧
      same (q (n + 2)) (u (n + 2)) l) (k : Fin 3) : feed q n k i j = feed u n k i j := by
  obtain ⟨a,b,c⟩ := x i (Or.inl rfl)
  obtain ⟨_,f,_⟩ := x j (Or.inr rfl)
  simp only [feed,pullC,pullP,dc,dp,W,Stage1.InfiniteDynamics.W,a.1,a.2,b.1,b.2,c.1,c.2,f.1,f.2]

theorem untouched (s : ℝ) (N : ℕ) (i : CubicSite) (d : C19Neighbor)
    (hi : i ∉ reach r.A N) (hj : nb i d ∉ reach r.A N) :
    transfer r s N i d = 0 := by
  unfold transfer
  apply Finset.sum_eq_zero
  intro n hn
  have lt := Finset.mem_range.mp hn
  have h (l : CubicSite) (hl : l = i ∨ l = nb i d) :
      same (lit r s n) (blank r s n) l ∧ same (lit r s (n + 1)) (blank r s (n + 1)) l ∧
      same (lit r s (n + 2)) (blank r s (n + 2)) l := by
    have off : l ∉ reach r.A N := by
      rcases hl with rfl|rfl
      · exact hi
      · exact hj
    have u := compact r.a r.e r.A r.c s n l (fun hx => off (reachMono r.A lt.le hx))
    have v := compact r.a r.e r.A r.c s (n + 1) l (fun hx => off (reachMono r.A lt hx))
    exact ⟨u.1,u.2,v.2⟩
  apply Finset.sum_eq_zero
  intro k _
  have m := feedEq (i:=nb i d) (j:=i) (q:=lit r s) (u:=blank r s) (n:=n)
    (fun l hl => h l hl.symm) k
  rw [current,current,feedEq h k,m,sub_self]

/-- The extra shell covers the reverse feed's displacement at the neighbor. -/
theorem outside (s : ℝ) (N : ℕ) (i : CubicSite) (hi : i ∉ reach r.A (N + 1)) (d : C19Neighbor) :
    transfer r s N i d = 0 := by
  rw [reach] at hi
  exact untouched r s N i d (smaller hi) (around hi d)

/-- The weighted sum of directed links crossing the specified half-integer plane. -/
def plane (D : Patch) (t : ℤ) (w J : Bond) :=
  ∑ i ∈ D, ∑ d, if t ≤ depth i ∧ depth (nb i d) < t then w i d * J i d else 0

/-- The unit weight for total crossing work. -/
def mass : Bond := fun _ _ => 1
/-- The average transverse coordinate of the two bond endpoints. -/
def offset (b : ℤ) : Bond := fun i d => (arm b i + arm b (nb i d))/2

/-- The weighted finite-time crossing readout on the full reachable aperture. -/
def scan (t : ℤ) (w : Bond) (s : ℝ) (N : ℕ) :=
  plane (reach r.A (N + 1)) t w (transfer r s N)

theorem complete (t : ℤ) (w : Bond) (s : ℝ) (N : ℕ) {D : Patch}
    (cover : reach r.A (N + 1) ⊆ D) :
    scan r t w s N = plane D t w (transfer r s N) := by
  unfold scan plane
  apply Finset.sum_subset cover
  intro i _ hi
  simp [outside r s N i hi]

set_option maxHeartbeats 500000 in
-- Expanding the finite sums and native update requires additional elaboration steps.
theorem smoothScan (t : ℤ) (w : Bond) (N : ℕ) :
    DifferentiableAt ℝ (fun s => scan r t w s N) 0 := by
  have x := feedSmooth (q:=lit r) (packetSmooth r.a r.e r.A r.c)
  have y := feedSmooth (q:=blank r) (packetSmooth r.a r.e ∅ r.c)
  unfold scan plane
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.fun_sum
  intro d _
  by_cases h : t ≤ depth i ∧ depth (nb i d) < t
  · simp only [h]
    apply DifferentiableAt.const_mul
    unfold transfer
    apply DifferentiableAt.fun_sum
    intro n _
    apply DifferentiableAt.fun_sum
    intro k _
    exact (((x n k i (nb i d)).sub (x n k (nb i d) i)).const_mul (c19Weight d) |>.div_const 2).sub
      (((y n k i (nb i d)).sub (y n k (nb i d) i)).const_mul (c19Weight d) |>.div_const 2)
  · simp only [h]
    exact differentiableAt_const _

theorem scanStart (t : ℤ) (w : Bond) (s : ℝ) : scan r t w s 0 = 0 := by
  simp [scan,plane,transfer]

end LightDeflection.Dynamic.Flyby
