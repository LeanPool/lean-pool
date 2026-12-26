/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Pair
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Scale
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Interfaces.MI
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Helpers for `initialization`

Source: Part V, Section 3.3 (`prop:fb-upper`). The deterministic part of the proof of Proposition
3.4:

* on the cone spanned by the endpoints of the contact segment the supporting form `h` equals the
norm `μ`, so
  `h (A) = μ (A)` and `h (B) = μ (B)` for the road directions `A, B`;
* the running supremum `ballGap` of `g(z) - μ(z)` over the `ℓ¹`-ball of radius `L n` is
nondecreasing, nonnegative
  and `o(n)` once the floor means converge uniformly on balls (`floorMean_uniform`);
* `side_bound`: one patch period of mean `m (C + g(z) - λ_n h(z))`, `z = (n/m) d`, is at most
  `m (C + ballGap n) + |h d|` (the term `|h d|` bounds the change `h(d) / (2 n)` from `h` to `λ_n
  h`);
* `assemble`: the conclusion of `initialization` from the period-mean bounds for the patch roads.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.InitializationAux

open AhlbergHoffman.Strict

variable {μ : PlaneNorm} {f : FlatFace μ}

/-! ### Elementary facts on the plane and the lattice -/

theorem planeL1_nonneg (x : Plane) : 0 ≤ planeL1 x := by
  unfold planeL1; positivity

theorem planeL1_smul (c : ℝ) (x : Plane) : planeL1 (c • x) = |c| * planeL1 x := by
  simp [planeL1, abs_mul, mul_add]

theorem latticeL1_nonneg (z : ℤ × ℤ) : 0 ≤ latticeL1 z := planeL1_nonneg _

theorem toPlane_zero : toPlane (0 : ℤ × ℤ) = 0 := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- A nonzero direction has a nonzero lattice displacement `(n/m) d`. -/
theorem one_le_natAbs_add {d : Plane} (hd : d ≠ 0) {n : ℕ+} {m : ℕ} (hm : 1 ≤ m) {z : ℤ × ℤ}
    (hz : toPlane z = ((n : ℝ) / m) • d) : 1 ≤ z.1.natAbs + z.2.natAbs := by
  by_contra hlt
  have h1 : z.1 = 0 := by omega
  have h2 : z.2 = 0 := by omega
  have hz0 : z = 0 := Prod.ext h1 h2
  have h0 : toPlane z = 0 := by rw [hz0]; exact toPlane_zero
  rw [hz] at h0
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  exact hd ((smul_eq_zero.1 h0).resolve_left (div_pos hn hm0).ne')

/-! ### The supporting form on the face cone -/

/-- On the cone spanned by the endpoints of the contact segment, the supporting form equals the
norm.
-/
theorem h_eq_of_cone (f : FlatFace μ) {x : Plane} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hx : x = α • f.a + β • f.b) : f.h x = μ.val x := by
  have ha : f.h f.a = 1 := by
    have : f.a ∈ {x : Plane | μ.val x ≤ 1 ∧ f.h x = 1} := by
      rw [f.contact_eq]; exact left_mem_segment ℝ _ _
    exact this.2
  have hb : f.h f.b = 1 := by
    have : f.b ∈ {x : Plane | μ.val x ≤ 1 ∧ f.h x = 1} := by
      rw [f.contact_eq]; exact right_mem_segment ℝ _ _
    exact this.2
  have h1 : f.h x = α + β := by
    rw [hx, map_add, map_smul, map_smul, ha, hb]; simp
  have h2 : μ.val x ≤ α + β := by
    calc μ.val x = μ.val (α • f.a + β • f.b) := by rw [hx]
      _ ≤ μ.val (α • f.a) + μ.val (β • f.b) := map_add_le_add _ _ _
      _ = α + β := by
        rw [map_smul_eq_mul, map_smul_eq_mul, f.norm_a, f.norm_b, Real.norm_eq_abs,
          Real.norm_eq_abs,
          abs_of_nonneg hα, abs_of_nonneg hβ]
        ring
  have h3 := f.dominated x
  linarith

theorem directionA_cone (g : RoadGeometry f) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ directionA g = α • f.a + β • f.b := by
  obtain ⟨α₀, β₀, hα₀, hβ₀, h₀⟩ := g.in_cone 0
  obtain ⟨α₁, β₁, hα₁, hβ₁, h₁⟩ := g.in_cone 1
  have hs : (0 : ℝ) ≤ (g.s : ℝ) := by exact_mod_cast g.s_pos.le
  refine ⟨α₀ + g.s * α₁, β₀ + g.s * β₁, add_nonneg hα₀ (mul_nonneg hs hα₁),
    add_nonneg hβ₀ (mul_nonneg hs hβ₁), ?_⟩
  unfold directionA frameV frameW
  rw [h₀, h₁]
  module

theorem directionB_cone (g : RoadGeometry f) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ directionB g = α • f.a + β • f.b := by
  obtain ⟨α₀, β₀, hα₀, hβ₀, h₀⟩ := g.in_cone 0
  obtain ⟨α₁, β₁, hα₁, hβ₁, h₁⟩ := g.in_cone 1
  have hs : (0 : ℝ) ≤ (g.s : ℝ) := by exact_mod_cast g.s_pos.le
  refine ⟨α₁ + g.s * α₀, β₁ + g.s * β₀, add_nonneg hα₁ (mul_nonneg hs hα₀),
    add_nonneg hβ₁ (mul_nonneg hs hβ₀), ?_⟩
  unfold directionB frameV frameW
  rw [h₀, h₁]
  module

theorem h_directionA (g : RoadGeometry f) : f.h (directionA g) = μ.val (directionA g) := by
  obtain ⟨α, β, hα, hβ, h⟩ := directionA_cone g
  exact h_eq_of_cone f hα hβ h

theorem h_directionB (g : RoadGeometry f) : f.h (directionB g) = μ.val (directionB g) := by
  obtain ⟨α, β, hα, hβ, h⟩ := directionB_cone g
  exact h_eq_of_cone f hα hβ h

theorem directionA_ne_zero (g : RoadGeometry f) : directionA g ≠ 0 := by
  intro h
  have h2 := congrArg g.frame h
  have h3 : g.frame (directionA g) = Pi.single 0 1 + (g.s : ℝ) • Pi.single 1 1 := by
    simp [directionA, frameV, frameW]
  rw [h3, map_zero] at h2
  have h4 := congrFun h2 0
  simp at h4

theorem directionB_ne_zero (g : RoadGeometry f) : directionB g ≠ 0 := by
  intro h
  have h2 := congrArg g.frame h
  have h3 : g.frame (directionB g) = Pi.single 1 1 + (g.s : ℝ) • Pi.single 0 1 := by
    simp [directionB, frameV, frameW]
  rw [h3, map_zero] at h2
  have h4 := congrFun h2 1
  simp at h4

/-! ### The running supremum of `g(z) - μ(z)` -/

/-- `sup { max 0 (g z - μ z) : |z|₁ ≤ L n }`, the paper's `f(n) - 1` up to the positive part. -/
noncomputable def ballGap (gm : ℤ × ℤ → ℝ) (μ : PlaneNorm) (L : ℝ) (n : ℕ+) : ℝ :=
  ⨆ z : {z : ℤ × ℤ // latticeL1 z ≤ L * (n : ℝ)}, max 0 (gm z.val - μ.val (toPlane z.val))

theorem ballGap_nonneg (gm : ℤ × ℤ → ℝ) (μ : PlaneNorm) (L : ℝ) (n : ℕ+) :
    0 ≤ ballGap gm μ L n :=
  Real.iSup_nonneg fun _ => le_max_left _ _

theorem ballGap_bddAbove (gm : ℤ × ℤ → ℝ) (μ : PlaneNorm) {w : ℝ} (hw : 0 ≤ w)
    (hlip : ∀ z, gm z ≤ w * latticeL1 z) (L : ℝ) (n : ℕ+) :
    BddAbove (Set.range fun z : {z : ℤ × ℤ // latticeL1 z ≤ L * (n : ℝ)} =>
      max 0 (gm z.val - μ.val (toPlane z.val))) := by
  refine ⟨w * (L * (n : ℝ)), ?_⟩
  rintro _ ⟨z, rfl⟩
  have h1 : w * latticeL1 z.val ≤ w * (L * (n : ℝ)) := mul_le_mul_of_nonneg_left z.property hw
  have h0 : 0 ≤ w * latticeL1 z.val := mul_nonneg hw (latticeL1_nonneg _)
  refine max_le (h0.trans h1) ?_
  have := apply_nonneg μ.val (toPlane z.val)
  linarith [hlip z.val]

theorem le_ballGap {gm : ℤ × ℤ → ℝ} {w : ℝ} (hw : 0 ≤ w) (hlip : ∀ z, gm z ≤ w * latticeL1 z)
    (L : ℝ) (n : ℕ+) {z : ℤ × ℤ} (hz : latticeL1 z ≤ L * (n : ℝ)) :
    gm z - μ.val (toPlane z) ≤ ballGap gm μ L n :=
  (le_max_right _ _).trans (le_ciSup (ballGap_bddAbove gm μ hw hlip L n) (⟨z, hz⟩ :
    {z : ℤ × ℤ // latticeL1 z ≤ L * (n : ℝ)}))

theorem ballGap_mono {gm : ℤ × ℤ → ℝ} {w : ℝ} (hw : 0 ≤ w) (hlip : ∀ z, gm z ≤ w * latticeL1 z)
    {L : ℝ} (hL : 0 ≤ L) {n n' : ℕ+} (hnn : n ≤ n') : ballGap gm μ L n ≤ ballGap gm μ L n' := by
  refine Real.iSup_le (fun z => ?_) (ballGap_nonneg gm μ L n')
  have hz' : latticeL1 z.val ≤ L * (n' : ℝ) := by
    refine z.property.trans (mul_le_mul_of_nonneg_left ?_ hL)
    exact_mod_cast PNat.coe_le_coe _ _ |>.2 hnn
  exact le_ciSup (ballGap_bddAbove gm μ hw hlip L n') (⟨z.val, hz'⟩ :
    {z : ℤ × ℤ // latticeL1 z ≤ L * (n' : ℝ)})

theorem ballGap_le {gm : ℤ × ℤ → ℝ} {L ε : ℝ} (hε : 0 ≤ ε) {n : ℕ+}
    (h : ∀ z : ℤ × ℤ, latticeL1 z ≤ L * (n : ℝ) → |gm z - μ.val (toPlane z)| ≤ ε * (n : ℝ)) :
    ballGap gm μ L n ≤ ε * (n : ℝ) :=
  Real.iSup_le (fun z => max_le (by positivity) ((le_abs_self _).trans (h z.val z.property)))
    (by positivity)

/-! ### One patch period -/

/-- A period of mean `m (C + g(z) - λ_n h(z))` with `z = (n/m) d`, `h d = μ d` and `|d|₁ ≤ L` has
mean at most
`m (C + ballGap n) + |h d|`. -/
theorem side_bound {gm : ℤ × ℤ → ℝ} {w : ℝ} (hw : 0 ≤ w) (hlip : ∀ z, gm z ≤ w * latticeL1 z)
    {L : ℝ} {d : Plane} (hd : f.h d = μ.val d) (hdL : planeL1 d ≤ L)
    {n : ℕ+} {m : ℕ} (hm : 1 ≤ m) {z : ℤ × ℤ} (hz : toPlane z = ((n : ℝ) / m) • d)
    {Cc pm : ℝ} (hpm : pm ≤ m * (Cc + (gm z - tilt n * f.h (toPlane z)))) :
    pm ≤ m * (Cc + ballGap gm μ L n) + |f.h d| := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hn : (0 : ℝ) < (n : ℝ) := by linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hc0 : (0 : ℝ) ≤ (n : ℝ) / m := (div_pos hn hm0).le
  have hcn : (n : ℝ) / m ≤ n := div_le_self hn.le hm1
  have hdnn := planeL1_nonneg d
  have hlat : latticeL1 z ≤ L * (n : ℝ) := by
    unfold latticeL1
    rw [hz, planeL1_smul, abs_of_nonneg hc0]
    calc (n : ℝ) / m * planeL1 d ≤ n * L := mul_le_mul hcn hdL hdnn hn.le
      _ = L * n := mul_comm _ _
  have hg := le_ballGap (μ := μ) hw hlip L n hlat
  have hhz : f.h (toPlane z) = (n / m) * f.h d := by rw [hz, map_smul, smul_eq_mul]
  have hμz : μ.val (toPlane z) = (n / m) * μ.val d := by
    rw [hz, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hc0]
  have hhμ : f.h (toPlane z) = μ.val (toPlane z) := by rw [hhz, hμz, hd]
  have e1 : gm z - tilt n * f.h (toPlane z) =
      (gm z - μ.val (toPlane z)) + f.h (toPlane z) * (1 - tilt n) := by rw [← hhμ]; ring
  have key : (m : ℝ) * (f.h (toPlane z) * (1 - tilt n)) = f.h d / (2 * n) := by
    rw [hhz, tilt]
    field_simp
    ring
  have hkey : f.h d / (2 * n) ≤ |f.h d| := by
    calc f.h d / (2 * n) ≤ |f.h d| / (2 * n) :=
          div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |f.h d| := div_le_self (abs_nonneg _) (by linarith)
  calc pm ≤ m * (Cc + (gm z - tilt n * f.h (toPlane z))) := hpm
    _ = m * (Cc + (gm z - μ.val (toPlane z))) + m * (f.h (toPlane z) * (1 - tilt n)) := by
        rw [e1]; ring
    _ ≤ m * (Cc + ballGap gm μ L n) + |f.h d| := by
        have := mul_le_mul_of_nonneg_left (add_le_add_right hg Cc) hm0.le
        rw [key] at *
        linarith

/-! ### The assembly -/

/-- The conclusion of `initialization` from period-mean bounds `m (C + g(z) - λ_n h(z))` for patch
roads.
-/
theorem assemble {P : Measure Config} [IsProbabilityMeasure P] (g : RoadGeometry f)
    (gm : ℤ × ℤ → ℝ) (w : ℝ) (hw : 0 ≤ w) (hlip : ∀ z, gm z ≤ w * latticeL1 z)
    (hunif : ∀ C ε : ℝ, 0 < C → 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ z : ℤ × ℤ,
      latticeL1 z ≤ C * n → |gm z - μ.val (toPlane z)| ≤ ε * n)
    (Cc : ℝ) (hCc : 0 ≤ Cc) (m : ℕ) (hm : 1 ≤ m) (q : ℕ+)
    (hq : ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → ∃ π : RoadPair P g n, ∃ zA zB : ℤ × ℤ,
      toPlane zA = ((n : ℝ) / m) • directionA g ∧ toPlane zB = ((n : ℝ) / m) • directionB g ∧
      periodMean f.h π.roadA ≤ m * (Cc + (gm zA - tilt n * f.h (toPlane zA))) ∧
      periodMean f.h π.roadB ≤ m * (Cc + (gm zB - tilt n * f.h (toPlane zB)))) :
    ∃ B : ℕ+ → ℝ, Monotone B ∧ (∀ n, 1 ≤ B n) ∧
      Tendsto (fun n : ℕ+ => B n / (n : ℝ)) atTop (𝓝 0) ∧
      ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n →
        ∃ π : RoadPair P g n, π.value ≤ B n := by
  set L : ℝ := planeL1 (directionA g) + planeL1 (directionB g) + 1 with hLdef
  set H : ℝ := |f.h (directionA g)| + |f.h (directionB g)| with hHdef
  have hLA : planeL1 (directionA g) ≤ L := by
    have := planeL1_nonneg (directionB g); linarith
  have hLB : planeL1 (directionB g) ≤ L := by
    have := planeL1_nonneg (directionA g); linarith
  have hLpos : 0 < L := by
    have := planeL1_nonneg (directionA g); have := planeL1_nonneg (directionB g); linarith
  have hH : 0 ≤ H := by positivity
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  refine ⟨fun n => 1 + m * (Cc + ballGap gm μ L n) + H, ?_, ?_, ?_, q, 1, ?_⟩
  · intro n n' hnn
    have := ballGap_mono (μ := μ) hw hlip hLpos.le hnn
    have := mul_le_mul_of_nonneg_left (add_le_add_right this Cc) hm0
    simp only
    linarith
  · intro n
    have h1 := ballGap_nonneg gm μ L n
    have h2 : 0 ≤ (m : ℝ) * (Cc + ballGap gm μ L n) := mul_nonneg hm0 (by linarith)
    simp only
    linarith
  · have he : Tendsto (fun n : ℕ+ => ballGap gm μ L n / (n : ℝ)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hunif L (ε / 2) hLpos (by positivity)
      refine ⟨⟨N₀ + 1, Nat.succ_pos _⟩, fun n hn => ?_⟩
      have hnN : N₀ + 1 ≤ (n : ℕ) := (PNat.coe_le_coe _ _).2 hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
      have h1 : ballGap gm μ L n ≤ ε / 2 * (n : ℝ) :=
        ballGap_le (by positivity) (fun z hz => hN₀ n (by omega) z hz)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (ballGap_nonneg gm μ L n) hnpos.le),
        div_lt_iff₀ hnpos]
      nlinarith [mul_pos hnpos hε]
    have hcast : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨⟨⌈b⌉₊ + 1, Nat.succ_pos _⟩, fun n hn => ?_⟩
      have h1 : ⌈b⌉₊ + 1 ≤ (n : ℕ) := (PNat.coe_le_coe _ _).2 hn
      calc b ≤ ⌈b⌉₊ := Nat.le_ceil b
        _ ≤ (n : ℝ) := by exact_mod_cast (by omega : ⌈b⌉₊ ≤ (n : ℕ))
    have h1 : Tendsto (fun n : ℕ+ => (1 + m * Cc + H) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hcast
    have h2 := he.const_mul (m : ℝ)
    have h3 := h1.add h2
    rw [mul_zero, add_zero] at h3
    refine h3.congr (fun n => ?_)
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
    field_simp
    ring
  · intro n hn _
    obtain ⟨π, zA, zB, hzA, hzB, hA, hB⟩ := hq n hn
    refine ⟨π, ?_⟩
    have hsA := side_bound hw hlip (h_directionA g) hLA hm hzA hA
    have hsB := side_bound hw hlip (h_directionB g) hLB hm hzB hB
    unfold RoadPair.value
    simp only
    have : max (periodMean f.h π.roadA) (periodMean f.h π.roadB) ≤
        m * (Cc + ballGap gm μ L n) + H := by
      refine max_le ?_ ?_
      · have := abs_nonneg (f.h (directionB g)); linarith
      · have := abs_nonneg (f.h (directionA g)); linarith
    linarith

end AhlbergHoffman.Strict.Improvement.InitializationAux
