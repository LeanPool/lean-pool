/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BarrierTunneling.Basic

/-!
# Barrier tunnelling: exponential suppression

Candidate model only. Claims only what Lean proves.

Transmission through `n` evanescent sites is
`(q ^ 2) ^ n`: strictly decreasing in the thickness,
multiplicative when barriers are stacked, and squared
when the thickness doubles. A heterogeneous barrier,
whose sites have different decay factors, is enclosed
by the homogeneous barriers at the extreme factors,
by induction on the site list. The intensity stored
across the sites is a geometric sum with an exact
closed form and a thickness-independent bound. The
decay factor `q` is declared, not derived; see the
fences in `Basic`.
-/

namespace LeanPool.BarrierTunneling

public section

/-! ## Transmission against thickness -/

/-- Main: for `0 < q < 1`, transmission is strictly
decreasing in thickness, each added site multiplies
it by exactly `q ^ 2`, and stacking `n` sites then
`m` sites multiplies the transmissions. Suppression
is exponential in thickness, not linear: equal added
thickness means equal multiplicative factor. -/
theorem transmission_strict_anti {q : Rat}
    (hq0 : 0 < q) (hq1 : q < 1) (n m : Nat) :
    (n < m → transmission q m < transmission q n)
      ∧ (n ≤ m → transmission q m ≤ transmission q n)
      ∧ transmission q (n + 1)
          = q ^ 2 * transmission q n
      ∧ transmission q (n + m)
          = transmission q n * transmission q m := by
  have hq2pos : 0 < q ^ 2 := sq_pos_of_ne (by grind)
  have hq2lt : q ^ 2 < 1 := by
    have h := mul_lt_mul_of_pos hq1
      (show q ≤ 1 by grind)
      (show (0 : Rat) ≤ q by grind) hq0
    grind
  refine ⟨fun h => ?_, fun h => ?_,
    transmission_succ q n, ?_⟩
  · have h1 : transmission q m = (q ^ 2) ^ m :=
      (transmission_pow_form hq0 (by grind) m).1
    have h2 : transmission q n = (q ^ 2) ^ n :=
      (transmission_pow_form hq0 (by grind) n).1
    rw [h1, h2]
    exact pow_strict_anti_exp hq2pos hq2lt h
  · have h1 : transmission q m = (q ^ 2) ^ m :=
      (transmission_pow_form hq0 (by grind) m).1
    have h2 : transmission q n = (q ^ 2) ^ n :=
      (transmission_pow_form hq0 (by grind) n).1
    rw [h1, h2]
    exact pow_le_mono_exp (by grind) (by grind) h
  · unfold transmission
    rw [pow_add_eq, mul_pow_eq]

theorem transmission_ratio {q : Rat} (hq : 0 < q)
    (n : Nat) :
    transmission q (n + 1) / transmission q n
      = q ^ 2 := by
  rw [transmission_succ]
  have hne : transmission q n ≠ 0 :=
    transmission_ne_zero (by grind) n
  grind

theorem transmission_double_thickness (q : Rat)
    (n : Nat) :
    transmission q (2 * n)
      = (transmission q n) ^ 2 := by
  have hstep : 2 * n = n + n := by omega
  rw [hstep]
  unfold transmission
  rw [pow_add_eq, mul_pow_eq]
  grind

theorem transmission_le_of_decay_le {q c : Rat}
    (hq : 0 ≤ q) (hqc : q ≤ c) (n : Nat) :
    transmission q n ≤ transmission c n := by
  unfold transmission
  have hle : q ^ n ≤ c ^ n := pow_le_mono_base hq hqc n
  have hpos : 0 ≤ q ^ n := pow_nonneg_of_nonneg hq n
  have h := mul_le_mul_of_nonneg hle hle hpos hpos
  grind

theorem transmission_strict_mono_decay {q c : Rat}
    (hq : 0 < q) (hqc : q < c) {n : Nat}
    (hn : 0 < n) :
    transmission q n < transmission c n := by
  unfold transmission
  have hlt : q ^ n < c ^ n :=
    pow_strict_mono_base hq hqc hn
  have hpos : 0 < q ^ n := pow_pos_of_pos hq n
  have h := mul_lt_mul_of_pos hlt
    (show q ^ n ≤ c ^ n by grind)
    (show (0 : Rat) ≤ q ^ n by grind) hpos
  grind

/-! ## Heterogeneous barriers: product bounds -/

theorem prodFactors_nil : prodFactors [] = 1 := rfl

theorem prodFactors_cons (f : Rat) (fs : List Rat) :
    prodFactors (f :: fs) = f * prodFactors fs := rfl

theorem prodFactors_pos {factors : List Rat}
    (h : ∀ f ∈ factors, 0 < f) :
    0 < prodFactors factors := by
  induction factors with
  | nil => grind [prodFactors]
  | cons f fs ih =>
    rw [prodFactors_cons]
    apply Rat.mul_pos
    · exact h f (by simp)
    · exact ih (fun x hx => h x (by simp [hx]))

theorem prodFactors_nonneg {factors : List Rat}
    (h : ∀ f ∈ factors, 0 ≤ f) :
    0 ≤ prodFactors factors := by
  induction factors with
  | nil => grind [prodFactors]
  | cons f fs ih =>
    rw [prodFactors_cons]
    exact Rat.mul_nonneg (h f (by simp))
      (ih (fun x hx => h x (by simp [hx])))

theorem prodFactors_append (fs gs : List Rat) :
    prodFactors (fs ++ gs)
      = prodFactors fs * prodFactors gs := by
  induction fs with
  | nil => grind [prodFactors]
  | cons f fs ih =>
    have hstep : (f :: fs) ++ gs = f :: (fs ++ gs) := rfl
    rw [hstep, prodFactors_cons, prodFactors_cons, ih]
    grind

theorem prodFactors_replicate (q : Rat) (n : Nat) :
    prodFactors (List.replicate n q) = q ^ n := by
  induction n with
  | zero => grind [prodFactors]
  | succ k ih =>
    have hstep : List.replicate (k + 1) q
        = q :: List.replicate k q := rfl
    rw [hstep, prodFactors_cons, ih, pow_succ_eq]
    grind

theorem prodFactors_lower {lo : Rat} (hlo : 0 ≤ lo)
    (factors : List Rat)
    (h : ∀ f ∈ factors, lo ≤ f) :
    lo ^ factors.length ≤ prodFactors factors := by
  induction factors with
  | nil => simp [prodFactors]
  | cons f fs ih =>
    have hf : lo ≤ f := h f (by simp)
    have hfs := ih (fun x hx => h x (by simp [hx]))
    have hlen : (f :: fs).length = fs.length + 1 := rfl
    rw [hlen, pow_succ_eq, prodFactors_cons]
    have hcomm : f * prodFactors fs
        = prodFactors fs * f := by grind
    rw [hcomm]
    exact mul_le_mul_of_nonneg hfs hf
      (pow_nonneg_of_nonneg hlo fs.length) hlo

theorem prodFactors_upper {lo hi : Rat}
    (hlo : 0 ≤ lo) (factors : List Rat)
    (h : ∀ f ∈ factors, lo ≤ f ∧ f ≤ hi) :
    prodFactors factors ≤ hi ^ factors.length := by
  induction factors with
  | nil => simp [prodFactors]
  | cons f fs ih =>
    have hf := h f (by simp)
    have hfs := ih (fun x hx => h x (by simp [hx]))
    have hlen : (f :: fs).length = fs.length + 1 := rfl
    rw [hlen, pow_succ_eq, prodFactors_cons]
    have hpos : 0 ≤ prodFactors fs :=
      prodFactors_nonneg
        (fun x hx => by
          have hx' := h x (by simp [hx])
          grind)
    have hcomm : f * prodFactors fs
        = prodFactors fs * f := by grind
    rw [hcomm]
    exact mul_le_mul_of_nonneg hfs hf.2 hpos
      (by grind)

/-- Main: a heterogeneous barrier whose every site
factor lies in `[lo, hi]` has total amplitude factor
between `lo ^ length` and `hi ^ length`, by induction
on the site list; the homogeneous barrier is the
replicate case and recovers `q ^ n` exactly. Product
bounds, not a fitted effective factor: any site
outside the interval voids the enclosure, which is
one of the falsification routes in `Falsification`. -/
theorem heterogeneous_product_bounds
    {lo hi : Rat} (hlo : 0 ≤ lo)
    (factors : List Rat)
    (h : ∀ f ∈ factors, lo ≤ f ∧ f ≤ hi) :
    lo ^ factors.length ≤ prodFactors factors
      ∧ prodFactors factors ≤ hi ^ factors.length
      ∧ (∀ q : Rat, ∀ n : Nat,
          prodFactors (List.replicate n q) = q ^ n) :=
  ⟨prodFactors_lower hlo factors
      (fun f hf => (h f hf).1),
    prodFactors_upper hlo factors h,
    fun q n => prodFactors_replicate q n⟩

theorem heteroAmplitude_bounds {a0 lo hi : Rat}
    (ha0 : 0 ≤ a0) (hlo : 0 ≤ lo)
    (factors : List Rat)
    (h : ∀ f ∈ factors, lo ≤ f ∧ f ≤ hi) :
    a0 * lo ^ factors.length
        ≤ heteroAmplitude a0 factors
      ∧ heteroAmplitude a0 factors
          ≤ a0 * hi ^ factors.length := by
  unfold heteroAmplitude
  have hb := heterogeneous_product_bounds hlo factors h
  constructor
  · exact Rat.mul_le_mul_of_nonneg_left hb.1 ha0
  · exact Rat.mul_le_mul_of_nonneg_left hb.2.1 ha0

theorem heteroTransmission_bounds {lo hi : Rat}
    (hlo : 0 ≤ lo) (factors : List Rat)
    (h : ∀ f ∈ factors, lo ≤ f ∧ f ≤ hi) :
    transmission lo factors.length
        ≤ (prodFactors factors) ^ 2
      ∧ (prodFactors factors) ^ 2
          ≤ transmission hi factors.length := by
  unfold transmission
  have hb := heterogeneous_product_bounds hlo factors h
  have hpos : 0 ≤ lo ^ factors.length :=
    pow_nonneg_of_nonneg hlo factors.length
  constructor
  · have hmul := mul_le_mul_of_nonneg hb.1 hb.1
      hpos hpos
    grind
  · have hpos' : 0 ≤ prodFactors factors := by grind
    have hmul := mul_le_mul_of_nonneg hb.2.1 hb.2.1
      hpos' hpos'
    grind

/-! ## Stored intensity: geometric sums -/

theorem geomSum_succ (r : Rat) (n : Nat) :
    geomSum r (n + 1) = geomSum r n + r ^ n := rfl

theorem geomSum_mul_sub (r : Rat) (n : Nat) :
    (1 - r) * geomSum r n = 1 - r ^ n := by
  induction n with
  | zero => grind [geomSum]
  | succ k ih =>
    rw [geomSum_succ, pow_succ_eq]
    grind

theorem geomSum_closed {r : Rat} (hr : r ≠ 1)
    (n : Nat) :
    geomSum r n = (1 - r ^ n) / (1 - r) := by
  have h := geomSum_mul_sub r n
  grind

theorem geomSum_nonneg {r : Rat} (hr : 0 ≤ r)
    (n : Nat) : 0 ≤ geomSum r n := by
  induction n with
  | zero => grind [geomSum]
  | succ k ih =>
    rw [geomSum_succ]
    have := pow_nonneg_of_nonneg hr k
    grind

theorem geomSum_mono {r : Rat} (hr : 0 ≤ r)
    {n m : Nat} (h : n ≤ m) :
    geomSum r n ≤ geomSum r m := by
  have key : ∀ k : Nat,
      geomSum r n ≤ geomSum r (n + k) := by
    intro k
    induction k with
    | zero => grind
    | succ j ih =>
      have hstep : n + (j + 1) = (n + j) + 1 := by omega
      rw [hstep, geomSum_succ]
      have hnn := pow_nonneg_of_nonneg hr (n + j)
      grind
  obtain ⟨k, hk⟩ : ∃ k : Nat, m = n + k :=
    ⟨m - n, by omega⟩
  rw [hk]
  exact key k

theorem geomSum_split (r : Rat) (n m : Nat) :
    geomSum r (n + m)
      = geomSum r n + r ^ n * geomSum r m := by
  induction m with
  | zero => grind [geomSum]
  | succ k ih =>
    have hstep : n + (k + 1) = (n + k) + 1 := by omega
    rw [hstep, geomSum_succ, geomSum_succ, ih,
      pow_add_eq]
    grind

/-- Main: the stored-intensity geometric sum has the
exact closed form `(1 - r ^ n) / (1 - r)`, is at
least `1` once one site is present, increases with
thickness, and is bounded above by `1 / (1 - r)`
independently of thickness for `0 ≤ r < 1`. With
`r = q ^ 2`: however thick the barrier, the total
intensity stored across its sites stays below
`1 / (1 - q ^ 2)` times the incident intensity,
while the transmitted fraction falls without bound
in the exponent. Stored and transmitted intensity
behave oppositely in thickness. -/
theorem geometric_stored_sum {r : Rat}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (n : Nat) :
    geomSum r n = (1 - r ^ n) / (1 - r)
      ∧ geomSum r (n + 1) ≥ 1
      ∧ geomSum r n ≤ 1 / (1 - r)
      ∧ geomSum r n ≤ geomSum r (n + 1) := by
  refine ⟨geomSum_closed (by grind) n, ?_, ?_, ?_⟩
  · rw [geomSum_succ]
    have hnn := geomSum_nonneg hr0 n
    have hpow : (0 : Rat) ≤ r ^ n :=
      pow_nonneg_of_nonneg hr0 n
    by_cases hn : n = 0
    · rw [hn]; grind [geomSum]
    · have hmono : geomSum r 1 ≤ geomSum r (n + 1) :=
        geomSum_mono hr0 (by omega)
      grind [geomSum]
  · rw [geomSum_closed (by grind) n]
    apply div_le_of_le_mul (by grind)
    have hpow : (0 : Rat) ≤ r ^ n :=
      pow_nonneg_of_nonneg hr0 n
    have h1 : (1 : Rat) / (1 - r) * (1 - r) = 1 := by
      grind
    grind
  · exact geomSum_mono hr0 (by omega)

theorem stored_intensity_bound {q : Rat}
    (hq0 : 0 < q) (hq1 : q < 1) (n : Nat) :
    geomSum (q ^ 2) n ≤ 1 / (1 - q ^ 2)
      ∧ 1 / (1 - q ^ 2) ≤ 1 / (1 - q) := by
  have hq2 : q ^ 2 < 1 := by
    have h := mul_lt_mul_of_pos hq1
      (show q ≤ 1 by grind)
      (show (0 : Rat) ≤ q by grind) hq0
    grind
  constructor
  · exact (geometric_stored_sum (sq_nonneg q) hq2 n).2.2.1
  · have hq2le : q ^ 2 ≤ q := by
      have h := Rat.mul_le_mul_of_nonneg_left
        (show q ≤ 1 by grind)
        (show (0 : Rat) ≤ q by grind)
      grind
    rw [div_le_iff_of_pos (by grind)]
    have heq : 1 / (1 - q) * (1 - q ^ 2)
        = (1 - q ^ 2) / (1 - q) := by grind
    rw [heq]
    apply le_div_of_mul_le (by grind)
    grind

/-! ## Exponential suppression, packaged -/

/-- Main: exponential suppression with an explicit
rate. If `0 < q ≤ c < 1` then transmission through
`n` sites is at most `(c ^ 2) ^ n`; doubling the
thickness squares the transmission; and the concrete
rate `q ≤ 1 / 2` gives transmission at most
`(1 / 4) ^ n`, so ten sites already suppress below
one part in a million. The bound is attained at
`q = c`, so the rate cannot be improved without a
better bound on `q`. -/
theorem exponential_suppression {q c : Rat}
    (hq0 : 0 < q) (hqc : q ≤ c) (hc1 : c < 1)
    (n : Nat) :
    transmission q n ≤ (c ^ 2) ^ n
      ∧ transmission q (2 * n)
          = (transmission q n) ^ 2
      ∧ (q ≤ 1 / 2 → transmission q n ≤ (1 / 4) ^ n)
      ∧ transmission c n = (c ^ 2) ^ n := by
  have hc0 : 0 < c := by grind
  refine ⟨?_, transmission_double_thickness q n,
    fun hhalf => ?_,
    (transmission_pow_form hc0 (by grind) n).1⟩
  · have h1 := transmission_le_of_decay_le
      (show (0 : Rat) ≤ q by grind) hqc n
    have h2 := (transmission_pow_form hc0
      (by grind) n).1
    grind
  · have h1 := transmission_le_of_decay_le
      (show (0 : Rat) ≤ q by grind) hhalf n
    have h2 := (transmission_pow_form
      (show (0 : Rat) < 1 / 2 by grind)
      (by grind) n).1
    have hsq : ((1 : Rat) / 2) ^ 2 = 1 / 4 := by grind
    rw [hsq] at h2
    grind

theorem suppression_ten_sites {q : Rat}
    (hq0 : 0 < q) (hhalf : q ≤ 1 / 2) :
    transmission q 10 < 1 / 1000000 := by
  have h := (exponential_suppression hq0 hhalf
    (by grind) 10).2.2.1 hhalf
  grind

end

end LeanPool.BarrierTunneling
