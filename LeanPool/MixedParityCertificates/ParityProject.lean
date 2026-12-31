/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MixedParityCertificates.ParityRankSplit

/-!
# Fault projection for integer hyperconnectivity rows

Coordinate j*r+u receives the power of the label at the opposite endpoint.
Removing one vertex applies a first difference in the exponent and a
second factor at the current vertex. The same map acts on every row of
the dependence. A finite list of removed vertices may contain repetitions.
-/

@[expose] public section
namespace ParityProject

open ParityRankSplit

/-- An integer label for every natural number vertex index. -/
abbrev Label := Nat → Int
/-- An ordered pair of natural number endpoint indices. -/
abbrev Edge := Nat × Nat
/-- A binary relation on natural number vertex indices. -/
abbrev Rel := Nat → Nat → Prop

/-- The row with entry s^(i/r) when i modulo r equals u and zero elsewhere. -/
def spike (r u : Nat) (s : Int) : Row :=
  fun i => if i%r = u then s^(i/r) else 0

/-- The first endpoint spike minus the second, each using the opposite endpoint label. -/
def row (r : Nat) (t : Label) (e : Edge) : Row :=
  fun i => spike r e.1 (t e.2) i - spike r e.2 (t e.1) i

/-- The list of signed edge rows in the order of the given edge list. -/
def rows (r : Nat) (t : Label) (es : List Edge) := es.map (row r t)

theorem row_at {r u : Nat} (hu : u < r) (t : Label) (e : Edge) (j : Nat) :
    row r t e (j*r+u) =
      (if u = e.1 then (t e.2)^j else 0) - (if u = e.2 then (t e.1)^j else 0) := by
  have hr : 0 < r := by omega
  have hm : (j*r+u)%r = u := by
    rw [Nat.add_comm, Nat.mul_comm j r, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  have hd : (j*r+u)/r = j := by
    rw [Nat.add_comm, Nat.mul_comm j r, Nat.add_mul_div_left _ _ hr,
      Nat.div_eq_of_lt hu, Nat.zero_add]
  unfold row spike
  rw [hm, hd]

theorem row_reverse (r : Nat) (t : Label) (u v i : Nat) :
    row r t (v,u) i = -row r t (u,v) i := by
  change spike r v (t u) i - spike r u (t v) i =
    -(spike r u (t v) i - spike r v (t u) i)
  omega

/-- An integer relation with a nonzero distinguished coefficient, checked
on precisely the first k blocks. -/
def Dependency (r k : Nat) (t : Label) (es : List Edge) (e : Edge) : Prop :=
  ∃ (a : Int) (x : Row), a ≠ 0 ∧ span (rows r t es) x ∧
    ∀ i, i < k*r → axpy (row r t e) a x i = 0

theorem dependency_iff (r k : Nat) (t : Label) (es : List Edge) (e : Edge) :
    Dependency r k t es e ↔ ¬ Independent (k*r) (span (rows r t es)) (row r t e) := by
  constructor
  · rintro ⟨a, x, nz, hx, zero⟩ free
    obtain ⟨i, hi, ne⟩ := free a x nz hx
    exact ne (zero i hi)
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro a x nz hx
    apply Classical.byContradiction
    intro none
    refine no ⟨a, x, nz, hx, ?_⟩
    intro i hi
    exact Classical.byContradiction (fun ne => none ⟨i, hi, ne⟩)

/-! ## One removed vertex -/

/-- The row with entry (t(i % r) - t(z)) * (x(r+i) - t(z)*x(i)) at index i. -/
def lower (r : Nat) (t : Label) (z : Nat) (x : Row) : Row :=
  fun i => (t (i%r)-t z)*(x (r+i)-t z*x i)

/-- The product of the two endpoint labels after subtracting the label of z from each. -/
def factor (t : Label) (z : Nat) (e : Edge) : Int :=
  (t e.1-t z)*(t e.2-t z)

private theorem distribute_sub (c d a b x y : Int) :
    c*((a-b)-d*(x-y)) = c*(a-d*x)-c*(b-d*y) := by
  rw [← Int.mul_sub c (a-d*x) (b-d*y), Int.mul_sub d]
  exact congrArg (fun u : Int => c*u) (show a-b-(d*x-d*y) = (a-d*x)-(b-d*y) by omega)

private theorem distribute_axpy (c d a b x y w : Int) :
    c*((a*b+x)-d*(a*y+w)) = a*(c*(b-d*y))+c*(x-d*w) := by
  have split : (a*b+x)-d*(a*y+w) = a*(b-d*y)+(x-d*w) := by
    rw [Int.mul_add d, Int.mul_sub a, ← Int.mul_assoc d, ← Int.mul_assoc a,
      Int.mul_comm d a]
    omega
  rw [split, Int.mul_add c, show c*(a*(b-d*y)) = a*(c*(b-d*y)) by ac_rfl]

theorem lower_axpy (r : Nat) (t : Label) (z : Nat) (v : Row) (a : Int) (x : Row) :
    lower r t z (axpy v a x) = axpy (lower r t z v) a (lower r t z x) := by
  funext i
  exact distribute_axpy (t (i%r)-t z) (t z) a (v (r+i)) (x (r+i)) (v i) (x i)

theorem lower_spike {r : Nat} (hr : 0 < r) (t : Label) (z u : Nat) (s : Int) (i : Nat) :
    lower r t z (spike r u s) i = (t u-t z)*(s-t z)*spike r u s i := by
  unfold lower spike
  have hd : (r+i)/r = i/r+1 := by rw [Nat.add_div_left i hr] <;> omega
  rw [Nat.add_mod_left, hd]
  by_cases e : i%r = u
  · rw [ite_eq_left e, ite_eq_left e, e, Int.pow_succ, Int.mul_comm (s^(i/r)) s,
      ← Int.sub_mul, Int.mul_assoc]
  · simp [e]

/-- Every edge row acquires the two endpoint factors. -/
theorem lower_row {r : Nat} (hr : 0 < r) (t : Label) (z : Nat) (e : Edge) (i : Nat) :
    lower r t z (row r t e) i = factor t z e * row r t e i := by
  let x := spike r e.1 (t e.2)
  let y := spike r e.2 (t e.1)
  calc
    _ = lower r t z x i - lower r t z y i :=
      distribute_sub (t (i%r)-t z) (t z) (x (r+i)) (y (r+i)) (x i) (y i)
    _ = _ := by
      unfold x y factor row
      rw [lower_spike hr, lower_spike hr, Int.mul_comm (t e.2-t z) (t e.1-t z),
        Int.mul_sub ((t e.1-t z)*(t e.2-t z))]

theorem lower_edge {r : Nat} (hr : 0 < r) (t : Label) (z : Nat) (e : Edge)
    (a : Int) (x : Row) :
    lower r t z (axpy (row r t e) a x) =
      axpy (row r t e) (a*factor t z e) (lower r t z x) := by
  rw [lower_axpy]
  funext i
  unfold axpy
  rw [lower_row hr, Int.mul_assoc]

theorem lower_zero {r k : Nat} {t : Label} {z : Nat} {x : Row}
    (zero : ∀ i, i < (k+1)*r → x i = 0) :
    ∀ i, i < k*r → lower r t z x i = 0 := by
  intro i hi
  rw [Nat.add_mul, Nat.one_mul] at zero
  unfold lower
  rw [zero (r+i) (by omega), zero i (by omega)]
  simp

/-! ## Iteration over a covering list -/

/-- Apply the single vertex lowering map once per list entry in the given order. -/
def project (r : Nat) (t : Label) : List Nat → Row → Row
  | [], x => x
  | z :: zs, x => project r t zs (lower r t z x)

/-- The product of the edge factors over the listed vertices, counting repetitions. -/
def weight (t : Label) (e : Edge) : List Nat → Int
  | [] => 1
  | z :: zs => factor t z e * weight t e zs

theorem project_edge {r : Nat} (hr : 0 < r) (t : Label) (Z : List Nat) (e : Edge)
    (a : Int) (x : Row) :
    project r t Z (axpy (row r t e) a x) =
      axpy (row r t e) (a*weight t e Z) (project r t Z x) := by
  induction Z generalizing a x with
  | nil => simp [project, weight]
  | cons z zs ih =>
    rw [project, project, weight, lower_edge hr, ih, Int.mul_assoc]

theorem project_zero {r k : Nat} {x : Row} (t : Label) (Z : List Nat)
    (zero : ∀ i, i < (Z.length+k)*r → x i = 0) :
    ∀ i, i < k*r → project r t Z x i = 0 := by
  induction Z generalizing x with
  | nil =>
    rw [List.length_nil, Nat.zero_add] at zero
    exact zero
  | cons z zs ih =>
    rw [List.length_cons, show zs.length+1+k = zs.length+k+1 by omega] at zero
    exact ih (x := lower r t z x) (lower_zero zero)

theorem project_null (r : Nat) (t : Label) (Z : List Nat) :
    project r t Z (fun _ => 0) = fun _ => 0 := by
  induction Z with
  | nil => rfl
  | cons z zs ih =>
    have h : lower r t z (fun _ => 0) = fun _ => 0 := by
      funext i
      simp [lower]
    rw [project, h, ih]

/-- Evaluation at s of the monic polynomial with the listed roots. -/
def roots (t : Label) (s : Int) : List Nat → Int
  | [] => 1
  | z :: zs => (s-t z)*roots t s zs

theorem weight_roots (t : Label) (e : Edge) (Z : List Nat) :
    weight t e Z = roots t (t e.1) Z * roots t (t e.2) Z := by
  induction Z with
  | nil => simp [weight, roots]
  | cons z zs ih =>
    rw [weight, roots, roots, ih, factor]
    ac_rfl

theorem project_row {r : Nat} (hr : 0 < r) (t : Label) (Z : List Nat) (e : Edge) (i : Nat) :
    project r t Z (row r t e) i =
      roots t (t e.1) Z * roots t (t e.2) Z * row r t e i := by
  have unit : axpy (row r t e) 1 (fun _ => 0) = row r t e := by
    funext k
    simp [axpy]
  have eq := project_edge hr t Z e 1 (fun _ => 0)
  rw [unit, project_null, Int.one_mul, weight_roots] at eq
  rw [eq]
  simp [axpy]

private theorem nz_mul {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 := by
  have square (x : Int) (ne : x ≠ 0) : 0 < x*x := by
    by_cases pos : 0 < x
    · exact Int.mul_pos pos pos
    · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
  intro e
  have h := Int.mul_pos (square a ha) (square b hb)
  rw [show a*a*(b*b) = a*b*(a*b) by ac_rfl, e] at h
  omega

theorem weight_nonzero {t : Label} {e : Edge} {Z : List Nat}
    (away : ∀ z, z ∈ Z → t e.1 ≠ t z ∧ t e.2 ≠ t z) : weight t e Z ≠ 0 := by
  induction Z with
  | nil => exact (by omega : (1 : Int) ≠ 0)
  | cons z zs ih =>
    have h := away z (by simp)
    have l : t e.1-t z ≠ 0 := by omega
    have r : t e.2-t z ≠ 0 := by omega
    rw [weight]
    exact nz_mul (nz_mul l r) (ih (fun u hu => away u (List.mem_cons_of_mem _ hu)))

theorem weight_zero {e : Edge} {Z : List Nat} (t : Label)
    (hit : e.1 ∈ Z ∨ e.2 ∈ Z) : weight t e Z = 0 := by
  induction Z with
  | nil => simp at hit
  | cons z zs ih =>
    rw [weight]
    by_cases lo : e.1 = z
    · simp [factor, lo]
    by_cases hi : e.2 = z
    · simp [factor, hi]
    have rest : e.1 ∈ zs ∨ e.2 ∈ zs := by
      simpa [lo, hi] using hit
    rw [ih rest, Int.mul_zero]

/-! ## Removal of rows incident with the covering list -/

/-- The edges with both endpoints outside Z, kept in their original order. -/
def survivors (Z : List Nat) (es : List Edge) : List Edge :=
  es.filter (fun e => decide (e.1 ∉ Z ∧ e.2 ∉ Z))

theorem mem_survivors {Z : List Nat} {es : List Edge} {e : Edge} :
    e ∈ survivors Z es ↔ e ∈ es ∧ e.1 ∉ Z ∧ e.2 ∉ Z := by
  simp [survivors]

theorem project_span {r : Nat} (hr : 0 < r) (t : Label) (Z : List Nat)
    {es : List Edge} {x : Row} (hx : span (rows r t es) x) :
    span (rows r t (survivors Z es)) (project r t Z x) := by
  induction es generalizing x with
  | nil =>
    change x = (fun _ => 0) at hx
    rw [hx, project_null]
    exact (closed_span _).zero
  | cons e es ih =>
    change adjoin (span (rows r t es)) (row r t e) x at hx
    obtain ⟨a, u, hu, rfl⟩ := hx
    have old := ih hu
    rw [project_edge hr]
    by_cases hit : e.1 ∈ Z ∨ e.2 ∈ Z
    · have discard : survivors Z (e :: es) = survivors Z es := by
        rcases hit with h | h <;> simp [survivors, h]
      have zero : axpy (row r t e) (a*weight t e Z) (project r t Z u) = project r t Z u := by
        funext i
        simp [axpy, weight_zero t hit]
      rw [discard, zero]
      exact old
    · have left : e.1 ∉ Z := fun h => hit (Or.inl h)
      have right : e.2 ∉ Z := fun h => hit (Or.inr h)
      have keep : survivors Z (e :: es) = e :: survivors Z es := by
        simp [survivors, left, right]
      rw [keep]
      change adjoin (span (rows r t (survivors Z es))) (row r t e) _
      exact ⟨a*weight t e Z, _, old, rfl⟩

/-- A nonzero distinguished coefficient survives. No normalization by
division is needed, and the lower dimension j is arbitrary. -/
theorem Dependency.project {r k j : Nat} {t : Label} {es : List Edge} {e : Edge}
    (h : Dependency r k t es e) (hr : 0 < r) (Z : List Nat)
    (budget : Z.length+j ≤ k)
    (away : ∀ z, z ∈ Z → t e.1 ≠ t z ∧ t e.2 ≠ t z) :
    Dependency r j t (survivors Z es) e := by
  obtain ⟨a, x, nz, hx, eq⟩ := h
  refine ⟨a*weight t e Z, ParityProject.project r t Z x, nz_mul nz (weight_nonzero away),
    project_span hr t Z hx, ?_⟩
  have zero : ∀ i, i < (Z.length+j)*r → axpy (row r t e) a x i = 0 :=
    fun i hi => eq i (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right r budget))
  have p := project_zero (k := j) t Z zero
  rw [project_edge hr] at p
  exact p

theorem project_nonindependent {r k j : Nat} {t : Label} {es : List Edge} {e : Edge}
    (h : ¬ Independent (k*r) (span (rows r t es)) (row r t e)) (hr : 0 < r)
    (Z : List Nat) (budget : Z.length+j ≤ k)
    (away : ∀ z, z ∈ Z → t e.1 ≠ t z ∧ t e.2 ≠ t z) :
    ¬ Independent (j*r) (span (rows r t (survivors Z es))) (row r t e) :=
  (dependency_iff _ _ _ _ _).mp
    (((dependency_iff _ _ _ _ _).mpr h).project hr Z budget away)

/-! ## Two-coordinate tests on a finite graph -/

/-- The affine function at u evaluated at t v equals the function at v evaluated at t u. -/
def AffEq (t A B : Label) (u v : Nat) : Prop :=
  A u + t v * B u = A v + t u * B v

/-- Any A and B satisfying the affine equations on H satisfy the equation at the pair (a,b). -/
def AffClosed (t : Label) (H : Rel) (a b : Nat) : Prop :=
  ∀ A B, (∀ u v, H u v → AffEq t A B u v) → AffEq t A B a b

/-- Each ordered pair in H has an endpoint in Z or belongs to J. -/
def Covers (H J : Rel) (Z : List Nat) : Prop :=
  ∀ u v, H u v → u ∈ Z ∨ v ∈ Z ∨ J u v

/-- The sum of x(i) times A(i) and x(r+i) times B(i). -/
def entry (r : Nat) (A B : Label) (x : Row) (i : Nat) : Int :=
  x i*A i + x (r+i)*B i

/-- The sum of the first and second block entries weighted by A and B respectively. -/
def test (r : Nat) (A B : Label) (x : Row) := isum (entry r A B x) r

theorem test_axpy (r : Nat) (A B : Label) (v : Row) (a : Int) (x : Row) :
    test r A B (axpy v a x) = a*test r A B v + test r A B x := by
  have point (i : Nat) :
      entry r A B (axpy v a x) i = a*entry r A B v i + entry r A B x i := by
    unfold entry axpy
    rw [Int.add_mul, Int.add_mul, Int.mul_assoc a, Int.mul_assoc a, Int.mul_add a]
    omega
  have aux (n : Nat) :
      isum (entry r A B (axpy v a x)) n =
        a*isum (entry r A B v) n + isum (entry r A B x) n := by
    induction n with
    | zero => simp [isum]
    | succ n ih =>
      rw [isum, isum, isum, ih, point n, Int.mul_add a (isum (entry r A B v) n)]
      omega
  exact aux r

theorem test_zero {r : Nat} {x : Row} (A B : Label) (h : ∀ i, i < 2*r → x i = 0) :
    test r A B x = 0 := by
  have aux (n : Nat) (le : n ≤ r) : isum (entry r A B x) n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [isum, ih (by omega)]
      unfold entry
      rw [h n (by omega), h (r+n) (by omega)]
      simp
  exact aux r (Nat.le_refl _)

private theorem sum_at {x : Row} {u n : Nat} (c : Int)
    (h : ∀ i, i < n → x i = if i = u then c else 0) :
    isum x n = if u < n then c else 0 := by
  induction n with
  | zero => simp [isum]
  | succ n ih =>
    rw [isum, ih (fun i hi => h i (by omega)), h n (by omega)]
    by_cases e : n = u
    · subst n
      simp
    · by_cases lt : u < n
      · simp [e, lt, show u < n+1 by omega]
      · simp [e, lt, show ¬ u < n+1 by omega]

theorem test_spike {r u : Nat} (hu : u < r) (A B : Label) (s : Int) :
    test r A B (spike r u s) = A u + s*B u := by
  have hr : 0 < r := by omega
  have point (i : Nat) (hi : i < r) :
      entry r A B (spike r u s) i = if i = u then A u+s*B u else 0 := by
    have hd : (r+i)/r = 1 := by
      rw [Nat.add_div_left i hr, Nat.div_eq_of_lt hi] <;> rfl
    unfold entry spike
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, hd]
    by_cases e : i = u <;> simp [e, Int.pow_one]
  unfold test
  rw [sum_at (A u+s*B u) point, ite_eq_left hu]

theorem test_row {r : Nat} {e : Edge} (hu : e.1 < r) (hv : e.2 < r)
    (t A B : Label) : test r A B (row r t e) =
      (A e.1 + t e.2*B e.1) - (A e.2 + t e.1*B e.2) := by
  let x := spike r e.1 (t e.2)
  let y := spike r e.2 (t e.1)
  have point (i : Nat) :
      entry r A B (row r t e) i = entry r A B x i - entry r A B y i := by
    change (x i-y i)*A i + (x (r+i)-y (r+i))*B i =
      (x i*A i+x (r+i)*B i) - (y i*A i+y (r+i)*B i)
    rw [Int.sub_mul, Int.sub_mul]
    omega
  have aux (n : Nat) :
      isum (entry r A B (row r t e)) n = isum (entry r A B x) n-isum (entry r A B y) n := by
    induction n with
    | zero => simp [isum]
    | succ n ih =>
      rw [isum, isum, isum, ih, point n]
      omega
  calc
    _ = test r A B x - test r A B y := aux r
    _ = _ := by unfold x y; rw [test_spike hu, test_spike hv]

theorem test_span {r : Nat} {t A B : Label} {es : List Edge} {x : Row}
    (hx : span (rows r t es) x)
    (ok : ∀ e, e ∈ es → e.1 < r ∧ e.2 < r ∧ AffEq t A B e.1 e.2) :
    test r A B x = 0 := by
  induction es generalizing x with
  | nil =>
    change x = (fun _ => 0) at hx
    subst x
    exact test_zero A B (fun _ _ => rfl)
  | cons e es ih =>
    change adjoin (span (rows r t es)) (row r t e) x at hx
    obtain ⟨a, u, hu, rfl⟩ := hx
    obtain ⟨lo, hi, eq⟩ := ok e (by simp)
    have old := ih hu (fun d hd => ok d (List.mem_cons_of_mem _ hd))
    unfold AffEq at eq
    rw [test_axpy, test_row (e := e) lo hi, eq, Int.sub_self, Int.mul_zero, old, Int.add_zero]

theorem Dependency.affine {r : Nat} {t A B : Label} {es : List Edge} {e : Edge}
    (h : Dependency r 2 t es e) (lo : e.1 < r) (hi : e.2 < r)
    (ok : ∀ d, d ∈ es → d.1 < r ∧ d.2 < r ∧ AffEq t A B d.1 d.2) :
    AffEq t A B e.1 e.2 := by
  obtain ⟨a, x, nz, hx, zero⟩ := h
  have total := test_zero A B zero
  rw [test_axpy, test_span hx ok, Int.add_zero, test_row (e := e) lo hi] at total
  unfold AffEq
  apply Classical.byContradiction
  intro bad
  have ne : (A e.1 + t e.2*B e.1) - (A e.2 + t e.1*B e.2) ≠ 0 := by omega
  exact nz_mul nz ne total

/-- H is the old support excluding the tested pair. J can contain
additional surviving edges. Only the chosen orientations of the listed
rows need to belong to H. -/
theorem project_affine {r k : Nat} {t : Label} {es : List Edge} {H J : Rel}
    {a b : Nat} (ha : a < r) (hb : b < r)
    (listed : ∀ e, e ∈ es → e.1 < r ∧ e.2 < r ∧ H e.1 e.2)
    (dep : Dependency r k t es (a,b)) (Z : List Nat)
    (budget : Z.length+2 ≤ k) (away : ∀ z, z ∈ Z → t a ≠ t z ∧ t b ≠ t z)
    (cover : Covers H J Z) : AffClosed t J a b := by
  have two := dep.project (j := 2) (by omega) Z budget away
  intro A B testJ
  refine two.affine (A := A) (B := B) ha hb ?_
  intro e he
  obtain ⟨old, left, right⟩ := mem_survivors.mp he
  obtain ⟨lo, hi, edge⟩ := listed e old
  refine ⟨lo, hi, testJ _ _ ?_⟩
  rcases cover _ _ edge with hit | hit | live
  · exact False.elim (left hit)
  · exact False.elim (right hit)
  · exact live

/-- With the canonical vertex labels only nonmembership of the endpoints
in the covering list needs to be checked. -/
def lab (u : Nat) : Int := Int.ofNat (u+1)

theorem lab_injective (u v : Nat) (eq : lab u = lab v) : u = v := by
  unfold lab at eq
  exact Nat.succ.inj (Int.ofNat.inj eq)

theorem project_canonical {r k : Nat} {es : List Edge} {H J : Rel}
    {a b : Nat} (ha : a < r) (hb : b < r)
    (listed : ∀ e, e ∈ es → e.1 < r ∧ e.2 < r ∧ H e.1 e.2)
    (dep : ¬ Independent (k*r) (span (rows r lab es)) (row r lab (a,b)))
    (Z : List Nat) (budget : Z.length+2 ≤ k) (left : a ∉ Z) (right : b ∉ Z)
    (cover : Covers H J Z) : AffClosed lab J a b := by
  refine project_affine ha hb listed ((dependency_iff _ _ _ _ _).mpr dep) Z budget ?_ cover
  intro z hz
  constructor
  · intro eq
    exact left ((lab_injective a z eq).symm ▸ hz)
  · intro eq
    exact right ((lab_injective b z eq).symm ▸ hz)

end ParityProject
end
