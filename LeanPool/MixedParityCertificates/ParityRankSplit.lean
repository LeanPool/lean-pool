/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MixedParityCertificates.ParityLayerBound

/-!
# Integer row combinations and the rank inputs of the layer bound

A row is an integer stream. Only a finite prefix is observed at any one
dimension. This keeps the same coefficient combination across dimensions.
Rank is the number of possible first nonzero positions. All elimination
uses integer cross products, including the test for a new independent row.
-/

@[expose] public section
namespace ParityRankSplit

open ParityLayerBound

/-- An integer row indexed by natural numbers. -/
abbrev Row := Nat → Int
/-- A collection of integer rows with no closure assumed. -/
abbrev Space := Row → Prop

/-- The first nonzero entry of x is at coordinate j. -/
def Leads (x : Row) (j : Nat) : Prop :=
  x j ≠ 0 ∧ ∀ i, i < j → x i = 0

/-- The family of supports of all rows in W. -/
def supports (W : Space) : Family :=
  fun p => ∃ x, W x ∧ p = fun i => x i ≠ 0

/-- The number of distinct first nonzero positions below n attained by rows in W. -/
noncomputable def rank (W : Space) (n : Nat) := width n (supports W)

theorem pivot_iff (W : Space) (j : Nat) :
    pivot (supports W) j ↔ ∃ x, W x ∧ Leads x j := by
  constructor
  · rintro ⟨p, ⟨x, wx, rfl⟩, hit, low⟩
    refine ⟨x, wx, hit, ?_⟩
    intro i hi
    exact Classical.byContradiction (low i hi)
  · rintro ⟨x, wx, hit, low⟩
    exact ⟨fun i => x i ≠ 0, ⟨x, wx, rfl⟩, hit, fun i hi ne => ne (low i hi)⟩

private theorem firstLead {x : Row} {n : Nat} (some : ∃ i, i < n ∧ x i ≠ 0) :
    ∃ j, j < n ∧ Leads x j := by
  induction n with
  | zero => obtain ⟨_, h, _⟩ := some; omega
  | succ n ih =>
    by_cases e : ∃ i, i < n ∧ x i ≠ 0
    · obtain ⟨i, hi, h⟩ := ih e
      exact ⟨i, by omega, h⟩
    · obtain ⟨j, hj, nz⟩ := some
      refine ⟨j, hj, nz, ?_⟩
      intro i hi
      exact Classical.byContradiction (fun ne => e ⟨i, by omega, ne⟩)

private theorem largest {P : Nat → Prop} {n : Nat} (some : ∃ i, i < n ∧ P i) :
    ∃ j, j < n ∧ P j ∧ ∀ k, k < n → P k → k ≤ j := by
  induction n with
  | zero => obtain ⟨_, h, _⟩ := some; omega
  | succ n ih =>
    by_cases last : P n
    · exact ⟨n, by omega, last, fun _ _ _ => by omega⟩
    · obtain ⟨i, hi, pi⟩ := some
      have ne : i ≠ n := fun he => last (he ▸ pi)
      obtain ⟨j, hj, pj, top⟩ := ih ⟨i, by omega, pi⟩
      refine ⟨j, by omega, pj, ?_⟩
      intro k hk pk
      have ne' : k ≠ n := fun he => last (he ▸ pk)
      exact top k (by omega) pk

/-! ## Appending a coordinate block -/

/-- A block of length r at offset N, restricted to combinations which
vanish on the first N coordinates. Supports are extended by false. -/
def block (W : Space) (N r : Nat) : Family :=
  fun p => ∃ x, W x ∧ (∀ i, i < N → x i = 0) ∧
    p = fun j => j < r ∧ x (N+j) ≠ 0

theorem block_pivot (W : Space) (N r j : Nat) (hj : j < r) :
    pivot (supports W) (N+j) ↔ pivot (block W N r) j := by
  rw [pivot_iff]
  constructor
  · rintro ⟨x, wx, hit, low⟩
    refine ⟨fun i => i < r ∧ x (N+i) ≠ 0,
      ⟨x, wx, fun i hi => low i (by omega), rfl⟩, ⟨hj, hit⟩, ?_⟩
    intro k hk h
    exact h.2 (low (N+k) (by omega))
  · rintro ⟨p, ⟨x, wx, zero, rfl⟩, ⟨_, hit⟩, low⟩
    refine ⟨x, wx, hit, ?_⟩
    intro i hi
    by_cases early : i < N
    · exact zero i early
    · have hz : x (N+(i-N)) = 0 := by
        apply Classical.byContradiction
        intro ne
        exact low (i-N) (by omega) ⟨by omega, ne⟩
      rw [show N+(i-N) = i by omega] at hz
      exact hz

theorem rank_block (W : Space) (N r : Nat) :
    rank W (N+r) = rank W N + width r (block W N r) := by
  have aux (k : Nat) (bound : k ≤ r) :
      rank W (N+k) = rank W N + width k (block W N r) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change rank W (N+k) + mark (pivot (supports W) (N+k)) =
        rank W N + (width k (block W N r) + mark (pivot (block W N r) k))
      rw [ih (by omega), propext (block_pivot W N r k bound), Nat.add_assoc]
  exact aux r (Nat.le_refl _)

/-- The supports on successive blocks after a zero prefix, with the empty family at index zero. -/
def images (W : Space) (r : Nat) : Nat → Family
  | 0 => fun _ => False
  | i+1 => block W (i*r) r

theorem rank_step (W : Space) (r i : Nat) :
    rank W ((i+1)*r) = rank W (i*r) + width r (images W r (i+1)) := by
  rw [Nat.add_mul, Nat.one_mul]
  exact rank_block W (i*r) r

/-- The image step conditions hold for blocks i and i + 1 at every positive i. -/
def ImageConditions (W : Space) (r : Nat) : Prop :=
  ∀ i, 0 < i → ImageStep r (images W r i) (images W r (i+1))

/-- The first two rank equations require no image hypothesis. Only the
strict decrease of increments uses the support conditions on adjacent blocks. -/
noncomputable def rowTrace (W : Space) (r : Nat) (h : ImageConditions W r) : Trace :=
  traceOfImages r (fun i => rank W (i*r)) (images W r)
    (show rank W (0*r) = 0 by rw [Nat.zero_mul] <;> rfl) (rank_step W r) h

/-! ## Integer elimination -/

/-- The row obtained by adding a times v to x. -/
def axpy (v : Row) (a : Int) (x : Row) : Row := fun i => a*v i + x i
/-- The row obtained by subtracting b times y from a times x. -/
def cross (a b : Int) (x y : Row) : Row := fun i => a*x i - b*y i

/-- A collection of rows containing zero and closed under integer linear combinations. -/
structure Closed (W : Space) : Prop where
  /-- The zero row belongs to W. -/
  zero : W (fun _ => 0)
  /-- For rows x and y in W, the difference of any integer multiples of x and y belongs to W. -/
  cross_mem : ∀ a b x y, W x → W y → W (cross a b x y)

/-- All sums of a row in W and an integer multiple of v. -/
def adjoin (W : Space) (v : Row) : Space :=
  fun z => ∃ (a : Int) (x : Row), W x ∧ z = axpy v a x

/-- No nonzero integer multiple of v can be cancelled on the prefix. -/
def Independent (n : Nat) (W : Space) (v : Row) : Prop :=
  ∀ (a : Int) (x : Row), a ≠ 0 → W x → ∃ i, i < n ∧ axpy v a x i ≠ 0

private theorem nz_mul {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 := by
  have square (x : Int) (ne : x ≠ 0) : 0 < x*x := by
    by_cases pos : 0 < x
    · exact Int.mul_pos pos pos
    · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
  intro e
  have h := Int.mul_pos (square a ha) (square b hb)
  rw [show a*a*(b*b) = a*b*(a*b) by ac_rfl, e] at h
  omega

private theorem axpy_zero (v x : Row) : axpy v 0 x = x := by
  funext i
  simp [axpy]

theorem adjoin_old {W : Space} (v : Row) {x : Row} (hx : W x) : adjoin W v x :=
  ⟨0, x, hx, (axpy_zero v x).symm⟩

theorem Closed.adjoin {W : Space} (h : Closed W) (v : Row) :
    Closed (ParityRankSplit.adjoin W v) := by
  refine ⟨adjoin_old v h.zero, ?_⟩
  rintro a b _ _ ⟨c, x, wx, rfl⟩ ⟨d, y, wy, rfl⟩
  refine ⟨a*c-b*d, cross a b x y, h.cross_mem a b x y wx wy, ?_⟩
  funext i
  change a*(c*v i+x i) - b*(d*v i+y i) = (a*c-b*d)*v i + (a*x i-b*y i)
  rw [Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_assoc, Int.mul_assoc b]
  omega

/-- Cancelling the new row between two combinations returns an old row. -/
theorem cross_cancel (v x y : Row) (a b : Int) :
    cross a b (axpy v b x) (axpy v a y) = cross a b x y := by
  funext i
  change a*(b*v i+x i) - b*(a*v i+y i) = a*x i-b*y i
  rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc b, Int.mul_comm b a]
  omega

private theorem cross_old (v x y : Row) (a c d : Int) :
    cross c d (axpy v a x) y = axpy v (c*a) (cross c d x y) := by
  funext i
  change c*(a*v i+x i)-d*y i = c*a*v i+(c*x i-d*y i)
  rw [Int.mul_add, Int.mul_assoc]
  omega

private def Active (W : Space) (v : Row) (j : Nat) : Prop :=
  ∃ (a : Int) (x : Row), a ≠ 0 ∧ W x ∧ Leads (axpy v a x) j

/-- A pivot of the old span cannot be the rightmost possible leading
position of a combination in which the new coefficient is nonzero. -/
private theorem fresh {n j : Nat} {W : Space} {v : Row} (h : Closed W)
    (free : Independent n W v) (act : Active W v j)
    (top : ∀ k, k < n → Active W v k → k ≤ j) : ¬ pivot (supports W) j := by
  intro old
  obtain ⟨a, x, ha, wx, _, low⟩ := act
  obtain ⟨y, wy, nz, early⟩ := (pivot_iff W j).mp old
  let z := axpy v a x
  let u := cross (y j) (z j) x y
  have wu : W u := h.cross_mem _ _ x y wx wy
  have nz' := nz_mul nz ha
  obtain ⟨k, hk, lead⟩ := firstLead (free (y j*a) u nz' wu)
  have le := top k hk ⟨y j*a, u, nz', wu, lead⟩
  have kill : cross (y j) (z j) z y k = 0 := by
    change y j*z k-z j*y k = 0
    by_cases e : k = j
    · rw [e, Int.mul_comm (y j) (z j), Int.sub_self]
    · have ke : k < j := by omega
      have zk : z k = 0 := low k ke
      rw [zk, early k ke, Int.mul_zero, Int.mul_zero, Int.sub_self]
  have eq : cross (y j) (z j) z y = axpy v (y j*a) u :=
    cross_old v x y a (y j) (z j)
  rw [eq] at kill
  exact lead.1 kill

private theorem earlier {j k : Nat} {W : Space} {v : Row} (h : Closed W)
    (act : Active W v j) (lt : k < j) (other : Active W v k) :
    pivot (supports W) k := by
  obtain ⟨a, x, ha, wx, _, low⟩ := act
  obtain ⟨b, y, _, wy, nz, early⟩ := other
  apply (pivot_iff W k).mpr
  refine ⟨cross a b y x, h.cross_mem _ _ _ _ wy wx, ?_⟩
  rw [← cross_cancel v y x a b]
  constructor
  · change a*axpy v b y k-b*axpy v a x k ≠ 0
    rw [low k lt, Int.mul_zero, Int.sub_zero]
    exact nz_mul ha nz
  · intro i hi
    change a*axpy v b y i-b*axpy v a x i = 0
    rw [early i hi, low i (by omega), Int.mul_zero, Int.mul_zero, Int.sub_self]

/-- Exactly one new leading position, with all others unchanged. -/
theorem pivot_adjoin {n : Nat} {W : Space} {v : Row} (h : Closed W)
    (free : Independent n W v) :
    ∃ j, j < n ∧ ¬ pivot (supports W) j ∧
      ∀ k, k < n → (pivot (supports (adjoin W v)) k ↔ k = j ∨ pivot (supports W) k) := by
  have ne : (1 : Int) ≠ 0 := by omega
  obtain ⟨i, hi, act⟩ := firstLead (free 1 _ ne h.zero)
  obtain ⟨j, hj, best, top⟩ :=
    largest (P := Active W v) (n := n) ⟨i, hi, 1, _, ne, h.zero, act⟩
  refine ⟨j, hj, fresh h free best top, ?_⟩
  intro k hk
  rw [pivot_iff (adjoin W v)]
  constructor
  · rintro ⟨_, ⟨a, x, wx, rfl⟩, lead⟩
    by_cases zero : a = 0
    · rw [zero, axpy_zero] at lead
      exact Or.inr ((pivot_iff W k).mpr ⟨x, wx, lead⟩)
    have here : Active W v k := ⟨a, x, zero, wx, lead⟩
    have le := top k hk here
    by_cases same : k = j
    · exact Or.inl same
    · exact Or.inr (earlier h best (by omega) here)
  · rintro (e | old)
    · subst k
      obtain ⟨a, x, _, wx, lead⟩ := best
      exact ⟨_, ⟨a, x, wx, rfl⟩, lead⟩
    · obtain ⟨x, wx, lead⟩ := (pivot_iff W k).mp old
      exact ⟨x, adjoin_old v wx, lead⟩

private theorem count_same {p q : Nat → Prop} {n : Nat}
    (eq : ∀ k, k < n → (p k ↔ q k)) : count p n = count q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count, count, ih (fun k hk => eq k (by omega)), propext (eq n (by omega))]

private theorem count_new {p q : Nat → Prop} {j n : Nat} (hj : j < n) (miss : ¬ p j)
    (eq : ∀ k, k < n → (q k ↔ k = j ∨ p k)) : count q n = count p n + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [count, count]
    by_cases e : n = j
    · subst j
      have same : count q n = count p n := by
        apply count_same
        intro k hk
        rw [eq k (by omega)]
        simp [show k ≠ n by omega]
      have hit : q n := (eq n (by omega)).mpr (Or.inl rfl)
      rw [same]
      simp [mark, hit, miss]
    · have old := ih (by omega) (fun k hk => eq k (by omega))
      have same : q n ↔ p n := by
        rw [eq n (by omega)]
        simp [e]
      rw [old, propext same]
      omega

theorem rank_adjoin {n : Nat} {W : Space} {v : Row} (h : Closed W)
    (free : Independent n W v) : rank (adjoin W v) n = rank W n + 1 := by
  obtain ⟨j, hj, miss, eq⟩ := pivot_adjoin h free
  exact count_new hj miss eq

/-! ## Splitting off an ordered layer of support rows -/

/-- The collection obtained by adjoining the listed rows to W from right to left. -/
def addRows (W : Space) : List Row → Space
  | [] => W
  | v :: vs => adjoin (addRows W vs) v

/-- On the first n coordinates each row is independent of W extended by the rows after it. -/
def FreeLayer (n : Nat) (W : Space) : List Row → Prop
  | [] => True
  | v :: vs => Independent n (addRows W vs) v ∧ FreeLayer n W vs

theorem Closed.addRows {W : Space} (h : Closed W) (vs : List Row) :
    Closed (ParityRankSplit.addRows W vs) := by
  induction vs with
  | nil => exact h
  | cons v vs ih => exact ih.adjoin v

theorem rank_addRows {n : Nat} {W : Space} {vs : List Row}
    (h : Closed W) (free : FreeLayer n W vs) :
    rank (addRows W vs) n = vs.length + rank W n := by
  induction vs with
  | nil => simp [addRows]
  | cons v vs ih =>
    change Independent n (addRows W vs) v ∧ FreeLayer n W vs at free
    rw [addRows, rank_adjoin (h.addRows vs) free.1, ih free.2, List.length_cons]
    omega

/-- The collection consisting only of the zero row. -/
def nullSpace : Space := fun x => x = fun _ => 0
/-- The integer span of the listed rows. -/
def span (vs : List Row) : Space := addRows nullSpace vs

theorem closed_span (vs : List Row) : Closed (span vs) := by
  have zero : Closed nullSpace := by
    refine ⟨rfl, ?_⟩
    intro a b x y hx hy
    unfold nullSpace at hx hy ⊢
    subst x
    subst y
    funext i
    simp [cross]
  exact zero.addRows vs

theorem span_append (front back : List Row) :
    span (front ++ back) = addRows (span back) front := by
  induction front with
  | nil => rfl
  | cons v vs ih =>
    change adjoin (span (vs ++ back)) v = adjoin (addRows (span back) vs) v
    rw [ih]

theorem rank_split {n : Nat} {front back : List Row}
    (free : FreeLayer n (span back) front) :
    rank (span (front ++ back)) n = front.length + rank (span back) n := by
  rw [span_append]
  exact rank_addRows (closed_span back) free

/-! ## Rank growth and the initial two blocks -/

private theorem count_bounds (p : Nat → Prop) {m n : Nat} (le : m ≤ n) :
    count p m ≤ count p n ∧ count p n + m ≤ count p m + n := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst m
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ n ih =>
    by_cases e : m = n+1
    · subst m
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    have old := ih (by omega)
    have cap : mark (p n) ≤ 1 := by
      by_cases h : p n <;> simp [mark, h]
    rw [count]
    omega

/-- One combination invisible on the shorter prefix and visible later
suffices, even when the intervening layer has no new support rows. -/
theorem rank_growth {W : Space} {m n : Nat} {x : Row} (wx : W x)
    (zero : ∀ i, i < m → x i = 0) (visible : ∃ i, i < n ∧ x i ≠ 0) :
    rank W m < rank W n := by
  obtain ⟨j, hj, lead⟩ := firstLead visible
  have lo : m ≤ j := by
    apply Nat.le_of_not_lt
    intro early
    exact lead.1 (zero j early)
  have hit := (pivot_iff W j).mpr ⟨x, wx, lead⟩
  have left := (count_bounds (pivot (supports W)) lo).1
  have right := (count_bounds (pivot (supports W)) (m := j+1) (n := n) hj).1
  rw [count] at right
  have one : mark (pivot (supports W) j) = 1 := by simp [mark, hit]
  unfold rank width
  omega

private theorem count_skip (p : Nat → Prop) {j : Nat} (miss : ¬ p j) :
    count p (j+1) = count p j := by
  rw [count]
  simp [mark, miss]

theorem three_missing {W : Space} {r : Nat} (size : 2 ≤ r)
    (one : ¬ pivot (supports W) (r-1))
    (two : ¬ pivot (supports W) (2*r-2))
    (three : ¬ pivot (supports W) (2*r-1)) :
    rank W (2*r) + 3 ≤ 2*r := by
  let p := pivot (supports W)
  have a := (count_bounds p (m := 0) (n := r-1) (by omega)).2
  have z : count p 0 = 0 := rfl
  have b := count_skip p one
  have c := (count_bounds p (m := r) (n := 2*r-2) (by omega)).2
  have d := count_skip p two
  have e := count_skip p three
  rw [show r-1+1 = r by omega] at b
  rw [show 2*r-2+1 = 2*r-1 by omega] at d
  rw [show 2*r-1+1 = 2*r by omega] at e
  change count p (2*r) + 3 ≤ 2*r
  omega

/-- The sum of the entries of x at indices below the given bound. -/
def isum (x : Row) : Nat → Int
  | 0 => 0
  | n+1 => isum x n + x n

private theorem sum_zero (x : Row) (n : Nat) (h : ∀ i, i < n → x i = 0) :
    isum x n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [isum, ih (fun i hi => h i (by omega)), h n (by omega), Int.add_zero]

private theorem sum_last (x : Row) {r : Nat} (size : 0 < r)
    (h : ∀ i, i < r-1 → x i = 0) : isum x r = x (r-1) := by
  calc
    isum x r = isum x (r-1+1) := by rw [show r-1+1 = r by omega]
    _ = x (r-1) := by rw [isum, sum_zero _ _ h, Int.zero_add]

private theorem sum_last_two (x : Row) {r : Nat} (size : 2 ≤ r)
    (h : ∀ i, i < r-2 → x i = 0) : isum x r = x (r-2) + x (r-1) := by
  calc
    isum x r = isum x (r-2+1+1) := by rw [show r-2+1+1 = r by omega]
    _ = x (r-2)+x (r-1) := by
      rw [isum, isum, sum_zero _ _ h, Int.zero_add, show r-2+1 = r-1 by omega]

/-- For a skew matrix the first block sums to zero. When it vanishes,
the second block has both unweighted and label-weighted sum zero. -/
structure Moments (r : Nat) (W : Space) (t : Row) : Prop where
  /-- A block has at least two coordinates. -/
  size : 2 ≤ r
  /-- The last two labels in the block are distinct. -/
  distinct : t (r-2) ≠ t (r-1)
  /-- The first block of every row in W has sum zero. -/
  first_zero : ∀ x, W x → isum x r = 0
  /-- If the first block vanishes, the second has zero sum both unweighted and weighted by t. -/
  second_zero : ∀ x, W x → (∀ i, i < r → x i = 0) →
    isum (fun i => x (r+i)) r = 0 ∧ isum (fun i => t i*x (r+i)) r = 0

private theorem Moments.last_pair {r : Nat} {W : Space} {t x : Row}
    (h : Moments r W t) (wx : W x) (low : ∀ i, i < 2*r-2 → x i = 0) :
    x (2*r-2) = 0 ∧ x (2*r-1) = 0 := by
  have size := h.size
  let y : Row := fun i => x (r+i)
  have zeros (i : Nat) (hi : i < r-2) : y i = 0 := low (r+i) (by omega)
  have weighted (i : Nat) (hi : i < r-2) : t i*y i = 0 := by
    rw [zeros i hi, Int.mul_zero]
  obtain ⟨p, q⟩ := h.second_zero x wx (fun i hi => low i (by omega))
  change isum y r = 0 at p
  change isum (fun i => t i*y i) r = 0 at q
  rw [sum_last_two y size zeros] at p
  rw [sum_last_two (fun i => t i*y i) size weighted] at q
  change t (r-2)*y (r-2) + t (r-1)*y (r-1) = 0 at q
  have prod : (t (r-2)-t (r-1))*y (r-2) = 0 := by
    have mult : t (r-1)*(y (r-2)+y (r-1)) = 0 := by rw [p, Int.mul_zero]
    rw [Int.mul_add] at mult
    rw [Int.sub_mul]
    omega
  have a : y (r-2) = 0 := by
    apply Classical.byContradiction
    intro ne
    have diff := h.distinct
    exact nz_mul (show t (r-2)-t (r-1) ≠ 0 by omega) ne prod
  have b : y (r-1) = 0 := by omega
  change x (r+(r-2)) = 0 at a
  change x (r+(r-1)) = 0 at b
  rw [show r+(r-2) = 2*r-2 by omega] at a
  rw [show r+(r-1) = 2*r-1 by omega] at b
  exact ⟨a, b⟩

theorem Moments.initial {r : Nat} {W : Space} {t : Row} (h : Moments r W t) :
    rank W (2*r) + 3 ≤ 2*r := by
  have size := h.size
  refine three_missing size ?_ ?_ ?_
  · intro hp
    obtain ⟨x, wx, nz, early⟩ := (pivot_iff _ _).mp hp
    exact nz ((sum_last x (r := r) (by omega) early).symm.trans (h.first_zero x wx))
  · intro hp
    obtain ⟨x, wx, nz, early⟩ := (pivot_iff _ _).mp hp
    exact nz (h.last_pair wx early).1
  · intro hp
    obtain ⟨x, wx, nz, early⟩ := (pivot_iff _ _).mp hp
    exact nz (h.last_pair wx (fun i hi => early i (by omega))).2

/-! ## Adjacent images from two lifts and zero sum -/

private theorem sum_singleton (x : Row) {r j : Nat} (hj : j < r)
    (zero : ∀ i, i < r → i ≠ j → x i = 0) : isum x r = x j := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [isum]
    by_cases e : r = j
    · have eq := sum_zero x r (fun i hi => zero i (by omega) (by omega))
      rw [eq, Int.zero_add, e]
    · rw [ih (by omega) (fun i hi => zero i (by omega)), zero r (by omega) e, Int.add_zero]

/-- If the first i+1 blocks of x vanish, the next block can be moved
one position earlier both unchanged and multiplied by the labels. For
skew matrices the lifts are TΩ+ΩT and TΩT. -/
structure Transfers (W : Space) (r : Nat) (t : Row) : Prop where
  /-- The labels at distinct indices below r are distinct. -/
  separate : ∀ u j, u < r → j < r → u ≠ j → t u ≠ t j
  /-- After zero blocks, lift the next block one place earlier both unchanged and weighted by t. -/
  lift : ∀ i x, W x → (∀ k, k < (i+1)*r → x k = 0) →
    ∃ y z, W y ∧ W z ∧ (∀ k, k < i*r → y k = 0) ∧ (∀ k, k < i*r → z k = 0) ∧
      (∀ u, u < r → y (i*r+u) = x ((i+1)*r+u)) ∧
      (∀ u, u < r → z (i*r+u) = t u*x ((i+1)*r+u))
  /-- Every block after a nonempty prefix of zero blocks has coordinate sum zero. -/
  zero : ∀ i x, W x → (∀ k, k < (i+1)*r → x k = 0) →
    isum (fun u => x ((i+1)*r+u)) r = 0

theorem Transfers.image {W : Space} {r : Nat} {t : Row}
    (tr : Transfers W r t) (closed : Closed W) : ImageConditions W r := by
  intro d pos
  cases d with
  | zero => omega
  | succ i =>
    change ImageStep r (block W (i*r) r) (block W ((i+1)*r) r)
    constructor
    · rintro p ⟨x, wx, low, rfl⟩
      obtain ⟨y, _, wy, _, yz, _, same, _⟩ := tr.lift i x wx low
      refine ⟨y, wy, yz, ?_⟩
      funext u
      change (u < r ∧ x ((i+1)*r+u) ≠ 0) = (u < r ∧ y (i*r+u) ≠ 0)
      by_cases hu : u < r
      · rw [same u hu]
      · simp [hu]
    · rintro p ⟨x, wx, low, rfl⟩ j hj
      obtain ⟨y, z, wy, wz, yz, zz, same, diag⟩ := tr.lift i x wx low
      refine ⟨cross 1 (t j) z y, closed.cross_mem _ _ _ _ wz wy, ?_, ?_⟩
      · intro k hk
        unfold cross
        rw [yz k hk, zz k hk, Int.mul_zero, Int.mul_zero, Int.sub_self]
      · funext u
        change ((u < r ∧ x ((i+1)*r+u) ≠ 0) ∧ u ≠ j) =
          (u < r ∧ cross 1 (t j) z y (i*r+u) ≠ 0)
        have eval (hu : u < r) :
            cross 1 (t j) z y (i*r+u) = (t u-t j)*x ((i+1)*r+u) := by
          unfold cross
          rw [Int.one_mul, diag u hu, same u hu, Int.sub_mul]
        apply propext
        constructor
        · rintro ⟨⟨hu, nz⟩, ne⟩
          have diff := tr.separate u j hu hj ne
          refine ⟨hu, ?_⟩
          rw [eval hu]
          exact nz_mul (show t u-t j ≠ 0 by omega) nz
        · rintro ⟨hu, nz⟩
          rw [eval hu] at nz
          refine ⟨⟨hu, ?_⟩, ?_⟩
          · intro e
            exact nz (by rw [e, Int.mul_zero])
          · intro e
            exact nz (by rw [e, Int.sub_self, Int.zero_mul])
    · rintro p ⟨x, wx, low, rfl⟩ j hj ⟨_, nz⟩
      apply Classical.byContradiction
      intro no
      have only (u : Nat) (hu : u < r) (ne : u ≠ j) : x ((i+1)*r+u) = 0 := by
        apply Classical.byContradiction
        intro hit
        exact no ⟨u, hu, ⟨hu, hit⟩, ne⟩
      have eq := sum_singleton (fun u => x ((i+1)*r+u)) hj only
      exact nz (eq.symm.trans (tr.zero i x wx low))

/-! ## Assembly for a sequence of support row lists -/

/-- H d lists all support rows of first dimension at least d, with the
rows A d of first dimension exactly d placed first. No field mentions a
rank equality, rank inequality or extremal bound. -/
structure RowData (r n : Nat) (t : Row) (H A : Nat → List Row) : Prop where
  /-- The span of every support suffix admits the transfers for block size r and labels t. -/
  transfers : ∀ d, Transfers (span (H d)) r t
  /-- The span of the second suffix satisfies the first two block moment conditions. -/
  moments : Moments r (span (H 2)) t
  /-- For 2 <= d <= n + 2, the list H d is A d followed by H at d + 1. -/
  partition : ∀ d, 2 ≤ d → d ≤ 2+n → H d = A d ++ H (d+1)
  /-- For 2 <= d <= n + 2, layer d is free over the next suffix span on the first d blocks. -/
  free : ∀ d, 2 ≤ d → d ≤ 2+n → FreeLayer (d*r) (span (H (d+1))) (A d)
  /-- Below the top layer the next span has a row zero on the first d blocks but nonzero later. -/
  witness : ∀ d, 2 ≤ d → d < 2+n →
    ∃ (k : Nat) (x : Row), span (H (d+1)) x ∧ (∀ i, i < d*r → x i = 0) ∧
      ∃ i, i < (d+k)*r ∧ x i ≠ 0

/-- The layer data induced by the suffix spans, with layer sizes given by the row counts. -/
noncomputable def RowData.layers {r n : Nat} {t : Row} {H A : Nat → List Row}
    (s : RowData r n t H A) : Layers r n (fun i => (A i).length) where
  tr := fun d => rowTrace (span (H d)) r ((s.transfers d).image (closed_span _))
  initial := s.moments.initial
  split := by
    intro d lo hi
    change rank (span (H d)) (d*r) = (A d).length + rank (span (H (d+1))) (d*r)
    rw [s.partition d lo hi]
    exact rank_split (s.free d lo hi)
  increase := by
    intro d lo hi
    obtain ⟨k, x, hx, low, high⟩ := s.witness d lo hi
    exact ⟨k, rank_growth hx low high⟩

theorem RowData.bound {r n K : Nat} {t : Row} {H A : Nat → List Row}
    (s : RowData r n t H A) (range : 2+n ≤ min K r) (w m : Nat → Nat)
    (cap : ∀ d, 2 ≤ d → d ≤ 2+n → m d ≤ w d*(A d).length) :
    segment m 2 n ≤ optimum r K w :=
  s.layers.multigraph range w m cap

end ParityRankSplit
end
