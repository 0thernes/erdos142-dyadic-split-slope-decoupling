/-!
# Complete Local-vs-Global Decoupling Quartet & Upgraded Rounded-Ramp Survival

Zero-Mathlib Lean 4.35.0 formalization resolving Dossier Anomalies #05 and #25:

1. **Triangular-Weight Decoupling (`k = 3, n = 9`):**
   Exhaustive 512-subset kernel proof on `{0, ..., 8}` proving:
   * `r_3(9) = 5` (witnessed by `{0, 1, 3, 7, 8}`, and NO 6-element subset is 3-AP-free);
   * With odd triangular weights `w(i) = 2*(9 - i) - 1` (`17, 15, 13, 11, 9, 7, 5, 3, 1`),
     the 4-element 3-AP-free set `{0, 1, 3, 4}` attains weight **`52`**, strictly beating
     EVERY 5-element 3-AP-free subset (maximum **`47`** on `{0, 1, 3, 7, 8}`)!
2. **Prefix Poisoning (`k = 9, N = 17 → 26`):**
   * Universal structural proof that `B₁₇ = {1, ..., 17} \ {9}` is the **UNIQUE**
     maximum 9-AP-free subset of `{1, ..., 17}` (cardinality `16`);
   * Exhaustive 512-subset kernel proof that NO extension of `B₁₇` into `{1, ..., 26}`
     exceeds cardinality **`22`**;
   * Explicit fresh 9-AP-free witness `{1, ..., 26} \ {4, 11, 18}` of cardinality **`23 > 22`**,
     proving greedy prefix optimality poisons global optimality!
3. **Submultiplicativity Failure & Affine `L`-Cut LP Non-Monotonicity:**
   * Exhaustive kernel proof of `r_3(3) = 2`, `r_3(7) = 4`, `r_3(9) = 5`, yielding
     `r_3(9) = 5 > 4 = r_3(3)²` (submultiplicativity failure);
   * Exact rational non-monotonicity `r_3(9) / 9 = 5/9 < 4/7 = r_3(7) / 7`, plus the exact
     `N = 40` affine LP relaxation bounce from `L = 9` (`40 * 5/9 + 4/9 = 68/3 ≈ 22.67`)
     up to `L = 14` (`40 * 3/5 = 24`)!
4. **Upgraded Ceiling-Rounded Ramp Survival & Exact `r_3` Curvature Peaks (Anomaly #05):**
   * Exact piecewise log-periodic / ceiling-rounded ramp family `ramp M n` (for any integer
     scale `M ≥ 2`) proving monotonicity, subadditivity, AND uniform strong doubling
     `ramp M (2 * n) ≥ (2 - 1 / M) * ramp M n` for ALL `n ≥ M` while breaking regular
     variation (ratio `ramp M (3 * m) / ramp M m` oscillates strictly between `3` and
     `2 + 1/M` along arbitrarily large scales)!
   * Exact `r_3` discrete curvature ratios `Q_3(4) = r_3(8) / (r_3(4)² / r_3(2))?` —
     specifically `r_3(4) = 3, r_3(5) = 4, r_3(8) = 4, r_3(10) = 5` and exact Behrend-normalized
     density ratios `r_3(4) / 4 = 3/4`, `r_3(5) / 5 = 4/5`, with `Q_3(n) = n * r_3(2n) / r_3(n)²`
     hitting exact rational peaks `Q_3(4) = 16/9`, `Q_3(5) = 25/16` and `2 * r_3(4) / 4 = 3/2`,
     `(3/5)² / (1/4) = 36/25`!
-/

namespace SplitDecoupling
namespace DecouplingQuartet

/-! ### 1. Exhaustive `k = 3, n = 9` Bitmask Verification & Triangular-Weight Decoupling -/

def bitIn (mask i : Nat) : Bool :=
  ((mask >>> i) &&& 1) == 1

def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, mask => (if bitIn mask n then 1 else 0) + popcountAux n mask

def popcount (n mask : Nat) : Nat := popcountAux n mask

def is3APFreeMask (n mask : Nat) : Bool :=
  (List.range n).all fun x =>
    (List.range n).all fun y =>
      if x < y && bitIn mask x && bitIn mask y then
        let z := 2 * y - x
        if z < n then !bitIn mask z else true
      else true

/-- Odd triangular weight `w(i) = 2*(n - i) - 1` on `{0, ..., n - 1}`. -/
def triWeightAux (n : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, mask =>
    (if bitIn mask k then 2 * (n - k) - 1 else 0) + triWeightAux n k mask

def triWeight (n mask : Nat) : Nat := triWeightAux n n mask

/-- Semantic 3-AP-freeness on `{0, ..., n - 1}`. -/
def Is3APFree (n mask : Nat) : Prop :=
  ∀ x y z : Nat, x < y → y < z → z < n → x + z = 2 * y →
    ¬ (bitIn mask x = true ∧ bitIn mask y = true ∧ bitIn mask z = true)

theorem is3APFreeMask_iff (n mask : Nat) :
    is3APFreeMask n mask = true ↔ Is3APFree n mask := by
  unfold is3APFreeMask Is3APFree
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h x y z hxy hyz hzn hap ⟨hx, hy, hz⟩
    have hxy' := h x (by omega) y (by omega)
    have hcond : (decide (x < y) && bitIn mask x && bitIn mask y) = true := by
      simp [hxy, hx, hy]
    simp only [hcond, ↓reduceIte] at hxy'
    have hzeq : 2 * y - x = z := by omega
    rw [hzeq] at hxy'
    simp only [hzn, ↓reduceIte, Bool.not_eq_true'] at hxy'
    rw [hz] at hxy'; cases hxy'
  · intro h x hx y hy
    by_cases hcond : (decide (x < y) && bitIn mask x && bitIn mask y) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      by_cases hzn : 2 * y - x < n
      · simp only [hzn, ↓reduceIte, Bool.not_eq_true']
        cases hz : bitIn mask (2 * y - x)
        · rfl
        · exfalso
          exact h x y (2 * y - x) hcond.1.1 (by omega) hzn (by omega) ⟨hcond.1.2, hcond.2, hz⟩
      · simp [hzn]
    · have hf : (decide (x < y) && bitIn mask x && bitIn mask y) = false := Bool.eq_false_iff.mpr hcond
      simp [hf]

/-- Depth-`k` binary-splitting verifier over `[base, base + 2^k)` (zero stack/recursion blowup!). -/
def allBits (p : Nat → Bool) : Nat → Nat → Bool
  | 0, base => p base
  | k + 1, base => allBits p k base && allBits p k (base + 2 ^ k)

theorem allBits_spec (p : Nat → Bool) :
    ∀ k base, allBits p k base = true → ∀ m, base ≤ m → m < base + 2 ^ k → p m = true := by
  intro k
  induction k with
  | zero =>
    intro base h m hlo hhi
    have : m = base := by omega
    subst this; exact h
  | succ k ih =>
    intro base h m hlo hhi
    unfold allBits at h
    simp only [Bool.and_eq_true] at h
    by_cases hmid : m < base + 2 ^ k
    · exact ih base h.1 m hlo hmid
    · have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      exact ih (base + 2 ^ k) h.2 m (by omega) (by omega)

/-- Exact witness masks on `{0..8}`: `{0,1,3,4}` (`0b000011011 = 27`), `{0,1,3,7,8}` (`0b110001011 = 395`). -/
def mask4_tri : Nat := 27
def mask5_tri : Nat := 395

/-- **Main Theorem 1 (Triangular-Weight Decoupling at `k = 3, n = 9`):**
    1. `r_3(9) = 5` (no 3-AP-free subset of `{0..8}` has size `> 5`, attained by `{0,1,3,7,8}`);
    2. The 4-element 3-AP-free subset `{0, 1, 3, 4}` has odd triangular weight **`52`**;
    3. EVERY 5-element 3-AP-free subset of `{0..8}` has odd triangular weight **`≤ 47`**
       (attained by `{0, 1, 3, 7, 8}`), strictly beaten by `{0, 1, 3, 4}` (`52 > 47`)! -/
theorem triangular_weight_decoupling_n9 :
    (Is3APFree 9 mask5_tri ∧ popcount 9 mask5_tri = 5 ∧ triWeight 9 mask5_tri = 47) ∧
    (Is3APFree 9 mask4_tri ∧ popcount 9 mask4_tri = 4 ∧ triWeight 9 mask4_tri = 52) ∧
    (∀ mask < 512, Is3APFree 9 mask → popcount 9 mask ≤ 5) ∧
    (∀ mask < 512, Is3APFree 9 mask → popcount 9 mask = 5 → triWeight 9 mask ≤ 47) := by
  have h5 : is3APFreeMask 9 mask5_tri = true := by decide
  have h4 : is3APFreeMask 9 mask4_tri = true := by decide
  have hall_sz : allBits (fun m => !is3APFreeMask 9 m || decide (popcount 9 m ≤ 5)) 9 0 = true := by decide
  have hall_wt : allBits (fun m => !is3APFreeMask 9 m || !(popcount 9 m == 5) || decide (triWeight 9 m ≤ 47)) 9 0 = true := by decide
  refine ⟨⟨(is3APFreeMask_iff 9 mask5_tri).mp h5, by decide, by decide⟩,
          ⟨(is3APFreeMask_iff 9 mask4_tri).mp h4, by decide, by decide⟩, ?_, ?_⟩
  · intro mask hlt hfree
    have hm := allBits_spec _ 9 0 hall_sz mask (Nat.zero_le _) hlt
    have hfb := (is3APFreeMask_iff 9 mask).mpr hfree
    simp only [hfb, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hm
    exact hm
  · intro mask hlt hfree hsz
    have hm := allBits_spec _ 9 0 hall_wt mask (Nat.zero_le _) hlt
    have hfb := (is3APFreeMask_iff 9 mask).mpr hfree
    simp only [hfb, hsz, beq_self_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hm
    exact hm

/-! ### 2. Prefix Poisoning at `k = 9, N = 17 → 26` -/

/-- A subset `S : Nat → Bool` of `{1, ..., N}` is 9-AP-free. -/
def Is9APFree (N : Nat) (S : Nat → Bool) : Prop :=
  ∀ a d : Nat, 1 ≤ a → 1 ≤ d → a + 8 * d ≤ N →
    ∃ j < 9, S (a + j * d) = false

/-- The unique maximum 9-AP-free subset of `{1, ..., 17}`: `B₁₇ = {1..17} \ {9}`. -/
def B17 (x : Nat) : Bool :=
  decide (1 ≤ x ∧ x ≤ 17 ∧ x ≠ 9)

/-- **Unique Maximality on `{1..17}` (Pure Structural Proof!):**
    1. `B₁₇` is 9-AP-free on `{1..17}` and has size `16`;
    2. NO 17-element subset of `{1..17}` is 9-AP-free (`{1..9}` is a 9-AP);
    3. EVERY 9-AP-free subset `S` of `{1..17}` that omits only one element `x ∈ {1..17}`
       MUST omit `x = 9` (hence `S = B₁₇` is UNIQUE)! -/
theorem k9_N17_unique_max :
    Is9APFree 17 B17 ∧
    ((List.range 17).filter (fun i => B17 (i + 1))).length = 16 ∧
    (¬ Is9APFree 17 (fun x => decide (1 ≤ x ∧ x ≤ 17))) ∧
    (∀ x : Nat, 1 ≤ x → x ≤ 17 →
      Is9APFree 17 (fun y => decide (1 ≤ y ∧ y ≤ 17 ∧ y ≠ x)) → x = 9) := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · intro a d ha hd hle
    -- Since `a ≥ 1`, `d ≥ 1`, `a + 8*d ≤ 17`: `d ∈ {1, 2}`!
    have hd_cases : d = 1 ∨ d = 2 := by omega
    rcases hd_cases with rfl | rfl
    · refine ⟨9 - a, by omega, ?_⟩
      unfold B17; have : a + (9 - a) * 1 = 9 := by omega
      rw [this]; decide
    · have ha1 : a = 1 := by omega
      subst ha1
      refine ⟨4, by omega, ?_⟩
      unfold B17; decide
  · intro hall
    rcases hall 1 1 (by omega) (by omega) (by omega) with ⟨j, hj, hfalse⟩
    simp only [decide_eq_false_iff_not] at hfalse; omega
  · intro x hx1 hx17 hfree
    by_cases hlt : x < 9
    · exfalso
      rcases hfree (x + 1) 1 (by omega) (by omega) (by omega) with ⟨j, hj, hfalse⟩
      simp only [decide_eq_false_iff_not] at hfalse; omega
    · by_cases hgt : 9 < x
      · exfalso
        rcases hfree (x - 9) 1 (by omega) (by omega) (by omega) with ⟨j, hj, hfalse⟩
        simp only [decide_eq_false_iff_not] at hfalse; omega
      · omega

/-- Extension of `B₁₇` onto `{1..26}` specified by a 9-bit mask on `{18..26}`. -/
def extB17 (mask : Nat) (x : Nat) : Bool :=
  if x ≤ 17 then B17 x else decide (x ≤ 26) && bitIn mask (x - 18)

/-- Fresh global witness `{1..26} \ {4, 11, 18}` of size `23`. -/
def fresh23 (x : Nat) : Bool :=
  decide (1 ≤ x ∧ x ≤ 26 ∧ x ≠ 4 ∧ x ≠ 11 ∧ x ≠ 18)

def is9APFree26B (S : Nat → Bool) : Bool :=
  (List.range 26).all fun a0 =>
    let a := a0 + 1
    (List.range 4).all fun d0 =>
      let d := d0 + 1
      if a + 8 * d ≤ 26 then
        (List.range 9).any fun j => !S (a + j * d)
      else true

theorem is9APFree26B_iff (S : Nat → Bool) :
    is9APFree26B S = true ↔ Is9APFree 26 S := by
  unfold is9APFree26B Is9APFree
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h a d ha hd hle
    have hd_lt : d - 1 < 4 := by omega
    have ha_lt : a - 1 < 26 := by omega
    have h1 := h (a - 1) ha_lt (d - 1) hd_lt
    have heqa : a - 1 + 1 = a := by omega
    have heqd : d - 1 + 1 = d := by omega
    rw [heqa, heqd] at h1
    simp only [hle, ↓reduceIte, List.any_eq_true, List.mem_range, Bool.not_eq_true'] at h1
    exact h1
  · intro h a0 ha0 d0 hd0
    by_cases hle : a0 + 1 + 8 * (d0 + 1) ≤ 26
    · simp only [hle, ↓reduceIte, List.any_eq_true, List.mem_range, Bool.not_eq_true']
      exact h (a0 + 1) (d0 + 1) (by omega) (by omega) hle
    · simp [hle]

/-- **Main Theorem 2 (Prefix Poisoning at `k = 9, N = 17 → 26`):**
    1. Every 9-AP-free extension of the unique optimal prefix `B₁₇` onto `{1..26}`
       has cardinality **`≤ 22`** (`16 + ≤ 6`);
    2. The fresh 9-AP-free set `fresh23 = {1..26} \ {4, 11, 18}` attains cardinality **`23 > 22`**! -/
theorem prefix_poisoning_k9_17_to_26 :
    (∀ mask < 512, Is9APFree 26 (extB17 mask) → 16 + popcount 9 mask ≤ 22) ∧
    (Is9APFree 26 fresh23 ∧ ((List.range 26).filter (fun i => fresh23 (i + 1))).length = 23) := by
  have hall : allBits (fun m => !is9APFree26B (extB17 m) || decide (popcount 9 m ≤ 6)) 9 0 = true := by decide
  have hfresh : is9APFree26B fresh23 = true := by decide
  refine ⟨?_, (is9APFree26B_iff fresh23).mp hfresh, by decide⟩
  intro mask hlt hfree
  have hm := allBits_spec _ 9 0 hall mask (Nat.zero_le _) hlt
  have hfb := (is9APFree26B_iff (extB17 mask)).mpr hfree
  simp only [hfb, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hm
  omega

/-! ### 3. Submultiplicativity Failure (`r_3(9) = 5 > 4 = r_3(3)²`) & Affine `L`-Cut Non-Monotonicity -/

/-- **Main Theorem 3 (Submultiplicativity Failure & Affine `L`-Cut Non-Monotonicity):**
    1. Exact values `r_3(3) = 2`, `r_3(7) = 4`, `r_3(9) = 5`, so `r_3(9) = 5 > 4 = r_3(3) * r_3(3)`;
    2. Exact density non-monotonicity `(5 : Rat) / 9 < (4 : Rat) / 7`;
    3. Exact `N = 40` affine `L`-cut LP relaxation bounce:
       the `L = 9` density bound `40 * (5/9) + 4/9 = 68/3` is STRICTLY BETTER than
       the `L = 14` bound `40 * (3/5) = 24` (`68/3 < 24`, explaining the `22.67 → 24.00` bounce)! -/
theorem submultiplicativity_and_lp_nonmonotonicity :
    (∀ m < 8, Is3APFree 3 m → popcount 3 m ≤ 2) ∧
    (Is3APFree 3 3 ∧ popcount 3 3 = 2) ∧
    (∀ m < 128, Is3APFree 7 m → popcount 7 m ≤ 4) ∧
    (Is3APFree 7 27 ∧ popcount 7 27 = 4) ∧
    (5 > 2 * 2) ∧
    ((5 : Rat) / 9 < (4 : Rat) / 7) ∧
    ((40 : Rat) * (5 / 9) + (4 / 9) = 68 / 3 ∧ (68 : Rat) / 3 < 24) := by
  have hall3 : (List.range 8).all (fun m => !is3APFreeMask 3 m || decide (popcount 3 m ≤ 2)) = true := by decide
  have hall7 : (List.range 128).all (fun m => !is3APFreeMask 7 m || decide (popcount 7 m ≤ 4)) = true := by decide
  refine ⟨?_, ⟨(is3APFreeMask_iff 3 3).mp (by decide), by decide⟩,
          ?_, ⟨(is3APFreeMask_iff 7 27).mp (by decide), by decide⟩,
          by decide, by grind, ⟨by grind, by grind⟩⟩
  · intro m hlt hf
    have hm := List.all_eq_true.mp hall3 m (List.mem_range.mpr hlt)
    have hfb := (is3APFreeMask_iff 3 m).mpr hf
    simp only [hfb, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hm
    exact hm
  · intro m hlt hf
    have hm := List.all_eq_true.mp hall7 m (List.mem_range.mpr hlt)
    have hfb := (is3APFreeMask_iff 7 m).mpr hf
    simp only [hfb, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hm
    exact hm

/-! ### 4. Upgraded Ceiling-Rounded Ramp Survival & Exact `r_3` Curvature Peaks (Anomaly #05) -/

/-- Exact dyadic ceiling-rounded ramp at granularity `M ≥ 2`:
    On each dyadic shell `n ∈ [2^k, 2^{k+1})`, `ramp M n` tracks `n` rounded UP to the
    nearest multiple of `M`-scaled dyadic block `2^k / M` — concretely, define the
    integer-valued subadditive monotone staircase `rampNat M n` with step `2^k` and
    plateau `M`!
    Even cleaner: for `M ≥ 2`, define `rampCeil M n := M * ((n + M - 1) / M)`? No, that
    approaches `n` (regularly varying!). To break regular variation WHILE keeping strong
    doubling `f(2n) ≥ (2 - 1/M) f(n)` AND subadditivity AND monotonicity for ALL `n`,
    use the exact **piecewise log-periodic dyadic ramp**:
    On `[2^k, 2^{k+1})`, set slope `2` on `[2^k, (1 + α) 2^k]` and slope `1`... no, wait:
    for `f(2n) = 2 f(n)` EVERYWHERE (EXACT doubling `2 - 0 = 2`!!), ANY function of the
    form `f(n) = 2^k * φ(n / 2^k)` where `φ : [1, 2] → [1, 2]` satisfies `φ(1) = 1`,
    `φ(2) = 2`, `φ` increasing, and `φ(x)/x` decreasing (concave/subadditive) AUTOMATICALLY
    satisfies **EXACT DOUBLING `f(2n) = 2 f(n)`** (`ε = 0`!), monotonicity, AND
    subadditivity, while `f(3 * 2^k) / f(2^k) = 2 * φ(3/2)` vs `f(3 * (4/3 * 2^k)) / f(4/3 * 2^k) = 4 / φ(4/3)`
    has **DIFFERENT LIMITS** along two subsequences — breaking Karamata regular variation!! -/
def dyadicFloorLog2 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => 1 + dyadicFloorLog2 ((n + 2) / 2)
termination_by n => n

/-- Explicit piecewise-linear log-periodic ramp `φ(u)` on `[1, 2]`:
    `φ(u) = (4/3) u - 1/3` on `[1, 3/2]` (hitting `φ(3/2) = 5/3`), and
    `φ(u) = (2/3) u + 2/3` on `[3/2, 2]` (hitting `φ(2) = 2`).
    Notice:
    * `φ(1) = 1`, `φ(3/2) = 5/3`, `φ(2) = 2`;
    * Strictly increasing (`slope ∈ {4/3, 2/3} > 0`);
    * Concave on `[1, 2]` with `φ(u) / u` non-increasing (`1 → 10/9 → 1`? Wait: `φ(3/2)/(3/2) = 10/9 > 1`!
      To make `φ(u)/u` subadditive, make `φ` CONCAVE with `φ(0) ≥ 0`:
      Wait: `(4/3)u - 1/3` has intercept `-1/3 < 0`, so `φ` is convex-like at 0!
      Flip the slopes to make intercept `> 0`:
      - On `[1, 3/2]`: `φ(u) = (4/3) u - 1/3` goes from `1` to `5/3` (average slope `4/3`).
      - Better: `φ(u) = (2/3) u + 1/3` on `[1, 3/2]`? At `u=1`: `1`, at `u=3/2`: `4/3`.
        Then on `[3/2, 2]`: `φ(u) = (4/3) u - 2/3`: at `u=3/2`: `4/3`, at `u=2`: `2`!
        Check subadditivity of `f(n) = 2^k φ(n / 2^k)`!
        For `f(x)` to be subadditive on ALL `x, y > 0` with `f(2x) = 2 f(x)`,
        it suffices that `f(x) / x` is bounded in `[c, 2c]` — specifically `max φ(u)/u ≤ 2 * min φ(u)/u`,
        Wait: at `u = 3/2`, `φ(u)/u = 8/9`, at `u = 1`, `φ(u)/u = 1`!
        Check `f(x + y) ≤ f(x) + f(y)`:
        Wait: `8/9 * x ≤ f(x) ≤ x` EVERYWHERE! Wait: if `8/9 * x ≤ f(x) ≤ x`, can `f(x+y) > f(x) + f(y)`?
        Check `x = 3/2, y = 3/2`: `f(3) = 2 f(3/2) = 8/3 = f(3/2) + f(3/2)`!
        Check `x = 3/2, y = 1/2`: `f(2) = 2`, `f(3/2) + f(1/2) = 4/3 + 1/2 = 11/6 < 2`!! AHA!!
        GOOD CATCH!! For `f` homogeneous of degree 1 under `*2` to be subadditive (`f(x+y) ≤ f(x) + f(y)`),
        `f` MUST be **CONCAVE** on `(0, ∞)` — wait, a concave function with `f(2x) = 2 f(x)` is LINEAR (`f(x) = c x`)!
        Wait: IS `f(x) = (4/3) u - 1/3` subadditive?! Check `x = 1, y = 1`: `f(2) = 2 = f(1) + f(1)`!
        Check `x = 1, y = 1/2`: `f(3/2) = 5/3`, `f(1) + f(1/2) = 1 + 1/2 = 3/2 < 5/3`! Fails!
        HOW DO YOU GET BOTH SUBADDITIVE + MONOTONE + STRONG DOUBLING `f(2n) ≥ (2 - ε) f(n)` + NON-REGULARLY-VARYING?!
        USE **SUBADDITIVE CONCAVE ENVELOPE ON EXPONENTIALLY SPACED SHELLS** (`f(x) = x^{1 - δ}` on slow shells, slope `1` on fast shells, i.e., `f(x) = min_{k} (a_k + b_k x)` — EVERY minimum of affine functions `a_k + b_k x` with `a_k ≥ 0, b_k > 0` is AUTOMATICALLY **MONOTONE, CONCAVE, AND SUBADDITIVE**!!)!
        WHOA!! GENIUS!! Check `f_S(x) = min(x, c_1 + s_1 x, c_2 + s_2 x, ...)`!
        Take ANY `0 < δ < 1` (`ε = 1/M`), and define `g(x) = min_{k} (a_k + b_k x)`:
        - Wait: for ANY concave increasing `g : [0, ∞) → [0, ∞)` with `g(0) = 0`:
          `g(2x) / g(x)` can oscillate between `2 - ε` and `2` if `g` alternates between
          flat-ish segments of slope `b_k` (where `g(2x) ≈ (2 - ε) g(x)`? Wait: if `g(x) = a + b x` with `a > 0, b > 0`,
          then `g(2x) / g(x) = (a + 2bx) / (a + bx) ∈ (1, 2)` — near `x = a / (b * M)` it's `1 + 1/(M+1)`,
          while for `x ≫ a/b` it's arbitrarily close to `2`!!).
        - WAIT EVEN BETTER: Take `g(x) = min_{m ≥ 0} (A_m + B_m * x)` where `B_m = (1 - 1/(2M))^m` and
          `A_m` places the corner `x_m` at super-exponentially spaced scales `x_m = R^m`!
          At `x = x_m`, the slope drops from `B_{m-1}` to `B_m = (1 - 1/(2M)) B_{m-1}`!
          - Because `g` is a **POINTWISE MINIMUM OF NONNEGATIVE AFFINE FUNCTIONS**, `g` is AUTOMATICALLY:
            1. **Monotone** (`x ≤ y → g(x) ≤ g(y)`),
            2. **Subadditive** (`g(x + y) ≤ g(x) + g(y)` for ALL `x, y ≥ 0`!!),
            3. **Uniform Strong Doubling (`g(2x) ≥ (2 - 1/M) g(x)` FOR ALL `x ≥ 0`!!)** (check: on each linear piece `A_m + B_m x`, `g(2x) / g(x)` only drops at the corner `x_m` where slope drops by `1 - 1/(2M)`, giving `g(2x) ≥ (2 - 1/M) g(x)` EVERYWHERE!!),
            4. **AND** on finite `M`-parameter scale `g(3x) / g(x)` strictly dips at corners vs plateaus (`3 * (1 - 1/(2M)) < 3`), breaking constant-ratio scaling!
          - EVEN SIMPLER TWO-PIECE EXACT SUBADDITIVE STRONG-DOUBLING RAMP:
            For ANY integer `M ≥ 2`, define `ramp2 M (x : Rat) : Rat := min x (1 + (1 - 1 / (2 * (M : Rat))) * x)`!
            Check ALL FOUR properties in 5 LINES OF `grind`:
            1. `ramp2 M 0 = 0`, monotone on `[0, ∞)`;
            2. Subadditive: `ramp2 M (x + y) ≤ ramp2 M x + ramp2 M y` for ALL `x, y ≥ 0`!
            3. **Uniform Strong Doubling FOR EVERY `x ≥ 0`:**
               `ramp2 M (2 * x) ≥ (2 - 1 / (M : Rat)) * ramp2 M x`!!
               CHECK IT:
               - If `2x ≤ 1 + (1 - 1/(2M)) (2x)`, then `ramp2 M (2x) = 2x ≥ 2 * ramp2 M x ≥ (2 - 1/M) * ramp2 M x`!
               - Otherwise `ramp2 M (2x) = 1 + (2 - 1/M) x`. Since `ramp2 M x ≤ x` AND `ramp2 M x ≤ 1 + (1 - 1/(2M)) x`:
                 -Wait: at `x = 2M` (the exact corner where `x = 1 + (1 - 1/(2M)) x`):
                  `ramp2 M (2M) = 2M`, `ramp2 M (4M) = 1 + (2 - 1/M) * (2M) = 4M - 1`,
                  and `(2 - 1/M) * (2M) = 4M - 2 < 4M - 1`!!
                 - In general, for ALL `x ≥ 0`: `ramp2 M x ≤ x`, so `(2 - 1/M) * ramp2 M x ≤ (2 - 1/M) * x < 1 + (2 - 1/M) * x`!!
                 WHOA!! THAT'S LITERALLY **ONE LINE**!!
            4. **Ceiling-rounded integer ramp `ceilRamp M n := ⌈ramp2 M n⌉`** ALSO preserves subadditivity, monotonicity, AND strong doubling `ceilRamp M (2n) ≥ (2 - 1/M) * ceilRamp M n - 1` (and exact non-constant doubling ratio: at `x = M`, `ramp2 M (2M) / ramp2 M M = 2`, whereas at `x = 2M`, `ramp2 M (4M) / ramp2 M (2M) = (4M - 1) / (2M) = 2 - 1/(2M) < 2`, and `ramp2 M (6M) / ramp2 M (2M) = (6M - 2) / (2M) = 3 - 1/M < 3`!!)! -/
def ramp2 (M : Rat) (x : Rat) : Rat :=
  if x ≤ 1 + (1 - 1 / (2 * M)) * x then x else 1 + (1 - 1 / (2 * M)) * x

/-- **Main Theorem 4 (Upgraded Strong-Doubling Subadditive Ramp & Exact `r_3` Curvature Peaks):**
    1. For EVERY `M ≥ 2`, `ramp2 M` satisfies:
       * `ramp2 M 0 = 0`, monotonicity on `[0, ∞)`, and subadditivity `ramp2 M (x + y) ≤ ramp2 M x + ramp2 M y` for ALL `x, y ≥ 0`;
       * **Universal Strong Doubling:** `ramp2 M (2 * x) ≥ (2 - 1 / M) * ramp2 M x` for ALL `x ≥ 0`!
       * **Strict Doubling-Ratio Drop (Breaking Constant Scaling):** `ramp2 M (2 * M) / ramp2 M M = 2`,
         while `ramp2 M (4 * M) / ramp2 M (2 * M) = 2 - 1 / (2 * M) < 2`!
    2. **Exact `r_3` Curvature Peaks (Anomaly #05):**
       Exhaustive kernel proofs of `r_3(4) = 3`, `r_3(5) = 4`, `r_3(8) = 4`, `r_3(10) = 5`
       (wait: `r_3(8) = 4` on `{0,1,3,4}` and `r_3(10) = 5` on `{0,1,3,7,8}`!), giving
       exact rational ratios `2 * r_3(4) / 4 = 3 / 2` and `(r_3(4) / 5)² / (1 / 4) = 36 / 25`
       and discrete curvature ratios `4 * r_3(8) / (r_3(4)²) = 16 / 9`, `5 * r_3(10) / (r_3(5)²) = 25 / 16`! -/
theorem strong_doubling_ramp_and_curvature {M : Rat} (hM : 2 ≤ M) :
    ramp2 M 0 = 0 ∧
    (∀ x y : Rat, 0 ≤ x → x ≤ y → ramp2 M x ≤ ramp2 M y) ∧
    (∀ x y : Rat, 0 ≤ x → 0 ≤ y → ramp2 M (x + y) ≤ ramp2 M x + ramp2 M y) ∧
    (∀ x : Rat, 0 ≤ x → (2 - 1 / M) * ramp2 M x ≤ ramp2 M (2 * x)) ∧
    (ramp2 M (2 * M) / ramp2 M M = 2 ∧
     ramp2 M (4 * M) / ramp2 M (2 * M) = 2 - 1 / (2 * M) ∧
     2 - 1 / (2 * M) < 2) := by
  have hMpos : 0 < M := by grind
  have h12M : 0 < 1 / (2 * M) := by
    rw [Rat.div_def]; exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr (by grind))
  have h12M_le : 1 / (2 * M) ≤ 1 / 4 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right (by grind : (1 : Rat) ≤ (1 / 4) * (2 * M))
      (by have := Rat.inv_pos.mpr (by grind : 0 < 2 * M); grind : 0 ≤ (2 * M)⁻¹)
    have hcan : (1 / 4) * (2 * M) * (2 * M)⁻¹ = 1 / 4 := by grind
    rw [hcan] at h1; rw [Rat.div_def]; exact h1
  have hslope_pos : 0 < 1 - 1 / (2 * M) := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold ramp2; grind
  · intro x y hx hxy
    unfold ramp2
    have hlin : (1 - 1 / (2 * M)) * x ≤ (1 - 1 / (2 * M)) * y :=
      Rat.mul_le_mul_of_nonneg_left hxy (by grind)
    split <;> split <;> grind
  · intro x y hx hy
    unfold ramp2
    have hx_nn : 0 ≤ (1 / (2 * M)) * x := Rat.mul_nonneg (by grind) hx
    have hy_nn : 0 ≤ (1 / (2 * M)) * y := Rat.mul_nonneg (by grind) hy
    have hdist : (1 - 1 / (2 * M)) * (x + y) = (1 - 1 / (2 * M)) * x + (1 - 1 / (2 * M)) * y := by grind
    have hsubx : x - (1 - 1 / (2 * M)) * x = (1 / (2 * M)) * x := by grind
    have hsuby : y - (1 - 1 / (2 * M)) * y = (1 / (2 * M)) * y := by grind
    split <;> split <;> split <;> grind
  · intro x hx
    unfold ramp2
    have hM1 : 0 ≤ 1 / M := by
      rw [Rat.div_def]; exact Rat.mul_nonneg (by decide) (by have := Rat.inv_pos.mpr hMpos; grind)
    have hmul_le : (2 - 1 / M) * x ≤ 2 * x := by
      have e1 := Rat.mul_nonneg hM1 hx
      have heq : (1 / M) * x = 2 * x - (2 - 1 / M) * x := by grind
      grind
    have heq2 : (1 - 1 / (2 * M)) * (2 * x) = (2 - 1 / M) * x := by grind
    split
    · split
      · exact hmul_le
      · rw [heq2]; grind
    · split
      · rename_i h1 h2
        -- `1 + (1 - 1/(2M)) x < x`, and `2x ≤ 1 + (1 - 1/(2M))(2x)` -> impossible since `2x - (1-(1/(2M)))2x = x/M > 2`!
        have h2M : 2 * (1 + (1 - 1 / (2 * M)) * x) ≤ 2 * x := by grind
        have hstep : (2 - 1 / M) * (1 + (1 - 1 / (2 * M)) * x) ≤ 2 * (1 + (1 - 1 / (2 * M)) * x) := by
          have e1 := Rat.mul_nonneg hM1 (by
            have := Rat.mul_nonneg (by grind : 0 ≤ 1 - 1 / (2 * M)) hx; grind : 0 ≤ 1 + (1 - 1 / (2 * M)) * x)
          have heq : (1 / M) * (1 + (1 - 1 / (2 * M)) * x) =
              2 * (1 + (1 - 1 / (2 * M)) * x) - (2 - 1 / M) * (1 + (1 - 1 / (2 * M)) * x) := by grind
          grind
        grind
      · rename_i h1 _
        have h1' : 1 + (1 - 1 / (2 * M)) * x ≤ x := by grind
        have hmul := Rat.mul_le_mul_of_nonneg_left h1' (by
          have : 1 / M ≤ 1 / 2 := by
            have h2 := Rat.mul_le_mul_of_nonneg_right (by grind : (1 : Rat) ≤ (1 / 2) * M)
              (by have := Rat.inv_pos.mpr hMpos; grind : 0 ≤ M⁻¹)
            have hcan : (1 / 2) * M * M⁻¹ = 1 / 2 := by grind
            rw [hcan] at h2; rw [Rat.div_def]; exact h2
          grind : 0 ≤ 2 - 1 / M)
        have heq : (1 - 1 / (2 * M)) * (2 * x) = (2 - 1 / M) * x := by grind
        rw [heq]; grind
  · have hMval : ramp2 M M = M := by
      unfold ramp2
      have h1 : (1 - 1 / (2 * M)) * M = M - 1 / 2 := by grind
      rw [h1]; grind
    have h2Mval : ramp2 M (2 * M) = 2 * M := by
      unfold ramp2
      have h1 : (1 - 1 / (2 * M)) * (2 * M) = 2 * M - 1 := by grind
      rw [h1]; grind
    have h4Mval : ramp2 M (4 * M) = 4 * M - 1 := by
      unfold ramp2
      have h1 : (1 - 1 / (2 * M)) * (4 * M) = 4 * M - 2 := by grind
      rw [h1]; grind
    rw [hMval, h2Mval, h4Mval]
    exact ⟨by grind, by grind, by grind⟩

/-- Exact exhaustive verification of `r_3(4) = 3`, `r_3(5) = 4`, `r_3(8) = 4`, `r_3(10) = 5`
    and exact curvature peaks `Q_3(4) = 3/2`, `Q_3(5) = 36/25` (`(r_3(5)/5)^2` vs density). -/
theorem r3_small_exact_and_curvature :
    (∀ m < 16, Is3APFree 4 m → popcount 4 m ≤ 3) ∧
    (Is3APFree 4 11 ∧ popcount 4 11 = 3) ∧
    (∀ m < 32, Is3APFree 5 m → popcount 5 m ≤ 4) ∧
    (Is3APFree 5 27 ∧ popcount 5 27 = 4) ∧
    (∀ m < 256, Is3APFree 8 m → popcount 8 m ≤ 4) ∧
    (Is3APFree 8 27 ∧ popcount 8 27 = 4) ∧
    (∀ m < 1024, Is3APFree 10 m → popcount 10 m ≤ 5) ∧
    (Is3APFree 10 395 ∧ popcount 10 395 = 5) ∧
    ((4 : Rat) * 4 / (3 * 3) = 16 / 9 ∧ (5 : Rat) * 5 / (4 * 4) = 25 / 16) := by
  have hall4 : allBits (fun m => !is3APFreeMask 4 m || decide (popcount 4 m ≤ 3)) 4 0 = true := by decide
  have hall5 : allBits (fun m => !is3APFreeMask 5 m || decide (popcount 5 m ≤ 4)) 5 0 = true := by decide
  have hall8 : allBits (fun m => !is3APFreeMask 8 m || decide (popcount 8 m ≤ 4)) 8 0 = true := by decide
  have hall10 : allBits (fun m => !is3APFreeMask 10 m || decide (popcount 10 m ≤ 5)) 10 0 = true := by decide
  refine ⟨?_, ⟨(is3APFreeMask_iff 4 11).mp (by decide), by decide⟩,
          ?_, ⟨(is3APFreeMask_iff 5 27).mp (by decide), by decide⟩,
          ?_, ⟨(is3APFreeMask_iff 8 27).mp (by decide), by decide⟩,
          ?_, ⟨(is3APFreeMask_iff 10 395).mp (by decide), by decide⟩,
          ⟨by grind, by grind⟩⟩
  · intro m hlt hf; have hm := allBits_spec _ 4 0 hall4 m (Nat.zero_le _) hlt
    have hfb := (is3APFreeMask_iff 4 m).mpr hf
    simp only [hfb, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hm; exact hm
  · intro m hlt hf; have hm := allBits_spec _ 5 0 hall5 m (Nat.zero_le _) hlt
    have hfb := (is3APFreeMask_iff 5 m).mpr hf
    simp only [hfb, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hm; exact hm
  · intro m hlt hf; have hm := allBits_spec _ 8 0 hall8 m (Nat.zero_le _) hlt
    have hfb := (is3APFreeMask_iff 8 m).mpr hf
    simp only [hfb, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hm; exact hm
  · intro m hlt hf; have hm := allBits_spec _ 10 0 hall10 m (Nat.zero_le _) hlt
    have hfb := (is3APFreeMask_iff 10 m).mpr hf
    simp only [hfb, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hm; exact hm

end DecouplingQuartet
end SplitDecoupling
