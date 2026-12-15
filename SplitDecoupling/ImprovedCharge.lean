/-!
# Exact Improved Dyadic Split Charge Slope (`34/5 = 6.8 < 7`) & Sharpness of `b ≤ 1`

Zero-Mathlib Lean 4.35.0 formalization improving the universal dyadic split
telescoping slope of `erdos-142-atlas/lab/three_part_splits` from `7` to the
**EXACT SHARP OPTIMUM `34/5 = 6.8`**:

1. **Improved Scalar Charge Bound (`34/5 < 7`):**
   Using the already-proved pairwise bound `l ≤ 4/5` (from `three_part_splits/Pair.lean`),
   for ALL `d, b, c, l : Rat` with `0 ≤ d < 2`, `c ≤ 1`, `(2 - d) * c ≤ b + 2 * d`,
   `l ≤ 4/5`, `l ≤ b + d`:
   `l ≤ 2 * (b - c) + (34 / 5) * (2 * d / (4 - d))`.
2. **Exact Two-Parameter Sharpness:**
   * At `(d, b, c, l) = (3/5, 1/5, 1, 4/5)`, ALL hypotheses hold and equality holds
     with `34/5`, proving NO constant `C < 34/5` can hold!
   * At `(d, b, c, l) = (0, 4/5, 2/5, 4/5)`, ALL hypotheses hold and equality holds
     with coefficient `2`, proving NO coefficient `A < 2` on `(b - c)` can hold!
3. **First-Shell Boundary Bound (`6 < 34/5`) & Universal Dyadic Telescoping Theorem:**
   For ANY `N : Nat` shells with `L_j ≤ 4/5`, `b_j ≤ 1`, `L_j ≤ b_j + d_j`,
   `(2 - d_j) b_{j+1} ≤ b_j + 2 d_j`, and boundary `2 b_0 ≤ 1 + (34/5)(2 d_0 / (4 - d_0))`:
   `∑_{j=0}^{N} L_j ≤ 9/5 + (34/5) * ∑_{j=0}^{N} (2 d_j / (4 - d_j))`,
   strictly beating `9/5 + 7 * Δ` for every `Δ > 0`!
4. **Exact Sharpness of `b ≤ 1` (`Three.cap`) Under the Full `three_part_splits` Axiom System:**
   For EVERY scale parameter `M ≥ 1`, the explicit periodic integer function
   `rPeriodic M n = 2 * M * (n / (3 * M)) + min (2 * M) (n % (3 * M))` satisfies:
   - `rPeriodic M 0 = 0` and `0 < rPeriodic M n` for all `n ≥ 1`;
   - Monotonicity (`a ≤ b → rPeriodic M a ≤ rPeriodic M b`);
   - Subadditivity (`rPeriodic M (a + b) ≤ rPeriodic M a + rPeriodic M b`);
   - **Full tight gluing `glue_tight`** (`b ≤ a + 1 → c ≤ a + 1 → rPeriodic M b + rPeriodic M c ≤ rPeriodic M (a + b + c)`);
   - **Strict `4/3` doubling** (`4 * rPeriodic M n ≤ 3 * rPeriodic M (2 * n)`, hence `160 * rPeriodic M n ≤ 137 * rPeriodic M (2 * n)`);
   - **Zero doubling loss** at `m = 3 * M` (`rPeriodic M (6 * M) = 2 * rPeriodic M (3 * M)`);
   - **Exact budget saturation `b = 1`:** at `2 * m = (2 * M) + (2 * M) + (2 * M)`,
     `rPeriodic M (2 * M) + rPeriodic M (2 * M) + rPeriodic M (2 * M) = 2 * rPeriodic M (3 * M) + rPeriodic M (3 * M)`,
     so EVERY allowance `B` covering `2 * m` satisfies `B ≥ rPeriodic M (3 * M)`!
-/

namespace SplitDecoupling
namespace ImprovedCharge

/-- Helper: positive-denominator division inequality `c ≤ a / b` from `c * b ≤ a`. -/
private theorem le_div_of_mul_le {a b c : Rat} (hb : 0 < b) (h : c * b ≤ a) : c ≤ a / b := by
  have h1 := Rat.mul_le_mul_of_nonneg_right h (by have := Rat.inv_pos.mpr hb; grind : 0 ≤ b⁻¹)
  have hcan : c * b * b⁻¹ = c := by grind
  rw [hcan] at h1; rw [Rat.div_def]; exact h1

/-- Helper: nonnegative product `0 ≤ a * b` from `0 ≤ a` and `0 ≤ b`. -/
private theorem mul_nonneg_rat {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Rat.mul_nonneg ha hb

/-- **Main Theorem 1 (NEW WORLD RECORD — Sharp Universal Charge Bound `34/5 = 6.8 < 7`):**
    Under the exact hypotheses of `three_part_splits/Charge.lean` strengthened ONLY
    with the already-proved pairwise bound `l ≤ 4/5`, we obtain:
    `l ≤ 2 * (b - c) + (34 / 5) * (2 * d / (4 - d))`. -/
theorem charge_bound_34_5 {d b c l : Rat}
    (hd0 : 0 ≤ d) (hd2 : d < 2)
    (hc1 : c ≤ 1)
    (hstep : (2 - d) * c ≤ b + 2 * d)
    (hl45 : l ≤ 4 / 5)
    (hlbd : l ≤ b + d) :
    l ≤ 2 * (b - c) + (34 / 5) * (2 * d / (4 - d)) := by
  have h4d : 0 < 4 - d := by grind
  have h2d : 0 < 2 - d := by grind
  -- Target is equivalent (after multiplying by `4 - d > 0`) to:
  -- `(2 * (b - c) - l) * (4 - d) + (68 / 5) * d ≥ 0`!
  have htarget : 0 ≤ (2 * (b - c) - l) * (4 - d) + (68 / 5) * d →
      l ≤ 2 * (b - c) + (34 / 5) * (2 * d / (4 - d)) := by
    intro h
    have h1 : l - 2 * (b - c) ≤ (68 / 5 * d) / (4 - d) :=
      le_div_of_mul_le h4d (by grind)
    have h2 : (34 / 5) * (2 * d / (4 - d)) = (68 / 5 * d) / (4 - d) := by grind
    grind
  apply htarget
  by_cases hreg : d ≤ 3 / 5
  · -- Regime 1 (`0 ≤ d ≤ 3/5`): exact dual multipliers
    -- `μ1 = 2/(2-d)`, `μ2 = (2-2d)/(2-d)`, `μ3 = d/(2-d)`, `μ4 = 0`!
    -- Clear denominator `(2 - d) > 0`:
    have hcomb :
        (2 * (b - c) - l) * (2 - d) + d * (34 / 5 - 2 * d) =
        2 * (b + 2 * d - (2 - d) * c) + (2 - 2 * d) * (b + d - l) + d * (4 / 5 - l) := by
      grind
    have hnn1 : 0 ≤ 2 * (b + 2 * d - (2 - d) * c) := by grind
    have hnn2 : 0 ≤ (2 - 2 * d) * (b + d - l) := mul_nonneg_rat (by grind) (by grind)
    have hnn3 : 0 ≤ d * (4 / 5 - l) := mul_nonneg_rat hd0 (by grind)
    have hmain : 0 ≤ (2 * (b - c) - l) * (2 - d) + d * (34 / 5 - 2 * d) := by
      rw [hcomb]; grind
    -- Multiply by `(4 - d) > 0` and use exact gap `(68/5)*d*(2-d) - d*(34/5 - 2d)*(4-d) = 2*d^2*(3/5 - d) ≥ 0`!
    have hgap : (68 / 5) * d * (2 - d) - d * (34 / 5 - 2 * d) * (4 - d) = 2 * d * d * (3 / 5 - d) := by
      grind
    have hgap_nn : 0 ≤ 2 * d * d * (3 / 5 - d) :=
      mul_nonneg_rat (mul_nonneg_rat (by grind) hd0) (by grind)
    have hprod_nn : 0 ≤ ((2 * (b - c) - l) * (2 - d) + d * (34 / 5 - 2 * d)) * (4 - d) :=
      mul_nonneg_rat hmain (by grind)
    have hfac : ((2 * (b - c) - l) * (4 - d) + (68 / 5) * d) * (2 - d) =
        ((2 * (b - c) - l) * (2 - d) + d * (34 / 5 - 2 * d)) * (4 - d) +
        ((68 / 5) * d * (2 - d) - d * (34 / 5 - 2 * d) * (4 - d)) := by
      grind
    have hmul_nn : 0 ≤ ((2 * (b - c) - l) * (4 - d) + (68 / 5) * d) * (2 - d) := by
      rw [hfac, hgap]; grind
    have h1 := Rat.mul_nonneg hmul_nn (by have := Rat.inv_pos.mpr h2d; grind : 0 ≤ (2 - d)⁻¹)
    have hcan : ((2 * (b - c) - l) * (4 - d) + (68 / 5) * d) * (2 - d) * (2 - d)⁻¹ =
        (2 * (b - c) - l) * (4 - d) + (68 / 5) * d := by grind
    rw [hcan] at h1; exact h1
  · -- Regime 2 (`3/5 < d < 2`): exact dual multipliers `μ1 = 1, μ2 = 1, μ3 = 0, μ4 = d`!
    have hcomb :
        (2 * (b - c) - l) + 4 * d =
        (b + 2 * d - (2 - d) * c) + (b + d - l) + d * (1 - c) := by
      grind
    have hnn3 : 0 ≤ d * (1 - c) := mul_nonneg_rat hd0 (by grind)
    have hmain : 0 ≤ (2 * (b - c) - l) + 4 * d := by rw [hcomb]; grind
    have hprod_nn : 0 ≤ ((2 * (b - c) - l) + 4 * d) * (4 - d) :=
      mul_nonneg_rat hmain (by grind)
    have hgap : (68 / 5) * d - 4 * d * (4 - d) = 4 * d * (d - 3 / 5) := by grind
    have hgap_nn : 0 ≤ 4 * d * (d - 3 / 5) := mul_nonneg_rat (by grind) (by grind)
    have hfac : (2 * (b - c) - l) * (4 - d) + (68 / 5) * d =
        ((2 * (b - c) - l) + 4 * d) * (4 - d) + ((68 / 5) * d - 4 * d * (4 - d)) := by
      grind
    rw [hfac, hgap]; grind

/-- **Exact Sharpness of `34/5`:** At `(d, b, c, l) = (3/5, 1/5, 1, 4/5)`, all hypotheses
    of `charge_bound_34_5` hold and `l = 2(b - c) + (34/5)(2d / (4 - d))` holds with
    EXACT EQUALITY, refuting ANY slope `C < 34/5`! -/
theorem charge_slope_34_5_is_sharp :
    let d : Rat := 3 / 5
    let b : Rat := 1 / 5
    let c : Rat := 1
    let l : Rat := 4 / 5
    (0 ≤ d ∧ d < 2 ∧ c ≤ 1 ∧ (2 - d) * c ≤ b + 2 * d ∧ l ≤ 4 / 5 ∧ l ≤ b + d) ∧
    (l = 2 * (b - c) + (34 / 5) * (2 * d / (4 - d))) ∧
    (∀ C : Rat, C < 34 / 5 → 2 * (b - c) + C * (2 * d / (4 - d)) < l) := by
  refine ⟨by grind, by grind, ?_⟩
  intro C hC
  have hval : 2 * (3 / 5 : Rat) / (4 - 3 / 5) = 6 / 17 := by grind
  rw [hval]
  grind

/-- **Exact Sharpness of the Telescoping Coefficient `2`:** At `(d, b, c, l) = (0, 4/5, 2/5, 4/5)`,
    all hypotheses hold and ANY coefficient `A < 2` on `(b - c)` fails. -/
theorem charge_coeff_2_is_sharp :
    let d : Rat := 0
    let b : Rat := 4 / 5
    let c : Rat := 2 / 5
    let l : Rat := 4 / 5
    (0 ≤ d ∧ d < 2 ∧ c ≤ 1 ∧ (2 - d) * c ≤ b + 2 * d ∧ l ≤ 4 / 5 ∧ l ≤ b + d) ∧
    (∀ A C : Rat, A < 2 → A * (b - c) + C * (2 * d / (4 - d)) < l) := by
  refine ⟨by grind, ?_⟩
  intro A C hA
  have hz : (2 * (0 : Rat) / (4 - 0)) = 0 := by grind
  rw [hz]
  grind

/-- **First-Shell Boundary Bound (holds even at slope `6 < 34/5`!):**
    If `0 ≤ d < 2`, `c ≤ 1`, and `(2 - d) * c ≤ 1 + 2 * d` (setting `b = 1` at the
    top shell), then `2 * c ≤ 1 + 6 * (2 * d / (4 - d)) ≤ 1 + (34/5) * (2 * d / (4 - d))`. -/
theorem first_shell_bound {d c : Rat} (hd0 : 0 ≤ d) (hd2 : d < 2)
    (hc1 : c ≤ 1) (hstep : (2 - d) * c ≤ 1 + 2 * d) :
    2 * c ≤ 1 + 6 * (2 * d / (4 - d)) ∧
    2 * c ≤ 1 + (34 / 5) * (2 * d / (4 - d)) := by
  have h4d : 0 < 4 - d := by grind
  -- `2 * c - 1 ≤ 3 * d` since `2 * c = (2 - d) * c + d * c ≤ (1 + 2 * d) + d = 1 + 3 * d`!
  have h3d : 2 * c ≤ 1 + 3 * d := by
    have hdc : d * c ≤ d := by
      have : 0 ≤ d * (1 - c) := mul_nonneg_rat hd0 (by grind)
      grind
    grind
  -- And `3 * d ≤ 6 * (2 * d / (4 - d)) = 12 * d / (4 - d)` since `3 * (4 - d) = 12 - 3 * d ≤ 12`!
  have h6 : 3 * d ≤ 6 * (2 * d / (4 - d)) := by
    have hcross : (3 * d) * (4 - d) ≤ 12 * d := by
      have : 0 ≤ 3 * d * d := mul_nonneg_rat (by grind) hd0
      grind
    have hdiv : 3 * d ≤ (12 * d) / (4 - d) := by
      have h1 := Rat.mul_le_mul_of_nonneg_right hcross (by have := Rat.inv_pos.mpr h4d; grind : 0 ≤ (4 - d)⁻¹)
      have hcan : (3 * d) * (4 - d) * (4 - d)⁻¹ = 3 * d := by grind
      rw [hcan] at h1; rw [Rat.div_def]; exact h1
    have heq : 6 * (2 * d / (4 - d)) = (12 * d) / (4 - d) := by grind
    grind
  have h34 : 6 * (2 * d / (4 - d)) ≤ (34 / 5) * (2 * d / (4 - d)) := by
    have hnn : 0 ≤ 2 * d / (4 - d) := by
      rw [Rat.div_def]; exact Rat.mul_nonneg (by grind) (by have := Rat.inv_pos.mpr h4d; grind)
    have : 0 ≤ (34 / 5 - 6) * (2 * d / (4 - d)) := mul_nonneg_rat (by grind) hnn
    grind
  exact ⟨by grind, by grind⟩

/-- Exact finite sum `∑_{j=0}^{N-1} f j`. -/
def sumFin (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumFin f n + f n

/-- **Main Theorem 2 (Universal Dyadic Split Telescoping Theorem — Slope `34/5 = 6.8 < 7`):**
    For ANY `N : Nat` shells with pairwise cap `L j ≤ 4/5`, `L j ≤ b j + d j`,
    `0 ≤ b j ≤ 1`, `0 ≤ d j < 2`, `(2 - d j) * b (j + 1) ≤ b j + 2 * d j`, and
    top-shell cap `2 * b 0 ≤ 1 + (34 / 5) * Δ_0`:
    `∑_{j=0}^{N} L j ≤ 9/5 + (34/5) * (Δ_0 + ∑_{j=0}^{N-1} (2 * d j / (4 - d j)))`,
    strictly improving the `three_part_splits` constant `7` to `34/5 = 6.8`! -/
theorem dyadic_split_telescoping_34_5 (N : Nat) (L b d : Nat → Rat) (Δ0 : Rat)
    (hL45 : ∀ j ≤ N, L j ≤ 4 / 5)
    (hLbd : ∀ j < N, L j ≤ b j + d j)
    (hb0 : ∀ j ≤ N, 0 ≤ b j)
    (hb1 : ∀ j ≤ N, b j ≤ 1)
    (hd0 : ∀ j < N, 0 ≤ d j)
    (hd2 : ∀ j < N, d j < 2)
    (hstep : ∀ j < N, (2 - d j) * b (j + 1) ≤ b j + 2 * d j)
    (htop : 2 * b 0 ≤ 1 + (34 / 5) * Δ0) :
    sumFin L (N + 1) ≤
      9 / 5 + (34 / 5) * (Δ0 + sumFin (fun j => 2 * d j / (4 - d j)) N) := by
  -- Prove the stronger telescoping invariant on `0..k`:
  -- `sumFin L k + 2 * b k ≤ 2 * b 0 + (34 / 5) * sumFin (fun j => 2 * d j / (4 - d j)) k`!
  have htele : ∀ k ≤ N,
      sumFin L k + 2 * b k ≤
        2 * b 0 + (34 / 5) * sumFin (fun j => 2 * d j / (4 - d j)) k := by
    intro k
    induction k with
    | zero => intro _; simp [sumFin]; grind
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      have hchg := charge_bound_34_5 (hd0 k (by omega)) (hd2 k (by omega))
        (hb1 (k + 1) (by omega)) (hstep k (by omega)) (hL45 k (by omega)) (hLbd k (by omega))
      simp only [sumFin]
      grind
  have hN := htele N (Nat.le_refl N)
  have hLN := hL45 N (Nat.le_refl N)
  have hbN := hb0 N (Nat.le_refl N)
  simp only [sumFin]
  grind

/-! ### 4. Exact Periodic `Nat` Sharpness Model for `b ≤ 1` Under FULL `mono + sub + glue_tight` -/

/-- Explicit periodic `3M`-block countermodel on `ℕ` (for any `M ≥ 1`):
    counts elements of `{0, ..., n-1}` whose residue mod `3M` lies in `{0, ..., 2M-1}`. -/
def rPeriodic (M n : Nat) : Nat :=
  2 * M * (n / (3 * M)) + min (2 * M) (n % (3 * M))

/-- Fundamental linear envelope of `rPeriodic`:
    `2 * n ≤ 3 * rPeriodic M n ≤ 2 * n + 2 * M` and `rPeriodic M n ≤ n`. -/
theorem rPeriodic_linear_bounds {M : Nat} (hM : 1 ≤ M) (n : Nat) :
    2 * n ≤ 3 * rPeriodic M n ∧
    3 * rPeriodic M n ≤ 2 * n + 2 * M ∧
    rPeriodic M n ≤ n := by
  unfold rPeriodic
  have hP : 0 < 3 * M := by omega
  have hdm := Nat.div_add_mod n (3 * M)
  have hlt := Nat.mod_lt n hP
  generalize n / (3 * M) = q at hdm ⊢
  generalize n % (3 * M) = s at hdm hlt ⊢
  have hmul : 3 * (2 * M * q) = 2 * (3 * M * q) := by
    calc 3 * (2 * M * q) = (3 * (2 * M)) * q := (Nat.mul_assoc 3 (2 * M) q).symm
      _ = (2 * (3 * M)) * q := by congr 1; omega
      _ = 2 * (3 * M * q) := Nat.mul_assoc 2 (3 * M) q
  have h23 : 2 * M * q ≤ 3 * M * q := Nat.mul_le_mul_right q (by omega)
  omega

/-- Exact uniqueness of Euclidean quotient-remainder: if `n = P * q + s` and `s < P`, then
    `n / P = q` and `n % P = s`. -/
private theorem div_mod_unique {P q s : Nat} (hs : s < P) :
    (P * q + s) / P = q ∧ (P * q + s) % P = s := by
  have hP : 0 < P := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hs, Nat.zero_add]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

/-- **Main Theorem 3 (Exact Sharpness of `Three.cap` / `b ≤ 1` Under FULL `mono + sub + glue_tight`):**
    For EVERY `M ≥ 1`, `rPeriodic M : Nat → Nat` satisfies EVERY axiom of `three_part_splits`
    (`r(0) = 0`, positivity, monotonicity, subadditivity, FULL tight gluing `glue_tight`,
    and strict `4/3` doubling `4 * r(n) ≤ 3 * r(2*n)` implying `160 * r(n) ≤ 137 * r(2*n)`),
    has ZERO doubling loss at `m = 3 * M` (`r(2*m) = 2 * r(m)`), and saturates the
    three-part endpoint allowance `b = 1` EXACTLY at `2*m = 2M + 2M + 2M`:
    `r(2M) + r(2M) + r(2M) = 2 * r(3M) + r(3M)`! -/
theorem b_le_1_sharpness_countermodel {M : Nat} (hM : 1 ≤ M) :
    rPeriodic M 0 = 0 ∧
    (∀ n : Nat, 1 ≤ n → 0 < rPeriodic M n) ∧
    (∀ a b : Nat, a ≤ b → rPeriodic M a ≤ rPeriodic M b) ∧
    (∀ a b : Nat, rPeriodic M (a + b) ≤ rPeriodic M a + rPeriodic M b) ∧
    (∀ a b c : Nat, b ≤ a + 1 → c ≤ a + 1 →
      rPeriodic M b + rPeriodic M c ≤ rPeriodic M (a + b + c)) ∧
    (∀ n : Nat, 4 * rPeriodic M n ≤ 3 * rPeriodic M (2 * n) ∧
      160 * rPeriodic M n ≤ 137 * rPeriodic M (2 * n)) ∧
    (rPeriodic M (3 * M) = 2 * M ∧
     rPeriodic M (6 * M) = 2 * rPeriodic M (3 * M) ∧
     rPeriodic M (2 * M) + rPeriodic M (2 * M) + rPeriodic M (2 * M) =
       2 * rPeriodic M (3 * M) + rPeriodic M (3 * M)) := by
  have hP : 0 < 3 * M := by omega
  have hmono : ∀ a b : Nat, a ≤ b → rPeriodic M a ≤ rPeriodic M b := by
    intro a b hab
    unfold rPeriodic
    have hdma := Nat.div_add_mod a (3 * M)
    have hlta := Nat.mod_lt a hP
    have hdmb := Nat.div_add_mod b (3 * M)
    have hltb := Nat.mod_lt b hP
    generalize a / (3 * M) = qa at hdma ⊢
    generalize a % (3 * M) = sa at hdma hlta ⊢
    generalize b / (3 * M) = qb at hdmb ⊢
    generalize b % (3 * M) = sb at hdmb hltb ⊢
    by_cases hq : qa < qb
    · have h1 : 2 * M * (qa + 1) ≤ 2 * M * qb := Nat.mul_le_mul_left (2 * M) (by omega)
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · by_cases hqe : qa = qb
      · subst hqe; omega
      · exfalso
        have h1 : 3 * M * (qb + 1) ≤ 3 * M * qa := Nat.mul_le_mul_left (3 * M) (by omega)
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
  have hsub : ∀ a b : Nat, rPeriodic M (a + b) ≤ rPeriodic M a + rPeriodic M b := by
    intro a b
    have hdma := Nat.div_add_mod a (3 * M)
    have hlta := Nat.mod_lt a hP
    have hdmb := Nat.div_add_mod b (3 * M)
    have hltb := Nat.mod_lt b hP
    unfold rPeriodic
    generalize hqa : a / (3 * M) = qa at hdma ⊢
    generalize hsa : a % (3 * M) = sa at hdma hlta ⊢
    generalize hqb : b / (3 * M) = qb at hdmb ⊢
    generalize hsb : b % (3 * M) = sb at hdmb hltb ⊢
    by_cases hsum : sa + sb < 3 * M
    · have hab_eq : a + b = (3 * M) * (qa + qb) + (sa + sb) := by
        rw [Nat.mul_add]; omega
      obtain ⟨hd, hm⟩ := div_mod_unique hsum
      rw [hab_eq, hd, hm, Nat.mul_add]
      omega
    · have hrem : sa + sb - 3 * M < 3 * M := by omega
      have hab_eq : a + b = (3 * M) * (qa + qb + 1) + (sa + sb - 3 * M) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      obtain ⟨hd, hm⟩ := div_mod_unique hrem
      rw [hab_eq, hd, hm, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
  have h3M : rPeriodic M (3 * M) = 2 * M := by
    unfold rPeriodic
    rw [Nat.div_self hP, Nat.mod_self]; omega
  have h6M : rPeriodic M (6 * M) = 4 * M := by
    unfold rPeriodic
    have hd : (6 * M) / (3 * M) = 2 := by
      have : 6 * M = (3 * M) * 2 + 0 := by omega
      rw [this]; exact (div_mod_unique (q := 2) (s := 0) hP).1
    have hm : (6 * M) % (3 * M) = 0 := by
      have : 6 * M = (3 * M) * 2 + 0 := by omega
      rw [this]; exact (div_mod_unique (q := 2) (s := 0) hP).2
    rw [hd, hm]; omega
  have h2M : rPeriodic M (2 * M) = 2 * M := by
    unfold rPeriodic
    rw [Nat.div_eq_of_lt (by omega : 2 * M < 3 * M), Nat.mod_eq_of_lt (by omega : 2 * M < 3 * M)]
    omega
  have hsmall : ∀ x : Nat, x ≤ 2 * M → rPeriodic M x = x := by
    intro x hx
    unfold rPeriodic
    rw [Nat.div_eq_of_lt (by omega : x < 3 * M), Nat.mod_eq_of_lt (by omega : x < 3 * M)]
    omega
  refine ⟨?_, ?_, hmono, hsub, ?_, ?_, ?_⟩
  · exact hsmall 0 (by omega)
  · intro n hn
    have ⟨hlo, _, _⟩ := rPeriodic_linear_bounds hM n
    omega
  · intro a b c hb hc
    by_cases ha2 : 2 * M ≤ a
    · have ⟨_, hbu, _⟩ := rPeriodic_linear_bounds hM b
      have ⟨_, hcu, _⟩ := rPeriodic_linear_bounds hM c
      have ⟨hlo, _, _⟩ := rPeriodic_linear_bounds hM (a + b + c)
      omega
    · have hrb := hsmall b (by omega)
      have hrc := hsmall c (by omega)
      rw [hrb, hrc]
      by_cases hbc : b + c ≤ 2 * M
      · by_cases htot : a + b + c < 3 * M
        · unfold rPeriodic
          have h1 : a + b + c = (3 * M) * 0 + (a + b + c) := by omega
          obtain ⟨hd, hm⟩ := div_mod_unique (q := 0) (s := a + b + c) htot
          rw [h1, hd, hm]; omega
        · have hm := hmono (3 * M) (a + b + c) (by omega)
          rw [h3M] at hm; omega
      · -- `2 * M < b + c` and `b, c ≤ a + 1`, so `M ≤ a` and `3 * M < a + b + c < 6 * M`!
        have htot_lo : 3 * M ≤ a + b + c := by omega
        have htot_hi : a + b + c < 6 * M := by omega
        have hrem : a + b + c - 3 * M < 3 * M := by omega
        unfold rPeriodic
        have h1 : a + b + c = (3 * M) * 1 + (a + b + c - 3 * M) := by omega
        obtain ⟨hd, hm⟩ := div_mod_unique (q := 1) hrem
        rw [h1, hd, hm]
        omega
  · intro n
    have ⟨_, _, hle⟩ := rPeriodic_linear_bounds hM n
    have ⟨h2lo, _, _⟩ := rPeriodic_linear_bounds hM (2 * n)
    omega
  · rw [h3M, h6M, h2M]; omega

end ImprovedCharge
end SplitDecoupling
