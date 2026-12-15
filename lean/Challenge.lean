import SplitDecoupling

namespace Challenge

open SplitDecoupling.ImprovedCharge
open SplitDecoupling.DecouplingQuartet

/-- 1. Sharp improved dyadic split charge bound (`34/5 = 6.8 < 7`) + exact tightness + `b ≤ 1` sharpness. -/
theorem improved_dyadic_split_slope_34_5 :
    (∀ d b c l : Rat, 0 ≤ d → d < 2 → c ≤ 1 → (2 - d) * c ≤ b + 2 * d → l ≤ 4 / 5 → l ≤ b + d →
      l ≤ 2 * (b - c) + (34 / 5) * (2 * d / (4 - d))) ∧
    (∀ C : Rat, C < 34 / 5 → 2 * ((1 / 5 : Rat) - 1) + C * (2 * (3 / 5 : Rat) / (4 - 3 / 5)) < 4 / 5) ∧
    (∀ M : Nat, 1 ≤ M →
      rPeriodic M (2 * M) + rPeriodic M (2 * M) + rPeriodic M (2 * M) =
        2 * rPeriodic M (3 * M) + rPeriodic M (3 * M)) := by
  sorry

/-- 2. Complete local-vs-global decoupling quartet (triangular weight `52 > 47`,
    prefix poisoning `22 < 23`, `r_3(9) = 5 > 4 = r_3(3)²`, `5/9 < 4/7`). -/
theorem local_vs_global_decoupling_quartet :
    (Is3APFree 9 mask4_tri ∧ popcount 9 mask4_tri = 4 ∧ triWeight 9 mask4_tri = 52 ∧
     ∀ mask < 512, Is3APFree 9 mask → popcount 9 mask = 5 → triWeight 9 mask ≤ 47) ∧
    ((∀ mask < 512, Is9APFree 26 (extB17 mask) → 16 + popcount 9 mask ≤ 22) ∧
     Is9APFree 26 fresh23 ∧ ((List.range 26).filter (fun i => fresh23 (i + 1))).length = 23) := by
  sorry

end Challenge
