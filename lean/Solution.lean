import SplitDecoupling

namespace Challenge

open SplitDecoupling.ImprovedCharge
open SplitDecoupling.DecouplingQuartet

theorem improved_dyadic_split_slope_34_5 :
    (∀ d b c l : Rat, 0 ≤ d → d < 2 → c ≤ 1 → (2 - d) * c ≤ b + 2 * d → l ≤ 4 / 5 → l ≤ b + d →
      l ≤ 2 * (b - c) + (34 / 5) * (2 * d / (4 - d))) ∧
    (∀ C : Rat, C < 34 / 5 → 2 * ((1 / 5 : Rat) - 1) + C * (2 * (3 / 5 : Rat) / (4 - 3 / 5)) < 4 / 5) ∧
    (∀ M : Nat, 1 ≤ M →
      rPeriodic M (2 * M) + rPeriodic M (2 * M) + rPeriodic M (2 * M) =
        2 * rPeriodic M (3 * M) + rPeriodic M (3 * M)) :=
  ⟨fun _ _ _ _ hd0 hd2 hc1 hstep hl45 hlbd => charge_bound_34_5 hd0 hd2 hc1 hstep hl45 hlbd,
   charge_slope_34_5_is_sharp.2.2,
   fun _ hM => (b_le_1_sharpness_countermodel hM).2.2.2.2.2.2.2.2⟩

theorem local_vs_global_decoupling_quartet :
    (Is3APFree 9 mask4_tri ∧ popcount 9 mask4_tri = 4 ∧ triWeight 9 mask4_tri = 52 ∧
     ∀ mask < 512, Is3APFree 9 mask → popcount 9 mask = 5 → triWeight 9 mask ≤ 47) ∧
    ((∀ mask < 512, Is9APFree 26 (extB17 mask) → 16 + popcount 9 mask ≤ 22) ∧
     Is9APFree 26 fresh23 ∧ ((List.range 26).filter (fun i => fresh23 (i + 1))).length = 23) :=
  ⟨⟨triangular_weight_decoupling_n9.2.1.1,
    triangular_weight_decoupling_n9.2.1.2.1,
    triangular_weight_decoupling_n9.2.1.2.2,
    triangular_weight_decoupling_n9.2.2.2⟩,
   prefix_poisoning_k9_17_to_26⟩

end Challenge
