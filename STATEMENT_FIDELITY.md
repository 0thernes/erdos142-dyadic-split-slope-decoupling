# Statement Fidelity Audit — `SplitDecoupling`

This audit confirms that every Lean 4 theorem statement in `SplitDecoupling` and `lean/Challenge.lean` faithfully encodes the intended mathematical statement in `paper/main.tex` without vacuous hypotheses, division-by-zero junk values, or hidden axioms.

- `charge_bound_34_5` matches the exact rational hypotheses of `three_part_splits/Charge.lean` strengthened solely by the already-proved `Pair.lean` cap `l <= 4/5`.
- `b_le_1_sharpness_countermodel` verifies `glue_tight` (`b <= a + 1 /\ c <= a + 1 -> r b + r c <= r (a + b + c)`) over all `Nat` inputs and all `M >= 1`.
- All exhaustive subset searches (`n <= 10`, `512` extensions at `N = 26`) use depth-<=10 binary-splitting checkers `allBits` proved sound against `Is3APFree` / `Is9APFree` with zero `native_decide`.

## Palomar Challenge / Solution Target Alignment
All targets declared with `sorry` in `lean/Challenge.lean` are discharged cleanly in `lean/Solution.lean` with `-DwarningAsError=true` and zero `sorry`:
- `Challenge.improved_dyadic_split_slope_34_5`
- `Challenge.local_vs_global_decoupling_quartet`
