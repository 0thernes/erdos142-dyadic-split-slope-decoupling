# Statement scope

The [template](lean/Challenge.lean) and [solution](lean/Solution.lean) use the same imported definitions. The [local check](scripts/check_release.py) compares the theorem headers, then compiles the solution with warnings treated as errors and checks live dependency reports. The check is specific to this source layout. It does not establish acceptance by an external comparator.

| Declaration | What the solution checks |
|---|---|
| Challenge.improved_dyadic_split_slope_34_5 | One-step charge with coefficient 2, failure of a smaller slope at one tuple, and a periodic equality. |
| Challenge.local_vs_global_decoupling_quartet | The weighted example and the prefix extension example. Additional cardinality and ramp statements are in the library. |

For the exact hypotheses and additional library declarations see [claims](CLAIMS.md) and [limitations](LIMITATIONS.md). The [comparator configuration](comparator.json) and [project metadata](formalization.yaml) are local specifications.
