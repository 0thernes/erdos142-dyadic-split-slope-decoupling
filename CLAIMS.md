# Claims and evidence

Alexander Stephen Donahue · [ORCID](https://orcid.org/0009-0006-8168-9648) · AI-assisted preprint

## One-step inequality

The [rational proofs](SplitDecoupling/ImprovedCharge.lean) use $w(d)=2d/(4-d)$. For rational $d,b,c,\ell$ assume

$$
0\le d<2,\qquad c\le1,\qquad (2-d)c\le b+2d,\qquad
\ell\le4/5,\qquad \ell\le b+d.
$$

Then `charge_bound_34_5` gives

$$
\ell\le 2(b-c)+(34/5)w(d).
$$

The denominator is positive. There is no lower bound on $b,c,\ell$ in this theorem. The two witnesses in `charge_slope_34_5_is_sharp` and `charge_coeff_2_is_sharp` give the optimum within this linear model. [The comparison](LIMITATIONS.md) explains how a nonlinear potential can improve the slope.

## Block inequality

For any natural $N$, let $L,b,d$ be rational sequences and $\Delta_0$ a rational number. The theorem `dyadic_split_telescoping_34_5` assumes

* $0\le b_j\le1$ and $L_j\le4/5$ for $0\le j\le N$,
* $0\le d_j<2$, $(2-d_j)b_{j+1}\le b_j+2d_j$ and $L_j\le b_j+d_j$ for $j<N$,
* $2b_0\le1+(34/5)\Delta_0$.

It proves

$$
\sum_{j=0}^{N}L_j\le \frac95+\frac{34}5\left(\Delta_0+\sum_{j<N} w(d_j)\right).
$$

There are $N+1$ losses and $N$ transition charges. Summing the one-step bound over $j<N$ leaves $2b_0-2b_N$. Apply the initial condition, $b_N\ge0$ and $L_N\le4/5$. The same argument covers $N=0$.

## Periodic model

For every positive integer $M$, set $r(n)=2M\lfloor n/(3M)\rfloor+\min(2M,n\bmod 3M)$ for $n\ge0$. In `b_le_1_sharpness_countermodel`, $r$ vanishes at zero, is positive elsewhere, is nondecreasing and subadditive, and satisfies

$$
r(b)+r(c)\le r(a+b+c)\quad (b,c\le a+1),\qquad 4r(n)\le3r(2n).
$$

At $m=3M$ we have $r(m)=2M$, $r(2m)=2r(m)$ and $3r(2M)=3r(m)$. The normalized excess $(3r(2M)-2r(m))/r(m)$ equals one. These identities obstruct a smaller uniform allowance using only the listed hypotheses.

## Finite sets and a rational example

The [second module](SplitDecoupling/DecouplingQuartet.lean) encodes nonconstant arithmetic progressions with positive common difference. It proves the following statements.

| Result | Lean evidence |
|---|---|
| On $\{0,\ldots,8\}$ the weight $17-2i$ gives a four-element 3-AP-free set weight 52. The maximum cardinality is five and the largest weight at that cardinality is 47. | `triangular_weight_decoupling_n9` |
| The unique largest 9-AP-free subset of $[1,17]$ omits 9. Preserving that prefix gives at most 22 elements in $[1,26]$. Omitting $4,11,18$ instead gives 23. | `k9_N17_unique_max` and `prefix_poisoning_k9_17_to_26` |
| For lengths $3,4,5,7,8,9,10$, the maximum 3-AP-free sizes are $2,3,4,4,4,5,5$. Thus $r_3(9)>r_3(3)^2$. The comparison $40(5/9)+4/9=68/3<24$ is an arithmetic check. | `triangular_weight_decoupling_n9`, `submultiplicativity_and_lp_nonmonotonicity` and `r3_small_exact_and_curvature` |
| For rational $M\ge2$ and nonnegative rational $x$, $f(x)=\min(x,1+(1-1/(2M))x)$ is nondecreasing and subadditive with $f(2x)\ge(2-1/M)f(x)$. The ratios at $M$ and $2M$ are $2$ and $2-1/(2M)$. | `strong_doubling_ramp_and_curvature` |

The [Python check](scripts/verify_split_decoupling_oracle.py) also enumerates all 512 prefix extensions to establish attainment of 22. The example of size 23 gives a lower bound for the unrestricted problem. The rational grid and sampled periodic and ramp checks are finite tests. See [replication instructions](REPLICATION.md).
