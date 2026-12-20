# Limits of the results

This AI-assisted preprint by Alexander Stephen Donahue makes no priority or peer-review claim. The asymptotic formula in [Erdős problem 142](https://www.erdosproblems.com/142) remains open.

## Which constant is sharp?

The slope $34/5$ is optimal **for a one-step linear potential** at loss cap $4/5$. Write $w(d)=2d/(4-d)$. In the inequality

$$
\ell\le A(b-c)+Cw(d)
$$

the admissible point $(d,b,c,\ell)=(0,4/5,2/5,4/5)$ forces $A\ge2$. The point $(3/5,1/5,1,4/5)$ then forces $C\ge (17/6)(4/5+4A/5)\ge34/5$. Both lower bounds are attained together by the [linear certificate](SplitDecoupling/ImprovedCharge.lean).

The linearity restriction matters. Two companion proofs use a difference $\Phi(b)-\Phi(c)$ with a piecewise linear function on $[0,1]$.

| Loss cap | Slope | Intercept | Companion result |
|---|---|---|---|
| $4/5$ | $169/25$ | $9/5$ | [Four-piece potential](https://github.com/0thernes/erdos142-nonlinear-split-sa3/blob/f2afb1890ab93bf1f2d412b43b2ccac43d36e3ed/NonlinearSplitSA3/NonlinearSplit169_25.lean) |
| $31/40$ | $337/50$ | $71/40$ | [Three-piece potential](https://github.com/0thernes/erdos142-universal-cut-split-sa3/blob/f267d5778b378dc10f18eca9d1e214e062be088c/CutSplitSA3/DyadicSlopeAndTightness.lean) |

Both companion theorems bound $N$ losses with $N$ charges under the recurrence for every index. The linear block theorem here uses an initial condition and a separate terminal cap. The first companion already improves the one-step slope at the original cap for states in $[0,1]$. The second assumes a smaller cap. At the linear equality point with $d=3/5$, the loss $4/5$ exceeds $31/40$. Neither comparison establishes an optimal slope for losses realized by progression-free intervals.

## Interpretation and verification

* The scalar telescoping theorem assumes bounds on sequences. To use a logarithmic density drop for actual intervals one must construct the sequences and compare the rational charge to the logarithmic drop. A [separate interval proof](https://github.com/0thernes/erdos142-universal-cut-split-sa3/blob/f267d5778b378dc10f18eca9d1e214e062be088c/interval/IntervalBridge.lean) carries out an interval application with the smaller cap.
* The periodic example and the rational ramp test the consequences of specified inequalities. Neither example is constructed as a progression-free extremal counting function. The finite examples concern the indicated sizes only.
* [Lean solutions](lean/Solution.lean) and [statement templates](lean/Challenge.lean) serve different purposes. The two placeholders belong to the templates. See the [claim ledger](CLAIMS.md) for the library results beyond the two solution targets.
* Python checks individual instances and finite enumerations. Rebuild the Lean implementation to check the universal statements. A checksum verifies correspondence with a listed digest. It establishes neither authorship nor mathematical correctness.
