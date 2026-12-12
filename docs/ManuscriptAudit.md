# Manuscript audit

Source: the supplied five-page manuscript, *Sharp Rényi Φ-Entropy Bounds for
Binary Pairs*. The user authorizes treating Guo [4] and Chen--Nair [5] as trusted
mathematical inputs. That authorization does not turn new assertions in this
manuscript, or inaccurate restatements of the references, into axioms.

This audit records the initial reading of the manuscript. See the README for
the checks performed on subsequent proofs.

## Corrections used in the formalization

### The domain in the transfer proof

In Theorems 1 and 2, the sentence for `x + y > 1` evaluates `F(x + y)` even
though `F` is only supplied on `[0,1]`. The same issue occurs in Theorem 3.
The needed argument does not evaluate the function outside its domain:

```text
E[F(Q)] ≤ 1 < x + y ≤ F(x) + F(y).
```

The other branch uses monotonicity followed by subadditivity on `[0,1]`.
This repairs the proof without changing the theorem statement.

### The inverse comparison in Corollary 2

The final displayed comparison in its proof has the wrong direction. For
`1/2 ≤ β ≤ 2` and `0 ≤ t ≤ 1`, the correct comparison is

```text
Φβ⁻¹(t) ≤ Φ₂⁻¹(t).
```

For example, at `t = 1/2`, the left side with `β = 1/2` is
`(1 - sqrt(3)/2)/2`, whereas the right side is `(1 - 1/sqrt(2))/2`.
Since `Φα` is decreasing on `[0,1/2]`, applying `Φα` reverses this
comparison and gives precisely the larger upper bound required by the
corollary. The corollary survives this correction.

### The parameter range in Theorem 3

The proof requires the explicit hypothesis `1/2 ≤ β ≤ 2`, as well as
`β ≤ α ≤ 2` and `1/2 ≤ γ ≤ 2`. Otherwise its invocation of Lemma 5 is
not justified. The formal theorem includes these range conditions.

### The posterior in equation (4)

Interpret equation (4) as a mixture of two point masses:

```text
law(P) = q δu + (1-q) δv,
E[f(P)] = q f(u) + (1-q) f(v).
```

When `u = v`, the two displayed event-probability equations in the paper
cannot both be taken literally: the probability of that single value is
one. The mixture interpretation includes independence correctly. A value
on a zero-probability output event may be set arbitrarily. The Lean model
uses total real division, hence zero on such events; its zero weight removes
the value from the expectation. Rational formulas with denominator `q(1-q)`
need the same endpoint convention or a separate endpoint case.

## Claims that must not be silently imported

### The remainder in Section V-C

The displayed Taylor remainder `O(k⁴)` is false for general `s` and `c₀`.
Writing `A = s(1-s)` and retaining the paper's exact `q`, the expansion has
the generic cubic term

```text
Φα'''(s) A³ (1-2q) k³ / (6 q² (1-q)²).
```

Indeed, the two posterior increments are `Ak/q` and `-Ak/(1-q)`.
Their second and third moments give the displayed quadratic term and the
cubic term above. Thus, in general, truncation after the quadratic term
has remainder `O(k³)`, not `O(k⁴)`.

For an explicit nonzero coefficient, take `α = 1`, `s = 1/4`,
`c₀ = 1/3`, and `q = c₀ + (s-c₀)k`. Then

```text
lim(k→0) [HΦ₁ - Φ₁''(s) s²(1-s)² k² / (2q(1-q))] / k³
  = -27 / (256 log 2) ≠ 0.
```

This is now represented by actual Lean proof scripts, not just this audit's
calculation: `weakShannonRemainder_eq_entropy` ties the scalar residual to the
concrete binary pair; `weakShannonRemainder_div_cube_tendsto` proves the limit;
and `weakShannonRemainder_not_isBigO_fourth_right` disproves the quartic bound
along valid channels. The proof is part of the core build target.

`WeakChannel.lean` supplies the corrected general statement for arbitrary
interior `s,c0` and every positive index: the actual entropy equals the printed
exact-`q` quadratic term plus `o(k²)`, and its quotient by `k²` has the expected
limit. The Shannon counterexample explains why replacing that little-o remainder
by the paper's `O(k⁴)` is not justified.

The paper's assertion after equation (18) that the supremum is attained
only at `s = 1/2` also needs the exception `α = 1`: the same paragraph
correctly states `ρ₁(s) = 1` for every `0 < s < 1`.
The later `CurvatureClassification.lean` proves the maximum and boundedness
classification for `0<α≤2`. Its equality theorem states the corrected condition
`ρ_α(s)=1 iff α=1 or s=1/2` for `1≤α≤2`, with strictness derived from the
actual family rather than an added premise.

### Equality in the channel-wide comparison

Section VI-A states `s* ≤ η`, with equality if and only if `s = s₀`.
The equality characterization cannot be used without nondegeneracy
hypotheses:

- If `c + d = 1`, the output is independent of the input and `s* = η = 0`
  for every input bias.
- If `c = d = 0`, the channel is noiseless and `s* = η = 1` for every
  nondegenerate input bias.

Formula (20) for `s₀` itself has a zero denominator at some boundary
channels. Trusting [4] does not authorize treating this unrestricted
restatement in the new manuscript as a theorem of [4].

### Proposition 3

The manuscript states continuity, strict decrease of the excess on
`[1/2,2]`, and a unique zero, but provides no analytic proof of strict
decrease or uniqueness. A high-precision numerical check gives a zero near

```text
αc ≈ 0.87301452154366269.
```

Sampled derivatives are negative and the entries in Table I agree with
direct evaluation. These observations do not prove a derivative sign on
an entire interval or rule out further zeros. The root approximation is
not a formal theorem or an extra trusted axiom. The follow-up formalization now supplies an independent analytic proof of
continuity and the unique-zero conclusion; it does not use the decimal evidence.
`ExcessOrder.lean` proves normalized excess is nonincreasing. Two zeros would
therefore force an interval of zeros; `AnalyticExcess.lean` rules that out by
analytic continuation on `(0,1)` and the known positive value at `1/2`.
`Threshold.lean` then proves the exact sign threshold. `StrictExcess.lean` further
proves strict decrease of the unnormalized excess through the critical index.

The later exact-rational interval certificate replaces sampling for these two
numerical claims: 362 closed rational intervals cover `[1/2,2]` and bound the
derivative strictly below zero; point enclosures prove the tighter bracket
`0.87301452 < criticalIndex < 0.87301453`. The removable singularity at one is
treated by convergent series, not skipped. The `Certificate*` modules now provide
proof scripts for real interval soundness, series identities and tails, the
actual derivative formulas, and all finite checks. `Proposition3.lean` derives
the full proposition and the exact decimal bracket without an additional
soundness premise. The derivative replay and the four boundary computations
are separate Lake targets. See
[IntervalCertificate.md](IntervalCertificate.md).

The exact radical inequality in Proposition 2 is a different matter: it
has a short algebraic proof and is recorded in
`BinaryPair/Counterexample.lean`, together with the exact logarithmic ratio
and output mass.

### Numerical claims and conjectures

The tables, the numerical grid/local searches, the proposed threshold
values `βc(α)`, the numerical extension of the scalar profile inequality
in Remark 1, and Conjecture 1 are not axioms supplied by [4] or [5].
Finite searches do not prove universal bounds over all binary pairs.
An observed largest admissible inner index also does not establish that
the defining supremum is attained. Their logical status should remain
separate from the proven transfer statements and the exact counterexample.

A later [analytic argument](Conjecture1.md) treats Conjecture 1 using an
asymmetric family of weak channels. It applies separately to each fixed
index below one. The single Z-channel in Proposition 3 continues to have
its own, smaller failure interval. [The Hellinger endpoint proof](HellingerEndpoint.md) and Theorem 3
establish that every inner section contains 1/2. `Admissibility.lean` and
`FeasibleRegion.lean` identify each section as a closed interval with a
greatest element. The full feasible region is compact, and the greatest
inner index is nondecreasing and right continuous in the outer index.
