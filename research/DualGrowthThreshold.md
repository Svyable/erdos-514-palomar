# Two sharp thresholds for universal growth comparisons

Research extension of Erdős 514(iii), 6 December 2026. The original
cardinal equality and its small-menu obstruction have independently
replayed proof evidence at the base revision. The strengthening below
is a new mathematical deduction from those results; its accompanying
Lean module is submitted for CI, not claimed to have passed yet.
No mathematical priority, honorary naming acceptance, or publication
is asserted.

## Statement

Write E for transcendental entire functions, M_f(r) for maximum
modulus, and call a path admissible if it is continuous, |γ(t)| → ∞,
and |f(γ(t))| → ∞. For a fixed divergent comparison Φ: R → R put
Q(f,γ,Φ;t)=|f(γ(t))|/Φ(M_f(|γ(t)|)). All quotients are eventually
nonnegative. A fixed menu is weakly universal if for every f in E
there are an admissible path and a member Φ for which Q is unbounded
on every tail (equivalently extended-real limsup = +∞).
It is strongly universal if Q → +∞. Define u_weak and u_strong as
the least sizes of these menus. In each case the minimum is unchanged
if success is required for EVERY admissible path, with the member
allowed to depend on f and the path. Menus attaining the minima can
be chosen positive, nondecreasing and divergent.

**Theorem (dual growth threshold).**
u_weak = b and u_strong = d, hence ℵ₀ < u_weak ≤ u_strong ≤ c.
Here b and d are the classical bounding and dominating numbers for
eventual domination of N^N, and c = 2^ℵ₀.

**Stronger obstruction.** For any fixed menu F of size < b, one
transcendental entire f satisfies Q → 0 for EVERY member and EVERY
admissible path. For size < d, the already proved single-witness
obstruction gives arbitrarily late arbitrarily small Q on ALL
escaping paths, even when |f(γ(t))| does not diverge.

The admissibility condition in the weak theorem is essential. If it
is removed, one comparison Φ(u)=sqrt(max(1,u)) suffices: join maximum
modulus points on the circles of radii 1,2,... by continuous arcs and
radial segments staying outside the preceding circle. M_f(n)→∞,
so at the chosen points Q→∞. The interpolated path need not have
|f|→∞. Thus the unrestricted weak minimum is 1, not b.

## Proof of weak upper bound, on every admissible path

Choose an unbounded family H ⊆ N^N of size b (no common eventual
upper bound). Replace each h by the monotone hull
s_h(k)=Σ_{j≤k} h(j). This preserves unboundedness and never decreases
any value. Use the fixed step functions already employed in
DominatingThreshold:
P_h(u)=max({1} ∪ {k∈N : max(k,s_h(k))≤u}).
They are positive, nondecreasing and divergent.

Fix arbitrary f and admissible γ. Let A(t)=|f(γ(t))|,
B(t)=M_f(|γ(t)|). Select t_n≥n with A(t_n)≥n² (possible since A→∞),
and integers g(n)≥B(t_n). By unboundedness some h∈H has h(n)>g(n)
for infinitely many n. At each such n≥1, every k≥n has
s_h(k)≥h(n)>B(t_n), hence P_h(B(t_n))≤n. Therefore Q(t_n)≥n.
The sequence of good indices is unbounded, and t_n≥n, so Q is
unbounded on every tail. The family was fixed before f and γ.
Boas's path theorem supplies at least one admissible path for
each f (indeed a superpolynomial one).

## Proof of weak lower bound and eventual-zero obstruction

Let |F|<b. For every i and n choose an integer a_i(n) such that
Φ_i(u)≥exp((n+1)^(n+1)) whenever u≥a_i(n). Such thresholds exist
even for nonmonotone comparisons, by divergence. Since the family
of thresholds has cardinality <b, a common eventual upper bound
g∈N^N exists: for each i, eventually a_i(n)≤g(n).

Use the proved radial-envelope theorem (SectorSpikes.haymanEnvelope)
to choose ONE f with M_f(n)≥g(n) eventually and with finite order
along every admissible path: for each such γ there is a finite C
such that eventually A(t)≤exp(r^C), r=|γ(t)|. This theorem also gives
transcendence, entireness and M_f(r)→∞. The maximum-modulus principle
makes M_f nondecreasing for nonnegative radii.

Fix i and γ. Put n=floor(r), x=n+1. Eventually n≥2, n≥C,
and g(n)≥a_i(n). Then
M_f(r)≥M_f(n)≥g(n)≥a_i(n),
so Φ_i(M_f(r))≥exp(x^x)>0. Since 1≤r<x and C≤n, we have
r^C≤r^n≤x^n=x^(x-1). The existing elementary estimate
SmallMenu.exp_rpow_le gives
exp(x^(x-1))/exp(x^x)≤1/x.
Consequently 0≤Q≤1/(n+1)→0, at ALL sufficiently late times,
not merely at a subsequence of integer-radius crossings.
This defeats every member on every admissible path, and proves
the weak lower bound. The witness depends on the menu, not i or γ.

In fact this argument works for ANY menu whose displayed threshold
family has a common eventual upper bound, regardless of its size.
The <b condition guarantees that bound. The comparison need not
be measurable or monotone. No uniform onset time or exponent over
the paths is asserted.

## Strong threshold, including every-path formulation

The existing d lower bound applies to every escaping path and thus
also every admissible one. The d upper construction fixes a dominating
H and the step comparisons P_h from DominatingThreshold. For each
admissible γ, the adaptive comparison lemma gives a divergent Φ≥1
with A(t)/Φ(B(t))→∞ (local boundedness of B follows from continuity
on compact intervals). Domination of the thresholds of Φ by some h
gives P_h≤KΦ, K≥1, using the proved stepComparison_bound. Thus
A(t)/P_h(B(t))→∞. No dependence of the menu on f or γ is required,
only the choice of its member. Consequently the least cardinal
is d even for the strengthened every-admissible-path requirement.

## Interpretation, limitations and prior art

The two equalities give an exact boundary between intermittent and
sustained relative growth. They are not empirical laws or growth
rates for arbitrary real functions. The middle interval [b,d)
may be empty; b<d is consistent, not a ZFC theorem. Menus of
sufficient cardinality need not themselves be universal; the
classification concerns the minimum attainable cardinality.
Unbounded-on-every-tail and eventual-zero are stated directly
rather than using real-valued limsup/liminf junk values in Lean.
The proof does not assume regularity of d.

Prior analytic ingredients: Boas (unpublished, cited by Erdős and
Hayman–Lingham); Hayman, On the growth of integral functions on
asymptotic paths (1960); the explicit radial-envelope proof in
SectorSpikes and its historical sources. Set-theoretic context:
A. Blass, Simple Cardinal Characteristics of the Continuum
https://arxiv.org/abs/math/9405202 and Combinatorial Cardinal
Characteristics of the Continuum
https://doi.org/10.1007/978-1-4020-5764-9_7.
Existing original theorem and attribution:
https://github.com/Svyable/erdos-514/blob/ee4358c87afb537f327012a9b1ef49c332511b76409f860b451d280319c6c053/research/PriorityRefereeReview.md.
The base revision's cardinal independent replay passed:
https://github.com/Svyable/erdos-514/actions/runs/47681773715.
The proposed b/d refinement needs its own Lean replay and scoped
literature/referee review before any publication or priority claim.
