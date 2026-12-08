# The exact size of a universal comparison menu

Research draft, 5 December 2026. A proposed sharp extension of Erdős 514(iii).
The proof uses classical theorems, not a new proof of Hayman's growth theorem.
No mathematical priority, external endorsement, or independent review is claimed.

## Statement

Let \(\mathcal E\) be the transcendental entire functions, and write
\(M_f(r)=\max_{|z|=r}|f(z)|\). A family \(\mathcal F\) of real-valued
functions on \(\mathbb R\), all tending to \(+\infty\), is called universal
if for every \(f\in\mathcal E\) there are \(\Phi\in\mathcal F\) and a
continuous escaping path \(\gamma\) such that
\[
 |f(\gamma(t))|/\Phi(M_f(|\gamma(t)|))\to+\infty.
\]
The index may be chosen after \(f\). Write \(\mathfrak d\) for the least
cardinality of a family in \(\mathbb N^{\mathbb N}\) which dominates every
member of \(\mathbb N^{\mathbb N}\) under eventual pointwise inequality.

**Proposed theorem.** In ZFC the minimum cardinality of a universal
comparison family is exactly \(\mathfrak d\). More strongly:

1. For each family \(\mathcal F\) of size less than \(\mathfrak d\), one
   transcendental entire \(f\) defeats *all* its comparisons on *all*
   escaping paths, with each quotient having lower limit zero.
2. A universal family of size \(\mathfrak d\) can consist entirely of
   positive nondecreasing divergent step functions. Its selected paths
   can simultaneously have growth faster than every power of \(|z|\).

## Upper bound

Take an eventually dominating family \(H\subseteq\mathbb N^\mathbb N\)
of cardinality \(\mathfrak d\). For \(h\in H\), define
\[
 P_h(u)=\max(\{1\}\cup\{n\in\mathbb N:\max(n,h(n))\le u\}).
\]
This maximum exists (the index set is finite), is at least one,
is nondecreasing and tends to infinity. The family of these functions
depends only on \(H\), not on the entire function.

Given \(f\), use the affirmative superpolynomial path theorem (Boas;
see the references in the imported part-I formalization) and the
adaptive selection theorem already proved in this repository. They
give an escaping path \(\gamma\), simultaneously superpolynomial,
and a positive nondecreasing \(\Phi_f\ge1\), tending to infinity, for
which the quotient with denominator \(\Phi_f(M_f)\) tends to infinity.

Choose an integer threshold \(a(n)\) such that \(\Phi_f(u)\ge n\)
whenever \(u\ge a(n)\). By domination, some \(h\in H\) satisfies
\(h(n)\ge a(n)\) for every \(n\ge N\). Any admitted index \(n\ge N\)
then satisfies \(n\le\Phi_f(u)\), and every index \(n<N\) is at most
\(N\). Consequently for all real \(u\),
\[
 1\le P_h(u)\le\max(1,N,\Phi_f(u))
 \le \max(1,N)\Phi_f(u).
\]
The quotient with \(P_h\) is at least the quotient with \(\Phi_f\)
divided by \(\max(1,N)\); hence it diverges along the same path.
The menu has cardinality at most \(\mathfrak d\).

## Lower bound

We use the fast-growth half of W. K. Hayman's Theorem 2, p. 253,
as quoted in Yuta Oriike's revised May 2026 note:

For any positive increasing \(\lambda(r)\) with
\(\log\lambda(r)/\log r\to+\infty\), there is an entire \(f\) of infinite
lower order such that \(M_f(r)>\exp(\exp(\lambda(r)))\) for all
sufficiently large \(r\), and on every escaping path on which \(|f|\)
tends to infinity, \(|f(z)|\le\exp(|z|^C)\) eventually for some finite
real \(C\) depending on the path.

The original journal article was not directly accessible in this
research session. The stated theorem is documented in the revised
note and forum discussion linked below. It must be checked against
the primary text before a publication claim.

For each \(\Phi\in\mathcal F\), choose \(a_\Phi:\mathbb N\to\mathbb N\)
such that for every integer \(n\ge2\),
\[
 u\ge a_\Phi(n)\quad\Longrightarrow\quad
 \Phi(u)\ge \exp(n^n).
\]
Only divergence, not monotonicity, is needed. If
\(|\mathcal F|<\mathfrak d\), the family of these thresholds is not
dominating. Thus there exists \(g:\mathbb N\to\mathbb N\) such that
for each \(\Phi\in\mathcal F\), infinitely many \(n\) satisfy
\(g(n)>a_\Phi(n)\).

Choose strictly increasing positive numbers \(b_n\), \(n\ge2\), with
\(b_n\ge n^n\) and \(b_n\ge g(n)\). Interpolate linearly at the integers,
extending positively and increasingly on \((0,2]\), to obtain
\(\lambda\). For \(n\le r<n+1\),
\(\log\lambda(r)/\log r\ge n\log n/\log(n+1)\to\infty\).
Hayman's theorem supplies one \(f\) with \(M_f(n)>g(n)\) for all
sufficiently large integers \(n\). It is transcendental entire
and \(M_f(r)\to\infty\).

Fix any \(\Phi\in\mathcal F\) and any continuous escaping path \(\gamma\).
If \(|f(\gamma(t))|\) does not tend to infinity, some bounded-numerator
sequence \(t_j\to\infty\) has quotient tending to zero, since
\(\Phi(M_f(|\gamma(t)|))\to\infty\).

Otherwise Hayman's path estimate supplies \(C\). For infinitely many
arbitrarily large integers \(n\), \(M_f(n)>g(n)>a_\Phi(n)\).
For these integers the continuous radius of the escaping path attains
\(n\) at some \(t_n\) with \(t_n\to\infty\); compactness of every initial
time interval prevents such times from staying bounded. Therefore,
eventually along that subsequence,
\[
 0\le\frac{|f(\gamma(t_n))|}{\Phi(M_f(n))}
 \le \exp(n^C-n^n)\longrightarrow 0.
\]
Every quotient is eventually nonnegative; hence its lower limit
is zero. The same \(f\) works for the whole family, regardless of
the path and menu choice. This proves the lower bound
\(\mathfrak d\), and the two bounds coincide.

## Exact scope and significance

The countable obstruction is the special case
\(\aleph_0<\mathfrak d\). The result is stronger than saying that
uncountably many comparisons are needed: the optimal cardinal
can depend on the set-theoretic universe. No particular value of
\(\mathfrak d\) is asserted in ZFC.

The upper bound uses the repository's independently verified
adaptive theorem. The lower bound is a new deduction in this
research draft from the quoted classical Hayman theorem, not a
machine-verified proof of Hayman's theorem itself. The companion
Lean module encodes the two reductions with the Hayman envelope
property as an explicit hypothesis, not an axiom or a sorry.
Its status depends on CI. Cardinal equality follows from the
two reductions in ordinary set theory; the cardinal arithmetic
itself is not formalized here.

This is a proposed classification of a natural generalization of
514(iii), not a claim that the original registry problem was newly
solved. A targeted literature search did not locate the exact
classification, but that does not establish novelty.

## References

- W. K. Hayman, *On the growth of integral functions on asymptotic
  paths*, J. Indian Math. Soc. (N.S.) 24 (1960), 251–264, Theorem 2,
  p. 253. https://www.informaticsjournals.co.in/index.php/jims/article/view/16910
- Yuta Oriike, *A Negative Answer to the Universal-Function Version
  of Erdős's Third Question in Problem 514*, revised May 2026,
  theorem quoting Hayman and selection lemma:
  https://github.com/yuta0x89/ErdosProblems/blob/main/notes/514/erdos_514_third_question_forum_note_revised.tex
- Discussion: https://www.erdosproblems.com/forum/thread/514
- A. Blass, *Combinatorial Cardinal Characteristics of the Continuum*,
  Handbook of Set Theory (2010), 395–489.
  https://doi.org/10.1007/978-1-4020-5764-9_7
- Repository adaptive theorem, proof and attribution:
  https://github.com/Svyable/erdos-514/pull/4

## Direct analytic replacement (subsequent research)

[LocalizedSectorEnvelope.md](LocalizedSectorEnvelope.md) proves the exact radial-envelope input by a Cauchy-integral construction in disjoint sectors. It removes the classical dependence on Hayman's original article for this classification. The contour lemma is not yet machine-verified; the two reductions in PR #7 passed their Lean/axiom audit. The proof is subject to independent mathematical review and priority checks.

## Verification update (6 December 2026)

The historical conditional-status paragraphs above describe PR #7, not the current formalization. PR #11 discharges the envelope by the direct [Laplace-spike construction](LaplaceSpikes.md) in `SectorSpikes.lean`. The exact cardinal minimum, radial envelope and small-menu strengthening passed Lean and the standard-axiom audit in [run 47646822835](https://github.com/Svyable/erdos-514/actions/runs/47646822835). The independent cardinal replay initially failed at statement matching; its repair is a separate certification step. The original Hayman paper remains a historical reference, not a hypothesis of the formal proof. No novelty or registry acceptance is claimed.
