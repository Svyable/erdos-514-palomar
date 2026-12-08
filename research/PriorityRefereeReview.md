# Mathematical priority review and preliminary referee report

Date: 6 December 2026. AI-assisted internal review, not an independent
human referee report or journal decision.

Reviewed: PR #11 merged commit a07422dd67c2e87849026cede2d23ad01f24aef67a7685c325087da7d3a0ddeb,
including Claude's SmallMenu commit 069a4e3a817ee604e44279036393c9921a993d6b2078b2489533e754ac871517;
manuscript and public statement revisions in PR #12 at b59c5840beb744b0e6587c689b7c4b2c4638c13aa602e6aea2fbf1043672fa72.

**Recommendation: major revision before external submission; retain the
cardinality classification as the principal candidate contribution.**
No counterexample or fatal logical gap was found in the cardinal argument
or the direct Laplace construction during this review. The main concerns
are attribution, presentation of incremental novelty, and accurate reporting
of independent statement fidelity and proof replay. This is not a proof
of novelty, nor an acceptance recommendation on behalf of a journal.

## 1. Priority matrix

| Claim | Assessment |
| --- | --- |
| Superpolynomial escaping path for each transcendental entire function | Boas, unpublished, recorded by Erdős in 1961 and Hayman–Lingham Problem 2.6 |
| Arbitrarily rapid global maximum-modulus growth with finite-order growth along every asymptotic path to infinity | Hayman (1960), Theorem 2, p. 253; documented by Hayman–Lingham and quoted in Oriike's revised note |
| Negative power version of Erdős 514(iii) | Classical consequence of Hayman |
| Negative arbitrary fixed divergent comparison | Corollary of Hayman; explicitly developed in Oriike's revised May 2026 note |
| Alternating-exponential proof | Adaptation of Oriike's April 2026 construction; do not claim originality of this method |
| Positive comparison chosen after the entire function | Elementary selection lemma using Iversen's theorem; superpolynomial version uses Boas |
| Localized Laplace spike as a special function | Classical Fox–Wright generalized hypergeometric function (see section 2) |
| Direct uniform-in-degree Laplace estimates and assembly | Valid alternative proof of a classical envelope; originality of this proof technique not established |
| Exact minimum universal comparison cardinal = dominating number | No exact antecedent found in the targeted search; potentially publishable short deduction/application |
| One counterexample simultaneously defeats every member of a smaller-than-dominating family | No exact antecedent found; principal stronger statement accompanying classification |
| Uncountability and continuum bounds on dominating number | Classical set theory; application to this menu problem is immediate from equality |
| Lean formalization of the direct envelope and classification | Verified by Lean and independent replay; useful formalization contribution, firstness not established |

The original question predates modern set-theoretic formulation of
this menu problem. The cardinal invariant is a newly formulated
extension in this project; it must not be represented as a new
solution of a century-old open problem. Hayman's paper predates
Erdős's 1961 published wording. Neither historical priority nor novelty
can be assigned merely by a registry label.

## 2. Primary and closely related literature

1. P. Erdős, *Some unsolved problems*, Publ. Math. Inst. Hung. Acad.
   Sci. 6 (1961), 221–254, section IV.6, p. 249.
   Bibliographic record: https://real.mtak.hu/201135/
   Original scan: https://combinatorica.hu/~p_erdos/1961-22.pdf
   Indexed extract of p. 249 confirms the escape-path and fixed
   comparison formulation; direct retrieval of the full scan failed
   during this review. Cite the original paper, not just the registry.
2. W. K. Hayman, *On the growth of integral functions on asymptotic
   paths*, J. Indian Math. Soc. (N.S.) 24 (1960), 251–264,
   Theorem 2, p. 253.
   https://www.informaticsjournals.co.in/index.php/jims/article/view/16910
   Publisher page inaccessible during review. The precise fast-growth
   theorem was inspected in the quotation in Oriike's revised TeX.
   It supplies an entire function of infinite lower order with
   log M(r) > exp(lambda(r)) eventually for arbitrarily chosen
   positive increasing lambda with log(lambda(r))/log(r) -> infinity,
   and finite-order growth on each asymptotic path to infinity.
   This is stronger than the discrete envelope needed here.
3. W. K. Hayman and E. F. Lingham, *Research Problems in Function
   Theory*, new edition (2019), Problem 2.6; 2018 draft:
   https://arxiv.org/html/1809.07200v2
   Published book: https://doi.org/10.1007/978-3-030-25165-9
   The draft explicitly attributes the arbitrary global growth and
   finite asymptotic-path order to Hayman, and the superpolynomial
   path theorem to Boas. Problem 2.7 recalls Iversen's theorem.
   This is direct authorial corroboration even without the 1960 scan.
4. Yuta Oriike, *A Negative Answer to the Universal-Function Version
   of Erdős's Third Question in Problem 514*, revised May 2026,
   Theorem 2 and auxiliary-growth selection lemma.
   https://github.com/yuta0x89/ErdosProblems/blob/main/notes/514/erdos_514_third_question_forum_note_revised.tex
   Forum discussion:
   https://www.erdosproblems.com/forum/thread/514?order=oldest
   The April 28 original note supplies the direct alternating
   construction. The May 7–9 exchange expressly corrects the
   attribution and treats the result as a Hayman corollary. Our
   manuscript must incorporate that correction explicitly.
5. A. Blass, *Combinatorial Cardinal Characteristics of the Continuum*,
   Handbook of Set Theory (2010), 395–489.
   https://doi.org/10.1007/978-1-4020-5764-9_7
   A. Blass, *Reductions Between Cardinal Characteristics* (1996),
   Contemporary Math. 192, 31–49.
   https://sites.lsa.umich.edu/ablass/set-theory-papers/
   Standard context for the dominating number and reduction-based
   proofs. The comparison problem can be viewed as a relational
   cardinal invariant; the two reductions are the potentially
   distinctive application, not new set-theoretic machinery.
6. E. M. Wright, *The Asymptotic Expansion of the Generalized
   Hypergeometric Function*, Proc. London Math. Soc. (2) 46 (1940),
   389–408. https://doi.org/10.1112/plms/s2-46.1.389
   R. B. Paris, *The asymptotics of the generalised Bessel function*
   (2017), including the associated 1-Psi-0 function:
   https://arxiv.org/abs/1711.03006
   J. Paneva-Konovska and V. Kiryakova, *The Generalized Fox–Wright
   Function* (2024), definition 1:
   https://doi.org/10.3390/math12121918
   These give the special-function setting for the explicit spike.
7. A. A. Gol'dberg and A. E. Eremenko, *On asymptotic curves of entire
   functions of finite order*, Math. USSR-Sb. 37 (1980), 509–533.
   https://doi.org/10.1070/SM1980v037n04ABEH001989
   Relevant to path-length issues, not an antecedent of the menu
   classification. Do not conflate parts (ii) and (iii).

### Identification of the special function

Set a = k/(k+1). Expanding the exponential in z and using
u = t^(k+1) gives
\[
 L_k(z)=a\sum_{m=0}^\infty\frac{\Gamma(a(m+1))}{m!}z^m
       =a\,{}_1\Psi_0[(a,a);z].
\]
Termwise integration is justified by the same compact-parameter
integrable majorant used in the manuscript. Thus the function itself
is a standard Fox–Wright specialization. Equivalently, after
v = t^k, it is the exponential transform of the survival function
exp(-v^(1+1/k)) of a Weibull law. This is not a new special function.

The elementary estimates in the manuscript are uniform as k tends
to infinity. Fixed-parameter large-z asymptotics alone do not
supply that uniformity; do not substitute such an asymptotic formula
without checking its dependence on k.

## 3. Referee check of the proof

### Upper bound

The adaptive selection lemma is correct. B(t) is bounded on finite
nonnegative time intervals; the infimum of max(1,u) and all candidates
max(1,sqrt(A(t))) with B(t) >= u is at least 1, tends to infinity,
and is at most max(1,sqrt(A(t))) when evaluated at B(t), t >= 0.
Monotonicity also holds: the cap increases and the other candidate
set shrinks as u increases.

Only Iversen's classical existence of a path with A(t) -> infinity
is needed for the cardinal equality. Boas's stronger theorem is
needed only if the selected path is required to be simultaneously
superpolynomial. State this distinction.

For each member h of a dominating family, the step comparison P_h
is positive, nondecreasing and divergent. Eventual domination of
thresholds implies P_h <= K D, with a fixed K >= 1; division by the
positive denominators proves divergence of the new quotient.
This argument is correct and does not require the adaptive function
to be continuous or the comparison family to contain all functions.

### Radial envelope

The integrand and parameter derivative are integrable uniformly
on compact parameter disks. The bounds
(1-t)t^k <= 1 and
(r+1-t)t^k <= (r+1)^(k+1) for t >= 0 give the stated uniform
compact and fixed-degree global estimates after the exact density
integral. The exterior bound uses a valid signed rotation:
tau has the sign of arg(z) when Re(z)>0, and zero otherwise.
The angle constraint makes the real part of w^(k+1) positive
throughout the closing arc; its length factor is O(R) and the
integral tends to zero exponentially. No unproved contour jump
identity is needed.

The peak lower bound x^k-1 follows from the nonnegative real
integrand on [1,x]. Sector centers 2^-n, half widths 2^-n/8 and
positive scales n-1/2 give disjoint sectors and a normalized peak
greater than one, while the disk bound applies at radius n-1.
Amplitudes are chosen independently of degree; the degree is then
chosen large enough to attain the desired peak and exterior bound.
The sum converges locally uniformly, and the other terms cannot
cancel more than the summable error at each peak. The algebraic
transcendence argument is sound: an algebraic relation with a
nonzero leading polynomial coefficient implies polynomial growth
at every sufficiently large modulus, contradicting the peaks.

Path confinement is sound even with infinitely many sectors
accumulating in angle: the sectors are disjoint open sets, and a
connected subset of their union lies in one sector (each sector
and the union of the others form a relative separation).
Fixed-degree finite order in that sector absorbs the summed
constant remainder.

The discrete radial envelope is a classical consequence of
Hayman's stronger theorem. One may prove the main result in
a short note by invoking Hayman, and present the long elementary
Laplace construction as an alternative proof tailored to Lean.
The original 1960 theorem must still be obtained and checked
against its exact wording before external publication.

### Lower bound and stronger obstruction

The family of integer thresholds indexed by F has size at most
|F|. If |F| < d, it is not dominating. Hence a single g exceeds
each member of the threshold family at infinitely many indices.
The envelope is selected once, after g and before the index or
path. For a path with divergent modulus, the finite-order exponent
C may depend on the path; this is harmless, since its good radii
form an unbounded sequence. Each path crosses every sufficiently
large radius after time zero, and crossing times at increasing
radii tend to infinity. The ratio is bounded above by
exp(n^C - n^n) along that subsequence and tends to zero.
For a path whose modulus does not tend to infinity there is
an unbounded-above sequence of times with bounded numerator.
The denominator tends to positive infinity along the entire path.
This also gives lower limit zero. Eventual nonnegativity proves
literal liminf zero in both cases.

The proof does not assume that d is regular; the argument uses
non-domination directly. Do not replace d by the bounding number b:
an eventually common upper bound is a stronger requirement than
the infinitely-often inequalities actually needed. The result
applies also to nonmonotone divergent comparisons, with no
measurability assumptions.

### Strength and scope

The equality is a short consequence of classical analytic existence
theorems and elementary set theory. It is not a major new analytic
growth theorem. Its interest is the sharp new formulation and the
identification of the controlling cardinal invariant. There is
a stronger observation: for any family of size < d, adjoining
the countable powers with positive rational exponents leaves size
< d. The simultaneous obstruction then also defeats every positive
real power, by eventual monotonicity in the exponent once M >= 1.
This is a classical corollary, not a new audited declaration here.

Using the standard theorem that d can vary among models of ZFC,
the minimum may equal aleph1 under CH or be larger in other models.
Do not imply that this repository proves forcing/independence
results: it proves the equality to an established cardinal
invariant and its elementary bounds.

## 4. Required revisions

- Change title and abstract to foreground the cardinality theorem,
  e.g. "The dominating number and universal growth comparisons
  along paths of entire functions."
- In the abstract/introduction explicitly state that the original
  negative question and arbitrary radial envelope are classical
  consequences of Hayman. The current abstract's description of
  Hayman as historical context is insufficient.
- Cite Erdős (1961), p. 249, Hayman (1960), Theorem 2,
  the revised Oriike note, Blass (2010), and Wright (1940).
  Explain the Fox–Wright identification.
- State the simultaneous small-menu liminf theorem as a separate
  named theorem, not only as an intermediate proof consequence.
- Separate the short cardinal proof from the direct analytic
  construction, with a clear theorem/lemma dependency structure.
  The Lamport/Erdős dedication may remain; it does not establish
  endorsement, authorship or priority.
- Explain the distinction between algebraically transcendental over
  C[z] and nonpolynomial entire functions: a polynomial relation
  implies a polynomial global bound, hence a polynomial by
  Cauchy estimates; conversely a polynomial function is algebraic.
- Pin exact proof revision, successful audit logs, and source
  provenance. Do not describe the entire result as independently
  replayed until Comparator passes. Keep part (ii) separate.

## 5. Formal verification status

PR #11 merged. The 16 Laplace and six SmallMenu declarations,
including unconditional envelope and exact threshold, passed
the Lean build and standard-axiom audit:
https://github.com/Svyable/erdos-514/actions/runs/47646822835
Cardinal minimum audit:
https://github.com/Svyable/erdos-514/actions/runs/47646822808

The separate Comparator run
https://github.com/Svyable/erdos-514/actions/runs/47646822864
failed at the statement match for radial_envelope after compiling
both challenge and solution. This is not a failure of the Lean
proof itself, but it blocks independent multi-kernel certification.
PR #12 https://github.com/Svyable/erdos-514/pull/12
uses shared proof-free proposition definitions included in the
definition comparison and adds the literal small-menu liminf and
cardinal bounds. The expanded Laplace audit passed at
https://github.com/Svyable/erdos-514/actions/runs/47647820349
during this review. Independent replay subsequently passed:
https://github.com/Svyable/erdos-514/actions/runs/47647820285
The logs explicitly report acceptance by con-ron, NanoDa and the
Lean default kernel. All four public cardinal declarations passed
the standard-axiom audit, and all nine PR #12 workflows passed.
PR #12 was merged at 83858f98b95fc4688c953948d667c077dfe8ebca3256cc2009e0d7ddf8391e41.
The statement mismatch is resolved; mathematical priority and
independent human review are separate questions.

## 6. Search limits and next external review

Public web literature searches included the exact phrases
"dominating number" with "entire functions", "asymptotic paths",
"maximum modulus", "comparison functions"; Erdős 514 with
"Hayman", "universal comparison" and "dominating number";
growth-rate cofinality, Blass reductions, and generalized
Wright/Fox–Wright Laplace integrals. Examined the repository
manuscript, proof statements, source provenance and relevant CI.
The exact equality and smaller-than-d obstruction were not found
in the retrieved literature. Negative search results are not
evidence of absolute novelty. Full MathSciNet/zbMATH subscription
searches, exhaustive citation graph review, direct access to
Hayman 1960 and independent human refereeing remain outstanding.
In particular ask a specialist in complex function theory to
check the historical analytic sources, and a set theorist to
check prior relational-cardinal reductions and the framing of
the result. No outreach or submission has been performed.

Suggested contribution statement: "We identify the least cardinality
of a universal family of divergent growth comparisons for
transcendental entire functions as the dominating number. The
classification follows from classical escape-path and radial-envelope
theorems; we also give an explicit Laplace-integral construction
suitable for formalization, and formalize the result in Lean."
