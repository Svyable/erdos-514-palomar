# A holomorphic Hall estimate via finite Blaschke factors

2026-12-06. Written proof proposal, not yet kernel checked. This specializes the Hall-type selection of Lewis–Rossi–Weitsman (1984), doi:10.1007/BF02384375, to the only case needed for Erdős 514(ii). The proof avoids general subharmonic Riesz decomposition and Green-potential integration against a Riesz measure. It still needs elementary harmonic Poisson representation, finite zero factorization, explicit kernel estimates and a circle covering lemma. No priority claim.

## Statement

There is an absolute finite C such that for any holomorphic g on the unit disk, any real B>0 with |g|<=B there, g(0)≠0, and L>0, the angular length of

    {θ : sup_(0<=r<1) log(B/|g(r exp(iθ))|)>L}

is at most C log(B/|g(0)|)/L. Here log(B/0)=+infinity in the mathematical statement (Lean must use a genuine extended quantity, or the equivalent strict modulus inequality, not Real.log 0). Consequently if the initial logarithmic deficit is sufficiently small relative to L, a fixed positive angular measure of rays satisfies |g(r exp(iθ))|>=B exp(-L) for all r. This is precisely the required near-maximal Hall selection for the entire-function argument.

## 1. Truncate to avoid general potential theory

Choose radii t_j increasing to 1 on which g has no boundary zero; the zeros of a nonzero holomorphic function are discrete. g_j(z)=g(t_j z) is holomorphic on a neighborhood of the closed disk and has finitely many interior zeros a_1,...,a_N with multiplicities, none at 0. Divide by the finite Blaschke product with factors (z-a)/(1-conj(a)z); removable singularities give a zero-free holomorphic h_j on a neighborhood of the closed disk (shrink the neighborhood as necessary). On the unit circle |h_j|=|g_j|<=B. Thus H(z)=log(B/|h_j(z)|) is harmonic on the closed disk, nonnegative by the harmonic minimum principle, and is the Poisson integral of a nonnegative boundary function. For z inside,

    v_j(z)=log(B/|g_j(z)|)=H(z)+Σ_a G(z,a),
    G(z,a)=log |(1-conj(a)z)/(z-a)| >=0.

At the center,

    v_0 := log(B/|g(0)|)=H(0)+Σ_a log(1/|a|).

All subsequent estimates are uniform in the number and positions of zeros and in j. At a zero the extended deficit is infinite. A proof can equivalently phrase all bad events as |g_j|<B exp(-L).

## 2. Inner zeros: an integrable angular majorant

Write a=q exp(iφ) and d=d_circle(θ,φ) in [0,π]. If 0<q<=1/2, then for every r>=0,

    |r exp(iθ)-a| >= q d/π.

Indeed for d<=π/2 the distance from a to the radial line is q sin(d)>=2qd/π, while for d>=π/2 the closest point on the ray is its origin. Since |1-conj(a)z|<=2 for |z|<=1,

    sup_r G(r exp(iθ),a) <= log(2π/(q d)).

Interpret the majorant as +infinity at d=0. Its integral against angular length is 2π(log(2/q)+1), bounded by C_1 log(1/q) uniformly for q<=1/2. Summing over the inner zeros gives a nonnegative function J_inner with integral <= C_1 v_0.

## 3. Outer zeros: split regular and singular kernels

For q>1/2 let y=1-q, x=1-r. The exact identity is

    G = (1/2) log(1 + (1-r²)(1-q²)/|r exp(iθ)-a|²).

For r>=1/4,

    |r exp(iθ)-a|²=(x-y)²+2rq(1-cos d)
                    >= (x-y)²+d²/(2π²),
    (1-r²)(1-q²)<=4xy.

If y is outside [x/2,2x], then |x-y|>=x/2; if y is inside that interval but d>=x/2, the angular term alone controls x²+d². In either case log(1+t)<=t yields

    G <= C_2 y x/(x²+d²).

In the remaining case y and x are comparable and d<x/2, the same identity gives

    G <= K_y(d) := (1/2) log(1+16π² y²/d²).

This nonnegative singular majorant is integrable with angular integral <= C_3 y: substitute d=y u, and bound log(1+c/u²) by log(1+c)+2log(1/u) for 0<u<=1 and by c/u² for u>=1. For r<1/4 use |z-a|>=1/4 and G<=16y; since x in (3/4,1] and d<=π, this is also <= C_2 y x/(x²+d²) after increasing the constant.

Therefore for every r,

    G(r exp(iθ),a) <= C_2 y P_x(d)+K_y(d),
    P_x(d)=x/(x²+d²).

Sum the K_y over the outer zeros to obtain J_outer of integral <= C_3 Σ y <= C_3 Σ log(1/q) <= C_3 v_0. The regular terms are controlled by convolution of P_x with the positive atomic circle measure Σ y δ_φ.

## 4. Positive harmonic term and regular potentials

The Poisson representation of H gives, with ν_H = H(exp(iφ)) dφ/(2π),

    H(r exp(iθ)) <= C_4 ∫ P_x(d_circle(θ,φ)) dν_H(φ).

For r>=1/4 this follows from 1-2r cos d+r²=x²+2r(1-cos d) and 1-r²<=2x; for r<1/4 the Poisson kernel is uniformly bounded and P_x uniformly bounded below. The total mass of ν_H is H(0). Let

    ν = ν_H + Σ_(outer a) (1-|a|) δ_arg(a).

It has mass at most v_0. Let J=J_inner+J_outer; its integral against angular length is <= C_5 v_0.

Define the centered circle maximal density

    Mν(θ)=sup_(0<h<=π) ν(I(θ,h))/h,

where I is the open circular arc of radius h, with the full circle used at h=π. For every x∈(0,1], split angles into d<x and dyadic shells 2^(k-1)x<=d<2^k x. In each shell the kernel is <= 4/(2^(2k)x) and its mass <= Mν(θ) min(2^k x,π) (use the full circle once 2^k x>=π). The innermost term is <=Mν. The geometric series gives ∫P_x dν <= C_6 Mν, uniformly in x. No Hardy-space theorem is required.

For λ>0, the centered maximal estimate is

    angular_length{Mν>λ} <= 6 ν(circle)/λ.

For each point choose an open arc of radius h with ν(I)>λ h. The bad set is open (for fixed h<π the mass of open balls is lower semicontinuous in the center; h=π is constant). Cover any compact subset by finitely many chosen arcs; select greedily in decreasing radius, keeping disjoint arcs. Each discarded arc lies in the triple of a selected arc. Triple arcs have length <=6h; disjointness and ν(I)>λh bound the sum. Inner regularity of angular length gives the result. If an arc is the whole circle, the estimate follows directly from its mass. This is an elementary weak-type circle covering argument, not the Hardy H^p radial maximal theorem eliminated by the annular-area proof.

Combining all terms, for every r,

    v_j(r exp(iθ)) <= J(θ)+C_7 Mν(θ).

Markov on J and the centered maximal estimate bound the set where the right side exceeds L by C_8 v_0/L. In particular the bound also holds for the supremum over r in [0,1). Measurability of the original bad set follows directly from continuity of |g_j|, expressing strict inequalities using rational radial times; the infinite values at zeros create no problem.

## 5. Remove truncation

For the original g, define A_j={θ : ∃ r in [0,t_j), |g(r exp(iθ))|<B exp(-L)}. These sets increase, their measures are uniformly <=C_8 v_0/L by the result for g_j, and their union is the full bad set. Continuity from below yields the bound. Thus good-ray selection is obtained for a holomorphic bounded g using only finite factorizations and elementary estimates.

## 6. Exact application to short ascent

Let D be the proper simply connected component of {|f|<exp(t)} through a with |f(a)|=exp(s), 0<s<t<=b s. Let F:disk -> D be conformal with F(0)=a. Apply the holomorphic Hall estimate to g=f∘F, B=exp(t), L=t-αs, with fixed α=1/2. Then v_0=t-s and

    v_0/L=(t-s)/(t-αs)<=(b-1)/(b-α).

Choose b>1 sufficiently close to 1 that C_8 times this ratio is <π. The good angles have length >π and all their radial images satisfy |f|>=exp(αs). The independent annular-area argument (ShortAscentAnnularArea.md) selects one of these with finite length <=C dist(a,∂D); its finite boundary endpoint has modulus exp(t). This connects the two analytic reductions without the general subharmonic Hall lemma.

## 7. What is and is not eliminated

Eliminated from this proposed proof: general Riesz decomposition of subharmonic functions, arbitrary Green-potential measures and LRW's general Hall proof; the previously eliminated Hardy-space radial maximal theorem remains unnecessary. Required: finite holomorphic zero factorization/Blaschke factors, harmonic Poisson representation, explicit logarithmic kernel estimates, elementary circular weak-type maximal bound, conformal map and Koebe quarter, annular area energy estimates and sublevel topology. The proof of the specialized Hall estimate above is written, not yet Lean certified or independently refereed.

For formalization, isolate the finite sums and Poisson boundary data first; prove the angular geometric estimates as standalone real inequalities. Use extended nonnegative integrals and strict modulus events to avoid the junk value of real logarithms at zero. Do not substitute an axiom for the Holomorphic Hall estimate. No change to the official Comparator or Palomar metadata until the unconditional existence theorem is kernel checked.

## 8. Sublevel topology without boundary regularity assumptions

For any B>0 and an entire f, every component D of {|f|<B} is open. If J is a Jordan curve in D, compactness gives M=max_J |f|<B. The maximum modulus principle on the bounded Jordan interior gives |f|<=M there (the closure is compact and the boundary is J). Its union with J is connected, so the entire filled Jordan domain lies in the same component D. By the classical plane-domain characterization of simple connectivity (every contained Jordan curve bounds an interior contained in the domain), D is simply connected. No smoothness or local connectivity of the boundary of D is assumed. The remaining topology formalization can alternatively use vanishing winding number of loops outside D and the Cauchy integral theorem to construct square roots directly, if this is closer to the Riemann mapping library's actual API. A transcendental entire f is unbounded, so D is proper. If z is a finite boundary point of D, continuity gives |f(z)|<=B, and |f(z)|<B would put z in an open connected ball inside the strict sublevel set intersecting D, contradicting maximality of D. Thus |f(z)|=B exactly. These arguments are classical, not yet kernel checked.
