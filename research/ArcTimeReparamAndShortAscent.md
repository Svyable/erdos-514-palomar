# Finite rectifiable reparametrization and analytic short-ascent dependencies

The first PR31 audit reached ArcTimeStages.lean, with one reported elaboration failure in interval restriction at line 221. Replace the ambiguous EqOn.mono application with explicit membership in the larger Icc. New module ArcTimeReparam.lean uses the actual pinned Mathlib BoundedVariation API, not an assumed arclength theorem.

For p:[0,1] -> C continuous with finite variation, V(x)=Var_[0,x](p) is finite, monotone and continuous. Adjacent variation additivity gives V(y)-V(x)=Var_[x,y](p); one-sided short-interval variation limits prove continuity. Equal V values force equal p values. V maps [0,1] onto [0,L], L=V(1). Choose one preimage of each time t and define q(t)=p(preimage(t)). Then q(V(x))=p(x), regardless of plateaux. For a<b choose preimages x<=y; V([x,y])=[a,b]. Mathlib eVariationOn.comp_eq_of_monotoneOn and congruence imply Var_[a,b](q)=Var_[x,y](p)=b-a. Endpoints and image are preserved. This suffices for local arclength conversion, not yet the translation to absolute-time stages or recursive selection of ascent arcs. The eight theorem declarations must pass CI before counting them as verified.

## Primary-source analytic audit

Lewis–Rossi–Weitsman, On the growth of subharmonic functions along paths, Ark. Mat. 22 (1984), 109–119, doi:10.1007/BF02384375. Primary text: https://projecteuclid.org/journals/arkiv-for-matematik/volume-22/issue-1-2/On-the-growth-of-subharmonic-functions-along-paths/10.1007/BF02384375.pdf . Read Lemma A, Lemma 1, Section 2, Section 5. PDF screenshot access returned an HTML iframe; the indexed text was accessible.

Lemma A gives a lower bound on angular measure of rays throughout which a normalized subharmonic function w in the unit disk remains positive, when w(0) is sufficiently near 1. Section 5 uses Green potentials and disjoint projected circular arcs (outer annulus), and superharmonic decomposition and radial potential estimates (inner disk). Do not replace the radial condition by boundary positivity or just a pointwise mean-value inequality.

Lemma 1 uses a normalized conformal map F from the disk to a proper simply connected domain D. Besides Hall, its inputs are:
* Koebe lower and upper growth bounds for F/F'(0) after centering F(0)=0;
* a universal area bound for the logarithmic derivative (eq. 2.2), proved by splitting at |F/F'(0)|=1, Cauchy–Schwarz, injective change of variables, and radial integrals;
* a weak-tail bound for sup_{0<r<1} |F(re^{iθ})|/r (eq. 2.4), via Hardy-space H^{1/4} norm and radial maximal inequality;
* F'(0)<=4 dist(0,boundary D), from the quarter theorem.
Select one direction in the positive-ray set which avoids the two exceptional sets, then use the pointwise product of radial supremum and weighted logarithmic-derivative integral to bound its ordinary radial length. Finite length gives a finite boundary endpoint (completeness and injectivity/open inverse). For continuous u in a strict sublevel component, its boundary attains the target value; positive normalized w along the ray yields the stage's lower bound, including the endpoint by continuity. This is the exact local analytic work package, not a Lean proof of these estimates.

Next isolate the local short-ascent statement for continuous log-positive modulus of entire functions, the proper sublevel-component topology, and the conformal-library footprint at the pinned revision. Close the translation from finite arcs to the global clock: positive durations from distinct endpoint levels, divergence of total duration from unbounded endpoint norms, and translation of eVariationOn by a real shift (again use comp_eq_of_monotoneOn). Then discharge the short-ascent hypothesis. No addition of a global axiom, no claim of unconditional part(ii) or Palomar acceptance.
