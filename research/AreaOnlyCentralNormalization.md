# Area-only central normalization by an anchored image circle

2026-12-07. Written alternative for Erdős 514(ii), not kernel checked or claimed historically novel. This replaces the remaining local logarithmic-derivative/Bloch/Koebe normalization dependency in the existing smooth-potential route. The same global weighted area bound supplies both the initial disk control and the tail length control. It also avoids requiring a nearest boundary point.

## 1. Normalize at the actual outside witness

Let D be a proper simply connected sublevel component, a in D, and z outside D (the witness used in UniformShortAscent). Choose the centered conformal map F: unit disk -> D with F(0)=a. Let d=|z-a|>0 and H=(F-a)/d. Then H is injective and holomorphic, H(0)=0, and it omits w=(z-a)/d of norm 1. We only need length <= C d <= C(|a|+|z|), not the stronger infimum-distance assertion.

For K>1, write L=log K and use the previously proposed smooth density and potential:

    Phi_K(v) = (log(1+|v|^2)-log(1+|v|^2/K))/2
    rho_K(v) = K/((K+|v|^2)*sqrt(1+|v|^2)).

The chain rule gives |(Phi_K o p)'| <= rho_K(p)|p'|, including at p=0. The existing scalar density estimates and polar integration give

    E_K := ∫_disk rho_K(H)^2 |H'|^2 dA <= ∫_C rho_K^2 dA
        <= pi log(1+K)+pi/2 <= 2 pi L   (L>=2).

Also, if |p(start)|<=2 and |p(end)|>=sqrt K, the weighted length of p is >= L/4 when L>=2 log 10. These are exactly the estimates targeted by PR54 and PR61.

## 2. An anchored circle requires no distortion theorem

For each r in [1/4,1/2], let C_r=H({|v|=r}). The set U_r=H({|v|<r}) is open, contains 0, and does not contain w. The compact image of the closed radius-r disk is the closure of U_r: one inclusion by compactness and continuity; the other follows by approximating each circle point by interior points. Injectivity implies C_r=closure U_r \ U_r. The line segment [0,w] must therefore meet C_r, by connectedness, or the first exit of the segment from U_r. Hence C_r contains at least one point of norm <=1. No Jordan curve theorem or regularity of the full domain boundary is necessary.

Define its weighted perimeter

    T(r) = ∫_{0}^{2 pi} rho_K(H(r exp(i theta))) |H'(r exp(i theta))| r dtheta.

The integrand is continuous on this compact annular strip. Cauchy-Schwarz gives

    T(r)^2 <= 2 pi r ∫_0^{2 pi} rho_K(H)^2 |H'|^2 r dtheta
           <= pi ∫_0^{2 pi} rho_K(H)^2 |H'|^2 r dtheta.

Integrating r over [1/4,1/2] yields ∫ T(r)^2 dr <= pi E_K <= 2 pi^2 L. Since the interval has length 1/4, some r has T(r)^2 <= 16 pi^2 L (loose factor two, so no mean-value theorem required).

Fix a single numerical L0 > max(2,2 log 10,256 pi^2), and K0=exp L0. Then T(r) <= 4 pi sqrt L0 < L0/4. Along either oriented arc of C_r starting at the anchored point of norm <=1, weighted length is at most the full T(r). If any point on C_r had norm >=sqrt K0, the smooth crossing estimate would force weighted length >= L0/4, contradiction. So every point on C_r has norm <sqrt K0.

The maximum modulus principle on the closed radius-r disk gives |H(v)|<=sqrt K0 for |v|<=r. For |v|<=1/8, the closed ball of radius 1/8 centered at v lies in that disk. Cauchy's derivative estimate gives |H'(v)|<=8 sqrt K0. Thus every radial segment of H from 0 to 1/8 has length <=sqrt K0 and lies in the fixed disk of radius sqrt K0. The constants are intentionally huge; they need only be absolute.

This is the missing uniform central estimate, with no use of Koebe quarter, distortion, Bloch's theorem, logarithm lift, or weighted maximum of H'/(H-w). All analytic tools (smooth crossing, polar energy, FTC, and Cauchy-Schwarz) are shared with the outer-tail proof.

## 3. Tail selection with a second fixed parameter

Set a0=1/8, R0=sqrt K0. Choose K1=exp L1 sufficiently large depending only on R0 and the fixed positive angular Hall measure m. The same scalar potential comparison as PR61 gives, for |v|<=R0 and |u|>=sqrt K1,

    Phi_K1(u)-Phi_K1(v) >= (L1-log 2-log(1+R0^2))/2 >= L1/4

when L1>=2(log 2+log(1+R0^2)). The generalized starting-radius comparison is straightforward: log(1+|v|^2/K1)>=0, and (1+|u|^2)/(1+|u|^2/K1)>=K1/2.

For a unit direction u put W(u)=∫_{a0}^1 rho_K1(H(ru))|H'(ru)| dr. Cauchy-Schwarz and r>=a0 give W(u)^2 <= E_rad(u)/a0, where E_rad uses the polar factor r. Thus ∫ W^2 dtheta <= 2 pi L1/a0, and the angular measure of {W>=L1/4} is <=32 pi/(a0 L1). Choose L1 so this is strictly less than m. Some Hall-good direction has W<L1/4. The crossing estimate rules out reaching sqrt K1 anywhere in the tail. There rho_K1>=1/(2 sqrt(1+K1)), hence the ordinary tail length is <=(L1/2)sqrt(1+K1). Combined with the initial segment, the total original F-length is <=

    d [sqrt K0 + (L1/2)sqrt(1+K1)].

All constants depend only on the fixed m, not f,a,z or stage index. The half-open bounded-variation and exact endpoint construction are the subjects of PR62 and PR63.

## 4. Formalization order and comparison

A. Prove the topological anchor lemma for an open partial homeomorphism from the unit disk: every smaller image circle meets the segment to any omitted point of norm one. A generic first-exit lemma or a connectedness argument for the segment suffices. No simply connected characterization is required here (the Riemann mapping input is still needed).

B. Derive one weighted circle budget by Cauchy-Schwarz and Tonelli, using the same conformal polar area theorem already being checked. Angular parametrization over [-pi,pi] is equally valid.

C. Apply the already implemented smooth crossing lemma on a circle subarc, or on the whole parametrized circle using the smaller and larger times in either order (the absolute potential difference has the same bound). Apply the maximum modulus theorem and Cauchy derivative estimate on a closed subdisk. Generalize the scalar potential gain to arbitrary fixed starting radius, as in Section 3.

D. Finish the tail energy selection and integrate the radial variation theorem.

Baseline alternative PR37 needs a separate weighted maximum theorem, logarithm-of-modulus chain rule, annular inverse-square integral, holomorphic mean-square lower bound and radial log derivative bound. The new route replaces these with a topological anchor, circle Cauchy-Schwarz, and a standard Cauchy derivative estimate. No formal line-count or runtime advantage has been measured. The Hall selection, sublevel simple connectivity, exact endpoint and global comparator still have to be proved/combined; the proposal is not unconditional Lean 514(ii). No priority claim.

Reference for the classical short-ascent strategy: Lewis–Rossi–Weitsman, On the growth of subharmonic functions along paths (1984), https://doi.org/10.1007/BF02384375. This note builds on the repository's PR60 smooth potential, PR54 polar area, PR61 weighted crossing, PR62 endpoint and PR63 variation work.
