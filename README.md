# Formalization of `doi:10.1007/s00526-020-01886-3`

> **Version formalized** · The [published journal article](https://doi.org/10.1007/s00526-020-01886-3) (2021), pp. 1–25. The theorem numbers, equation numbers and page references follow this edition.

Lean 4 (`v4.37.0`) formalization of *Orlicz–Minkowski flows* by Paul Bryan, Mohammad N. Ivaki and Julian Scheuer.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *Orlicz–Minkowski flows*
- **Authors** · Paul Bryan, Mohammad N. Ivaki and Julian Scheuer
- **Source** · *Calculus of Variations and Partial Differential Equations* **60** (2021), article 41 · [DOI 10.1007/s00526-020-01886-3](https://doi.org/10.1007/s00526-020-01886-3)
- **Copyright of the journal article** · © 2021 Paul Bryan, Mohammad N. Ivaki and Julian Scheuer. The article is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- **Adaptation** · The Lean proofs and this guide were prepared with OpenAI Codex. The formalization uses [Parabolic approaches to curvature equations](https://github.com/mohammadivaki/parabolic-curvature-equations/tree/ecdf76c850430f8bfadd9f6d1077afb138571d32) and [Christoffel–Minkowski flows](https://github.com/mohammadivaki/christoffel-minkowski-flows/tree/e518bbe000a462e6dac9d06202b9f852d061632e). The [formalization notes](#formalization-notes) explain the corrections to the journal version.
- **Formalization license** · The project has no repository-wide license. The four modules adapted from PaperLib are covered by the [Apache License 2.0](LICENSE-PaperLib). Their headers record the sources and changes.

## Architecture

The hypersurfaces lie in $\mathbb{R}^{n+1}$, with $n\geq 1$. We solve the scalar equation for the support function and recover the vector evolution from the prescribed initial embedding.

- [**Theorem 2.1**](Orlicz/Flows.lean#L52) · The normalized flow (2.1) exists for all $t\geq 0$ and converges smoothly along a sequence of times to an origin-symmetric solution of (1.2).
- [**Theorem 2.3**](Orlicz/Flows.lean#L66) · For every admissible initial hypersurface, the flow (2.3) exists for all $t\geq 0$ and subconverges smoothly to a solution of (1.2) with $\gamma=1$. The whole flow converges under an [additional gradient inequality](Orlicz/Flows.lean#L77). Under the printed hypotheses, [full convergence can fail](Orlicz/Counterexample.lean#L58).
- [**Counterexample to Theorem 2.3**](Orlicz/Counterexample.lean#L27) · In dimension two, for one prescribed initial embedding, the smooth subsequential limits form an [arc of distinct stationary translates](Orlicz/Counterexample.lean#L74). The support function has no pointwise limit.
- [**Theorem 2.6**](Orlicz/MeasureEquality.lean#L121) · For an even measure whose support lies in no great subsphere, we construct an origin-symmetric convex body with positive support function satisfying $\varphi(h_K)\thinspace dS_K=\gamma\thinspace d\mu$.
- [**Theorem 2.7**](Orlicz/MeasureEquality.lean#L159) · We solve $dS_K=\gamma\varphi(h_K)^{-1}\thinspace d\mu$ when the support of $\mu$ meets every open hemisphere. One [solution](Orlicz/MeasureEquality.lean#L139) has every orthogonal symmetry of $\mu$.
- [**Theorem 5.1**](Orlicz/ChristoffelEmbedding.lean#L42) · We construct the embeddings in (5.1) and prove smooth convergence in support coordinates to a [stationary hypersurface](Orlicz/Christoffel.lean#L44).

[Orlicz.lean](Orlicz.lean) imports the project. The [project metadata](formalization.yaml) lists the main declarations.

## Source Correspondence

The declarations below belong to the namespace `Orlicz`.

<details>
<summary>§2 · Main declarations and hypotheses</summary>

- [Theorem 2.1](Orlicz/EvenFlow.lean#L148). `theorem_2_1` covers all four alternatives for $\varphi$, including the strict initial entropy inequality in case (3-d). [`theorem_2_1_geometric`](Orlicz/Flows.lean#L52) prescribes the initial embedding.
- [Theorem 2.3](Orlicz/Flows.lean#L66). `theorem_2_3_geometric_subsequence` proves smooth subconvergence. [`theorem_2_3_geometric_of_gradient`](Orlicz/Flows.lean#L77) assumes the gradient inequality discussed below. The [counterexample](Orlicz/Counterexample.lean#L27) concerns the assertion of full convergence for a prescribed initial embedding.
- [Theorems 2.6 and 2.7](Orlicz/MeasureEquality.lean#L121). `theorem_2_6_even` and `theorem_2_7_general` express the equations as equalities of Borel measures. In Theorem 2.7 we extend $1/\varphi$ continuously by zero. The body contains the origin and has nonempty interior. [`theorem_2_7_group`](Orlicz/MeasureEquality.lean#L168) treats a prescribed group of symmetries.
- [Power laws](Orlicz/Powers.lean). The three $L_p$ results in the abstract cover the regular even problem for $p>-n-1$, the general even problem for $p>0$ and the general problem for $p>1$. In [Remark 2.4](Orlicz/Flows.lean#L89) smooth subconvergence suffices for existence in the regular problem when $p>n+1$.

</details>

<details>
<summary>Hypersurfaces and the three vector equations</summary>

A [`Surface`](Orlicz/Geometry.lean#L92) consists of a convex body containing the origin in its interior, a smooth support function away from zero and positive principal radii. The radii are the eigenvalues of $\bar{\nabla}^2 h+h\bar{g}$. The product of the radii is the density of the surface area measure with respect to spherical area. The area measure is defined independently of smoothness. In these coordinates the [stationary equation](Orlicz/Geometry.lean#L112) is $f\varphi(h)\sigma_n=\gamma$.

We first solve the scalar equation in Gauss coordinates. The time derivative of the inverse Gauss map contains a tangential term. In [EmbeddingField](Orlicz/EmbeddingField.lean) we solve for the change of the normal that cancels the tangential term in $\partial_t X+\eta X$. The [ODE for the labels](Orlicz/EmbeddingLabels.lean) yields compatible maps on overlapping time intervals. In [Embedding](Orlicz/Embedding.lean) we recover the full vector derivative, including $-\eta X$, for any smooth initial parametrization by the sphere. The corresponding proof for (5.1) is in [ChristoffelEmbeddingGeometry](Orlicz/ChristoffelEmbeddingGeometry.lean).

Smooth convergence of hypersurfaces means uniform convergence of the homogeneous support functions and all their derivatives on the unit sphere. No assertion about convergence of the initial labels is needed.

</details>

<details>
<summary>Short-time existence, uniqueness and continuation</summary>

For (2.3), the [local operator](Orlicz/LocalJet.lean) is smooth and elliptic on the open set of positive support functions with positive radii. By uniqueness on overlapping intervals we obtain a [maximal solution](Orlicz/LocalMaximal.lean).

For (2.1), first prescribe a continuous coefficient $\eta$. Put $q(0)=0$, $q'=1-\eta$ and $h=e^q u$. The equation for $u$ is

$\displaystyle \partial_t u=f u\varphi(e^q u)e^{nq}\det(\nabla^2 u+u\bar{g})-u.$

Since the spherical gradient is tangent to the sphere, we may represent $q$ as the normal component of the gradient variable in the parabolic solver. In [ForcedOperator](Orlicz/ForcedOperator.lean) we verify ellipticity and recover the operator on the sphere. The [uniform existence time](Orlicz/ForcedUniform.lean) follows by linearizing at the limiting initial hypersurface and estimating the change of the initial support and the time integral in the Hölder norm. We differentiate the [rotated solution](Orlicz/ForcedSpatial.lean) to obtain spatial regularity and [undo the rescaling](Orlicz/ForcedScaling.lean).

For $d\mu=d\theta/f$, the desired coefficient is

$\displaystyle \zeta(t)=\frac{(n+1)V(K_t)}{\int_{\mathbb{S}^n}h/\varphi(h)\thinspace d\mu}.$

The [support ratio estimate](Orlicz/NormalizedShortRatio.lean) and [volume and moment bounds](Orlicz/NormalizedShortMultiplier.lean) make $\eta\mapsto\zeta$ a [contraction](Orlicz/NormalizedShort.lean) on a short interval. We prove [smoothness in time](Orlicz/NormalizedShortTime.lean) at the fixed point. For [uniqueness](Orlicz/NormalizedUnique.lean), we compare the product of the two opposite support ratios at independent directions. The terms involving the normalizations cancel.

Once the support functions, the normalization and the radii are bounded above and away from zero, the [first variation](Orlicz/NormalizedLipschitz.lean) bounds the Lipschitz constant of $\zeta$. For the polar support $u$, the additional term $(\zeta-1)u$ does not change ellipticity or concavity in the Hessian. We apply the [parabolic Evans–Krylov estimate](Orlicz/NormalizedHigherHolder.lean) with a Lipschitz parameter and then the [spatial Schauder estimates](Orlicz/NormalizedHigherSchauder.lean). Differentiating the inverse angular map yields the [bounds for the original supports](Orlicz/NormalizedHigher.lean). A [smooth subsequence near a finite endpoint](Orlicz/NormalizedCompact.lean) would permit a restart before the endpoint and an [extension beyond it](Orlicz/NormalizedContinuation.lean). For the local equation we carry out the corresponding argument in [LocalContinuation](Orlicz/LocalContinuation.lean).

</details>

<details>
<summary>§3 · Support, curvature and convergence estimates</summary>

- **Lemmas 3.1–3.2.** In [PrincipalProof](Orlicz/PrincipalProof.lean) we prove the time and spatial derivative identities in a principal frame. The proofs include Jacobi's determinant identity, the Codazzi identity and the second derivatives of the inverse radius tensor. In [FirstVariation](Orlicz/FirstVariation.lean) we differentiate volume and entropy. The symmetry of the Newton linearization and homogeneity yield the volume derivative. In [Dissipation](Orlicz/Dissipation.lean) we derive (3.3)–(3.5) and the equality condition.
- **Lemma 3.3.** We integrate over spherical caps in [cases (3-a), (3-b) and (3-d)](Orlicz/Caps.lean). For [case (3-c)](Orlicz/Polar.lean) we bound the polar volume product, estimate the measure of an equatorial strip and apply Hölder's inequality. The volume lower bound and width estimate yield a positive lower bound for $h$. For (2.3) we apply the [maximum principle](Orlicz/Barriers.lean) at the extrema of $h$. The [power examples](Orlicz/EvenPowers.lean) include the integral estimates of Remark 2.2.
- **Lemmas 3.4–3.6.** We apply the maximum principle to $\log(\Theta\sigma_n)-A\rho^2/2$ for the [lower bound](Orlicz/RegularityLower.lean) on $\sigma_n$ and to $f\varphi\sigma_n/(1-\varepsilon\rho^2/2)$ for the [upper bound](Orlicz/RegularityUpper.lean). The [estimate](Orlicz/Regularity.lean) for $\log\lVert W\rVert-\alpha\log h$ then yields two-sided bounds for the principal curvatures.
- **Subconvergence.** The monotone functional is bounded above. We choose times tending to infinity along which the dissipation tends to zero. By the support bounds the [unweighted integral](Orlicz/Unweighted.lean) of $(\partial_t h)^2$ tends to zero along the same sequence. [Smooth compactness and stationarity](Orlicz/Convergence.lean) yield the limit. The limit in (2.1) inherits the [initial symmetry](Orlicz/Symmetry.lean).

</details>

<details>
<summary>§4 · Approximation and weak solutions</summary>

For Theorem 2.7 the support of $\mu$ meets every open hemisphere. The integral of $1/\varphi$ from zero to $s$ is finite and tends to infinity as $s\to\infty$. Since $\varphi(s)\to\infty$ as $s\downarrow 0$, we extend $1/\varphi$ continuously by zero. The [extension lemma](Orlicz/MeasureEqualityBase.lean) makes the result independent of the value assigned to $\varphi(0)$.

1. In [ApproxCutoff](Orlicz/ApproxCutoff.lean) and [ApproxEnergy](Orlicz/ApproxEnergy.lean) we regularize the speed near zero as in (4.2)–(4.3) and estimate the difference of the primitives. [Lemma 4.3](Orlicz/ApproxUniform.lean#L32) establishes all three uniform limits on the half-line. The [segment inclusion](Orlicz/ApproxGauge.lean) yields (4.11). We prove the [lower bound for the segment gauges](Orlicz/ApproxSegments.lean) and the [uniform estimates for varying measures](Orlicz/Approx.lean).
2. In [Proposition 4.6](Orlicz/Perturbation.lean#L47) we start (2.1) at the unit sphere. The upper bound for the support and the lower bound for the width are uniform in $\varepsilon$. The lower bound for the support may depend on $\varepsilon$. We use smooth subconvergence for fixed $\varepsilon$ and then [Blaschke selection](Orlicz/Selection.lean) as $\varepsilon\downarrow 0$.
3. We approximate the measure by [discrete measures](Orlicz/ApproxDiscrete.lean) and use [smooth densities](Orlicz/ApproxDensity.lean). For an invariant measure we smooth the original measure and compare with the smoothed discrete measures. This preserves all orthogonal symmetries simultaneously. We also [approximate the continuous speed](Orlicz/ApproxSpeed.lean). Uniform convergence of the reciprocal on bounded intervals and weak continuity of the area measure permit the [passage to the limit](Orlicz/Measures.lean).
4. For [Theorem 2.6](Orlicz/EvenMeasures.lean#L149) we use symmetric segments and the unperturbed even flow. The volume and diameter bounds keep the support away from zero. As observed in Remark 4.8, this removes the need to assume $\varphi(s)\to\infty$ at zero. The [final statements](Orlicz/MeasureEquality.lean) use equalities of Borel measures and express the symmetries as equalities of sets.

</details>

<details>
<summary>§5 · The Christoffel–Minkowski equation</summary>

For $p>k+1$ we assume that $w=f^{1/(p+k-1)}$ satisfies $\bar{\nabla}^2 w+w\bar{g}>0$. In [Assumption 5.1](Orlicz/ChristoffelSpeed.lean) we make explicit the symmetry of a function of the unordered principal radii and express strict monotonicity by positive first partial derivatives.

- **Steps 1–3.** We choose a [small initial sphere](Orlicz/ChristoffelBarriers.lean) on which $fh^{1-p}F^k>1$. Spherical barriers bound $h$ on both sides. By (5.3) and the [maximum principle](Orlicz/ChristoffelQuotient.lean) we bound $fh^{1-p}F^k$ and then $F$.
- **Steps 4–5.** We estimate the largest eigenvalue of $r^{-1}/h$, where $r$ is the radius tensor. The [inverse matrix calculation](Orlicz/ChristoffelInverse.lean) and inverse concavity yield a positive lower bound for the radii. Since $F_*$ vanishes on the boundary of the positive cone, we obtain an [upper bound](Orlicz/ChristoffelBounds.lean) for the largest radius.
- **Steps 6–7.** The [polar equation](Orlicz/ChristoffelDualFlow.lean) is concave in the Hessian. Higher regularity and continuation yield [long-time existence](Orlicz/ChristoffelExistence.lean). The [positive speed and its time integral](Orlicz/ChristoffelMonotone.lean) determine the pointwise limit. Smooth compactness yields smooth convergence and [stationarity](Orlicz/ChristoffelStationary.lean). The [limiting hypersurface](Orlicz/ChristoffelEmbedding.lean) satisfies $fh^{1-p}F^k=1$.

</details>

<details>
<summary>The convergence question</summary>

**Full convergence under a gradient inequality.**

For (2.3) let $\Phi(s)=\int_1^s\frac{1}{\varphi(r)}\thinspace dr$ and $d\mu=d\theta/f$, where $d\theta$ is spherical area. The functional and its gradient with respect to spherical area are

$\displaystyle E(K)=V(K)-\int_{\mathbb{S}^n}\Phi(h_K)\thinspace d\mu, \qquad \nabla E(K)=\sigma_n-\frac{1}{f\varphi(h_K)}.$

On pp. 12–13 the authors establish an [angle estimate](Orlicz/Angle.lean#L105) between $\partial_t h$ and $\nabla E$. [Andrews, §6](https://math.jhu.edu/~js/Math745/andrews.pdf#page=22) also uses a Łojasiewicz inequality obtained from real analyticity. The corresponding argument for conformal flows uses a separate gradient estimate as well. See [Guan, Proposition 11.5](https://www.math.mcgill.ca/guan/zheda0508.pdf).

For the [length estimate](Orlicz/Length.lean#L21) we state the additional hypothesis [`Path.GradientInequality`](Orlicz/Gradient.lean#L49) explicitly. For every stationary hypersurface $L$ with $\gamma=1$ there are $C>0$ and $0<\theta<1$ such that along every smoothly convergent sequence $K_i\to L$, for all sufficiently large $i$ with $E(K_i)\le E(L)$,

$\displaystyle (E(L)-E(K_i))^{1-\theta}\le C\lVert\nabla E(K_i)\rVert_{L^2(\mathbb{S}^n)}.$

In fact, [`Path.full_limit`](Orlicz/Local.lean#L31) uses this inequality only near one stationary subsequential limit $L$. By smooth compactness, the estimate holds along the flow at large times whenever the support is sufficiently close to $h_L$ in the uniform norm. If the flow were to leave this neighborhood after arbitrarily late visits to $L$, we could take a smooth limit at the [first exit times](Orlicz/Exit.lean#L9). The [length estimate up to the exit time](Orlicz/IntervalLength.lean#L15) implies that this limit agrees with $L$ against every continuous test function. This contradicts the [fixed positive distance at the exit times](Orlicz/Trapping.lean#L22). The same estimate on the tail and [smooth compactness](Orlicz/Pairings.lean) yield convergence.

**Why smoothness does not imply the gradient inequality.**

In [`gradient_obstruction`](Orlicz/Flat.lean#L73) we take $f=1$. Let $\chi$ be a smooth cutoff with values in $[0,1]$, equal to one on $[1,2]$ and zero near zero and infinity. Put $D(x)=x^{-2}e^{-1/x}$ for $x>0$ and $D(x)=0$ for $x\le 0$. Define the [speed](Orlicz/FlatSpeed.lean) by

$\displaystyle \frac{1}{\varphi(s)}=\chi(s)\bigl(s^n+D(s-1)\bigr)+(1-\chi(s))s^{n+1}.$

Near both ends of the interval $(0,\infty)$ we have $s^n\varphi(s)=1/s$. Thus the hypotheses of Theorem 2.3 hold and the unit sphere is stationary. Write $B$ for the unit ball and $m$ for the area of $\mathbb{S}^n$. For $0<x\le 1$,

$\displaystyle E(B)-E((1+x)B)=m e^{-1/x},\qquad \lVert\nabla E((1+x)B)\rVert_{L^2}=\sqrt{m}\thinspace x^{-2}e^{-1/x}.$

The gradient inequality would imply $m^{1/2-\theta}x^2e^{\theta/x}\le C$. For every $\theta>0$, the expression $m^{1/2-\theta}x^2e^{\theta/x}$ tends to infinity as $x\downarrow 0$. Thus the gradient inequality fails near the stationary sphere.

**The counterexample to Theorem 2.3.**

In [`theorem_2_3_limit_set`](Orlicz/Counterexample.lean#L74) we write out the support equation and describe all its subsequential limits. On $\mathbb{S}^2$ put $R=1/4$, $H(u)=1+\varepsilon u_2u_3^2$ and $f=1/\det(\nabla^2 H+HI)$. For small $\varepsilon>0$ the radii of curvature of $H$ are positive. Translation leaves the radii unchanged. Write

$\displaystyle H_{x,y}(u)=H(u)+(R+x)(u_1\cos y+u_2\sin y).$

We take $\varphi=1$ on $[1-R,1+R]$ and $\varphi(s)=s^{-3}$ near zero and infinity. Since the range of $H_{0,y}$ is $[1-R,1+R]$, each $H_{0,y}$ is [stationary](Orlicz/CounterCapsEnergy.lean). Thus $s^2\varphi(s)$ tends to $+\infty$ at zero and to $0$ at infinity.

For small $x>0$, $H_{x,y}$ leaves this interval on [two spherical caps](Orlicz/CounterCaps.lean). We choose $1/\varphi$ just beyond the two endpoints by solving a [system of Volterra integral equations](Orlicz/CounterVolSystem.lean). For small $a>0$ put $\eta(x)=e^{-1/x^4}$ and $\gamma(x)=a\sin(\log x)$. We choose the perturbations to prescribe the [leading velocity](Orlicz/CounterVol.lean) $-\eta(x)(1,\gamma'(x))$ along $y=\gamma(x)$. The [bounds on all derivatives](Orlicz/CounterVolRegular.lean) allow us to extend the perturbations smoothly by zero.

We must still account for the deformation of the surface as it moves. We restrict the equation to functions even in $u_3$ and write $h=H_{x,y}+\beta H_{x,y}+w$. Here $w$ is orthogonal to $H_{x,y}$, $u_1$ and $u_2$ with respect to the measure $(f H_{x,y})^{-1}d\omega$. The [solution map](Orlicz/CounterTime.lean) at time $T$ controls the error in the translation variables and the evolution of $\beta$ and $w$. By [shooting](Orlicz/CounterShooting.lean) we choose one initial pair $(y_0,\beta_0)$ with $w_0=0$ such that the parameters at times $kT$ satisfy

$\displaystyle x_k\downarrow 0,\qquad |y_k-a\sin(\log x_k)|\leq \sqrt{\eta(x_k)}.$

Since $\log x_{k+1}-\log x_k\to 0$, the [subsequential limits of the angles](Orlicz/CounterOscillation.lean) fill $[-a,a]$. The [estimates between successive times](Orlicz/CounterTrack.lean) exclude any further pointwise limits. By smooth compactness, every $H_{0,y}$ with $|y|\leq a$ occurs as a smooth subsequential limit. In particular, the two endpoint supports differ by $2R\sin(a)u_2$.

**Details of the Lean proof.** We use explicit local coordinates on the caps. For the linearization with $\varphi=1$, the growing eigenfunction is $H_{x,y}$ itself, with eigenvalue $2$. We prove [weighted decay](Orlicz/CounterDecay.lean) at $\varepsilon=x=y=0$ by spherical harmonics, obtain [contraction](Orlicz/CounterContract.lean) in $C^{2,\alpha}$ by parabolic Schauder estimates and extend the contraction to nearby parameters by continuity. The [two-dimensional Poincaré–Miranda theorem](Orlicz/CounterMiranda.lean) follows from a counting argument on a grid. We identify the solution on each time interval with the [global smooth solution](Orlicz/CounterBridge.lean) by uniqueness and use the smooth compactness already proved for (2.3).

</details>

<details>
<summary>Modules adapted from PaperLib</summary>

Four files adapt estimates from PaperLib under the [Apache License 2.0](LICENSE-PaperLib). Their headers identify the original sources and the changes. See [NormalizedHigherJet](Orlicz/NormalizedHigherJet.lean), [NormalizedHigherOscillation](Orlicz/NormalizedHigherOscillation.lean), [NormalizedHigherHolder](Orlicz/NormalizedHigherHolder.lean) and [NormalizedHigherSchauder](Orlicz/NormalizedHigherSchauder.lean).

</details>

## Formalization Notes

1. **Lemma 3.5, p. 11.** The line following $\bar{\nabla}\chi=0$ contains two typos. At a maximum of $\chi$ we have

   $\displaystyle \bar{\nabla}\log(f\varphi(h)\sigma_n)=\bar{\nabla}\log(1-\varepsilon\rho^2/2).$

   The reciprocal in the printed line reverses the sign, and $\varepsilon^2$ should be $\varepsilon$. On p. 12 the authors already use the correct sign. We follow the same maximum principle argument in Lean. At the maximum of $\chi$ we apply the arithmetic–geometric mean inequality to [bound](Orlicz/RegularityUpper.lean#L85) $\sigma_n$ without first deriving a differential inequality for $\max\chi$.

2. **Theorem 2.3, p. 13.** For every admissible initial hypersurface, the estimates in §3.2 imply that $M_{t_j}$ converges smoothly to a stationary hypersurface along some sequence $t_j\to \infty$. Full convergence of $M_t$ as $t\to \infty$ does not follow from the hypotheses of Theorem 2.3.

   In the [counterexample](Orlicz/Counterexample.lean#L27) for $n=2$, the smooth subsequential limits of one solution form an arc of distinct stationary translates. Every solution from the same initial embedding has the [same support function](Orlicz/CounterUniqueness.lean) at each time. Thus [no such solution converges](Orlicz/Counterexample.lean#L58).

3. **Lemma 4.3, p. 15.** The term $-\phi(\varepsilon)$ should be removed from the right-hand side of (4.6). Otherwise the upper bound can fail at $s=0$. Indeed, by Remark 4.2, $\phi_\varepsilon(0)-\phi(0)=\phi(2\varepsilon)$. Thus (4.6) would imply $\phi(\varepsilon)\leq (2\varepsilon)^{n+1+\varepsilon}$. For $\varphi(s)=s^{-1/2}$ we have $\phi(\varepsilon)=\tfrac{2}{3}\varepsilon^{3/2}$, which violates this inequality for small $\varepsilon$.

   The [calculation on p. 15](Orlicz/ApproxEnergy.lean#L110) is valid for $s\geq 2\varepsilon$. For $0\leq s<2\varepsilon$ we integrate (4.4) from $0$ to $s$. In view of (4.3) and (4.5), we obtain the [corrected estimate](Orlicz/ApproxEnergy.lean#L118)

   $\displaystyle 0\leq \phi_\varepsilon(s)-\phi(s) \leq (2\varepsilon)^{n+1+\varepsilon}+\phi(2\varepsilon), \qquad s\geq 0.$

   Since $\phi(2\varepsilon)\to 0$ as $\varepsilon\downarrow 0$, we have [uniform convergence](Orlicz/ApproxUniform.lean#L32) of $\phi_\varepsilon$ to $\phi$ on $[0,\infty)$. The other two uniform limits in Lemma 4.3 follow from (4.7) and (4.8).

4. **Theorem 2.6, p. 20.** The proof states that for each fixed $i$ the normalized flow $M_{t,i}$ converges smoothly to $M_i$ as $t\to\infty$. Theorem 2.1 only asserts smooth subconvergence, which is all we need. For each $i$ we choose times $t_{i,j}\to\infty$ such that

   $\displaystyle M_{t_{i,j},i}\longrightarrow M_i=\partial K_i \quad\text{smoothly as }j\to\infty.$

   Each [limit body](Orlicz/EvenMeasures.lean#L44) $K_i$ satisfies the stationary equation on p. 20. The diameter and volume estimates yield $0<a\leq h_{K_i}\leq b$ for all large $i$, regardless of which limit we choose.

   On $[a,b]$ the function $s\mapsto s/\varphi(s)$ has a positive minimum and a finite maximum. Since $\mu_{f_i}(\mathbb{S}^n)\to\mu(\mathbb{S}^n)>0$, we obtain [uniform bounds](Orlicz/EvenMeasures.lean#L84) for all sufficiently large $i$,

   $\displaystyle 0<\lambda\leq\int_{\mathbb{S}^n}\frac{h_{K_i}}{\varphi(h_{K_i})}\thinspace d\mu_{f_i}\leq\Lambda.$

   The constants $\lambda$ and $\Lambda$ depend on $a,b,\varphi$ and $\mu(\mathbb{S}^n)$. We can now [pass to a subsequence](Orlicz/Measures.lean#L26) of the bodies $K_i$ as $i\to\infty$ and obtain a solution of (1.1).

5. **Assumption 5.1, p. 21.** A normalization factor is missing in the example. With the convention on p. 21, $\sigma_k(1,\ldots,1)=\binom{n}{k}$. To satisfy $F(1,\ldots,1)=1$, take the [normalized function](Orlicz/ChristoffelElementary.lean#L24) $F=(\sigma_k/\binom{n}{k})^{1/k}$. The statement and proof of Theorem 5.1 are unchanged.

## Build and Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the project root.

```sh
lake exe cache get
env LEAN_NUM_THREADS=1 lake build
lake env lean -j1 Verify.lean
lake env lean --run Replay.lean
```

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean 4.37.0, mathlib and the dependencies, including PaperLib and TauCeti. [Verify.lean](Verify.lean) checks 4,144 declaration entries, including 3,081 theorems in 287 modules. It checks the complete types of 14 principal statements and traces 337 dependencies across 38 proofs. The library uses no `sorry`, `admit` or custom axioms. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Replay.lean](Replay.lean) rechecks 4,129 distinct declarations in the Lean kernel over the external imports. The [verification transcript](VERIFICATION.txt) records 13 repeated entries and two declarations identical to external imports.

<details>
<summary>Inspect the main results in Lean</summary>

```lean
import Orlicz
open Orlicz

#check theorem_2_1_geometric
#check theorem_2_3_geometric_subsequence
#check theorem_2_3_geometric_of_gradient
#check theorem_2_3_counterexample
#check theorem_2_3_full_convergence_false
#check theorem_2_3_limit_set
#check theorem_2_6_even
#check theorem_2_7_general
#check theorem_2_7_group
#check theorem_2_7_symmetric
#check theorem_2_1_power_geometric
#check theorem_2_6_power
#check theorem_2_7_power
#check Christoffel.theorem_5_1
#check Christoffel.theorem_5_1_flow
```

</details>
