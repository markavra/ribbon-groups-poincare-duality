#let ru = false
#let tr(a,b) = if ru {a} else {b}
#let ink = rgb("162d42")
#let sea = rgb("006961")
#let muted = rgb("53677a")
#let sans = "Segoe UI"
#let hm = math.op("Hom")
#let ex = math.op("Ext")
#let df = math.op("def")
#let im = math.op("im")
#let id = math.op("id")
#let title = tr([Ленточные группы и двойственность Пуанкаре],[Ribbon groups and Poincaré duality])
#set document(title: title)
#set text(font: "Constantia", size: 11.8pt, lang: tr("ru","en"), fill: ink)
#set par(leading: 0.63em, justify: true, spacing: 0.88em)
#set page(paper: "a4", margin: (top: 24mm,bottom: 22mm,x: 23mm),
 header: [#set text(font:sans,size:8pt,weight:"semibold",fill:sea)
 #tr[ГЕОМЕТРИЧЕСКАЯ ТОПОЛОГИЯ][GEOMETRIC TOPOLOGY] #h(1fr) #tr[ИССЛЕДОВАТЕЛЬСКАЯ ЗАМЕТКА][RESEARCH NOTE]  /  22.12.2026
 #v(3pt) #line(length:100%,stroke:0.55pt+sea)],
 footer: [#set text(font:sans,size:8.5pt,fill:muted)
 #line(length:100%,stroke:0.4pt+rgb("b6c9cc")) #v(3pt)
 #tr[Черновик для независимой проверки][Draft for independent review] #h(1fr) #context counter(page).display("1 / 1",both:true)])
#let head(num, body) = block(above:0pt,below:13pt)[#set text(font:sans,size:19pt,weight:"bold",tracking:-0.35pt)
#text(fill:sea)[#num] #h(3pt) #body]
#let sub(body) = block(above:14pt,below:8pt)[#text(font:sans,size:12pt,weight:"bold",fill:sea)[#body]]
#let boxth(body) = block(width:100%,fill:rgb("edf5f3"),stroke:(left:2pt+sea),inset:(x:12pt,y:10pt),above:8pt,below:11pt)[#body]
#show link: set text(fill:sea)
#let Z = math.bb("Z")
#let F = math.bb("F")

#head("01")[Ribbon groups and Poincaré duality]
Let $M$ be a closed connected oriented three-manifold, $phi: pi_1 M arrow.r.twohead G$ an epimorphism, and $R=Z[G]$. Write $A$ and $B$ for the first and second integral homology modules of the associated connected $G$-cover. The deck action makes them left $R$-modules. Write $U^* = hm_R(U,R)$ and switch sides by the involution $g mapsto g^(-1)$ when necessary.

#boxth[*Main result.* Suppose $G$ is infinite and admits a finite classifying space $X=B G$ of dimension at most two. The map $f:M arrow X$ inducing $phi$ defines an oriented four-dimensional Poincaré pair if and only if
$ A^* = 0 quad "and" quad ex_R^1 (A,R)=0. $
There is no need to assume $B^*=0$. The example on page 3 has $B^* ≅ R$ and satisfies duality.]

#sub[The question from 2005]
A ribbon group is the group of the exterior of some smooth ribbon disc in the four-ball. The exterior is the complement of an open tubular neighbourhood. It has the homotopy type of a finite two-complex that becomes contractible after a meridional two-cell is attached. By Corollary B of the preprint \[1\], this exterior is aspherical and its group is locally indicable, meaning that every nontrivial finitely generated subgroup surjects onto $Z$.

For zero surgery $M_K$ on a knot and any epimorphism onto a ribbon group we obtain $A^*=B^*=0$. This is the unnumbered conjecture on p. 2137 of \[2\]. The only remaining test for duality is therefore the condition on $ex^1$. The vanishing of the reduced surgery obstruction group in Conjecture 1.8 is outside this argument.

#sub[A second application]
A disc is homotopy ribbon if inclusion from the exterior of its boundary knot into the disc exterior induces a surjection on fundamental groups. If this disc group is also realised by some smooth ribbon disc, we prove that its exterior is aspherical, without assuming that this exterior has a two-dimensional model. Page 4 gives a criterion for systems of discs as well.

The argument on page 2 uses the chain complex of a mapping cylinder pair. It identifies the obstruction group as a cokernel and explains why a nonzero dual in degree two can coexist with duality. Page 5 records the dependence of the applications on \[1\] and the limits of the conclusions.

#sub[What already follows from earlier work]
For $B S(m,n)$ with $abs(m-n)=1$, Whitehead is unnecessary. Example 1.13 of \[3\] supplies a two-dimensional model of Euler characteristic zero and conditions (W), (A5). The disc exterior is bounded by a hypersurface in $S^4$ and has Euler characteristic zero. Hillman’s Theorem 4 \[7\] gives asphericity. Corollary 1.8 of \[3\] gives an $s$-cobordism rel boundary between the exteriors of two such discs with common boundary and identical kernels of the maps from $pi_1 M_K$. This does not imply non-isotopy.

#pagebreak()
#head("02")[Why the first module suffices]
Replace $X$ by the mapping cylinder of $f$, retaining the notation $X$. Use regular coefficients unless specified. Connectedness of the cover of $M$ and contractibility of the universal cover of $X$ give, for the relative complex $C=C_*(X,M;R)$,
$ H_0 C= H_1 C=0, quad H_2 C ≅ A, quad H_3 C ≅ B. $
Cancel degrees zero and one in this free complex. First split the surjection onto $C_0$, then the surjection onto the projective kernel of the first differential. The remaining projective complex $P$ has $P_i=0$ for $i<2$.

#sub[Relative cohomology]
Set $J=im(d_3\: P_3 arrow P_2)$. Since $P_2 \/ J=A$, we have $H^2(X,M;R)=A^*$. Evaluation of cocycles on cycles gives an exact sequence
$ 0 arrow ex_R^1(A,R) arrow H^3(X,M;R) arrow B^*. $
Indeed, a cocycle in the kernel of the last map vanishes on $ker d_3$ and thus factors through $J$. Modulo coboundaries this gives the cokernel of $P_2^* arrow J^*$, which is $ex_R^1(A,R)$ by projectivity of $P_2$. Surjectivity onto $B^*$ is not asserted.

As $H^3(X;R)=0$, the connecting map from $H^2(M;R)$ onto $H^3(X,M;R)$ is surjective. By duality on $M$ its source is $A$ with sides switched. If $A^*=0$, the composite to $B^*$ vanishes, as evaluation at each fixed $b in B$ gives a homomorphism into $R$. Hence $H^3(X,M;R) ≅ ex_R^1(A,R)$. In particular,
$ 0 arrow H^2(G;R) arrow^(f^*) H^2(M;R) arrow ex_R^1(A,R) arrow 0. $

#sub[Checking duality]
Necessity follows from pair duality since $H_2(X;R)=H_1(X;R)=0$. Conversely, if both groups in the criterion vanish, relative cohomology is concentrated in degree four. This follows in degrees zero and one from cancellation, and above four by dimension.

With ordinary coefficients $partial:H_4(X,M;Z) arrow H_3(M;Z)$ is an isomorphism. Take the preimage of $[M]$. Cap product with this class in degree four is an isomorphism by compatibility with duality on $M$, since $H^3(M;R) arrow H^4(X,M;R)$ and $H_0(M;R) arrow H_0(X;R)$ are isomorphisms. This proves duality over $R$. The cap map between bounded finite projective complexes is then a chain equivalence, giving duality for all local coefficients.

#sub[Application to links]
Suppose $M$ is zero surgery on an $m$-component link with vanishing pairwise linking numbers. Its surgery matrix gives $H_1(M;Z)=Z^m$. If the group in the main result is locally indicable with $H_1(G;Z)=Z^m$ and $H_2(G;Z)=0$, then for any epimorphism $phi$ duality is equivalent to the single condition $ex_R^1(A,R)=0$. Indeed a surjection between free abelian groups of equal finite rank is an isomorphism, so the argument on the next page applies.

#pagebreak()
#head("03")[Knots and links]
Suppose $G$ is nontrivial, finitely presented and locally indicable, $H_2(G;Z)=0$, and $phi$ induces an isomorphism on integral $H_1$. Then $A^*=0$. Indeed, $A$ is the abelianisation of $N=ker phi$ with the conjugation action. The kernel is finitely normally generated, since we can present $G$ on the images of a finite generating list of $pi_1 M$ with finitely many relators. Thus $A$ is finitely generated over $R$. The five-term sequence
$ H_2(G;Z) arrow A_G arrow H_1(M;Z) arrow H_1(G;Z) arrow 0 $
gives $A_G=0$. For the augmentation ideal $I$ we have $A=I A$, so a column of generators $a$ satisfies $a=T a$ with entries of $T$ in $I$. For any $u:A arrow R$, the column $u(a)$ lies in the kernel of $1-T$. On a free right module this matrix augments to the identity, so it is injective by \[4, 5\].

#sub[An exact formula in degree two]
By duality $B$ is $H^1(M;R)$ with sides switched. This is $H^1(G;R)$ since the cohomology five-term sequence has $H^1(N;R)^G=A^*=0$. Write the Grushko decomposition $G=G_1 ast dots.c ast G_k ast F_r$, where $F_r$ is free and the $G_i$ are noncyclic freely indecomposable factors. They are one-ended by Stallings’ theorem \[6\], as $G$ is torsion-free.
$ B^* ≅ cases(0 & "if " k=0, R^(k+r-1) & "if " k>=1). $
On each $G_i$ a crossed homomorphism to $R$ is principal with unique parameter. Indeed $H^1(G_i;Z[G_i])=0$ by the ends criterion, $R$ is free over $Z[G_i]$, and $G_i$ is finitely generated and infinite. The values on free generators are arbitrary. Thus $H^1(G;R)$ is the cokernel of
$ R arrow R^(k+r), quad u mapsto (u,dots.c,u,(x_1-1)u,dots.c,(x_r-1)u). $
If $k>=1$, the first coordinate splits this map. If $k=0$, the dual map is injective since it is the boundary on chains of the Cayley tree of the free group.

#sub[An example separating the two conditions]
Take the ribbon disc in \[2, p. 2136\] with noncyclic group $H= B S(1,2)$ and add a trivial disc in a separate ball. The exterior is a boundary connected sum homotopy equivalent to $B H or S^1$. Its boundary is zero surgery on the split link. Boundary inclusion surjects on $pi_1$ by the ribbon handle structure and induces an isomorphism on $H_1$ by meridians. The group $H$ is noncyclic, locally indicable and abelianises to $Z$. It has one end since a nontrivial free splitting would give first Betti number at least two. The free product $G=H ast Z$ is locally indicable by the Kurosh subgroup theorem and has $H_2(G;Z)=0$ by the model $B H or S^1$. Thus $k=r=1$ and $B^* ≅ R$, although the pair satisfies duality as a manifold with boundary.

#pagebreak()
#head("04")[Asphericity over the integers]
#boxth[*Criterion for disc exteriors.* Let $W$ be a compact connected oriented topological four-manifold with nonempty connected boundary. Suppose $pi_1(partial W) arrow G=pi_1 W$ is onto, $G$ is locally indicable, $H_2(W;Z)=0$ and $H_1(W;Z)$ is free abelian. Then $W$ is aspherical.]

*Step 1. Shortening the chains.* The preimage of the boundary in the universal cover is connected and the cover is simply connected. Thus the relative chain complex over $R$ has zero homology in degrees zero and one. The splitting on page 2 persists after tensoring with any module. Poincaré–Lefschetz duality gives $H^q(W;U)=0$ for $q>=3$ and every local system $U$.

Now let $C$ be the absolute singular chain complex of the universal cover. For $q>=3$ the projection $p_q:C_q arrow Q_q=C_q \/ im d_(q+1)$ is a cocycle, so $p_q=s_q d_q$. The induced map $Q_q arrow C_(q-1)$ has a left inverse. This kills homology in degrees at least three and makes $P=C_2 \/ im d_3$ projective.

*Step 2. Splitting after augmentation.* Let $d:P arrow C_1$ be induced by the second boundary. Coinvariants preserve cokernels, so $ker d_G=H_2(W;Z)=0$. The cokernel of $d_G$ is an extension of the ordinary zero-boundaries by $H_1(W;Z)$. Both are free abelian, the former as a subgroup of a free abelian group. The extension splits, the cokernel is free and $d_G$ admits an additive left inverse.

*Step 3. Lifting.* Lift this inverse to $r:C_1 arrow P$ by projectivity of $C_1$. Then $(1-r d) P subset.eq I P$. For $x in ker d$, choose a split embedding of $P$ into a free module. On the finite support of the image of $x$, the operator $1-r d$, extended via the retraction and compressed by projection, fixes this vector. All matrix entries lie in $I$. The involution switches sides. The matrix lemma on page 3 gives $x=0$. The simply connected acyclic cover is contractible by Hurewicz and Whitehead, using the CW homotopy type of manifolds.

#sub[Application to systems of discs]
For $m$ disjoint properly embedded locally flat discs in $D^4$ the exterior has the homology of a wedge of $m$ circles by Alexander duality. If the group of the exterior of the link in the boundary surjects onto $G$, so does the boundary group. No comparison modulo a prime is needed for this application.

#pagebreak()
#head("05")[Consequences and limitations]
#sub[1. Zero surgery on a knot]
By \[1\] a ribbon group has a finite model for $B G$ of dimension at most two with the homology of a circle. An epimorphism from $pi_1 M_K$ induces an isomorphism on $H_1$ since both abelianisations are $Z$. Each nontrivial factor on page 3 contributes at least one to the first Betti number. Thus $k+r=1$ and $A^*=B^*=0$. We also have $H_3(G;Z)=0$ and $H^j(G;R)=0$ for $j>2$.

In the sequence on page 2 the group $ex^1$ is the *cokernel* of $f^*$, whereas p. 2141 of \[2\] prints it on the left as a kernel. The criterion in Lemma 3.3 survives. For the Poincaré pair condition it suffices that $ex^1=0$. This does not prove $tilde(L)_4^h(R)=0$.

#sub[2. Discs and deficiency]
Consider $m>=1$ discs satisfying the surjectivity condition on page 4. The deficiency $df(G)$ is the maximum number of generators minus relators over finite presentations. Using \[1\], we have
$ df(G)=m quad <==> quad W " has the homotopy type of a finite two-complex." $
Indeed $df(G)<=m$ by abelianisation. At equality, attach $m$ two-cells along meridians to a presentation complex realising this deficiency. They normally generate since filling restores the ball. The resulting simply connected two-complex has Euler characteristic one and is therefore contractible. By \[1\] the original complex is aspherical and $G$ locally indicable. By page 4 the exterior is aspherical as well, so the two models of $B G$ are homotopy equivalent. Conversely, collapsing a maximal tree in a finite two-complex with $chi=1-m$ gives a presentation of deficiency $m$.

For one homotopy ribbon disc with ribbon group this gives $cal(D)_G^a(K)=cal(D)_G(K)$ as in Remark 1.11 of \[3\]. This also follows from \[7, Theorem 4\] and \[1\], since $chi(W)=chi(G)=0$ and the cohomological dimension is at most two. Whether each homotopy ribbon disc has ribbon group, Question 1.7 of \[2\], is left open here.

#let refsTitle = [References and status]
#let status = [AI-assisted draft. Lean checks the algebraic steps. The topological applications remain unformalised. No priority claim is made.]
#sub(refsTitle)
#block[
#set text(size:9.7pt)
#set par(leading:0.4em,spacing:0.55em,justify:false)
\[1\] L. Bartholdi, V. Ionin, A. Kuzminskiy, R. Mikhailov. #link("https://arxiv.org/abs/2612.22493")[On the Whitehead asphericity conjecture]. arXiv:2612.22493v1 (2026), Corollary B.

\[2\] S. Friedl, P. Teichner. #link("https://math.berkeley.edu/~teichner/Papers/topslice.pdf")[New topologically slice knots]. Geom. Topol. *9* (2005), 2129–2158.

\[3\] A. Conway. #link("https://arxiv.org/abs/2201.04465")[Homotopy ribbon discs with a fixed group]. Algebr. Geom. Topol. *24* (2024), 4575–4587.

\[4\] J. Howie, H.-R. Schneebeli. #link("https://geodesic.mathdoc.fr/item/MM2_1983__44_154960/")[Homological and topological properties of locally indicable groups]. Manuscripta Math. *44* (1983), 71–94.

\[5\] S. M. Gersten. #link("https://doi.org/10.1016/0022-4049(83)90081-6")[Conservative groups, indicability, and a conjecture of Howie]. J. Pure Appl. Algebra *29* (1983), 59–74, Theorem 4.1.

\[6\] J. R. Stallings. _Group Theory and Three-Dimensional Manifolds_. Yale University Press, 1971.

\[7\] J. A. Hillman. #link("https://arxiv.org/pdf/1502.04385#page=7")[Complements of connected hypersurfaces in $S^4$]. Theorem 4, p. 7 (2015).

#text(fill:muted)[#status]
]
