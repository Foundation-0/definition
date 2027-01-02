# Executive Verdict -- All Four Pillars Certified

| Pillar | Verdict | What survives |
|---|---|---|
| 1 · Two-operation (NOR, ;) relation algebra | Repaired | All finite separations, including the size-free Boolean product at row 37, and all 15 Paulus spectra. Cubic cost is per round. Full \(\mathrm{FO}^5\) equivalence fails. |
| 2 · Integral quaternion arithmetic | Repaired | Both cubic factors give the same number field. All ten strict bounds hold. The original level-53 search misclassifies three candidate neighbors. Independent integral arithmetic recovers the matrices, which give quotient factors. An explicit graph construction supplies the missing multigraph theorem. |
| 3 · Mordell-Weil rank lower bounds | Certified lower bounds | Eight ranks are at least two. All 24 witnesses are good. The genus-character vector vanishes. The positive third lift for \(37b1^{(-59)}\) is \(-2P_1\). |
| 4 · Confluent Jordan-Hankel determinants | Repaired | The all-multiplicity determinant holds, including zero nodes with the stated convention. The global window fails even on a connected source example. The full circulant classification replaces it. |

**Do not ship the original unrestricted claims.** The strongest counterexample within a published test is the global barbell at \(q=9,r=4\). Its tested eigenvalue is \(2\) but a different eigenvalue lies strictly between \(-10\) and \(-6\). The CFI separation has a direct witness in \(C_{37}\cap(C_{37};C_{37})\), empty on the untwisted adjacent pair and nonempty on the twisted one. This test uses no counts. Forgetting the edge label entirely changes the answer. The verifier exhibits an isomorphism of the resulting abstract tables.

The [standalone verifier](./verify_nor_cubic_rank2_confluent_certified.py) checks the finite claims and the explicit counterexamples. Universal assertions are proved below. It imports only the standard library, reads no results or graph files and calls no original routines. The inputs retained from the claims are mathematical specifications, witness coordinates, check values and the ranking convention needed to interpret “37”. Separately, I reran isolated copies of the original programs and compared the regenerated JSON to each workspace. All three matched. The original PASS flags therefore reproduce, including where a test is insufficient. The last section records the exact hashes and modes.

**Conventions.** Root labels are ordered. A table is interpreted with its generator names and Boolean supports. Graphs are connected for the Ramanujan verdict, with both trivial signs removed for bipartite graphs. I distinguish a direct proof, a finite enumeration, and an invocation of a named theorem. “Rank” in the eight certificates means Mordell-Weil rank over \(\mathbb Q\). No BSD implication or exact rank two is assumed.

## Pillar 1. What the two operations actually detect

**Verdict.** The finite separations survive removal of all cardinalities. The first changed row is 37 in the stated zero-based convention. Its decisive entry is a Boolean product of the row's own atom with itself. The general identification with full five-variable logic fails.

### Closure, complexity and the role of equality

Let \(U=V^2\) for a finite nonempty domain. NOR generates complement, union, hence every Boolean operation including the constants. Partition \(U\) by the truth vectors of the named relations. Given cells \(C_a\) and coloring \(c\), refine by
\[
 \left(c(x,y),\ \{(c(x,z),c(z,y)):z\in V\}\right).
\]
The bit for \((a,b)\) says exactly that \((x,y)\in C_a;C_b\). Initially each cell is an intersection of generators and their complements. Inductively each new cell intersects an old cell with products or their complements, so is a term. At stability every product is a union of cells. Distribution over unions in both slots proves that **all** unions form precisely the generated algebra. The stable cells are its atoms. An independent literal closure check enumerates the actual relations for every simple graph through three vertices, bare and with one root, checking every atom and the exact algebra cardinality.

A strict round increases the number of cells, so there are at most \(n^2-m_0\) strict rounds from \(m_0\) initial cells. **Cubic time is per round** on a word RAM. Emit the \(n^3\) records \((x,y,a,b)\), radix-sort by coordinates bounded by \(n^2\), deduplicate, then group the resulting strings prefixed by old color. A trie takes linear total length by partitioning the strings at each node via direct-address next-symbol buckets, resetting only touched entries. Use separate symbols for \(a,b\) and handle the end of a string at its node. To obtain lexicographic order, radix-sort trie edges by parent and symbol and traverse in order, visiting terminals first. This costs \(O(n^3)\) time and space per round, giving a coarse \(O(n^5)\) total bound after initialization. Neither the original Python comparison sorts nor this verifier's sets and sorts establish worst-case cubic execution time.

Transpose fixes every symmetric generator, commutes with NOR and sends \(S;T\) to \(T^\top;S^\top\). Reversing the factors recursively gives a transpose term for **every** term and permutes the atoms. For \(K_2\), \(\Delta_0;A=\{(0,1)\}\) is asymmetric and its converse is \(A;\Delta_0\). The symmetry hypothesis matters. On two points the asymmetric generator \(\{0\}\times V\) generates only row unions, missing its transpose. These examples are minimal since all one-point relations are symmetric.

The identity \(I\) needs separate attention. With symmetric \(A\), the term
\[
 D=\neg\big((A;\neg A)\cup(\neg A;A)\big)
\]
compares open neighborhoods for equality. Thus \(D=I\) on graphs with distinct rows, including all the targets. In the strongly regular examples distinct vertices have fewer common neighbors than the degree. The 40-vertex case is checked structurally below. In general an unnamed pair of twins can prevent recovery of \(I\). The edgeless graph on two points generates only \(\varnothing,U\) when bare. Its complement \(K_2\) generates two atoms. This also refutes unrestricted complement invariance at minimum order. Whenever both graphs recover \(I\), \(\bar A=\operatorname{NOR}(A,I)\) and the inverse formula give equality of the underlying algebras at the same roots. The names assigned to the edge relations can still distinguish them.

### Finite checks on 16 and 25 vertices

The compact \(\mathrm{CFI}_t(K_d)\) has one gadget per base vertex \(i\), whose states are even bit vectors on the other \(d-1\) vertices. Different gadgets \(i,j\) are adjacent exactly when their facing bits XOR to \(t_{ij}\), where only \(t_{01}=t\) can be nonzero. There are no within-gadget edges. On 16 vertices an exact isomorphism search identifies twist 0 with the row/column graph of a \(4\times4\) grid and twist 1 with the Cayley graph on \((\mathbb Z/4)^2\) generated by \(\pm(1,0),\pm(0,1),\pm(1,1)\). These are **the same two isomorphism classes** as Rook and Shrikhande. Their bare tables agree with three atoms. Every root gives respectively 15 and 31. Two distinct roots give the respective sets \(\{50,55\}\) and \(\{76,136\}\). Translations justify holding the first grid point fixed. As a negative control on the untwisted graph, using both directions between two different states of gadget 0 as an extra relation gives 31 atoms instead of the 15 for a singleton diagonal. A zero extra relation leaves the bare three.

For Paulus, the verifier constructs Paley via the norm \(a^2-2b^2\) from \(\mathbb F_{25}\) and membership in \(\{1,4\}\). Indeed a nonzero element is square iff its norm is square, by cyclicity or by raising to the twelfth power. It searches for a Latin square with a two-by-two subsquare, impossible in the cyclic table since it would give a nonzero element killed by 2. It also covers the edges of \(K_{13}\) by triangles via exact search until it finds two different counts of four blocks with empty symmetric difference. From the block disjointness graphs, and the Latin graph augmented by an isolated vertex, it isolates each vertex \(r\) by switching, using \(A_{ij}\oplus A_{ir}\oplus A_{rj}\) on remaining pairs. The verifier checks symmetry, diagonal, degrees and every common-neighbor count directly.

Eight different sorted lists of numbers of four-cliques incident to each vertex give eight representatives. Each complement has the same list as its mate. A full isomorphism search within each pair proves that only Paley is self-complementary. At each step, backtracking fixes a vertex, tries every image with the same adjacency to matched vertices, and rejects unequal sizes of corresponding residual classes. Every isomorphism survives these tests and each completed bijection preserves all pairs. This gives the lower bound 15 without assuming equal fingerprints imply isomorphism. The original skip on a repeated fingerprint cannot by itself prove completeness. A separate exhaustive search below proves the upper bound.

All bare counts are three. In the following distributions the superscripts count roots, with exponent 1 omitted.

| One-root distribution | Number of graphs |
|---|---:|
| \(33^{25}\) | 1 |
| \(15,122^{24}\) | 2 |
| \(122^2,219^2,325^9,625^{12}\) | 2 |
| \(15,625^{24}\) | 2 |
| \(15^5,325^4,625^{16}\) | 2 |
| \(117,325^{12},625^{12}\) | 2 |
| \(15^2,325^5,625^{18}\) | 2 |
| \(15^7,625^{18}\) | 2 |

Thus 12 graphs reach 625 for **some** vertex. None does so for every vertex. Paley has automorphism group order 600, one orbit and two-root maximum 325 by enumeration at one first point. The noncyclic Latin graph and its complement each have group order 72, orbit sizes \(1,12,12\) and two-root maximum 625 by an attaining pair and the trivial upper bound. For each of the six pairs reaching 625, a common rigid root gives different edge-labelled tables for the two complements. With singleton pair atoms the diagonal atoms are individual vertices and products identify both endpoints of each arc. Thus a table isomorphism preserving the edge name would induce a graph isomorphism. These statements concern the two-operation algebra. Having every ordered pair as an atom forces trivial pointwise root stabilizer, without needing the converse.

### Independent exhaustion proving the upper bound 15

The following finite proof uses no classification file or external graph data. It provides a second check on the 15 explicit constructions, consistent with [Brouwer's account of the Rozenfeld census](https://aeb.win.tue.nl/drg/graphs/Paulus.html).

Fix a vertex. Order the remaining vertices as its neighbors, then its nonneighbors. The adjacency matrix and parameter identity are
\[
 A=\begin{pmatrix}0&\mathbf1^t&0\\ \mathbf1&L&X\\0&X^t&J-I-Y\end{pmatrix},
 \qquad A^2=6I-A+6J.
\]
Here each nontrivial block is \(12\times12\), \(J\) denotes all ones of the required size, \(L,Y\) are simple 5-regular graphs, and \(X\) is binary with row and column sums six. These degrees follow by taking common neighbors with the fixed vertex, then subtracting from degree 12. Block multiplication gives
\[
 XX^t=G(L),\qquad X^tX=G(Y),\qquad LX=XY,\qquad G(T)=6I-T-T^2+5J.
\]
Indeed the middle diagonal block includes \(J\) from the fixed vertex, and \((J-I-Y)^2+(J-I-Y)=J+Y+Y^2\). The cross block uses \(XJ=6J\).

**Local enumeration.** Every eigenvalue \(s\) of \(L\) on \(\mathbf1^\perp\) satisfies \((2-s)(3+s)\ge0\) by \(G(L)\succeq0\). Their sum is \(-5\) and sum of squares is \(60-25=35\). Summing
\[
 s^3\le -\tfrac43 s^2+\tfrac{35}9 s+\tfrac{50}9,
 \qquad \text{gap}=(2-s)(s+5/3)^2,
\]
over the eleven eigenvalues and adding \(5^3\) gives \(\operatorname{tr}(L^3)\le120\). Equality requires all eleven to lie in \(\{2,-5/3\}\), impossible by the sum and the rational-root theorem for the monic integral characteristic polynomial. The trace is twice the sum of triangle incidences at vertices. Some vertex therefore lies in at most four triangles.

Choose a vertex of minimum triangle incidence \(k\) in \(L\). Order it first, then its five neighbors, then its six nonneighbors. The verifier tries every graph \(H\) on those five neighbors with \(k\le4\) edges modulo the 120 permutations. It fills the next \(5\times6\) rectangle with row sums \(4-\deg_H(i)\). Within each class of so far identical columns it suffices to put ones first in each new row, by relabeling the six nonneighbors. Reduce further by keeping a lexicographically minimal sorted multiset of columns under automorphisms of \(H\). Every orbit has such a representative. The final six-vertex graph has prescribed degrees five minus the column sums. Recursively choosing every possible first neighborhood and decrementing its neighbors' residual degrees exhausts those graphs.

Reject smaller triangle incidences and failures of positive semidefiniteness of \(G(L)\). For the latter, a negative pivot fails and a zero pivot requires the whole remaining row zero by the two-by-two principal minors. At a positive pivot \(v\), replace trailing entries by \((v a_{ij}-a_{ti}a_{tj})/p\), with \(p\) the previous positive pivot, initially one. This is a positive scaling of the Schur complement. Entries are exact integers because they are bordered minors of the original matrix. Indeed, after eliminating the positive pivot set \(S\), each remaining entry is \(\det G[S,S]\) times the corresponding Schur entry by block determinant expansion. The next pivot equals the enlarged principal determinant, giving the stated recurrence. Skipping a zero row leaves \(S\) unchanged. Exactly 697 survivors reduce to **158 local graphs** by explicit isomorphism tests. Sorted common-neighbor profiles only narrow the possible matches.

**Binary factors.** For each local graph choose rows of \(X\) from all \(\binom{12}6=924\) masks. After choosing row \(i\), intersect every unassigned row's domain with the masks having dot product \(G(L)_{ij}\) against that row. Within equal prefixes of columns put ones first as before. Any choice of the next row is safe because an extension can always permute columns inside these classes while fixing all assigned rows. The implementation chooses the smallest currently admissible domain. Crucially, it does not permanently filter other domains by the current column ordering, which may relax after a split. At completion the dot products force column sums six even if not imposed. Their sum is 72 and the sum of their squares is \(\mathbf1^tG(L)\mathbf1=432\), giving variance zero. There are **21,582 factors** before further isomorphism reduction.

**Completions.** For each column of \(Y\), try all \(\binom{12}5=792\) masks avoiding its diagonal point. Intersect with the twelve dot-product conditions \((XY)_{ij}=(LX)_{ij}\). Fill columns in order, enforcing symmetry against previous columns and checking the corresponding off-diagonal entries of \(X^tX=G(Y)\). Its diagonal is automatic. This yields **344 completions**, all checked again on the full 25 vertices. Exact isomorphism search reduces them to **15 classes**. Only an explicit isomorphism discards a completed graph. All symmetry reductions preserve existence in each isomorphism class, so these counts prove the required upper bound as well as matching the independent lower bound.

### Why three-dimensional WL misses the 40-vertex pair

For \(d=4,5\) a bijective game with \(d-1\) pebble pairs has the following invariant. Map each occupied gadget to itself by translating its states by an even vector \(b_i\). Require \(b_i(j)\oplus b_j(i)=t_{ij}\) between occupied gadgets. This gives a partial isomorphism even for repeated placements. After lifting a pebble at most \(d-2\) gadgets remain occupied. In each other gadget the bits toward occupied gadgets are prescribed and at least one free bit remains to ensure even parity. Choose these translations simultaneously, giving a bijection before the next vertex is specified. Only one new gadget can be occupied, so the invariant holds again in either direction. The verifier exhausts all legal retained offsets. This proves blindness of counting logic with \(d-1\) variables by induction on formulas, since the bijection matches all choices for the next variable. Equivalently, the usual joint-replacement \((d-2)\)-WL agrees. Directly, for a matched \((d-2)\)-tuple, the spare pebble gives a single bijection preserving all replacement tuples simultaneously at each refinement depth. Placing the initial tuple successively also matches the tuple histograms. In particular this proves 3-WL blindness at \(d=5\).

Holding the first point fixed loses no cases. Any permutation of base vertices sends the twist to a system differing by an even total number of flips. To realize prescribed edge discrepancies \(e_{ij}\), choose endpoint bits with XOR \(e_{ij}\) and even sum at each vertex. Prescribe the entire even translation at one vertex arbitrarily and use the edge equations to fix the opposite ends. Choose the other edge ends initially to satisfy XOR. The total vertex parity defect is zero. Toggling both ends of edges along paths joining pairs of defective vertices in the remaining connected complete graph fixes all defects. This proves vertex transitivity including for twist 1.

### Atom 37 and an order-free witness

The canonical convention starts with nonedges other than the marked diagonals, edges, then the two marked diagonals in order. Rank the refinement signatures above lexicographically with the support set written in sorted order. Skipping the profile of an old singleton cannot change any rank, since the old color is the primary key. A rooted isomorphism transports each truth vector, then bijects the choices of intermediate vertex, so by induction it preserves every rank, including at stability. This proves invariance under **every** relabeling with the ordered marks transported. The verifier additionally checks every pair color and table after 32 reproducible pseudorandom shuffles of twist 1. The source's single affine permutation of twist 0 was only a smoke test.

For a stable atom \(C_c\) record its generator bits and the support \(T_c=\{(a,b):C_c\subseteq C_a;C_b\}\). Every representative yields this same set. The comparison omits atom sizes and the extra diagonal flags used in the original. The latter are legitimate on these targets because \(I\) is definable. Sizes are extraneous. Both auxiliary fields also agree across the adjacent comparison.

Both bare tables agree at 5 atoms and both one-root tables agree at 43. Among all 39 choices of distinct second root, **both** give \(43^1,132^6,232^{32}\). The 16 adjacent choices in each yield one table for that twist. The untwisted adjacent table matches zero of 39 on twist 1. Exactly 32 of its 232 output rows differ from the twisted adjacent table. The first is zero-based 37, for which \((37,37)\notin T_{37}\) at twist 0 and \((37,37)\in T_{37}\) at twist 1.

Here is an intrinsic proof of the product witness. For two adjacent roots \(p,q\) and any symmetric relation \(X\), set
\[
 L_X=(X;\Delta_p;U)\cap(X;\Delta_q;U),\qquad
 R_X=X\cap L_X\cap L_X^\top .
\]
Thus \(R_X\cap(R_X;R_X)\ne\varnothing\) asks for a triangle among common \(X\)-neighbors when \(X\) is irreflexive. In different gadgets two states have six common neighbors, two in each of three other gadgets. In one gadget they have four per equal coordinate, hence 16, 8 or 0. This proves distinct rows and gives the opposite-state matching \(O=\neg(A;A)\). Consequently \(B=O;A\) is precisely cross-gadget nonadjacency. Evaluating just these terms in the tables gives \(R_B=C_{37}\) and \(R_A=C_{215}\) on **both** sides.

Each proposed triangle must use the three remaining gadgets. For \(A\), all ten base edges require the original facing-bit equations. For \(B\), the fixed edge remains adjacent and the other **nine** equations reverse. Summing over edges modulo two, even vertex parities require total prescribed XOR zero. This is also sufficient with both adjacent roots prescribed. Fix their bits, propagate the other ends, and correct remaining parity defects along paths in the residual triangle as above. Thus \(R_A\) has a triangle exactly for twist 0 and \(R_B\) exactly for twist 1. The former is just existence of a five-clique through the roots. This proves separation independently of cell numbering, cardinalities, or a presumed common identification of abstract atoms. Only the number *37* depends on sorting.

**What happens if we forget adjacency?** As an invariant of graphs with named input relations the separation is genuine. As an assertion about *abstract* multiplication up to arbitrary atom bijection after forgetting \(A\), it would be false, even on this very pair. Here is an explicit isomorphism. In twist 1 the within-gadget equivalence is \(D_0=\neg(A\cup B)\). Remove the two marked gadgets using \(D_0;\Delta_p;U\) and \(D_0;\Delta_q;U\) to obtain the cylinder of the remaining three. Switch \(A\) to \(B\) on pairs in that cylinder and its transpose, i.e. when both endpoints are in the remaining three gadgets. The resulting \(A'\) is a term. It toggles precisely three base equations, giving even twist parity. The prescribed adjacent marks are unchanged. The parity construction above, correcting on the remaining triangle, identifies \((A',p,q)\) with the untwisted adjacent pair. For \(A'\) the same opposite-state and within-gadget definitions still work, so switching again recovers \(A\). Thus the two algebras on this domain have identical sets of relations. A bijection of the 232 atoms intertwines **every** multiplication support and the root labels, while moving the edge label. The verifier checks this bijection explicitly. The edge-labelled witness is therefore essential to the interpretation of the canonical order.

### Logical boundary and explicit traps

Each binary term translates to a formula with two free places and one reusable bound variable, plus the fixed names. Composition existentially quantifies the middle place, reusing the third symbol locally in each subterm. Marked diagonals say both places equal the named point. Tests of nonemptiness and existential choice of \(k\) roots therefore use at most \(k+3\) variable symbols. A size-free table records all term tests. Conversely its comparison on two finite structures can be performed by term tests, since equality of all emptiness tests identifies the term quotients via symmetric differences, hence all atoms, products and generator names.

With \(I\) available this is exactly the binary fragment of three-variable logic with **fixed constants**, including its sentences. To see surjectivity, unary conditions can be represented by cylinders, sentences by \(U\) or \(\varnothing\), repeated arguments by intersecting with \(I\) and projecting, and constants by restricting an argument with a marked diagonal and projecting. Projection uses composition with \(U\). For an existential subformula \(\exists z\,\psi(x,y,z)\), write its matrix as a Boolean combination of atoms and maximal proper quantified pieces, each using at most two free symbols. By induction these are binary relations with unused places padded. Put the combination in disjunctive normal form and orient factors by transpose. Each conjunction groups as \(P(x,y)\land Q(x,z)\land R(z,y)\), allowing \(U\) for missing factors. Elimination gives \(P\cap(Q;R)\), proving the claim. Negation handles universal quantification.

Three pitfalls prevent extrapolation.

* Without \(I\), two named distinct vertices in the edgeless graphs of orders 3 and 4 give the same tables. All unnamed vertices form one indistinguishable block, and the three nonempty blocks generate exactly unions of block rectangles. Equality sees four distinct vertices. This is minimal for this phenomenon with two distinct names, since at order 2 all vertices are named. Already the bare edgeless orders 1 and 2 give the analogous minimal example.
* Even adding \(I\), the **set** of tables obtained by choosing two roots falls short of unrestricted \(\mathrm{FO}^5\). Take \(K_6\sqcup2K_4\) and \(2K_5\sqcup K_4\), both of order 14. For two constants in the same component, match equality of the marks and match component size 4 versus size at least 5. For different components, choose any two different ones. Pair remaining components arbitrarily. After removing the named vertices, corresponding component sizes agree or are both at least three. Three moving variables can always be matched by a componentwise partial bijection, proving identical fixed-name theories in both directions. The code tests every pair type, repetitions included. Yet five variables express that **two distinct nonadjacent vertices each belong to a five-clique**. For each local clause reuse the other vertex's symbol and the other three variables. Only the second graph satisfies it. These graphs even have distinct adjacency rows.
* Retaining atom sizes or counting root choices introduces counting. Complete graphs of orders 5 and 6 agree in five-variable logic by matching equality patterns. Their two-root Boolean tables agree, but their sizes and root histograms differ.

For the disjoint-clique construction just used, 14 is the least common order when all cliques have size at least four and the separating test asks for two components of size at least five. A large component must occur on both sides because both marks can be placed there, leaving at least three other vertices in that component. A four-clique must occur on the side with two large components too. Otherwise every component there is large, so every component on the other side would also be large by the same two-mark test. Having at least two components is already detected by nonadjacent marks. Thus at least \(5+5+4\) vertices are needed under these restrictions.

The exact threshold on this CFI pair follows from the lower game bound and the five-clique sentence. It supplies no universal equivalence between fixed-root algebras and freely reusable five-variable logic.

## Pillar 2. The two prime levels and the common cubic field

### A direct lattice construction

Write \(i^2=-a,\ j^2=-p,\ ij=-ji=k\), with \(a=3\) at 41 and 53, \(a=2\) at 37 and \(a=1\) at 43. Use coordinates in \(1,i,j,k\). The norm is \(x^2+ay^2+pz^2+apw^2\). Positivity gives ramification at infinity. At \(p\), \(-a\) is a nonsquare in each case. Vanishing of the norm of a primitive local integral vector would first force \(p\mid x,y\), then \(p\mid z,w\) by division by \(p\), impossible.

Start with the diagonal order. Its trace-pairing determinant for \(\operatorname{trd}(x\bar y)\) is \((4ap)^2\). Enumerate prime-index enlargements by adjoining a row combination divided by \(l=2\) or \(3\). Normalize the first nonzero residue of that combination to 1, so replacing that pivot row enlarges by index \(l\). Check all sixteen products after every step. An index \(s=4a\) enlargement gives the following row bases, with **every** row divided by \(s\).

| \(p\) | \(s\) | Numerators of four rows | Norms of class representatives in output order |
|---|---:|---|---|
| 41 | 12 | \((6,6,6,6),(0,2,6,4),(0,0,12,0),(0,0,0,12)\) | \(2,1,2,3\) |
| 53 | 12 | same numerators, with \(j^2=-53\) | \(2,1,2,2,3\) |
| 37 | 8 | \((4,0,4,4),(0,2,4,2),(0,0,8,0),(0,0,0,8)\) | \(1,2,2\) |
| 43 | 4 | \((2,2,2,2),(0,2,0,2),(0,0,4,0),(0,0,0,4)\) | \(1,2,3,3\) |

Each order \(\mathcal O\) contains 1 and has trace determinant \(p^2\), hence reduced discriminant \(p\). By the discriminant criterion for quaternion orders, every finite ramified prime divides the reduced discriminant, and equality with the product of those primes characterizes maximality. This proves both the algebra identification and maximality. The other right orders are constructed as \(\{x:I_i x\subseteq I_i\}\), explicit systems of lattice congruences described below. They too are maximal by local principality. The underlying standard results are in [Voight, *Quaternion algebras*, chapters 15, 17, 25 and 41](https://jvoight.github.io/quat-book.pdf).

As a local check at \(p=41\), reduction modulo 13 acts on the left ideal generated by a nonzero isotropic residue. The code finds two independent vectors in that ideal, expresses the four actions on their span, checks all products and finds four linearly independent matrices. Transposing the row-coordinate actions gives an isomorphism to \(M_2(\mathbb F_{13})\). At 41 the basis change is invertible modulo 41 and the diagonal trace form has rank two. The radical spanned by \(j,k\) squares to zero and the quotient is \(\mathbb F_{41}[i]\), a field. These two local cases cannot be interchanged.

### Exhausting ideal classes and counting subideals

The source uses lattice reduction and theta series. This calculation works directly inside the diagonal norm form. Enumerate two-planes of \(\mathcal O/l\mathcal O\) by all reduced echelon bases. Retain precisely the planes invariant under the four left actions. Pull back to obtain integral left ideals of index \(l^2\), norm \(l\), containing \(l\mathcal O\). The code verifies \(l+1\) planes at each prime used. Only \(l=2,3\) are needed here. Include \(\mathcal O\) itself. For such ideals write \(n_i=\sqrt{[\mathcal O:I_i]}\).

A subideal of \(I_i\) of class \(j\) has form \(I_j x\). Right multiplication scales four-volume by \(\operatorname{nrd}(x)^2\), since it scales the norm by \(\operatorname{nrd}(x)\). Index \(m^2\) is equivalent to \(\operatorname{nrd}(x)=m n_i/n_j\). Because \(n_j\in I_j\), necessarily \(z=n_jx\in\mathcal O\). Thus compute
\[
 T_{ij}(m)=\#\{z\in\mathcal O:\operatorname{nrd}(z)=m n_i n_j,\quad
                     I_jz\subseteq n_j I_i\}.
\]
For each residue coset of \(\mathcal O\) modulo the original order, bound the \(k,j,i\) coordinates successively by the remaining norm budget, then test the scalar square with both signs. No box cutoff is conjectural. Test all four generator images by the inverse basis. In particular for \(i=j\), these same congruences describe the entire right order in \(\frac1{n_i}\mathcal O\). With \(m=1\) nonempty means equivalence, since inclusion of equal volumes is equality. The diagonal counts \(u_j=T_{jj}(1)\) are precisely the right unit counts. For general \(m\), two multipliers give equal ideals iff they differ by left multiplication by such a unit. The action is free. In the row convention
\[
 B(m)_{ij}=T_{ij}(m)/u_j.
\]
This explains the **column** divisor. Testing pairwise inequivalence and the Eichler mass formula \(\sum_i1/u_i=(p-1)/24\) proves completeness, since any missed class has positive mass. This normalization counts both central units. One cannot substitute the number of distinct right-order isomorphism types for the class number.

| \(p\) | \(h\) | \(u_i\) | Mass | Permutation of \(B(p)\), zero-based |
|---|---:|---|---:|---|
| 41 | 4 | \(6,2,2,2\) | \(5/3\) | identity |
| 53 | 5 | \(6,2,2,2,2\) | \(13/6\) | \((2\ 3)\) |
| 37 | 3 | \(2,2,2\) | \(3/2\) | \((1\ 2)\) |
| 43 | 4 | \(4,2,2,2\) | \(7/4\) | \((2\ 3)\) |

The verifier prints every computed Brandt matrix. It checks divisibility, symmetry of the undivided counts, row sums \(l+1\) away from \(p\) and 1 at \(p\), involutivity at \(p\), and all pairwise commutators. The weight matrix at 41 and 53 is \(W=\mathrm{diag}(6/u_i)\), so \(WB=B^{\mathsf T}W\). At 53 the transposition gives \(B(53)=I-2\Pi_-\), where \(v=e_2-e_3,\ \Pi_-=vv^{\mathsf T}/2\). It is also the \(W\)-orthogonal projector since those weights coincide. In the source ordering the same transposition is \((1\ 2)\). The permutation from the verifier ordering to the source ordering can be taken as \(0,3,1,2,4\) on successive indices.

### Noninvertible denominators in the level-53 neighbor search

The second call at level 53 to `split_ideals_of_order` uses \(l=5\) on a right order with rows
\[
 (15,21,3,15),\ (15,25,0,10),\ (0,30,15,45),\ (0,50,0,50)
 \quad\text{all divided by }30.
\]
Its first vector \(v=(5,7,1,5)/10\) has trace 1 and norm 42, a unit at 5. The original reduction applies \(b^{l-2}\) to a denominator \(b\) even when \(l\mid b\). It sends \(v\) to \(3+3k\), whose norm is zero mod 5. Since \(k^2\equiv1\), the square of this image is \(3+3k\), while the computed image of \(v^2=v-42\) is \(1+3k\). **One basis vector already disproves multiplicativity.** This is an ambient-coordinate defect. The maximal order itself still splits at 5.

I traced the second call and checked the defect independently by the action on the integral order basis. For the faulty reduction the first coefficient tuples for the six distinct kernel lines are \(0100,0140,1000,1140,1230,1320\). In that order the actual indices of \(5\mathcal O'+\mathcal O'\alpha\) in \(\mathcal O'\) are \(25,25,1,1,25,1\). They follow from \(5^{4-\rho}\) for right-multiplication rank \(\rho\bmod5\), tested by minors. Three proposed neighbors are the entire order. The traversal can stop once it reaches mass before using all these candidates. Its emitted class data survive the independent check. Its putative complete splitting step does not. Our construction instead enumerates invariant planes in integral order coordinates, including when an ambient denominator is noninvertible. The original level-41 split at \(5,7,11\) on its initial order has denominators prime to those primes.

### From the Brandt module to the Jacobians

Use the classical definite Jacquet-Langlands correspondence for a maximal order and weight two, with trivial character. Functions orthogonal to constants for the reciprocal-unit weights correspond Hecke-equivariantly to the new space at squarefree discriminant \(p\). At the ramified prime, the uniformizer permutation has eigenvalue \(a_p=-w_p\) on each eigenline, where \(w_p\) is the classical Atkin-Lehner eigenvalue. This is the sign convention of [Martin and Wiebe, sections 1.2 and 2](https://arxiv.org/pdf/2001.03242). In particular the sign is reversed when passing to \(W_p\). Equivalently the weight-two trace to level 1 gives \(f+U_p(f|W_p)=0\), since level 1 has no weight-two cusp forms. There are no oldforms here. The two cusp spaces have dimensions 3 and 4. At 41 the whole cusp space has \(w_{41}=-1\). Hence the invariant differentials have dimension zero and \(g(X_0^+(41))=0\). Under the [Deuring and Brandt correspondence](https://jvoight.github.io/quat-book.pdf) the norm-\(p\) neighbor is Frobenius, since a supersingular elliptic curve has a unique subgroup scheme of order \(p\), the Frobenius kernel. Thus all four supersingular \(j\)'s are rational over \(\mathbb F_{41}\). This establishes the genus-zero and supersingular statements associated with Ogg's prime 41.

At 53 the line spanned by \(v\) has \(a_{53}=-1\). The remaining three cusp dimensions have \(a_{53}=1\). Restrict to the latter space, or all cusp dimensions at 41, by setting the swapped coordinates equal and using \(x_0=-3\sum_{i>0}x_i\). The verifier checks the intertwining identity on the resulting three-column basis for every matrix. As shown next, the restricted \(T_2\) is irreducible of degree three. Thus the negative line is the only rational cusp eigenline at 53. The minimal curve \(y^2+xy+y=x^3-x^2\) has discriminant \(-53\) and \(c_4=-15\), hence conductor 53 by multiplicative reduction. By modularity it accounts for this line. Counting affine solutions gives \(a_2,a_3,a_5,a_7,a_{11}= -1,-3,0,-4,0\), and the nodal count gives \(a_{53}=-1\). The checked sum \(\sum_{l\le31}a_l/(l+1-a_l)=-307981/264180\) over primes gives no proof of rank. The base rank one is [tabulated for 53a1](https://www.lmfdb.org/EllipticCurve/Q/53a1/) and is not needed for any twist proof.

Weight-two cusp forms identify with differentials of \(J_0(p)\). Rational Hecke idempotents cut out the corresponding abelian factors up to isogeny, by clearing denominators and taking images. The degree-three orbit therefore gives an abelian **threefold**, correcting “surface” in the original level-53 title. The common field alone makes no claim of an isogeny between levels.

### A simultaneous field certificate, with a uniqueness proof

Let \(K=\mathbb Q[\theta]\), \(f(\theta)=0\) for \(f=X^3-4X+2\). On the three-dimensional subspaces put \(\theta=T_3\) at 41. At 53 put \(\beta=T_2\). The maps on generators are
\[
  \beta=\theta^2+\theta-3,\qquad \theta=\beta^2+\beta-2,\qquad
  g(\beta)=0,\quad g=X^3+X^2-3X-1.
\]
Indeed \((\theta^2+\theta-3)^2=5-\theta^2\) modulo \(f\), giving the inverse identity, and multiplying once more gives \(g(\beta)=0\). Both cubics are irreducible, by Eisenstein at 2 for \(f\) and the rational-root test for \(g\). The substitution therefore gives inverse field isomorphisms. It identifies roots in a common copy of \(K\), up to the choice of embedding in \(\mathbb R\).

Here are all polynomial and matrix checks. In each row \(P=X^3+aX^2+bX+c\) and \(T_l=A+B\theta+C\theta^2\) on the indicated cubic subspace. Index is \([\mathcal O_K:\mathbb Z[T_l]]\). The last column concerns the squared-root polynomial below.

| \(p\) | \(l\) | \((a,b,c)\) | \((A,B,C)\) | Index | \(\operatorname{disc} P\) | \(R(4l)\) |
|---:|---:|---|---|---:|---:|---:|
|41|2|\((1,-5,-1)\)|\((-3,0,1)\)|2|592|23|
|41|3|\((0,-4,2)\)|\((0,1,0)\)|1|148|764|
|41|5|\((2,-4,-4)\)|\((2,0,-1)\)|2|592|3824|
|41|7|\((-6,8,-2)\)|\((2,-1,0)\)|1|148|7388|
|41|11|\((-2,-20,50)\)|\((6,-3,-2)\)|5|3700|23900|
|53|2|\((1,-3,-1)\)|\((-3,1,1)\)|1|148|151|
|53|3|\((-3,-1,1)\)|\((1,-1,0)\)|1|148|227|
|53|5|\((2,-4,-4)\)|\((2,0,-1)\)|2|592|3824|
|53|7|\((-4,0,4)\)|\((4,0,-1)\)|2|592|10288|
|53|11|\((4,-4,-20)\)|\((-4,2,1)\)|2|592|46064|

The verifier computes the characteristic coefficients from trace, trace of the square and determinant, recovers the three coordinates by the trace pairing and checks each entire matrix equality. All the cubics lack integer roots. Every Hecke operator, including those beyond the table, commutes with this irreducible \(\theta\). On a three-dimensional rational space any nonzero vector is cyclic for \(\theta\), since the minimal polynomial is an irreducible cubic. A commuting map is determined by its value on this vector and therefore belongs to \(\mathbb Q[\theta]\). Conversely the Hecke algebra contains \(\theta\). This proves the full eigenvalue-field assertion. It does not imply that every individual Hecke coefficient generates the field, as \(a_p=1\) already illustrates.

The polynomial discriminant of \(f\) is \(256-108=148=2^2\cdot37\). Only 2 could divide the index. Over \(\mathbb Q_2\) the Eisenstein root has valuation \(1/3\) with \(v(2)=1\). For \(a+b\theta+c\theta^2\), the valuations of its nonzero terms have different fractional parts. Integrality thus forces \(a,b,c\in\mathbb Z_2\), giving index one. The table indices follow by determinants of the coordinates of \(1,T_l,T_l^2\). All three roots are real by the positive discriminant, and the nonsquare discriminant excludes \(A_3\) from the two transitive possibilities for the Galois group. **The normal closure** has group \(S_3\). The cubic extension itself is nonnormal with trivial automorphism group.

For uniqueness, let a totally real cubic field have discriminant \(D\le148\) and nonsquare. In its three real embeddings, project the integer lattice orthogonally off \((1,1,1)\). Since 1 is primitive and the lattice has covolume \(\sqrt D\), the projected lattice has area \(\sqrt{D/3}\). Its shortest nonzero vector has squared length at most \(2\sqrt D/3\). Indeed complete the shortest vector to a basis and reduce the parallel component of the other vector to at most half the shortest length. The perpendicular height is at least \(\sqrt3/2\) times the shortest length. Lift the shortest vector, translate by an integer and adjust sign for trace \(t=0\) or 1. The lift \(\alpha\) generates by prime degree. Now
\[
 T=\operatorname{Tr}(\alpha^2)\le 2\sqrt{148}/3+1/3<9,\qquad
 |N(\alpha)|\le (T/3)^{3/2}<5 .
\]
The first quantity is integral. Write the polynomial \(X^3-tX^2+bX+c\). Then \(b=(t^2-T)/2\in[-4,0]\), \(|c|\le4\). This leaves at most 90 triples. Retain \(t^2-2b\le8\), no integer root, and positive nonsquare polynomial discriminant \(d\) such that some \(j^2\mid d\) gives \(d/j^2\le148\). Direct enumeration, using \(d=t^2 b^2-4b^3+4t^3c-27c^2-18tbc\), leaves only \(X^3-4X\pm2\) and \(X^3-X^2-3X+1\). Sign changes and the map for \(\beta\) identify them all. Thus \(K\) is the unique field of discriminant 148 and the smallest-discriminant totally real non-Galois cubic. The cyclic example \(X^3-3X+1\) has square discriminant 81.

The old square-class test could not establish the identification. For instance \(X^3-70X+210\) is Eisenstein at 2 and has discriminant \(148\cdot35^2\). At 3 it splits completely, whereas \(f\) is irreducible modulo 3. Neither discriminant is divisible by 3, so the fields are distinct. Even just checking divisibility by 148, as in the original level-53 check, is weaker.

### Strict Sturm bounds and moment checks

For \(P\) in the table use
\[
 R(Y)=Y(Y+b)^2-(aY+c)^2=\prod_{P(\alpha)=0}(Y-\alpha^2).
\]
For each \(P\) use endpoints \(\pm(1+\max(|a|,|b|,|c|))\), and for \(R\) use 0 and \(4l\). In each of the twenty tests the sequence \(h,h',-\operatorname{rem}(h,h'),\ldots\) terminates in a nonzero constant, and the difference in sign variations ignoring zeros is three. The endpoints are separately tested to be nonroots, including \(R(0)=-c^2\). This matters because a routine counting \((a,b]\) will include a root at \(b\). All 30 cubic eigenvalues satisfy \(0<\alpha^2<4l\). The rational 53 line satisfies \(a_l^2<4l\) and may have \(a_l=0\). These finite tests certify the listed primes. A claim about every unramified prime would require a theorem such as the weight-two Ramanujan-Petersson bound.

For each level independently take the equally weighted 15 points \(y=\alpha^2/l\). Define \(b_j=\operatorname{avg} y^{j+1}(4-y)\). Its moment matrix is a sum of rank-one Vandermonde outer products with strictly positive weights. The five monic polynomials \(l^{-3}R(lX)\) are irreducible since \(\mathbb Q(\alpha^2)=\mathbb Q(\alpha)\) by odd degree. They are pairwise distinct within a level by substitution in the table. Hence all 15 points are distinct, giving positivity through size 15 and zero at size 16. The verifier tests sizes 1 through 5 directly by rational traces. The false cubic \(X^3+X^2-9X-1\) has three real roots but only two squared roots in \((0,8)\). At \(l=2\) it gives \(b_0=-43/12\).

### Ihara-Bass. What the determinant certifies and an actual multigraph theorem

For \(v=1+lu^2\) the determinant at each of the ten entries is
\[
 \det(vI-uB(l))=(1-u)(1-lu)\,[v-a_l u]^{[p=53]}
     \big(v^3+au v^2+bu^2 v+cu^3\big).
\]
Here the optional factor is present only at 53. The last factor is \(u^3P(v/u)\), interpreted polynomially. Its coefficients in ascending order are
\((1,a,3l+b,2la+c,l(3l+b),l^2a,l^3)\), giving **scaled** reciprocity, not ordinary palindromicity. The verifier compares both sides at \(2h+1\) distinct integers, which suffices by degree. The wrong sign \(1-lu^2\) gives determinant \(-16\) at \(u=1\) for \((p,l)=(41,2)\), where the correct one vanishes. The same wrong-sign test at \((53,2)\) would miss the error because \(a_2=-1=1-l\). Each nonconstant quadratic factor \(1-\alpha u+lu^2\) for a cuspidal eigenvalue has conjugate roots of product \(1/l\), hence modulus \(1/\sqrt l\).

**The obstruction.** Already at the first tested prime, both \(B(2)_{01}=3\) and \(B(2)_{10}=1\) in our ordering. An undirected multigraph has symmetric adjacency, including with parallel edges and loops. A relabeling cannot change asymmetry. Even the symmetric conjugate here has off-diagonal entry \(\sqrt3\), which is not an edge multiplicity. Thus the displayed determinant by itself is a quotient or Hecke polynomial. There is no ordinary undirected multigraph with that adjacency. Its determinant alone also omits the usual edge-count prefactor.

**A repaired graph theorem.** For these ten matrices construct a connected, loopless, bipartite \((l+1)\)-regular multigraph on **20 vertices at 41 or 26 at 53**. Make a symmetric integer array \(L\) by using cells of sizes \(1,3,\ldots,3\). Use \(B_{00}\) at the singleton and constant entries \(B_{j0}=B_{0j}/3\) between it and triple \(j\). For every triple-to-triple block, including a diagonal block, write \(B_{ij}=3k+t\), \(0\le t\le2\), and use
\[
 kJ_3+\begin{cases}0&t=0,\\I_3&t=1,\\J_3-I_3&t=2.\end{cases}
\]
Let \(L\) be the biadjacency, so actual adjacency is \(\left(\begin{smallmatrix}0&L\\L&0\end{smallmatrix}\right)\). Row sums are \(l+1\). The invariant subspace of cell constants in \(L\) has quotient \(B\). Each of two orthogonal directions in the zero-sum plane of a triple gives another invariant copy of the symmetric \((h-1)\)-matrix \(R_0\), whose entries are \(0,1,-1\) according to \(t=0,1,2\). This exhausts the space. The leading principal minors of \(4lI-R_0^2\) are as follows.

| \(l\) | 41 | 53 |
|---:|---|---|
|2|7, 42, 239|6, 29, 112, 28|
|3|9, 80, 764|8, 87, 936, 9168|
|5|18, 302, 5699|16, 252, 3680, 56080|
|7|25, 646, 16124|24, 591, 14418, 341604|
|11|43, 1806, 75767|42, 1721, 70136, 2764432|

By Sylvester's criterion every extra mode is strictly inside the bound. The bipartite adjacency takes both signs of the spectrum of \(L\), hence only one positive eigenvalue \(l+1\) counting multiplicity. Regularity now implies connectivity. Its nontrivial eigenvalues all satisfy the strict bound. The choice of graph here is explicit, and the result makes no assertion about arbitrary graphs with the same quotient.

For completeness, give each edge two distinct darts, with reversal permutation \(J_e\). Let \(S,T\) be the vertex-by-dart tail and head incidence matrices. The nonbacktracking operator is \(H=T^{\mathsf T}S-J_e\). The logarithm of \(\det(I-uH)^{-1}\) is \(\sum_{k\ge1}\operatorname{tr}(H^k)u^k/k\). Grouping cycles by primitive period gives the Ihara Euler product with oriented cycles modulo rotation. Since \(J_e^2=I,\ ST^{\mathsf T}=A,\ SJ_e T^{\mathsf T}=(l+1)I\), factor out \(I+uJ_e\) and apply \(\det(I-XY)=\det(I-YX)\). For \(m\) edges and \(n\) vertices,
\[
 \det(I-uH)=(1-u^2)^{m-n}\det(I-uA+lu^2I).
\]
This proves the [Ihara-Bass identity](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSTTCS.2017.46) in the required conventions, allowing parallel edges. After removing this prefactor and the factors of the trivial eigenvalues \(\pm(l+1)\), every pole lies on the required circle. The same proof applies to the connected regular graphs in Pillar 4.

## Pillar 3. Periods and Mordell-Weil certificates

### An independent census and precise weighting

For \(D<0\) fundamental, write \(t=D\bmod2,\ c=(t^2-D)/4\). Count all \(x\in\mathcal O_R(I_i)\) of reduced trace \(t\) and norm \(c\), with raw counts \(E_i\). They are the images of \(\omega=(t+\sqrt D)/2\) under embeddings of the maximal quadratic order. These are automatically optimal. The verifier uses the same direct norm shell and right-action congruences as in Pillar 2, now imposing the scalar coordinate. It enumerates fundamental discriminants by testing squarefreeness of \(D\equiv1\bmod4\) or of \(D/4\equiv2,3\bmod4\) when \(4\mid D\). For the class number it enumerates primitive reduced forms \(b^2-4ac=D,\ |b|\le a\le c\), with \(b\ge0\) on either boundary, up to \(a\le\sqrt{|D|/3}\). The standard reduction theorem for positive definite binary forms counts each proper class once.

Under conjugation by right units the stabilizer has order \(w_D=|\mathcal O_D^\times|\) since the centralizer is the quadratic field. Thus the number of embedding classes above \(i\) is \(w_D E_i/u_i\), with \(w_{-3}=6,\ w_{-4}=4\) and otherwise 2. The check at every inert \(D\) is
\[
 \sum_i E_i/u_i=2h(D)/w_D .
\]
At every split \(D\) tested all counts vanish, as a split algebra cannot embed in the local division algebra. Such zeros must be excluded.

Here is why the raw vector can be used for the trivial character. On pairs consisting of a left ideal and an embedding into its right order, modulo right scaling with simultaneous conjugation, the quadratic class group acts by \(I\mapsto I\,\iota(\mathfrak a)\). Principal multiplication gives equivalent pairs. If a class fixes a pair then the comparing multiplier centralizes the field, hence is in the field. Locally the ideal \(I\) is principal over the maximal order and the quadratic ideal is principal in the local quadratic order. Cancelling and intersecting the resulting equality with the embedded field gives \(\mathfrak a=\alpha\mathcal O_D\) at every prime for that same field multiplier \(\alpha\). Thus the action is free. At \(p\), inert in the quadratic field and ramified in the quaternion algebra, identify the right order locally with a fixed maximal order using a local generator of \(I\). Reduction modulo its radical gives one of two maps of \(\mathbb F_{p^2}\) into itself. Changing the generator conjugates by a unit, trivial on this commutative residue field. Quadratic ideal multiplication preserves this orientation since a local generator from the field commutes with it. Conjugating \(\omega\) to \(t-\omega\) reverses orientation while leaving \(I\) unchanged. With \(2h(D)\) classes there are exactly two orbits, each with the same distribution of underlying ideal classes. The trivial-character period of a function \(F\) on either orbit is consequently \((w_D/2)\sum_i F(i)E_i/u_i\). This explains both the weight and the factor two.

* At 37 all \(u_i=2\). The eigenvector at 37 with eigenvalue \(+1\) orthogonal to constants is \((2,-1,-1)\) in the new ordering. Its \(T_2\) eigenvalue is 0, while the negative line has eigenvalue \(-2\). The curve with Cremona label [37b1, LMFDB 37.b2](https://www.lmfdb.org/EllipticCurve/Q/37b1/) has conductor 37 by \(\Delta=37^3,\ c_4=1120\not\equiv0\pmod{37}\), \(a_2=0,\ a_{37}=1\) by direct counts. Modularity identifies the line. Among 33 inert fundamental \(D\) with \(0<|D|<200\), the vanishing list is exactly \(-23,-31,-59,-87,-116,-199\). The test is \(3E_0=2h(D)\), so \(3\mid h(D)\) is necessary. The other 27 periods are nonzero. In the standard trivial-character Waldspurger product formula, a nonzero example also forces the base central value nonzero. At inert primes coprime to \(D\) the local condition at primes common to the level and \(D\) is vacuous. Thus the trivial-period zeros here correspond to twist central-value zeros under the [toric period theorem, section 6.2 and Proposition 6.8](https://arxiv.org/pdf/2001.03242). None of the rank proofs depends on this interpretation.
* At 53 and 43 the counts on the two swapped indices agree for each tested \(D\). The vector is in the positive space, and it has zero projection on the positive cusp space iff it is constant. The latter space is a single rational Hecke orbit in each case. For 43 the residual quadratic at 2 has discriminant 8, as verified by traces after removing the two rational lines. Rationality of \(E\) implies that vanishing on one conjugate would force vanishing on every conjugate. All 31 inert cases at **each** level give nonconstant vectors. This corrects the original C05 comment “30/30” at 43. At 53 the sole case \(h=13\) is \(-191\), giving \(E=(6,4,6,6,8)\), or \((6,6,6,4,8)\) in the source order.

### The action at discriminant \(-235\)

The reduced forms are \((1,1,59),(5,5,13)\). The prime \(\mathfrak p_5=(5,\omega-3)\) is ramified since \(X^2-X+59\) has double root 3 modulo 5. It is nonprincipal, since
\[
 N(a+b\omega)=(a+b/2)^2+235b^2/4
\]
cannot equal 5 for integers \(a,b\). It therefore generates the class group of order two. The nontrivial genus character for \(D=5(-47)\) is negative there. The nonprincipal form represents 13, prime to \(D\), and \((13/5)=-1\).

There are exactly four raw embeddings, all at \(I_1=\mathcal O\) in our order, index 3 in the source. The right units there are only \(\pm1\), so all four are distinct embedding classes. For each row \(x\) the table gives \(z\) with \(I_1\mathfrak p_5=5\mathcal O+\mathcal O(x-3)=\mathcal O z\). Both tuples are in ambient coordinates, **divided by 12**.

| Row | \(12x\) | \(12z\) | Row of \(z x z^{-1}\) |
|---:|---|---|---:|
|0|\((6,-8,-12,2)\)|\((6,-4,0,-2)\)|1|
|1|\((6,-8,12,2)\)|\((6,4,0,2)\)|0|
|2|\((6,8,-12,-2)\)|\((6,4,0,2)\)|3|
|3|\((6,8,12,-2)\)|\((6,-4,0,-2)\)|2|

These equalities can also be checked by direct multiplication. Each \(z\) has norm 5 and both \(5\bar z/5\) and \((x-3)\bar z/5\) belong to the displayed order, proving inclusion. Right multiplication by \(x-3\) on the order modulo 5 has rank two, so both sides have index 25. Transport back to \(\mathcal O\) conjugates the embedding by \(z\) as indicated. The independent verifier computes the ranks by minors, tries **all** class targets via norm shells and checks the transported embeddings. This proves the two transpositions \((0\ 1)(2\ 3)\) **above a single fixed class**. For each orbit the character-weighted sum of basis vectors is \(e_1-e_1=0\), hence \(e_{-235,\chi}=0\) for either orientation. The unsigned raw vector has one entry 4. Equality of underlying targets alone would omit the nonprincipality and character checks.

The same transport at 53 swaps the two moving Brandt classes for \((D,l)=(-20,2),(-35,5),(-88,11)\), and at 43 for \((-15,5),(-24,3),(-35,5),(-40,5)\). By contrast \(\mathfrak p_5=(\sqrt{-5})\) for \(-20\) fixes each embedding class. This is a useful control against inferring a swap from ramification alone. The factorization \(-235=(-47)5\) contains no \(-59\). A zero genus period alone would not identify which factor of a product vanished or prove either Mordell-Weil rank. Both 53 twists are certified directly below.

### Eight independent rank certificates

**All 24 specified reduction witnesses pass.** The argument proves rank at least two for each twist. It supplies no upper bound, regulator or saturation result. No analytic rank prediction is needed.

#### Equations, discriminants and minimality

I use the Cremona labels in [Cremona's curve table](https://raw.githubusercontent.com/JohnCremona/ecdata/master/allcurves/allcurves.00000-09999), rows 37 b 1 and 53 a 1. For the usual integral long Weierstrass coefficients \(a_1,a_2,a_3,a_4,a_6\) write
\[
 b_2=a_1^2+4a_2,\quad b_4=a_1a_3+2a_4,\quad b_6=a_3^2+4a_6,\quad
 b_8=(b_2b_6-b_4^2)/4,\qquad
 \Delta=-b_2^2 b_8-8b_4^3-27b_6^2+9b_2b_4b_6.
\]
The two lists are \((0,1,1,-23,-50)\) and \((1,-1,1,0,0)\). They give \((b_2,b_4,b_6,\Delta)=(4,-46,-199,37^3),(-3,1,1,-53)\). All discriminant valuations are below 12, so both are minimal by the twelfth-power change of discriminant.

Put \(d=D\) except \(D=-116\), where \(d=-29\). The curve used for each certificate is \(Y^2=f_d(X)\), where
\[
 f_d(X)=X^3+b_2dX^2+8b_4d^2X+16b_6d^3.
\]
The change \(U=4x,\ V=4(2y+a_1x+a_3)\) gives \(V^2=f_1(U)\). Thus \((X,Y)=(dU,d\sqrt d\,V)\) is an invertible isomorphism over \(\mathbb Q(\sqrt d)\) and conjugation changes it by negation. This proves the twist exactly. Trace agreement alone could never identify the precise model, as even isogenous models have equal good-prime traces. The models for \(d\) and \(4d\) are rationally isomorphic via \((X,Y)\mapsto(4X,8Y)\). Direct substitution gives
\[
 \Delta_{\rm work}=16\operatorname{disc}(f_d)=2^{12}d^6\Delta.
\]
In particular **every** odd prime away from \(d\Delta\) is good on the very equation used. At the odd primes dividing \(d\Delta\), valuations in this list are \(6,3\) or \(1\), already minimal. For \(d\equiv1\bmod4\) the integral long model
\[
 \left(a_1,\ (b_2d-a_1^2)/4,\ a_3,\ (b_4d^2-a_1a_3)/2,\ (b_6d^3-a_3^2)/4\right)
\]
has working equation \(Y^2=f_d(X)\) after the above completion and scaling, and discriminant \(d^6\Delta\). So 2 is good there, despite the singular working equation mod 2.

For the exceptional \(d=-29\), 2 really is bad. Here \(v_2(\Delta_{\rm work})=12\). To lower it a Weierstrass substitution would have to use scale of valuation 1, hence after absorbing a unit, \(X=4x+r,\ Y=8y+4sx+t\). Integrality forces \(s\in\mathbb Z_2,\ t=4T\in4\mathbb Z_2\) from the coefficients of \(xy,y\), and \(3r+4d-s^2\in4\mathbb Z_2\) from \(x^2\), giving \(r\in\mathbb Z_2\). The coefficient of \(x\) requires \(3r^2+8dr-368d^2-2st\in16\mathbb Z_2\), so \(r\) is even, hence \(s\) even and \(4\mid r\). The constant term then requires \(f_d(r)-16T^2\equiv0\bmod64\), or \(T^2\equiv-199d^3\equiv3\bmod4\), impossible. The working equation is minimal here. For all eight cases the minimal discriminant is \(D^6\Delta\).

#### Reduction and the torsion step

At a prime where the integral equation has unit discriminant the smooth projective cubic gives a group homomorphism \(E(\mathbb Q)\to E(\mathbb F_p)\). Concretely take primitive projective coordinates to reduce. The chord or tangent line through a triple summing to zero has primitive integral coefficients over \(\mathbb Z_p\). The restriction of the cubic to this line is a primitive binary cubic since the smooth special fibre contains no line. Its three linear factors therefore reduce with multiplicities, preserving the zero sum even when points coalesce. Thus \(2Q\) always reduces to \(2\bar Q\). Non-membership of \(\bar P\) in \(2E(\mathbb F_p)\) suffices without **any** injectivity assumption. The implication even holds at good 2 on a smooth model.

For the stronger torsion claim, use the standard formal group at the origin of a smooth Weierstrass curve. The kernel has local parameter \(z=-x/y\in p\mathbb Z_p\) and law \(z+w+c zw+\text{terms of degree at least three}\) with integral coefficients, by smoothness and the identity laws. By induction \([m]z=mz+c\binom m2 z^2+O(z^3)\). For nonzero \(z\) the valuation is unchanged for \(p\nmid m\). For \(m=p\) odd, the quadratic coefficient is divisible by \(p\), and terms of degree at least three have valuation strictly above \(1+v_p(z)\). So the valuation rises by exactly one. The kernel is torsion-free and the rational torsion order divides every listed order. Alternatively, prime-to-\(p\) injectivity alone suffices here. For each prime \(\ell\) occurring as a reduction characteristic, some listed order at a **different** prime is prime to \(\ell\), as checked independently. Every other \(\ell\) is excluded by the gcd. At good 2 full torsion injection can fail. For \(y^2+xy=x^3+4x^2+x\), discriminant \(225\), the point \((-1/4,1/8)\) has order two and reduces to \(O\).

The following table uses \(X=4du,\ Y=+\sqrt{f_d(X)}\) for each of the two points. Each rational square is checked by integer square root. The order lists begin at \(p=5\) and use consecutive primes \(5,7,11,13,17,19\), stopping at the indicated length. Every list has gcd 1. Orders are calculated as \(p+1+\sum_{t\bmod p}(\frac{f_d(t)}p)\). Changing variables by \(t=dU\) proves the quadratic character relation for traces, checked again against the completed base equation at all admissible primes from 5 to 23.

|Curve| \(D\) | \(u_1\) | \(u_2\) | Orders | Bad primes of the curve |
|---|---:|---:|---:|---|---|
|37b1|−23|−4|38/25|6,7|23,37|
|37b1|−31|−2|−63/16|6,9,15,10|31,37|
|37b1|−59|5|−1033/289|6,9,15,10|37,59|
|37b1|−87|−8/3|−1594/783|6,9,9,18,12,22|3,29,37|
|37b1|−116|83/16|355/116|6,7|2,29,37|
|37b1|−199|0|−14190/9751|6,9,15,18,24,22|37,199|
|53a1|−47|−2|−149/4|6,12,12,11|47,53|
|53a1|−59|−19|−17/4|6,12,12,11|53,59|

#### Explicit local certificates and descent

For a root \(e\) of \(f=f_d\bmod p\), translate \(t=e+v\). Then \(f(t)=v(v^2+(3e+b_2d)v+f'(e))\). The tangent formula gives, for any finite double with preimage \(Q=(t,y)\),
\[
 x(2Q)-e=\frac{((t-e)^2-f'(e))^2}{4f(t)}.
\]
Indeed the slope is \(f'(t)/(2y)\), and \(x(2Q)=f'(t)^2/(4f(t))-b_2d-2t\). The preimage has \(y\ne0\), as otherwise the double would be \(O\). Consequently for \(x=x(2Q)\), either \(x-e\ne0\) is a square or \(x=e\) and \(f'(e)\) is a square. In the table each tuple is \((p,x,e,s)\) with \(s=x-e\bmod p\) when nonzero, otherwise \(s=f'(e)\bmod p\). In **every** entry \(s^{(p-1)/2}\equiv-1\bmod p\). This supplies short disproofs of divisibility independent of enumerating group additions. The verifier also enumerates the possible abscissas of doubles by the displayed tangent formula and checks the kernel and image orders.

|Curve| \(D\) | \(P_1\) | \(P_2\) | \(P_1+P_2\) |
|---|---:|---|---|---|
|37b1|−23|(5,3,1,2)|(17,5,15,7)|(5,3,1,2)|
|37b1|−31|(19,1,17,3)|(5,2,2,3)|(5,0,2,3)|
|37b1|−59|(5,0,3,2)|(19,14,6,8)|(5,0,3,2)|
|37b1|−87|(13,5,12,6)|(5,4,4,2)|(5,2,4,3)|
|37b1|−116|(13,6,4,2)|(5,0,3,2)|(5,0,3,2)|
|37b1|−199|(5,0,3,2)|(5,0,3,2)|(13,7,1,6)|
|53a1|−47|(5,1,4,2)|(7,3,4,6)|(5,4,4,3)|
|53a1|−59|(7,4,1,3)|(5,3,3,2)|(5,0,3,2)|

If \(mP_1+nP_2=O\) nontrivially, cancel the common power of 2 using absence of rational 2-torsion. Reducing the remaining coefficients modulo 2 puts one of \(P_1,P_2,P_1+P_2\) in \(2E(\mathbb Q)\). Its own table entry contradicts this. Thus the two points are independent over the integers and the rank bound follows. No appeal to Mazur's theorem is needed. In fact every order list already contains an odd order, enough to exclude rational 2-torsion.

#### Adversarial checks

* Omitting the sum test allows \(P,-P\) with both non-doubles, for instance the first point on the first row and its negative. Omitting the torsion hypothesis allows the two independent rational points of order two \((0,0),(1,0)\) on \(y^2=x(x-1)(x-3)\). At 5 the entire group apart from infinity consists of the three roots with \(y=0\), so all three parity tests pass although both points are torsion.
* On \(37b1^{(-23)}\), \(P_1=(368,2116)\) reduces to a singular point at 23. At 5, \(P_2=(-3496/25,979708/125)\) reduces to \(O\). Sending a zero denominator to a zero inverse would give an off-curve point. The actual sum \((-83/9,-171883/27)\) reduces to \(\bar P_1\) there. The source skips denominator primes for the tested point, which is safe. Negating the twist parameter changes the tested traces at 7, 11 and 19.
* The original third-point comparison allows either sign. For \(37b1^{(-59)}\), \(2P_1=(17972,-2388772)\). The **positive** lift at \(u=-4493/59\) is \(-2P_1\). Identifying the abscissa with a signed point would be false. For \(D=-23,-31\), the positive lifts at \(109/36,-132/31\) are respectively \(2P_1-P_2,2P_1\). On \(D=-199\) the actual double is \((2912,-24452)\) with \(u=-728/199\). The verifier rejects doubles as witnesses throughout the tested good-prime range from 5 through 149.
* The extra original controls reproduce \(P=(-20,100)\), \(2P=(184,2348)\) and trivial torsion on \(37a1^{(-15)}\), hence rank at least one. The empty searches on \(37b1^{(-8)},37a1^{(-3)},37a1^{(5)}\) concern only \(u=i/(jk^2)\) for \(-100\le i\le100\), positive \(j\mid |d|\), \(1\le k\le6\). They give no rank-zero proof.

## Pillar 4. Confluent moments and the repaired barbell phase diagrams

### Determinant theorem for every multiplicity

Take \(R\ge1,\ m_r\ge1,\ M=\sum_r m_r\). Use **size** \(M\), indices \(0\le i,j<M\), \(H_M=(\mu_{i+j})\), and \(0^0=1\). Put
\[
\mu_k=\sum_r P_r(k)\lambda_r^k,\qquad
\deg P_r\le m_r-1,\qquad c_r=[X^{m_r-1}]P_r.
\]
For arbitrary nodes and coefficients over a commutative ring with identity the formula is
\[
\det H_M=\prod_r\left[(-1)^{\binom{m_r}{2}}
 ((m_r-1)!)^{m_r} c_r^{m_r}\lambda_r^{m_r(m_r-1)}\right]
 \prod_{i<j}(\lambda_i-\lambda_j)^{2m_i m_j}.
\]

**Proof.** Within each node let \(D_h=(\Delta^hP)(0)\) for the forward difference. On integer arguments \(k\ge0\), the identity \(E^k=(1+\Delta)^k\) for the shift gives \(P(k)=\sum_h\binom{k}{h}D_h\). Differences lower degree, so \(D_h=0\) for \(h\ge m\), and \(D_{m-1}=(m-1)!c\). Form the square matrix
\[
V_{i,(r,a)}=[t^a](\lambda_r+t)^i,\qquad 0\le a<m_r,
\]
with columns in node order, then increasing \(a\). Set \(C=\operatorname{diag}(C_r)\) with
\((C_r)_{ab}=\lambda_r^{a+b}D_{a+b}\). Multiplying the two generating powers in \(V\) shows that the node's contribution to \((VCV^{\mathsf T})_{ij}\) is
\(\sum_h D_h\lambda_r^h[t^h](\lambda_r+t)^{i+j}=\lambda_r^{i+j}P_r(i+j)\).
No negative powers or divisions are required. Reversing columns of each \(C_r\) produces an upper triangular matrix with diagonal \(\lambda_r^{m_r-1}(m_r-1)!c_r\). The reversal has exactly \(\binom{m_r}{2}\) inversions.

For \(\det V\), replace the monomial rows in order by the coefficient evaluations of the monic polynomials
\[
\left(\prod_{s<r}(X-\lambda_s)^{m_s}\right)(X-\lambda_r)^a.
\]
Their degrees are \(0,\ldots,M-1\) in sequence, hence the row change has determinant one. Each row vanishes at every earlier column and has diagonal entry \(\prod_{s<r}(\lambda_r-\lambda_s)^{m_s}\). Multiplication and squaring give exactly the cross powers and remove any sign from reversing node differences. Taking determinants proves the formula, including its independence of lower coefficients.

Over a characteristic-zero field the size-\(M\) determinant is nonzero precisely when the nodes are distinct, each \(c_r\ne0\), and every zero node has multiplicity one. In positive characteristic the factorials must also be nonzero. The identity persists if any condition fails. For example \(\lambda=0,\ P=7,\ m=1\) gives determinant 7 over \(\mathbb Q\), whereas \(P=k+1,\ m=2\) at zero gives \((1,0,0,\ldots)\) of rank one. Two unit constants at node 1 also give rank one. In characteristic two, \(P=k^2,\lambda=1\) agrees with \(P=k\), so the predicted size-three determinant vanishes. The same rectangular factorization forces all larger determinants to vanish. At smaller sizes the invariance already fails for \(\lambda=1,\ P=k+a\), with \(H_1=[a]\) and \(\det H_2=-1\). Shifting the origin by \(b\ge0\) introduces \(\prod_r\lambda_r^{bm_r}\), by using \(\lambda_r^bP_r(k+b)\). The smallest shift trap is \(M=1,\ \mu_k=2^k,\ b=1\).

Each factor \((E-\lambda_r)^{m_r}\) annihilates its own summand by repeated differencing, also at zero. In the nonsingular case the product is the minimal monic recurrence, since any lower order would give dependent columns. For the four roots of \(X^4-1/16\) each with \(P=(k+a)^2\), the node product is \(-1/16\) and the squared Vandermonde is \(-1/16\) by multiplying \(4\lambda^3\) over all roots. Thus the determinant is \(2^{12}(-1/16)^6(-1/16)^9=-2^{-48}\), giving the stated cubic power of the quartic recurrence. The verifier also checks every ordered composition through \(M=8\), two sets of lower terms per composition, by direct fraction-free determinants.

### Graph conventions and exact spectral test

Throughout \(q\) is an integer at least 2, \(d=q+1,\ n=q+2\). A Ramanujan graph here is connected, simple and \(d\)-regular with \(|x|\le2\sqrt q\) for every nontrivial adjacency eigenvalue. Remove one \(d\) and, in the bipartite case, one \(-d\). A disconnected graph fails. For a connected bipartite graph the two trivial roots matter in interpreting the source's squared-root tests. In a regular graph the usual nontrivial Ihara factors are \(1-xu+qu^2\). Their roots lie on \(|u|=1/\sqrt q\) precisely for this bound. A cross edge in a multi-edge cut need not itself be a graph-theoretic bridge.

For equal halves with identical within-half adjacency \(A\) and symmetric cross matrix \(C\), the spaces \((v,v)\) and \((v,-v)\) have operators \(A+C,A-C\). The verifier obtains their entire characteristic polynomials from integer traces through the block dimension by Newton identities. For circulants a single diagonal per power suffices by translation. After trivial-root removal, if \(f\) is the remaining monic polynomial of degree \(l\), rewrite \((-1)^l f(x)f(-x)\) in \(x^2=z+4q\). Its coefficients are all nonnegative iff the bound holds. Indeed it is \(\prod_\alpha(z+4q-\alpha^2)\), and any violation would give a positive real zero of a monic polynomial with nonnegative coefficients. This test allows equality and catches repeated top roots.

For a quotient \(x^2-sx-a\) put \(u_i=x_i^2/q,\ P=u_1+u_2=(s^2+2a)/q,\ Q=u_1u_2=a^2/q^2\). Define
\[
 I=16-4P+Q,\qquad S=8-P,\qquad
 \mu_j=(u_1^j+u_2^j)/2,\quad B_j=4\mu_{j+1}-\mu_{j+2}.
\]
The two gaps \(4-u_i\) have product \(I\) and sum \(S\), so both are nonnegative iff \(I,S\ge0\). Direct expansion gives
\[
 B_0=(4P-P^2+2Q)/2,\qquad
 B_0B_2-B_1^2=QI(P^2-4Q)/4 .
\]
These are moments of the two quotient roots. The barbell calculation uses degree one for the last determinant, so its symbol \(H_1(B\mu)\) denotes a size-two matrix.

### Matching deletion, including the basic two cross edges

For even \(2\le r\le n\) delete \(m=r/2\) disjoint matched edges in each \(K_n\), with aligned matchings, and join corresponding marked vertices across the cut. Let \(t=n-r\). For \(t>0\), the two block quotients on marked and unmarked constants are
\[
 \begin{pmatrix}r-1&t\\r&t-1\end{pmatrix},\qquad
 \begin{pmatrix}r-3&t\\r&t-1\end{pmatrix}.
\]
The first has eigenvalues \(d,-1\), the second has \(s=q-2,\ a=3q+3-2r\). Within pairs, differences have within-half action zero and cross action \(+1\), giving \(+1,-1\) each \(m\) times. Pair sums with total zero have within-half action \(-2\), giving \(-1,-3\) each \(m-1\) times. Unmarked zero sums contribute \(-1\) in both blocks with dimension \(t-1\) each. This exhausts both blocks. For **\(t=0\)** omit the unmarked spaces and use the single constants \(d,q-1\) in the two blocks. The published second indicator is then the zero vector. Its formal quadratic factors as \((x+1)(x-(q-1))\), so the extra \(-1\) is harmless for the bound but the two-dimensional quotient does not exist. First case \((2,4)\) is the cube, with \(-3\) trivial. The formula \(I\) there and at any full matching is the formal two-root value. For odd \(q\), the maximal feasible even \(r\) is \(q+1\).

For \(r=2\) the list simplifies to \(d,1,(-1)^{[2q]}\) and the two roots of \(x^2-(q-2)x-(3q-1)\), where brackets indicate multiplicity. Substituting \(P=q+2+2/q,\ Q=(3q-1)^2/q^2\) and \(P^2-4Q=(q-2)^2(q+8)/q\) gives
\[
 I=-\frac{(q-1)(4q^2-13q+1)}{q^2},\quad
 B_0=\frac{-q^4+18q^2-12q-2}{2q^2},\quad
 B_0B_2-B_1^2=-\frac{(q-1)(q-2)^2(q+8)(3q-1)^2(4q^2-13q+1)}{4q^5}.
\]
For real \(q\ge2\), \(I\ge0\) through \((13+\sqrt{153})/8\) inclusive, and \(S>0\) there since \(q+2+2/q\) increases and is below 8 even at 4. Thus \(2,3\) are strictly inside, with \((I,B_0)=(9/4,15/4),(4/9,43/18)\). At 2 the two squared roots coincide, explaining the zero size-two determinant. For \(q\ge4\) all three displayed quantities are negative. In particular \(-2q^2 B_0\) in \(z=q-4\) equals \(z^4+16z^3+78z^2+124z+18\).

For general matching deletion substitution gives
\[
 q^2 I=-4q^3+17q^2-22q+9+4r(q-3)+4r^2 .
\]
For \(q=2,3,4,5\), testing the even \(r\)'s by \(I,S\) gives respectively \(\{2,4\},\{2,4\},\{4,6\},\{6\}\). The two restoration points \((4,4),(5,6)\) give \(I=17/16,16/25\). The remaining nontrivial modes outside the quotient have absolute value at most 3, with the cube exception already accounted for. For every \(q\ge6\) the vector equal to 1 on one side and \(-1\) on the other is orthogonal to the global constant and has Rayleigh quotient \(d-2r/n\ge q-1>2\sqrt q\), a nontrivial positive obstruction since the graph is connected. This also proves the saturation claim irrespective of the alignment of the cross matching.

### Clique deletion

For \(1\le r\le q\) delete a marked \(K_{r+1}\) in each half and use its adjacency as the cross matrix. The plus block is \(J-I_n\). In the minus block, marked zero sums give \(+1\) with multiplicity \(r\), unmarked zero sums give \(-1\) with multiplicity \(q-r\), and the constants give
\[
 \begin{pmatrix}-r&q+1-r\\r+1&q-r\end{pmatrix},
 \qquad s=q-2r,\quad a=q+1+2r(q-r).
\]
Under \(r\leftrightarrow q-r\), for \(1\le r<q\), the entire minus spectrum changes sign. Squared spectra and \(I,S,B_0\) are invariant. Signed cospectrality fails already at \(q=3,\ r=1,2\), with traces of the adjacency cube \(84,36\).

Here \(P=q+2+2/q\) independently of \(r\), so \(S<0\) for every \(q\ge6\). In the interior both quotient roots are nontrivial, as substitution of \(\pm d\) gives no zero there. For \(q=2,3\) all interior choices pass. At \(q=4\) only \(r=2\) passes, and at 5 even the maximal \(I\), attained at \(r=2,3\), equals \(-16/25\). These follow by substitution, since \(a>0\) increases with \(r(q-r)\). At \(r=q\) the roots are \(1,-d\), giving a connected bipartite Ramanujan graph for every \(q\). Connectivity follows since both halves remain connected and there are cross edges. Thus a test retaining the trivial \(-d\) misclassifies this endpoint already at \((2,2)\). At \(r=1\), swapping the two marked labels in one half recovers the basic construction, whose two marked edges join corresponding labels. The formal dual of \(r=q\) at \(r=0\) is disconnected.

| \((q,r)\) | \(I\) | \(S\) | \(B_0\) | Quotient |
|---|---:|---:|---:|---|
| \((4,2)\) | \(9/16\) | \(3/2\) | \(39/16\) | both inside |
| \((6,3)\) | \(1/36\) | \(-1/3\) | \(-25/36\) | both outside |
| \((8,4)\) | \(81/64\) | \(-9/4\) | \(-369/64\) | both outside |
| \((9,4)\) | \(160/81\) | \(-29/9\) | \(-1565/162\) | both outside |

Positive product and negative sum force both gaps strictly negative. The first possible double violation is \(q=6\). At its center the two equal squared roots are counted with multiplicity.

### Global regular deletion. The published window fails

For a cross graph regular at every vertex of degree \(r\), half-constant vectors give \(d\) and \(d-2r\). The orthogonal complement of both is invariant by symmetry. For \(1\le r<d\), \((d-2r)^2\le4q\) is necessary. The remaining spectrum on vectors of zero sum in **each** half must also satisfy the bound after the trivial-root convention. For the source construction \(A=J-I_n-C\), with \(C\) the same symmetric \(r\)-regular matrix used across the halves. The missing test is that every nonconstant eigenvalue \(c\) of \(C\) gives an admissible \(-1-2c\) in \(A-C\). A further \(+d\) means disconnection. At \(r=d\) the graph is \(K_{n,n}\) minus a perfect matching, always Ramanujan with trivial \(-d\), so even necessity fails if this endpoint is included.

For arbitrary symmetric regular \(C\) in this construction the window fails even earlier. At \(q=5,r=2\) use \(C=C_3\sqcup C_4\) on seven points. Each half is connected by all edges between the components, and the cross graph is nonempty. The vector \((4,4,4,-3,-3,-3,-3)\) sums to zero and has \(C\)-eigenvalue 2. The minus block thus gives \(-5\), strictly between \(-6\) and \(-2\sqrt5\), while the constant mode is 2. This is minimal in \(q\) for connected examples with this symmetric deletion rule. For \(n=4,5,6\), complementation reduces the regular graphs to degree at most two, hence the cases of an empty graph, a matching, a cycle or two triangles. Complementation negates the minus block. A matching gives only \(-3,1\) on the zero-sum space and a cycle gives \(-1-4\cos(2\pi j/n)\) for \(1\le j<n\). At \(n=4\) an extreme \(\pm3\) is trivial or signals disconnection, at \(n=5\) the cycle gives \(\pm\sqrt5\), and at \(n=6\) the cycle gives only \(-3,1,3\). Two triangles give \(-5,1\), again with the extreme trivial or disconnected. None yields a connected false positive at smaller \(q\).

The source uses \(nr\) even, \(r=2h+\delta,\ \delta\in\{0,1\}\), steps \(\pm1,\ldots,\pm h\), plus the antipode for \(\delta=1\). Its C09 verifies only a half-constant vector and regularity. At \((2,2)\), the moved edges form \(C_4=K_{2,2}\), giving two disconnected \(K_4\)'s. At **\((9,4)\)**, precisely the source's preferred \(r\), the half-constant eigenvalue is \(2\), yet the connected graph violates the bound \(6\). With \(n=11\), the minus block has characteristic polynomial
\[
 (x-2)f(x)^2,\qquad f=x^5+x^4-26x^3+30x^2+25x+1.
\]
One direct computation uses the first row with diagonal zero, \(-1\) at offsets \(\pm1,\pm2\) and \(+1\) elsewhere. For powers \(j=1,\ldots,5\), subtract \(2^j\) from the trace and divide by two to obtain \(-1,53,-169,1477,-7441\). The ten nonconstant cyclic modes come in equal pairs \(k,11-k\), so Newton identities give \(f\). Then \(f(-10)=-61249,\ f(-6)=67\), proving a nontrivial violation. Also \(f(10)\ne0\), proving connectivity. The full finite check below establishes minimality among connected examples of these circulants.

**Complete repaired classification for these steps.** Excluding \(r=d\), the following are all connected Ramanujan cases. There are 44 such pairs. A missing \(q\) has none.

| \(q\) | \(r\) | \(q\) | \(r\) |
|---:|---|---:|---|
|2|1|11|8|
|3|2|12|5,7,9|
|4|1,2,4|13|10|
|5|2,4|14|5,7,9,11|
|6|2,3,4,5|16|5,7,11,12|
|7|2,4,6|18|7,13|
|8|2,3,4,5,6,7|20|7|
|9|2,6,8|22|7|
|10|3,5,7,8| | |

For \(2\le q\le23\) this is a finite exhaustive proof by the integer coefficient test above for every feasible \(r\). The only disconnections in that range occur at \((2,2),(4,3)\). To close the infinite tail suppose \(q\ge24,\ 1\le r<d\) and the half-constant test holds. For the first Fourier mode, summing the geometric series gives the minus eigenvalue
\[
 1+2\delta-2D,\qquad
 D=\frac{\sin((2h+1)\pi/n)}{\sin(\pi/n)} .
\]
The window implies \(|2h+1-n/2|\le\sqrt q+1/2\). By \(\cos y\ge1-y^2/2,\ \sin y\le y\) for \(y\ge0\), and \(\pi<22/7\),
\[
 D\ge \frac n\pi-\frac{\pi(\sqrt q+1/2)^2}{2n}
 > \frac{7n}{22}-\frac{99}{56}>\sqrt q+\frac32.
\]
Indeed \((\sqrt q+1/2)^2/n\le9/8\) reduces to \((\sqrt q-4)^2\ge0\). The cosine lower bound is positive here since \(\pi^2(9/8)/(2n)<1\). The last inequality holds at 24 by squaring and its margin increases since \(7/22>1/(2\sqrt q)\). Thus this eigenvalue is below \(-2\sqrt q\) and occurs at least twice, from modes \(1,n-1\). It cannot be a simple trivial \(-d\) in a connected graph. The elementary bound on \(\pi\) follows, for example, by polynomial division and integration of \(\int_0^1 x^4(1-x)^4/(1+x^2)\,dx=22/7-\pi>0\). This proves the tail and disposes of the all-\(q\) restoration claim for the specified interior family. Other regular cross matrices require their own spectral checks.

### One genuine bridge

If deletion of one bridge gives a side of order \(v\), its internal degree sum is \(vd-1\), so \(v,d\) must both be odd. In a simple graph all vertices of this side except the bridge endpoint have internal degree \(d\), forcing \(v\ge d+1\) (a singleton is impossible since \(d\ge3\)). Thus \(q\) must be even and each side has order at least \(q+3\). This excludes even unequal splits on \(2(q+2)\) vertices. Equality on \(2(q+3)\) forces the complement inside each half to have degrees \(2,1,\ldots,1\), uniquely a three-vertex path centered at the endpoint and a perfect matching on the remaining \(q\) vertices. The construction yields connected halves.

In each sign block take cells consisting of the endpoint, its two missing neighbors and the matched remainder. The quotient is
\[
 \begin{pmatrix}\pm1&0&q\\0&1&q\\1&2&q-2\end{pmatrix}.
\]
The plus polynomial is \((x-d)(x-1)(x+2)\), the minus polynomial \(p=x^3-(q-2)x^2-(3q+1)x-2\). The two-neighbor difference gives \(-1\), the \(q/2\) matching differences give zero and \(q/2-1\) independent zero-total pair sums give \(-2\) in each block. Since \(p(-3)=-8,\ p(-1)=2q,\ p(0)=-2\), two roots are in \((-3,-1),(-1,0)\). At \(q=2\), \(p(-2\sqrt2)<0<p(2\sqrt2)\) places all three strictly inside. For even \(q\ge4\) both negative roots are inside, but the half-constant antisymmetric Rayleigh quotient \(d-2/(q+3)>2\sqrt q\) since \((\sqrt q-1)^2\ge1\). Exactly the positive root fails. This proves the all-index extension.

### Additional check. The finite Sato-Tate brackets

To justify that sign tests locate the threshold, write \(N\ge2,\ i=0,\ldots,N-1,\ G_{ij}=\mathbf1_{i=j}-\tfrac12\mathbf1_{|i-j|=2}\), and \(K=G^{-1}\). In each parity block of length \(m\), indexed from 1, the inverse is
\(K_{ab}=2\min(a,b)(m+1-\max(a,b))/(m+1)\).
Indeed the columns extend by zero at boundary indices \(0,m+1\) and have second difference \(-2\) at the specified index, zero elsewhere. Each block of \(G\) is positive definite by the sum of squared successive differences with Dirichlet boundaries.

Let \(z=x-4\ge0,\ \cosh t=1+z/2,\ t\ge0,\ d_i=i-(N-1)/2\). The source determinant ratio is for adding \(w\cosh((i-j)t)\) entrywise to \(G\), since the uncentered Chebyshev vectors are \(\cosh(it)\), \(\sinh(it)/\sinh t\), and \(x(4-x)/4=-\sinh^2 t\), with limits at zero. Centering gives a difference of two rank-one terms \(w(cc^{\mathsf T}-ss^{\mathsf T})\) with \(c_i=\cosh(d_i t),\ s_i=\sinh(d_i t)\). Reversal commutes with \(K\) and \(c,s\) have opposite parity, so by the determinant lemma the ratio is
\[
 (1+w c^{\mathsf T}Kc)(1-wL(z)),\qquad L(z)=s^{\mathsf T}Ks .
\]
For \(w>0\) only the second factor can vanish.

Here \(L\) strictly increases from 0 to infinity. To see the sign of every contribution, on one block write \(d_a=A_a+\epsilon,\ A_a=2a-m-1\), with \(\epsilon=0\) for odd \(N\) and \(\epsilon=\pm1/2\) for even \(N\). Block reversal splits \(s\) into \(\cosh(\epsilon t)\sinh(A_at)\) and \(\sinh(\epsilon t)\cosh(A_at)\) with no mixed term. In the first quadratic form pair reflected indices, leaving twice the entries \(K_{ab}-K_{a,m+1-b}>0\) for \(A_a,A_b>0\), by the inverse formula. The second uses only positive entries and products of one sign. All nonzero contributions increase in magnitude with \(t\), with at least one unbounded term. Thus there is a unique root \(x_*=4+z\).

Write \(U=d^{\mathsf T}Kd,\ V=\mathbf1^{\mathsf T}K\mathbf1\). On a block \(K\mathbf1\) has entries \(a(m+1-a)\), and \(KA\) has entries \(A_a a(m+1-a)/3\), by second differences. Summing gives a contribution to \(U\) of
\[
 \frac{m(m+1)(m+2)(m-1)(m+3)}{90}
 +\epsilon^2\frac{m(m+1)(m+2)}6 .
\]
The two sums of \(a(m+1-a)\) and \(A_a^2a(m+1-a)\) used here follow by expanding and summing powers through four, or telescoping \((a+1)^j-a^j\) for \(j=2,\ldots,5\). Inserting the block sizes \(\lceil N/2\rceil,\lfloor N/2\rfloor\) yields
\[
 1440U=\begin{cases}
 N(N+1)(N+2)(N+3)(N+4)&N\text{ even},\\
 (N-1)(N+1)(N+2)(N+3)(N+5)&N\text{ odd}.
 \end{cases}
\]
This exceeds \(N^5\) for all \(N\ge2\). For odd \(N\), use \((N-1)(N+2)>N^2\).

For \(3\le N\le16,\ w\in\{1/5,1,5\}\), put \(W=U+(N-1)^2V/[4(1+wV)]\). The verifier evaluates
\[
 2L(z)=\sum_{ij}K_{ij}\bigl(T_{|i+j+1-N|}(1+z/2)-T_{|i-j|}(1+z/2)\bigr)
\]
by the Chebyshev recurrence. Exact positive and negative signs of \(1-wL\) at \(1/(wW),1/(wU)\), respectively, prove
\(1/(wW)<x_*-4<1/(wU)<1440/(wN^5)\)
on that grid. At \(N=2\), \(L=z/2\), giving equality \(x_*-4=2/w=1/(wU)\). For \(w=1\), \(W/U-1\) strictly decreases from \(N=3\) through 16 and ends below \(434/10000\). The finite lower-bound check does not justify an unrestricted weight range. For instance with \(N=3\), \(L(z)=(4/3)(z+z^2/4)\), so at sufficiently small \(w>0\) the proposed lower bound grows faster than the root. In fact \(w=1/100\) gives \(U=4/3,\ V=5,\ W=128/21\) and \(w L(1/(wW))>1\).

## Reproduction and audit trail

Run from the directory containing the verifier. The Python files in the three original workspaces are not dependencies. This run used CPython 3.14.8 on Linux.

```bash
python3 -I -B verify_nor_cubic_rank2_confluent_certified.py
python3 -I -O -B verify_nor_cubic_rank2_confluent_certified.py
python3 -I -B -W error verify_nor_cubic_rank2_confluent_certified.py
```

**Verifier SHA-256**  `9e95f08aeb72672f24c4ccf8c4061f49f6809d3d81cf0b3f02c27181adcc03a1` (76,591 bytes).

| Mode | Exit | Stderr bytes | Stdout bytes | Stdout SHA-256 |
|---|---:|---:|---:|---|
| `python3 -I -B` | 0 | 0 | 5,217 | `57b658ee7099c6cf1fd1fdb8d73aab147bc48a2ec83af6c88de63b77be77abf7` |
| `python3 -I -O -B` | 0 | 0 | 5,217 | `57b658ee7099c6cf1fd1fdb8d73aab147bc48a2ec83af6c88de63b77be77abf7` |
| `python3 -I -B -W error` | 0 | 0 | 5,217 | `57b658ee7099c6cf1fd1fdb8d73aab147bc48a2ec83af6c88de63b77be77abf7` |

The three stdout streams were compared directly. The empty stderr SHA-256 is `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`. Each successful run ends with `ALL FOUR PILLARS CERTIFIED`.

The static scan found zero floating or complex literals, zero assert nodes, zero absolute home-path fragments and zero en or em dashes in the verifier. A separate instrumented run checked every executed true division for an integer or Fraction result and reproduced stdout. Comparing function syntax trees against all three originals found zero identical definitions. There were also zero identical stripped lines longer than 42 characters. These are additional checks of independence. The main independent calculations are the exhaustive strongly regular graph search, integral-plane search, right-multiplier norm shells, embedding transport, local nonsquare tests and full characteristic polynomials. No Brandt matrix is stored as input.

### Original workspaces

I ran copies of each original script under `python3 -I -B -W error` in a separate directory. Each exited 0 with empty stderr. The resulting JSON matched the corresponding original file byte for byte. The payload digest below hashes sorted compact JSON after removing `payload_sha256_12`. Its first twelve characters were checked against the stored field. The file digests cover the original bytes including their newlines.

**Original workspace A: two-operation NOR, Paulus SRG(25,12,5,6) census, level-41 cubic**

| Artifact | SHA-256 |
|---|---|
| `DISCOVERY_MAP.md` | `a01df48c8e1c940171778f8d1a6d641c7cc71f54f1826be9e16dd86fa3d475c4` |
| `verify_workspace_a.py` | `a6cb3f1958ea1a4c0f900ac9aa240ce35e96ac8a63174577334da57f40569bff` |
| `workspace_a_results.json` | `57616c3695f85d67cd8bb55a60c0c5a4e3bd2da94c7a47b35b6e14011c91874d` |
| Canonical payload | `c4343e3aa536d9d44af11c66eb660cabf817e1b13525cb59e01d3a8c853420b0` |
| Original stdout | `e0d27a50f88e690412199f89b2ad0a619c797dde76a2849497d3fa72d8ad4bea` |

**Original workspace B: rank-2 twists, barbell windows, triple Jordan**

| Artifact | SHA-256 |
|---|---|
| `DISCOVERY_MAP.md` | `b23c5ff5cab546ffbaa845831cc87cf7093eb90b591029181db91059112604ff` |
| `verify_workspace_b.py` | `0c930d03a8ab6a471242dbc35697ab78190f3a1f19e35f68b9bd81cd7429753c` |
| `workspace_b_results.json` | `3f3040b2cfc935be70ea35ca6c8765f42f3cd89e5326052edbd296c7d9dac755` |
| Canonical payload | `9da7a4d4fbcf7f0338279d62fc9c2f4d85213aea152e32ac626429540a5cd348` |
| Original stdout | `042ce2b6f2494c4038441f056de6d66440b4684143130de4629579aca1e2d088` |

**Original workspace C: level-53 cubic, Gross-Waldspurger census, QR barbell**

| Artifact | SHA-256 |
|---|---|
| `DISCOVERY_MAP.md` | `fc692d8843e528691f4f9d264673a935baa354b6a205859f0b50e1abd636a555` |
| `verify_workspace_c.py` | `8f8b646016c7d1fc3434bdb08e8110574677c8e1ac61874dc33c81d326b94319` |
| `workspace_c_results.json` | `e69f7e5a5d737badaab2ccc076c1258ec402b6f4e2571378fc3685e15a59f1d1` |
| Canonical payload | `eb61ea54ced1c1c50361e3036133a5e5c69e921d012fddaab3f7385546da5724` |
| Original stdout | `e1addc530b3c2d80e17bcbe4f584b4c60d27491022700a32de802579b510818f` |
