# Kernels of floor matrices

## Statement

Let \(K\) be a field and \(g : \mathbb{N} \to K\). For \(n \ge 1\), let \(S_n(g)\) be the \(n \times n\) matrix indexed by \(1, \dots, n\) with entries

\[
S_n(g)_{ij} = g\!\left(\left\lfloor \frac{\max(i,j)}{\min(i,j)} \right\rfloor\right).
\]

Let \(P_n\) be the set of primes \(p\) with \(\tfrac{n}{2} + 1 < p \le n\), and write \(k = \#P_n\).

**Theorem.** \(\dim \ker S_n(g) \ge k - 1\). In particular, if \(k \ge 2\) then \(\det S_n(g) = 0\).

**Corollary.** If \(g\) takes values in \(\mathbb{Z}\), then \(\det S_n(g) = 0\) whenever \(k \ge 2\), with the determinant taken over \(\mathbb{Z}\).

## Proof

For a prime \(q \in P_n\), write \(c_q = g(q) - g(q-1)\) and \(w_q = e_q - e_{q-1}\), where \(e_j\) is the \(j\)-th standard basis vector.

Two facts about \(q \in P_n\) are used throughout. First, \(q \ge 3\), because \(n/2 + 1 < 2\) forces \(n \le 2\), and then \(P_n\) is empty. Second, \(2q > n + 2\), so \(2q > n\) and \(2(q-1) > n\).

**Lemma 1.** For \(q \in P_n\), \(S_n(g)\, w_q = c_q\, e_1\).

*Proof.* Since \(S_n(g)\, w_q\) is the difference of columns \(q\) and \(q-1\), it suffices to show that these columns agree in every row \(i \ne 1\). Let \(1 \le i \le n\). Consider the cases below.

- \(i = 1\): the entries are \(g(q)\) and \(g(q-1)\). Their difference is \(c_q\).
- \(2 \le i \le q-2\): the entries are \(g(\lfloor q/i \rfloor)\) and \(g(\lfloor (q-1)/i \rfloor)\). Since \(q\) is prime and \(2 \le i < q\), \(i\) does not divide \(q\), so \(\lfloor q/i \rfloor = \lfloor (q-1)/i \rfloor\).
- \(i = q-1\): the entries are \(g(\lfloor q/(q-1) \rfloor)\) and \(g(1)\). Since \(q \ge 3\), \(1 < q/(q-1) < 2\), so both equal \(g(1)\).
- \(i = q\): the entries are \(g(1)\) and \(g(\lfloor q/(q-1) \rfloor) = g(1)\).
- \(q + 1 \le i \le n\): the entries are \(g(\lfloor i/q \rfloor)\) and \(g(\lfloor i/(q-1) \rfloor)\). Since \(i \le n < 2(q-1) < 2q\) and \(i > q\), both quotients equal \(1\).

These cases cover all \(i\). So the columns agree in every row except row \(1\). \(\square\)

**Lemma 2.** The vectors \(w_q\), for \(q \in P_n\), are linearly independent.

*Proof.* Let \(q, q' \in P_n\). The coordinate of \(w_{q'}\) at index \(q\) is \(1\) if \(q = q'\), \(-1\) if \(q = q' - 1\), and \(0\) otherwise. The case \(q = q' - 1\) would make \(q\) and \(q' = q + 1\) both prime, forcing \(q = 2\), which is not in \(P_n\). So the coordinate of \(\sum_{q'} a_{q'} w_{q'}\) at index \(q\) is \(a_q\), and a vanishing combination has all \(a_q = 0\). \(\square\)

**Proof of the Theorem.** Let \(V = \operatorname{span}\{w_q : q \in P_n\}\). By Lemma 2, \(\dim V = k\). Define \(\varphi : V \to K\) by \(\varphi\big(\sum_q a_q w_q\big) = \sum_q a_q c_q\). This is well defined by Lemma 2, and it is linear. By Lemma 1, \(S_n(g)\, v = \varphi(v)\, e_1\) for all \(v \in V\). Hence \(\ker \varphi \subseteq \ker S_n(g)\). The kernel of a linear functional on a \(k\)-dimensional space has dimension at least \(k - 1\), so \(\dim \ker S_n(g) \ge k - 1\).

If \(k \ge 2\), the kernel is nonzero, so the square matrix \(S_n(g)\) is singular and \(\det S_n(g) = 0\). \(\blacksquare\)

**Proof of the Corollary.** Let \(g\) take values in \(\mathbb{Z}\). The integer matrix \(S_n(g)\) has the same entries over \(\mathbb{Q}\), and the theorem applies over the field \(\mathbb{Q}\). So its determinant is \(0\). The determinant over \(\mathbb{Z}\) is the same number. \(\blacksquare\)

## Formalization

The statement and proof are formalized in Lean 4 with Mathlib in [`FloorKernel.lean`](FloorKernel.lean).

| Statement | Lean |
| --- | --- |
| Lemma 1 | `FloorKernel.column_sub` |
| Theorem (kernel bound) | `FloorKernel.card_sub_one_le_finrank_ker` |
| Theorem (determinant) | `FloorKernel.det_eq_zero` |
| Corollary (integers) | `FloorKernel.det_eq_zero_int` |

The Lean development has no `sorry`. Its axioms are `propext`, `Classical.choice`, and `Quot.sound`.

As a sanity check only, an independent exact computation over the rationals confirmed the bound for all \(n \le 40\), for \(g(j) = j\) and three random integer-valued \(g\). It is not part of the proof.
