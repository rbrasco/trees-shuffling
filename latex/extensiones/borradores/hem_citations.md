# HeM / HM pinpoint verification for extensiones.tex (verified pass)

## Sources

I opened these myself and extracted the text with `pdftotext -layout`.

- **HeM:** the full open-access book PDF, 622 pp. Direct Springer
  (`link.springer.com/content/pdf/10.1007/978-3-031-10447-3.pdf`) returned an HTML bot
  challenge. I downloaded the Wayback copy
  `web.archive.org/web/2023id_/https://link.springer.com/content/pdf/10.1007/978-3-031-10447-3.pdf`
  (real PDF, 6.4 MB) to `/tmp/claude-1000/s/609860688717/scratchpad/hem/book/`.
  Page numbers below are the **printed** ones, checked against running headers.
  The printed page equals the PDF page minus 17.
- **HM:** arXiv:1705.03638, which has only v1 (10 May 2017). I downloaded it from
  arxiv.org/pdf. Page numbers are those of the arXiv PDF.

Relevant layout of HeM. Ch. 4 "Tensor Products of Dendroidal Sets" has these sections:

- §4.1 Elementary Properties and Shuffles of Trees, p.133
- §4.2, p.144
- §4.3 Tensor Products and Normal Monomorphisms, p.146
- §4.4 Unbiased Tensor Products, pp.155–160

§6.3 Tensor Products and Anodyne Morphisms starts on p.227.

The earlier unreviewed draft of this file was mostly right. Its errors were the page of Cor. 6.26 (p.231, not p.234), the omission of Ex. 4.19 as the sharper counterexample, and the omission of Prop. 4.21 as a second valid justification at line 793. It also missed that Ex. 4.27 and Prop. 4.30 bear on the paper.

---

## 1. Line 721: "el producto tensorial de n factores se describe como unión de shuffles en \cite[\S4.4]{HeM}"

**VERIFIED. The pinpoint is HeM §4.4, Prop. 4.28, p.158.**

- On p.157 the n-fold tensor product is defined on representables as "⊗n (Ω[T1], . . . , Ω[Tn]) = N(Ω(T1) ⊗ · · · ⊗ Ω(Tn))". This is exactly the paper's definition.
- On pp.157–158 the shuffles of n trees are defined.
- Prop. 4.28: "Ω[T1] ⊗ · · · ⊗ Ω[Tn] is the colimit of representables Ω[A] indexed by all the shuffles". Each Ω[A] → ⊗ is mono, and intersections are inner faces, so the colimit is a union.

Suggested wording:
```latex
... se describe como unión de shuffles en \cite[\S4.4, Proposición~4.28]{HeM} y en el Apéndice A.2 de \cite{HiM}.
```

## 2. Line 723: "(\cite[\S4.4]{HeM} para k=2; para k árboles, Apéndice A.2 de \cite{HiM})"

**CORRECTED.**

- The case k=2 is **Prop. 4.10, §4.1, p.141**: "The evident map ∐_A Ω[A] → Ω[S] ⊗ Ω[T] ... is an epimorphism". Parts (b) and (c) give the monos and the inner-face intersections.
- §4.4 (Prop. 4.28, p.158) is the **general-k** statement. So HeM itself already covers k trees, and it is not only HiM that does.

Suggested wording:
```latex
(\cite[Proposición~4.10]{HeM} para $k=2$; para $k$ árboles, \cite[Proposición~4.28]{HeM} y el Apéndice A.2 de \cite{HiM}).
```

## 3. Line 793: "los dos morfismos son monomorfismos porque el producto tensorial de monomorfismos normales es un monomorfismo normal \cite{HeM}"

**CORRECTED. The statement is false in general, and HeM says so.**

Counterexamples in HeM:
- **Ex. 4.18, p.146.** For i : η → η̄ = C0, the pushout-product of Ω[i] with itself "is not a monomorphism".
- **Ex. 4.19, pp.146–147.** This is exactly the paper's shape, X ⊗ (normal mono). For the normal mono V → Ω[T], Ω[η̄] ⊗ V → Ω[η̄] ⊗ Ω[T] "is not a monomorphism". The issue comes from stumps (η̄).

Hypotheses that make the claim true:
- **Prop. 4.26(i), §4.3, p.154.** "If A, B, C, and D are open dendroidal sets", the pushout-product "is a normal monomorphism".
  - Apply it with C → D equal to ∅ → Ω[U]. The pushout-product is then f ⊗ Ω[U], because −⊗∅ = ∅ (⊗ preserves colimits in each variable).
  - All the trees here are open. Line 715 says the section has no stumps, and L1 and C2 are open. So the claim holds.
- **Prop. 4.21, p.149.** If one factor is a mono of simplicial sets, the pushout-product with a normal mono is a normal mono, with no openness needed.
  - This also applies here, because A ≅ L_2 and A∩A′ ≅ L_1 are linear. So Ω[A∩A′] → Ω[A] is i_!(Δ[1] → Δ[2]).

Suggested wording:
```latex
y los dos morfismos son monomorfismos (normales): $\Omega[A\cap A']\to\Omega[A]$ es la imagen de una cara $\Delta[1]\to\Delta[2]$, y el producto pushout de un monomorfismo de conjuntos simpliciales con un monomorfismo normal es un monomorfismo normal \cite[Proposición~4.21]{HeM} (aplicada a $\emptyset\to\Omega[U]$); alternativamente, todos los árboles son abiertos y se aplica \cite[Proposición~4.26(i)]{HeM}. Sin hipótesis, $X\otimes-$ no conserva monomorfismos normales \cite[Ejemplo~4.19]{HeM}.
```

## 3b. Same example, line 790: "Como $-\otimes\Omega[U]$ conmuta con colímites" (no citation), and line 768: "$\otimes$ conmuta con colímites en cada variable" (no citation)

**VERIFIED. HeM §4.1, p.134, in an unnumbered paragraph before Remark 4.1.**

- ⊗ is the functor that agrees with ten on representables "and preserves colimits in each variable separately". The colimit isomorphisms are displayed there.
- The same fact is repeated on p.155, at the start of §4.4.

Suggested wording:
```latex
Como $-\otimes\Omega[U]$ conmuta con colímites \cite[\S4.1]{HeM},
```
Use the same citation at line 768.

## 3c. Lines 768 and 790: "\cite[\S5.3]{HM}: Ω[S]⊗Ω[T] es el colímite de los Ω de las intersecciones finitas de shuffles"

**VERIFIED. HM §5.3 "Dendroidal sets", pp.17–18 of arXiv v1.**

HM says Ω[S] ⊗ Ω[T] "is the colimit of Ω[A]'s where A ranges over finite intersections of shuffles". HM gives no proof ("one can check"). The book version with proof is HeM Prop. 4.10 (p.141).

Suggested wording:
```latex
\cite[\S5.3]{HM} (con demostración en \cite[Proposición~4.10]{HeM})
```

## 3d. Extra findings, not asked but relevant

- **Ex. `ex:noasoc` (line 785) is HeM Example 4.27 (pp.155–156).** HeM uses the same trees: C2 and two copies of i[1].
  - HeM: "i[1] ⊗ i[1] is the union of two representables", glued along the common inner face.
  - HeM: C2 ⊗ (i[1] ⊗ i[1]) is a pushout, the "union of the following six shuffles", and it lacks some shuffles of (C2 ⊗ i[1]) ⊗ i[1].
  - The paper should credit it, for example: `Este es el ejemplo de \cite[Ejemplo~4.27]{HeM}; aquí contamos los dendrices maximales.`
- **Line 768:** "no afirmamos ... que la aplicación de comparación con N_d(...) sea un monomorfismo". HeM states that it is.
  - **Prop. 4.30 (p.158):** "Each associator ... is a normal monomorphism, for trees R1, ..., Rk". The proof is left as an exercise.
  - **Cor. 4.32 (pp.158–159):** the same for normal dendroidal sets.
  - Prop. 4.30 also describes the domain as a union of n-fold shuffles with a projection condition.
  - The paper could cite these instead of disclaiming, for example: `que la aplicación de comparación es un monomorfismo normal lo afirma \cite[Proposición~4.30]{HeM}.`

## 4. Line 976: shuffle filtrations relative to the pushout-product "son las que usan \cite{HHM} y \cite{HeM} (véase \cite[\S5.3]{HM})"

**CORRECTED. Add the pinpoint HeM Lemma 6.24 (§6.3, p.228) and Cor. 6.26 (p.231).**

- **Lemma 6.24.** For an inner edge e of S, with "S or T is linear, or ... both S and T are open", the map Λe[S] ⊗ T ∪ S ⊗ ∂T → S ⊗ T "is a composition of pushouts of inner horn inclusions".
- **Proof (pp.228–229).** It starts from A0 := Λe[S] ⊗ T ∪ S ⊗ ∂T and chooses "a linear ordering on the set of shuffles ... which extends the partial order". It then adjoins shuffles one by one and refines further. This is exactly the filtration described in the paper.
- **Cor. 6.26 (p.231).** If i is inner anodyne and j is a normal mono, the pushout-product of i and j is inner anodyne "provided that all dendroidal sets involved are open" (or B or N is simplicial).
- **Caveat 1.** The result needs a hypothesis: open trees, or one of them linear. The paper's sentence is unqualified. It is harmless because the section assumes no stumps, but it is worth stating.
- **Caveat 2.** HM §5.3 does not mention filtrations or pushout-products. It only says the colimit description "plays a crucial rôle in the analysis of homotopical properties", citing [6] = HHM. So the "véase" is weak but not wrong.
- I did not open HHM. Its pinpoint is not verified here.

Suggested wording:
```latex
... son las que usan \cite{HHM} y \cite[Lema~6.24 y Corolario~6.26]{HeM} (véase también \cite[\S5.3]{HM}) para probar que, para árboles abiertos (o si uno es lineal), el producto pushout de una inclusión de cuerno interior con una inclusión de borde es anodino interior: ...
```
