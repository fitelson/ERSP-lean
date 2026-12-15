# An Autonomous Axiomatization of Trivalent Conditional Probability

This is the minimal Popper-style derivation of ERS-P. Its first 100 formulas reason
directly about probabilities before passing to either quotient. The only
direct dependency is Mathlib. No Popper theorem, Boolean structure on the
primitive carrier, representation theorem, or truth table is assumed in
the forward derivation.

## Reproduce the proof

With Git and [elan](https://github.com/leanprover/elan) installed, run

```sh
git clone https://github.com/fitelson/ERSP-lean.git
cd ERSP-lean
lake exe cache get
lake build
lake env lean Audit.lean
```

Lean 4.28.0-rc1 and the Mathlib revision are pinned. [Audit.lean](Audit.lean) prints the axiom dependencies of all 100 lines and the main results below.
The only foundational axioms used are Lean's propext, Classical.choice and Quot.sound.

## Proof concordance

[Basic](ERSP/Basic.lean) declares the uninterpreted operations and the fourteen
postulates of Section 2. `WeakNumerical` contains P1–P6 and T1–T2.
`WithC2` adds C2, `WithC23` adds C3, and `ERSP` adds C1 and C4–C6.
No class assumes extensionality or substitution.
[Derivation](ERSP/Derivation.lean) imports only Basic.
`Derivation.L001` through `Derivation.L100` follow the paper's numbering.
Intermediate equalities in a calculation may appear in the proof
of the line. The notation ⋏ stands for conjunction, ⊕ₛ for the defined sum,
⪯ₙ for Below, ≈ₙ for Same and ≈₂ for Both.

| Lines | Result |
| --- | --- |
| 1–20 | Bounds, idempotence, commutation |
| 21–30 | Monotony under products, association, substitution |
| 31–54 | Complementation, addition, absorption and distribution |
| 55–58 | Nullity without substitution. First use of C2 in (56) |
| 59–71 | Certainty, comparison, equality of two profiles, the unit |
| 72–80 | A false consequent tests nullity and yields the certainty test |
| 81–83 | The two conditional profiles. First use of C3 in (83) |
| 84–89 | Left unit, substitution in the condition, regularity and multiplication |
| 90–95 | Profiles for negation and the quasi-connectives |
| 96–100 | Bilateral equivalence and substitution |

The primed lines have descriptive names: 25' is `meetEq`, 54' is
`decomposition`, 64' is `joint`, 71' is `unitN`, 80' is `persists`,
94' is `noOverlap`, and 97' is `vdNeg` together with `vdEq`.

Formula (86) is the omitted postulate of the earlier fifteen-postulate
development. P1 is unchanged; P2 through P6 here are P3 through P7 there.
In particular P2 now means self-certainty, not substitution.

### Section 4, Theorem 1

[Quotient](ERSP/Quotient.lean) constructs the Boolean quotient by Same,
proves nontriviality by (4), and constructs the strictly positive measure.
See `null_iff`, `Nf_ratio`, `unique_measure`, `fractions` and `Q_eq_rho`.
The coordinate calculations, `beta_*` lemmas, `Q_eq`, `beta_surj` and
`kernel` give parts (c) and (d). [Isomorphism](ERSP/Isomorphism.lean)
defines the operations on bilateral classes by (97)–(100), independently
of the bijection. `Derivation.quotientIso` bundles the bijection and the six
preservation laws. `quotient_probability` proves (Q) on these classes.
Only at the representation stage are [measures](ERSP/Measure.lean) and
[disjoint pairs](ERSP/Pairs.lean) needed.

### Section 5, converse

[Soundness](ERSP/Soundness.lean) proves (P) as `kap_mul`; (Res) is
`rho_restrict` in Measure. `Model.instERSP` verifies each axiom.
`Model.eq_of_biEq` uses `false_le` and `false_eq` to separate different
falsity regions and then applies that argument to negations.

### Section 6, Theorem 2

[Equations](ERSP/Equations.lean) uses no probability hypothesis.
`Equations.Basis` lists the equations with projected arguments.
`Equations.characterization` proves both implications, including the
one-element algebra. [Powers](ERSP/Powers.lean) gives the finite power
decomposition by Boolean atoms and the three-element factor.

### Section 7, Corollary 1 and Remark 1

Part (i) is L087. [Cells](ERSP/Cells.lean) forms the nonzero signed
meets and proves their disjointness, exhaustiveness and weight formulas.
[Finite](ERSP/Finite.lean) proves substitution by term induction.
`Sentence.same_table` simultaneously preserves every entry, including
zero denominators. `finite_reduction` takes an arbitrary predicate on
that table, hence includes every polynomial comparison and every Boolean
combination in part (ii). [Laws](ERSP/Laws.lean) proves the complement
cases, double negation, both De Morgan laws, the two-copy counterexample
and the replacement of C1 via L068. [Expressibility](ERSP/Expressibility.lean)
constructs state descriptions, their disjunctions and a conditional for
each disjoint pair under separating classical valuations, with the size bound.

### Section 8 and Appendix A

[Independence](ERSP/Independence.lean) uses the displayed countermodels.
`reduced_specification` in [Minimal](ERSP/Minimal.lean) identifies the tests with ERS-P, splitting T2 into clauses.
Each `FailsOnly` result checks the entire finite table by kernel reduction
over rationals, then `transfer` carries the test to real-valued Q. This
replaces the informal inspection of the tables. No native decision oracle
is used.

`Independence.minimal` proves that a selection from the fifteen clauses
and the optional substitution principle entails all sixteen exactly if
it includes every clause except possibly substitution. This is minimality
by deletion, not a lower bound on other presentations. `Subst` denotes
(86), which compares N-profiles. Neither (86) nor (87) is a postulate.
`T1_not_QSubst` and `T2a_not_QSubst` verify that the two indicated
countermodels do not satisfy the Q-profile version (87). P3 uses a signed
two-world table, permitted because Q is real-valued before the bounds are
proved. Every other witness is [0,1]-valued.

[Appendix](ERSP/Appendix.lean) permits null worlds. It checks the
correspondence with the three-element factor, the opening one-world
example, totalized conditionalization, deletion of null events, both
cases of additivity, the repair of 5', the counterexamples to 5' and 2', the exact repair of 2',
and the distributivity and absorption calculations. Entailment here is
the semantic non-falsity test; no ERS metatheory is imported.
