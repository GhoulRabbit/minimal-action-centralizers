# Formal scope

Lean 4.19.0 and Mathlib at the revision in [lakefile.toml](lakefile.toml). From this directory, use a matching toolchain and run

```sh
lake update
lake env python verify.py
```

The verifier expects compiled Mathlib libraries. On a new checkout, run `lake exe cache get` after dependency resolution if needed. Where Python is named python3, use that name. A pinned library tree on LEAN_PATH and `python verify.py --lean /path/to/lean` work offline as well.

The verifier copies the mathematical modules into a fresh directory, recompiles with warnings as errors, scans the source for unproved declarations and checks the axiom dependencies of every named theorem. The [reference log](verification.txt) includes source hashes.

- [Match](Orbit/Match.lean) proves the switching inequality in Proposition 8.1 by recording the two replaced letters. The recursion loses at most three edges. A loop and a directed two-cycle are both allowed.
- [Budget](Orbit/Budget.lean) counts assignments using too many special symbols. Its theorem `simultaneous` uses the strict integer form of the budget in Proposition 8.1, with K the full alphabet and D its set of distinguished symbols.
- [Overlap](Orbit/Overlap.lean) passes to the concrete group offsets of Lemma 5.1. In `sparse_hitting` the alphabet code is arbitrary, including the injective code used in the paper. The hypotheses keep the right endpoints distinct. A choice of one right endpoint per left endpoint suffices. The theorem `eliminate` takes the placement and mismatch conditions as input and checks the final loss argument. To use it in the paper take the threshold 3m at most the number of good rows minus the two loss bounds.
- [Central](Orbit/Central.lean) constructs the actual quotient of the direct product by the inverse central graph, verifies both injections and the marking, and computes the centralizer.
- [Recognition](Orbit/Recognition.lean) proves a translation criterion and `detects_maps`. It assumes a continuous action, freeness, the coordinate properties and the two-bit observation test for the specified sequence. Under these hypotheses it identifies precisely the continuous equivariant self-maps with the unique elements of the second embedded group.

The observation test, the topological insertion and preservation steps, the limiting construction, the selection of asymptotic parameters, and the disjoint family are established in the text. The Lean files do not formalize the existence theorem from first principles.
