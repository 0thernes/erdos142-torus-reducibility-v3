# Statement fidelity

[Challenge.lean](Challenge.lean) gives self-contained specifications with eight intentional proof placeholders. [Solution.lean](Solution.lean) imports the mathematical library and proves all eight declarations. The challenge is excluded from the proof build. The selected six are listed in [comparator.json](comparator.json). The two additional reports concern the numerical comparison and the C₅² examples.

[The audit](scripts/audit_claims.py) checks this fixed selection, compares the eight source headers, checks the local predicates, and requires the four-fibre premise. This is a source check limited to the syntax used here. It cannot establish the intended interpretation of a definition or replace a separate comparison of elaborated statements.

The audit then runs [VerifyAxioms.lean](VerifyAxioms.lean). It requires all eight names exactly once, parses wrapped lists and permits only `propext`, `Classical.choice` and `Quot.sound`. The numerical comparison must be axiom-free. The two global declarations explicitly take `hNo76 : NoPlane76`. A binder is part of the proposition and does not appear in its axiom list.

A positive control applies the exact witness theorem to prove size nine. A negative control attempts to use the same proof for size eight. Only the expected type mismatch counts as rejection. [Regression tests](scripts/test_claims.py) cover malformed reports, missing and duplicate declarations, forbidden dependencies and weakened hypotheses. Passing them does not certify the external search.
