# Verification boundaries

The proof of `NoLine27` in [the library](TorusReducible/NoLine27.lean) is unconditional. The local plane statement `NoPlane76` is a hypothesis of both global theorems in [Solution.lean](Solution.lean). Read the [claim ledger](CLAIMS.md) for the restricted domain and an explicit falsification criterion.

The C++ search and the partial audit are external computations. Source integrity, successful compilation, absence of a counterexample in a test sample and complete search coverage are distinct checks. Default CI does not run the full C++ enumeration or certify its coverage.

The [stored verification outputs](audit_artifacts/) describe earlier runs. Different programs and different modes of the same program should be counted separately. The historical `lean4lean` header incompatibility is not a pass. No external verification run or registry entry establishes peer review, priority or a solution of Erdős #142. This study is concerned with finite groups and a density bound. It supplies no asymptotic equivalent for the integer problem.

## Authorship and assistance

Alexander Stephen Donahue directed this research. Large language models assisted with mathematical exploration, Lean development, implementation, testing and typesetting. The document and software remain subject to independent review.
