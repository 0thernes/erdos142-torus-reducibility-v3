# Claims and ways to check them

The following names refer to the namespace `TorusReducible.Palomar` in [Solution.lean](Solution.lean). This is unrefereed work by Alexander Stephen Donahue.

| Declaration | What would contradict the stated conclusion |
|---|---|
| `isMidpointReducible_iff_peels_empty_3` | A modular grid and set for which the hereditary and peeling predicates disagree |
| `reducible_F3_3_le_9` | A reducible set of at least ten points in C₃³ |
| `cap9Witness_exact` | A count different from nine, or a nonempty midpoint core in the specified witness |
| `noLine27_unconditional` | A reducible set of at least 27 points in C₃ × C₃ × C₉ |
| `c9_cube_shatter_222` | A reducible 223-point set in C₉³ together with the truth of `NoPlane76` |
| `torus_v3_shatter_74_243` | A positive m and a reducible set in $(\mathbb Z/(9m)\mathbb Z)^3$ with 243 times its size greater than 74(9m)³ together with the truth of `NoPlane76` |

The auxiliary declarations `strict_shatter_vs_ciracioglu` and `c5_2_witnesses_and_noncollinear_core` cover the exact numerical comparison and explicit examples in C₅². Their statements are outside the six comparator targets.

## The outstanding premise

A counterexample to `NoPlane76` is a reducible subset of C₃ × C₉ × C₉ with at least 76 points and exactly nine in each fibre over (0,0), (0,1), (1,0), (1,1) modulo three in the last two coordinates. Supply the coordinates and a complete legal deletion order. A counterexample to this premise alone would invalidate the proposed computational justification. The two implications could remain true.

The [seven-orbit program](verify_c3_c9_c9_7orbits.cpp) reports 251,666,838 compatible quadruples and zero surviving extensions. The [raw-coordinate auditor](audit_c3_c9_c9.cpp) checks 200 test cases and orbit zero only. The latter does not replay all seven orbits. Source hashes establish which implementation was supplied. They do not check its mathematics or execute the search.

The [companion verification](https://github.com/0thernes/erdos-142-frontier-dossier/tree/ac42fb1721d1c834c589015028378a1b15fb5640/lab/torus_plane76) uses a different reduction. Its [table proof](https://github.com/0thernes/erdos-142-frontier-dossier/tree/ac42fb1721d1c834c589015028378a1b15fb5640/lab/torus_plane76/extension) requires two inclusions. Its [core proof](https://github.com/0thernes/erdos-142-frontier-dossier/tree/ac42fb1721d1c834c589015028378a1b15fb5640/lab/torus_plane76/cross) requires one. Either route would suffice if its remaining coverage conditions were proved.
