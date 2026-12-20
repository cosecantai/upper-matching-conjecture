Ancillary files for the paper

    "The upper matching conjecture for all but finitely many regular graphs"
    by Sidhartha Mani and Pranjal Mittal (Coresource AI, Inc.)

The ancillary material is a formal proof of the results in Lean 4 with Mathlib.

FILES

  README.md
      The statements proved, the layout of the development, the list of axioms used, the
      differences from the proofs in the paper, and the build instructions.

  UpperMatching.lean, UpperMatching/, lakefile.toml, lean-toolchain, lake-manifest.json
      The Lean development.

      UpperMatching/Statement.lean   the definitions in the statement of Theorem 1.1
                                     (IsMatchingOfSize, matchCount, blockGraph)
      UpperMatching/Basic.lean, Subgraph.lean, Block.lean
                                     the matching polynomial, the graph r K_{d,d} and its
                                     polynomial (1.1); Lemma 2.1
      UpperMatching/Perfect.lean     Proposition 2.2 (matchCount_perfect_le)
      UpperMatching/RealRoots.lean   Lemma 2.3
      UpperMatching/OneBlock.lean, UpperMatching/OneBlock/
                                     Lemmas 2.4 and 2.5, Proposition 2.6
      UpperMatching/Fourier.lean     Lemma 3.1
      UpperMatching/Interior/        Sections 3 and 4; Corollary 4.4 (localization) is in
                                     Interior/Localization.lean
      UpperMatching/Fixed/           Section 5; Theorem 5.1 (fixed_parameters) is in
                                     Fixed/FixedParameters.lean
      UpperMatching/Main.lean        Theorem 1.1 (upper_matching_of_large_order)

      README.md has the table of all files with the results of the paper they contain.

HOW TO REPRODUCE

  Install elan (the Lean toolchain manager); git is also needed.  Then, in the directory
  that contains lakefile.toml:

  lake exe cache get && lake build
      Checks the formal proof.  A few minutes after the compiled Mathlib has been downloaded.

  To list the axioms, put the following lines in a file Axioms.lean and run
  "lake env lean Axioms.lean":

      import UpperMatching
      #print axioms UpperMatching.upper_matching_of_large_order
      #print axioms UpperMatching.matchCount_perfect_le
      #print axioms UpperMatching.localization
      #print axioms UpperMatching.fixed_parameters

  Each line of the output must list exactly propext, Classical.choice and Quot.sound.
