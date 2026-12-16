module

public import Erdos734PurdyNecessary.Statement
public import Erdos734PurdyNecessary.Proof

/-!
# Necessary conditions for the Erdős–Purdy problem (Erdős #734)

`Erdos734PurdyNecessary.statement` says that in every non-trivial pairwise balanced design on `n`
points in which every block size occurs at most `C √n` times, for large `n`, every block has at
most `((3/2)(C/3)^{1/3} + ε) √n` points and every point lies on at least `((3/C)^{1/3} - ε) √n`
blocks. `Erdos734PurdyNecessary.necessary_conditions` in `Erdos734PurdyNecessary/Proof.lean` is
its proof.
-/
