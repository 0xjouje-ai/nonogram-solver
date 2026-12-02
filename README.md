[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/0xjouje-ai/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/0xjouje-ai/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

# Nonogram solver

A nonogram (paint-by-numbers) solver written for the [make.fun bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202) "Build the best nonogram solver, 2 December 2026".

`main.ts` (Node 22, no dependencies) answers a whole set of 10 puzzles in one
run, within a single 60-second wall budget: it reads each instance from
`/input/<id>/puzzle.txt` and writes `/output/<id>/solution.txt`.

## How it works

- **Exact line solving.** Each row and column is solved exactly with a dynamic
  program over its block placements (prefix/suffix feasibility tables), so
  every cell that is the same in all consistent placements of a line is
  forced. Lines are propagated to a fixed point with a queue that only
  re-solves lines touching a changed cell.
- **Probing.** Before branching, every unknown cell in the most constrained
  lines is tried both ways with propagation; when one value contradicts, the
  other is forced. A full probing pass runs at the root, where it pays most.
- **Search.** When propagation and probing stall, the solver branches on the
  placements of the line with the fewest consistent placements (smallest
  branching factor), falling back to single-cell branching. The search is
  depth-first with deterministic work budgets (node counts and line-solve
  counts), never the wall clock, so two runs on the same set write identical
  bytes.

## Local check

With the bounty kit unpacked, from inside the kit directory:

```
node cli/makefun.mjs grade-local --kit . --bot <path-to-this-repo>
```

Practice set score: **600,000** (6 of 10 instances solved; the house baseline
line-guess 1.0.0 scores 200,000 on the same set).

## License

MIT — see [LICENSE](LICENSE).
