# The first player changes the domatic game number by at most one

**Conjecture.** Sean English and London Swan, *On the Domatic Game* (arXiv:2603.13522v1, 13 March 2026), [Conjecture 3.8](https://arxiv.org/html/2603.13522#S3.SS2), assert that the domatic game numbers when Alice and Bob start differ by no more than one.

The domatic game, on a nonempty finite simple graph, alternately assigns a color to a previously uncolored vertex. At the end, Alice wins if every color class dominates the graph. For either initial turn, the game number is the largest palette size Alice can win.

## Proof

The following simulation works with one extra auxiliary color. Call it the burn color. The actual game uses the other colors.

**Simulation invariant.** The next player is the same on the actual and auxiliary boards. Exactly one auxiliary-colored vertex remains uncolored in the actual game: the ghost, painted with the burn color. Every other vertex is either colored on both boards or uncolored on both. If an auxiliary vertex has a retained color, it has that same color in the actual game. We may allow any number of vertices with the auxiliary burn color that have an arbitrary actual color.

On actual Bob's move at a non-ghost vertex, copy him on the auxiliary board: that vertex is also auxiliary-uncolored, and his color is retained. If he plays at the ghost, make his auxiliary move on any remaining auxiliary-uncolored vertex, painting it with the burn color; that vertex becomes the ghost. The old ghost was burnt and can therefore receive any actual color. On Alice's move, apply her auxiliary winning strategy, and copy the resulting vertex and color on the actual board, substituting any retained color if the auxiliary color is burn. The vertex is not the ghost, since an auxiliary move must take an auxiliary-uncolored vertex. These steps preserve the invariant. Once the auxiliary board is complete, each auxiliary retained color dominates, so the same is true on the actual board, regardless of its last move. One can also stop the simulation as soon as all auxiliary colors already dominate. If no legal auxiliary move exists for Bob, the auxiliary winning strategy is already at a winning terminal position.

For the transfer from an Alice-start auxiliary strategy to a Bob-start actual game, run Alice's auxiliary opening by itself. Burn its color and make its vertex the ghost. Now both next turns are Bob's.

For the transfer from a Bob-start auxiliary strategy to an Alice-start actual game, first choose an arbitrary legal *virtual Bob opening*. Determine Alice's auxiliary response from her winning strategy. Burn the response's color and make its vertex the ghost. The actual Alice opening now uses the virtual Bob opening vertex, with the virtual Bob opening color if retained, and any retained color otherwise. Both next turns are Bob's, and the invariant holds. If the auxiliary game has already reached a win after its virtual Bob opening, there is no losing case to consider: this can only happen on the empty graph, or when there is at most one relevant color. In the transfer we start with at least two auxiliary colors and a nonempty graph, so a win after a single move is impossible.

Thus an auxiliary (k+1)-color win with either player starting gives an actual (k)-color win with the other player starting, for every k ≥ 1. Single-color games are wins for Alice regardless of the starter. Taking the largest winning palette sizes proves the conjecture.

## Verification and novelty scope

The formalization uses Mathlib's SimpleGraph, an actual coloring as a function into an Option palette, and an inductive winning-strategy tree whose terminal positions must be full boards. Its internal proof uses an early-terminal version and proves this equivalent to full play by induction on uncolored vertices: extra assignments never destroy a dominating color class. The simulation operates on every legal Bob move and the proof of the reverse-start transfer includes its own initialization. No computation is used as a proxy for the proof.

The literature search included the arXiv identifier, both authors, the exact conjecture number and an exact statement search, and searched for the key virtual-vertex and discarded-color mechanism. Both supplied Github repositories were checked using their untruncated recursive trees and readmes at f8bsd9yqgp-maker/Solved-conjectures- commit 46daf20c8ecab3b3e8a355cfe79c477c36638b47 and 1337isnot1337/solved-conjectures commit f80374b50ee926c3324ab5b2e51ea6b87f142292. An open-problem index entry surfaced, but no prior resolution did. This is a negative search result, not a priority guarantee.

## Reproduce

Use Lean 4.19.0 and mathlib v4.19.0. Set LEAN_RESEARCH_ROOT to the directory holding lean-4.19.0-linux and a built mathlib-v4.19.0, and run ./rebuild.sh. The pinned run printed the axiom closure for DomaticOrder.domatic_game_number_first_player in LEAN-AUDIT.txt. On an empty graph no largest positive winning palette exists, so the paper’s game number is defined as a maximum on nonempty graphs.
