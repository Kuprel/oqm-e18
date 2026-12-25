# E18 · Vienna 47: bipartite bound information exists, proved in Lean

**Status: proved in Lean 4.37.1 with Mathlib v4.37.1, with Lean's module system.** The Lean
statement is the whole of Theorem 1 of Pauwels, Gisin and Renner: zero secret-key rate and positive
intrinsic information. The package has 16 modules and about 3,000 lines, with no added axiom, no
`native_decide` and no `sorry` outside the statement file [Challenge.lean](lean/Challenge.lean).
[Audit.lean](lean/E18/Audit.lean) prints only `propext`, `Classical.choice` and `Quot.sound` for
`boundInformation_holds` and for the twelve theorems it rests on. The answer itself is not new: it is the theorem of Pauwels, Gisin and
Renner (2026). What is new here is the machine-checked proof, with some steps done differently.

## The question

Vienna problem 47 (OQM E18) asks whether there is *bound information*: a joint distribution
`P(x, y, z)` of Alice's, Bob's and Eve's symbols with these two properties.

* **It yields no secret key.** No public discussion between Alice and Bob extracts a secret key at
  any positive rate.
* **It costs secret key to make.** Its intrinsic information `I(X; Y ↓ Z)` is positive: no
  processing of Eve's symbol removes all of the conditional mutual information between Alice's and
  Bob's symbols. The intrinsic information bounds the information of formation from below (Renner
  and Wolf), so making the distribution costs secret key.

The quantum analogue, bound entanglement, has been known since 1998. Gisin and Wolf asked about the
classical analogue in 2000. Pauwels, Gisin and Renner answered it in 2026, in "Bipartite Bound
Information Exists" (arXiv:2607.25838 v2).

## The result

`E18.boundInformation_holds : boundInformation` ([lean/E18/Defs.lean](lean/E18/Defs.lean)): some
distribution has no positive secret-key rate (`secretRate`) and positive intrinsic information
(`intrinsicInfo`).

* **Discussions** (`Discussion`): the parties take turns for a fixed number of rounds, every message
  comes from one finite alphabet and is public, and each party has a private coin with arbitrary
  weights. Every protocol with finitely many rounds and finite message alphabets has this form,
  because a randomized strategy is a probability distribution over the finitely many deterministic
  ones.
* **Secret-key rate** (`secretRate`): keys of `⌊rn⌋` bits that disagree with probability at most
  `ε`, and that no test on Alice's key, the record and Eve's symbols tells from a uniform independent
  key with advantage more than `ε`. Strong secrecy implies this criterion (Pinsker's inequality), and
  weak secrecy gives the same rates as strong secrecy (Maurer and Wolf), so excluding every positive
  rate here excludes it under the usual definitions.
* **Intrinsic information** (`intrinsicInfo`): the infimum, over channels from Eve's symbol to
  finite alphabets of every size, of the conditional mutual information `I(X; Y | Z̄)` in nats
  (`condMutualInfo`). Christandl, Renner and Wolf showed that outputs of size `|Z|` already reach the
  infimum over all channels.

The statement grew out of section 29 of `lean/math/ViennaTargets.lean`, a list of Lean targets for
the Vienna problems in the author's quantum library, written before the proof and not yet published.
That target assumed uniform coins and stated the cost as "no channel makes `X` and `Y` conditionally
independent". After the first proof, on 24 December 2026, the statement was widened to coins with
arbitrary weights and to positive intrinsic information, and the proof was extended. The witness is
the distribution of Table I of Pauwels, Gisin and Renner, in units of 1/36:

| `(x, y)` | `z = 0` | `z = 1` | `z = ⊥` |
|---|---|---|---|
| `(0, 0)` | 5 | 0 | 5 |
| `(0, 1)` | 2 | 2 | 4 |
| `(1, 0)` | 2 | 2 | 4 |
| `(1, 1)` | 0 | 5 | 5 |

## How the proof goes

A latent bit `L` explains the table. `P(L = 1 | x, y)` is `0`, `1/2`, `1/2`, `1` for `(x, y)` =
`(0,0)`, `(0,1)`, `(1,0)`, `(1,1)`. Eve's symbol is `L` sent through a binary erasure channel with
erasure probability 1/2.

**Positive intrinsic information** ([Intrinsic.lean](lean/E18/Intrinsic.lean),
`intrinsicInfo_pos`). Every channel of Eve leaves at least `10⁻⁹` nats of `I(X; Y | Z̄)`. Take a
channel output `w` with weights `a, b, c` on Eve's symbols `0, 1, ⊥`, and let `u = a + c`,
`v = b + c`. The slice of the table at `w` is `(5u, 2(u + v); 2(u + v), 5v)/36`, with determinant
`δ = (4u − v)(4v − u)/1296` and total `S = (u + v)/4`.

1. **One entry:** `p log(p/q) ≥ (p − q) + (p − q)²/(4M)` for `0 ≤ p, q ≤ M` (`kl_term`). It follows from
   `log(p/q) = 2 log(√p/√q) ≥ 2(1 − √q/√p)`.
2. **One slice:** each entry differs from the product of its marginals by `±δ/S`, so summing the four
   entries gives a mutual information of at least `δ²/S³` (`mi_four`).
3. **One output:** if `9c > 2(u + v)`, both factors of `δ` exceed `c/2`, and then
   `δ²/S³ ≥ (9c − 2(u + v))/10⁹` (`out_bound`). Otherwise the right side is not positive.
4. **All outputs:** summing over `w`, `∑ (9c − 2(u + v)) = 9 − 2 · (2 + 2) = 1`.

This is a quantitative form of the elementary fact that Eve cannot make `x` and `y` independent
(`not_explainedByEve` in [Source.lean](lean/E18/Source.lean)). An output with `δ = 0` has `v = 4u` or
`u = 4v`, hence `9c ≤ 2(u + v)`, and the outputs cannot all be of that kind.

**No key.** Pauwels, Gisin and Renner add an auxiliary bit `J`: the same `L` sent through a binary
symmetric channel with crossover 1/5. Given `J`, Alice's and Bob's bits are independent
(`decouple`). Suppose a discussion of `n` symbols produced keys `K` (Alice) and `K'` (Bob) of
`log |K| = ⌊rn⌋ log 2` nats, with error and secrecy at most 1/8. Let `H` be the public record, `Zⁿ`
Eve's symbols and `Jⁿ` the auxiliary bits. Then:

1. **Secrecy** ([Cont.lean](lean/E18/Cont.lean), [Bridge.lean](lean/E18/Bridge.lean)):
   `H(K | Zⁿ, H) ≥ (7/8) log |K| − log 2`. The definition's secrecy is a distance from a uniform,
   independent key, so a continuity bound for conditional entropy converts it.
2. **Eve's erasure channel is less noisy than the symmetric channel**
   ([Bsc.lean](lean/E18/Bsc.lean), [Single.lean](lean/E18/Single.lean),
   [Tensor.lean](lean/E18/Tensor.lean)): `H(K | Zⁿ, H) ≤ H(K | Jⁿ, H)`. For one use,
   `I(A; Z | C) = ½ I(A; L | C)` (erasure) and `I(A; J | C) ≤ (3/5)² I(A; L | C)`, which is the
   strong data-processing inequality of the symmetric channel. Its proof is Jensen's inequality for
   the convex function `h(1/5 + 3x/5) − (9/25) h(x)`. Since `9/25 < 1/2`, the comparison holds. A
   hybrid argument extends it to `n` uses, one coordinate at a time.
3. **The keys are independent given `Jⁿ` and the record**
   ([Protocol.lean](lean/E18/Protocol.lean)): `H(K | Jⁿ, H) = H(K | K', Jⁿ, H) ≤ H(K | K')`. Given
   `Jⁿ`, the source is a product of a function of Alice's data and a function of Bob's. Public
   discussion keeps that product form, because the event "the record is `h`" is a rectangle.
4. **Correctness** ([Fano.lean](lean/E18/Fano.lean)): `H(K | K') ≤ (1/8) log |K| + log 2`, by
   Fano's inequality.

Together these give `(3/4) log |K| ≤ 2 log 2`, which fails once `⌊rn⌋ ≥ 3`
([Main.lean](lean/E18/Main.lean)). The entropy toolkit used throughout is
[Info.lean](lean/E18/Info.lean): finite probability spaces, laws, entropy, conditional entropy and
conditional mutual information, with Gibbs' inequality and strong subadditivity.

### Compared with the paper

* The paper compares key rates through the less-noisy relation, citing Gohari, Günlü and Kramer, and
  proves the tensorization with Csiszár's sum identity. Here the comparison is applied inside the
  protocol to the key and the record, and tensorized by a hybrid argument.
* The paper ends with Maurer's bound `S(X; Y ‖ J) ≤ I(X; Y | J) = 0`. Here that step is the
  rectangle argument of step 3.
* The Lean target's secrecy is distance-based, so it adds the continuity step 1, which Appendix A
  of the paper mentions.
* The model of discussion (`Discussion`: private coins with arbitrary weights, alternating turns,
  one finite message alphabet) is not the paper's formulation, but every protocol with finite
  message alphabets fits it, and the proof works directly in it.
* Positive intrinsic information is proved with an explicit lower bound, `10⁻⁹` nats, which is far
  from sharp but enough.

## Files

| Module | Content |
|---|---|
| [Defs](lean/E18/Defs.lean) | the statement |
| [Info](lean/E18/Info.lean) | entropy on finite probability spaces |
| [Fano](lean/E18/Fano.lean) | Fano's inequality |
| [Cont](lean/E18/Cont.lean) | a nearly uniform key has nearly full conditional entropy |
| [Source](lean/E18/Source.lean) | the distribution, the latent bit, `decouple`, `not_explainedByEve` |
| [Intrinsic](lean/E18/Intrinsic.lean) | positive intrinsic information |
| [Bsc](lean/E18/Bsc.lean) | convexity and the 9/25 contraction |
| [Single](lean/E18/Single.lean) | erasure channel less noisy than the symmetric channel |
| [Tensor](lean/E18/Tensor.lean) | the same for `n` uses |
| [Model](lean/E18/Model.lean) | the probability space of one discussion |
| [Protocol](lean/E18/Protocol.lean) | keys independent given `Jⁿ` and the record |
| [Bridge](lean/E18/Bridge.lean) | from `Discussion.mean` to the probability space |
| [Main](lean/E18/Main.lean) | `no_key`, `boundInformation_holds` |
| [Challenge](lean/Challenge.lean) | the definitions of Defs and the theorem, with `sorry` |
| [Solution](lean/Solution.lean) | imports Main, which proves the theorem |
| [Audit](lean/E18/Audit.lean) | prints the axioms of the main theorems |

## Build

With Lean 4.37.1 (via [elan](https://github.com/leanprover/elan); `lean/lean-toolchain` selects it),
run in `lean/`:

```sh
lake exe cache get
lake build
lake comparator
```

`lake-manifest.json` pins Mathlib at tag v4.37.1 (commit `58f6e1ab`). `lake build` builds every
module, `Audit` included, and Audit.lean prints the axioms of the main theorem and of the twelve
theorems it rests on. `lake comparator`, configured by [lean/comparator.json](lean/comparator.json),
checks that the theorem of [Challenge.lean](lean/Challenge.lean), which imports only Mathlib, is
proved with the same statement and the same definitions by the package, using only the standard
axioms; `lake comparator --paranoid` also runs the other kernels shipped with Lean. The output of a
fresh build is recorded in [output/audit.txt](output/audit.txt).

Without lake, `lean/build.sh` builds the package with plain `lean` against a prebuilt Mathlib
v4.37.1, with warnings counted as errors (except the intended `sorry` of Challenge.lean), and then
replays each module in the kernel with `leanchecker`; set `LEAN` to a Lean 4.37.1 binary and `PKG`
to a directory of built lake packages. Its default paths are those of the author's build machine.

The first proof's modules were written by agents in parallel against fixed statements. Afterwards
each statement was compared with its stub, and none had changed. That proof was first written for
Lean 4.33.0 and then ported to Lean 4.37.1 and the module system; the port changed no statement.
Widening the statement to arbitrary coin weights changed only the weights in Model, Protocol and
Bridge; Intrinsic was added for the intrinsic information.

The `lean/` directory follows the layout of the [Palomar](https://palomar-registry.org) registry:
Challenge.lean, Solution.lean, comparator.json and [formalization.yaml](lean/formalization.yaml),
which records the sources, the authorship and the AI use.

## Credits

The distribution and the strategy of the proof are due to Pauwels, Gisin and Renner. The question is
due to Gisin and Wolf (2000), building on Maurer's secret-key agreement by public discussion (1993)
and on intrinsic information (Maurer and Wolf, 1999). The strong data-processing inequality goes
back to Ahlswede and Gács (1976), and less noisy channels to Körner and Marton (1977).

## License

[Apache License 2.0](LICENSE).
