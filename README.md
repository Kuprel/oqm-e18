# E18 · Vienna 47: bipartite bound information exists, proved in Lean

**Status: proved in Lean 4.37.1 with Mathlib v4.37.1, with Lean's module system.** The Lean
statement is that the distribution of Table I of Pauwels, Gisin and Renner has zero secret-key rate,
positive intrinsic information and positive information of formation, under the standard
definitions, and hence that bound information exists, which is what Vienna problem 47 asks. This is
their Theorem 1, including the general inequality `I(X; Y ↓ Z) ≤ I_form(X; Y | Z)` of Renner and
Wolf that the paper cites, which is proved here for every distribution. Protocols may use any
private randomness; the secret-key rate is zero under distance-based, strong and weak secrecy; and
the intrinsic information is positive for channels to finite alphabets and to arbitrary measurable
spaces. No theorem from the literature is assumed to connect these definitions: each is proved in
Lean. The package has 27 modules and about 6,300 lines, with no added axiom, no
`native_decide` and no `sorry` outside the statement file [Challenge.lean](lean/Challenge.lean).
[Audit.lean](lean/E18/Audit.lean) prints only `propext`, `Classical.choice` and `Quot.sound` for
the three main theorems and for the twenty-seven theorems they rest on. The answer itself is not new: it is the theorem of Pauwels, Gisin and
Renner (2026). What is new here is the machine-checked proof, with some steps done differently.

## The question

Vienna problem 47 (OQM E18) asks whether there is *bound information*: a joint distribution
`P(x, y, z)` of Alice's, Bob's and Eve's symbols with these two properties.

* **It yields no secret key.** No public discussion between Alice and Bob extracts a secret key at
  any positive rate.
* **It costs secret key to make.** Its information of formation `I_form(X; Y | Z)` is positive:
  Alice and Bob cannot make it by public discussion, in Eve's presence, without spending secret key
  at a positive rate. Gisin and Wolf, and Renner and Wolf (Definition 3), state this through the
  intrinsic information `I(X; Y ↓ Z)`, which bounds `I_form` from below: no processing of Eve's
  symbol removes all of the conditional mutual information between Alice's and Bob's symbols. Both
  are proved positive here.

The quantum analogue, bound entanglement, has been known since 1998. Gisin and Wolf asked about the
classical analogue in 2000. Pauwels, Gisin and Renner answered it in 2026, in "Bipartite Bound
Information Exists" (arXiv:2607.25838 v2).

## The result

Three theorems, with the definitions of [lean/E18/Defs.lean](lean/E18/Defs.lean):

* `E18.tableI_isBoundInformation : IsBoundInformation tableI`: the distribution of Table I of
  Pauwels, Gisin and Renner has no positive secret-key rate, under each of three definitions,
  positive intrinsic information, under each of two, and positive information of formation. This
  is their Theorem 1.
* `E18.boundInformation_holds : boundInformation`: some distribution does, which is what Vienna
  problem 47 asks.
* `E18.intrinsicInfo_le_formationCost : intrinsicInfo P ≤ log 2 · formationCost P` for every
  distribution `P`: the intrinsic information (in nats) bounds the information of formation (in
  bits) from below. This is Theorem 5 of Renner and Wolf (EUROCRYPT 2003), which the paper cites.

The definitions:


* **Protocols** (`Protocol`): Alice and Bob see `n` samples of `(X, Y)`. Each has private
  randomness drawn from an arbitrary probability space, independent of the other's and of the
  source. They take turns, Alice first, for any finite number of rounds; every message is a symbol
  of one finite alphabet and is public. Each message, and each party's final key, depends on the
  party's samples, its randomness and the messages so far, measurably in the randomness. This is
  the model of Maurer and of Ahlswede and Csiszár, with the finite alphabets of the paper's
  Appendix A.
* **Secret-key rate.** A rate `r > 0` (bits per sample) is achievable if for every `ε > 0` and all
  large `n` some protocol gives keys in a set of size `L` with `log₂ L ≥ n(r − ε)`, that disagree
  with probability at most `ε` and are secret in one of these senses:
  * `secretRate`: no test on Alice's key, the record and Eve's symbols tells it from a key uniform
    on the set and independent of them with advantage more than `ε` (distance-based, composable
    secrecy);
  * `strongSecretRate`: `log L − H(K_A) ≤ ε` and `I(K_A; Zⁿ, F) ≤ ε`, where `F` is the public
    record. This is the paper's own definition (Appendix A);
  * `weakSecretRate`: `log L − H(K_A) ≤ εn` and `I(K_A; Zⁿ, F) ≤ εn`, and for each `ε` only *some*
    block length `n`, not all large ones. This is the weak definition exactly as Gohari, Günlü and
    Kramer state it ("given any δ > 0, there is an (n, δ) code"). Measuring the rate by `H(K_A)/n`
    instead of `log₂ L / n` only makes it harder to achieve, since `H(K_A) ≤ log L`.

  `IsBoundInformation` says that no positive rate is achievable under any of the three, that is,
  `S(X; Y ‖ Z) = 0` under each definition. Strong secrecy implies weak secrecy
  (`weak_of_strong`), so the weak case is the strongest of the two mutual-information statements.
  A protocol whose key set has more than `2^{n(r−ε)}` elements is allowed, so a sequence of
  protocols with liminf rate `r`, as in the paper, gives every rate below `r` here.
* **Intrinsic information**: the infimum, over Eve's channels `Z → Z̄`, of the conditional mutual
  information `I(X; Y | Z̄)` in nats. `intrinsicInfo` takes channels to finite alphabets of every
  size (`condMutualInfo`); `intrinsicInfoGen` takes channels to arbitrary measurable spaces, with
  the conditional law of `(X, Y)` given `Z̄ = w` read off the Radon–Nikodym densities of the slices
  with respect to the law of `Z̄` (`condMutualInfoGen`).
* **Information of formation** (`formationCost`, Definition 5 of Renner and Wolf): the infimum of
  the rates `r ≥ 0` (bits per sample) at which the distribution can be formed (`formable`). For
  every `ε > 0` and all large `N`, a protocol (`FormProtocol`) in which Alice and Bob both know a
  uniform key of `⌊rN⌋` bits, have private randomness from arbitrary probability spaces and
  discuss in public as above, ends with `N` symbols for each party, such that no test tells their
  symbols and the public record from `N` samples of `(X, Y)` together with a record that Eve
  simulates from her `N` samples of `Z` (`Simulator`, with its own randomness), with advantage more
  than `ε`. Renner and Wolf ask for a coupling: `Xᴺ, Yᴺ, Zᴺ` distributed as `N` samples, the record
  `C` obtained from `Zᴺ` through a channel, and `Pr[(X', Y', C) = (Xᴺ, Yᴺ, C)] ≥ 1 − ε`. A coupling
  bounds the advantage of every test by its failure probability, so their condition implies the
  one here, and `formationCost` is at most theirs for protocols of this form. Messages are symbols
  of one finite alphabet and the parties take turns, as in the key-rate definitions.

None of the bridges that usually connect such definitions is assumed: the reduction of general
private randomness to finite coins, zero rate under weak secrecy (which would otherwise come from
Maurer and Wolf's equivalence of weak and strong secrecy), and the bound for channels to arbitrary
spaces (which would otherwise come from Christandl, Renner and Wolf's reduction to outputs of size
`|Z|`) are all proved in Lean. Pinsker's inequality is not needed either, since strong secrecy is a
case of its own.

The statement grew out of section 29 of `lean/math/ViennaTargets.lean`, a list of Lean targets for
the Vienna problems in the author's quantum library, written before the proof and not yet published.
That target assumed uniform coins, used only the distance-based secrecy, and stated the cost as "no
channel makes `X` and `Y` conditionally independent". After the first proof, on 24 December 2026,
the statement was widened, in two steps, to the one above: first to coins with arbitrary weights
and positive intrinsic information over finite channels, then to arbitrary private randomness,
strong and weak secrecy, channels to arbitrary measurable spaces, key sets of any size and the
Table I distribution named in the statement. The proof was extended each time. The witness is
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

**Channels to arbitrary spaces** ([IntrinsicGen.lean](lean/E18/IntrinsicGen.lean),
`intrinsicInfoGen_pos`). Let `m` be the law of the output and `g_e = dκ_e/dm` the density of the
output law on Eve's symbol `e`. The slice of `(x, y)` has density `∑_e P(x, y, e) g_e`, so at
almost every output the integrand is the mutual information of one slice with weights
`a, b, c = g_0, g_1, g_⊥`, and step 3 bounds it below by `(9c − 2(u + v))/10⁹`. Each `g_e`
integrates to 1, so the bound integrates to `10⁻⁹` again. The integrand is at most four times the
total density in absolute value, so it is integrable.

This is a quantitative form of the elementary fact that Eve cannot make `x` and `y` independent
(`not_explainedByEve` in [Source.lean](lean/E18/Source.lean)). An output with `δ = 0` has `v = 4u` or
`u = 4v`, hence `9c ≤ 2(u + v)`, and the outputs cannot all be of that kind.

**No key.** Pauwels, Gisin and Renner add an auxiliary bit `J`: the same `L` sent through a binary
symmetric channel with crossover 1/5. Given `J`, Alice's and Bob's bits are independent
(`decouple`). Suppose a discussion of `n` symbols produced keys `K` (Alice) and `K'` (Bob) of
`log |K| ≥ n(r − ε) log 2` nats, with error and secrecy at most `ε ≤ 1/8`. Let `H` be the public record, `Zⁿ`
Eve's symbols and `Jⁿ` the auxiliary bits. Then:

1. **Secrecy** ([Cont.lean](lean/E18/Cont.lean), [Bridge.lean](lean/E18/Bridge.lean)):
   `H(K | Zⁿ, H) ≥ (1 − ε) log |K| − log 2`. The definition's secrecy is a distance from a uniform,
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
4. **Correctness** ([Fano.lean](lean/E18/Fano.lean)): `H(K | K') ≤ ε log |K| + log 2`, by
   Fano's inequality.

Together these give `(3/4) log |K| ≤ 2 log 2`, which fails once `n(r − ε) ≥ 3`
([Main.lean](lean/E18/Main.lean)).

**Mutual-information secrecy** ([Weak.lean](lean/E18/Weak.lean), `no_key_weak`). Under weak
secrecy with defect `εn`, `H(K | Zⁿ, H) = H(K) − I(K; Zⁿ, H) ≥ log |K| − 2εn` directly, with no
continuity step. Since the block length need not be large, step 4 uses a sharp form of Fano's
inequality (`fano_sharp`): guessing Alice's key as Bob's with weight `1 − t` gives
`H(K | K') ≤ ε(log |K| − log t) − log(1 − t)` for any `0 < t < 1`. Steps 2 to 4 then give
`(1 − ε) log |K| ≤ 2εn − ε log t − log(1 − t)`. With `ε = s²` and `t = s` for small `s`, the right
side is at most `4ns`, while `log |K| ≥ n(r − ε) log 2`, so this fails for every `n ≥ 1`.

**Arbitrary private randomness** ([Reduce.lean](lean/E18/Reduce.lean), `mean_toDisc`). In a
protocol with `R` rounds, everything a party does is fixed by its *profile*: its next message and
its key for each of its inputs and each record of length at most `R`. There are finitely many
profiles, so the law of a party's profile is a coin with finitely many faces. The discussion that
plays these two coins has exactly the same means as the protocol, so the proof above, written for
such discussions (`Discussion`, [Finite.lean](lean/E18/Finite.lean)), applies to every protocol. The entropy toolkit used throughout is
[Info.lean](lean/E18/Info.lean): finite probability spaces, laws, entropy, conditional entropy and
conditional mutual information, with Gibbs' inequality and strong subadditivity.

**Intrinsic information bounds the information of formation** ([Form.lean](lean/E18/Form.lean),
`intrinsicInfo_le_formationCost`). This follows Renner and Wolf's proof of their Theorem 5, with
the coupling replaced by tests. Take a protocol that forms `N` samples from a key uniform on
`K = 2^⌊rN⌋` values, with advantage at most `ε`.

1. **Finite randomness** ([FormReduce.lean](lean/E18/FormReduce.lean)): as for key agreement, each
   party's behaviour is fixed by a finite profile, so the protocol has the means of one with finite
   coins (`mean_toFormDisc`); Eve's simulator, cut to records of the protocol's length, is a
   channel with finitely many outputs (`Simulator.exists_channel`).
2. **The key is the only source of correlation** ([FormBound.lean](lean/E18/FormBound.lean),
   `FormDisc.cmi_le`): `I(X'; Y' | C) ≤ log K` for the outputs and the record. Before any message,
   `I((k, i); (k, j)) = H(k) ≤ log K` for the key `k` and the coins `i, j`, and no message raises
   the conditional mutual information of the two parties' views given the record so far.
3. **Continuity** ([FormCont.lean](lean/E18/FormCont.lean), `cmi_le_of_tests`): if no test tells
   two laws of `(X, Y, C)` apart with advantage more than `ε`, their conditional mutual
   informations differ by at most `ε log |X| + 2 log 2`. Here `|X| = xᴺ`.
4. **Superadditivity** ([FormSuper.lean](lean/E18/FormSuper.lean), `cmi_ideal_ge`): for `N`
   samples and any channel `C̄` from `Zᴺ`, `I(Xᴺ; Yᴺ | C̄) ≥ N · I(X; Y ↓ Z)`.
5. **Assembly** ([Form.lean](lean/E18/Form.lean)): together,
   `N · I(X; Y ↓ Z) ≤ ⌊rN⌋ log 2 + εN log x + 2 log 2`. Dividing by `N` and letting `N` grow and `ε`
   shrink gives `I(X; Y ↓ Z) ≤ r log 2` for every achievable rate `r`. Some rate is achievable
   ([FormExists.lean](lean/E18/FormExists.lean), `formable_card`): Alice draws both parties'
   symbols and sends Bob's under a one-time pad, which uses `y` bits per sample and which Eve
   simulates with a uniform message. So the bound passes to the infimum.

With `intrinsicInfo_pos`, this gives `formationCost tableI > 0` (`tableI_isBoundInformation`).

### Compared with the paper

* The paper compares key rates through the less-noisy relation, citing Gohari, Günlü and Kramer, and
  proves the tensorization with Csiszár's sum identity. Here the comparison is applied inside the
  protocol to the key and the record, and tensorized by a hybrid argument.
* The paper ends with Maurer's bound `S(X; Y ‖ J) ≤ I(X; Y | J) = 0`. Here that step is the
  rectangle argument of step 3.
* The Lean target's secrecy is distance-based, so it adds the continuity step 1, which Appendix A
  of the paper mentions.
* The paper takes the usual equivalences of secrecy definitions from the literature (Appendix A).
  Here each definition is stated and proved separately, and general private randomness is reduced
  to finite coins in Lean.
* Positive intrinsic information is proved with an explicit lower bound, `10⁻⁹` nats, which is far
  from sharp but enough.
* The paper cites Renner and Wolf for `I(X; Y ↓ Z) ≤ I_form(X; Y | Z)`. Here it is proved, with
  their coupling condition replaced by a bound on the advantage of tests (see the definitions).

## Files

| Module | Content |
|---|---|
| [Defs](lean/E18/Defs.lean) | the statement |
| [Finite](lean/E18/Finite.lean) | discussions with finite coins, used by the proof |
| [Reduce](lean/E18/Reduce.lean) | every protocol has the means of a discussion with finite coins |
| [Info](lean/E18/Info.lean) | entropy on finite probability spaces |
| [Fano](lean/E18/Fano.lean) | Fano's inequality |
| [Cont](lean/E18/Cont.lean) | a nearly uniform key has nearly full conditional entropy |
| [Source](lean/E18/Source.lean) | the distribution, the latent bit, `decouple`, `not_explainedByEve` |
| [Intrinsic](lean/E18/Intrinsic.lean) | positive intrinsic information, finite channels |
| [IntrinsicGen](lean/E18/IntrinsicGen.lean) | positive intrinsic information, channels to measurable spaces |
| [Bsc](lean/E18/Bsc.lean) | convexity and the 9/25 contraction |
| [Single](lean/E18/Single.lean) | erasure channel less noisy than the symmetric channel |
| [Tensor](lean/E18/Tensor.lean) | the same for `n` uses |
| [Model](lean/E18/Model.lean) | the probability space of one discussion |
| [Protocol](lean/E18/Protocol.lean) | keys independent given `Jⁿ` and the record |
| [Bridge](lean/E18/Bridge.lean) | from `Discussion.mean` to the probability space |
| [Weak](lean/E18/Weak.lean) | sharp Fano inequality; key entropy and leakage as entropies; the weak-secrecy bound |
| [FormFin](lean/E18/FormFin.lean) | formation protocols with finite coins; the ideal law of `N` samples and a channel |
| [FormReduce](lean/E18/FormReduce.lean) | every formation protocol and simulator has finite means |
| [FormBound](lean/E18/FormBound.lean) | `I(X'; Y' \| C) ≤ log K` for a formation protocol |
| [FormCont](lean/E18/FormCont.lean) | continuity of conditional mutual information under tests |
| [FormSuper](lean/E18/FormSuper.lean) | `I(Xᴺ; Yᴺ \| C̄) ≥ N · I(X; Y ↓ Z)` |
| [FormExists](lean/E18/FormExists.lean) | every distribution can be formed (one-time pad) |
| [Form](lean/E18/Form.lean) | `intrinsicInfo_le_formationCost` |
| [Main](lean/E18/Main.lean) | `no_key`, `no_key_weak`, `weak_of_strong`, `tableI_isBoundInformation`, `boundInformation_holds` |
| [Challenge](lean/Challenge.lean) | the definitions of Defs and the three theorems, with `sorry` |
| [Solution](lean/Solution.lean) | imports Main, which proves them |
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
module, `Audit` included, and Audit.lean prints the axioms of the three main theorems and of the
twenty-seven theorems they rest on. `lake comparator`, configured by
[lean/comparator.json](lean/comparator.json), checks that the three theorems of
[Challenge.lean](lean/Challenge.lean), which imports only Mathlib, are proved with the same
statements and the same definitions by the package, using only the standard axioms; `lake comparator --paranoid` also runs the other kernels shipped with Lean. The output of a
fresh build is recorded in [output/audit.txt](output/audit.txt).

Without lake, `lean/build.sh` builds the package with plain `lean` against a prebuilt Mathlib
v4.37.1, with warnings counted as errors (except the intended `sorry` of Challenge.lean), and then
replays each module in the kernel with `leanchecker`; set `LEAN` to a Lean 4.37.1 binary and `PKG`
to a directory of built lake packages. Its default paths are those of the author's build machine.

The first proof's modules were written by agents in parallel against fixed statements. Afterwards
each statement was compared with its stub, and none had changed. That proof was first written for
Lean 4.33.0 and then ported to Lean 4.37.1 and the module system; the port changed no statement.
Widening the statement to arbitrary coin weights changed only the weights in Model, Protocol and
Bridge; Intrinsic was added for the intrinsic information. The second widening moved `Discussion`
from Defs to Finite, let keys range over a set of any size, and added Reduce, Weak and
IntrinsicGen; of the earlier proofs only `no_key` changed, to keys of any size. On 25 December 2026
the information of formation was added to Defs, with the seven Form modules and the third theorem;
`tableI_isBoundInformation` gained one conjunct and no earlier proof changed.

The `lean/` directory follows the layout of the [Palomar](https://palomar-registry.org) registry:
Challenge.lean, Solution.lean, comparator.json and [formalization.yaml](lean/formalization.yaml),
which records the sources, the authorship and the AI use.

## Credits

The distribution and the strategy of the proof are due to Pauwels, Gisin and Renner. The question is
due to Gisin and Wolf (2000), building on Maurer's secret-key agreement by public discussion (1993)
and on intrinsic information (Maurer and Wolf, 1999). The information of formation and the
inequality `I(X; Y ↓ Z) ≤ I_form(X; Y | Z)` are due to Renner and Wolf (2003). The strong data-processing inequality goes
back to Ahlswede and Gács (1976), and less noisy channels to Körner and Marton (1977).

## License

[Apache License 2.0](LICENSE).
