# The Missing Thirteenth

[Play the three puzzles](https://danieil0.github.io/the-missing-thirteenth/) &nbsp; · &nbsp; [Read the proofs](The_Missing_Thirteenth.thy) &nbsp; · &nbsp; [Mathematical notes](docs/methodology.pdf)

[![A Tiny Post rabbit beside a red carton, and a gold bear beside a blue one. Which case would you pick?](demo/cover.svg)](https://danieil0.github.io/the-missing-thirteenth/)

You can buy 12 cases. Each holds the same 12 characters, one of each. You want both finishes of every character.

**A** gives you one random foil in every case. **B** gives you a 1 in 12 chance of an all-foil case. Otherwise the entire case is regular. Each purchase is independent.

Which would you buy?

<details>
<summary><b>Reveal the odds</b></summary>

| Goal after 12 cases | A · Guaranteed | B · All or nothing |
|---|---:|---:|
| Any foil | 100% | 64.80% |
| One favourite foil | 64.80% | 64.80% |
| All 24 versions | 0.00537% | 64.80% |

**B is over 12,000 times as likely to complete the set.** A single repeat spoils A's run. B needs just one case of each kind.

Give both factories the same sequence of tickets, drawn uniformly from 0 through 11. A makes the character named on each ticket foil. B makes every character foil on ticket zero.

If A completes the set, it must have drawn zero and a different ticket. Those two tickets complete B’s set. The reverse fails. Zero followed by eleven ones completes B but gives A just two different foils.

This coupling proves a strict advantage for every budget of two or more independent cases and at least three characters. [See the set inclusion and its strict witness.](Foil_Paradox.thy)

For 12 cases the common denominator is 12¹². A wins on the 12! permutations. B wins on 12¹² − 11¹² − 1 histories. The final subtraction rules out twelve all-foil cases, which leave you with no regulars.

</details>

## Two more experiments

**The last box** · You watched the first 11 boxes in a display open. None held the secret. Should you buy the last box or switch to a fresh display? [Conditional counts](Open_Case.thy)

**The audit** · Two factories pass every pairwise independence check. Can the chance of completing the set after three cases still differ? [Finite bijections on an odd-sized clock](Pairwise_Trap.thy)

The packing rules are fictional. The models describe equal-priced purchases with no trading or resale. Each experiment states its own assumptions about independence.

## Read the development

| Isabelle theory | Starting point |
|---|---|
| [Foil_Paradox](Foil_Paradox.thy) | `album_inclusion` compares both factories on the same tickets. |
| [Case_Model](Case_Model.thy) | `count_failures` partitions histories by the one missing design. |
| [Ticket_Factory](Ticket_Factory.thy) | `secret_law` counts secret replacements with unequal odds. |
| [Balanced_Cases](Balanced_Cases.thy) | `normalized_loss_bound` proves the best independent packing rule. |
| [Linked_Cases](Linked_Cases.thy) | `any_rational_rate` keeps individual odds fixed while varying completion from 0 to 100%. |
| [Pairwise_Trap](Pairwise_Trap.thy) | `all_pairs_pass` shows why inspecting two cases cannot settle the three-case question. |
| [Open_Case](Open_Case.thy) | `one_winning_ticket` explains what a known opening reveals. |
| [The_Missing_Thirteenth](The_Missing_Thirteenth.thy) | `twelve_thousand_fold` checks the comparison using integers. The final ML block audits the derivations. |

## Reproduce

Open [index.html](index.html) locally for the self-contained demo. All figures and cartons are drawn in SVG. Use **A**, **B** or **T** to predict, **R** to reveal, the arrow keys to change the goal and **Esc** to reset.

To check the formal development with Isabelle2023, run the following from the repository root.

```sh
isabelle build -j 1 -o threads=1 -D .
```

The [recorded check](verification.json) used the Isabelle2023 HOL heap and the Isabelle/ML theory loader on Windows. It checked all eight theories with proof skipping disabled. The 91 named results comprise 56 lemmas, 34 theorems and one corollary. The audit found no oracle dependencies among 130 static facts, which also include definitions and multi-part conclusions. The recorded run did not exercise the Scala launcher or ROOT parser.

For independent integer checks and to verify that the demo contains the current proofs, use Python 3.10 or later.

```sh
python checks/examples.py
python demo/build.py --check
```

Regenerate the offline page with `python demo/build.py`. Rebuild the cover art with `node demo/cover.cjs`. The demo and cross-checks are outside the formal proof.
