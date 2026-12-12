theory The_Missing_Thirteenth
  imports Foil_Paradox Open_Case Balanced_Cases Pairwise_Trap
begin

section \<open>The numbers on the demo screen\<close>

text \<open>Each example specializes a theorem about sets of outcomes.
  The arithmetic below compares counts on the same finite sample space.
  No simulation or rounded percentage is needed for the strict inequality.\<close>

abbreviation cast12 :: "nat set" where "cast12 \<equiv> {..<12}"

lemma dozen_histories: "card (draws cast12 12) = 8916100448256"
  by (simp add: count_draws)

lemma dozen_guaranteed: "card (albums cast12 single 12) = 479001600"
proof -
  have "card (albums cast12 single (card cast12)) = fact (card cast12)"
    by (rule single_count[where a=0 and b=1]) simp_all
  then show ?thesis by (simp add: fact_numeral)
qed

lemma dozen_jackpot: "card (albums cast12 (jackpot 0) 12) = 5777672071534"
  by (simp add: jackpot_count)

theorem twelve_thousand_fold:
  "12000 * card (albums cast12 single 12) < card (albums cast12 (jackpot 0) 12)"
  unfolding dozen_guaranteed dozen_jackpot by simp

text \<open>One case in twelve has a secret, so one sealed box in 144
  does. After eleven observed plain pulls only 133 tickets remain.\<close>

theorem last_box:
  "card (factory 12 (11*12) 1) = 144"
  "card (remaining 12 11 {..<11}) = 133"
  "card {t \<in> remaining 12 11 {..<11}. reveal 12 t 11 = 12} = 1"
proof -
  show "card (factory 12 (11*12) 1) = 144" by (simp add: factory_size)
  show "card (remaining 12 11 {..<11}) = 133"
    by (subst posterior_count) auto
  show "card {t \<in> remaining 12 11 {..<11}. reveal 12 t 11 = 12} = 1"
    by (subst one_winning_ticket) auto
qed

text \<open>Separate comparison for the independent thirteen-design model.
  The first numerator has denominator 12 squared, the second 13 squared.\<close>

theorem secret_comparison:
  "card (wins (designs 12) fst (factory 12 0 1) 2) = 132"
  "card (wins (designs 12) fst (factory 12 1 1) 2) = 156"
  "(132::nat) * 169 < 156 * 144"
  by (simp_all add: secret_law)

text \<open>Two factories pass exactly the same three pairwise checks.
  Among the 169 possible seeds they fail 13 times and zero times.
  Three genuinely independent cases fail on 13 of 2197 histories.\<close>

theorem audit_blind_spot:
  "fair_pair 13 fst (middle 13) \<and> fair_pair 13 fst (final_gap 13 c)
    \<and> fair_pair 13 (middle 13) (final_gap 13 c)"
  "card (seeds 13 13) = 169"
  "card (triple_misses 13 0) = 13"
  "card (triple_misses 13 1) = 0"
  "card (wins (designs 12) id (designs 12) 3) = 2184"
proof -
  show "fair_pair 13 fst (middle 13) \<and> fair_pair 13 fst (final_gap 13 c)
      \<and> fair_pair 13 (middle 13) (final_gap 13 c)"
    by (rule all_pairs_pass[where h=6]) simp
qed (simp_all add: seed_count triple_loss_law uniform_cases)

section \<open>Trust check\<close>

text \<open>Collect all static facts introduced since Main, including imported
  project theories. Reject the build if any derivation depends on an
  oracle, including the one used to admit an unfinished proof. The ML
  below inspects finished derivations and declares no facts.\<close>

ML_val \<open>
  let
    val facts = Global_Theory.dest_thms false [\<^theory>\<open>Main\<close>] \<^theory>
    val oracles = Thm_Deps.all_oracles (map (Thm.transfer \<^theory> o #2) facts)
  in
    if null facts then error "Empty project fact set"
    else if null oracles then
      writeln ("Checked " ^ string_of_int (length facts) ^ " project facts without oracles")
    else error "Unexpected oracle dependency in project"
  end
\<close>

end
