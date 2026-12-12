theory Foil_Paradox
  imports Case_Model
begin

section \<open>Would you pay extra for a guaranteed foil?\<close>

text \<open>Every case contains every character once. There are two versions
  of each character, plain and foil. The goal is to own both versions of
  every character. Each independent case draws a uniform ticket from D.

  Under single, the ticket names the only foil. Under jackpot, one special
  ticket h turns the whole case into foils. Other tickets give all plains.
  The same ticket space lets us compare outcomes history by history.\<close>

definition single :: "'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "single t d \<longleftrightarrow> t = d"

definition jackpot :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "jackpot h t d \<longleftrightarrow> t = h"

definition complete :: "'a set \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> bool" where
  "complete D foil xs \<longleftrightarrow>
     (\<forall>d\<in>D. (\<exists>t\<in>set xs. foil t d) \<and> (\<exists>t\<in>set xs. \<not> foil t d))"

definition albums :: "'a set \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> 'a list set" where
  "albums D foil k = {xs \<in> draws D k. complete D foil xs}"

lemma single_guarantee:
  "t \<in> D \<Longrightarrow> {d \<in> D. single t d} = {t}"
  by (auto simp: single_def)

lemma jackpot_contents:
  "{d \<in> D. jackpot h t d} = (if t=h then D else {})"
  by (auto simp: jackpot_def)

theorem same_foil_odds:
  assumes "d \<in> D" "h \<in> D"
  shows "card {t \<in> D. single t d} = 1" "card {t \<in> D. jackpot h t d} = 1"
proof -
  have "{t \<in> D. single t d} = {d}" using assms by (auto simp: single_def)
  then show "card {t \<in> D. single t d} = 1" by simp
  have "{t \<in> D. jackpot h t d} = {h}" using assms by (auto simp: jackpot_def)
  then show "card {t \<in> D. jackpot h t d} = 1" by simp
qed

text \<open>For a single favourite the two rules tie at every budget. In
  both cases, missing that foil means drawing from a pool smaller by one.\<close>

lemma miss_favourite:
  assumes "finite D" "d \<in> D"
  shows "card {xs \<in> draws D k. \<forall>t\<in>set xs. t \<noteq> d} = (card D - 1)^k"
proof -
  have eq: "{xs \<in> draws D k. \<forall>t\<in>set xs. t \<noteq> d} = draws (D - {d}) k"
    unfolding draws_def by blast
  show ?thesis by (simp add: eq count_draws assms)
qed

theorem favourite_tie:
  assumes "finite D" "d \<in> D" "h \<in> D"
  shows "card {xs \<in> draws D k. \<forall>t\<in>set xs. \<not> single t d}
       = card {xs \<in> draws D k. \<forall>t\<in>set xs. \<not> jackpot h t d}"
  unfolding single_def jackpot_def
  by (simp only: miss_favourite[OF assms(1,2)] miss_favourite[OF assms(1,3)])

text \<open>A different goal reverses the verdict. Count histories with
  no foil at all. A nonempty history always contains its first ticket's
  own foil under the guarantee. The jackpot can miss every time.\<close>

definition no_foil :: "'a set \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> 'a list set" where
  "no_foil D foil k = {xs \<in> draws D k. \<forall>t\<in>set xs. \<forall>d\<in>D. \<not> foil t d}"

theorem first_foil:
  assumes fin: "finite D" and h: "h \<in> D" and k: "0 < k"
  shows "no_foil D single k = {}"
    and "card (no_foil D (jackpot h) k) = (card D - 1)^k"
proof -
  show "no_foil D single k = {}"
  proof (rule equals0I)
    fix xs assume xs: "xs \<in> no_foil D single k"
    have "xs \<noteq> []" using k xs by (auto simp: no_foil_def draws_def)
    then obtain t where "t \<in> set xs" by (cases xs) auto
    with xs show False unfolding no_foil_def single_def draws_def by blast
  qed
  have "no_foil D (jackpot h) k = {xs \<in> draws D k. \<forall>t\<in>set xs. t \<noteq> h}"
    using h unfolding no_foil_def jackpot_def by blast
  then show "card (no_foil D (jackpot h) k) = (card D - 1)^k"
    by (simp only: miss_favourite[OF fin h])
qed

section \<open>A coupling proves dominance at every budget\<close>

text \<open>Pick one character h. A complete single-foil album must have
  acquired both finishes of h. On those very same tickets, the jackpot
  buyer has already obtained one all-foil and one all-plain case.\<close>

theorem album_inclusion:
  assumes "h \<in> D"
  shows "albums D single k \<subseteq> albums D (jackpot h) k"
  using assms unfolding albums_def complete_def single_def jackpot_def by blast

theorem strict_album_advantage:
  assumes fin: "finite D" and h: "h \<in> D" and a: "a \<in> D" and b: "b \<in> D"
      and diff: "h \<noteq> a" "b \<noteq> h" "b \<noteq> a"
  shows "card (albums D single (Suc (Suc k))) < card (albums D (jackpot h) (Suc (Suc k)))"
proof -
  let ?xs = "h # a # replicate k a"
  have valid: "?xs \<in> draws D (Suc (Suc k))"
    using h a by (auto simp: draws_def set_replicate_conv_if)
  have win: "?xs \<in> albums D (jackpot h) (Suc (Suc k))"
    using valid diff(1) unfolding albums_def complete_def jackpot_def
    by (auto simp: set_replicate_conv_if)
  have absent: "b \<notin> set ?xs" using diff by (simp add: set_replicate_conv_if)
  have lose: "?xs \<notin> albums D single (Suc (Suc k))"
    using absent b unfolding albums_def complete_def single_def by blast
  have sub: "albums D single (Suc (Suc k)) \<subset> albums D (jackpot h) (Suc (Suc k))"
    using album_inclusion[OF h, of "Suc (Suc k)"] win lose by blast
  have "finite (albums D (jackpot h) (Suc (Suc k)))"
    by (simp add: albums_def finite_draws fin)
  then show ?thesis using sub by (rule psubset_card_mono)
qed

section \<open>Exact counts for an interview-sized example\<close>

lemma single_complete:
  assumes a: "a \<in> D" and b: "b \<in> D" and ab: "a \<noteq> b"
      and valid: "set xs \<subseteq> D"
  shows "complete D single xs \<longleftrightarrow> set xs = D"
proof
  assume "complete D single xs"
  then show "set xs = D" using valid unfolding complete_def single_def by blast
next
  assume eq: "set xs = D"
  have plain: "\<And>d. \<exists>t\<in>D. t \<noteq> d" using a b ab by metis
  show "complete D single xs" unfolding complete_def single_def eq using plain by simp
qed

lemma tight_budget:
  assumes fin: "finite D" and len: "length xs = card D" and sub: "set xs \<subseteq> D"
  shows "set xs = D \<longleftrightarrow> distinct xs"
  using len card_distinct[of xs] distinct_card[of xs] card_subset_eq[OF fin sub] by auto

text \<open>With n tickets to cover n characters, success forces a permutation.
  The library counts these lists as the product from 1 to n.\<close>

theorem single_count:
  assumes fin: "finite D" and a: "a \<in> D" and b: "b \<in> D" and ab: "a \<noteq> b"
  shows "card (albums D single (card D)) = fact (card D)"
proof -
  have eq: "albums D single (card D) =
      {xs. length xs = card D \<and> distinct xs \<and> set xs \<subseteq> D}"
    unfolding albums_def draws_def
    using single_complete[OF a b ab] tight_budget[OF fin] by blast
  show ?thesis unfolding eq card_lists_distinct_length_eq[OF fin order_refl]
    by (simp add: fact_prod)
qed

text \<open>Reuse the one-gap model on the two possible finishes. A jackpot
  ticket omits plain, while any other ticket omits foil.\<close>

lemma jackpot_as_cases:
  assumes "h \<in> D"
  shows "albums D (jackpot h) k = wins {True,False} (\<lambda>t. t=h) D k"
proof -
  have both: "\<And>xs. complete D (jackpot h) xs \<longleftrightarrow>
    shelf {True,False} (\<lambda>t. t=h) xs = {True,False}"
    using assms unfolding complete_def jackpot_def shelf_def set_eq_iff by auto
  show ?thesis unfolding albums_def wins_def misses_def both by blast
qed

theorem jackpot_count:
  assumes fin: "finite D" and h: "h \<in> D" and k: "0 < k"
  shows "card (albums D (jackpot h) k) = card D ^ k - (1 + (card D - 1)^k)"
proof -
  have yes: "fibre D (\<lambda>t. t=h) True = {h}" using h by (auto simp: fibre_def)
  have no: "fibre D (\<lambda>t. t=h) False = D - {h}" by (auto simp: fibre_def)
  show ?thesis unfolding jackpot_as_cases[OF h]
    by (simp add: count_wins fin k yes no h)
qed

section \<open>Is there an even better factory?\<close>

text \<open>Allow any assignment of finishes to tickets. If even one
  character is foil on exactly one ticket, a complete collection must
  see that ticket and a different one. No recipe with those odds can
  beat clustering, regardless of the correlations within each case.\<close>

theorem jackpot_upper_bound:
  assumes fin: "finite D" and d: "d \<in> D"
      and rare: "card {t \<in> D. foil t d} = 1" and k: "0 < k"
  shows "card (albums D foil k) \<le> card D ^ k - (1 + (card D - 1)^k)"
proof -
  obtain h where eq: "{t \<in> D. foil t d} = {h}"
    using rare by (auto simp: card_1_singleton_iff)
  have h: "h \<in> D" using eq by blast
  have sub: "albums D foil k \<subseteq> albums D (jackpot h) k"
  proof
    fix xs assume xs: "xs \<in> albums D foil k"
    then have valid: "xs \<in> draws D k" and filled: "complete D foil xs"
      by (simp_all add: albums_def)
    have mem: "set xs \<subseteq> D" using valid by (simp add: draws_def)
    have same: "\<And>t. t \<in> set xs \<Longrightarrow> foil t d \<longleftrightarrow> t = h"
      using mem eq by blast
    have both: "(\<exists>t\<in>set xs. foil t d) \<and> (\<exists>t\<in>set xs. \<not> foil t d)"
      using filled d unfolding complete_def by blast
    have "complete D (jackpot h) xs" using both same
      unfolding complete_def jackpot_def by blast
    with valid show "xs \<in> albums D (jackpot h) k" by (simp add: albums_def)
  qed
  have finite: "finite (albums D (jackpot h) k)"
    by (simp add: albums_def finite_draws fin)
  show ?thesis using card_mono[OF finite sub] unfolding jackpot_count[OF fin h k] .
qed

end
