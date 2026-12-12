theory Open_Case
  imports Ticket_Factory
begin

section \<open>The box left on the counter\<close>

text \<open>There are n ordinary figures, one per slot in a fixed underlying
  order. A secret replaces exactly one of them in one case out of q+1.
  Its slot is uniform. We need only know which slots have been opened
  and whether they contained a secret. Any independent shuffle of the
  sealed boxes preserves these odds.

  The omission ticket doubles as the replacement location. The extra
  index n means no replacement. The q*n tickets at n are distinct even
  though they yield the same contents.\<close>

definition reveal :: "nat \<Rightarrow> nat \<times> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "reveal n t i = (if fst t = i then n else i)"

definition remaining :: "nat \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> (nat \<times> nat) set" where
  "remaining n q S = {t \<in> factory n (q*n) 1. \<forall>i\<in>S. reveal n t i \<noteq> n}"

lemma actual_contents:
  assumes "t \<in> factory n (q*n) 1"
  shows "image (reveal n t) {..<n} = shelf (designs n) fst [t]"
proof -
  have f: "fst t = n \<or> fst t < n"
    using assms by (auto simp: factory_def tickets_def designs_def)
  show ?thesis unfolding one_case designs_def
  proof (rule set_eqI)
    fix d
    show "d \<in> image (reveal n t) {..<n} \<longleftrightarrow> d \<in> insert n {..<n} - {fst t}"
      using f by (auto simp: image_iff reveal_def split: if_splits)
  qed
qed

lemma prior_pool: "card (factory n (q*n) 1) = q*n + n"
  by (simp add: factory_size)

lemma replacement_ticket:
  assumes i: "i < n"
  shows "(i,0) \<in> factory n (q*n) 1"
  using i by (auto simp: factory_def tickets_def designs_def recipe_def)

text \<open>Seeing a plain figure eliminates precisely the single ticket
  that would have put a secret at its location.\<close>

lemma posterior_pool:
  assumes sub: "S \<subseteq> {..<n}"
  shows "remaining n q S = factory n (q*n) 1 - S \<times> {0}"
  using sub by (auto simp: remaining_def reveal_def factory_def tickets_def
      designs_def recipe_def split: if_splits)

theorem posterior_count:
  assumes sub: "S \<subseteq> {..<n}"
  shows "card (remaining n q S) = q*n + n - card S"
proof -
  have fin: "finite S" using sub finite_lessThan by (rule finite_subset)
  have gone: "S \<times> {0} \<subseteq> factory n (q*n) 1"
    using sub by (auto simp: factory_def tickets_def designs_def recipe_def)
  show ?thesis unfolding posterior_pool[OF sub]
    by (subst card_Diff_subset[OF _ gone]) (simp_all add: fin factory_size card_cartesian_product)
qed

theorem one_winning_ticket:
  assumes sub: "S \<subseteq> {..<n}" and i: "i < n" and fresh: "i \<notin> S"
  shows "{t \<in> remaining n q S. reveal n t i = n} = {(i,0)}"
proof -
  have good: "(i,0) \<in> remaining n q S"
    unfolding posterior_pool[OF sub] using replacement_ticket[OF i, of q] fresh by simp
  show ?thesis
  proof (rule equalityI)
    show "{t \<in> remaining n q S. reveal n t i = n} \<subseteq> {(i,0)}"
      using i by (auto simp: posterior_pool[OF sub] reveal_def factory_def tickets_def recipe_def split: if_splits)
    show "{(i,0)} \<subseteq> {t \<in> remaining n q S. reveal n t i = n}"
      using good by (simp add: reveal_def)
  qed
qed

text \<open>One winning ticket survives for every unseen position. The
  denominator falls after a known miss. Unobserved sales do not count
  as misses. This distinction matters for a half-empty display.\<close>

theorem known_misses_help:
  assumes "S \<subseteq> {..<n}" "S \<noteq> {}"
  shows "card (remaining n q S) < card (factory n (q*n) 1)"
proof -
  have fin: "finite S" using assms(1) finite_lessThan by (rule finite_subset)
  have pos: "0 < card S" using fin assms(2) by (simp add: card_gt_0_iff)
  have "card S \<le> n" using card_mono[OF finite_lessThan assms(1)] by simp
  then show ?thesis unfolding posterior_count[OF assms(1)] prior_pool using pos by arith
qed

theorem switch_after_secret:
  assumes "i < n" "j < n" "j \<noteq> i" "reveal n t i = n"
  shows "reveal n t j = j" "reveal n t j \<noteq> n"
  using assms by (auto simp: reveal_def split: if_splits)

theorem lucky_pull_blocks_plain_set:
  assumes "i < n" "reveal n t i = n"
  shows "i \<notin> image (reveal n t) {..<n}"
  using assms by (auto simp: reveal_def split: if_splits)

end
