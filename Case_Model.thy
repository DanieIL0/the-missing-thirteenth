theory Case_Model
  imports Main
begin

section \<open>One empty spot\<close>

text \<open>A ticket is the factory's random seed for an entire case. Every
  design except the one printed on the ticket appears exactly once. We
  track ownership, so positions and duplicates within the shelf do not matter.
  Sampling with replacement gives equally likely ordered ticket histories.\<close>

definition draws :: "'a set \<Rightarrow> nat \<Rightarrow> 'a list set" where
  "draws T k = {xs. set xs \<subseteq> T \<and> length xs = k}"

definition shelf :: "'d set \<Rightarrow> ('t \<Rightarrow> 'd) \<Rightarrow> 't list \<Rightarrow> 'd set" where
  "shelf D gap xs = {d \<in> D. \<exists>t\<in>set xs. gap t \<noteq> d}"

definition misses :: "'d set \<Rightarrow> ('t \<Rightarrow> 'd) \<Rightarrow> 't set \<Rightarrow> nat \<Rightarrow> 't list set" where
  "misses D gap T k = {xs \<in> draws T k. shelf D gap xs \<noteq> D}"

definition wins :: "'d set \<Rightarrow> ('t \<Rightarrow> 'd) \<Rightarrow> 't set \<Rightarrow> nat \<Rightarrow> 't list set" where
  "wins D gap T k = draws T k - misses D gap T k"

lemma finite_draws: "finite T \<Longrightarrow> finite (draws T k)"
  unfolding draws_def by (rule finite_lists_length_eq)

lemma count_draws: "finite T \<Longrightarrow> card (draws T k) = card T ^ k"
  unfolding draws_def by (rule card_lists_length_eq)

lemma shelf_Cons: "shelf D gap (x # xs) = (D - {gap x}) \<union> shelf D gap xs"
  by (auto simp: shelf_def)

lemma one_case: "shelf D gap [x] = D - {gap x}"
  by (auto simp: shelf_def)

lemma shelf_append: "shelf D gap (xs @ ys) = shelf D gap xs \<union> shelf D gap ys"
  by (auto simp: shelf_def)

lemma two_cases:
  assumes "gap x \<in> D"
  shows "shelf D gap [x,y] = D \<longleftrightarrow> gap x \<noteq> gap y"
proof
  assume eq: "shelf D gap [x,y] = D"
  have "gap x \<in> shelf D gap [x,y]" unfolding eq by (rule assms)
  then have "gap y \<noteq> gap x" by (simp add: shelf_def)
  then show "gap x \<noteq> gap y" by (rule not_sym)
next
  assume ne: "gap x \<noteq> gap y"
  show "shelf D gap [x,y] = D"
  proof (rule set_eqI)
    fix d
    show "d \<in> shelf D gap [x,y] \<longleftrightarrow> d \<in> D"
      using ne by (cases "gap x = d") (auto simp: shelf_def)
  qed
qed

theorem failure_iff:
  "shelf D gap xs \<noteq> D \<longleftrightarrow> (\<exists>d\<in>D. \<forall>t\<in>set xs. gap t = d)"
  unfolding shelf_def set_eq_iff by blast

theorem two_witnesses:
  assumes "x \<in> set xs" "gap x \<in> D"
  shows "shelf D gap xs = D \<longleftrightarrow> (\<exists>y\<in>set xs. gap y \<noteq> gap x)"
  using assms failure_iff[of D gap xs] by metis

section \<open>Count histories without enumerating them\<close>

definition fibre :: "'t set \<Rightarrow> ('t \<Rightarrow> 'd) \<Rightarrow> 'd \<Rightarrow> 't set" where
  "fibre T gap d = {t \<in> T. gap t = d}"

lemma finite_fibre: "finite T \<Longrightarrow> finite (fibre T gap d)"
  by (simp add: fibre_def)

lemma failure_partition:
  "misses D gap T k = (\<Union>d\<in>D. draws (fibre T gap d) k)"
  unfolding misses_def draws_def failure_iff fibre_def by blast

(* At k = 0 the empty list belongs to every fibre's history space.
   At k > 0 any one ticket identifies the unique common omission. *)
lemma disjoint_failures:
  assumes "0 < k" "d \<noteq> e"
  shows "draws (fibre T gap d) k \<inter> draws (fibre T gap e) k = {}"
proof (rule equals0I)
  fix xs
  assume xs: "xs \<in> draws (fibre T gap d) k \<inter> draws (fibre T gap e) k"
  then have "xs \<noteq> []" using assms(1) by (auto simp: draws_def)
  then obtain t where "t \<in> set xs" by (cases xs) auto
  with xs assms(2) show False unfolding draws_def fibre_def by blast
qed

theorem count_failures:
  assumes "finite D" "finite T" "0 < k"
  shows "card (misses D gap T k) = (\<Sum>d\<in>D. card (fibre T gap d) ^ k)"
proof -
  have fin: "\<And>d. finite (fibre T gap d)" using assms(2) by (rule finite_fibre)
  have "card (misses D gap T k) = (\<Sum>d\<in>D. card (draws (fibre T gap d) k))"
    unfolding failure_partition
    by (rule card_UN_disjoint) (intro ballI impI assms finite_draws fin disjoint_failures)+
  also have "... = (\<Sum>d\<in>D. card (fibre T gap d) ^ k)"
    by (simp add: count_draws fin)
  finally show ?thesis .
qed

(* Count the complement. The subset proof ensures that natural-number
   subtraction here is exact, with no hidden truncation. *)
theorem count_wins:
  assumes "finite D" "finite T" "0 < k"
  shows "card (wins D gap T k) = card T ^ k - (\<Sum>d\<in>D. card (fibre T gap d) ^ k)"
proof -
  have fin: "finite (misses D gap T k)"
    unfolding misses_def using finite_draws[OF assms(2), of k] by simp
  have sub: "misses D gap T k \<subseteq> draws T k" by (simp add: misses_def)
  show ?thesis unfolding wins_def card_Diff_subset[OF fin sub]
    using count_failures[OF assms, of gap] count_draws[OF assms(2), of k] by simp
qed

lemma no_purchase: "D \<noteq> {} \<Longrightarrow> wins D gap T 0 = {}"
  by (auto simp: wins_def misses_def draws_def shelf_def)

corollary uniform_cases:
  assumes "finite D" "0 < k"
  shows "card (wins D id D k) = card D ^ k - card D"
proof -
  have "\<And>d. d \<in> D \<Longrightarrow> fibre D id d = {d}" by (auto simp: fibre_def)
  then show ?thesis by (simp add: count_wins[OF assms(1) assms(1) assms(2)])
qed

end
