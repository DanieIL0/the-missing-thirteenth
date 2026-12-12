theory Ticket_Factory
  imports Case_Model
begin

section \<open>From a factory recipe to a sample space\<close>

text \<open>Give each design d exactly w d numbered tickets. Its weight
  counts omissions. A weight of zero means the design is always packed.\<close>

definition tickets :: "'a set \<Rightarrow> ('a \<Rightarrow> nat) \<Rightarrow> ('a \<times> nat) set" where
  "tickets D w = (SIGMA d:D. {..<w d})"

lemma finite_tickets: "finite D \<Longrightarrow> finite (tickets D w)"
  by (simp add: tickets_def)

lemma ticket_mass: "finite D \<Longrightarrow> card (tickets D w) = sum w D"
  by (simp add: tickets_def)

lemma ticket_fibre:
  assumes "d \<in> D"
  shows "card (fibre (tickets D w) fst d) = w d"
proof -
  have "fibre (tickets D w) fst d = {d} \<times> {..<w d}"
    using assms by (auto simp: fibre_def tickets_def)
  then show ?thesis by (simp add: card_cartesian_product)
qed

theorem recipe_losses:
  assumes "finite D" "0 < k"
  shows "card (misses D fst (tickets D w) k) = (\<Sum>d\<in>D. (w d)^k)"
  by (simp add: count_failures[OF assms(1) finite_tickets[OF assms(1)] assms(2)]
                ticket_fibre)

theorem recipe_wins:
  assumes "finite D" "0 < k"
  shows "card (wins D fst (tickets D w) k) = (sum w D)^k - (\<Sum>d\<in>D. (w d)^k)"
  by (simp add: count_wins[OF assms(1) finite_tickets[OF assms(1)] assms(2)]
                ticket_fibre ticket_mass assms)

section \<open>The secret replaces one ordinary figure\<close>

text \<open>Designs 0 through n - 1 are ordinary. Design n is the secret.
  There are a tickets omitting the secret and b tickets for each possible
  ordinary omission. The case contains the secret on n*b of a+n*b tickets.\<close>

definition designs :: "nat \<Rightarrow> nat set" where
  "designs n = insert n {..<n}"

definition recipe :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "recipe n a b d = (if d = n then a else b)"

definition factory :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) set" where
  "factory n a b = tickets (designs n) (recipe n a b)"

lemma finite_designs [simp]: "finite (designs n)" by (simp add: designs_def)
lemma size_designs [simp]: "card (designs n) = Suc n" by (simp add: designs_def)
lemma finite_factory [simp]: "finite (factory n a b)"
  by (simp add: factory_def finite_tickets)

lemma sum_recipe:
  fixes f :: "nat \<Rightarrow> nat"
  shows "(\<Sum>d\<in>designs n. f (recipe n a b d)) = f a + n * f b"
proof -
  have "(\<Sum>d<n. f (recipe n a b d)) = (\<Sum>d<n. f b)"
    by (rule sum.cong) (auto simp: recipe_def)
  then show ?thesis by (simp add: designs_def recipe_def[of n a b n])
qed

lemma factory_size: "card (factory n a b) = a + n*b"
  unfolding factory_def ticket_mass[OF finite_designs]
  using sum_recipe[of "\<lambda>x. x" n a b] by simp

lemma secret_tickets:
  "card {t \<in> factory n a b. n \<in> shelf (designs n) fst [t]} = n*b"
proof -
  have eq: "{t \<in> factory n a b. n \<in> shelf (designs n) fst [t]} = {..<n} \<times> {..<b}"
    by (auto simp: one_case factory_def tickets_def designs_def recipe_def)
  show ?thesis unfolding eq by (simp add: card_cartesian_product)
qed

theorem secret_law:
  assumes "0 < k"
  shows "card (wins (designs n) fst (factory n a b) k)
       = (a + n*b)^k - (a^k + n*b^k)"
proof -
  have mass: "sum (recipe n a b) (designs n) = a + n*b"
    using factory_size[of n a b] by (simp add: factory_def ticket_mass)
  show ?thesis unfolding factory_def recipe_wins[OF finite_designs assms] mass
    using sum_recipe[of "\<lambda>x. x^k" n a b] by simp
qed

end
