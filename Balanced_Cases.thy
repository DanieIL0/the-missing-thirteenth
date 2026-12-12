theory Balanced_Cases
  imports Ticket_Factory
begin

section \<open>A discrete power inequality\<close>

text \<open>All arithmetic stays in the natural numbers. The first lemma
  compares pairing the larger factors together with crossing the pairs.\<close>

lemma ordered_pairs:
  fixes a b c d :: nat
  assumes "a \<le> b" "c \<le> d"
  shows "a*d + b*c \<le> a*c + b*d"
proof -
  obtain u where b: "b = a + u" using assms(1) by (auto simp: le_iff_add)
  obtain v where d: "d = c + v" using assms(2) by (auto simp: le_iff_add)
  show ?thesis by (simp add: b d algebra_simps)
qed

lemma power_pair:
  fixes x a :: nat
  shows "x*a^k + a*x^k \<le> x*x^k + a*a^k"
proof (cases "x \<le> a")
  case True
  then show ?thesis by (intro ordered_pairs power_mono) auto
next
  case False
  then have "a \<le> x" by simp
  then have "a*x^k + x*a^k \<le> a*a^k + x*x^k" by (intro ordered_pairs power_mono) auto
  then show ?thesis by (simp add: add.commute)
qed

text \<open>The tangent bound for the power Suc k at a. Moving the
  negative term to the right avoids truncated subtraction.\<close>

lemma power_tangent:
  fixes x a :: nat
  shows "Suc k * x * a^k \<le> x^(Suc k) + k * a^(Suc k)"
proof (induction k)
  case 0
  show ?case by simp
next
  case (Suc k)
  have prev: "a * (Suc k * x * a^k) \<le> a * (x^(Suc k) + k * a^(Suc k))"
    by (rule mult_le_mono2[OF Suc.IH])
  (* The extra a*x^(k+1) occurs on opposite sides of the two bounds.
     Adding first lets simplification cancel it without a case split. *)
  note step = add_le_mono[OF prev power_pair[of x a "Suc k"]]
  from step show ?case by (simp add: algebra_simps)
qed

theorem balanced_minimizes_losses:
  fixes w :: "'d \<Rightarrow> nat"
  assumes "sum w D = card D * a"
  shows "card D * a^(Suc k) \<le> (\<Sum>d\<in>D. (w d)^(Suc k))"
proof -
  have "(\<Sum>d\<in>D. Suc k * w d * a^k)
        \<le> (\<Sum>d\<in>D. (w d)^(Suc k) + k * a^(Suc k))"
    by (rule sum_mono) (rule power_tangent)
  then have "Suc k * (card D * a) * a^k
        \<le> (\<Sum>d\<in>D. (w d)^(Suc k)) + card D * (k * a^(Suc k))"
    by (simp add: sum.distrib assms flip: sum_distrib_left sum_distrib_right)
  then show ?thesis by (simp add: algebra_simps)
qed

text \<open>Rescale every weight by the number of designs. Now the mean
  is integral even when the original ticket total was indivisible.\<close>

theorem normalized_loss_bound:
  fixes w :: "'d \<Rightarrow> nat"
  assumes "0 < card D"
  shows "(sum w D)^(Suc k) \<le> card D ^ k * (\<Sum>d\<in>D. (w d)^(Suc k))"
proof -
  have avg: "(\<Sum>d\<in>D. card D * w d) = card D * sum w D"
    by (rule sum_distrib_left[symmetric])
  have "card D * (sum w D)^(Suc k)
       \<le> card D * (card D ^ k * (\<Sum>d\<in>D. (w d)^(Suc k)))"
    using balanced_minimizes_losses[OF avg, of k]
    by (simp only: power_mult_distrib sum_distrib_left power_Suc ac_simps)
  then show ?thesis using assms by simp
qed

theorem independent_optimum:
  assumes "finite D" "0 < card D"
  shows "card (tickets D w)^(Suc k)
         \<le> card D ^ k * card (misses D fst (tickets D w) (Suc k))"
  unfolding ticket_mass[OF assms(1)] recipe_losses[OF assms(1) zero_less_Suc]
  by (rule normalized_loss_bound[OF assms(2)])

theorem uniform_attains_bound:
  assumes "finite D"
  shows "card D ^ (Suc k) = card D ^ k * card (misses D id D (Suc k))"
proof -
  have "\<And>d. d \<in> D \<Longrightarrow> fibre D id d = {d}" by (auto simp: fibre_def)
  then show ?thesis
    by (simp add: count_failures[OF assms assms] mult.commute)
qed

section \<open>Why a guaranteed secret can hurt\<close>

(* The factories have different numbers of tickets. Cross-multiply
   the loss counts by the OTHER factory's number of histories. *)
theorem guaranteed_secret_penalty:
  assumes "0 < n" "0 < k"
  shows "card (misses (designs n) fst (factory n 0 1) (Suc k)) * (Suc n)^(Suc k)
       > card (misses (designs n) fst (factory n 1 1) (Suc k)) * n^(Suc k)"
proof -
  have loss: "\<And>a. card (misses (designs n) fst (factory n a 1) (Suc k))
           = a^(Suc k) + n"
    unfolding factory_def recipe_losses[OF finite_designs zero_less_Suc]
    using sum_recipe[of "\<lambda>x. x^(Suc k)" n _ 1] by simp
  have strict: "n^k < (Suc n)^k" by (rule power_strict_mono) (use assms in auto)
  have g: "card (misses (designs n) fst (factory n 0 1) (Suc k)) = n"
    unfolding loss by simp
  have u: "card (misses (designs n) fst (factory n 1 1) (Suc k)) = Suc n"
    unfolding loss by simp
  have "n * Suc n * n^k < n * Suc n * (Suc n)^k"
    using assms strict by (simp only: mult_less_cancel1) simp
  then show ?thesis unfolding g u by (simp only: power_Suc ac_simps)
qed

end
