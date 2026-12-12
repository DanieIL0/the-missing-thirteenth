theory Pairwise_Trap
  imports Linked_Cases
begin

section \<open>Can every two-case audit pass?\<close>

text \<open>A point i and step j on an odd-sized clock generate the three
  omissions i, i+j, i+2j+c. Each seed has mass 1/n squared. If any pair
  of omissions recovers the seed uniquely, that pair has exactly the
  distribution of two independent uniform draws.\<close>

subsection \<open>Two cancellation rules on a clock\<close>

lemma clock_cancel:
  fixes x y z n :: nat
  assumes eq: "(x+z) mod n = (y+z) mod n" and pos: "0 < n"
  shows "x mod n = y mod n"
proof -
  let ?u = "n - z mod n"
  have shift: "\<And>t. ((t+z) mod n + ?u) mod n = t mod n"
  proof -
    fix t
    have "((t+z) mod n + ?u) mod n = ((t + z mod n) mod n + ?u) mod n"
      by (simp only: mod_add_right_eq)
    also have "... = ((t + z mod n) + ?u) mod n" by (rule mod_add_left_eq)
    also have "... = (t+n) mod n"
      using mod_less_divisor[OF pos, of z] by (simp add: add.assoc)
    finally show "((t+z) mod n + ?u) mod n = t mod n" by simp
  qed
  show ?thesis using shift[of x] shift[of y] eq by metis
qed

text \<open>On a clock of size 2h+1, multiplication by h+1 undoes doubling.
  This is the only place where oddness matters.\<close>

lemma undo_double:
  fixes n h x :: nat
  assumes odd: "n = 2*h + 1" and x: "x < n"
  shows "((2*x) mod n * (h+1)) mod n = x"
proof -
  have id: "2*x*(h+1) = x + x*n" by (simp add: odd algebra_simps)
  show ?thesis by (simp only: mod_mult_left_eq id mod_mult_self1 mod_less[OF x])
qed

definition middle :: "nat \<Rightarrow> nat \<times> nat \<Rightarrow> nat" where
  "middle n p = (fst p + snd p) mod n"

definition final_gap :: "nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> nat" where
  "final_gap n c p = (middle n p + (snd p + c)) mod n"

lemma final_expanded:
  "final_gap n c p = (2 * snd p + (fst p + c)) mod n"
  unfolding final_gap_def middle_def mod_add_left_eq
  by (simp only: mult_2 mult_2_right ac_simps)

definition fair_pair ::
  "nat \<Rightarrow> (nat \<times> nat \<Rightarrow> nat) \<Rightarrow> (nat \<times> nat \<Rightarrow> nat) \<Rightarrow> bool" where
  "fair_pair n f g \<longleftrightarrow> bij_betw (\<lambda>p. (f p,g p)) (seeds n n) (seeds n n)"

(* An injection into a finite square of the same size is onto. Each
   ordered pair therefore occurs once, with no statistical tolerance. *)
lemma recover_seed:
  assumes valid: "\<And>p. p \<in> seeds n n \<Longrightarrow> f p < n \<and> g p < n"
    and recover: "\<And>p q. p \<in> seeds n n \<Longrightarrow> q \<in> seeds n n \<Longrightarrow>
                       f p = f q \<Longrightarrow> g p = g q \<Longrightarrow> p = q"
  shows "fair_pair n f g"
proof -
  let ?F = "\<lambda>p. (f p,g p)"
  have inj: "inj_on ?F (seeds n n)"
  proof (rule inj_onI)
    fix p q assume a: "p \<in> seeds n n" and b: "q \<in> seeds n n" and eq: "?F p = ?F q"
    show "p = q" by (rule recover[OF a b]) (use eq in simp_all)
  qed
  have sub: "image ?F (seeds n n) \<subseteq> seeds n n"
  proof
    fix t assume "t \<in> image ?F (seeds n n)"
    then obtain p where p: "p \<in> seeds n n" and t: "t = ?F p" by blast
    show "t \<in> seeds n n" using valid[OF p] by (simp add: t seeds_def)
  qed
  have fin: "finite (seeds n n)" by (simp add: seeds_def)
  have "image ?F (seeds n n) = seeds n n"
    by (rule card_subset_eq[OF fin sub]) (rule card_image[OF inj])
  with inj show ?thesis unfolding fair_pair_def bij_betw_def by simp
qed

lemma seed_limits:
  "p \<in> seeds n n \<Longrightarrow> fst p < n \<and> snd p < n"
  by (simp add: seeds_def mem_Times_iff)

lemma short_cancel:
  fixes x y z n :: nat
  assumes "x < n" "y < n" "(x+z) mod n = (y+z) mod n"
  shows "x = y"
  using clock_cancel[OF assms(3)] assms(1,2) by simp

subsection \<open>Each pair recovers the hidden seed\<close>

lemma first_middle:
  assumes n: "0 < n"
  shows "fair_pair n fst (middle n)"
proof (rule recover_seed)
  fix p assume "p \<in> seeds n n"
  then show "fst p < n \<and> middle n p < n"
    using n by (auto simp: middle_def seeds_def)
next
  fix p q assume p: "p \<in> seeds n n" and q: "q \<in> seeds n n"
    and f: "fst p = fst q" and s: "middle n p = middle n q"
  have "snd p = snd q"
    by (rule short_cancel[where n=n and z="fst q"])
       (use seed_limits[OF p] seed_limits[OF q] s in \<open>simp_all add: middle_def f add.commute\<close>)
  with f show "p = q" by (rule prod_eqI)
qed

lemma first_final:
  assumes odd: "n = 2*h + 1"
  shows "fair_pair n fst (final_gap n c)"
proof (rule recover_seed)
  fix p assume "p \<in> seeds n n"
  then show "fst p < n \<and> final_gap n c p < n"
    using odd by (auto simp: final_gap_def seeds_def)
next
  fix p q assume p: "p \<in> seeds n n" and q: "q \<in> seeds n n"
    and f: "fst p = fst q" and t: "final_gap n c p = final_gap n c q"
  have pos: "0 < n" using odd by simp
  have eq: "(2*snd p) mod n = (2*snd q) mod n"
    by (rule clock_cancel[where z="fst q + c", OF _ pos])
       (use t in \<open>simp only: final_expanded f\<close>)
  have "snd p = snd q"
    using undo_double[OF odd, of "snd p"] undo_double[OF odd, of "snd q"]
      seed_limits[OF p] seed_limits[OF q] eq by metis
  with f show "p = q" by (rule prod_eqI)
qed

lemma middle_final:
  assumes n: "0 < n"
  shows "fair_pair n (middle n) (final_gap n c)"
proof (rule recover_seed)
  fix p assume "p \<in> seeds n n"
  show "middle n p < n \<and> final_gap n c p < n"
    using n by (simp add: middle_def final_gap_def)
next
  fix p q assume p: "p \<in> seeds n n" and q: "q \<in> seeds n n"
    and s: "middle n p = middle n q" and t: "final_gap n c p = final_gap n c q"
  have j: "snd p = snd q"
    by (rule short_cancel[where n=n and z="middle n q + c"])
       (use seed_limits[OF p] seed_limits[OF q] t in \<open>simp_all add: final_gap_def s ac_simps\<close>)
  have "fst p = fst q"
    by (rule short_cancel[where n=n and z="snd q"])
       (use seed_limits[OF p] seed_limits[OF q] s in \<open>simp_all add: middle_def j\<close>)
  then show "p = q" using j by (rule prod_eqI)
qed

theorem all_pairs_pass:
  assumes "n = 2*h + 1"
  shows "fair_pair n fst (middle n) \<and> fair_pair n fst (final_gap n c)
       \<and> fair_pair n (middle n) (final_gap n c)"
  using assms by (intro conjI first_middle first_final[OF assms] middle_final) simp_all

subsection \<open>The three-way event that a pair test cannot see\<close>

definition triple_misses :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) set" where
  "triple_misses n c = {p \<in> seeds n n.
    shelf {..<n} id [fst p, middle n p, final_gap n c p] \<noteq> {..<n}}"

lemma step_zero:
  fixes i j n :: nat
  assumes i: "i < n" and j: "j < n"
  shows "(i+j) mod n = i \<longleftrightarrow> j = 0"
proof
  assume eq: "(i+j) mod n = i"
  show "j = 0" by (rule short_cancel[where z=i and n=n, OF j])
    (use i eq in \<open>simp_all add: add.commute\<close>)
next
  assume "j = 0" then show "(i+j) mod n = i" using i by simp
qed

lemma three_same:
  assumes "i < (n::nat)"
  shows "shelf {..<n} id [i,j,l] \<noteq> {..<n} \<longleftrightarrow> j=i \<and> l=i"
  unfolding failure_iff using assms by auto

(* The first two gaps agree precisely when the step is zero.
   Given that event, the third agrees precisely when the offset is zero. *)
lemma triple_test:
  assumes p: "p \<in> seeds n n" and c: "c < n"
  shows "p \<in> triple_misses n c \<longleftrightarrow> snd p = 0 \<and> c = 0"
proof -
  have i: "fst p < n" and j: "snd p < n" using seed_limits[OF p] by simp_all
  have eq: "middle n p = fst p \<longleftrightarrow> snd p = 0"
    unfolding middle_def by (rule step_zero[OF i j])
  have z: "snd p = 0 \<Longrightarrow> (final_gap n c p = fst p \<longleftrightarrow> c = 0)"
    using eq step_zero[OF i c] by (simp add: final_gap_def)
  show ?thesis by (cases "snd p = 0") (simp_all add: triple_misses_def p three_same[OF i] eq z)
qed

theorem triple_loss_law:
  assumes "c < n"
  shows "card (triple_misses n c) = (if c=0 then n else 0)"
proof -
  have eq: "triple_misses n c = {p \<in> seeds n n. snd p = 0 \<and> c = 0}"
  proof (rule set_eqI)
    fix p
    show "p \<in> triple_misses n c \<longleftrightarrow> p \<in> {p \<in> seeds n n. snd p = 0 \<and> c = 0}"
      by (cases "p \<in> seeds n n") (simp_all add: triple_test[OF _ assms] cong: conj_cong,
        simp add: triple_misses_def)
  qed
  have "triple_misses n c = (if c=0 then {..<n} \<times> {0} else {})"
    unfolding eq using assms by (auto simp: seeds_def)
  then show ?thesis by (simp add: card_cartesian_product)
qed

end
