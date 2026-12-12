theory Linked_Cases
  imports Case_Model
begin

section \<open>Same labels, any outcome\<close>

text \<open>Here n counts ALL designs. A uniform seed (i,j) specifies a
  pair of cases. Both omit i, except that for j below r the second case
  omits the next design in cyclic order. The switch is hidden from buyers.\<close>

definition spin :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "spin n i = (if Suc i = n then 0 else Suc i)"

definition unspin :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "unspin n d = (if d = 0 then n - 1 else d - 1)"

lemma spin_closed: "i < n \<Longrightarrow> spin n i < n"
  by (auto simp: spin_def)

lemma spin_moves: "1 < n \<Longrightarrow> i < n \<Longrightarrow> spin n i \<noteq> i"
  by (auto simp: spin_def)

lemma unspin_closed: "d < n \<Longrightarrow> unspin n d < n"
  by (auto simp: unspin_def)

lemma spin_unspin: "d < n \<Longrightarrow> spin n (unspin n d) = d"
  by (auto simp: spin_def unspin_def)

lemma unspin_spin: "i < n \<Longrightarrow> unspin n (spin n i) = i"
  by (auto simp: spin_def unspin_def)

definition seeds :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) set" where
  "seeds n m = {..<n} \<times> {..<m}"

definition second_gap :: "nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> nat" where
  "second_gap n r p = (if snd p < r then spin n (fst p) else fst p)"

definition pair_wins :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) set" where
  "pair_wins n m r =
    {p \<in> seeds n m. shelf {..<n} id [fst p, second_gap n r p] = {..<n}}"

lemma seed_count: "card (seeds n m) = n*m"
  by (simp add: seeds_def card_cartesian_product)

lemma second_valid:
  assumes "p \<in> seeds n m"
  shows "second_gap n r p < n"
  using assms by (auto simp: second_gap_def seeds_def intro: spin_closed)

lemma first_uniform:
  assumes "d < n"
  shows "card (fibre (seeds n m) fst d) = m"
proof -
  have "fibre (seeds n m) fst d = {d} \<times> {..<m}"
    using assms by (auto simp: fibre_def seeds_def)
  then show ?thesis by (simp add: card_cartesian_product)
qed

text \<open>For each switch value j there is exactly one seed whose
  second case omits d. Its first coordinate is the inverse rotation or d.\<close>

theorem second_uniform:
  assumes d: "d < n"
  shows "card (fibre (seeds n m) (second_gap n r) d) = m"
proof -
  let ?inv = "\<lambda>j. (if j < r then unspin n d else d, j)"
  have eq: "fibre (seeds n m) (second_gap n r) d = image ?inv {..<m}"
  proof (rule set_eqI)
    fix p :: "nat \<times> nat"
    obtain i j where p: "p = (i,j)" by (cases p) simp
    show "p \<in> fibre (seeds n m) (second_gap n r) d \<longleftrightarrow> p \<in> image ?inv {..<m}"
    proof
      assume a: "p \<in> fibre (seeds n m) (second_gap n r) d"
      then have i: "i < n" and j: "j < m" and s: "second_gap n r (i,j) = d"
        by (simp_all add: p fibre_def seeds_def)
      have "p = ?inv j" using s unspin_spin[OF i]
        by (cases "j < r") (auto simp: p second_gap_def)
      then show "p \<in> image ?inv {..<m}" by (rule image_eqI[where x=j]) (simp add: j)
    next
      assume "p \<in> image ?inv {..<m}"
      then show "p \<in> fibre (seeds n m) (second_gap n r) d"
        using d unspin_closed[OF d] spin_unspin[OF d]
        by (auto simp: fibre_def seeds_def second_gap_def split: if_splits)
    qed
  qed
  have "inj_on ?inv {..<m}" by (auto simp: inj_on_def)
  then show ?thesis by (simp add: eq card_image)
qed

theorem switch_decides:
  assumes n: "1 < n" and p: "p \<in> seeds n m"
  shows "shelf {..<n} id [fst p, second_gap n r p] = {..<n} \<longleftrightarrow> snd p < r"
proof -
  have i: "fst p < n" using p by (auto simp: seeds_def)
  have mem: "id (fst p) \<in> {..<n}" using i by simp
  show ?thesis unfolding two_cases[where gap=id, OF mem]
    using spin_moves[OF n i] by (auto simp: second_gap_def)
qed

(* In the n by m grid of seeds, exactly the first r columns win.
   This also handles the two extremes r = 0 and r = m. *)
lemma winners_rectangle:
  assumes "1 < n" "r \<le> m"
  shows "pair_wins n m r = seeds n r"
proof -
  have "pair_wins n m r = {p \<in> seeds n m. snd p < r}"
    unfolding pair_wins_def
  proof (rule Collect_cong)
    fix p
    show "(p \<in> seeds n m \<and> shelf {..<n} id [fst p, second_gap n r p] = {..<n})
       = (p \<in> seeds n m \<and> snd p < r)"
    proof (cases "p \<in> seeds n m")
      case True
      show ?thesis by (simp only: switch_decides[OF assms(1) True])
    next
      case False
      then show ?thesis by simp
    qed
  qed
  also have "... = seeds n r"
    using assms(2) by (auto simp: seeds_def)
  finally show ?thesis .
qed

text \<open>The three counts certify the two marginal distributions and
  the joint completion probability. The denominator n*m is positive.\<close>

theorem any_rational_rate:
  assumes "1 < n" "0 < m" "r \<le> m"
  shows "0 < card (seeds n m)"
    and "\<forall>d<n. card (fibre (seeds n m) fst d) = m"
    and "\<forall>d<n. card (fibre (seeds n m) (second_gap n r) d) = m"
    and "card (pair_wins n m r) * m = card (seeds n m) * r"
  using assms by (auto simp: first_uniform second_uniform seed_count
    winners_rectangle mult.assoc mult.commute mult.left_commute)

end
