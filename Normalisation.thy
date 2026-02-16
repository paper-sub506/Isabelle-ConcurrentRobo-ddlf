theory Normalisation
  imports   "DeadlockSKIPSFreedom"  
begin

lemma GlobalDet_is_STOP_iff : \<open>\<box>a \<in> A. P a = STOP \<longleftrightarrow> (\<forall>a \<in> A. P a = STOP)\<close>
  by (simp add: STOP_iff_T T_GlobalDet, safe, auto)

lemma GlobalDet_preguard_bis :\<open>\<box>i \<in> I. b i \<^bold>& P i = \<box>i \<in> {i \<in> I. b i}. P i\<close>
proof -
  have \<open>{i \<in> I. b i} \<union> {i \<in> I. \<not> b i} = I\<close> by blast
  hence \<open>\<box> i\<in>I. b i \<^bold>& P i = (\<box>i \<in> {i \<in> I. b i}. b i \<^bold>& P i) \<box> (\<box>i \<in> {i \<in> I. \<not> b i}. b i \<^bold>& P i)\<close>
    by (simp add: GlobalDet_factorization_union)
  also have \<open>\<box>i \<in> {i \<in> I. b i}. b i \<^bold>& P i = \<box>i \<in> {i \<in> I. b i}. P i\<close>
    by (auto intro: mono_GlobalDet_eq)
  also have \<open>\<box>i \<in> {i \<in> I. \<not> b i}. b i \<^bold>& P i = STOP\<close>
    by (smt (verit, ccfv_threshold) GlobalDet_empty GlobalDet_id Guard_def mem_Collect_eq mono_GlobalDet_eq)
  finally show \<open>\<box>i \<in> I. b i \<^bold>& P i = \<box>i \<in> {i \<in> I. b i}. P i\<close> by simp
qed

subsection\<open>extchoice\<close>
text\<open>this is added for P = d\<rightarrow>( (a \<rightarrow> b \<rightarrow> P) \<box> (b \<rightarrow> c \<rightarrow> P)) pattern: prefix of external choice\<close>
(*it was named ndet_prefix_ext_choice*)


lemma bi_extchoice_norm:
"b \<^bold>& P \<box> c \<^bold>& Q = \<box> i\<in>{0..1::nat}. (if i = 0 then b else c) \<^bold>&(if i = 0 then P else Q)"
  apply (simp add: GlobalDet_distrib_unit_bis)
  by (smt (verit, ccfv_threshold) Det_commute GlobalDet_factorization_union GlobalDet_unit 
        atLeast0_atMost_Suc atLeastAtMost_singleton insert_is_Un
      old.nat.distinct(1))


lemma bi_guards_pushed_in_norm: \<open>g1 \<^bold>& ( b \<^bold>& P) \<box> g2  \<^bold>& ( c \<^bold>& Q) = ( g1 \<and> b ) \<^bold>& P \<box> ( g2 \<and> c ) \<^bold>& Q\<close>
  by (simp add: Guard_def)


lemma bi_extchoice_guard_pushed_norm:
"g1 \<^bold>& ( b \<^bold>& P) \<box> g2  \<^bold>& ( c \<^bold>& Q)= \<box> i\<in>{0..1::nat}. (if i = 0 then g1 \<and> b else g2 \<and> c) \<^bold>&(if i = 0 then P else Q)"
  by (metis bi_extchoice_norm bi_guards_pushed_in_norm)

text\<open>to push an binary operator term\<open>(\<box>)\<close> into generalized extchoice, this proof does not use induction \<close>
lemma biextchoic_normalization:
  "(\<box> i\<in>{0..n::nat}. b(i) \<^bold>& P(i)) \<box> c \<^bold>& Q 
   = (\<box> i\<in>{0..n+1}. (if i \<le> n then b(i) else c) \<^bold>& (if i \<le> n then P(i) else Q))"
 (is "?lhs = ?rhs")
proof -
  have 1:"{0..Suc n} = insert (Suc n) {0..n}"
    by (simp add: atLeast0_atMost_Suc)
  have "?rhs = 
        c \<^bold>& Q \<box> (\<box>i\<in>{0..n}. (if i \<le> n then b i else c) \<^bold>& (if i \<le> n then P i else Q))"
    by (simp add: 1 GlobalDet_distrib_unit)
  also have "... = (\<box>i\<in>{0..n}. (if i \<le> n then b i else c) \<^bold>& (if i \<le> n then P i else Q)) \<box> c \<^bold>& Q"
    by (meson Det_commute)
  also have "... = (\<box>i\<in>{0..n}. (b i) \<^bold>& (P i)) \<box> c \<^bold>& Q"
  proof -
    have "(\<box>i\<in>{0..n}. (if i \<le> n then b i else c) \<^bold>& (if i \<le> n then P i else Q)) = (\<box>i\<in>{0..n}. (b i) \<^bold>& (P i))"
      by (rule mono_GlobalDet_eq, simp)
    thus ?thesis by simp
  qed
  finally show ?thesis ..
qed


subsection\<open>guard\<close>

lemma guard_pushed_in: \<open>g1 \<^bold>& (g2 \<^bold>& P ) = ( g1 \<and> g2 ) \<^bold>& P\<close>
  by (simp add: Guard_def)

(*
lemma biextchoic_normalization_guard_pushed:"(\<box> i\<in>{0..n::nat}. g(i) \<^bold>& ( b(i) \<^bold>& P(i))) \<box> k \<^bold>& (c \<^bold>& Q) 
   = (\<box> i\<in>{0..n+1}. (if i \<le> n then (g(i)\<and> b(i)) else (k \<and> c)) \<^bold>& (if i \<le> n then P(i) else Q))"
 (is "?lhs = ?rhs")
proof -
  have 1:"{0..Suc n} = insert (Suc n) {0..n}"
    by (simp add: atLeast0_atMost_Suc)
  have "?rhs = 
      ( (k \<and> c) \<^bold>& Q) \<box> (\<box> i\<in>{0..n}. (if i \<le> n then (g(i)\<and> b(i)) else (k \<and> c)) \<^bold>& (if i \<le> n then P(i) else Q))"
    by (simp add: 1 GlobalDet_distrib_unit)
  also have "... = (\<box> i\<in>{0..n}. (if i \<le> n then (g(i)\<and> b(i)) else (k \<and> c)) \<^bold>& (if i \<le> n then P(i) else Q)) \<box> ( (k \<and> c) \<^bold>& Q)"
    by (meson Det_commute)
  also have "... = (\<box> i\<in>{0..n}. (if i \<le> n then (g(i)\<and> b(i)) else (k \<and> c)) \<^bold>& (if i \<le> n then P(i) else Q)) \<box>  (k \<^bold>&( c \<^bold>& Q))"
    by (simp add: Guard_def)
  also have "... = (\<box> i\<in>{0..n}. ( (g(i)\<and> b(i)) \<^bold>& P(i)) )\<box>  k \<^bold>&( c \<^bold>& Q)"
    by (metis biextchoic_normalization calculation guard_pushed_in)
  also have "... = (\<box> i\<in>{0..n::nat}. g(i) \<^bold>& ( b(i) \<^bold>& P(i))) \<box> k \<^bold>& (c \<^bold>& Q)"
    by (simp add: guard_pushed_in)
  have "?lhs = (\<box> i\<in>{0..n::nat}. (g(i)\<and> b(i)) \<^bold>& P(i)) \<box> k \<^bold>& (c \<^bold>& Q)"
    by (simp add: guard_pushed_in)
  finally show ?thesis .
qed
*)


text\<open>for P that has no guard (i.e., guard = True)\<close>
lemma biextchoic_normalization_nguard:
  "(\<box> i\<in>{0..n::nat}. b(i) \<^bold>& P(i)) \<box> Q 
   = (\<box> i\<in>{0..n+1}. (if i \<le> n then b(i) else True) \<^bold>& (if i \<le> n then P(i) else Q))"
  (is "?lhs = ?rhs")
proof -
  have "?lhs = (\<box> i\<in>{0..n::nat}. b(i) \<^bold>& P(i)) \<box> True \<^bold>& Q" by simp
  also have "... = ?rhs"
    using biextchoic_normalization by blast
  finally show ?thesis .
qed
(*
lemma biextchoic_normalization_single_guard:
  "(\<box> i\<in>{0..n::nat}. g(i) \<^bold>& (b(i) \<^bold>& P(i))) \<box> c \<^bold>& Q 
   = (\<box> i\<in>{0..n+1}. (if i \<le> n then (g(i) \<and> b(i)) else c) \<^bold>& (if i \<le> n then P(i) else Q))"
  (is "?lhs = ?rhs")
proof -
  have "?lhs = (\<box> i\<in>{0..n::nat}.  g(i) \<^bold>& (b(i) \<^bold>& P(i))) \<box> (True \<and> c) \<^bold>& Q" by simp
  also have "... = (\<box> i\<in>{0..n::nat}.  (g(i)\<and>  b(i)) \<^bold>& P(i)) \<box> (True \<and> c) \<^bold>& Q"
    by (metis Guard_def)
  also have "... = ?rhs"
    by (simp add: biextchoic_normalization)
  finally show ?thesis .
qed

lemma biextchoic_normalization_nguard_prefix:
  "(\<box> i\<in>{0..n::nat}. b(i) \<^bold>& P(i)) \<box> (a \<rightarrow> Q) 
   = (\<box> i\<in>{0..n+1}. (if i \<le> n then b(i) else True) \<^bold>& (if i \<le> n then P(i) else a \<rightarrow> Q))"
  (is "?lhs = ?rhs")
  using biextchoic_normalization_nguard by blast

*)


lemma bi_extchoice_nguard_norm:
"b \<^bold>& P \<box> Q = \<box> i\<in>{0..1::nat}. (if i = 0 then b else True) \<^bold>&(if i = 0 then P else Q)"
  by (simp add: GlobalDet_distrib_unit_bis Guard_def atLeast0_atMost_Suc insert_commute)

lemma bi_extchoice_nguard_norm':
"P \<box> b \<^bold>& Q = \<box> i\<in>{0..1::nat}. (if i = 0 then True else b) \<^bold>&(if i = 0 then P else Q)"
  by (simp add: GlobalDet_distrib_unit_bis Guard_def atLeast0_atMost_Suc insert_commute)

lemma prefix_Skip_no_initial_tick : \<open> (a\<rightarrow> P)\<^sup>0 \<inter> range tick = {}\<close>
  by (simp add: image_iff initials_write0)


lemma write_prefix_Skip_no_initial_tick : \<open>(c\<^bold>.a \<rightarrow>  P)\<^sup>0 \<inter> range tick = {}\<close>
  by (simp add: prefix_Skip_no_initial_tick write_is_write0)


lemma write_prefix_Skip_no_initial_tick0 : \<open>(c\<^bold>!a \<rightarrow> P)\<^sup>0 \<inter> range tick = {}\<close>
  by (simp add: prefix_Skip_no_initial_tick write_is_write0)


lemma read_prefix_Skip_no_initial_tick : \<open>(c\<^bold>?a \<rightarrow> P a)\<^sup>0 \<inter> range tick = {}\<close>
  by (metis (mono_tags, lifting) Int_emptyI event\<^sub>p\<^sub>t\<^sub>i\<^sub>c\<^sub>k.simps(4) image_iff initials_Mprefix
      read_def)
end