(*<*)
\<comment>\<open> ******************************************************************** 
 * This file shall be integrated into HOL-CSP library
 * This file contains lemmas for the operators Guard and Interrupt-Sequential
 ******************************************************************************\<close>
(*>*)
theory "Guard"
  imports "HOL-CSP_OpSem.Operational_Semantics_Laws"
begin

section\<open>Guard\<close>

definition Guard :: \<open>bool \<Rightarrow> ('a, 'r) process\<^sub>p\<^sub>t\<^sub>i\<^sub>c\<^sub>k \<Rightarrow> ('a, 'r) process\<^sub>p\<^sub>t\<^sub>i\<^sub>c\<^sub>k \<close> (infixl \<open>\<^bold>&\<close> 84)
  where \<open>b \<^bold>& P \<equiv> if b then P else STOP\<close>

lemma Guard_cont [simp] : \<open>cont P \<Longrightarrow> cont (\<lambda>x. b \<^bold>& P x)\<close>
  by (simp add: Guard_def)


lemma Guard_True [simp] : \<open>True \<^bold>& P = P\<close>
  by (simp add: Guard_def)

lemma Guard_False [simp] : \<open>False \<^bold>& P = STOP\<close>
  by (simp add: Guard_def)

lemma Guard_STOP [simp] : \<open>b \<^bold>& STOP = STOP\<close>
  by (simp add: Guard_def)


lemma Guard_Ndet : \<open>b \<^bold>& (P \<sqinter> Q) = b \<^bold>& P \<sqinter> b \<^bold>& Q\<close>
  by (simp add: Guard_def)

lemma Guard_Det : \<open>b \<^bold>& (P \<box> Q) = b \<^bold>& P \<box> b \<^bold>& Q\<close>
  by (simp add: Guard_def)

lemma Guard_Sliding : \<open>b \<^bold>& (P \<rhd> Q) = b \<^bold>& P \<rhd> b \<^bold>& Q\<close>
  by (simp add: Guard_def Sliding_id)

lemma Guard_Seq : \<open>b \<^bold>& (P \<^bold>; Q) = b \<^bold>& P \<^bold>; b \<^bold>& Q\<close>
  by (simp add: Guard_def)

lemma Guard_Sync : \<open>b \<^bold>& (P \<lbrakk>S\<rbrakk> Q) = b \<^bold>& P \<lbrakk>S\<rbrakk> b \<^bold>& Q\<close>
  by (simp add: Guard_def)


lemma Guard_Mprefix : \<open>b \<^bold>& (\<box>a\<in>A \<rightarrow> P a) = \<box>a\<in>{a. a \<in> A \<and> b} \<rightarrow> P a\<close>
  by (simp add: Guard_def )

lemma Guard_Mndetprefix : \<open>b \<^bold>& (\<sqinter>a\<in>A \<rightarrow> P a) = \<sqinter>a\<in>{a. a \<in> A \<and> b} \<rightarrow> P a\<close>
  by (simp add: Guard_def )


lemma Guard_Interrupt : \<open>b \<^bold>& (P \<triangle> Q) = b \<^bold>& P \<triangle> b \<^bold>& Q\<close>
  by (simp add: Guard_def )


lemma Guard_Throw : \<open>b \<^bold>& (P \<Theta> a\<in>A. Q a) = b \<^bold>& P \<Theta> a\<in>A. b \<^bold>& Q a\<close>
  by (simp add: Guard_def)

lemma Guard_Hiding : \<open>b \<^bold>& (P \ S) = b \<^bold>& P \ S\<close>
  by (simp add: Guard_def )

lemma Guard_Renaming : \<open>b \<^bold>& Renaming P f g = Renaming (b \<^bold>& P) f g\<close>
  by (simp add: Guard_def)


lemma initials_Guard : \<open>(b \<^bold>& P)\<^sup>0 = (if b then P\<^sup>0 else {})\<close>
  by (simp add: Guard_def)


lemma (in After) After_Guard : \<open>(b \<^bold>& P) after a = (if b then P after a else \<Psi> STOP a)\<close>
  by (simp add : Guard_def After_STOP)

lemma (in AfterExt) After_Guard :
  \<open>(b \<^bold>& P) after\<^sub>\<checkmark> e = (  if b then P after\<^sub>\<checkmark> e
                       else case e of ev a \<Rightarrow> \<Psi> STOP a | \<checkmark>(r) \<Rightarrow> \<Omega> STOP r)\<close>
  by (simp add: After\<^sub>t\<^sub>i\<^sub>c\<^sub>k_STOP Guard_def)

lemma (in OpSemTransitions) \<tau>_trans_Guard :
  \<open>P \<leadsto>\<^sub>\<tau> P' \<Longrightarrow> b \<Longrightarrow> b \<^bold>& P \<leadsto>\<^sub>\<tau> b \<^bold>& P'\<close> by simp



section\<open>Interrupt_Sequential\<close>

lemma non_terminating_Interrupt_Seq :
  \<open>(P \<triangle> Q) \<^bold>; R = P \<triangle> (Q \<^bold>; R)\<close> (is \<open>?lhs = ?rhs\<close>)
  if \<open>non_terminating P\<close> and \<open>Q\<^sup>0 \<inter> range tick = {}\<close>
proof -
  have non_ter [simp] : \<open>t @ [\<checkmark>(r)] \<in> \<T> P \<longleftrightarrow> False\<close> for t r
    by (metis \<open>non_terminating P\<close> non_terminating_is_right non_tickFree_tick tickFree_append_iff)
  have not_tick_init : \<open>[\<checkmark>(r)] \<in> \<T> Q \<longleftrightarrow> False\<close> for r
    by (meson disjoint_iff initials_memI rangeI \<open>Q\<^sup>0 \<inter> range tick = {}\<close>)
  show \<open>?lhs = ?rhs\<close>
  proof (rule Process_eq_optimizedI)
    fix t assume \<open>t \<in> \<D> ?lhs\<close>
    then consider \<open>t \<in> \<D> P\<close> | u v where \<open>t = u @ v\<close> \<open>u \<in> \<T> P\<close> \<open>tF u\<close> \<open>v \<in> \<D> Q\<close>
      | u v r u1 u2 where \<open>t = u @ v\<close> \<open>u @ [\<checkmark>(r)] = u1 @ u2\<close> \<open>u1 \<in> \<T> P\<close> \<open>tF u1\<close> \<open>u2 \<in> \<T> Q\<close> \<open>v \<in> \<D> R\<close>
      by (auto simp add: D_Seq Interrupt_projs)
    thus \<open>t \<in> \<D> ?rhs\<close>
    proof cases
      show \<open>t \<in> \<D> P \<Longrightarrow> t \<in> \<D> ?rhs\<close> by (simp add: D_Seq D_Interrupt)
    next
      show \<open>t = u @ v \<Longrightarrow> u \<in> \<T> P \<Longrightarrow> tF u \<Longrightarrow> v \<in> \<D> Q \<Longrightarrow> t \<in> \<D> ?rhs\<close> for u v
        by (auto simp add: D_Interrupt D_Seq)
    next
      fix u v r u1 u2 assume \<open>t = u @ v\<close> \<open>u @ [\<checkmark>(r)] = u1 @ u2\<close>
        \<open>u1 \<in> \<T> P\<close> \<open>tF u1\<close> \<open>u2 \<in> \<T> Q\<close> \<open>v \<in> \<D> R\<close>
      from this(2, 4, 5) obtain u2'
        where \<open>u = u1 @ u2'\<close> \<open>u2 = u2' @ [\<checkmark>(r)]\<close>
        by (metis (no_types) T_nonTickFree_imp_decomp append.assoc
            append1_eq_conv non_tickFree_tick tickFree_append_iff)
      with \<open>tF u1\<close> \<open>u1 \<in> \<T> P\<close> \<open>u2 \<in> \<T> Q\<close> \<open>v \<in> \<D> R\<close> show \<open>t \<in> \<D> ?rhs\<close>
        by (simp add: \<open>t = u @ v\<close> D_Seq D_Interrupt) blast
    qed
  next
    show \<open>t \<in> \<D> ?rhs \<Longrightarrow> t \<in> \<D> ?lhs\<close> for t
      by (simp add: Interrupt_projs Seq_projs) (metis append_assoc)
  next
    fix t X assume \<open>(t, X) \<in> \<F> ?lhs\<close> \<open>t \<notin> \<D> ?lhs\<close>
    then consider \<open>(t, X \<union> range tick) \<in> \<F> (P \<triangle> Q)\<close> \<open>tF t\<close>
      | u r v where \<open>t = u @ v\<close> \<open>u @ [\<checkmark>(r)] \<in> \<T> (P \<triangle> Q)\<close> \<open>(v, X) \<in> \<F> R\<close>
      by (auto simp add: Seq_projs)
    thus \<open>(t, X) \<in> \<F> ?rhs\<close>
    proof cases
      assume \<open>(t, X \<union> range tick) \<in> \<F> (P \<triangle> Q)\<close> \<open>tF t\<close>
      with \<open>t \<notin> \<D> ?lhs\<close> consider \<open>(t, X \<union> range tick) \<in> \<F> P\<close> \<open>tF t\<close> \<open>([], X \<union> range tick) \<in> \<F> Q\<close>
        | t1 t2 where \<open>t = t1 @ t2\<close> \<open>t1 \<in> \<T> P\<close> \<open>tF t1\<close> \<open>(t2, X \<union> range tick) \<in> \<F> Q\<close> \<open>t2 \<noteq> []\<close>
        by (auto simp add: Interrupt_projs D_Seq)
      thus \<open>(t, X) \<in> \<F> ?rhs\<close>
      proof cases
        show \<open>\<lbrakk>(t, X \<union> range tick) \<in> \<F> P; tF t; ([], X \<union> range tick) \<in> \<F> Q\<rbrakk>
              \<Longrightarrow> (t, X) \<in> \<F> ?rhs\<close>
          by (auto simp add: F_Interrupt F_Seq intro: is_processT4)
      next
        show \<open>\<lbrakk>t = t1 @ t2; t1 \<in> \<T> P; tF t1; (t2, X \<union> range tick) \<in> \<F> Q; t2 \<noteq> []\<rbrakk>
              \<Longrightarrow> (t, X) \<in> \<F> ?rhs\<close> for t1 t2
          by (use \<open>tF t\<close> in \<open>auto simp add: F_Interrupt F_Seq\<close>)
      qed
    next
      fix u r v assume \<open>t = u @ v\<close> \<open>u @ [\<checkmark>(r)] \<in> \<T> (P \<triangle> Q)\<close> \<open>(v, X) \<in> \<F> R\<close>
      then obtain u1 u2 where \<open>u @ [\<checkmark>(r)] = u1 @ u2\<close> \<open>u1 \<in> \<T> P\<close> \<open>tF u1\<close> \<open>u2 \<in> \<T> Q\<close>
        by (auto simp add: T_Interrupt)
      from \<open>u @ [\<checkmark>(r)] = u1 @ u2\<close> \<open>u1 \<in> \<T> P\<close> obtain u2'
        where \<open>u2 = u2' @ [\<checkmark>(r)]\<close> \<open>u = u1 @ u2'\<close>
        by (metis append.right_neutral append_butlast_last_id
            butlast_append butlast_snoc last_appendR last_snoc non_ter)
      thus \<open>(t, X) \<in> \<F> ?rhs\<close>
        apply (simp add: F_Interrupt \<open>t = u @ v\<close> Seq_projs)
        by (metis Nil_is_append_conv \<open>(v, X) \<in> \<F> R\<close> \<open>tF u1\<close> \<open>u @ [\<checkmark>(r)] = u1 @ u2\<close> \<open>u1 \<in> \<T> P\<close> \<open>u2 \<in> \<T> Q\<close>
            append.right_neutral not_tick_init same_append_eq)
    qed
  next
    fix t X assume \<open>(t, X) \<in> \<F> ?rhs\<close> \<open>t \<notin> \<D> ?rhs\<close>
    then consider \<open>(t, X) \<in> \<F> P\<close> \<open>tF t\<close> \<open>([], X) \<in> \<F> (Q \<^bold>; R)\<close>
      | u v where \<open>t = u @ v\<close> \<open>u \<in> \<T> P\<close> \<open>tF u\<close> \<open>(v, X) \<in> \<F> (Q \<^bold>; R)\<close> \<open>v \<noteq> []\<close>
      apply (simp add: Interrupt_projs T_Seq Cons_eq_append_conv)
      by (smt (verit, best) D_T is_processT3_TR_append not_tick_init self_append_conv2)
    thus \<open>(t, X) \<in> \<F> ?lhs\<close>
    proof cases
      show \<open>(t, X) \<in> \<F> P \<Longrightarrow> tF t \<Longrightarrow> ([], X) \<in> \<F> (Q \<^bold>; R) \<Longrightarrow> (t, X) \<in> \<F> ?lhs\<close>
        apply (simp add: F_Seq F_Interrupt)
        by (metis (mono_tags, lifting) F_T append.right_neutral f_inv_into_f is_processT5 non_ter
            not_tick_init)
    next
      show \<open>t = u @ v \<Longrightarrow> u \<in> \<T> P \<Longrightarrow> tF u \<Longrightarrow> (v, X) \<in> \<F> (Q \<^bold>; R) \<Longrightarrow> v \<noteq> [] \<Longrightarrow> (t, X) \<in> \<F> ?lhs\<close> for u v
        apply (simp add: F_Seq Interrupt_projs)
        by (smt (verit, best) append_assoc)
    qed
  qed
qed
lemma non_terminating_Interrupt_Seq_write0 :
  assumes \<open>non_terminating P\<close>
  shows
\<open>(P \<triangle> (a\<rightarrow> Q) )\<^bold>; R = P \<triangle> ((a\<rightarrow>Q) \<^bold>; R)\<close> (is \<open>?lhs = ?rhs\<close>)

  apply (rule non_terminating_Interrupt_Seq)
   apply (simp add: assms)
  apply auto
  by (simp add: initials_write0)
lemma non_terminating_Interrupt_Seq_read :
  assumes "non_terminating P" "inj a"
  shows\<open>(P \<triangle> (a\<^bold>?x\<rightarrow> Q) )\<^bold>; R = P \<triangle> ((a\<^bold>?x\<rightarrow>Q) \<^bold>; R)\<close> (is \<open>?lhs = ?rhs\<close>)
  apply (rule non_terminating_Interrupt_Seq)
   apply (simp add: assms)
  apply auto
  by (simp add: image_iff initials_Mprefix read_def)
lemma non_terminating_Interrupt_Seq_read_prefix :
  assumes "non_terminating P" "inj a"
  shows\<open>((P \<triangle> (a\<^bold>?x\<rightarrow> Q) )\<^bold>; (b\<rightarrow>R) )=( P \<triangle> ((a\<^bold>?x\<rightarrow>Q) \<^bold>; (b\<rightarrow>R)))\<close> (is \<open>?lhs = ?rhs\<close>)
  apply (rule non_terminating_Interrupt_Seq)
   apply (simp add: assms)
  apply auto
  by (simp add: image_iff initials_Mprefix read_def)


lemma non_terminating_Interrupt_Seq_read_prefix_assm :
  assumes "non_terminating P" "inj a"
  shows\<open>((P \<triangle> (a\<^bold>?x\<rightarrow> ((if b then P else c \<rightarrow> Q))) )\<^bold>; (b\<rightarrow>R) )=( P \<triangle> ((a\<^bold>?x\<rightarrow>((if b then P else c \<rightarrow> Q))) \<^bold>; (b\<rightarrow>R)))\<close> 
  apply (rule non_terminating_Interrupt_Seq)
   apply (simp add: assms)
  apply auto
  apply (simp add: image_iff initials_Mprefix read_def)
  by (simp add: image_iff initials_Mprefix read_def)

end