theory Reduction
  imports "HOL-CSP_OpSem.OpSem_Deadlock_Results" "Guard" "DeadlockSKIPSFreedom"   Normalisation
begin


subsection\<open>extchoice\<close>
text\<open>this is added for P = d\<rightarrow>( (a \<rightarrow> b \<rightarrow> P) \<box> (b \<rightarrow> c \<rightarrow> P)) pattern: prefix of external choice\<close>
(*it was named ndet_prefix_ext_choice*)

lemma ndet_ext_choice:
  assumes "P \<sqsubseteq>\<^sub>F\<^sub>D Q" "P \<sqsubseteq>\<^sub>F\<^sub>D R"
  shows "P \<sqsubseteq>\<^sub>F\<^sub>D Q \<box> R"
  using assms by (metis mono_Det_FD Det_id assms(1) assms(2))

lemma generalized_refine_extchoice:
  assumes \<open>I \<noteq> {}\<close> \<open>\<And> i. \<lbrakk> i \<in> I \<rbrakk> \<Longrightarrow> X \<sqsubseteq>\<^sub>F\<^sub>D P(i)\<close>
  shows \<open>X \<sqsubseteq>\<^sub>F\<^sub>D \<box> i\<in>I. P(i)\<close>
  by (metis GlobalNdet_FD_GlobalDet assms(1,2) mono_GlobalNdet_FD_const trans_FD)

lemma generalized_refine_guarded_extchoice:
  assumes (* "finite I" *) \<open>\<exists>i\<in>I. b(i)\<close> \<open>\<And> i. \<lbrakk> i \<in> I; b(i) \<rbrakk> \<Longrightarrow> X \<sqsubseteq>\<^sub>F\<^sub>D P(i)\<close>
  shows \<open>X \<sqsubseteq>\<^sub>F\<^sub>D \<box> i\<in>I. b(i) \<^bold>& P(i)\<close>
proof (unfold GlobalDet_preguard_bis)
  show \<open>X \<sqsubseteq>\<^sub>F\<^sub>D \<box>i \<in> {i \<in> I. b i}. P i\<close>
    by (metis (mono_tags, lifting) GlobalNdet_le_GlobalDet(1) assms(1,2) emptyE mem_Collect_eq
        mono_GlobalNdet_FD_const trans_FD)
qed


(*this is a specific version, a generalised version is provided in line 20
lemma generalized_refine_guarded_extchoice[reduction]:
  assumes (* "finite I" *) \<open>\<exists>i\<in>I. b(i)\<close> \<open>\<And> i. \<lbrakk> i \<in> I; b(i) \<rbrakk> \<Longrightarrow> \<sqinter>a \<in> UNIV \<rightarrow> X \<sqsubseteq>\<^sub>F\<^sub>D P(i)\<close>
  shows \<open>\<sqinter>a \<in> UNIV \<rightarrow> X \<sqsubseteq>\<^sub>F\<^sub>D \<box> i\<in>I. b(i) \<^bold>& P(i)\<close>
  proof (unfold GlobalDet_preguard_bis)
  have \<open>\<box>i \<in> {i \<in> I. b i}. \<sqinter>a \<in> UNIV \<rightarrow> X \<sqsubseteq>\<^sub>F\<^sub>D \<box>i \<in> {i \<in> I. b i}. P i\<close>
    by (auto intro: mono_GlobalDet_FD assms(2))
  also have \<open>\<box>i \<in> {i \<in> I. b i}. \<sqinter>a \<in> UNIV \<rightarrow> X = \<sqinter>a \<in> UNIV \<rightarrow> X\<close>
    apply (rule GlobalDet_id)
    using \<open>\<exists>i\<in>I. b(i)\<close> by blast
  finally show \<open>\<sqinter>a \<in> UNIV \<rightarrow> X \<sqsubseteq>\<^sub>F\<^sub>D \<box>i \<in> {i \<in> I. b i}. P i\<close> .
qed

*)

end