theory Inductive_Deadlock_Freedom
  imports "HOL-CSP_OpSem.OpSem_Deadlock_Results" "Guard" "DeadlockSKIPSFreedom" Reduction
begin

text\<open>this extends iterate i indefinitely, allowing P to be prefixed by an arbitrary but finite number (>0) of Mndetprefix, with the number of iterations being Ndet\<close>
definition GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations :: \<open>('a, 'r) process\<^sub>p\<^sub>t\<^sub>i\<^sub>c\<^sub>k \<Rightarrow> ('a, 'r) process\<^sub>p\<^sub>t\<^sub>i\<^sub>c\<^sub>k\<close> (\<open>(DFI\<^sup>\<checkmark> _)\<close> [1000] 999)
  where \<open>DFI\<^sup>\<checkmark> P \<equiv> \<sqinter>i \<in> {0<..}. iterate i\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P\<close>


text \<open>This new operator, which uses the * syntax, says that we can perform 0 or more events and then behave as P. These two operators  ought to be linked together with some lemmas.\<close>
definition GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations' :: \<open>('a, 'r) process\<^sub>p\<^sub>t\<^sub>i\<^sub>c\<^sub>k \<Rightarrow> ('a, 'r) process\<^sub>p\<^sub>t\<^sub>i\<^sub>c\<^sub>k\<close> (\<open>(DFI\<^sup>*\<^sup>\<checkmark> _)\<close> [1000] 999)
  where \<open>DFI\<^sup>*\<^sup>\<checkmark> P \<equiv> \<sqinter>i \<in> UNIV. iterate i\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P\<close>
  (* UNIV = {0..} *)

(*
notation GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations ("(DFI\<^sup>\<checkmark> _)" [1000] 999)
notation GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations' ("(DFI\<^sup>*\<^sup>\<checkmark> _)" [1000] 999)
*)

lemma GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_is_Ndet_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations : \<open>DFI\<^sup>*\<^sup>\<checkmark>P = P \<sqinter> DFI\<^sup>\<checkmark> P\<close>
proof -
  have \<open>UNIV = insert (0 :: nat) {0<..}\<close> by fast
  have \<open>DFI\<^sup>*\<^sup>\<checkmark>P = \<sqinter> i\<in>UNIV. iterate i\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow>  X) \<sqinter> SKIPS UNIV)\<cdot>P\<close>
    by (simp add: GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_def)
  also have \<open>\<dots> = iterate 0\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P \<sqinter>
                  (\<sqinter> i\<in>{0<..}. iterate i\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P)\<close>
    apply (subst \<open>UNIV = insert (0 :: nat) {0<..}\<close>)
    apply (subst GlobalNdet_distrib_unit)
    by simp_all
  also have \<open>iterate 0\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P = P\<close> by simp
  also have \<open>(\<sqinter> i\<in>{0<..}. iterate i\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P) = DFI\<^sup>\<checkmark>P\<close>
    by (simp add: GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_def)
  finally show \<open>DFI\<^sup>*\<^sup>\<checkmark>P = P \<sqinter> DFI\<^sup>\<checkmark>P\<close> .
qed


lemma GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_Mndetprefix : \<open>DFI\<^sup>*\<^sup>\<checkmark>((\<sqinter>a\<in>UNIV \<rightarrow> P) \<sqinter> SKIPS UNIV) = DFI\<^sup>\<checkmark> P\<close>
proof -
  have \<open>DFI\<^sup>*\<^sup>\<checkmark>((\<sqinter>a\<in>UNIV \<rightarrow> P) \<sqinter> SKIPS UNIV) =
        \<sqinter>i\<in>UNIV. iterate i\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>((\<sqinter>a\<in>UNIV \<rightarrow> P) \<sqinter> SKIPS UNIV)\<close>
    by (simp add: GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_def)
  also have \<open>\<dots> = \<sqinter> i\<in>UNIV. iterate (Suc i)\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P\<close>
    by (rule mono_GlobalNdet_eq) (simp del: iterate_Suc add: iterate_Suc2)
  also have \<open>\<dots> = \<sqinter> i\<in>{0<..}. iterate i\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P\<close>
    by (auto simp add: inj_on_mapping_over_GlobalNdet[of Suc UNIV, simplified]
        greaterThan_0 intro: mono_GlobalNdet_eq)
  also have \<open>\<dots> = DFI\<^sup>\<checkmark>P\<close> by (simp add: GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_def)
  finally show \<open>DFI\<^sup>*\<^sup>\<checkmark>((\<sqinter>a\<in>UNIV \<rightarrow> P) \<sqinter> SKIPS UNIV) = DFI\<^sup>\<checkmark>P\<close> .
qed


lemma GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_is_one_step_ahead_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations' :
  \<open>DFI\<^sup>\<checkmark> P = (\<sqinter>a\<in>UNIV \<rightarrow> DFI\<^sup>*\<^sup>\<checkmark>P) \<sqinter> SKIPS UNIV\<close>
proof (unfold GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_def GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_def)
  have * : \<open>{0<..} = {Suc 0<..} \<union> {Suc 0}\<close> by auto
  have ** : \<open>Suc ` {0<..} = {Suc 0<..}\<close>
    by (metis atLeast_Suc_greaterThan image_add_atLeast plus_1_eq_Suc)
  have *** : \<open>i \<in> {Suc 0<..} \<Longrightarrow> inv_into {0<..} Suc i = nat.pred i\<close> for i
    by (metis "**" f_inv_into_f nat.sel(2))
  have **** : \<open>Suc 0 < i \<Longrightarrow> iterate i\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P =
                             (\<sqinter>a\<in>UNIV \<rightarrow> iterate (nat.pred i)\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P) \<sqinter> SKIPS UNIV\<close> for i
    by (cases i) simp_all
  have \<open>\<sqinter>i\<in>{0<..}. iterate i\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P =
        (\<sqinter>i\<in>{Suc 0<..}. iterate i\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P) \<sqinter> ((\<sqinter>a\<in>UNIV \<rightarrow> P) \<sqinter> SKIPS UNIV)\<close>
    by (subst "*", subst GlobalNdet_factorization_union[symmetric]) simp_all
  also have \<open>\<sqinter>i\<in>{Suc 0<..}. iterate i\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P = \<sqinter>i\<in>{0<..}. iterate (Suc i)\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P\<close>
    apply (subst inj_on_mapping_over_GlobalNdet[of Suc \<open>{0<..}\<close>])
     apply (solves simp)
    apply (simp add: "**")
    apply (rule mono_GlobalNdet_eq)
    by (simp add: "***" "****")
    

  also have \<open>\<dots> \<sqinter> ((\<sqinter>a\<in>UNIV \<rightarrow> P) \<sqinter> SKIPS UNIV) =
             (\<sqinter>a\<in>UNIV \<rightarrow> \<sqinter>i\<in>UNIV. iterate i\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P) \<sqinter> SKIPS UNIV\<close>
  (is \<open>?lhs = ?rhs\<close>)
  proof (subst Process_eq_spec, safe)
    show \<open>t \<in> \<D> ?lhs \<Longrightarrow> t \<in> \<D> ?rhs\<close> for t
      by (simp add: D_Ndet D_GlobalNdet D_Mndetprefix' iterate_Mndetprefix_SKIPS_is
          D_iterate_Mndetprefix_UNIV D_SKIPS) blast
  next
    show \<open>t \<in> \<D> ?rhs \<Longrightarrow> t \<in> \<D> ?lhs\<close> for t
      by (auto simp add: D_Ndet D_GlobalNdet D_Mndetprefix' iterate_Mndetprefix_SKIPS_is
          D_iterate_Mndetprefix_UNIV D_SKIPS split: if_split_asm)
  next
    show \<open>(t, X) \<in> \<F> ?lhs \<Longrightarrow> (t, X) \<in> \<F> ?rhs\<close> for t X
      apply (cases t; cases \<open>tl t\<close>, simp_all add: F_Ndet F_GlobalNdet F_Mndetprefix' iterate_Mndetprefix_SKIPS_is
          F_iterate_Mndetprefix_UNIV F_SKIPS split: if_split_asm)
          apply blast
         apply blast apply blast
         apply (metis One_nat_def append_Nil event\<^sub>p\<^sub>t\<^sub>i\<^sub>c\<^sub>k.exhaust insertI1 last_snoc lessThan_Suc zero_neq_one)
        apply blast defer apply blast 
      apply safe
      using lessThan_0 apply auto[1]
                          apply simp_all
      apply (simp_all add: lessThan_Suc)
      apply (metis Zero_not_Suc lessI) 
                      apply (metis gr_implies_not_zero) 
      using is_ev_def apply (blast+)[5]
      apply (metis Suc_lessD bot.extremum_strict)
      apply (metis Suc_lessD bot.extremum_strict)
      apply blast
             apply (meson is_ev_def tickFree_Cons_iff)
      apply (metis Zero_not_Suc append.right_neutral insertI1 lessThan_Suc lessThan_empty_iff tickFree_Cons_iff)
      apply (metis bot.extremum_strict)
      apply force
         apply (metis front_tickFree_Cons_iff front_tickFree_append is_ev_def list.distinct(1))
        apply (simp add: Cons_eq_append_conv)
        apply safe
         apply (metis insertI1 lessThan_Suc lessThan_empty_iff list.size(3) n_not_Suc_n tickFree_Nil)
        apply (metis Zero_not_Suc insertI1 lessThan_Suc lessThan_empty_iff tickFree_Cons_iff)
       apply (metis less_zeroE)
      by auto
  next
    show \<open>(t, X) \<in> \<F> ?rhs \<Longrightarrow> (t, X) \<in> \<F> ?lhs\<close> for t X
      apply (simp add: F_Ndet F_GlobalNdet F_Mndetprefix' iterate_Mndetprefix_SKIPS_is
          F_iterate_Mndetprefix_UNIV F_SKIPS lessThan_empty_iff split: if_split_asm)
       
          apply auto
      apply (metis append.right_neutral event\<^sub>p\<^sub>t\<^sub>i\<^sub>c\<^sub>k.disc(1) greaterThan_def insertI1 length_Cons lessThan_Suc mem_Collect_eq
          tickFree_Cons_iff zero_less_Suc) 
      by (metis append_Cons event\<^sub>p\<^sub>t\<^sub>i\<^sub>c\<^sub>k.disc(1) greaterThan_0 lessThan_iff less_Suc_eq rangeI tickFree_Cons_iff)
  qed

  finally show \<open>\<sqinter>i\<in>{0<..}. iterate i\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P =
        (\<sqinter>a\<in>UNIV \<rightarrow> \<sqinter>i\<in>UNIV. iterate i\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P) \<sqinter> SKIPS UNIV\<close> .
qed

lemma one_step_ahead_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_FD_iff_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_FD :
  \<open>((\<sqinter>a\<in>UNIV \<rightarrow> DFI\<^sup>*\<^sup>\<checkmark>P) \<sqinter> SKIPS UNIV \<sqsubseteq>\<^sub>F\<^sub>D Q) = (DFI\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>F\<^sub>D Q)\<close>
  by (simp add: GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_is_one_step_ahead_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations')

(*
lemma "DFI\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>F\<^sub>D \<sqinter>a\<in>UNIV \<rightarrow> DFI\<^sup>*\<^sup>\<checkmark>P"
  by (simp add: GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_is_one_step_ahead_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations' Ndet_FD_self_right
      Ndet_commute)


lemma "DFI\<^sup>*\<^sup>\<checkmark>P \<sqsubseteq>\<^sub>F\<^sub>D DFI\<^sup>\<checkmark> P"
  by (simp add: GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_is_Ndet_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations Ndet_FD_self_right)
*)

text \<open>This law would allow us to break down the proof into an initial event step, followed by an arbitrary number  of steps. Then we could try and prove laws like the one below.
This means that if Q can do some number of events and then behave as P, then Q prefixed by a  can also do some number of steps and then behave as P.\<close>
lemma eat_lemma: \<open>DFI\<^sup>*\<^sup>\<checkmark>P \<sqsubseteq>\<^sub>F\<^sub>D a \<rightarrow> Q\<close> if \<open>DFI\<^sup>*\<^sup>\<checkmark>P \<sqsubseteq>\<^sub>F\<^sub>D Q\<close>
proof (rule trans_FD)
  
  show \<open>DFI\<^sup>*\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>F\<^sub>D \<sqinter>a\<in>UNIV \<rightarrow> Q\<close>
    apply (subst GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_is_Ndet_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations)
    by (metis (no_types, lifting) GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_is_one_step_ahead_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'
        Ndet_FD_self_right Ndet_commute dual_order.trans mono_Mndetprefix_FD that)
  next
  show \<open>(\<sqinter>a\<in>UNIV \<rightarrow> Q) \<sqsubseteq>\<^sub>F\<^sub>D a \<rightarrow> Q\<close>
    by (simp add: prefix_proving_Mndetprefix_UNIV_ref(3))
qed


lemma eat_lemma_read:
assumes "inj a" "\<And> v. DFI\<^sup>*\<^sup>\<checkmark>P \<sqsubseteq>\<^sub>F\<^sub>D Q v"
shows "DFI\<^sup>*\<^sup>\<checkmark>P \<sqsubseteq>\<^sub>F\<^sub>D a\<^bold>?x \<rightarrow> Q x"
  using assms
  by (smt (verit) FD_iff_eq_Ndet GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_is_Ndet_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations
      GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_is_one_step_ahead_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations' Ndet_FD_self_left Ndet_FD_self_right assms(1,2) empty_not_UNIV
      mono_Ndet_FD order_antisym_conv read_proving_Mndetprefix_UNIV_ref)


lemma eat_lemma_write:
  assumes "DFI\<^sup>*\<^sup>\<checkmark>P \<sqsubseteq>\<^sub>F\<^sub>D Q"
  shows "DFI\<^sup>*\<^sup>\<checkmark>P \<sqsubseteq>\<^sub>F\<^sub>D a\<^bold>!v \<rightarrow> Q"
  by (simp add: assms eat_lemma write_is_write0)


lemma eat_lemma_write':
  assumes "DFI\<^sup>*\<^sup>\<checkmark>P \<sqsubseteq>\<^sub>F\<^sub>D Q"
  shows "DFI\<^sup>*\<^sup>\<checkmark>P \<sqsubseteq>\<^sub>F\<^sub>D a\<^bold>.v \<rightarrow> Q"  
  by (simp add: eat_lemma assms write_is_write0)

lemma GlobalNdet_reduce_prefix:
  assumes "DFI\<^sup>*\<^sup>\<checkmark>P \<sqsubseteq>\<^sub>F\<^sub>D Q"
  shows "DFI\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>F\<^sub>D a \<rightarrow> Q"
  by (metis GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_is_one_step_ahead_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations' Ndet_FD_self_left assms prefix_proving_Mndetprefix_UNIV_ref(3) trans_FD)


lemma GlobalNdet_reduce_read:
  assumes "\<And> v. DFI\<^sup>*\<^sup>\<checkmark>P \<sqsubseteq>\<^sub>F\<^sub>D Q v"
  shows "DFI\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>F\<^sub>D a\<^bold>?x \<rightarrow> Q x"
  by (metis (no_types, lifting) FD_iff_eq_Ndet GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_is_one_step_ahead_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations' Ndet_FD_self_left assms(1) empty_not_UNIV
      mono_Ndet_FD order_antisym_conv read_proving_Mndetprefix_UNIV_ref)

(* "inj a" removed as not needed
lemma GlobalNdet_reduce_read[reduction]:
  assumes "inj a" "\<And> v. DFI\<^sup>*\<^sup>\<checkmark>P \<sqsubseteq>\<^sub>F\<^sub>D Q v"
  shows "DFI\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>F\<^sub>D a\<^bold>?x \<rightarrow> Q x"
  by (metis (no_types, lifting) FD_iff_eq_Ndet GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_is_one_step_ahead_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations' Ndet_FD_self_left assms(1,2) empty_not_UNIV
      mono_Ndet_FD order_antisym_conv read_proving_Mndetprefix_UNIV_ref)
*)
lemma GlobalNdet_reduce_write:
  assumes "DFI\<^sup>*\<^sup>\<checkmark>P \<sqsubseteq>\<^sub>F\<^sub>D Q"
  shows "DFI\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>F\<^sub>D a\<^bold>!v \<rightarrow> Q"
  by (simp add: GlobalNdet_reduce_prefix assms write_is_write0)


lemma GlobalNdet_reduce_write':
  assumes "DFI\<^sup>*\<^sup>\<checkmark>P \<sqsubseteq>\<^sub>F\<^sub>D Q"
  shows "DFI\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>F\<^sub>D a\<^bold>.v \<rightarrow> Q"
  by (simp add: GlobalNdet_reduce_prefix assms write_is_write0)

lemma GlobalNdet_Skip: "DFI\<^sup>*\<^sup>\<checkmark>P \<sqsubseteq>\<^sub>F\<^sub>D Skip"
  by (metis GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_is_Ndet_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_is_one_step_ahead_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'
      Ndet_FD_self_right SKIPS_singl_is_SKIP UNIV_unit trans_FD)



lemma iterate_F_imp_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_F :
  \<open>0 < i \<Longrightarrow> iterate i\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P \<sqsubseteq>\<^sub>F Q \<Longrightarrow>  DFI\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>F Q\<close>
  by (unfold GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_def)
    (meson GlobalNdet_refine_F greaterThan_iff trans_F)

lemma iterate_T_imp_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_T :
  \<open>0 < i \<Longrightarrow> iterate i\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P \<sqsubseteq>\<^sub>T Q \<Longrightarrow>  DFI\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>T Q\<close>
  by (unfold GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_def)
     (meson GlobalNdet_refine_F greaterThan_iff leF_imp_leT trans_T)

lemma iterate_D_imp_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_D :
  \<open>0 < i \<Longrightarrow> iterate i\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P \<sqsubseteq>\<^sub>D Q \<Longrightarrow>  DFI\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>D Q\<close>
  by (unfold GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_def)
     (meson GlobalNdet_refine_FD greaterThan_iff leFD_imp_leD trans_D)

lemma iterate_FD_imp_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_FD :
  \<open>0 < i \<Longrightarrow> iterate i\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P \<sqsubseteq>\<^sub>F\<^sub>D Q \<Longrightarrow>  DFI\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>F\<^sub>D Q\<close>
  by (metis iterate_D_imp_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_D
            iterate_F_imp_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_F
              leFD_imp_leD leFD_imp_leF leF_leD_imp_leFD)

lemma iterate_DT_imp_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_DT :
  \<open>0 < i \<Longrightarrow> iterate i\<cdot>(\<Lambda> X. (\<sqinter>a\<in>UNIV \<rightarrow> X) \<sqinter> SKIPS UNIV)\<cdot>P \<sqsubseteq>\<^sub>D\<^sub>T Q \<Longrightarrow>  DFI\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>D\<^sub>T Q\<close>
  by (metis iterate_D_imp_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_D
            iterate_T_imp_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_T
            leDT_imp_leD leDT_imp_leT leD_leT_imp_leDT)


lemma GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_F_imp_deadlock_free :
  \<open>deadlock_free\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S P\<close> if \<open> DFI\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>F P\<close> for P :: \<open>('a, 'r) process\<^sub>p\<^sub>t\<^sub>i\<^sub>c\<^sub>k\<close>
  
proof -
 
  have \<open>\<F> P \<subseteq> \<F> (DFI\<^sup>\<checkmark> P)\<close> by (meson failure_refine_def \<open>DFI\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>F P\<close>)
  moreover have \<open>\<dots> = (\<Union>i\<in>{0<..}. {(s, X). tF s \<and> length s < i \<and> (\<exists>a. ev a \<notin> X)} \<union> {(s @ t, X) |s t X. tF s \<and> length s = i \<and> (t, X) \<in> \<F> P} \<union>
        {(t, X). tF t \<and> length t < i - 1 \<and> (\<exists>a. ev a \<notin> X)} \<union> {(t, X). tF t \<and> length t < i \<and> (\<exists>r. \<checkmark>(r) \<notin> X)} \<union>
         {(t @ [\<checkmark>(r)], X) | t r X. tF t \<and> length t < i})\<close>
    find_theorems iterate name: "then"
    by (simp add: GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_def F_GlobalNdet)
      (simp add: iterate_Mndetprefix_SKIPS_is F_Ndet
        F_iterate_Mndetprefix_UNIV F_GlobalNdet_iterate_Mndetprefix_UNIV_then_SKIPS_UNIV Un_assoc)
  moreover have \<open>\<dots> = (\<Union>i\<in>{0<..}. {(s, X). tF s \<and> length s < i \<and> (\<exists>a. ev a \<notin> X)} \<union> {(s @ t, X) |s t X. tF s \<and> length s = i \<and> (t, X) \<in> \<F> P} \<union>
         {(t, X). tF t \<and> length t < i \<and> (\<exists>r. \<checkmark>(r) \<notin> X)} \<union>
         {(t @ [\<checkmark>(r)], X) | t r X. tF t \<and> length t < i})\<close>
    apply safe apply simp_all
    by blast+
  
  moreover have \<open>tF t \<Longrightarrow> (t, UNIV) \<in> \<dots> \<Longrightarrow> False\<close> for t
  proof (induct t)
    case Nil
    then show ?case by simp
  next
    case (Cons e t)
    from Cons.prems obtain u v i a
      where \<open>e = ev a\<close> \<open>ev a # t = u @ v\<close> \<open>tF u\<close> \<open>length u = i\<close> \<open>(v, UNIV) \<in> \<F> P\<close> \<open>0 < i\<close>
      apply (cases t, simp_all)
    apply (metis Cons.prems(1) Zero_not_Suc event\<^sub>p\<^sub>t\<^sub>i\<^sub>c\<^sub>k.collapse(1) f_inv_into_f greaterThan_0 length_greater_0_conv
        list.size(3) non_tickFree_tick)
      by (metis Cons.prems(1) greaterThan_iff is_ev_def non_tickFree_tick tickFree_append_iff)
    hence \<open>(t, UNIV) \<in> (\<Union>i\<in>{0<..}.
          {a. case a of (s, X) \<Rightarrow> tF s \<and> length s < i \<and> (\<exists>a. ev a \<notin> X)} \<union>
          {(s @ t, X) |s t X. tF s \<and> length s = i \<and> (t, X) \<in> \<F> P} \<union>
          {a. case a of (t, X) \<Rightarrow> tF t \<and> length t < i \<and> (\<exists>r. \<checkmark>(r) \<notin> X)} \<union>
          {(t @ [\<checkmark>(r)], X) |t r X. tF t \<and> length t < i})\<close>
      apply (cases u, simp_all)
      by (metis (lifting) Cons.hyps Cons.prems(1) Suc_pred append_self_conv2 calculation(1,2,3) greaterThan_0 in_mono
          length_greater_0_conv rangeI tickFree_Cons_iff)
    with Cons.hyps Cons.prems(1) tickFree_Cons_iff show False by blast
  qed
  ultimately show \<open>deadlock_free\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S P\<close>
    by (metis (lifting) deadlock_free\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_is_right in_mono)
qed

lemma GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_FD_imp_deadlock_free :
  \<open> DFI\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>F\<^sub>D P \<Longrightarrow> deadlock_free\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S P\<close>
  by (simp add: GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_F_imp_deadlock_free leFD_imp_leF)


lemma GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations' : \<open>DFI\<^sup>*\<^sup>\<checkmark>(DFI\<^sup>*\<^sup>\<checkmark>P) = DFI\<^sup>*\<^sup>\<checkmark>P\<close>
proof -
  have \<open>DFI\<^sup>*\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>F\<^sub>D DFI\<^sup>\<checkmark>(DFI\<^sup>*\<^sup>\<checkmark> P)\<close>
  proof (unfold refine_defs, safe)
    show \<open>t \<in> \<D> (DFI\<^sup>\<checkmark>(DFI\<^sup>*\<^sup>\<checkmark> P)) \<Longrightarrow> t \<in> \<D> (DFI\<^sup>*\<^sup>\<checkmark> P)\<close> for t
    apply (simp add: D_Ndet GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_def GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_def
        D_GlobalNdet iterate_Mndetprefix_SKIPS_is D_iterate_Mndetprefix_UNIV D_SKIPS split: if_split_asm)
      by (metis append.assoc append_Nil length_0_conv less_numeral_extra(3) tickFree_append_iff)
  next
    show \<open>(t, X) \<in> \<F> (DFI\<^sup>\<checkmark>(DFI\<^sup>*\<^sup>\<checkmark> P))\<Longrightarrow> (t, X) \<in> \<F> (DFI\<^sup>*\<^sup>\<checkmark>P)\<close> for t X
      apply (simp add: GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_def GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_def F_GlobalNdet
          iterate_Mndetprefix_SKIPS_is F_iterate_Mndetprefix_UNIV F_Ndet F_SKIPS lessThan_empty_iff split: if_split_asm)
      apply (simp add: greaterThan_0 lessThan_Suc)
      apply (elim exE disjE)
          apply auto[1]
         defer
      apply auto[1]
        apply ((metis Zero_not_Suc insertI1 lessThan_Suc)+)[2]
      apply (elim conjE exE)
      apply (elim disjE)
      apply simp_all
      
        defer
        apply blast
       apply safe
                          apply simp_all
      apply (blast+)[6]
      apply (metis add_Suc append.assoc length_append old.nat.distinct(1) tickFree_append_iff)
      apply force
      apply (metis append.assoc append_is_Nil_conv length_0_conv tickFree_append_iff)
                        apply auto[1]
      apply (metis Suc_neq_Zero append_Nil2 lessI lessThan_iff)
      apply (blast+)[13]
      apply (metis append_assoc append_is_Nil_conv length_0_conv tickFree_append_iff)
      apply (metis Zero_not_Suc lessI)
      apply (metis Zero_not_Suc append.right_neutral insertI1 lessThan_Suc tickFree_append_iff)
      apply (metis Zero_not_Suc append.assoc insertI1 lessThan_Suc tickFree_append_iff)
      .
  qed
  have \<open>DFI\<^sup>*\<^sup>\<checkmark>(DFI\<^sup>*\<^sup>\<checkmark> P) = DFI\<^sup>*\<^sup>\<checkmark> P \<sqinter>  DFI\<^sup>\<checkmark>(DFI\<^sup>*\<^sup>\<checkmark> P)\<close>
    by (fact GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_is_Ndet_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations)
  also have \<open>\<dots> = DFI\<^sup>*\<^sup>\<checkmark> P\<close>
    by (metis FD_iff_eq_Ndet \<open>DFI\<^sup>*\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>F\<^sub>D DFI\<^sup>\<checkmark> (DFI\<^sup>*\<^sup>\<checkmark> P)\<close>)
  finally show \<open>DFI\<^sup>*\<^sup>\<checkmark>(DFI\<^sup>*\<^sup>\<checkmark> P) = DFI\<^sup>*\<^sup>\<checkmark> P\<close> .
qed


lemma GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations :
  \<open>DFI\<^sup>\<checkmark> (DFI\<^sup>\<checkmark> P) = (\<sqinter>a\<in>UNIV \<rightarrow> DFI\<^sup>\<checkmark> P) \<sqinter> SKIPS UNIV\<close>
  by (simp add: GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_is_one_step_ahead_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'
                GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_Mndetprefix
                GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations')





section\<open>NEW lemmas to be added into HOL-CSP library\<close>
subsection\<open>natural deduction\<close>
(* TODO: rename the lemmas below appropriately *)
lemma eat_read_lemma: 
  assumes "inj c" "\<And> v. DFI\<^sup>*\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>F\<^sub>D Q v"
  shows \<open>DFI\<^sup>*\<^sup>\<checkmark>P \<sqsubseteq>\<^sub>F\<^sub>D c\<^bold>?v \<rightarrow> Q v\<close>
proof (rule trans_FD)
  show \<open>DFI\<^sup>*\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>F\<^sub>D \<sqinter>a\<in>UNIV \<rightarrow> DFI\<^sup>*\<^sup>\<checkmark> P\<close>
    by (simp add: Mndetprefix_GlobalNdet eat_lemma mono_GlobalNdet_FD_const)
next
  show "\<sqinter>a\<in>UNIV \<rightarrow> DFI\<^sup>*\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>F\<^sub>D (c\<^bold>?v \<rightarrow> Q v)"
    apply (rule read_proving_Mndetprefix_UNIV_ref)
      apply (simp_all add: assms)
    done
qed

lemma read_prefix_proving_Mndetprefix_ref :
  assumes "inj c"  "\<And> v. a \<in> UNIV \<Longrightarrow> DFI\<^sup>*\<^sup>\<checkmark>P \<sqsubseteq>\<^sub>F\<^sub>D Q v "
  shows  \<open> (\<sqinter>a \<in> UNIV \<rightarrow> DFI\<^sup>*\<^sup>\<checkmark>P) \<sqsubseteq>\<^sub>F\<^sub>D c\<^bold>?v \<rightarrow> Q v\<close>
  by (simp add: assms(1,2) read_proving_Mndetprefix_UNIV_ref)

lemma proc_plus_prefix_ref: \<open>  DFI\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>F\<^sub>D P \<Longrightarrow> DFI\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>F\<^sub>D a \<rightarrow> P\<close>
  apply (unfold write0_def)
  apply (rule trans_FD[OF _ iterate_FD_imp_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_FD[of \<open>Suc 0\<close> \<open>P\<close>]])
  apply simp_all 
  by (metis Ndet_FD_self_left dual_order.eq_iff empty_not_insert
      prefix_proving_Mndetprefix_ref(2) subset_UNIV trans_FD)

lemma proc_plus_read_prefix_ref: 
  assumes "inj c"  "\<And> v. DFI\<^sup>\<checkmark>P \<sqsubseteq>\<^sub>F\<^sub>D Q v "
  shows  \<open>  DFI\<^sup>*\<^sup>\<checkmark>P \<sqsubseteq>\<^sub>F\<^sub>D c\<^bold>?v \<rightarrow> Q v\<close>
  by (metis eat_read_lemma
      GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_is_Ndet_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations Ndet_FD_self_right assms(1,2)
      trans_FD)


lemma no_step_refine: "DFI\<^sup>*\<^sup>\<checkmark>P \<sqsubseteq>\<^sub>F\<^sub>D P"
  by (simp add: GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_is_Ndet_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations Ndet_FD_self_left)




text\<open>df_step_intro is not applicable to index/parametrized process\<close>
lemma df_step_intro:
  assumes P_def: "P = Q" "DFI\<^sup>\<checkmark> P \<sqsubseteq>\<^sub>F\<^sub>D Q"
  shows "deadlock_free\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S P"
  apply (rule GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_FD_imp_deadlock_free)
  apply (subst P_def)  back (* also works: apply (subst (2) P_def) *)
  apply (simp add: assms(2))
  done


text\<open>This version is for parametrized process\<close>
lemma df_step_param_intro:
  assumes P_def: "\<And> x. P x = Q x" "\<And> st_var. DFI\<^sup>\<checkmark> (GlobalNdet UNIV P) \<sqsubseteq>\<^sub>F\<^sub>D Q st_var"
  shows "deadlock_free\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S (\<sqinter> n \<in> UNIV. P n)"
  apply (rule GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_FD_imp_deadlock_free)
  apply (subst(2) P_def)  
  apply (simp add: assms(2) mono_GlobalNdet_FD_const)
  done

(*
lemma prefix_recursive_ddlf(*was named ex1_m'*):
  assumes P_def: \<open>P = (a \<rightarrow> P)\<close>
  shows \<open>deadlock_free\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S P\<close>
  by (metis GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_FD_imp_deadlock_free GlobalNdet_reduce_prefix assms no_step_refine)
*)

(*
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


(*this lemma is not used in the proof method, but used in an example for manual proof, so kept here*)
lemma generalized_refine_guarded_extchoice_star:
  assumes \<open>\<exists>i\<in>I. b(i)\<close> \<open>\<And> i. \<lbrakk> i \<in> I; b(i) \<rbrakk> \<Longrightarrow> \<sqinter>a \<in> UNIV \<rightarrow> DFI\<^sup>*\<^sup>\<checkmark> X \<sqsubseteq>\<^sub>F\<^sub>D P(i)\<close>
  shows \<open>DFI\<^sup>*\<^sup>\<checkmark> X \<sqsubseteq>\<^sub>F\<^sub>D \<box> i\<in>I. b(i) \<^bold>& P(i)\<close>
proof (rule trans_FD)
  show \<open>DFI\<^sup>*\<^sup>\<checkmark> X \<sqsubseteq>\<^sub>F\<^sub>D \<sqinter>a\<in>UNIV \<rightarrow> DFI\<^sup>*\<^sup>\<checkmark> X\<close>
    by (simp add: Mndetprefix_GlobalNdet eat_lemma mono_GlobalNdet_FD_const)
next
  show "\<sqinter>a\<in>UNIV \<rightarrow> DFI\<^sup>*\<^sup>\<checkmark> X \<sqsubseteq>\<^sub>F\<^sub>D \<box>i\<in>I. b i \<^bold>& P i"
    apply (rule generalized_refine_guarded_extchoice)
    apply (simp_all add: assms)
    done
qed



lemma GlobalNdet_refine_no_step : "a \<in> A \<Longrightarrow> DFI\<^sup>*\<^sup>\<checkmark>(GlobalNdet A P) \<sqsubseteq>\<^sub>F\<^sub>D P a"
  by (meson GlobalNdet_refine_FD UNIV_I no_step_refine trans_FD)

subsection\<open>interrupt\<close>
text\<open>For the pattern in Trans : SSTOP@term{\<triangle>}, we need a lemma to deal with ddlf \<close>

lemma interrupt_ref:
  assumes "DFI\<^sup>*\<^sup>\<checkmark> X \<sqsubseteq>\<^sub>F\<^sub>D P" and "Q = a \<rightarrow> Q"
  shows "DFI\<^sup>*\<^sup>\<checkmark> X \<sqsubseteq>\<^sub>F\<^sub>D  Q \<triangle> P"
proof (unfold refine_defs, safe)
  show \<open>(t, Y) \<in> \<F> (Q \<triangle> P) \<Longrightarrow> (t, Y) \<in> \<F> (DFI\<^sup>*\<^sup>\<checkmark> X)\<close> for t Y
  proof (induct t)
    from \<open>DFI\<^sup>*\<^sup>\<checkmark> X \<sqsubseteq>\<^sub>F\<^sub>D  P\<close> show \<open>([], Y) \<in> \<F> (Q \<triangle> P) \<Longrightarrow> ([], Y) \<in> \<F> (DFI\<^sup>*\<^sup>\<checkmark> X)\<close>
      apply (subst (asm) \<open>Q = a \<rightarrow> Q\<close>)
      apply (simp add: refine_defs write0_projs F_Interrupt GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_def F_GlobalNdet F_iterate_Mndetprefix_UNIV subset_iff)
      by (metis is_processT6_TR is_processT8 self_append_conv2)
  next
    fix e t Y assume hyp : \<open>(t, Y) \<in> \<F> (Q \<triangle> P) \<Longrightarrow> (t, Y) \<in> \<F> (DFI\<^sup>*\<^sup>\<checkmark> X)\<close>
    assume \<open>(e # t, Y) \<in> \<F> (Q \<triangle> P)\<close>
    hence \<open>(e # t, Y) \<in> \<F> ((a \<rightarrow> Q) \<triangle> P)\<close> by (subst (asm) \<open>Q = a \<rightarrow> Q\<close>) simp
    then consider \<open>(e # t, Y) \<in> \<F> P\<close> | \<open>e = ev a\<close> \<open>(t, Y) \<in> \<F> (Q \<triangle> P)\<close>
      by (auto simp add: Interrupt_write0 F_Det F_write0)
    thus \<open>(e # t, Y) \<in> \<F> (DFI\<^sup>*\<^sup>\<checkmark> X)\<close>
    proof cases
      assume \<open>(e # t, Y) \<in> \<F> P\<close>
      with \<open>DFI\<^sup>*\<^sup>\<checkmark> X \<sqsubseteq>\<^sub>F\<^sub>D P\<close> show \<open>(e # t, Y) \<in> \<F> (DFI\<^sup>*\<^sup>\<checkmark> X)\<close>
        by (simp add: refine_defs subset_iff)
    next
      assume \<open>e = ev a\<close> \<open>(t, Y) \<in> \<F> (Q \<triangle> P)\<close>
      from this(2)[THEN hyp] have \<open>(t, Y) \<in> \<F> (DFI\<^sup>*\<^sup>\<checkmark> X)\<close> .
      thus \<open>(e # t, Y) \<in> \<F> (DFI\<^sup>*\<^sup>\<checkmark> X)\<close>
        find_theorems iterate name: "is"
        apply (simp add: \<open>e = ev a\<close> GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_def F_GlobalNdet F_iterate_Mndetprefix_UNIV iterate_Mndetprefix_SKIPS_is F_Ndet F_SKIPS split: if_split_asm)
       
        apply safe
        apply (simp_all add: lessThan_empty_iff)
        apply (metis Zero_not_Suc append_Cons append_Nil event\<^sub>p\<^sub>t\<^sub>i\<^sub>c\<^sub>k.disc(1) length_Cons non_tickFree_imp_not_Nil
            tickFree_Cons_iff)
        apply (metis Zero_not_Suc append_Cons append_Nil event\<^sub>p\<^sub>t\<^sub>i\<^sub>c\<^sub>k.disc(1) length_Cons tickFree_Cons_iff
            tickFree_Nil)
        apply (metis append_self_conv event\<^sub>p\<^sub>t\<^sub>i\<^sub>c\<^sub>k.disc(1) length_Suc_conv list.size(3) n_not_Suc_n
            non_tickFree_imp_not_Nil tickFree_Cons_iff)
        apply (metis gt_ex less_nat_zero_code)
        apply (metis (no_types, opaque_lifting) append_eq_Cons_conv event\<^sub>p\<^sub>t\<^sub>i\<^sub>c\<^sub>k.disc(1) length_Suc_conv
            nat.distinct(1) tickFree_Cons_iff)
        apply (metis less_Suc_eq not_less0)
              apply (metis Suc_neq_Zero is_ev_def lessThan_iff less_Suc_eq self_append_conv tickFree_Cons_iff)
        apply (metis Zero_not_Suc append_Cons event\<^sub>p\<^sub>t\<^sub>i\<^sub>c\<^sub>k.disc(1) lessI lessThan_iff tickFree_Cons_iff)
        apply (metis Zero_not_Suc lessI)
        apply (metis Zero_not_Suc append_Cons event\<^sub>p\<^sub>t\<^sub>i\<^sub>c\<^sub>k.disc(1) length_Cons tickFree_Cons_iff)
        apply blast
        apply (metis event\<^sub>p\<^sub>t\<^sub>i\<^sub>c\<^sub>k.disc(1) lessThan_iff less_Suc_eq old.nat.distinct(2) self_append_conv
            tickFree_Cons_iff)
        apply (metis Zero_not_Suc append_Cons event\<^sub>p\<^sub>t\<^sub>i\<^sub>c\<^sub>k.disc(1) insertI1 lessThan_Suc tickFree_Cons_iff)
        .
    qed
  qed
next
  show \<open>t \<in> \<D> (Q \<triangle> P) \<Longrightarrow> t \<in> \<D> (DFI\<^sup>*\<^sup>\<checkmark> X)\<close> for t
  proof (induct t)
    from \<open>DFI\<^sup>*\<^sup>\<checkmark> X \<sqsubseteq>\<^sub>F\<^sub>D P\<close> show \<open>[] \<in> \<D> (Q \<triangle> P) \<Longrightarrow> [] \<in> \<D> (DFI\<^sup>*\<^sup>\<checkmark> X)\<close>
      by (simp add: refine_defs subset_iff D_Interrupt GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_def D_GlobalNdet D_iterate_Mndetprefix_UNIV)
        (metis Nil_notin_D_Mprefix assms(2) write0_def)
  next
    fix e t assume hyp : \<open>t \<in> \<D> (Q \<triangle> P) \<Longrightarrow> t \<in> \<D> (DFI\<^sup>*\<^sup>\<checkmark> X)\<close>
    assume \<open>e # t \<in> \<D> (Q \<triangle> P)\<close>
    hence \<open>e # t \<in> \<D> ((a \<rightarrow> Q) \<triangle> P)\<close> by (subst (asm) \<open>Q = a \<rightarrow> Q\<close>) simp
    hence \<open>e # t \<in> \<D> P \<or> t \<in> \<D> (Q \<triangle> P)\<close>
      by (auto simp add: D_Interrupt write0_projs)
    thus \<open>e # t \<in> \<D> (DFI\<^sup>*\<^sup>\<checkmark> X)\<close>
    proof (elim disjE)
      from \<open>DFI\<^sup>*\<^sup>\<checkmark> X \<sqsubseteq>\<^sub>F\<^sub>D P\<close> show \<open>e # t \<in> \<D> P \<Longrightarrow> e # t \<in> \<D> (DFI\<^sup>*\<^sup>\<checkmark> X)\<close>
        by (simp add: refine_defs subset_iff)
    next
      show \<open>t \<in> \<D> (Q \<triangle> P) \<Longrightarrow> e # t \<in> \<D> (DFI\<^sup>*\<^sup>\<checkmark> X)\<close>
        apply (frule hyp)
        apply (auto simp add: GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_def D_GlobalNdet D_iterate_Mndetprefix_UNIV iterate_Mndetprefix_SKIPS_is D_Ndet D_SKIPS split: if_split_asm)
        apply (metis (no_types, lifting) D_imp_front_tickFree Nil_is_append_conv \<open>e # t \<in> \<D> (Q \<triangle> P)\<close> append_Cons
            front_tickFree_Cons_iff length_0_conv list.distinct(1) tickFree_Cons_iff)
        by (metis BOT_iff_Nil_D D_imp_front_tickFree Zero_not_Suc \<open>e # t \<in> \<D> ((a \<rightarrow> Q) \<triangle> P)\<close> append_Cons append_Nil
            assms(2) front_tickFree_Cons_iff length_Cons tickFree_Cons_iff tickFree_Nil)+
    qed
  qed
qed

lemma generalized_refine_guarded_extchoice_plus :
  assumes \<open>\<exists>i\<in>I. b(i)\<close> \<open>\<And> i. \<lbrakk> i \<in> I; b(i) \<rbrakk> \<Longrightarrow> \<sqinter>a \<in> UNIV \<rightarrow> DFI\<^sup>*\<^sup>\<checkmark> X \<sqsubseteq>\<^sub>F\<^sub>D P(i)\<close>
  shows \<open> DFI\<^sup>\<checkmark> X \<sqsubseteq>\<^sub>F\<^sub>D \<box> i\<in>I. b(i) \<^bold>& P(i)\<close>
proof (rule trans_FD)
  show \<open>DFI\<^sup>\<checkmark>X \<sqsubseteq>\<^sub>F\<^sub>D \<sqinter>a\<in>UNIV \<rightarrow> DFI\<^sup>*\<^sup>\<checkmark> X\<close>
    by (simp add: GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations_is_one_step_ahead_GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations' Ndet_FD_self_left)
next
  show "\<sqinter>a\<in>UNIV \<rightarrow>  DFI\<^sup>*\<^sup>\<checkmark> X \<sqsubseteq>\<^sub>F\<^sub>D \<box>i\<in>I. b i \<^bold>& P i"
    apply (rule generalized_refine_guarded_extchoice)
    apply (simp_all add: assms)
    done
qed
end