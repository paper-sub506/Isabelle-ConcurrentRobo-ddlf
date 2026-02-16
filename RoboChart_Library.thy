theory RoboChart_Library
imports Proof_Methods 
begin

section\<open>RoboChart auxilary process and lemma\<close>
subsection\<open>SSTOP\<close>
definition "SSTOP_aux evt = (\<mu> X. (evt \<rightarrow> X))"

lemma SSTOP_aux_is_DF : \<open>SSTOP_aux evt = DF {evt}\<close>
  unfolding SSTOP_aux_def DF_def Mndetprefix_singl by simp

(* lemma below used as assumptions in non_terminating_Interrupt_Seq*)
lemma SSTOP_nonTerm[normalisation]: \<open>non_terminating (SSTOP_aux evt)\<close>
  by (metis AfterExt.lifelock_free_iff_CHAOS_events_of_leF CHAOS_F_DF SSTOP_aux_is_DF events_of_DF
      lifelock_free_is_non_terminating)

lemma SSTOP_refine[reduction]:
  \<open>DFI\<^sup>*\<^sup>\<checkmark>X   \<sqsubseteq>\<^sub>F\<^sub>D  SSTOP_aux evt \<triangle> P\<close> if \<open>DFI\<^sup>*\<^sup>\<checkmark>X   \<sqsubseteq>\<^sub>F\<^sub>D  P\<close>
proof (rule interrupt_ref)
  from \<open>DFI\<^sup>*\<^sup>\<checkmark> X  \<sqsubseteq>\<^sub>F\<^sub>D  P\<close> show \<open>DFI\<^sup>*\<^sup>\<checkmark> X \<sqsubseteq>\<^sub>F\<^sub>D  P\<close> .
next
  show \<open>SSTOP_aux evt = evt \<rightarrow> SSTOP_aux evt\<close>
  proof (rule cont_process_rec[OF SSTOP_aux_def])
    show \<open>cont ((\<rightarrow>) evt)\<close> by simp
  qed
qed

lemma SSTOP_refine_plus[reduction]:
  assumes " DFI\<^sup>\<checkmark> X  \<sqsubseteq>\<^sub>F\<^sub>D  P" 
  shows " DFI\<^sup>\<checkmark> X  \<sqsubseteq>\<^sub>F\<^sub>D  ( (SSTOP_aux evt) \<triangle> P)"
  by (metis GlobalNdet\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S_iterations'_Mndetprefix SSTOP_refine assms)

(*
section\<open>Proof method for degubbing for Trans\<close>
method find_counterexample uses P_def =
  (rule df_step_param_intro[OF P_def],
   auto intro!:reduction simp add:inj_on_def  guard_pushed_in,
   simp add:  normalisation,
   auto intro!: reduction
  )

*)

method find_counterexample uses P_def =
  (rule df_step_param_intro[OF P_def],
   auto intro!:SSTOP_refine_plus GlobalNdet_reduce_read eat_lemma_read simp add:inj_on_def  guard_pushed_in,
   simp add:  bi_extchoice_norm  biextchoic_normalization,
   auto intro!: reduction
  )



section\<open>Abstract Construction\<close>
subsection\<open>Individual variable Memory: Rule 35\<close>
text\<open>We construct the abstract definition of RoboChart Memory (Rule 35)\<close>

locale RC_Memory =
  fixes get_v set_v:: "'a::discrete_cpo \<Rightarrow> 'c" and  terminate :: " 'c"
begin
fixrec Mem :: "'a \<rightarrow> 'c  process" where
"Mem\<cdot>v = (get_v\<^bold>!v \<rightarrow> Mem\<cdot>v)
      \<box> (set_v\<^bold>?x \<rightarrow> Mem\<cdot>x)
      \<box> (terminate \<rightarrow> Skip)"

lemma mem_ddlf_abstract:
  "deadlock_free\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S (\<sqinter> n\<in>UNIV. Mem\<cdot>n)"
  apply (rule df_step_param_intro[OF Mem.simps])
  apply (intro ndet_ext_choice)
  apply (rule GlobalNdet_reduce_write )
  apply (rule GlobalNdet_refine_no_step )
  apply auto[1]
  apply (intro  GlobalNdet_reduce_read GlobalNdet_refine_no_step UNIV_I)
  by (rule GlobalNdet_reduce_prefix, rule GlobalNdet_Skip)

end

subsection\<open>Junction\<close>

text\<open>Junctions: Rule 57\<close>
locale RC_Junction =
  fixes
    share       :: "'c"
    and enter_i :: "'c"
    and interrupt_i :: "'c"
    and terminate :: "'c"
begin

abbreviation "SSTOPc \<equiv> SSTOP_aux share"

fixrec
  Inactive :: "'c process" and
  Activation :: "'c process" and
  Termination :: "'c process" and
  Active :: "'c process"
where
  [simp del]:
  "Inactive =
     (SSTOPc \<triangle> (Activation \<box> Termination))"
| [proc_def, simp del]:
  "Activation =
     (enter_i \<rightarrow> Active)"
| [proc_def, simp del]:
  "Termination =
     (terminate \<rightarrow> Skip)"
| [proc_def, simp del]:
  "Active =
     ((SSTOPc \<triangle> (interrupt_i \<rightarrow> Skip)) \<^bold>; Inactive)"

lemma junction_ddlf_abstract:
  "deadlock_free\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S Inactive"
  apply (rule df_step_intro [OF Inactive.simps])
  apply (unfold proc_def)
  apply( auto intro!:reduction simp add:normalisation inj_on_def)
  by (auto intro!:no_step_refine)
end

subsection\<open>Final Node: Rule 58\<close>

locale RC_FinalState =
  fixes
    share        :: "'c"
    and enter_s  :: "'c"
    and entered_s :: "'c"
    and interrupt_s :: "'c"
    and exit_nc   :: "'c"
    and exited_nc :: "'c"
    and terminate :: "'c"
begin

abbreviation "SSTOPc \<equiv> SSTOP_aux share"

fixrec
  Inactive     :: "'c process" and
  Activation   :: "'c process" and
  Termination  :: "'c process" and
  Entering     :: "'c process" and
  Active       :: "'c process" and
  Interrupted  :: "'c process"
where
  [simp del]:
  "Inactive =
     (SSTOPc \<triangle> (Activation \<box> Termination))"
| [proc_def, simp del]:
  "Activation =
     (enter_s \<rightarrow> Entering)"
| [proc_def, simp del]:
  "Termination =
     (terminate \<rightarrow> Skip)"
| [proc_def, simp del]:
  "Entering =
     (entered_s \<rightarrow> Active)"
| [proc_def, simp del]:
  "Active =
     (SSTOPc \<triangle> (Termination \<box> (interrupt_s \<rightarrow> Interrupted)))"
| [proc_def, simp del]:
  "Interrupted =
     (SSTOPc \<triangle> (exit_nc \<rightarrow> (exited_nc \<rightarrow> Inactive)))"

lemma finalstate_ddlf_abstract:
  "deadlock_free\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S Inactive"
  apply (rule df_step_intro [OF Inactive.simps])
  apply (unfold proc_def)
  apply (auto intro!:reduction simp add:normalisation inj_on_def)
  by (auto intro!:no_step_refine)

end


subsection\<open>Simple Node: Rule 59\<close>

locale RC_SimpleState =
  fixes
    share        :: "'c"
    and enter_s  :: "'c"
    and entered_s :: "'c"
    and interrupt_s :: "'c"
    and exit_nc   :: "'c"
    and exited_nc :: "'c"
    and terminate :: "'c"
    and entryAction :: "'c process"
    and duringAction :: "'c process"
    and exitAction :: "'c process"
begin

abbreviation "SSTOPc \<equiv> SSTOP_aux share"

fixrec
  Inactive     :: "'c process" and
  Activation   :: "'c process" and
  Termination  :: "'c process" and
  Active       :: "'c process" and
  During  :: "'c process" and
  Behaviour  :: "'c process" and
  Exiting :: "'c process" 
where
  [simp del]:
  "Inactive =
     (SSTOPc \<triangle> (Activation \<box> Termination))"
| [proc_def, simp del]:
  "Activation =
     (enter_s \<rightarrow> Active)"
| [proc_def, simp del]:
  "Termination =
     (terminate \<rightarrow> Skip)"
| [proc_def, simp del]:
  "Active =
     (entryAction \<^bold>; Behaviour \<^bold>; Exiting )"
| [proc_def, simp del]:
\<open>Behaviour = 
	(entered_s \<rightarrow> During) \<close> 
| [proc_def, simp del]:
\<open>During = 
	((duringAction\<^bold>;  SSTOPc) \<triangle> (interrupt_s \<rightarrow> Skip)) \<close>
| [proc_def, simp del]:
  "Exiting =
   	((SSTOPc \<triangle> (exit_nc \<rightarrow> Skip))\<^bold>;  (exitAction\<^bold>;  (exited_nc \<rightarrow> Inactive)))"

lemma simplestate_ddlf_abstract:
  "deadlock_free\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S Inactive"
  apply (rule df_step_intro [OF Inactive.simps])
  apply (unfold proc_def)
  apply (auto intro!:reduction simp add:normalisation inj_on_def)
  oops

end

subsection\<open>Composition of Nodes (rule 52)\<close>
locale RC_CompNodes =
  fixes
    share        :: "'c" and 
    terminate :: "'c"    and 
    nodes :: "'c process list"
begin

abbreviation "SSTOPc \<equiv> SSTOP_aux share"

definition Sync :: "'c set" where
  "Sync = {share, terminate}"

(*no iterative parallel sync defined in HOL-CSP, so this function is defined
  alternatively, we define an iterative parallel sync*)
fun par_list_sync :: "'c set \<Rightarrow> 'c process list \<Rightarrow> 'c process" where
  "par_list_sync A [] = Skip" |
  "par_list_sync A (P # Ps) = P \<lbrakk>A\<rbrakk> (par_list_sync A Ps)"

definition
  composeNodes:: " 'c process" 
  where
  "composeNodes  = (if(nodes = []) then (SSTOPc \<triangle> (terminate \<rightarrow> Skip)) 
                    else (par_list_sync Sync nodes ) )"

(*lemma composeNodes_ddlf_abstract:
  "deadlock_free\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S composeNodes "
  oops*)
end

(*this version uses HOL-CSP MultiSync*)
locale RC_CompNodes' =
  fixes
    share        :: "'c" and 
    terminate :: "'c"    and 
    nodes      :: "'c process list"
begin

abbreviation "SSTOPc \<equiv> SSTOP_aux share"

definition Sync :: "'c set" where
  "Sync = {share, terminate}"

definition
  composeNodes:: " 'c process" 
  where
  "composeNodes  = (if(nodes = []) then (SSTOPc \<triangle> (terminate \<rightarrow> Skip)) 
                    else (\<^bold>\<lbrakk>Sync\<^bold>\<rbrakk> P \<in># mset nodes. P ) )"

end



subsection\<open>Composition of variable memories (rule 31)\<close>
locale RC_VarMemory =
  fixes
    terminate :: "'c"    and 
    memories :: "'c process list"
begin
definition Sync :: "'c set" where
  "Sync = {terminate}"

definition
  varMemory:: " 'c process" 
  where
  "varMemory  = (if(memories \<noteq> []) then (\<^bold>\<lbrakk>Sync\<^bold>\<rbrakk> P \<in># mset memories. P )
                 else (terminate \<rightarrow> Skip))"

end
end