
theory HOLCSP_turtlebot_makeplan_ddlf_manual
	imports "RC_HOL-CSP.RoboChart_Library"  HOL.Real 
begin

subsection \<open> Model \<close>


	
	
datatype NIDS_MakePlan_Adaptation_Plan = 
	NID_i0_MakePlan_Adaptation_Plan | 
	NID_CalculateRotations_MakePlan_Adaptation_Plan | 
	NID_PlanEmptyRotation_MakePlan_Adaptation_Plan | 
	NID_PlanPositiveRotation_MakePlan_Adaptation_Plan | 
	NID_PlanNegativeRotation_MakePlan_Adaptation_Plan | 
	NID_PlanFullRotation_MakePlan_Adaptation_Plan | 
	NID_PlanPositiveFirstRotation_MakePlan_Adaptation_Plan | 
	NID_PlanNegativeFirstRotation_MakePlan_Adaptation_Plan | 
	NID_f0_MakePlan_Adaptation_Plan 
instantiation NIDS_MakePlan_Adaptation_Plan :: discrete_cpo
begin

definition below_NIDS_MakePlan_Adaptation_Plan_def:
  "(x::NIDS_MakePlan_Adaptation_Plan) \<sqsubseteq> y \<longleftrightarrow> x = y"

instance proof
qed (rule below_NIDS_MakePlan_Adaptation_Plan_def)

end
 

record SpinCommand =
	angleVelocity :: "real"
	duration :: "real"


record SpinConfig =
	commands :: "(SpinCommand list)"
	period :: "int"

record LidarRange =
	angleIncrement :: "real"
	ranges :: "(real list)"
record BoolLidarMask =
	vals :: "(bool list)"
	baseAngle :: "real"
record ProbLidarMask =
  vals :: "(real list)"
	baseAngle :: "real"


\<comment> \<open>Channel Declaration\<close>
datatype chan_event  = 
"share"|
\<comment> \<open>terminate_channel\<close>

"terminate"  |	
\<comment> \<open>internal_channel_stmbd_MakePlan_Adaptation_Plan\<close>

"internal__MakePlan_Adaptation_Plan" "NIDS_MakePlan_Adaptation_Plan"  |	
\<comment> \<open>flowchannel_stmbd_MakePlan_Adaptation_Plan\<close>

"interrupt_MakePlan_Adaptation_Plan"  |"exited_MakePlan_Adaptation_Plan"  |"exit_MakePlan_Adaptation_Plan"  |	
\<comment> \<open>junction_channel_in_stmbd_i0_MakePlan_Adaptation_Plan\<close>

"enter_i0_MakePlan_Adaptation_Plan"  |"interrupt_i0_MakePlan_Adaptation_Plan"  |	
\<comment> \<open>state_channel_in_stmbd_CalculateRotations_MakePlan_Adaptation_Plan\<close>

"enter_CalculateRotations_MakePlan_Adaptation_Plan"  |"entered_CalculateRotations_MakePlan_Adaptation_Plan"  |"interrupt_CalculateRotations_MakePlan_Adaptation_Plan"  |"enteredL_CalculateRotations_MakePlan_Adaptation_Plan"  |"enteredR_CalculateRotations_MakePlan_Adaptation_Plan"  |	
\<comment> \<open>state_channel_in_stmbd_PlanEmptyRotation_MakePlan_Adaptation_Plan\<close>

"enter_PlanEmptyRotation_MakePlan_Adaptation_Plan"  |"entered_PlanEmptyRotation_MakePlan_Adaptation_Plan"  |"interrupt_PlanEmptyRotation_MakePlan_Adaptation_Plan"  |"enteredL_PlanEmptyRotation_MakePlan_Adaptation_Plan"  |"enteredR_PlanEmptyRotation_MakePlan_Adaptation_Plan"  |	
\<comment> \<open>state_channel_in_stmbd_PlanPositiveRotation_MakePlan_Adaptation_Plan\<close>

"enter_PlanPositiveRotation_MakePlan_Adaptation_Plan"  |"entered_PlanPositiveRotation_MakePlan_Adaptation_Plan"  |"interrupt_PlanPositiveRotation_MakePlan_Adaptation_Plan"  |"enteredL_PlanPositiveRotation_MakePlan_Adaptation_Plan"  |"enteredR_PlanPositiveRotation_MakePlan_Adaptation_Plan"  |	
\<comment> \<open>state_channel_in_stmbd_PlanNegativeRotation_MakePlan_Adaptation_Plan\<close>

"enter_PlanNegativeRotation_MakePlan_Adaptation_Plan"  |"entered_PlanNegativeRotation_MakePlan_Adaptation_Plan"  |"interrupt_PlanNegativeRotation_MakePlan_Adaptation_Plan"  |"enteredL_PlanNegativeRotation_MakePlan_Adaptation_Plan"  |"enteredR_PlanNegativeRotation_MakePlan_Adaptation_Plan"  |	
\<comment> \<open>state_channel_in_stmbd_PlanFullRotation_MakePlan_Adaptation_Plan\<close>

"enter_PlanFullRotation_MakePlan_Adaptation_Plan"  |"entered_PlanFullRotation_MakePlan_Adaptation_Plan"  |"interrupt_PlanFullRotation_MakePlan_Adaptation_Plan"  |"enteredL_PlanFullRotation_MakePlan_Adaptation_Plan"  |"enteredR_PlanFullRotation_MakePlan_Adaptation_Plan"  |	
\<comment> \<open>state_channel_in_stmbd_PlanPositiveFirstRotation_MakePlan_Adaptation_Plan\<close>

"enter_PlanPositiveFirstRotation_MakePlan_Adaptation_Plan"  |"entered_PlanPositiveFirstRotation_MakePlan_Adaptation_Plan"  |"interrupt_PlanPositiveFirstRotation_MakePlan_Adaptation_Plan"  |"enteredL_PlanPositiveFirstRotation_MakePlan_Adaptation_Plan"  |"enteredR_PlanPositiveFirstRotation_MakePlan_Adaptation_Plan"  |	
\<comment> \<open>state_channel_in_stmbd_PlanNegativeFirstRotation_MakePlan_Adaptation_Plan\<close>

"enter_PlanNegativeFirstRotation_MakePlan_Adaptation_Plan"  |"entered_PlanNegativeFirstRotation_MakePlan_Adaptation_Plan"  |"interrupt_PlanNegativeFirstRotation_MakePlan_Adaptation_Plan"  |"enteredL_PlanNegativeFirstRotation_MakePlan_Adaptation_Plan"  |"enteredR_PlanNegativeFirstRotation_MakePlan_Adaptation_Plan"  |	
\<comment> \<open>state_channel_in_stmbd_f0_MakePlan_Adaptation_Plan\<close>

"enter_f0_MakePlan_Adaptation_Plan"  |"entered_f0_MakePlan_Adaptation_Plan"  |"interrupt_f0_MakePlan_Adaptation_Plan"  |"enteredL_f0_MakePlan_Adaptation_Plan"  |"enteredR_f0_MakePlan_Adaptation_Plan"  |	
\<comment> \<open>assumption-guarantee_viol_MakePlan_Adaptation_Plan\<close>

"aviol"  |"gviol" 	

| 
"get_minMaxRotation"  "real \<times> real " 


abbreviation "assume b Q P \<equiv> (if b then P else aviol \<rightarrow> Q)"
abbreviation "guar b P \<equiv> (if b then P else gviol \<rightarrow> STOP)"
abbreviation "SSTOP \<equiv> SSTOP_aux share" 
 
locale Trans 
begin
fixrec  
Trans_MakePlan_Adaptation_Plan :: "NIDS_MakePlan_Adaptation_Plan \<rightarrow> chan_event process"
where
[simp del] :\<open>Trans_MakePlan_Adaptation_Plan\<cdot>n = 
	((SSTOP \<triangle> (get_minMaxRotation\<^bold>?minMaxRotation \<rightarrow> (assume (fst minMaxRotation \<le> snd minMaxRotation ) (Trans_MakePlan_Adaptation_Plan\<cdot>n) ((((((((((((((((n = NID_i0_MakePlan_Adaptation_Plan) \<^bold>& (((internal__MakePlan_Adaptation_Plan\<^bold>.NID_i0_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  (enter_CalculateRotations_MakePlan_Adaptation_Plan \<rightarrow> Trans_MakePlan_Adaptation_Plan\<cdot>NID_CalculateRotations_MakePlan_Adaptation_Plan))))
	  \<box>
	  ((n = NID_CalculateRotations_MakePlan_Adaptation_Plan) \<^bold>& (((((fst minMaxRotation) = (snd minMaxRotation))) \<^bold>& (((internal__MakePlan_Adaptation_Plan\<^bold>.NID_CalculateRotations_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  ((SSTOP \<triangle> (exit_MakePlan_Adaptation_Plan \<rightarrow> Skip))\<^bold>;  (SSTOP \<triangle> ((exited_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  (enter_PlanEmptyRotation_MakePlan_Adaptation_Plan \<rightarrow> Trans_MakePlan_Adaptation_Plan\<cdot>NID_PlanEmptyRotation_MakePlan_Adaptation_Plan))))))))))


	  \<box>
	  ((n = NID_CalculateRotations_MakePlan_Adaptation_Plan) \<^bold>& ((((((fst minMaxRotation) \<ge> 0) \<and> ((fst minMaxRotation) <(snd minMaxRotation)))) \<^bold>& (((internal__MakePlan_Adaptation_Plan\<^bold>.NID_CalculateRotations_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  ((SSTOP \<triangle> (exit_MakePlan_Adaptation_Plan \<rightarrow> Skip))\<^bold>;  (SSTOP \<triangle> ((exited_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  (enter_PlanPositiveRotation_MakePlan_Adaptation_Plan \<rightarrow> Trans_MakePlan_Adaptation_Plan\<cdot>NID_PlanPositiveRotation_MakePlan_Adaptation_Plan))))))))))


	  \<box>
	  ((n = NID_CalculateRotations_MakePlan_Adaptation_Plan) \<^bold>& ((((((fst minMaxRotation) < (snd minMaxRotation)) \<and> ((snd minMaxRotation) \<le> 0))) \<^bold>& (((internal__MakePlan_Adaptation_Plan\<^bold>.NID_CalculateRotations_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  ((SSTOP \<triangle> (exit_MakePlan_Adaptation_Plan \<rightarrow> Skip))\<^bold>;  (SSTOP \<triangle> ((exited_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  (enter_PlanNegativeRotation_MakePlan_Adaptation_Plan \<rightarrow> Trans_MakePlan_Adaptation_Plan\<cdot>NID_PlanNegativeRotation_MakePlan_Adaptation_Plan))))))))))


	  \<box>
	  ((n = NID_CalculateRotations_MakePlan_Adaptation_Plan) \<^bold>& (((((((fst minMaxRotation) < 0) \<and> ((snd minMaxRotation) > 0)) \<and> (((snd minMaxRotation) - (fst minMaxRotation)) > 1))) \<^bold>& (((internal__MakePlan_Adaptation_Plan\<^bold>.NID_CalculateRotations_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  ((SSTOP \<triangle> (exit_MakePlan_Adaptation_Plan \<rightarrow> Skip))\<^bold>;  (SSTOP \<triangle> ((exited_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  (enter_PlanFullRotation_MakePlan_Adaptation_Plan \<rightarrow> Trans_MakePlan_Adaptation_Plan\<cdot>NID_PlanFullRotation_MakePlan_Adaptation_Plan))))))))))



	  \<box>
	  ((n = NID_CalculateRotations_MakePlan_Adaptation_Plan) \<^bold>& (((((((fst minMaxRotation) < 0) \<and> ((snd minMaxRotation) > 0)) \<and> ((snd minMaxRotation) - (fst minMaxRotation) \<le>1)  \<and> ((-(fst minMaxRotation)) \<le> (snd minMaxRotation)))) \<^bold>& (((internal__MakePlan_Adaptation_Plan\<^bold>.NID_CalculateRotations_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  ((SSTOP \<triangle> (exit_MakePlan_Adaptation_Plan \<rightarrow> Skip))\<^bold>;  (SSTOP \<triangle> ((exited_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  (enter_PlanPositiveFirstRotation_MakePlan_Adaptation_Plan \<rightarrow> Trans_MakePlan_Adaptation_Plan\<cdot>NID_PlanPositiveFirstRotation_MakePlan_Adaptation_Plan))))))))))


	  \<box>
	  ((n = NID_CalculateRotations_MakePlan_Adaptation_Plan) \<^bold>& (((((((fst minMaxRotation) < 0) \<and> ((snd minMaxRotation) > 0)) \<and> ((snd minMaxRotation) - (fst minMaxRotation) \<le>1) \<and> ((-(fst minMaxRotation)) > (snd minMaxRotation)))) \<^bold>& (((internal__MakePlan_Adaptation_Plan\<^bold>.NID_CalculateRotations_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  ((SSTOP \<triangle> (exit_MakePlan_Adaptation_Plan \<rightarrow> Skip))\<^bold>;  (SSTOP \<triangle> ((exited_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  (enter_PlanNegativeFirstRotation_MakePlan_Adaptation_Plan \<rightarrow> Trans_MakePlan_Adaptation_Plan\<cdot>NID_PlanNegativeFirstRotation_MakePlan_Adaptation_Plan))))))))))
	  \<box>
	  ((n = NID_PlanEmptyRotation_MakePlan_Adaptation_Plan) \<^bold>& (((internal__MakePlan_Adaptation_Plan\<^bold>.NID_PlanEmptyRotation_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  ((SSTOP \<triangle> (exit_MakePlan_Adaptation_Plan \<rightarrow> Skip))\<^bold>;  (SSTOP \<triangle> ((exited_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  (enter_f0_MakePlan_Adaptation_Plan \<rightarrow> Trans_MakePlan_Adaptation_Plan\<cdot>NID_f0_MakePlan_Adaptation_Plan))))))))
	  \<box>
	  ((n = NID_PlanPositiveRotation_MakePlan_Adaptation_Plan) \<^bold>& (((internal__MakePlan_Adaptation_Plan\<^bold>.NID_PlanPositiveRotation_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  ((SSTOP \<triangle> (exit_MakePlan_Adaptation_Plan \<rightarrow> Skip))\<^bold>;  (SSTOP \<triangle> ((exited_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  (enter_f0_MakePlan_Adaptation_Plan \<rightarrow> Trans_MakePlan_Adaptation_Plan\<cdot>NID_f0_MakePlan_Adaptation_Plan))))))))
	  \<box>
	  ((n = NID_PlanNegativeRotation_MakePlan_Adaptation_Plan) \<^bold>& (((internal__MakePlan_Adaptation_Plan\<^bold>.NID_PlanNegativeRotation_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  ((SSTOP \<triangle> (exit_MakePlan_Adaptation_Plan \<rightarrow> Skip))\<^bold>;  (SSTOP \<triangle> ((exited_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  (enter_f0_MakePlan_Adaptation_Plan \<rightarrow> Trans_MakePlan_Adaptation_Plan\<cdot>NID_f0_MakePlan_Adaptation_Plan))))))))
	  \<box>
	  ((n = NID_PlanFullRotation_MakePlan_Adaptation_Plan) \<^bold>& (((internal__MakePlan_Adaptation_Plan\<^bold>.NID_PlanFullRotation_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  ((SSTOP \<triangle> (exit_MakePlan_Adaptation_Plan \<rightarrow> Skip))\<^bold>;  (SSTOP \<triangle> ((exited_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  (enter_f0_MakePlan_Adaptation_Plan \<rightarrow> Trans_MakePlan_Adaptation_Plan\<cdot>NID_f0_MakePlan_Adaptation_Plan))))))))
	  \<box>
	  ((n = NID_PlanPositiveFirstRotation_MakePlan_Adaptation_Plan) \<^bold>& (((internal__MakePlan_Adaptation_Plan\<^bold>.NID_PlanPositiveFirstRotation_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  ((SSTOP \<triangle> (exit_MakePlan_Adaptation_Plan \<rightarrow> Skip))\<^bold>;  (SSTOP \<triangle> ((exited_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  (enter_f0_MakePlan_Adaptation_Plan \<rightarrow> Trans_MakePlan_Adaptation_Plan\<cdot>NID_f0_MakePlan_Adaptation_Plan))))))))
	  \<box>
	  ((n = NID_PlanNegativeFirstRotation_MakePlan_Adaptation_Plan) \<^bold>& (((internal__MakePlan_Adaptation_Plan\<^bold>.NID_PlanNegativeFirstRotation_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  ((SSTOP \<triangle> (exit_MakePlan_Adaptation_Plan \<rightarrow> Skip))\<^bold>;  (SSTOP \<triangle> ((exited_MakePlan_Adaptation_Plan \<rightarrow> Skip)\<^bold>;  (enter_f0_MakePlan_Adaptation_Plan \<rightarrow> Trans_MakePlan_Adaptation_Plan\<cdot>NID_f0_MakePlan_Adaptation_Plan)))))))
    \<box>
    ( (n = NID_f0_MakePlan_Adaptation_Plan) \<^bold>& (terminate \<rightarrow> Skip))

)
	    )
	   ))))) \<close>







(*This version is to obtain the subgoal for guards in the shortest path*)
lemma Trans_MakePlan_Adaptation_Plan_core_nitpick:
  "deadlock_free\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S (\<sqinter> n \<in> UNIV. Trans_MakePlan_Adaptation_Plan\<cdot>n)  "
  
  apply (rule df_step_param_intro[OF Trans_MakePlan_Adaptation_Plan.simps])

  apply (auto intro!:SSTOP_refine_plus GlobalNdet_reduce_read simp add:inj_on_def  guard_pushed_in)
  apply (simp add:  bi_extchoice_norm  biextchoic_normalization )

  apply (rule   generalized_refine_guarded_extchoice_star )
  quickcheck
  oops



lemma leq_splitE:
  assumes 
"(a::real) \<le> (b::real)"
" (a = b) \<and> \<not>(0 \<le> a \<and> a < b) \<and> \<not> (a < b \<and> b \<le> 0) \<and> \<not> (a < 0 \<and> 0 < b \<and> 1 < b - a) \<and> \<not> (a < 0 \<and> 0 < b \<and> b - a \<le> 1 \<and> -a \<le> b) \<and> \<not> (a < 0 \<and> 0 < b \<and> b - a \<le> 1 \<and> b < -a) \<Longrightarrow> P"
"\<not>(a = b) \<and>  (0 \<le> a \<and> a < b) \<and> \<not> (a < b \<and> b \<le> 0) \<and> \<not> (a < 0 \<and> 0 < b \<and> 1 < b - a) \<and> \<not> (a < 0 \<and> 0 < b \<and> b - a \<le> 1 \<and> -a \<le> b) \<and> \<not> (a < 0 \<and> 0 < b \<and> b - a \<le> 1 \<and> b < -a) \<Longrightarrow> P"   
"\<not>(a = b) \<and> \<not>(0 \<le> a \<and> a < b) \<and>   (a < b \<and> b \<le> 0) \<and> \<not> (a < 0 \<and> 0 < b \<and> 1 < b - a) \<and> \<not> (a < 0 \<and> 0 < b \<and> b - a \<le> 1 \<and> -a \<le> b) \<and> \<not> (a < 0 \<and> 0 < b \<and> b - a \<le> 1 \<and> b < -a) \<Longrightarrow> P"
"\<not>(a = b) \<and> \<not>(0 \<le> a \<and> a < b) \<and> \<not>(a < b \<and> b \<le> 0) \<and>    (a < 0 \<and> 0 < b \<and> 1 < b - a) \<and>  \<not>(a < 0 \<and> 0 < b \<and> b - a \<le> 1 \<and> -a \<le> b) \<and> \<not> (a < 0 \<and> 0 < b \<and> b - a \<le> 1 \<and> b < -a) \<Longrightarrow> P"
"\<not>(a = b) \<and> \<not>(0 \<le> a \<and> a < b) \<and> \<not>(a < b \<and> b \<le> 0) \<and>  \<not> (a < 0 \<and> 0 < b \<and> 1 < b - a) \<and>  (a < 0 \<and> 0 < b \<and> b - a \<le> 1 \<and> -a \<le> b) \<and> \<not> (a < 0 \<and> 0 < b \<and> b - a \<le> 1 \<and> b < -a) \<Longrightarrow> P"
"\<not>(a = b) \<and> \<not>(0 \<le> a \<and> a < b) \<and> \<not>(a < b \<and> b \<le> 0) \<and>  \<not> (a < 0 \<and> 0 < b \<and> 1 < b - a) \<and> \<not> (a < 0 \<and> 0 < b \<and> b - a \<le> 1 \<and> -a \<le> b) \<and> (a < 0 \<and> 0 < b \<and> b - a \<le> 1 \<and> b < -a) \<Longrightarrow> P"
shows P
  using assms(1,2,3,4,5,6,7) by argo


lemma Trans_MakePlan_Adaptation_Plan_core_ddlf:
  "deadlock_free\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S (\<sqinter> n \<in> UNIV. Trans_MakePlan_Adaptation_Plan\<cdot>n)  "
  
  (* STEP 1: to apply induction *)
  apply (rule df_step_param_intro[OF Trans_MakePlan_Adaptation_Plan.simps])
 
  (* STEP 2: Normalisation *)
  (*2.1 : to remove SSTOP interrupt and the var input, and to simplify away seq Skip*)
    apply (auto intro!:SSTOP_refine_plus GlobalNdet_reduce_read simp add:inj_on_def read_Seq write_Seq write0_Seq guard_pushed_in)

  
   (*2.2: to normalize extchoice but not the unguarded ones which are the termination, so biextchoic_normalization_nguard and biextchoic_normalization_nguard_prefix are no longer needed *)
  apply (simp add:  bi_extchoice_norm  biextchoic_normalization )

   defer
  apply (simp add: GlobalNdet_refine_no_step eat_lemma)


(*step 2.3 - step 3.2 are commented out because this process has no termination branches.*)

  (*3.3: to prove the transitions*)
  (*3.3.1: to split the transitions*)
  apply (auto intro!:  generalized_refine_guarded_extchoice_star generalized_refine_guarded_extchoice_plus  read_Seq write_Seq write0_Seq write_proving_Mndetprefix_UNIV_ref  )


  defer (*3.3.2: to move the goal of guards to the end and to be discharged by sledgehammer*)

  (*3.3.3: to discharge goal for each transition*)
(*this line should work, but takes ages, so I gave up
  apply (auto intro!:   SSTOP_refine eat_lemma_write' eat_lemma_write  eat_lemma GlobalNdet_refine_no_step GlobalNdet_reduce_write GlobalNdet_reduce_prefix simp add:   SSTOP_nonTerm  non_terminating_Interrupt_Seq write_prefix_Skip_no_initial_tick
      prefix_Skip_no_initial_tick write_Seq write0_Seq) 
*)
  apply (simp add: SSTOP_nonTerm  write_prefix_Skip_no_initial_tick prefix_Skip_no_initial_tick non_terminating_Interrupt_Seq write0_Seq  SSTOP_refine  write_is_write0 GlobalNdet_refine_no_step eat_lemma  GlobalNdet_Skip)+
 
  
  apply (simp add: eat_lemma GlobalNdet_Skip prefix_proving_Mndetprefix_UNIV_ref(3))
  apply (case_tac st_var)
  apply (simp_all)
  apply (erule leq_splitE)
  apply (simp_all)
  using atLeast0AtMost gr0_conv_Suc le_Suc_eq apply auto[1]
  apply (metis Suc_le_eq atLeast0AtMost atMost_iff linorder_not_le zero_less_Suc)
  using atLeast0AtMost apply blast
  apply (metis Suc_n_not_le_n atLeastAtMost_iff dual_order.refl le_SucI zero_less_Suc)
  apply (metis Suc_n_not_le_n atLeastAtMost_iff le_SucI le_refl zero_less_Suc)
  apply fastforce
  apply (metis Suc_n_not_le_n atLeastAtMost_iff le_Suc_eq less_eq_nat.simps(1) zero_less_Suc)
  using atLeast0AtMost apply auto[1]
  using atLeast0AtMost apply auto[1]
  apply (metis (no_types, lifting) atLeast0AtMost atMost_iff less_Suc_eq less_Suc_eq_le
      verit_comp_simplify1(3))
  apply force
  apply fastforce
  by (metis Suc_n_not_le_n atLeastAtMost_iff le_SucI order_refl zero_less_Suc)





lemma false_guard: "P \<box> (False \<^bold>& Q) = P \<box> STOP"
  by simp

lemma Trans_MakePlan_Adaptation_Plan_ddlf:
  "deadlock_free\<^sub>S\<^sub>K\<^sub>I\<^sub>P\<^sub>S (\<sqinter> n \<in> UNIV. Trans_MakePlan_Adaptation_Plan\<cdot>n)  "
  
  (* STEP 1: to apply induction *)
  apply (rule df_step_param_intro[OF Trans_MakePlan_Adaptation_Plan.simps])

  (*STEP 2: case analysi*)
  apply (case_tac st_var  )

  (* ISSUE: the guard for minMaxRotation still stays  *)



  (* STEP 3: Normalisation *)
  (* step 3.1 : to remove SSTOP interrupt and the var input, and to simplify away seq Skip, and to discharge all the subgoals for aviol*)
  apply (auto intro!:SSTOP_refine_plus GlobalNdet_reduce_read GlobalNdet_refine_no_step eat_lemma simp add:inj_on_def read_Seq write_Seq write0_Seq guard_pushed_in)

  (*the above is a combination of the 2 steps below:
  (*a: to remove SSTOP interrupt and the var input, and to simplify away seq Skip*)
  apply (auto intro!:SSTOP_refine_plus GlobalNdet_reduce_read  simp add:inj_on_def read_Seq write_Seq write0_Seq)

  (*b: all the subgoals for aviol are discharged*)
  apply (auto intro!: GlobalNdet_refine_no_step eat_lemma )
  *)

(*
  (* step 3.2: split all the extchoice between transitions and terminations*)
  apply (auto intro!:ndet_prefix_ext_choice  ndet_prefix_ext_choice_plus)
*)
  (* STEP 4:to  prove FD refine using step law*)
  (* step 4.1: to discharge the subgoals for transition*)
  apply (auto intro!:   SSTOP_refine eat_lemma_write' eat_lemma_write  eat_lemma GlobalNdet_refine_no_step GlobalNdet_reduce_write GlobalNdet_reduce_prefix simp add:   SSTOP_nonTerm  non_terminating_Interrupt_Seq write_prefix_Skip_no_initial_tick
      prefix_Skip_no_initial_tick write_Seq write0_Seq) 

  (* step 4.2: to discharge the subgoals for termination *)

  
  apply (auto intro: GlobalNdet_Skip)
  apply (erule leq_splitE)
  apply (simp_all)
  apply (auto intro!:   SSTOP_refine eat_lemma_write' eat_lemma_write  eat_lemma GlobalNdet_refine_no_step GlobalNdet_reduce_write GlobalNdet_reduce_prefix simp add:   SSTOP_nonTerm  non_terminating_Interrupt_Seq write_prefix_Skip_no_initial_tick
      prefix_Skip_no_initial_tick write_Seq write0_Seq) 

  oops


end
end



