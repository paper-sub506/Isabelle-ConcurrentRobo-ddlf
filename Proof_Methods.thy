
theory Proof_Methods 
	imports    DeadlockSKIPSFreedom Inductive_Deadlock_Freedom Reduction Normalisation
begin


named_theorems proc_def
named_theorems reduction
named_theorems normalisation

declare  read_Seq[normalisation]
declare write0_Seq [normalisation]
declare  write_Seq[normalisation] 

declare non_terminating_Interrupt_Seq[normalisation] 
declare non_terminating_Interrupt_Seq_write0[normalisation] 
declare non_terminating_Interrupt_Seq_read[normalisation]
declare non_terminating_Interrupt_Seq_read_prefix[normalisation]
declare non_terminating_Interrupt_Seq_read_prefix_assm[normalisation]
declare GlobalDet_is_STOP_iff[normalisation]
declare GlobalDet_preguard_bis [normalisation]
declare bi_extchoice_norm [normalisation]
declare bi_guards_pushed_in_norm [normalisation]
declare bi_extchoice_guard_pushed_norm [normalisation]
declare biextchoic_normalization [normalisation]
declare guard_pushed_in[normalisation]
declare prefix_Skip_no_initial_tick[normalisation]
declare write_prefix_Skip_no_initial_tick[normalisation]
declare write_prefix_Skip_no_initial_tick0[normalisation]
declare read_prefix_Skip_no_initial_tick[normalisation]
(*
declare bi_extchoice_nguard_norm [normalisation]
declare bi_extchoice_nguard_norm' [normalisation]
These two will cause failure in robot_runningexample example.
*)


text\<open>from Reduction\<close>
declare ndet_ext_choice[reduction]
declare generalized_refine_extchoice [reduction]
declare generalized_refine_guarded_extchoice [reduction]

text\<open>from Inductive_Deadlock_Freedom\<close>
declare eat_lemma[reduction]
declare eat_lemma_read[reduction]
declare eat_lemma_write[reduction]
declare eat_lemma_write'[reduction]
declare GlobalNdet_reduce_prefix[reduction]
declare GlobalNdet_reduce_read[reduction]
declare GlobalNdet_reduce_write[reduction]
declare GlobalNdet_reduce_write'[reduction]
declare GlobalNdet_Skip[reduction]
declare GlobalNdet_refine_no_step[reduction]
declare generalized_refine_guarded_extchoice_plus[reduction] 

(*
(*this method is to prove the core behaviour of Trans, i.e., no ternimation braches*)
method deadlock_free uses P_def =
  (rule df_step_param_intro[OF P_def],
   case_tac st_var,
   auto intro!:SSTOP_refine_plus GlobalNdet_reduce_read GlobalNdet_refine_no_step eat_lemma simp add:inj_on_def read_Seq write_Seq write0_Seq,
   auto intro!: (*ndet_prefix_ext_choice  ndet_prefix_ext_choice_plus *)ndet_ext_choice   SSTOP_refine eat_lemma_write' eat_lemma_write  eat_lemma GlobalNdet_refine_no_step GlobalNdet_reduce_write GlobalNdet_reduce_prefix simp add:   SSTOP_nonTerm  non_terminating_Interrupt_Seq write_prefix_Skip_no_initial_tick
      prefix_Skip_no_initial_tick write_Seq write0_Seq GlobalNdet_Skip)
*)

method deadlock_free' uses P_def =
  (rule df_step_param_intro[OF P_def],
   case_tac st_var,
   simp_all,
   auto intro!:reduction simp add:normalisation inj_on_def)



method deadlock_free_mem_stepwise uses P_def =
  (rule df_step_param_intro[OF P_def],
   intro ndet_ext_choice,
   rule GlobalNdet_reduce_write,
   rule GlobalNdet_refine_no_step,
   auto,
   intro  GlobalNdet_reduce_read GlobalNdet_refine_no_step UNIV_I,
   simp add: inj_def,
   rule GlobalNdet_reduce_prefix, 
   rule GlobalNdet_Skip)

method deadlock_free_node uses P_def =
  (rule df_step_intro[OF P_def],
   unfold proc_def,
   auto intro!:reduction simp add:normalisation inj_on_def,
   auto intro!:no_step_refine)

(*
method deadlock_free_node_stepwise uses P_def =
  (rule df_step_param_intro[OF P_def],
   auto intro!:   SSTOP_refine eat_lemma_write' eat_lemma_write  eat_lemma GlobalNdet_refine_no_step GlobalNdet_reduce_write GlobalNdet_reduce_prefix simp add:   SSTOP_nonTerm  non_terminating_Interrupt_Seq write_prefix_Skip_no_initial_tick
      prefix_Skip_no_initial_tick write_Seq write0_Seq,
   rule ndet_ext_choice,
   rule no_step_refine,
   rule eat_lemma,
   rule GlobalNdet_Skip)
*)

(*
(*this method is to prove the Trans with termination branches*)
method deadlock_free_full uses P_def =
  (rule df_step_param_intro[OF P_def],
   case_tac st_var,
   auto intro!:SSTOP_refine_plus GlobalNdet_reduce_read GlobalNdet_refine_no_step eat_lemma simp add:inj_on_def read_Seq write_Seq write0_Seq,
   auto intro!:ndet_prefix_ext_choice ndet_prefix_ext_choice_plus,
   auto intro!:   SSTOP_refine eat_lemma_write' eat_lemma_write  eat_lemma GlobalNdet_refine_no_step GlobalNdet_reduce_write GlobalNdet_reduce_prefix simp add:   SSTOP_nonTerm  non_terminating_Interrupt_Seq write_prefix_Skip_no_initial_tick
      prefix_Skip_no_initial_tick write_Seq write0_Seq,
   auto intro: GlobalNdet_Skip)
*)


end



