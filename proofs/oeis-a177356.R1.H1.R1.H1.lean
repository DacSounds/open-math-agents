import OMAReductions.R_oeis_a177356_R1_H1_R1

-- Step oeis-a177356.R1.H1.R1.H1
-- Credit: @Dacsounds
open OMA.S_oeis_a177356

-- For a general shift lemma in a related step, see
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/reductions/oeis-a177356.R1.H2.R2.lean#L12-L19 (via LTS Wiki)
theorem row_restart (n x i j : Nat) :
    rumorSeq 2 n x (i+j) = rumorSeq 2 (i+n) (rumorSeq 2 n x i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, rumorSeq, ih, rumorSeq,
        show i+j+1+n = j+1+(i+n) by omega]

-- At row 392 only two seeds on row 54 retain a positive value.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem row_392 : ∀ z : Fin 55, rumorSeq 2 54 z.val 338 =
    if z.val = 13 ∨ z.val = 27 then 2 else 0 := by decide +kernel

-- Both survivors follow this single path. Stop one turn before its first zero.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem row_12229 : rumorSeq 2 392 2 11837 = 6115 := by decide +kernel

set_option maxRecDepth 16000 in
theorem OMA.solution : OMA.R_oeis_a177356_R1_H1_R1.H1 := by
  intro n x hn h54 _ hx
  let i := 54-n
  have eq : i+n=54 := by omega
  let y := rumorSeq 2 n x i
  have key : y≤54 ∧ (y=13 ∨ y=27 → n=54) := by
    by_cases h : i=0
    · have yy : y=x := by unfold y; rw [h]; rfl
      omega
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero h
    have even_step : y=2*rumorSeq 2 n x t % 54 := by
      unfold y
      rw [ht, rumorSeq, show t+1+n=54 by omega]
    omega
  have main : rumorSeq 2 n x (i+338) = if y=13 ∨ y=27 then 2 else 0 := by
    rw [row_restart,eq]
    exact row_392 ⟨y,by omega⟩
  split at main
  next h =>
    have h0 := key.2 h
    refine ⟨i+338+11837+1, by omega, ?_⟩
    rw [rumorSeq, row_restart n x (i+338) 11837, main, show i+338+n=392 by omega,
        row_12229, show i+338+11837+1+n=12230 by omega]
  next => exact ⟨i+338, by omega, main⟩
