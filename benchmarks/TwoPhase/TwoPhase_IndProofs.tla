---- MODULE TwoPhase_IndProofs ----
EXTENDS TwoPhase, TLAPS

\* I3DP result source:
\* outputs/benchmarks/TwoPhase.out
\* Proof uses TypeOK.

StrConj_0 ==
  tmState = "committed" => tmPrepared = RM

StrConj_1 ==
  [type |-> "Abort", rm |-> "NoRM"] \in msgs => tmState = "aborted"

StrConj_2 ==
  \A rm \in RM : rmState[rm] = "committed" => tmState = "committed"

StrConj_3 ==
  [type |-> "Commit", rm |-> "NoRM"] \in msgs => tmState = "committed"

StrConj_4 ==
  \A rm \in RM : rm \in tmPrepared => [type |-> "Prepared", rm |-> rm] \in msgs

StrConj_5 ==
  \A rm \in RM : [type |-> "Prepared", rm |-> rm] \in msgs => rmState[rm] # "working"

StrConj_6 ==
  [type |-> "Commit", rm |-> "NoRM"] \in msgs => \A rm \in RM : rmState[rm] # "aborted"

StrConj_7 ==
  \A rm \in RM : rmState[rm] = "aborted" => ([type |-> "Prepared", rm |-> rm] \in msgs => tmState # "init")

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ StrConj_0
  /\ StrConj_1
  /\ StrConj_2
  /\ StrConj_3
  /\ StrConj_4
  /\ StrConj_5
  /\ StrConj_6
  /\ StrConj_7

THEOREM Init => IndAuto
  BY DEF Init, IndAuto, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, StrConj_4, StrConj_5, StrConj_6, StrConj_7

THEOREM IndAuto /\ Next => IndAuto'
  <1> SUFFICES ASSUME IndAuto, Next
               PROVE IndAuto'
    OBVIOUS
  <1>1. CASE TMCommit
    <2>1. TypeOK'
      <3>1. rmState' \in [RM -> {"working", "prepared", "committed", "aborted"}]
        BY <1>1 DEF IndAuto, TypeOK, TMCommit
      <3>2. tmState' \in {"init", "committed", "aborted"}
        BY <1>1 DEF TMCommit
      <3>3. tmPrepared' \in SUBSET RM
        BY <1>1 DEF IndAuto, TypeOK, TMCommit
      <3>4. msgs' \in SUBSET Message
        <4>1. msgs \in SUBSET Message
          BY DEF IndAuto, TypeOK
        <4>2. [type |-> "Commit", rm |-> "NoRM"] \in Message
          BY DEF Message
        <4>3. QED
          BY <1>1, <4>1, <4>2, Z3 DEF TMCommit
      <3>5. QED
        BY <3>1, <3>2, <3>3, <3>4 DEF TypeOK
    <2>2. Safety'
      BY <1>1, Z3 DEF IndAuto, Safety, TMCommit
    <2>3. StrConj_0'
      BY <1>1, Z3 DEF IndAuto, TMCommit, StrConj_0
    <2>4. StrConj_1'
      BY <1>1, Z3 DEF IndAuto, TMCommit, StrConj_1
    <2>5. StrConj_2'
      BY <1>1, Z3 DEF IndAuto, TMCommit, StrConj_2
    <2>6. StrConj_3'
      BY <1>1, Z3 DEF IndAuto, TMCommit, StrConj_3
    <2>7. StrConj_4'
      BY <1>1, Z3 DEF IndAuto, TMCommit, StrConj_4
    <2>8. StrConj_5'
      BY <1>1, Z3 DEF IndAuto, TMCommit, StrConj_5
    <2>9. StrConj_6'
      <3>1. [type |-> "Commit", rm |-> "NoRM"] \in msgs'
        BY <1>1 DEF TMCommit
      <3>2. \A r \in RM : rmState'[r] # "aborted"
        <4> SUFFICES ASSUME NEW r \in RM
                     PROVE rmState'[r] # "aborted"
          OBVIOUS
        <4>1. r \in tmPrepared'
          BY <1>1 DEF TMCommit
        <4>2. r \in tmPrepared
          BY <1>1, <4>1 DEF TMCommit
        <4>3. [type |-> "Prepared", rm |-> r] \in msgs
          BY <4>2 DEF IndAuto, StrConj_4
        <4>4. rmState[r] # "working"
          BY <4>3 DEF IndAuto, StrConj_5
        <4>5. rmState[r] = "aborted" => tmState # "init"
          BY <4>3 DEF IndAuto, StrConj_7
        <4>6. rmState[r] # "aborted"
          BY <1>1, <4>5, Z3 DEF TMCommit
        <4>7. rmState'[r] = rmState[r]
          BY <1>1 DEF TMCommit
        <4>8. QED
          BY <4>6, <4>7
      <3>3. QED
        BY <3>1, <3>2 DEF StrConj_6
    <2>10. StrConj_7'
      BY <1>1, Z3 DEF IndAuto, TMCommit, StrConj_7
    <2>11. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10 DEF IndAuto
  <1>2. CASE TMAbort
    <2>1. TypeOK'
      <3>1. rmState' \in [RM -> {"working", "prepared", "committed", "aborted"}]
        BY <1>2 DEF IndAuto, TypeOK, TMAbort
      <3>2. tmState' \in {"init", "committed", "aborted"}
        BY <1>2 DEF TMAbort
      <3>3. tmPrepared' \in SUBSET RM
        BY <1>2 DEF IndAuto, TypeOK, TMAbort
      <3>4. msgs' \in SUBSET Message
        <4>1. msgs \in SUBSET Message
          BY DEF IndAuto, TypeOK
        <4>2. [type |-> "Abort", rm |-> "NoRM"] \in Message
          BY DEF Message
        <4>3. QED
          BY <1>2, <4>1, <4>2, Z3 DEF TMAbort
      <3>5. QED
        BY <3>1, <3>2, <3>3, <3>4 DEF TypeOK
    <2>2. Safety'
      BY <1>2, Z3 DEF IndAuto, Safety, TMAbort
    <2>3. StrConj_0'
      BY <1>2, Z3 DEF IndAuto, TMAbort, StrConj_0
    <2>4. StrConj_1'
      BY <1>2, Z3 DEF IndAuto, TMAbort, StrConj_1
    <2>5. StrConj_2'
      BY <1>2, Z3 DEF IndAuto, TMAbort, StrConj_2
    <2>6. StrConj_3'
      BY <1>2, Z3 DEF IndAuto, TMAbort, StrConj_3
    <2>7. StrConj_4'
      BY <1>2, Z3 DEF IndAuto, TMAbort, StrConj_4
    <2>8. StrConj_5'
      BY <1>2, Z3 DEF IndAuto, TMAbort, StrConj_5
    <2>9. StrConj_6'
      BY <1>2, Z3 DEF IndAuto, TMAbort, StrConj_6
    <2>10. StrConj_7'
      BY <1>2, Z3 DEF IndAuto, TMAbort, StrConj_7
    <2>11. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10 DEF IndAuto
  <1>3. CASE \E rm \in RM : TMRcvPrepared(rm)
    BY <1>3, Z3 DEF IndAuto, Next, TypeOK, Safety, TMRcvPrepared, StrConj_0, StrConj_1, StrConj_2, StrConj_3, StrConj_4, StrConj_5, StrConj_6, StrConj_7
  <1>4. CASE \E rm \in RM : RMPrepare(rm)
    <2>1. PICK rm \in RM : RMPrepare(rm)
      BY <1>4
    <2>1a. rmState \in [RM -> {"working", "prepared", "committed", "aborted"}]
      BY DEF IndAuto, TypeOK
    <2>1b. rmState'[rm] = "prepared"
      BY <2>1, <2>1a, Z3 DEF RMPrepare
    <2>2. TypeOK'
      <3>1. rmState' \in [RM -> {"working", "prepared", "committed", "aborted"}]
        BY <2>1 DEF IndAuto, TypeOK, RMPrepare
      <3>2. tmState' \in {"init", "committed", "aborted"}
        BY <2>1 DEF IndAuto, TypeOK, RMPrepare
      <3>3. tmPrepared' \in SUBSET RM
        BY <2>1 DEF IndAuto, TypeOK, RMPrepare
      <3>4. msgs' \in SUBSET Message
        <4>1. msgs \in SUBSET Message
          BY DEF IndAuto, TypeOK
        <4>2. [type |-> "Prepared", rm |-> rm] \in Message
          BY DEF Message
        <4>3. QED
          BY <2>1, <4>1, <4>2, Z3 DEF RMPrepare
      <3>5. QED
        BY <3>1, <3>2, <3>3, <3>4 DEF TypeOK
    <2>3. Safety'
      <3> SUFFICES ASSUME NEW rm1 \in RM,
                           NEW rm2 \in RM,
                           rmState'[rm1] = "aborted",
                           rmState'[rm2] = "committed"
                   PROVE FALSE
        BY DEF Safety
      <3>1. rm1 # rm
        BY <2>1b, Z3
      <3>2. rmState[rm1] = "aborted"
        BY <2>1, <2>1a, <3>1, Z3 DEF RMPrepare
      <3>3. rm2 # rm
        BY <2>1b, Z3
      <3>4. rmState[rm2] = "committed"
        BY <2>1, <2>1a, <3>3, Z3 DEF RMPrepare
      <3>5. FALSE
        BY <3>2, <3>4 DEF IndAuto, Safety
      <3>6. QED
        BY <3>5
    <2>4. StrConj_0'
      BY <2>1, Z3 DEF IndAuto, RMPrepare, StrConj_0
    <2>5. StrConj_1'
      BY <2>1, Z3 DEF IndAuto, RMPrepare, StrConj_1
    <2>6. StrConj_2'
      <3> SUFFICES ASSUME NEW r \in RM,
                           rmState'[r] = "committed"
                   PROVE tmState' = "committed"
        BY DEF StrConj_2
      <3>1. r # rm
        BY <2>1b, Z3
      <3>2. rmState[r] = "committed"
        BY <2>1, <2>1a, <3>1, Z3 DEF RMPrepare
      <3>3. tmState = "committed"
        BY <3>2 DEF IndAuto, StrConj_2
      <3>4. tmState' = tmState
        BY <2>1 DEF RMPrepare
      <3>5. QED
        BY <3>3, <3>4
    <2>7. StrConj_3'
      BY <2>1, Z3 DEF IndAuto, RMPrepare, StrConj_3
    <2>8. StrConj_4'
      BY <2>1, Z3 DEF IndAuto, RMPrepare, StrConj_4
    <2>9. StrConj_5'
      <3> SUFFICES ASSUME NEW r \in RM,
                           [type |-> "Prepared", rm |-> r] \in msgs'
                   PROVE rmState'[r] # "working"
        BY DEF StrConj_5
      <3>1. CASE r = rm
        <4>1. rmState'[rm] = "prepared"
          BY <2>1b
        <4>2. QED
          BY <3>1, <4>1
      <3>2. CASE r # rm
        <4>1. [type |-> "Prepared", rm |-> r] \in msgs
          BY <2>1, <3>2, Z3 DEF RMPrepare
        <4>2. rmState[r] # "working"
          BY <4>1 DEF IndAuto, StrConj_5
        <4>3. rmState'[r] = rmState[r]
          BY <2>1, <2>1a, <3>2, Z3 DEF RMPrepare
        <4>4. QED
          BY <4>2, <4>3
      <3>3. QED
        BY <3>1, <3>2
    <2>10. StrConj_6'
      <3> SUFFICES ASSUME [type |-> "Commit", rm |-> "NoRM"] \in msgs'
                   PROVE \A r \in RM : rmState'[r] # "aborted"
        BY DEF StrConj_6
      <3>1. [type |-> "Commit", rm |-> "NoRM"] \in msgs
        BY <2>1, Z3 DEF RMPrepare
      <3>2. \A r \in RM : rmState'[r] # "aborted"
        <4> SUFFICES ASSUME NEW r \in RM
                     PROVE rmState'[r] # "aborted"
          OBVIOUS
        <4>1. CASE r = rm
          <5>1. rmState'[rm] = "prepared"
            BY <2>1b
          <5>2. QED
            BY <4>1, <5>1
        <4>2. CASE r # rm
          <5>1. rmState[r] # "aborted"
            BY <3>1 DEF IndAuto, StrConj_6
          <5>2. rmState'[r] = rmState[r]
            BY <2>1, <2>1a, <4>2, Z3 DEF RMPrepare
          <5>3. QED
            BY <5>1, <5>2
        <4>3. QED
          BY <4>1, <4>2
      <3>3. QED
        BY <3>2
    <2>11. StrConj_7'
      <3> SUFFICES ASSUME NEW r \in RM,
                           rmState'[r] = "aborted",
                           [type |-> "Prepared", rm |-> r] \in msgs'
                   PROVE tmState' # "init"
        BY DEF StrConj_7
      <3>1. CASE r = rm
        <4>1. rmState'[rm] = "prepared"
          BY <2>1b
        <4>2. FALSE
          BY <3>1, <4>1
        <4>3. QED
          BY <4>2
      <3>2. CASE r # rm
        <4>1. rmState[r] = "aborted"
          BY <2>1, <2>1a, <3>2, Z3 DEF RMPrepare
        <4>2. [type |-> "Prepared", rm |-> r] \in msgs
          BY <2>1, <3>2, Z3 DEF RMPrepare
        <4>3. tmState # "init"
          BY <4>1, <4>2 DEF IndAuto, StrConj_7
        <4>4. tmState' = tmState
          BY <2>1 DEF RMPrepare
        <4>5. QED
          BY <4>3, <4>4
      <3>3. QED
        BY <3>1, <3>2
    <2>12. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11 DEF IndAuto
  <1>5. CASE \E rm \in RM : RMChooseToAbort(rm)
    BY <1>5, Z3 DEF IndAuto, Next, TypeOK, Safety, RMChooseToAbort, StrConj_0, StrConj_1, StrConj_2, StrConj_3, StrConj_4, StrConj_5, StrConj_6, StrConj_7
  <1>6. CASE \E rm \in RM : RMRcvCommitMsg(rm)
    BY <1>6, Z3 DEF IndAuto, Next, TypeOK, Safety, RMRcvCommitMsg, StrConj_0, StrConj_1, StrConj_2, StrConj_3, StrConj_4, StrConj_5, StrConj_6, StrConj_7
  <1>7. CASE \E rm \in RM : RMRcvAbortMsg(rm)
    BY <1>7, Z3 DEF IndAuto, Next, TypeOK, Safety, RMRcvAbortMsg, StrConj_0, StrConj_1, StrConj_2, StrConj_3, StrConj_4, StrConj_5, StrConj_6, StrConj_7
  <1>8. QED
    BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF Next

====
