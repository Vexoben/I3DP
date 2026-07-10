------------------------------- MODULE TCommit_IndProofs ------------------------------
EXTENDS TCommit, Functions, TLAPS

\* I3DP result source:
\* outputs/benchmarks/TCommit.out
\* Proof uses TCTypeOK.

IndAuto ==
  /\ TCTypeOK
  /\ Safety

THEOREM Init => IndAuto
  <1> SUFFICES ASSUME Init
               PROVE IndAuto
    OBVIOUS
  <1>1. TCTypeOK
    BY DEF Init, TCTypeOK
  <1>2. Safety
    BY DEF Init, Safety
  <1>3. QED
    BY <1>1, <1>2 DEF IndAuto

THEOREM IndAuto /\ Next => IndAuto'
  <1> SUFFICES ASSUME IndAuto, Next
               PROVE IndAuto'
    OBVIOUS
  <1>1. TCTypeOK'
    BY DEF IndAuto, Next, Prepare, Decide, TCTypeOK, canCommit, notCommitted
  <1>2. Safety'
    <2> SUFFICES ASSUME NEW rm1 \in RM, NEW rm2 \in RM
                 PROVE ~(/\ rmState'[rm1] = "aborted"
                         /\ rmState'[rm2] = "committed")
            BY DEF Safety
    <2>1. DOMAIN rmState = RM
      BY DEF IndAuto, TCTypeOK
    <2>2. rm1 \in DOMAIN rmState
      BY <2>1
    <2>3. rm2 \in DOMAIN rmState
      BY <2>1
    <2>4. CASE \E rm \in RM : Prepare(rm)
      <3>1. PICK rm \in RM : Prepare(rm)
        BY <2>4
      <3>2. rmState'[rm1] = IF rm1 = rm THEN "prepared" ELSE rmState[rm1]
        BY <2>2, <3>1, Z3 DEF Prepare
      <3>3. rmState'[rm2] = IF rm2 = rm THEN "prepared" ELSE rmState[rm2]
        BY <2>3, <3>1, Z3 DEF Prepare
      <3>4. ~(/\ (IF rm1 = rm THEN "prepared" ELSE rmState[rm1]) = "aborted"
               /\ (IF rm2 = rm THEN "prepared" ELSE rmState[rm2]) = "committed")
        BY <3>1, Z3 DEF IndAuto, Safety
      <3>5. QED
        BY <3>2, <3>3, <3>4
    <2>5. CASE \E rm \in RM : Decide(rm)
      <3>1. PICK rm \in RM : Decide(rm)
        BY <2>5
      <3>2. CASE /\ rmState[rm] = "prepared"
                 /\ canCommit
                 /\ rmState' = [rmState EXCEPT ![rm] = "committed"]
        <4>1. rmState'[rm1] = IF rm1 = rm THEN "committed" ELSE rmState[rm1]
          BY <2>2, <3>2, Z3
        <4>2. rmState'[rm1] # "aborted"
          BY <4>1, <3>2, Z3 DEF canCommit
        <4>3. QED
          BY <4>2
      <3>3. CASE /\ rmState[rm] \in {"working", "prepared"}
                 /\ notCommitted
                 /\ rmState' = [rmState EXCEPT ![rm] = "aborted"]
        <4>1. rmState'[rm2] = IF rm2 = rm THEN "aborted" ELSE rmState[rm2]
          BY <2>3, <3>3, Z3
        <4>2. rmState'[rm2] # "committed"
          BY <4>1, <3>3, Z3 DEF notCommitted
        <4>3. QED
          BY <4>2
      <3>4. QED
        BY <3>1, <3>2, <3>3 DEF Decide
    <2>6. QED
      BY <2>4, <2>5 DEF Next
  <1>3. QED
    BY <1>1, <1>2 DEF IndAuto

====
