------------------------------- MODULE TCommit ------------------------------

EXTENDS TLC

CONSTANT
  \* @type: Set(Str);
  RM
VARIABLE
  \* @type: Str -> Str;
  rmState
-----------------------------------------------------------------------------
TCTypeOK ==
  rmState \in [RM -> {"working", "prepared", "committed", "aborted"}]

Init == rmState = [rm \in RM |-> "working"]

canCommit == \A rm \in RM : rmState[rm] \in {"prepared", "committed"}

notCommitted == \A rm \in RM : rmState[rm] # "committed"
-----------------------------------------------------------------------------

Prepare(rm) == /\ rmState[rm] = "working"
               /\ rmState' = [rmState EXCEPT ![rm] = "prepared"]

Decide(rm)  == \/ /\ rmState[rm] = "prepared"
                  /\ canCommit
                  /\ rmState' = [rmState EXCEPT ![rm] = "committed"]
               \/ /\ rmState[rm] \in {"working", "prepared"}
                  /\ notCommitted
                  /\ rmState' = [rmState EXCEPT ![rm] = "aborted"]

Next == \E rm \in RM : Prepare(rm) \/ Decide(rm)
-----------------------------------------------------------------------------
TCSpec == Init /\ [][Next]_rmState
-----------------------------------------------------------------------------

Safety ==
  \A rm1, rm2 \in RM : ~ /\ rmState[rm1] = "aborted"
                         /\ rmState[rm2] = "committed"

Symmetry == Permutations(RM)
=============================================================================
