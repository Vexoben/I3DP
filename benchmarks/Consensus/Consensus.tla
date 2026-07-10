----------------------------- MODULE Consensus ------------------------------

EXTENDS Naturals, FiniteSets

CONSTANT
    \* @type: Set(Str);
    Value
VARIABLE
    \* @type: Set(Str);
    chosen
TypeOK == /\ chosen \in SUBSET Value

Init == chosen = {}

Next == /\ chosen = {}
        /\ \E v \in Value : chosen' = {v}

Spec == Init /\ [][Next]_chosen
-----------------------------------------------------------------------------

Safety == /\ TypeOK
          /\ Cardinality(chosen) \leq 1

-----------------------------------------------------------------------------

Success == <>(chosen # {})
LiveSpec == Spec /\ WF_chosen(Next)
=============================================================================
