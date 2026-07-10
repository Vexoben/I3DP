---- MODULE toy_consensus_epr ----

EXTENDS TLC, Naturals, FiniteSets

CONSTANT
    \* @type: Set(Str);
    Node,
    \* @type: Set(Set(Str));
    Quorum,
    \* @type: Set(Str);
    Value

VARIABLE
    \* @type: Set(Str);
    voted,
    \* @type: Set(<<Str, Str>>);
    vote,
    \* @type: Set(Str);
    decided

vars == <<voted,vote,decided>>

ChosenAt(Q, v) == \A n \in Q : <<n,v>> \in vote

CastVote(n, v) == 
    /\ n \notin voted
    /\ vote' = vote \cup {<<n,v>>}
    /\ voted' = voted \cup {n}
    /\ UNCHANGED <<decided>>

Decide(v, Q) == 
    /\ ChosenAt(Q, v)
    /\ decided' = decided \cup {v}
    /\ UNCHANGED <<vote,voted>>

Init ==
    /\ voted = {}
    /\ vote = {}
    /\ decided = {}

Next == 
    \/ \E i \in Node, v \in Value : CastVote(i, v)
    \/ \E v \in Value, Q \in Quorum : Decide(v, Q)

NextUnchanged == UNCHANGED vars

TypeOK == 
    /\ voted \in SUBSET Node
    /\ vote \in SUBSET (Node \X Value)
    /\ decided \in SUBSET Value

Safety == \A vi,vj \in decided : vi = vj

Symmetry == Permutations(Node) \cup Permutations(Value)

====
