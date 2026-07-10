---- MODULE toy_consensus_forall ----

EXTENDS TLC, Naturals, FiniteSets

CONSTANT
    \* @type: Set(Str);
    Node,
    \* @type: Set(Str);
    Value,
    \* @type: Str;
    Nil

VARIABLE
    \* @type: Str -> Str;
    vote,
    \* @type: Str -> Bool;
    voted,
    \* @type: Set(Str);
    decided

vars == <<vote, voted, decided>>

Quorums == {i \in SUBSET(Node) : Cardinality(i) * 2 > Cardinality(Node)}

CastVote(i, v) == 
    /\ ~voted[i]
    /\ vote' = [vote EXCEPT ![i] = v]
    /\ voted' = [voted EXCEPT ![i] = TRUE]
    /\ UNCHANGED <<decided>>

Decide(v, Q) == 
    /\ \A n \in Q : vote[n] = v
    /\ decided' = decided \cup {v}
    /\ UNCHANGED <<vote,voted>>

Init ==
    /\ vote = [n \in Node |-> Nil]
    /\ voted = [n \in Node |-> FALSE]
    /\ decided = {}

Next == 
    \/ \E i \in Node, v \in Value : CastVote(i, v)
    \/ \E v \in Value, Q \in Quorums : Decide(v, Q)

NextUnchanged == UNCHANGED vars

Safety == \A vi,vj \in decided : vi = vj

TypeOK == 
    /\ vote \in [Node -> Value \cup {Nil}]
    /\ voted \in [Node -> BOOLEAN]
    /\ decided \in SUBSET Value

Symmetry == Permutations(Node)

====
