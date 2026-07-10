---- MODULE toy_consensus ----

EXTENDS TLC, FiniteSets, Naturals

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
    \* @type: Set(Str);
    decision

vars == <<vote,decision>>

Quorums == {i \in SUBSET(Node) : Cardinality(i) * 2 > Cardinality(Node)}

ChosenAt(v, Q) == \A m \in Q : vote[m] = v

CastVote(i, v) ==
    /\ vote[i] = Nil
    /\ vote' = [vote EXCEPT ![i] = v]
    /\ UNCHANGED decision

Decide(v, Q) ==
    /\ ChosenAt(v, Q)
    /\ decision' = decision \cup {v}
    /\ UNCHANGED vote

Init == 
    /\ vote = [n \in Node |-> Nil]
    /\ decision = {}

Next == 
    \/ \E i \in Node, v \in Value : CastVote(i, v)
    \/ \E v \in Value, Q \in Quorums : Decide(v, Q)

TypeOK == 
    /\ vote \in [Node -> Value \cup {Nil}]
    /\ decision \in SUBSET Value

NextUnchanged == UNCHANGED vars

Safety == \A vi, vj \in decision : vi = vj

Symmetry == Permutations(Node) \cup Permutations(Value)

====
