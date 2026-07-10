---- MODULE quorum_leader_election ----

EXTENDS TLC, Naturals, FiniteSets

CONSTANT
    \* @type: Set(Str);
    Node
CONSTANT
    \* @type: Str;
    Nil

VARIABLE
    \* @type: Str -> Bool;
    isleader,
    \* @type: Str -> Str;
    voted

vars == <<isleader, voted>>

Quorums == {i \in SUBSET(Node) : Cardinality(i) * 2 > Cardinality(Node)}

Vote(i,j) == 
    /\ voted[i] = Nil
    /\ voted' = [voted EXCEPT ![i]=j]
    /\ UNCHANGED isleader

BecomeLeader(i,Q) == 
    
    /\ \A v \in Q : voted[v] = i
    /\ isleader' = [isleader EXCEPT ![i] = TRUE]
    /\ UNCHANGED voted

Init == 
    /\ isleader = [n \in Node |-> FALSE]
    /\ voted = [n \in Node |-> Nil]

Next ==
    \/ \E i,j \in Node : Vote(i,j) 
    \/ \E i \in Node : \E Q \in Quorums : BecomeLeader(i, Q)

Safety == \A i,j \in Node : (isleader[i] /\ isleader[j]) => (i=j)

TypeOK ==
    /\ isleader \in [Node -> BOOLEAN]
    /\ voted \in [Node -> Node \cup {Nil}]

NextUnchanged == UNCHANGED vars

====
