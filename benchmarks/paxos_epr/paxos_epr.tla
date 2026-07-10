---- MODULE paxos_epr ----

EXTENDS Integers, FiniteSets, TLC, Randomization
-----------------------------------------------------------------------------

CONSTANT
    \* @type: Set(Str);
    Value,
    \* @type: Set(Str);
    Node,
    \* @type: Set(Set(Str));
    Quorum

ASSUME QuorumAssumption == /\ \A Q \in Quorum : Q \subseteq Node
                           /\ \A Q1, Q2 \in Quorum : Q1 \cap Q2 # {}

Round ==  Nat

\* @type: Int;
None == -1

  
  
  

VARIABLE
    \* @type: Set(Int);
    one_a,
    \* @type: Set(<<Str, Int, Int, Str>>);
    one_b_max_vote,
    \* @type: Set(<<Str, Int>>);
    one_b,
    \* @type: Set(<<Str, Int>>);
    left_rnd,
    \* @type: Set(<<Int, Str>>);
    proposal,
    \* @type: Set(<<Str, Int, Str>>);
    vote,
    \* @type: Set(<<Str, Int, Str>>);
    decision

vars == <<one_a,one_b_max_vote,one_b,left_rnd,proposal,vote,decision>>

TypeOK ==
    /\ one_a \in SUBSET Round
    /\ one_b_max_vote \in SUBSET (Node \X Round \X (Round \cup {None}) \X Value)
    /\ one_b \in SUBSET (Node \X Round)
    /\ left_rnd \in SUBSET (Node \X Round)
    /\ proposal \in SUBSET (Round \X Value)
    /\ vote \in SUBSET (Node \X Round \X Value)
    /\ decision \in SUBSET (Node \X Round \X Value)

TypeOKRandom ==
    /\ one_a \in RandomSetOfSubsets(4, 1, Round)
    /\ one_b_max_vote \in RandomSetOfSubsets(4, 2, Node \X Round \X (Round \cup {None}) \X Value)
    /\ one_b \in RandomSetOfSubsets(4, 2, Node \X Round)
    /\ left_rnd \in RandomSetOfSubsets(4, 2, Node \X Round)
    /\ proposal \in RandomSetOfSubsets(4, 2, Round \X Value)
    /\ vote \in RandomSetOfSubsets(10, 5, Node \X Round \X Value)
    /\ decision \in RandomSetOfSubsets(10, 1, Node \X Round \X Value)

\* @type: (Int) => Bool;
Send1a(b) ==
    /\ one_a' = one_a \cup {b}
    /\ UNCHANGED <<one_b_max_vote,one_b,left_rnd,proposal,vote,decision>>

\* @type: (Str, Int) => Bool;
JoinRound(n, r) ==
    \E maxr \in Round \cup {None}, maxv \in Value : 
        /\ r \in one_a
        /\ <<n,r>> \notin left_rnd
        
        
        /\ \/ (maxr = None /\ \A rx \in Round, vx \in Value : ~((r > rx) /\ <<n,rx,vx>> \in vote))
           \/ /\ maxr # None 
              /\ (r > maxr) /\ <<n,maxr,maxv>> \in vote
              /\ (\A mr \in Round, v \in Value : ((r > mr) /\ <<n,mr,v>> \in vote) => (mr <= maxr))
        /\ one_b_max_vote' = one_b_max_vote \cup {<<n,r,maxr,maxv>>}
        /\ one_b' = one_b \cup {<<n,r>>}
        /\ left_rnd' = left_rnd \cup {<<n,r2>> : r2 \in {rx \in Round : rx < r}}
        /\ UNCHANGED <<one_a,proposal,vote,decision>>

\* @type: (Int, Set(Str)) => Bool;
Propose(r,Q) ==
    \E maxr \in Round \cup {None}, v \in Value : 
        /\ \/ (maxr = None /\ \A n \in Node, mr \in Round, mv \in Value : ~(n \in Q /\ (r > mr) /\ <<n,mr,mv>> \in vote))
           \/ /\ maxr # None
              /\ (\E n \in Node : n \in Q /\ ~(r <= maxr) /\ <<n,maxr,v>> \in vote) 
              /\ (\A n \in Node, mr \in Round, mv \in Value : (n \in Q /\ ~(r <= mr) /\ <<n,maxr,mv>> \in vote) => (mr<=maxr))
        /\ \A mv \in Value : <<r,mv>> \notin proposal
        /\ \A n \in Node : n \in Q => <<n,r>> \in one_b
        /\ proposal' = proposal \cup {<<r,v>>}
        /\ UNCHANGED <<one_a,one_b_max_vote,one_b,left_rnd,vote,decision>>

\* @type: (Str, Str, Int) => Bool;
CastVote(n,v,r) ==
    /\ r # None
    /\ <<n,r>> \notin left_rnd
    /\ <<r,v>> \in proposal
    /\ vote' = vote \cup {<<n,r,v>>}
    /\ UNCHANGED <<one_a,one_b_max_vote,one_b,left_rnd,proposal,decision>>

\* @type: (Str, Int, Str, Set(Str)) => Bool;
Decide(n,r,v,Q) ==
    /\ r # None
    /\ \A m \in Node : m \in Q => <<m,r,v>> \in vote
    /\ decision' = decision \cup {<<n,r,v>>}
    /\ UNCHANGED <<one_a,one_b_max_vote,one_b,left_rnd,proposal,vote>>

Init ==
    /\ one_a = {} 
    /\ one_b_max_vote = {} 
    /\ one_b = {} 
    /\ left_rnd = {} 
    /\ proposal = {} 
    /\ vote = {} 
    /\ decision = {} 

Next == 
    \/ \E b \in Round : Send1a(b)
    \/ \E n \in Node, r \in Round : JoinRound(n, r)
    \/ \E r \in Round, Q \in Quorum : Propose(r,Q)
    \/ \E n \in Node, v \in Value, r \in Round : CastVote(n,v,r)
    \/ \E n \in Node, v \in Value, r \in Round, Q \in Quorum : Decide(n,r,v,Q)

    
    
    

Spec == Init /\ [][Next]_vars
----------------------------------------------------------------------------

Symmetry == Permutations(Node) \cup Permutations(Value)

NextUnchanged == UNCHANGED vars

Safety == 
    \A n1,n2 \in Node, r1,r2 \in Round, v1,v2 \in Value : 
        (<<n1,r1,v1>> \in decision /\ <<n2,r2,v2>> \in decision) => v1 = v2

====