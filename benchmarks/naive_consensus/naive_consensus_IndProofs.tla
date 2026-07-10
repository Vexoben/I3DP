---- MODULE naive_consensus_IndProofs ----
EXTENDS naive_consensus, TLAPS

\* I3DP result source:
\* outputs/benchmarks/naive_consensus.out
\* Proof uses TypeOK.

StrConj_0 ==
  \A v \in Value : v \in decision => \E Q \in Quorum : <<Q,v>> \in decide

StrConj_1 ==
  \A n \in Node : \A i, j \in Value : (<<n,i>> \in vote /\ <<n,j>> \in vote) => i = j

StrConj_2 ==
  \A Q \in Quorum : \A v \in Value : <<Q,v>> \in decide => \A n \in Q : <<n,v>> \in vote

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ StrConj_0
  /\ StrConj_1
  /\ StrConj_2

ASSUME QuorumType == Quorum \subseteq SUBSET Node
ASSUME QuorumIntersect == \A Q1, Q2 \in Quorum : Q1 \cap Q2 # {}

THEOREM Init => IndAuto
  BY DEF Init, Next, IndAuto, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2

THEOREM IndAuto /\ Next => IndAuto'
  <1> SUFFICES ASSUME IndAuto, Next
               PROVE IndAuto'
    OBVIOUS
  <1>1. CASE \E n \in Node, v \in Value : CastVote(n, v)
    BY <1>1, Z3 DEF Next, IndAuto, TypeOK, Safety, CastVote, StrConj_0, StrConj_1, StrConj_2
  <1>2. CASE \E Q \in Quorum, v \in Value : CollectVotes(Q, v)
    BY <1>2, Z3 DEF Next, IndAuto, TypeOK, Safety, CollectVotes, StrConj_0, StrConj_1, StrConj_2
  <1>3. CASE \E Q \in Quorum, v \in Value : LearnValue(Q, v)
    <2>1. PICK Q \in Quorum, v \in Value : LearnValue(Q, v)
      BY <1>3
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, LearnValue
    <2>3. StrConj_0'
      BY <2>1, Z3 DEF IndAuto, TypeOK, LearnValue, StrConj_0
    <2>4. StrConj_1'
      BY <2>1, Z3 DEF IndAuto, TypeOK, LearnValue, StrConj_1
    <2>5. StrConj_2'
      BY <2>1, Z3 DEF IndAuto, TypeOK, LearnValue, StrConj_2
    <2>6. Safety'
      <3> SUFFICES ASSUME NEW v1 \in Value,
                         NEW v2 \in Value,
                         v1 \in decision',
                         v2 \in decision'
                   PROVE v1 = v2
        BY DEF Safety
      <3>1. PICK Q1 \in Quorum : <<Q1, v1>> \in decide'
        BY <2>3 DEF StrConj_0
      <3>2. PICK Q2 \in Quorum : <<Q2, v2>> \in decide'
        BY <2>3 DEF StrConj_0
      <3>3. PICK n \in Node : n \in Q1 /\ n \in Q2
        BY <3>1, <3>2, QuorumIntersect, QuorumType
      <3>4. <<n, v1>> \in vote'
        BY <2>5, <3>1, <3>3 DEF StrConj_2
      <3>5. <<n, v2>> \in vote'
        BY <2>5, <3>2, <3>3 DEF StrConj_2
      <3>6. v1 = v2
        BY <2>4, <3>4, <3>5 DEF StrConj_1
      <3>7. QED
        BY <3>6
    <2>7. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6 DEF IndAuto, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2
  <1>4. QED
    BY <1>1, <1>2, <1>3 DEF Next

====
