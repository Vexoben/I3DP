---- MODULE toy_consensus_IndProofs ----
EXTENDS toy_consensus, FiniteSetTheorems, TLAPS

\* I3DP result source:
\* outputs/benchmarks/toy_consensus.out
\* Proof uses TypeOK.

StrConj_1 ==
  \A v \in decision : \E Q \in Quorums : \A m \in Q : vote[m] = v

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ \A v \in decision : \E Q \in Quorums : \A m \in Q : vote[m] = v

ASSUME QuorumType == Quorums \subseteq SUBSET Node
ASSUME QuorumsAreNonEmpty == \A Q \in Quorums : Q # {}
ASSUME QuorumsIntersect == \A Q1, Q2 \in Quorums : Q1 \cap Q2 # {}
ASSUME NilType == Nil \notin Value

THEOREM Init => IndAuto
  BY DEF Init, Next, IndAuto, TypeOK, Safety, StrConj_1

THEOREM IndAuto /\ Next => IndAuto'
  <1> SUFFICES ASSUME IndAuto, Next
               PROVE IndAuto'
    OBVIOUS
  <1>1. CASE \E i \in Node, v \in Value : CastVote(i, v)
    <2>1. PICK i \in Node, v \in Value : CastVote(i, v)
      BY <1>1
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, CastVote
    <2>3. Safety'
      BY <2>1 DEF IndAuto, Safety, CastVote
    <2>4. StrConj_1'
      <3> SUFFICES ASSUME NEW val \in decision'
                   PROVE \E Q \in Quorums : \A m \in Q : vote'[m] = val
        BY DEF StrConj_1
      <3>1. val \in decision
        BY <2>1 DEF CastVote
      <3>2. val \in Value
        BY <3>1 DEF IndAuto, TypeOK
      <3>3. PICK Q \in Quorums : \A m \in Q : vote[m] = val
        BY <3>1 DEF IndAuto, StrConj_1
      <3>4. \A m \in Q : vote'[m] = val
        <4> SUFFICES ASSUME NEW m \in Q
                     PROVE vote'[m] = val
          OBVIOUS
        <4>1. CASE m = i
          <5>1. vote[i] = val
            BY <3>3, <4>1
          <5>2. vote[i] = Nil
            BY <2>1 DEF CastVote
          <5>3. FALSE
            BY <3>2, <5>1, <5>2, NilType
          <5>4. QED
            BY <5>3
        <4>2. CASE m # i
          <5>1. m \in DOMAIN vote
            BY <3>3, QuorumType DEF IndAuto, TypeOK
          <5>2. vote'[m] = vote[m]
            BY <2>1, <4>2, <5>1, Z3 DEF CastVote
          <5>3. vote[m] = val
            BY <3>3
          <5>4. QED
            BY <5>2, <5>3
        <4>3. QED
          BY <4>1, <4>2
      <3>5. QED
        BY <3>3, <3>4
    <2>5. QED
      BY <2>2, <2>3, <2>4 DEF IndAuto, TypeOK, Safety, StrConj_1
  <1>2. CASE \E v \in Value, Q \in Quorums : Decide(v, Q)
    <2>1. PICK v \in Value, Q \in Quorums : Decide(v, Q)
      BY <1>2
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, Decide
    <2>3. Safety'
      <3> SUFFICES ASSUME NEW vi \in decision',
                         NEW vj \in decision',
                         vi # vj
                   PROVE FALSE
        BY DEF Safety
      <3>1. vi \in decision \/ vj \in decision
        BY <2>1, Z3 DEF Decide, IndAuto, Safety
      <3>2. CASE vi \in decision
        <4>1. vj = v
          BY <2>1, <3>2, Z3 DEF Decide, IndAuto, Safety
        <4>2. PICK Qvi \in Quorums : \A m \in Qvi : vote[m] = vi
          BY <3>2 DEF IndAuto, StrConj_1
        <4>3. PICK n \in Node : n \in Q /\ n \in Qvi
          BY <2>1, <4>2, QuorumsIntersect, QuorumType
        <4>4. vote[n] = v
          BY <2>1, <4>3 DEF Decide, ChosenAt
        <4>5. vote[n] = vi
          BY <4>2, <4>3
        <4>6. QED
          BY <4>1, <4>4, <4>5, Z3
      <3>3. CASE vj \in decision
        <4>1. vi = v
          BY <2>1, <3>3, Z3 DEF Decide, IndAuto, Safety
        <4>2. PICK Qvj \in Quorums : \A m \in Qvj : vote[m] = vj
          BY <3>3 DEF IndAuto, StrConj_1
        <4>3. PICK n \in Node : n \in Q /\ n \in Qvj
          BY <2>1, <4>2, QuorumsIntersect, QuorumType
        <4>4. vote[n] = v
          BY <2>1, <4>3 DEF Decide, ChosenAt
        <4>5. vote[n] = vj
          BY <4>2, <4>3
        <4>6. QED
          BY <4>1, <4>4, <4>5, Z3
      <3>4. QED
        BY <3>1, <3>2, <3>3
    <2>4. StrConj_1'
      <3> SUFFICES ASSUME NEW val \in decision'
                   PROVE \E Q0 \in Quorums : \A m \in Q0 : vote'[m] = val
        BY DEF StrConj_1
      <3>1. CASE val \in decision
        <4>1. PICK Q0 \in Quorums : \A m \in Q0 : vote[m] = val
          BY <3>1 DEF IndAuto, StrConj_1
        <4>2. \A m \in Q0 : vote'[m] = val
          BY <2>1, <4>1 DEF Decide
        <4>3. QED
          BY <4>1, <4>2
      <3>2. CASE val \notin decision
        <4>1. val = v
          BY <2>1, <3>2 DEF Decide
        <4>2. \A m \in Q : vote'[m] = val
          BY <2>1, <4>1 DEF Decide, ChosenAt
        <4>3. QED
          BY <2>1, <4>2
      <3>3. QED
        BY <3>1, <3>2
    <2>5. QED
      BY <2>2, <2>3, <2>4 DEF IndAuto, TypeOK, Safety, StrConj_1
  <1>3. QED
    BY <1>1, <1>2 DEF Next

====
