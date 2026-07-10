---- MODULE quorum_leader_election_IndProofs ----
EXTENDS quorum_leader_election, FiniteSetTheorems, Functions, TLAPS

\* I3DP result source:
\* outputs/benchmarks/quorum_leader_election.out
\* Proof uses TypeOK.

StrConj_0 ==
  \A i \in Node : isleader[i] => \E Q \in Quorums : \A v \in Q : voted[v] = i

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ \A i \in Node : isleader[i] => \E Q \in Quorums : \A v \in Q : voted[v] = i

ASSUME QuorumType == Quorums \subseteq SUBSET Node
ASSUME NodeFinite == IsFiniteSet(Node)
ASSUME QuorumsAreNonEmpty == \A Q \in Quorums : Q # {}
ASSUME QuorumsIntersect == \A Q1, Q2 \in Quorums : Q1 \cap Q2 # {}
ASSUME NilType == Nil \notin Node
ASSUME NatTimesTwoIneq == \A a, b \in Nat : a >= b => a * 2 >= b * 2
ASSUME NatIneqTrans == \A a, b, c \in Nat : (a >= b /\ b > c) => a > c

LEMMA QuorumSupersetIsQuorum ==
  ASSUME NEW Q \in Quorums,
         NEW T \in SUBSET Node,
         Q \subseteq T
  PROVE T \in Quorums
<1>1. IsFiniteSet(T)
  BY NodeFinite, FS_Subset
<1>2. Cardinality(Q) <= Cardinality(T)
  BY <1>1, QuorumType, FS_Subset
<1>3. IsFiniteSet(Node)
  BY NodeFinite
<1>4. Q \in SUBSET Node
  BY QuorumType
<1>5. IsFiniteSet(Q)
  BY <1>3, <1>4, FS_Subset
<1>6. Cardinality(Q) \in Nat
  BY <1>5, FS_CardinalityType
<1>7. Cardinality(T) \in Nat
  BY <1>1, FS_CardinalityType
<1>8. Cardinality(Node) \in Nat
  BY <1>3, FS_CardinalityType
<1>9. Cardinality(T) * 2 >= Cardinality(Q) * 2
  BY <1>2, <1>6, <1>7, NatTimesTwoIneq
<1>10. Cardinality(Q) * 2 > Cardinality(Node)
  BY DEF Quorums
<1>11. Cardinality(Q) * 2 \in Nat
  BY <1>6, Z3
<1>12. Cardinality(T) * 2 \in Nat
  BY <1>7, Z3
<1>13. Cardinality(T) * 2 > Cardinality(Node)
  BY <1>8, <1>9, <1>10, <1>11, <1>12, NatIneqTrans
<1>. QED
  BY <1>13 DEF Quorums

THEOREM Init => IndAuto
  <1> SUFFICES ASSUME Init
               PROVE IndAuto
    OBVIOUS
  <1>1. TypeOK
    BY DEF Init, TypeOK
  <1>2. Safety
    BY DEF Init, Safety
  <1>3. StrConj_0
    BY DEF Init, StrConj_0
  <1>4. QED
    BY <1>1, <1>2, <1>3 DEF IndAuto, StrConj_0

THEOREM IndAuto /\ Next => IndAuto'
  <1> SUFFICES ASSUME IndAuto, Next
               PROVE IndAuto'
    OBVIOUS
  <1>1. CASE \E voter, cand \in Node : Vote(voter, cand)
    <2>1. PICK voter, cand \in Node : Vote(voter, cand)
      BY <1>1
    <2>2. DOMAIN voted = Node
      BY DEF IndAuto, TypeOK
    <2>3. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, Vote
    <2>4. Safety'
      BY <2>1 DEF IndAuto, Safety, Vote
    <2>5. StrConj_0'
      <3> SUFFICES ASSUME NEW x \in Node,
                         isleader'[x]
                   PROVE \E Q \in Quorums : \A v \in Q : voted'[v] = x
        BY DEF StrConj_0
      <3>1. isleader[x]
        BY <2>1 DEF Vote
      <3>2. PICK Q \in Quorums : \A v \in Q : voted[v] = x
        BY <3>1 DEF IndAuto, StrConj_0
      <3>3. Q \subseteq {v \in Node : voted'[v] = x}
        <4> SUFFICES ASSUME NEW v \in Q
                     PROVE v \in {v \in Node : voted'[v] = x}
          OBVIOUS
        <4>1. voted[v] = x
          BY <3>2
        <4>2. CASE v = voter
          <5>1. voted[v] = Nil
            BY <2>1, <4>2 DEF Vote
          <5>2. x = Nil
            BY <4>1, <5>1
          <5>3. FALSE
            BY <5>2, NilType
          <5>4. QED
            BY <5>3
        <4>3. CASE v # voter
          <5>1. v \in Node
            BY <3>2, QuorumType
          <5>2. v \in DOMAIN voted
            BY <2>2, <5>1
          <5>3. voted'[v] = voted[v]
            BY <2>1, <4>3, <5>2, Z3 DEF Vote
          <5>4. QED
            BY <5>1, <4>1, <5>3, Z3
        <4>4. QED
          BY <4>2, <4>3
      <3>4. \A v \in Q : voted'[v] = x
        BY <3>3
      <3>5. QED
        BY <3>2, <3>4
    <2>6. IndAuto'
      BY <2>3, <2>4, <2>5 DEF IndAuto, TypeOK, Safety, StrConj_0
    <2>7. QED
      BY <2>6

  <1>2. CASE \E i \in Node : \E Q \in Quorums : BecomeLeader(i, Q)
    <2>1. PICK i \in Node, Q \in Quorums : BecomeLeader(i, Q)
      BY <1>2
    <2>2. DOMAIN isleader = Node
      BY DEF IndAuto, TypeOK
    <2>3. DOMAIN voted = Node
      BY DEF IndAuto, TypeOK
    <2>4. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, BecomeLeader
    <2>5. Safety'
      <3> SUFFICES ASSUME NEW i1 \in Node,
                         NEW i2 \in Node,
                         isleader'[i1] /\ isleader'[i2]
                   PROVE i1 = i2
        BY DEF Safety
      <3>1. CASE i1 = i /\ i2 = i
        BY <3>1
      <3>2. CASE i1 = i /\ i2 # i
        <4>1. i2 \in DOMAIN isleader
          BY <2>2
        <4>2. isleader'[i2] = isleader[i2]
          BY <2>1, <3>2, <4>1, Z3 DEF BecomeLeader
        <4>3. isleader[i2]
          BY <4>2, Z3
        <4>4. PICK Q2 \in Quorums : \A v \in Q2 : voted[v] = i2
          BY <4>3 DEF IndAuto, StrConj_0
        <4>5. PICK n \in Node : n \in Q /\ n \in Q2
          BY <2>1, <4>4, QuorumsIntersect, QuorumType
        <4>6. voted[n] = i
          BY <2>1, <4>5 DEF BecomeLeader
        <4>7. voted[n] = i2
          BY <4>4, <4>5
        <4>8. QED
          BY <3>2, <4>6, <4>7
      <3>3. CASE i1 # i /\ i2 = i
        <4>1. i1 \in DOMAIN isleader
          BY <2>2
        <4>2. isleader'[i1] = isleader[i1]
          BY <2>1, <3>3, <4>1, Z3 DEF BecomeLeader
        <4>3. isleader[i1]
          BY <4>2, Z3
        <4>4. PICK Q1 \in Quorums : \A v \in Q1 : voted[v] = i1
          BY <4>3 DEF IndAuto, StrConj_0
        <4>5. PICK n \in Node : n \in Q1 /\ n \in Q
          BY <2>1, <4>4, QuorumsIntersect, QuorumType
        <4>6. voted[n] = i1
          BY <4>4, <4>5
        <4>7. voted[n] = i
          BY <2>1, <4>5 DEF BecomeLeader
        <4>8. QED
          BY <3>3, <4>6, <4>7
      <3>4. CASE i1 # i /\ i2 # i
        <4>1. i1 \in DOMAIN isleader
          BY <2>2
        <4>2. i2 \in DOMAIN isleader
          BY <2>2
        <4>3. isleader'[i1] = isleader[i1]
          BY <2>1, <3>4, <4>1, Z3 DEF BecomeLeader
        <4>4. isleader'[i2] = isleader[i2]
          BY <2>1, <3>4, <4>2, Z3 DEF BecomeLeader
        <4>5. isleader[i1] /\ isleader[i2]
          BY <4>3, <4>4, Z3
        <4>6. QED
          BY <4>5 DEF IndAuto, Safety
      <3>5. QED
        BY <3>1, <3>2, <3>3, <3>4
    <2>6. StrConj_0'
      <3> SUFFICES ASSUME NEW x \in Node,
                         isleader'[x]
                   PROVE \E Q0 \in Quorums : \A v \in Q0 : voted'[v] = x
        BY DEF StrConj_0
      <3>1. CASE x = i
        <4>1. Q \in Quorums
          BY <2>1 DEF BecomeLeader
        <4>2. \A v \in Q : voted'[v] = x
          <5> SUFFICES ASSUME NEW v \in Q
                       PROVE voted'[v] = x
            OBVIOUS
          <5>1. voted'[v] = i
            BY <2>1 DEF BecomeLeader
          <5>2. x = i
            BY <3>1
          <5>3. QED
            BY <5>1, <5>2
        <4>3. QED
          BY <4>1, <4>2
      <3>2. CASE x # i
        <4>1. x \in DOMAIN isleader
          BY <2>2
        <4>2. isleader'[x] = isleader[x]
          BY <2>1, <3>2, <4>1, Z3 DEF BecomeLeader
        <4>3. isleader[x]
          BY <4>2, Z3
        <4>4. PICK Q0 \in Quorums : \A v \in Q0 : voted[v] = x
          BY <4>3 DEF IndAuto, StrConj_0
        <4>5. \A v \in Q0 : voted'[v] = x
          <5> SUFFICES ASSUME NEW v \in Q0
                       PROVE voted'[v] = x
            OBVIOUS
          <5>1. v \in DOMAIN voted
            BY <2>3, <4>4, QuorumType
          <5>2. voted'[v] = voted[v]
            BY <2>1, <5>1 DEF BecomeLeader
          <5>3. voted[v] = x
            BY <4>4
          <5>4. QED
            BY <5>2, <5>3
        <4>6. QED
          BY <4>4, <4>5
      <3>3. QED
        BY <3>1, <3>2
    <2>7. IndAuto'
      BY <2>4, <2>5, <2>6 DEF IndAuto, TypeOK, Safety, StrConj_0
    <2>8. QED
      BY <2>7

  <1>3. QED
    BY <1>1, <1>2 DEF Next

====
