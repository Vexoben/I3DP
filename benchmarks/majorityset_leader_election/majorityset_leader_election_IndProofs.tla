---- MODULE majorityset_leader_election_IndProofs ----
EXTENDS majorityset_leader_election, FiniteSetTheorems, TLAPS

\* I3DP result source:
\* outputs/benchmarks/majorityset_leader_election.out
\* Proof uses TypeOK.

StrConj_0 ==
  \A n \in Node : Cardinality(vote[n]) <= 1

StrConj_1 ==
  \A n \in Node : \A v \in voters[n] : n \in vote[v]

StrConj_2 ==
  \A n \in Node : n \in leader => voters[n] \in Majority

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ StrConj_0
  /\ StrConj_1
  /\ StrConj_2

ASSUME NodeFinite == IsFiniteSet(Node)
ASSUME NatTimesTwoIneq == \A a, b \in Nat : a >= b => a * 2 >= b * 2
ASSUME NatIneqTrans == \A a, b, c \in Nat : (a >= b /\ b > c) => a > c

LEMMA MajoritySuperset ==
  ASSUME NEW A \in Majority,
         NEW B \in SUBSET Node,
         A \subseteq B
  PROVE B \in Majority
<1>1. IsFiniteSet(B)
  BY NodeFinite, FS_Subset
<1>2. Cardinality(A) <= Cardinality(B)
  BY <1>1, FS_Subset DEF Majority
<1>3. IsFiniteSet(A)
  BY NodeFinite, FS_Subset DEF Majority
<1>4. Cardinality(A) \in Nat
  BY <1>3, FS_CardinalityType
<1>5. Cardinality(B) \in Nat
  BY <1>1, FS_CardinalityType
<1>6. Cardinality(Node) \in Nat
  BY NodeFinite, FS_CardinalityType
<1>7. Cardinality(B) * 2 >= Cardinality(A) * 2
  BY <1>2, <1>4, <1>5, NatTimesTwoIneq
<1>8. Cardinality(A) * 2 > Cardinality(Node)
  BY DEF Majority
<1>9. Cardinality(B) * 2 > Cardinality(Node)
  BY <1>6, <1>7, <1>8, <1>4, <1>5, NatIneqTrans
<1>10. QED
  BY <1>9 DEF Majority

LEMMA MajorityIntersect ==
  ASSUME NEW A \in Majority,
         NEW B \in Majority
  PROVE A \cap B # {}
<1> SUFFICES ASSUME A \cap B = {}
             PROVE FALSE
  BY Z3
<1>1. A \in SUBSET Node /\ B \in SUBSET Node
  BY DEF Majority
<1>2. IsFiniteSet(A) /\ IsFiniteSet(B)
  BY <1>1, NodeFinite, FS_Subset
<1>3. Cardinality(A) \in Nat /\ Cardinality(B) \in Nat /\ Cardinality(Node) \in Nat
  BY <1>2, NodeFinite, FS_CardinalityType
<1>4. A \cup B \subseteq Node
  BY <1>1, Z3
<1>5. Cardinality(A) + Cardinality(B) > Cardinality(Node)
  BY <1>3 DEF Majority, Z3
<1>6. IsFiniteSet(A \cap B)
  BY <1>2, FS_Intersection
<1>7. Cardinality(A \cap B) = 0
  BY <1>6, FS_EmptySet
<1>8. Cardinality(A \cup B) = Cardinality(A) + Cardinality(B) - Cardinality(A \cap B)
  BY <1>2, FS_Union
<1>9. Cardinality(A \cup B) = Cardinality(A) + Cardinality(B)
  BY <1>3, <1>7, <1>8, Z3
<1>10. Cardinality(A \cup B) <= Cardinality(Node)
  BY <1>4, NodeFinite, FS_Subset
<1>11. FALSE
  BY <1>5, <1>9, <1>10, <1>3, Z3
<1>12. QED
  BY <1>11

LEMMA VoteUnique ==
  ASSUME IndAuto,
         NEW voter \in Node,
         NEW x \in Node,
         NEW y \in Node,
         x \in vote[voter],
         y \in vote[voter]
  PROVE x = y
<1> SUFFICES ASSUME x # y
             PROVE FALSE
  BY Z3
<1>1. vote[voter] \in SUBSET Node
  BY DEF IndAuto, TypeOK
<1>2. IsFiniteSet(vote[voter])
  BY <1>1, NodeFinite, FS_Subset
<1>3. Cardinality(vote[voter]) \in Nat
  BY <1>2, FS_CardinalityType
<1>4. {x} \subseteq vote[voter]
  OBVIOUS
<1>5. IsFiniteSet({x})
  BY FS_Singleton
<1>6. Cardinality({x}) = 1
  BY FS_Singleton
<1>7. y \notin {x}
  OBVIOUS
<1>8. Cardinality({x} \cup {y}) = 2
  BY <1>5, <1>6, <1>7, FS_AddElement
<1>9. {x} \cup {y} \subseteq vote[voter]
  OBVIOUS
<1>10. Cardinality(vote[voter]) >= 2
  BY <1>8, <1>9, <1>2, FS_Subset
<1>11. Cardinality(vote[voter]) <= 1
  BY DEF IndAuto, StrConj_0
<1>12. FALSE
  BY <1>10, <1>11, <1>3, Z3
<1>13. QED
  BY <1>12

THEOREM Init => IndAuto
  <1> SUFFICES ASSUME Init
               PROVE IndAuto
    OBVIOUS
  <1>1. TypeOK
    BY DEF Init, TypeOK
  <1>2. Safety
    BY DEF Init, Safety
  <1>3. StrConj_0
    BY NodeFinite, FS_EmptySet DEF Init, StrConj_0
  <1>4. StrConj_1
    BY DEF Init, StrConj_1
  <1>5. StrConj_2
    BY DEF Init, StrConj_2
  <1>6. QED
    BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF IndAuto

THEOREM IndAuto /\ Next => IndAuto'
  <1> SUFFICES ASSUME IndAuto, Next
               PROVE IndAuto'
    OBVIOUS
  <1>1. CASE \E n1, n2 \in Node : Voting(n1, n2)
    <2>1. PICK n1, n2 \in Node : Voting(n1, n2)
      BY <1>1
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, Voting
    <2>3. Safety'
      BY <2>1 DEF IndAuto, Safety, Voting
    <2>4. StrConj_0'
      <3> SUFFICES ASSUME NEW n \in Node
                   PROVE Cardinality(vote'[n]) <= 1
        BY DEF StrConj_0
      <3>1. CASE n = n1
        <4>1. vote[n1] = {}
          BY <2>1 DEF Voting, DidNotVote
        <4>2. n1 \in DOMAIN vote
          BY DEF IndAuto, TypeOK
        <4>3. vote'[n1] = vote[n1] \cup {n2}
          BY <2>1, <4>2 DEF Voting
        <4>4. vote'[n1] = {n2}
          BY <4>1, <4>3, Z3
        <4>5. Cardinality(vote'[n1]) = 1
          BY <4>4, FS_Singleton
        <4>6. QED
          BY <3>1, <4>5, Z3
      <3>2. CASE n # n1
        <4>1. n \in DOMAIN vote
          BY DEF IndAuto, TypeOK
        <4>2. vote'[n] = vote[n]
          BY <2>1, <3>2, <4>1, Z3 DEF Voting
        <4>3. Cardinality(vote[n]) <= 1
          BY DEF IndAuto, StrConj_0
        <4>4. QED
          BY <4>2, <4>3
      <3>3. QED
        BY <3>1, <3>2
    <2>5. StrConj_1'
      <3> SUFFICES ASSUME NEW n \in Node,
                         NEW v \in voters'[n]
                   PROVE n \in vote'[v]
        BY DEF StrConj_1
      <3>1. voters'[n] = voters[n]
        BY <2>1 DEF Voting
      <3>2. v \in voters[n]
        BY <3>1, Z3
      <3>3. n \in vote[v]
        BY <3>2 DEF IndAuto, StrConj_1
      <3>4. CASE v = n1
        <4>1. vote[v] = {}
          BY <2>1, <3>4 DEF Voting, DidNotVote
        <4>2. n \in {}
          BY <3>3, <3>4, <4>1
        <4>3. FALSE
          BY <4>2
        <4>4. QED
          BY <4>3
      <3>5. CASE v # n1
        <4>1. v \in voters[n]
          BY <3>1, <3>2, Z3
        <4>2. voters[n] \in SUBSET Node
          BY DEF IndAuto, TypeOK
        <4>3. v \in Node
          BY <4>1, <4>2
        <4>4. v \in DOMAIN vote
          BY <4>3 DEF IndAuto, TypeOK
        <4>5. vote'[v] = vote[v]
          BY <2>1, <3>5, <4>4 DEF Voting
        <4>6. QED
          BY <3>3, <4>5
      <3>6. QED
        BY <3>4, <3>5
    <2>6. StrConj_2'
      BY <2>1 DEF IndAuto, StrConj_2, Voting
    <2>7. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6 DEF IndAuto
  <1>2. CASE \E voter, n \in Node, vs \in SUBSET Node : ReceiveVote(voter, n, vs)
    <2>1. PICK voter, n \in Node, vs \in SUBSET Node : ReceiveVote(voter, n, vs)
      BY <1>2
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, ReceiveVote
    <2>3. Safety'
      BY <2>1 DEF IndAuto, Safety, ReceiveVote
    <2>4. StrConj_0'
      BY <2>1 DEF IndAuto, StrConj_0, ReceiveVote
    <2>5. StrConj_1'
      <3> SUFFICES ASSUME NEW cand \in Node,
                         NEW v \in voters'[cand]
                   PROVE cand \in vote'[v]
        BY DEF StrConj_1
      <3>1. CASE cand = n
        <4>1. n \in DOMAIN voters
          BY DEF IndAuto, TypeOK
        <4>2. voters'[n] = vs \cup {voter}
          BY <2>1, <4>1 DEF ReceiveVote
        <4>3. CASE v = voter
          <5>1. n \in vote[voter]
            BY <2>1 DEF ReceiveVote
          <5>2. vote'[voter] = vote[voter]
            BY <2>1 DEF ReceiveVote
          <5>3. QED
            BY <3>1, <4>3, <5>1, <5>2
        <4>4. CASE v # voter
          <5>1. v \in vs \cup {voter}
            BY <3>1, <4>2
          <5>2. v \in vs
            BY <4>4, <5>1, Z3
          <5>3. v \in voters[n]
            BY <2>1, <5>2 DEF ReceiveVote
          <5>4. n \in vote[v]
            BY <5>3 DEF IndAuto, StrConj_1
          <5>5. v \in Node
            BY <5>3 DEF IndAuto, TypeOK
          <5>6. vote'[v] = vote[v]
            BY <2>1 DEF ReceiveVote
          <5>7. QED
            BY <3>1, <5>4, <5>6
        <4>5. QED
          BY <4>3, <4>4
      <3>2. CASE cand # n
        <4>1. cand \in DOMAIN voters
          BY <3>2 DEF IndAuto, TypeOK
        <4>2. voters'[cand] = voters[cand]
          BY <2>1, <3>2, <4>1 DEF ReceiveVote
        <4>3. v \in voters[cand]
          BY <4>2
        <4>4. cand \in vote[v]
          BY <4>3 DEF IndAuto, StrConj_1
        <4>5. vote'[v] = vote[v]
          BY <2>1 DEF ReceiveVote
        <4>6. QED
          BY <4>4, <4>5
      <3>3. QED
        BY <3>1, <3>2
    <2>6. StrConj_2'
      <3> SUFFICES ASSUME NEW cand \in Node,
                         cand \in leader'
                   PROVE voters'[cand] \in Majority
        BY DEF StrConj_2
      <3>1. cand \in leader
        BY <2>1 DEF ReceiveVote
      <3>2. voters[cand] \in Majority
        BY <3>1 DEF IndAuto, StrConj_2
      <3>3. CASE cand = n
        <4>1. n \in DOMAIN voters
          BY DEF IndAuto, TypeOK
        <4>2. voters[n] = vs
          BY <2>1 DEF ReceiveVote
        <4>3. voters'[n] = vs \cup {voter}
          BY <2>1, <4>1 DEF ReceiveVote
        <4>4. voters[n] \subseteq voters'[n]
          BY <4>2, <4>3, Z3
        <4>5. voters'[n] \in SUBSET Node
          BY <2>2 DEF TypeOK
        <4>6. QED
          BY <3>2, <3>3, <4>4, <4>5, MajoritySuperset
      <3>4. CASE cand # n
        <4>1. cand \in DOMAIN voters
          BY <3>4 DEF IndAuto, TypeOK
        <4>2. voters'[cand] = voters[cand]
          BY <2>1, <3>4, <4>1 DEF ReceiveVote
        <4>3. QED
          BY <3>2, <4>2
      <3>5. QED
        BY <3>3, <3>4
    <2>7. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6 DEF IndAuto
  <1>3. CASE \E n \in Node, vs \in SUBSET Node : BecomeLeader(n, vs)
    <2>1. PICK n \in Node, vs \in SUBSET Node : BecomeLeader(n, vs)
      BY <1>3
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, BecomeLeader
    <2>3. Safety'
      <3> SUFFICES ASSUME NEW x \in Node,
                         NEW y \in Node,
                         x \in leader',
                         y \in leader'
                   PROVE x = y
        BY DEF Safety
      <3>1. CASE x \in leader /\ y \in leader
        BY <3>1 DEF IndAuto, Safety
      <3>2. CASE ~(x \in leader /\ y \in leader)
        <4>1. leader' = leader \cup {n}
          BY <2>1 DEF BecomeLeader
        <4>2. CASE x = n /\ y \in leader
          <5>1. voters[n] = vs
            BY <2>1 DEF BecomeLeader
          <5>2. voters[n] \in Majority
            BY <2>1, <5>1 DEF BecomeLeader
          <5>3. voters[y] \in Majority
            BY <3>2, <4>2 DEF IndAuto, StrConj_2
          <5>4. voters[n] \cap voters[y] # {}
            BY <5>2, <5>3, MajorityIntersect
          <5>5. PICK v \in voters[n] \cap voters[y] : TRUE
            BY <5>4
          <5>6. v \in voters[n] /\ v \in voters[y]
            BY <5>5
          <5>7. n \in vote[v]
            BY <5>6 DEF IndAuto, StrConj_1
          <5>8. y \in vote[v]
            BY <5>6 DEF IndAuto, StrConj_1
          <5>9. v \in Node
            BY <5>6 DEF IndAuto, TypeOK
          <5>10. n = y
            BY VoteUnique, <5>7, <5>8, <5>9 DEF IndAuto
          <5>11. QED
            BY <4>2, <5>10, Z3
        <4>3. CASE y = n /\ x \in leader
          <5>1. voters[n] = vs
            BY <2>1 DEF BecomeLeader
          <5>2. voters[n] \in Majority
            BY <2>1, <5>1 DEF BecomeLeader
          <5>3. voters[x] \in Majority
            BY <3>2, <4>3 DEF IndAuto, StrConj_2
          <5>4. voters[n] \cap voters[x] # {}
            BY <5>2, <5>3, MajorityIntersect
          <5>5. PICK v \in voters[n] \cap voters[x] : TRUE
            BY <5>4
          <5>6. v \in voters[n] /\ v \in voters[x]
            BY <5>5
          <5>7. n \in vote[v]
            BY <5>6 DEF IndAuto, StrConj_1
          <5>8. x \in vote[v]
            BY <5>6 DEF IndAuto, StrConj_1
          <5>9. v \in Node
            BY <5>6 DEF IndAuto, TypeOK
          <5>10. n = x
            BY VoteUnique, <5>7, <5>8, <5>9 DEF IndAuto
          <5>11. QED
            BY <4>3, <5>10, Z3
        <4>4. CASE x = n /\ y = n
          BY <4>4
        <4>5. (x = n /\ y \in leader) \/ (y = n /\ x \in leader) \/ (x = n /\ y = n)
          BY <3>2, <4>1, Z3
        <4>6. QED
          BY <4>2, <4>3, <4>4, <4>5
      <3>3. QED
        BY <3>1, <3>2
    <2>4. StrConj_0'
      BY <2>1 DEF IndAuto, StrConj_0, BecomeLeader
    <2>5. StrConj_1'
      BY <2>1 DEF IndAuto, StrConj_1, BecomeLeader
    <2>6. StrConj_2'
      <3> SUFFICES ASSUME NEW cand \in Node,
                         cand \in leader'
                   PROVE voters'[cand] \in Majority
        BY DEF StrConj_2
      <3>1. CASE cand \in leader
        <4>1. voters[cand] \in Majority
          BY <3>1 DEF IndAuto, StrConj_2
        <4>2. voters'[cand] = voters[cand]
          BY <2>1 DEF BecomeLeader
        <4>3. QED
          BY <4>1, <4>2
      <3>2. CASE cand \notin leader
        <4>1. cand = n
          BY <2>1, <3>2, Z3 DEF BecomeLeader
        <4>2. voters[n] = vs
          BY <2>1 DEF BecomeLeader
        <4>3. voters'[n] = voters[n]
          BY <2>1 DEF BecomeLeader
        <4>4. QED
          BY <2>1, <4>1, <4>2, <4>3 DEF BecomeLeader
      <3>3. QED
        BY <3>1, <3>2
    <2>7. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6 DEF IndAuto
  <1>4. QED
    BY <1>1, <1>2, <1>3 DEF Next

====
