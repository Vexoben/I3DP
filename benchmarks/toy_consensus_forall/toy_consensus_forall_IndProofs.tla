---- MODULE toy_consensus_forall_IndProofs ----
EXTENDS toy_consensus_forall, TLAPS

\* I3DP result source:
\* outputs/benchmarks/toy_consensus_forall.out
\* Proof uses TypeOK.

StrConj_0 ==
  \A n \in Node : vote[n] # Nil => voted[n] = TRUE

StrConj_1 ==
  \A v \in decided : \E n \in Node : vote[n] = v

StrConj_2 ==
  \A v \in decided : \E Q \in Quorums : \A n \in Q : vote[n] = v

AuxStrConj_0 ==
  decided # {} => \E n \in Node : voted[n] = TRUE

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ \A n \in Node : vote[n] # Nil => voted[n] = TRUE
  /\ \A v \in decided : \E Q \in Quorums : \A n \in Q : vote[n] = v

Inv ==
  /\ TypeOK
  /\ Safety
  /\ StrConj_0
  /\ StrConj_1
  /\ StrConj_2
  /\ AuxStrConj_0

ASSUME QuorumType == Quorums \subseteq SUBSET Node
ASSUME QuorumsAreNonEmpty == \A Q \in Quorums : Q # {}
ASSUME QuorumsIntersect == \A Q1, Q2 \in Quorums : Q1 \cap Q2 # {}
ASSUME NilType == Nil \notin Value

THEOREM InitImpliesInv ==
  Init => Inv
  BY DEF Init, Inv, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, AuxStrConj_0

THEOREM IndAutoImpliesInv ==
  IndAuto => Inv
<1> SUFFICES ASSUME IndAuto
             PROVE Inv
  OBVIOUS
<1>1. AuxStrConj_0
  <2>1. CASE decided = {}
    BY <2>1 DEF AuxStrConj_0
  <2>2. CASE decided # {}
    <3>1. PICK v \in decided : TRUE
      BY <2>2
    <3>2. PICK Q \in Quorums : \A n \in Q : vote[n] = v
      BY <3>1 DEF IndAuto, StrConj_2
    <3>3. PICK n \in Node : n \in Q
      BY <3>2, QuorumsAreNonEmpty, QuorumType
    <3>4. vote[n] # Nil
      BY <3>1, <3>2, <3>3, NilType, Z3 DEF IndAuto, TypeOK
    <3>5. voted[n]
      BY <3>2, <3>3, <3>4 DEF IndAuto, StrConj_0
    <3>6. QED
      BY <2>2, <3>3, <3>5 DEF AuxStrConj_0
  <2>3. QED
    BY <2>1, <2>2
<1>2. TypeOK
  BY DEF IndAuto
<1>3. Safety
  BY DEF IndAuto
<1>4. StrConj_0
  BY DEF IndAuto, StrConj_0
<1>5. StrConj_1
  <2> SUFFICES ASSUME NEW v \in decided
               PROVE \E n \in Node : vote[n] = v
    BY DEF StrConj_1
  <2>1. PICK Q \in Quorums : \A n \in Q : vote[n] = v
    BY DEF IndAuto, StrConj_2
  <2>2. PICK n \in Node : n \in Q
    BY <2>1, QuorumsAreNonEmpty, QuorumType
  <2>3. QED
    BY <2>1, <2>2
<1>6. StrConj_2
  BY DEF IndAuto, StrConj_2
<1>7. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6 DEF Inv

THEOREM InvImpliesIndAuto ==
  Inv => IndAuto
<1> SUFFICES ASSUME Inv
             PROVE IndAuto
  OBVIOUS
<1>1. TypeOK
  BY DEF Inv
<1>2. Safety
  BY DEF Inv
<1>3. StrConj_0
  BY DEF Inv
<1>4. StrConj_2
  BY DEF Inv, StrConj_2
<1>5. QED
  BY <1>1, <1>2, <1>3, <1>4 DEF IndAuto, StrConj_0, StrConj_2

THEOREM InvPreserved ==
  Inv /\ Next => Inv'
  <1> SUFFICES ASSUME Inv, Next
               PROVE Inv'
    OBVIOUS
  <1>1. CASE \E i \in Node, v \in Value : CastVote(i, v)
    <2>1. PICK i \in Node, v \in Value : CastVote(i, v)
      BY <1>1
    <2>2. TypeOK'
      BY <2>1, Z3 DEF Inv, TypeOK, CastVote
    <2>3. Safety'
      BY <2>1, Z3 DEF Inv, Safety, CastVote
    <2>4. StrConj_1'
      <3> SUFFICES ASSUME NEW val \in decided'
                   PROVE \E n \in Node : vote'[n] = val
        BY DEF StrConj_1
      <3>1. val \in decided
        BY <2>1 DEF CastVote
      <3>2. val \in Value
        BY <3>1 DEF Inv, TypeOK
      <3>3. PICK n \in Node : vote[n] = val
        BY <3>1 DEF Inv, StrConj_1
      <3>4. CASE n = i
        <4>1. ~voted[i]
          BY <2>1 DEF CastVote
        <4>2. vote[i] # Nil
          BY <3>2, <3>3, <3>4, NilType, Z3
        <4>3. voted[i]
          BY <4>2 DEF Inv, StrConj_0
        <4>4. FALSE
          BY <4>1, <4>3
        <4>5. QED
          BY <4>4
      <3>5. CASE n # i
        <4>1. n \in DOMAIN vote
          BY <3>3 DEF Inv, TypeOK
        <4>2. vote'[n] = vote[n]
          BY <2>1, <3>5, <4>1, Z3 DEF CastVote
        <4>3. vote'[n] = val
          BY <3>3, <4>2
        <4>4. QED
          BY <3>3, <4>3
      <3>6. QED
        BY <3>4, <3>5
    <2>5. AuxStrConj_0'
      <3>1. CASE decided' = {}
        BY <3>1 DEF AuxStrConj_0
      <3>2. CASE decided' # {}
        <4>1. i \in DOMAIN voted
          BY DEF Inv, TypeOK
        <4>2. voted'[i] = TRUE
          BY <2>1, <4>1, Z3 DEF CastVote
        <4>3. QED
          BY <2>1, <3>2, <4>2 DEF AuxStrConj_0
      <3>3. QED
        BY <3>1, <3>2
    <2>6. StrConj_0'
      BY <2>1, Z3 DEF Inv, TypeOK, StrConj_0, CastVote
    <2>7. StrConj_2'
      <3> SUFFICES ASSUME NEW val \in decided'
                   PROVE \E Q \in Quorums : \A n \in Q : vote'[n] = val
        BY DEF StrConj_2
      <3>1. val \in decided
        BY <2>1 DEF CastVote
      <3>2. val \in Value
        BY <3>1 DEF Inv, TypeOK
      <3>3. PICK Q \in Quorums : \A n \in Q : vote[n] = val
        BY <3>1 DEF Inv, StrConj_2
      <3>4. \A n \in Q : vote'[n] = val
        <4> SUFFICES ASSUME NEW n \in Q
                     PROVE vote'[n] = val
          OBVIOUS
        <4>1. CASE n = i
          <5>1. vote[i] = val
            BY <3>3, <4>1
          <5>2. vote[i] # Nil
            BY <3>2, <5>1, NilType, Z3
          <5>3. voted[i]
            BY <5>2 DEF Inv, StrConj_0
          <5>4. ~voted[i]
            BY <2>1 DEF CastVote
          <5>5. FALSE
            BY <5>3, <5>4
          <5>6. QED
            BY <5>5
        <4>2. CASE n # i
          <5>1. n \in DOMAIN vote
            BY <3>3, QuorumType DEF Inv, TypeOK
          <5>2. vote'[n] = vote[n]
            BY <2>1, <4>2, <5>1, Z3 DEF CastVote
          <5>3. vote[n] = val
            BY <3>3
          <5>4. QED
            BY <5>2, <5>3
        <4>3. QED
          BY <4>1, <4>2
      <3>5. QED
        BY <3>3, <3>4
    <2>8. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF Inv

  <1>2. CASE \E v \in Value, Q \in Quorums : Decide(v, Q)
    <2>1. PICK v \in Value, Q \in Quorums : Decide(v, Q)
      BY <1>2
    <2>2. TypeOK'
      BY <2>1, Z3 DEF Inv, TypeOK, Decide
    <2>3. Safety'
      <3> SUFFICES ASSUME NEW vi \in decided',
                         NEW vj \in decided',
                         vi # vj
                   PROVE FALSE
        BY DEF Safety
      <3>1. vi \in decided \/ vj \in decided
        BY <2>1, Z3 DEF Decide, Inv, Safety
      <3>2. CASE vi \in decided
        <4>1. vj = v
          BY <2>1, <3>2, Z3 DEF Decide, Inv, Safety
        <4>2. PICK Qvi \in Quorums : \A n \in Qvi : vote[n] = vi
          BY <3>2 DEF Inv, StrConj_2
        <4>3. PICK n \in Node : n \in Q /\ n \in Qvi
          BY <2>1, <4>2, QuorumsIntersect, QuorumType
        <4>4. vote[n] = v
          BY <2>1, <4>3 DEF Decide
        <4>5. vote[n] = vi
          BY <4>2, <4>3
        <4>6. QED
          BY <4>1, <4>4, <4>5, Z3
      <3>3. CASE vj \in decided
        <4>1. vi = v
          BY <2>1, <3>3, Z3 DEF Decide, Inv, Safety
        <4>2. PICK Qvj \in Quorums : \A n \in Qvj : vote[n] = vj
          BY <3>3 DEF Inv, StrConj_2
        <4>3. PICK n \in Node : n \in Q /\ n \in Qvj
          BY <2>1, <4>2, QuorumsIntersect, QuorumType
        <4>4. vote[n] = v
          BY <2>1, <4>3 DEF Decide
        <4>5. vote[n] = vj
          BY <4>2, <4>3
        <4>6. QED
          BY <4>1, <4>4, <4>5, Z3
      <3>4. QED
        BY <3>1, <3>2, <3>3
    <2>4. StrConj_1'
      <3> SUFFICES ASSUME NEW val \in decided'
                   PROVE \E n \in Node : vote'[n] = val
        BY DEF StrConj_1
      <3>1. CASE val \in decided
        <4>1. PICK n \in Node : vote[n] = val
          BY <3>1 DEF Inv, StrConj_1
        <4>2. vote'[n] = vote[n]
          BY <2>1, <4>1 DEF Decide
        <4>3. QED
          BY <4>1, <4>2
      <3>2. CASE val \notin decided
        <4>1. val = v
          BY <2>1, <3>2 DEF Decide
        <4>2. PICK n \in Node : n \in Q
          BY <2>1, QuorumsAreNonEmpty, QuorumType
        <4>3. vote'[n] = vote[n]
          BY <2>1, <4>2 DEF Decide
        <4>4. vote[n] = v
          BY <2>1, <4>2 DEF Decide
        <4>5. QED
          BY <4>1, <4>2, <4>3, <4>4
      <3>3. QED
        BY <3>1, <3>2
    <2>5. AuxStrConj_0'
      <3>1. CASE decided' = {}
        BY <3>1 DEF AuxStrConj_0
      <3>2. CASE decided' # {}
        <4>1. CASE decided # {}
          <5>1. PICK n \in Node : voted[n] = TRUE
            BY <4>1 DEF Inv, AuxStrConj_0
          <5>2. voted'[n] = voted[n]
            BY <2>1, <5>1 DEF Decide
          <5>3. QED
            BY <5>1, <5>2 DEF AuxStrConj_0
        <4>2. CASE decided = {}
          <5>1. PICK n \in Node : n \in Q
            BY <2>1, QuorumsAreNonEmpty, QuorumType
          <5>2. vote[n] = v
            BY <2>1, <5>1 DEF Decide
          <5>3. vote[n] # Nil
            BY <5>2, NilType
          <5>4. voted[n] = TRUE
            BY <5>1, <5>3 DEF Inv, TypeOK, StrConj_0
          <5>5. voted'[n] = voted[n]
            BY <2>1, <5>1 DEF Decide
          <5>6. QED
            BY <5>1, <5>4, <5>5 DEF AuxStrConj_0
        <4>3. QED
          BY <4>1, <4>2
      <3>3. QED
        BY <3>1, <3>2
    <2>6. StrConj_0'
      BY <2>1, Z3 DEF Inv, TypeOK, StrConj_0, Decide
    <2>7. StrConj_2'
      <3> SUFFICES ASSUME NEW val \in decided'
                   PROVE \E Q0 \in Quorums : \A n \in Q0 : vote'[n] = val
        BY DEF StrConj_2
      <3>1. CASE val \in decided
        <4>1. PICK Q0 \in Quorums : \A n \in Q0 : vote[n] = val
          BY <3>1 DEF Inv, StrConj_2
        <4>2. \A n \in Q0 : vote'[n] = val
          BY <2>1, <4>1 DEF Decide
        <4>3. QED
          BY <4>1, <4>2
      <3>2. CASE val \notin decided
        <4>1. val = v
          BY <2>1, <3>2 DEF Decide
        <4>2. \A n \in Q : vote'[n] = val
          BY <2>1, <4>1 DEF Decide
        <4>3. QED
          BY <2>1, <4>2
      <3>3. QED
        BY <3>1, <3>2
    <2>8. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF Inv

  <1>3. QED
    BY <1>1, <1>2 DEF Next

THEOREM Init => IndAuto
  BY InitImpliesInv, InvImpliesIndAuto

THEOREM IndAuto /\ Next => IndAuto'
  <1> SUFFICES ASSUME IndAuto, Next
               PROVE IndAuto'
    OBVIOUS
  <1>1. Inv
    BY IndAutoImpliesInv
  <1>2. Inv'
    BY <1>1, InvPreserved
  <1>3. TypeOK'
    BY <1>2 DEF Inv
  <1>4. Safety'
    BY <1>2 DEF Inv
  <1>5. StrConj_0'
    BY <1>2 DEF Inv
  <1>6. StrConj_2'
    BY <1>2 DEF Inv
  <1>7. QED
    BY <1>3, <1>4, <1>5, <1>6 DEF IndAuto, StrConj_0, StrConj_2

====
