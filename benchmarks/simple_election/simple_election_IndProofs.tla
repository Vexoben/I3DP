---- MODULE simple_election_IndProofs ----
EXTENDS simple_election, FiniteSetTheorems, TLAPS

\* I3DP result source:
\* outputs/benchmarks/simple_election.out
\* Proof uses TypeOK.

StrConj_0 ==
  \A p \in Proposer : p \in leader => \E Q \in Quorum : \A a \in Q : <<a,p>> \in promise

StrConj_1 ==
  \A a \in Acceptor : \A pi, pj \in Proposer : (<<a,pi>> \in promise /\ <<a,pj>> \in promise) => pi = pj

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ StrConj_0
  /\ StrConj_1

ASSUME QuorumsNonEmpty == Quorum # {}
ASSUME Fin == IsFiniteSet(Acceptor) /\ IsFiniteSet(Proposer)
ASSUME QuorumsType == Quorum \subseteq SUBSET Acceptor
ASSUME QuorumsIntersect == \A Q1, Q2 \in Quorum : Q1 \cap Q2 # {}

THEOREM Init => IndAuto
  BY DEF Init, IndAuto, TypeOK, Safety, StrConj_0, StrConj_1

THEOREM IndAuto /\ Next => IndAuto'
  <1> SUFFICES ASSUME IndAuto, Next
               PROVE IndAuto'
    OBVIOUS
  <1>1. TypeOK'
    <2>1. CASE \E p \in Proposer : Send1a(p)
      BY <2>1 DEF Send1a, Send1b, Decide, TypeOK, Next, IndAuto, StrConj_0, StrConj_1
    <2>2. CASE \E a \in Acceptor, p \in Proposer : Send1b(a, p)
      BY <2>2 DEF Send1a, Send1b, Decide, TypeOK, Next, IndAuto, StrConj_0, StrConj_1, DidNotPromise
    <2>3. CASE \E p \in Proposer : \E Q \in Quorum : Decide(p, Q)
      BY <2>3 DEF Send1a, Send1b, Decide, TypeOK, Next, IndAuto, StrConj_0, StrConj_1
    <2>4. QED
      BY <2>1, <2>2, <2>3 DEF Next
  <1>2. Safety'
    <2>1. CASE \E p \in Proposer : Send1a(p)
      BY <2>1 DEF Send1a, Send1b, Decide, TypeOK, Next, IndAuto, Safety, StrConj_0, StrConj_1
    <2>2. CASE \E a \in Acceptor, p \in Proposer : Send1b(a, p)
      BY <2>2 DEF Send1a, Send1b, Decide, TypeOK, Next, IndAuto, Safety, StrConj_0, StrConj_1
    <2>3. CASE \E p \in Proposer : \E Q \in Quorum : Decide(p, Q)
      <3>1. PICK p \in Proposer, Q \in Quorum : Decide(p, Q)
        BY <2>3
      <3>2. ChosenAt(Q, p)
        BY <3>1 DEF Decide
      <3>3. SUFFICES ASSUME NEW x \in Proposer,
                            NEW y \in Proposer,
                            x \in leader',
                            y \in leader',
                            x # y
                      PROVE FALSE
        BY DEF Safety
      <3>4. CASE x = p
        <4>1. y \in leader
          BY <3>1, <3>3, <3>4 DEF Decide
        <4>2. PICK Qy \in Quorum : \A a \in Qy : <<a, y>> \in promise
          BY <4>1 DEF IndAuto, StrConj_0
        <4>3. PICK n \in Acceptor : n \in Q /\ n \in Qy
          BY <3>2, <4>2, QuorumsIntersect, QuorumsType
        <4>4. <<n, p>> \in promise
          BY <3>1, <3>2, <4>3 DEF ChosenAt
        <4>5. <<n, y>> \in promise
          BY <4>2, <4>3
        <4>6. p = y
          BY <4>4, <4>5 DEF IndAuto, StrConj_1
        <4>7. FALSE
          BY <3>3, <3>4, <4>6, Z3
        <4>8. QED
          BY <4>7
      <3>5. CASE x # p
        <4>1. x \in leader
          BY <3>1, <3>3, <3>5 DEF Decide
        <4>2. y = p
          BY <3>1, <3>3, <3>5, <4>1 DEF Decide, IndAuto, Safety
        <4>3. PICK Qx \in Quorum : \A a \in Qx : <<a, x>> \in promise
          BY <4>1 DEF IndAuto, StrConj_0
        <4>4. PICK n \in Acceptor : n \in Q /\ n \in Qx
          BY <3>2, <4>3, QuorumsIntersect, QuorumsType
        <4>5. <<n, p>> \in promise
          BY <3>1, <3>2, <4>4 DEF ChosenAt
        <4>6. <<n, x>> \in promise
          BY <4>3, <4>4
        <4>7. p = x
          BY <4>5, <4>6 DEF IndAuto, StrConj_1
        <4>8. FALSE
          BY <3>3, <3>5, <4>2, <4>7, Z3
        <4>9. QED
          BY <4>8
      <3>6. QED
        BY <3>4, <3>5
    <2>4. QED
      BY <2>1, <2>2, <2>3 DEF Next
  <1>3. StrConj_0'
    <2>1. CASE \E p \in Proposer : Send1a(p)
      BY <2>1 DEF Send1a, Send1b, Decide, TypeOK, Next, IndAuto, StrConj_0, StrConj_1
    <2>2. CASE \E a \in Acceptor, p \in Proposer : Send1b(a, p)
      BY <2>2 DEF Send1a, Send1b, Decide, TypeOK, Next, IndAuto, StrConj_0, StrConj_1
    <2>3. CASE \E p \in Proposer : \E Q \in Quorum : Decide(p, Q)
      <3> SUFFICES ASSUME NEW x \in Proposer,
                         x \in leader'
                   PROVE \E Qx \in Quorum : \A a \in Qx : <<a, x>> \in promise'
        BY DEF StrConj_0
      <3>1. PICK p \in Proposer, Q \in Quorum : Decide(p, Q)
        BY <2>3
      <3>2. CASE x = p
        <4>1. \A a \in Q : <<a, x>> \in promise'
          BY <3>1, <3>2 DEF Decide, ChosenAt
        <4>2. QED
          BY <3>1, <4>1
      <3>3. CASE x # p
        <4>1. x \in leader
          BY <3>1, <3>3 DEF Decide
        <4>2. PICK Qx \in Quorum : \A a \in Qx : <<a, x>> \in promise
          BY <4>1 DEF IndAuto, StrConj_0
        <4>3. \A a \in Qx : <<a, x>> \in promise'
          BY <3>1, <4>2 DEF Decide
        <4>4. QED
          BY <4>2, <4>3
      <3>4. QED
        BY <3>2, <3>3
    <2>4. QED
      BY <2>1, <2>2, <2>3 DEF Next
  <1>4. StrConj_1'
    <2>1. CASE \E p \in Proposer : Send1a(p)
      BY <2>1 DEF Send1a, Send1b, Decide, TypeOK, Next, IndAuto, StrConj_0, StrConj_1
    <2>2. CASE \E a \in Acceptor, p \in Proposer : Send1b(a, p)
      BY <2>2 DEF Send1a, Send1b, Decide, TypeOK, Next, IndAuto, StrConj_0, StrConj_1, DidNotPromise
    <2>3. CASE \E p \in Proposer : \E Q \in Quorum : Decide(p, Q)
      BY <2>3 DEF Send1a, Send1b, Decide, TypeOK, Next, IndAuto, StrConj_0, StrConj_1
    <2>4. QED
      BY <2>1, <2>2, <2>3 DEF Next
  <1>5. QED
    BY <1>1, <1>2, <1>3, <1>4 DEF IndAuto, TypeOK, Safety, StrConj_0, StrConj_1

====
