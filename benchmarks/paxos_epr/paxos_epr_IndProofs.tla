---- MODULE paxos_epr_IndProofs ----
EXTENDS paxos_epr, TLAPS

\* I3DP result source:
\* outputs/benchmarks/paxos_epr.out
\* synced from current evaluator result
\* TLAPS proof uses TypeOK instead of TypeOKRandom.

StrConj_0 ==
  \A n \in Node, r \in Round : <<n, r>> \in one_b => r \in one_a

StrConj_1 ==
  \A n \in Node, r \in Round, v \in Value :
    <<n, r, v>> \in vote => <<r, v>> \in proposal

StrConj_2 ==
  \A r \in Round, i, j \in Value :
    (<<r, i>> \in proposal /\ <<r, j>> \in proposal) => i = j

StrConj_3 ==
  \A n \in Node, r1, r2 \in Round :
    (<<n, r1>> \in one_b /\ r2 < r1) => <<n, r2>> \in left_rnd

StrConj_4 ==
  \A r \in Round, v \in Value :
    <<r, v>> \in proposal =>
      (\E Q \in Quorum : \A n \in Node : n \in Q => <<n, r>> \in one_b)

StrConj_5 ==
  \A n \in Node, r \in Round, mr \in Round \cup {None}, v \in Value :
    <<n, r, mr, v>> \in one_b_max_vote => <<n, r>> \in one_b

StrConj_6 ==
  \A n \in Node, r \in Round, v \in Value :
    <<n, r, v>> \in decision =>
      \E Q \in Quorum : \A m \in Node : m \in Q => <<m, r, v>> \in vote

StrConj_7 ==
  \A r1 \in Round, r2 \in Round, i \in Value, j \in Value :
    (<<r1, i>> \in proposal /\ <<r2, j>> \in proposal /\ r2 > r1 /\ j # i) =>
      (\A Q \in Quorum :
        \E n \in Node : n \in Q /\ <<n, r1>> \in left_rnd /\ <<n, r1, i>> \notin vote)

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ StrConj_0
  /\ StrConj_1
  /\ StrConj_2
  /\ StrConj_3
  /\ StrConj_4
  /\ StrConj_5
  /\ StrConj_6
  /\ StrConj_7

LEMMA RoundTrichotomy ==
  \A a \in Round, b \in Round : a = b \/ a < b \/ a > b
PROOF
  <1>. TAKE a \in Round, b \in Round
  <1>1. a = b \/ a < b \/ a > b
    BY SMT DEF Round
  <1>. QED
    BY <1>1

LEMMA GreaterNotLeq ==
  \A a \in Round, b \in Round : a > b => ~(a <= b)
  BY Z3 DEF Round

LEMMA LeqAntisymmetry ==
  \A a \in Round, b \in Round : a <= b /\ b <= a => a = b
  BY Z3 DEF Round

LEMMA LtImpliesNeq ==
  \A a \in Round, b \in Round : a < b => a # b
  BY Z3 DEF Round

LEMMA UnionSingletonMembership ==
  \A x, y, S : x \in S \cup {y} => x \in S \/ x = y
  BY Z3

THEOREM InitImpliesIndAuto ==
  Init => IndAuto
  <1> SUFFICES ASSUME Init
               PROVE IndAuto
    OBVIOUS
  <1>1. TypeOK
    BY DEF Init, TypeOK
  <1>2. Safety
    BY DEF Init, Safety
  <1>3. StrConj_0
    BY DEF Init, StrConj_0
  <1>4. StrConj_1
    BY DEF Init, StrConj_1
  <1>5. StrConj_2
    BY DEF Init, StrConj_2
  <1>6. StrConj_3
    BY DEF Init, StrConj_3
  <1>7. StrConj_4
    BY DEF Init, StrConj_4
  <1>8. StrConj_5
    BY DEF Init, StrConj_5
  <1>9. StrConj_6
    BY DEF Init, StrConj_6
  <1>10. StrConj_7
    BY DEF Init, StrConj_7
  <1>11. QED
    BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10
      DEF IndAuto

THEOREM IndAutoNextImpliesIndAutoPrime ==
  IndAuto /\ Next => IndAuto'
  <1> SUFFICES ASSUME IndAuto, Next
               PROVE IndAuto'
    OBVIOUS
  <1>1. TypeOK'
    <2>1. CASE \E b \in Round : Send1a(b)
      BY <2>1 DEF IndAuto, TypeOK, Send1a
    <2>2. CASE \E n \in Node, r \in Round : JoinRound(n, r)
      BY <2>2 DEF IndAuto, TypeOK, JoinRound
    <2>3. CASE \E r \in Round, Q \in Quorum : Propose(r, Q)
      BY <2>3 DEF IndAuto, TypeOK, Propose
    <2>4. CASE \E n \in Node, v \in Value, r \in Round : CastVote(n, v, r)
      BY <2>4 DEF IndAuto, TypeOK, CastVote
    <2>5. CASE \E n \in Node, v \in Value, r \in Round, Q \in Quorum : Decide(n, r, v, Q)
      BY <2>5 DEF IndAuto, TypeOK, Decide
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
  <1>2. Safety'
    <2>1. CASE \E b \in Round : Send1a(b)
      BY <2>1 DEF IndAuto, Safety, Send1a
    <2>2. CASE \E n \in Node, r \in Round : JoinRound(n, r)
      BY <2>2 DEF IndAuto, Safety, JoinRound
    <2>3. CASE \E r \in Round, Q \in Quorum : Propose(r, Q)
      BY <2>3 DEF IndAuto, Safety, Propose
    <2>4. CASE \E n \in Node, v \in Value, r \in Round : CastVote(n, v, r)
      BY <2>4 DEF IndAuto, Safety, CastVote
    <2>5. CASE \E n \in Node, v \in Value, r \in Round, Q \in Quorum : Decide(n, r, v, Q)
      <3>1. PICK dn \in Node, dv \in Value, dr \in Round, DQ \in Quorum :
              Decide(dn, dr, dv, DQ)
        BY <2>5
      <3>2. decision' = decision \cup {<<dn, dr, dv>>}
        BY <3>1 DEF Decide
      <3>3. SUFFICES ASSUME NEW n1 \in Node,
                            NEW n2 \in Node,
                            NEW r1 \in Round,
                            NEW r2 \in Round,
                            NEW v1 \in Value,
                            NEW v2 \in Value,
                            <<n1, r1, v1>> \in decision',
                            <<n2, r2, v2>> \in decision'
                    PROVE v1 = v2
        BY DEF Safety
      <3>4. CASE <<n1, r1, v1>> \in decision /\ <<n2, r2, v2>> \in decision
        <4>1. QED
          BY <3>4 DEF IndAuto, Safety
      <3>5. CASE <<n1, r1, v1>> = <<dn, dr, dv>> /\ <<n2, r2, v2>> \in decision
        <4>1. v1 = dv /\ r1 = dr
          BY <3>5, Z3
        <4>2. PICK Q2 \in Quorum : \A m \in Node : m \in Q2 => <<m, r2, v2>> \in vote
          BY <3>5 DEF IndAuto, StrConj_6
        <4>3. PICK x \in Node : x \in DQ /\ x \in Q2
          BY <3>1, <4>2, QuorumAssumption
        <4>4. <<x, dr, dv>> \in vote
          BY <3>1, <4>3 DEF Decide
        <4>5. <<x, r2, v2>> \in vote
          BY <4>2, <4>3
        <4>6. <<dr, dv>> \in proposal
          BY <4>4 DEF IndAuto, StrConj_1
        <4>7. <<r2, v2>> \in proposal
          BY <4>5 DEF IndAuto, StrConj_1
        <4>8. CASE dr = r2
          <5>1. dv = v2
            BY <4>6, <4>7, <4>8 DEF IndAuto, StrConj_2
          <5>2. QED
            BY <4>1, <5>1, Z3
        <4>9. CASE dr < r2
          <5>1. CASE dv = v2
            <6>1. QED
              BY <4>1, <5>1, Z3
          <5>2. CASE dv # v2
            <6>1. PICK y \in Node : y \in DQ /\ <<y, dr>> \in left_rnd /\ <<y, dr, dv>> \notin vote
              BY <3>1, <4>6, <4>7, <4>9, <5>2 DEF IndAuto, StrConj_7
            <6>2. <<y, dr, dv>> \in vote
              BY <3>1, <6>1 DEF Decide
            <6>3. FALSE
              BY <6>1, <6>2
            <6>4. QED
              BY <6>3
          <5>3. QED
            BY <5>1, <5>2
        <4>10. CASE dr > r2
          <5>1. CASE dv = v2
            <6>1. QED
              BY <4>1, <5>1, Z3
          <5>2. CASE dv # v2
            <6>1. PICK y \in Node : y \in Q2 /\ <<y, r2>> \in left_rnd /\ <<y, r2, v2>> \notin vote
              BY <4>2, <4>6, <4>7, <4>10, <5>2 DEF IndAuto, StrConj_7
            <6>2. <<y, r2, v2>> \in vote
              BY <4>2, <6>1
            <6>3. FALSE
              BY <6>1, <6>2
            <6>4. QED
              BY <6>3
          <5>3. QED
            BY <5>1, <5>2
        <4>11. dr = r2 \/ dr < r2 \/ dr > r2
          BY RoundTrichotomy
        <4>12. QED
          BY <4>8, <4>9, <4>10, <4>11
      <3>6. CASE <<n1, r1, v1>> \in decision /\ <<n2, r2, v2>> = <<dn, dr, dv>>
        <4>1. v2 = dv /\ r2 = dr
          BY <3>6, Z3
        <4>2. PICK Q1 \in Quorum : \A m \in Node : m \in Q1 => <<m, r1, v1>> \in vote
          BY <3>6 DEF IndAuto, StrConj_6
        <4>3. PICK x \in Node : x \in Q1 /\ x \in DQ
          BY <3>1, <4>2, QuorumAssumption
        <4>4. <<x, r1, v1>> \in vote
          BY <4>2, <4>3
        <4>5. <<x, dr, dv>> \in vote
          BY <3>1, <4>3 DEF Decide
        <4>6. <<r1, v1>> \in proposal
          BY <4>4 DEF IndAuto, StrConj_1
        <4>7. <<dr, dv>> \in proposal
          BY <4>5 DEF IndAuto, StrConj_1
        <4>8. CASE r1 = dr
          <5>1. v1 = dv
            BY <4>6, <4>7, <4>8 DEF IndAuto, StrConj_2
          <5>2. QED
            BY <4>1, <5>1, Z3
        <4>9. CASE r1 < dr
          <5>1. CASE v1 = dv
            <6>1. QED
              BY <4>1, <5>1, Z3
          <5>2. CASE v1 # dv
            <6>1. PICK y \in Node : y \in Q1 /\ <<y, r1>> \in left_rnd /\ <<y, r1, v1>> \notin vote
              BY <4>2, <4>6, <4>7, <4>9, <5>2 DEF IndAuto, StrConj_7
            <6>2. <<y, r1, v1>> \in vote
              BY <4>2, <6>1
            <6>3. FALSE
              BY <6>1, <6>2
            <6>4. QED
              BY <6>3
          <5>3. QED
            BY <5>1, <5>2
        <4>10. CASE r1 > dr
          <5>1. CASE v1 = dv
            <6>1. QED
              BY <4>1, <5>1, Z3
          <5>2. CASE v1 # dv
            <6>1. PICK y \in Node : y \in DQ /\ <<y, dr>> \in left_rnd /\ <<y, dr, dv>> \notin vote
              BY <3>1, <4>6, <4>7, <4>10, <5>2 DEF IndAuto, StrConj_7
            <6>2. <<y, dr, dv>> \in vote
              BY <3>1, <6>1 DEF Decide
            <6>3. FALSE
              BY <6>1, <6>2
            <6>4. QED
              BY <6>3
          <5>3. QED
            BY <5>1, <5>2
        <4>11. r1 = dr \/ r1 < dr \/ r1 > dr
          BY RoundTrichotomy
        <4>12. QED
          BY <4>8, <4>9, <4>10, <4>11
      <3>7. CASE <<n1, r1, v1>> = <<dn, dr, dv>> /\ <<n2, r2, v2>> = <<dn, dr, dv>>
        <4>1. v1 = dv /\ v2 = dv
          BY <3>7, Z3
        <4>2. QED
          BY <4>1, Z3
      <3>8. <<n1, r1, v1>> \in decision'
        BY <3>3
      <3>9. <<n1, r1, v1>> \in decision \/ <<n1, r1, v1>> = <<dn, dr, dv>>
        BY <3>2, <3>8, UnionSingletonMembership
      <3>10. <<n2, r2, v2>> \in decision'
        BY <3>3
      <3>11. <<n2, r2, v2>> \in decision \/ <<n2, r2, v2>> = <<dn, dr, dv>>
        BY <3>2, <3>10, UnionSingletonMembership
      <3>12. QED
        BY <3>4, <3>5, <3>6, <3>7, <3>9, <3>11, Z3
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
  <1>3. StrConj_0'
    <2>1. CASE \E b \in Round : Send1a(b)
      BY <2>1 DEF IndAuto, StrConj_0, Send1a
    <2>2. CASE \E n \in Node, r \in Round : JoinRound(n, r)
      BY <2>2 DEF IndAuto, StrConj_0, JoinRound
    <2>3. CASE \E r \in Round, Q \in Quorum : Propose(r, Q)
      BY <2>3 DEF IndAuto, StrConj_0, Propose
    <2>4. CASE \E n \in Node, v \in Value, r \in Round : CastVote(n, v, r)
      BY <2>4 DEF IndAuto, StrConj_0, CastVote
    <2>5. CASE \E n \in Node, v \in Value, r \in Round, Q \in Quorum : Decide(n, r, v, Q)
      BY <2>5 DEF IndAuto, StrConj_0, Decide
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
  <1>4. StrConj_1'
    <2>1. CASE \E b \in Round : Send1a(b)
      BY <2>1 DEF IndAuto, StrConj_1, Send1a
    <2>2. CASE \E n \in Node, r \in Round : JoinRound(n, r)
      BY <2>2 DEF IndAuto, StrConj_1, JoinRound
    <2>3. CASE \E r \in Round, Q \in Quorum : Propose(r, Q)
      BY <2>3 DEF IndAuto, StrConj_1, Propose
    <2>4. CASE \E n \in Node, v \in Value, r \in Round : CastVote(n, v, r)
      BY <2>4 DEF IndAuto, StrConj_1, CastVote
    <2>5. CASE \E n \in Node, v \in Value, r \in Round, Q \in Quorum : Decide(n, r, v, Q)
      BY <2>5 DEF IndAuto, StrConj_1, Decide
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
  <1>5. StrConj_2'
    <2>1. CASE \E b \in Round : Send1a(b)
      BY <2>1 DEF IndAuto, StrConj_2, Send1a
    <2>2. CASE \E n \in Node, r \in Round : JoinRound(n, r)
      BY <2>2 DEF IndAuto, StrConj_2, JoinRound
    <2>3. CASE \E r \in Round, Q \in Quorum : Propose(r, Q)
      BY <2>3 DEF IndAuto, StrConj_2, Propose
    <2>4. CASE \E n \in Node, v \in Value, r \in Round : CastVote(n, v, r)
      BY <2>4 DEF IndAuto, StrConj_2, CastVote
    <2>5. CASE \E n \in Node, v \in Value, r \in Round, Q \in Quorum : Decide(n, r, v, Q)
      BY <2>5 DEF IndAuto, StrConj_2, Decide
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
  <1>6. StrConj_3'
    <2>1. CASE \E b \in Round : Send1a(b)
      BY <2>1 DEF IndAuto, StrConj_3, Send1a
    <2>2. CASE \E n \in Node, r \in Round : JoinRound(n, r)
      BY <2>2 DEF IndAuto, StrConj_3, JoinRound
    <2>3. CASE \E r \in Round, Q \in Quorum : Propose(r, Q)
      BY <2>3 DEF IndAuto, StrConj_3, Propose
    <2>4. CASE \E n \in Node, v \in Value, r \in Round : CastVote(n, v, r)
      BY <2>4 DEF IndAuto, StrConj_3, CastVote
    <2>5. CASE \E n \in Node, v \in Value, r \in Round, Q \in Quorum : Decide(n, r, v, Q)
      BY <2>5 DEF IndAuto, StrConj_3, Decide
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
  <1>7. StrConj_4'
    <2>1. CASE \E b \in Round : Send1a(b)
      BY <2>1 DEF IndAuto, StrConj_4, Send1a
    <2>2. CASE \E n \in Node, r \in Round : JoinRound(n, r)
      BY <2>2 DEF IndAuto, StrConj_4, JoinRound
    <2>3. CASE \E r \in Round, Q \in Quorum : Propose(r, Q)
      BY <2>3 DEF IndAuto, StrConj_4, Propose
    <2>4. CASE \E n \in Node, v \in Value, r \in Round : CastVote(n, v, r)
      BY <2>4 DEF IndAuto, StrConj_4, CastVote
    <2>5. CASE \E n \in Node, v \in Value, r \in Round, Q \in Quorum : Decide(n, r, v, Q)
      BY <2>5 DEF IndAuto, StrConj_4, Decide
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
  <1>8. StrConj_5'
    <2>1. CASE \E b \in Round : Send1a(b)
      BY <2>1 DEF IndAuto, StrConj_5, Send1a
    <2>2. CASE \E n \in Node, r \in Round : JoinRound(n, r)
      BY <2>2 DEF IndAuto, StrConj_5, JoinRound
    <2>3. CASE \E r \in Round, Q \in Quorum : Propose(r, Q)
      BY <2>3 DEF IndAuto, StrConj_5, Propose
    <2>4. CASE \E n \in Node, v \in Value, r \in Round : CastVote(n, v, r)
      BY <2>4 DEF IndAuto, StrConj_5, CastVote
    <2>5. CASE \E n \in Node, v \in Value, r \in Round, Q \in Quorum : Decide(n, r, v, Q)
      BY <2>5 DEF IndAuto, StrConj_5, Decide
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
  <1>9. StrConj_6'
    <2>1. CASE \E b \in Round : Send1a(b)
      BY <2>1 DEF IndAuto, StrConj_6, Send1a
    <2>2. CASE \E n \in Node, r \in Round : JoinRound(n, r)
      BY <2>2 DEF IndAuto, StrConj_6, JoinRound
    <2>3. CASE \E r \in Round, Q \in Quorum : Propose(r, Q)
      BY <2>3 DEF IndAuto, StrConj_6, Propose
    <2>4. CASE \E n \in Node, v \in Value, r \in Round : CastVote(n, v, r)
      BY <2>4 DEF IndAuto, StrConj_6, CastVote
    <2>5. CASE \E n \in Node, v \in Value, r \in Round, Q \in Quorum : Decide(n, r, v, Q)
      BY <2>5 DEF IndAuto, StrConj_6, Decide
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
  <1>10. StrConj_7'
    <2>1. CASE \E b \in Round : Send1a(b)
      BY <2>1 DEF IndAuto, StrConj_7, Send1a
    <2>2. CASE \E n \in Node, r \in Round : JoinRound(n, r)
      BY <2>2 DEF IndAuto, StrConj_7, JoinRound
    <2>3. CASE \E r \in Round, Q \in Quorum : Propose(r, Q)
      <3>1. PICK pr \in Round, PQ \in Quorum : Propose(pr, PQ)
        BY <2>3
      <3>2. PICK pmr \in Round \cup {None}, pv \in Value :
              /\ \/ (pmr = None /\ \A n \in Node, mr \in Round, mv \in Value : ~(n \in PQ /\ pr > mr /\ <<n, mr, mv>> \in vote))
                 \/ /\ pmr # None
                    /\ (\E n \in Node : n \in PQ /\ ~(pr <= pmr) /\ <<n, pmr, pv>> \in vote)
                    /\ (\A n \in Node, mr \in Round, mv \in Value : (n \in PQ /\ ~(pr <= mr) /\ <<n, pmr, mv>> \in vote) => (mr <= pmr))
              /\ \A mv \in Value : <<pr, mv>> \notin proposal
              /\ \A n \in Node : n \in PQ => <<n, pr>> \in one_b
              /\ proposal' = proposal \cup {<<pr, pv>>}
              /\ UNCHANGED <<one_a, one_b_max_vote, one_b, left_rnd, vote, decision>>
        BY <3>1 DEF Propose
      <3>3. left_rnd' = left_rnd
        BY <3>2 DEF Propose
      <3>4. vote' = vote
        BY <3>2 DEF Propose
      <3>5. SUFFICES ASSUME NEW r1 \in Round,
                            NEW r2 \in Round,
                            NEW i \in Value,
                            NEW j \in Value,
                            <<r1, i>> \in proposal',
                            <<r2, j>> \in proposal',
                            r2 > r1,
                            j # i
                    PROVE \A S \in Quorum :
                            \E n \in Node : n \in S /\ <<n, r1>> \in left_rnd' /\ <<n, r1, i>> \notin vote'
        BY DEF StrConj_7
      <3>5a. r2 > r1
        BY <3>5
      <3>5b. j # i
        BY <3>5
      <3>6. CASE <<r1, i>> \in proposal /\ <<r2, j>> \in proposal
        <4>1. SUFFICES ASSUME NEW S \in Quorum
                     PROVE \E n \in Node : n \in S /\ <<n, r1>> \in left_rnd' /\ <<n, r1, i>> \notin vote'
          OBVIOUS
        <4>2. \E n \in Node : n \in S /\ <<n, r1>> \in left_rnd /\ <<n, r1, i>> \notin vote
          BY <3>6, <3>5a, <3>5b DEF IndAuto, StrConj_7
        <4>3. QED
          BY <4>2, <3>3, <3>4
      <3>7. CASE <<r1, i>> = <<pr, pv>> /\ <<r2, j>> \in proposal
        <4>1. r1 = pr /\ i = pv
          BY <3>7, Z3
        <4>2. \A mv \in Value : <<pr, mv>> \notin proposal
          BY <3>2 DEF Propose
        <4>3. PICK Q2 \in Quorum : \A n \in Node : n \in Q2 => <<n, r2>> \in one_b
          BY <3>7 DEF IndAuto, StrConj_4
        <4>4. SUFFICES ASSUME NEW S \in Quorum
                     PROVE \E n \in Node : n \in S /\ <<n, r1>> \in left_rnd' /\ <<n, r1, i>> \notin vote'
          OBVIOUS
        <4>5. PICK n \in Node : n \in S /\ n \in Q2
          BY <4>3, <4>4, QuorumAssumption
        <4>6. <<n, r2>> \in one_b
          BY <4>3, <4>5
        <4>7. r1 < r2
          BY <3>5a, Z3
        <4>8. <<n, r1>> \in left_rnd
          BY <4>6, <4>7 DEF IndAuto, StrConj_3
        <4>9. <<n, r1, i>> \notin vote
          <5>1. SUFFICES ASSUME <<n, r1, i>> \in vote
                       PROVE FALSE
            OBVIOUS
          <5>2. <<r1, i>> \in proposal
            BY <5>1 DEF IndAuto, StrConj_1
          <5>3. FALSE
            BY <4>1, <4>2, <5>2
          <5>4. QED
            BY <5>3
        <4>10. QED
          BY <4>5, <4>8, <4>9, <3>3, <3>4
      <3>8. CASE <<r1, i>> \in proposal /\ <<r2, j>> = <<pr, pv>>
        <4>1. r2 = pr /\ j = pv
          BY <3>8, Z3
        <4>2. \A mv \in Value : <<pr, mv>> \notin proposal
          BY <3>2 DEF Propose
        <4>3. SUFFICES ASSUME NEW S \in Quorum
                     PROVE \E n \in Node : n \in S /\ <<n, r1>> \in left_rnd' /\ <<n, r1, i>> \notin vote'
          OBVIOUS
        <4>4. CASE pmr = None
          <5>1. PICK n \in Node : n \in S /\ n \in PQ
            BY <3>2, <4>3, QuorumAssumption
          <5>2. <<n, pr>> \in one_b
            BY <3>2, <5>1 DEF Propose
          <5>3. r1 < pr
            BY <4>1, <3>5a, Z3
          <5>4. <<n, r1>> \in left_rnd
            BY <5>2, <5>3 DEF IndAuto, StrConj_3
          <5>5. <<n, r1, i>> \notin vote
            <6>1. SUFFICES ASSUME <<n, r1, i>> \in vote
                         PROVE FALSE
              OBVIOUS
            <6>2. pr > r1
              BY <4>1, <3>5a, Z3
            <6>3. ~(n \in PQ /\ pr > r1 /\ <<n, r1, i>> \in vote)
              BY <3>2, <4>4 DEF Propose
            <6>4. FALSE
              BY <5>1, <6>1, <6>2, <6>3
            <6>5. QED
              BY <6>4
          <5>6. QED
            BY <5>1, <5>4, <5>5, <3>3, <3>4
        <4>5. CASE pmr # None /\ pmr < r1
          <5>1. PICK n \in Node : n \in S /\ n \in PQ
            BY <3>2, <4>3, QuorumAssumption
          <5>2. <<n, pr>> \in one_b
            BY <3>2, <5>1 DEF Propose
          <5>3. r1 < pr
            BY <4>1, <3>5a, Z3
          <5>4. <<n, r1>> \in left_rnd
            BY <5>2, <5>3 DEF IndAuto, StrConj_3
          <5>5. <<n, r1, i>> \notin vote
            <6>1. SUFFICES ASSUME <<n, r1, i>> \in vote
                         PROVE FALSE
              OBVIOUS
            <6>2. PICK w \in Node : w \in PQ /\ ~(pr <= pmr) /\ <<w, pmr, pv>> \in vote
              BY <3>2, <4>5 DEF Propose
            <6>3. \A m \in Node, mr \in Round, mv \in Value :
                    (m \in PQ /\ ~(pr <= mr) /\ <<m, pmr, mv>> \in vote) => mr <= pmr
              BY <3>2, <4>5 DEF Propose
            <6>4. pr = r2
              BY <4>1, Z3
            <6>5. pr > r1
              BY <6>4, <3>5a, Z3
            <6>6. ~(pr <= r1)
              BY <6>5, GreaterNotLeq
            <6>7. r1 <= pmr
              BY <6>2, <6>3, <6>6
            <6>8. pmr < r1
              BY <4>5, Z3
            <6>9. pmr \in Round
              BY <4>5, Z3
            <6>10. pmr <= r1
              BY <6>8, Z3
            <6>11. r1 = pmr
              BY <6>7, <6>9, <6>10, LeqAntisymmetry
            <6>12. pmr # r1
              BY <6>8, LtImpliesNeq
            <6>13. FALSE
              BY <6>11, <6>12
            <6>14. QED
              BY <6>13
          <5>6. QED
            BY <5>1, <5>4, <5>5, <3>3, <3>4
        <4>6. CASE pmr # None /\ pmr = r1
          <5>1. PICK w \in Node : w \in PQ /\ ~(pr <= pmr) /\ <<w, pmr, pv>> \in vote
            BY <3>2, <4>6 DEF Propose
          <5>2. pmr \in Round
            BY <4>6, Z3
          <5>3. <<pmr, pv>> \in proposal
            BY <5>1, <5>2 DEF IndAuto, StrConj_1
          <5>4. pv = i
            BY <3>8, <4>1, <4>6, <5>2, <5>3 DEF IndAuto, StrConj_2
          <5>5. j = i
            BY <4>1, <5>4, Z3
          <5>6. FALSE
            BY <5>5, <3>5b, Z3
          <5>7. QED
            BY <5>6
        <4>7. CASE pmr # None /\ pmr > r1
          <5>1. PICK w \in Node : w \in PQ /\ ~(pr <= pmr) /\ <<w, pmr, pv>> \in vote
            BY <3>2, <4>7 DEF Propose
          <5>2. pmr \in Round
            BY <4>7, Z3
          <5>3. <<pmr, pv>> \in proposal
            BY <5>1, <5>2 DEF IndAuto, StrConj_1
          <5>4. pv # i
            BY <4>1, <3>5b, Z3
          <5>5. \A S_1 \in Quorum : \E n \in Node : n \in S_1 /\ <<n, r1>> \in left_rnd /\ <<n, r1, i>> \notin vote
            BY <3>8, <4>7, <5>2, <5>3, <5>4 DEF IndAuto, StrConj_7
          <5>6. QED
            BY <5>5, <3>3, <3>4
        <4>8. CASE pmr = None
          <5>1. \E n \in Node : n \in S /\ <<n, r1>> \in left_rnd' /\ <<n, r1, i>> \notin vote'
            BY <4>4, <4>8
          <5>2. QED
            BY <5>1
        <4>9. CASE pmr # None
          <5>1. pmr \in Round
            BY <3>2, <4>9, Z3
          <5>2. pmr < r1 \/ pmr = r1 \/ pmr > r1
            BY <5>1, RoundTrichotomy
          <5>3. (pmr # None /\ pmr < r1)
                 \/ (pmr # None /\ pmr = r1)
                 \/ (pmr # None /\ pmr > r1)
            BY <4>9, <5>2, Z3
          <5>4. QED
            BY <4>5, <4>6, <4>7, <5>3
        <4>10. QED
          BY <4>4, <4>5, <4>6, <4>7, <4>8, <4>9
      <3>9. <<r1, i>> \in proposal'
        BY <3>5
      <3>10. <<r1, i>> \in proposal \/ <<r1, i>> = <<pr, pv>>
        BY <3>2, <3>9, UnionSingletonMembership
      <3>11. <<r2, j>> \in proposal'
        BY <3>5
      <3>12. <<r2, j>> \in proposal \/ <<r2, j>> = <<pr, pv>>
        BY <3>2, <3>11, UnionSingletonMembership
      <3>13. QED
        BY <3>5a, <3>5b, <3>6, <3>7, <3>8, <3>10, <3>12, Z3
    <2>4. CASE \E n \in Node, v \in Value, r \in Round : CastVote(n, v, r)
      BY <2>4 DEF IndAuto, StrConj_7, CastVote
    <2>5. CASE \E n \in Node, v \in Value, r \in Round, Q \in Quorum : Decide(n, r, v, Q)
      BY <2>5 DEF IndAuto, StrConj_7, Decide
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
  <1>11. QED
    BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10
      DEF IndAuto

THEOREM Init => IndAuto
  BY InitImpliesIndAuto

THEOREM IndAuto /\ Next => IndAuto'
  BY IndAutoNextImpliesIndAutoPrime

====
